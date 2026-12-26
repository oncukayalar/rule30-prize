#!/usr/bin/env python3
"""GPU/CPU mathematical witness search for Rule 30.

Two exact certificate searches:
  1. High-order one-step Walsh coboundaries (orders d = 4..7):
     Checks exact feasibility/rank over F_P (two 31-bit primes), emits dual
     impossibility certificates when infeasible, computes minimum-L2 and IRLS
     minimum-Linf continuous scores, extracts exact integer potentials via
     multi-prime CRT + rational reconstruction on the pivot subsystem, and
     independently verifies all low-weight Walsh coefficients via exact big-int
     FWHT.
  2. Two-column eastern-strip DFA entropy certificates (widths W = 4..8):
     Constructs the exact subset DFA tracking (b_t, o_t) = (x_{a+1}, x_{a+1} | x_{a+2}),
     computes the Perron-Frobenius spectral radius, and constructs + verifies an
     explicit 24-bit integer super-eigenvector w with Q * (T w) <= P * w at every state.

Use --mode smoke for a fast pure-Python stdlib self-test (no numpy/torch needed),
and --mode full on a Colab L4/A100 GPU.
"""

from __future__ import annotations

import argparse
from collections import deque
from fractions import Fraction
import json
import math
import os
from pathlib import Path
import platform
import time

try:
    import numpy as np
except ImportError:
    np = None

try:
    import scipy
    from scipy import optimize as scipy_opt
    from scipy import sparse as scipy_sparse
except ImportError:
    scipy = None
    scipy_opt = None
    scipy_sparse = None

try:
    import torch
except ImportError:
    torch = None


def _is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def _gen_primes_below(limit: int, count: int) -> list[int]:
    out: list[int] = []
    cand = limit if (limit & 1) else limit - 1
    while len(out) < count:
        if _is_prime(cand):
            out.append(cand)
        cand -= 2
    return out


# 24 distinct 31-bit primes (~744-bit CRT modulus for exact rational reconstruction)
PRIMES = _gen_primes_below((1 << 31) - 1, 24)


def rule30(l: int, c: int, r: int) -> int:
    return l ^ (c | r)


def step_window(v: int, m: int) -> int:
    """Apply Rule 30 to an (m+2)-bit window, returning m bits."""
    out = 0
    for j in range(m):
        out |= rule30((v >> j) & 1, (v >> (j + 1)) & 1, (v >> (j + 2)) & 1) << j
    return out


def fwht_exact(arr: list[int]) -> list[int]:
    a = list(arr)
    n = len(a)
    h = 1
    while h < n:
        step = h * 2
        for i in range(0, n, step):
            for j in range(i, i + h):
                u = a[j]
                v = a[j + h]
                a[j] = u + v
                a[j + h] = u - v
        h = step
    return a


def rat_recon(a: int, mod_m: int) -> tuple[int, int] | None:
    """Reconstruct rational num/den with |num|, den <= sqrt(mod_m / 2)."""
    a %= mod_m
    if a == 0:
        return 0, 1
    r0, r1 = mod_m, a
    t0, t1 = 0, 1
    bound = math.isqrt(mod_m // 2)
    while r1 > bound:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
    if t1 < 0:
        r1, t1 = -r1, -t1
    if t1 == 0 or t1 > bound or abs(r1) > bound:
        return None
    g = math.gcd(abs(r1), t1)
    num, den = r1 // g, t1 // g
    if (num * pow(den, -1, mod_m)) % mod_m != a:
        return None
    return num, den


def crt_combine(residues: list[int], moduli: list[int]) -> int:
    x = residues[0] % moduli[0]
    m = moduli[0]
    for r, p in zip(residues[1:], moduli[1:]):
        inv = pow(m % p, -1, p)
        k = ((r - x) % p) * inv % p
        x += m * k
        m *= p
    return x


def low_weight_masks(w: int, d: int) -> list[int]:
    """All nonzero masks in [1, 2^w - 1] with popcount < d."""
    masks: list[int] = []
    for k in range(1, min(d, w + 1)):
        # Gosper's hack over k-subsets of w bits
        c = (1 << k) - 1
        limit = 1 << w
        while c < limit:
            masks.append(c)
            u = c & -c
            v = c + u
            c = v + (((v ^ c) // u) >> 2)
    masks.sort()
    return masks


def build_walsh_system_stdlib(s0: int, m: int, d: int):
    w = m + 2
    k0 = 1 - s0
    if not (0 <= k0 < w):
        raise ValueError(f"Center cell k0={k0} outside window [0, {w - 1}]")
    masks = low_weight_masks(w, d)
    n_rows = len(masks)
    n_vars = (1 << m) - 1  # psi[0] = 0
    mask_to_row = {msk: i for i, msk in enumerate(masks)}
    mask0 = 1 << k0
    if mask0 not in mask_to_row:
        raise ValueError("Center spin mask missing from low-weight masks")
    row0 = mask_to_row[mask0]
    size_w = 1 << w
    step_arr = [step_window(v, m) for v in range(size_w)]
    curr_arr = [(v >> 1) & ((1 << m) - 1) for v in range(size_w)]
    # Build columns by running exact FWHT on each indicator difference (step==u) - (curr==u)
    A = [[0] * n_vars for _ in range(n_rows)]
    for v in range(size_w):
        su = step_arr[v]
        cu = curr_arr[v]
        if su == cu:
            continue
        for r_i, msk in enumerate(masks):
            chi = -1 if ((v & msk).bit_count() & 1) else 1
            if su != 0:
                A[r_i][su - 1] += chi
            if cu != 0:
                A[r_i][cu - 1] -= chi
    rhs = [0] * n_rows
    rhs[row0] = -size_w
    return masks, row0, A, rhs


def build_walsh_system_torch(s0: int, m: int, d: int, device):
    w = m + 2
    k0 = 1 - s0
    if not (0 <= k0 < w):
        raise ValueError(f"Center cell k0={k0} outside window [0, {w - 1}]")
    masks = low_weight_masks(w, d)
    n_rows = len(masks)
    n_vars = (1 << m) - 1
    mask0 = 1 << k0
    row0 = masks.index(mask0)
    size_w = 1 << w

    vs = torch.arange(size_w, device=device, dtype=torch.int64)
    step_t = torch.zeros(size_w, device=device, dtype=torch.int64)
    for j in range(m):
        l = (vs >> j) & 1
        c = (vs >> (j + 1)) & 1
        r = (vs >> (j + 2)) & 1
        step_t |= (l ^ (c | r)) << j
    curr_t = (vs >> 1) & ((1 << m) - 1)

    A = torch.zeros((n_rows, n_vars), device=device, dtype=torch.int32)
    step_nz = step_t > 0
    curr_nz = curr_t > 0
    step_idx = step_t[step_nz] - 1
    curr_idx = curr_t[curr_nz] - 1

    masks_t = torch.tensor(masks, device=device, dtype=torch.int64)
    # Chunk over masks so temporary Chi tensor stays well under 1 GB VRAM
    chunk = max(1, min(n_rows, (256 * 1024 * 1024) // max(1, size_w)))
    # Bit-count lookup for up to 18-bit integers
    pop_lut = torch.tensor([i.bit_count() & 1 for i in range(size_w)], device=device, dtype=torch.int8)
    for start in range(0, n_rows, chunk):
        end = min(n_rows, start + chunk)
        mt = masks_t[start:end, None]
        parity = pop_lut[(mt & vs[None, :]).to(torch.int64)]
        chi = (1 - 2 * parity).to(torch.int32)  # (c, size_w)
        # Accumulate into A[start:end, :] via index_add_
        if step_idx.numel() > 0:
            A[start:end].index_add_(1, step_idx, chi[:, step_nz])
        if curr_idx.numel() > 0:
            A[start:end].index_add_(1, curr_idx, -chi[:, curr_nz])
        del mt, parity, chi

    rhs = torch.zeros(n_rows, device=device, dtype=torch.int64)
    rhs[row0] = -size_w
    return masks, row0, A, rhs


def mod_rref_stdlib(A: list[list[int]], rhs: list[int], mod_p: int):
    n_rows = len(A)
    n_vars = len(A[0])
    mat = [[x % mod_p for x in row] + [rhs[i] % mod_p] for i, row in enumerate(A)]
    row_origin = list(range(n_rows))
    piv_cols: list[int] = []
    piv_rows: list[int] = []
    r = 0
    for col in range(n_vars):
        piv = None
        for i in range(r, n_rows):
            if mat[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        if piv != r:
            mat[r], mat[piv] = mat[piv], mat[r]
            row_origin[r], row_origin[piv] = row_origin[piv], row_origin[r]
        inv = pow(mat[r][col], -1, mod_p)
        mat[r] = [(x * inv) % mod_p for x in mat[r]]
        piv_row = mat[r]
        for i in range(n_rows):
            if i != r and mat[i][col] != 0:
                f = mat[i][col]
                mi = mat[i]
                for j in range(col, n_vars + 1):
                    mi[j] = (mi[j] - f * piv_row[j]) % mod_p
        piv_cols.append(col)
        piv_rows.append(row_origin[r])
        r += 1
    infeasible_row = None
    for i in range(r, n_rows):
        if mat[i][n_vars] != 0:
            infeasible_row = row_origin[i]
            break
    return {
        "rank": len(piv_cols),
        "piv_cols": piv_cols,
        "piv_rows": piv_rows,
        "infeasible": infeasible_row is not None,
        "infeasible_row": infeasible_row,
        "rref": mat,
    }


def mod_rref_torch(A_i32, rhs_i64, mod_p: int, need_rref: bool = True):
    """Exact Gaussian elimination mod a 31-bit prime P in signed int64 on GPU/CPU."""
    device = A_i32.device
    n_rows, n_vars = A_i32.shape
    mat = torch.empty((n_rows, n_vars + 1), device=device, dtype=torch.int64)
    mat[:, :n_vars] = torch.remainder(A_i32.to(torch.int64), mod_p)
    mat[:, n_vars] = torch.remainder(rhs_i64, mod_p)
    row_origin = list(range(n_rows))
    piv_cols: list[int] = []
    piv_rows: list[int] = []
    r = 0
    for col in range(n_vars):
        col_slice = mat[r:, col]
        nz = torch.nonzero(col_slice, as_tuple=False)
        if nz.numel() == 0:
            continue
        piv = r + int(nz[0, 0].item())
        if piv != r:
            tmp = mat[r].clone()
            mat[r] = mat[piv]
            mat[piv] = tmp
            row_origin[r], row_origin[piv] = row_origin[piv], row_origin[r]
        inv = pow(int(mat[r, col].item()), -1, mod_p)
        mat[r, col:] = (mat[r, col:] * inv) % mod_p
        # Eliminate col from all other rows (or only below if not need_rref)
        if need_rref:
            factors = mat[:, col].clone()
            factors[r] = 0
        else:
            factors = torch.zeros(n_rows, device=device, dtype=torch.int64)
            if r + 1 < n_rows:
                factors[r + 1:] = mat[r + 1:, col]
        mask = factors != 0
        if bool(mask.any().item()):
            neg_f = (mod_p - factors[mask]).unsqueeze(1)
            mat[mask, col:] = (mat[mask, col:] + neg_f * mat[r, col:].unsqueeze(0)) % mod_p
        piv_cols.append(col)
        piv_rows.append(row_origin[r])
        r += 1
        if r >= n_rows:
            break
    infeasible_row = None
    if r < n_rows:
        nz_rhs = torch.nonzero(mat[r:, n_vars], as_tuple=False)
        if nz_rhs.numel() > 0:
            infeasible_row = row_origin[r + int(nz_rhs[0, 0].item())]
    return {
        "rank": len(piv_cols),
        "piv_cols": piv_cols,
        "piv_rows": piv_rows,
        "infeasible": infeasible_row is not None,
        "infeasible_row": infeasible_row,
        "rref": mat if need_rref else None,
    }


def mod_solve_square_stdlib(B: list[list[int]], y: list[int], mod_p: int) -> list[int]:
    n = len(B)
    mat = [[x % mod_p for x in row] + [y[i] % mod_p] for i, row in enumerate(B)]
    for col in range(n):
        piv = None
        for i in range(col, n):
            if mat[i][col] != 0:
                piv = i
                break
        if piv is None:
            raise ValueError("Singular square subsystem mod P")
        if piv != col:
            mat[col], mat[piv] = mat[piv], mat[col]
        inv = pow(mat[col][col], -1, mod_p)
        mat[col] = [(x * inv) % mod_p for x in mat[col]]
        pr = mat[col]
        for i in range(n):
            if i != col and mat[i][col] != 0:
                f = mat[i][col]
                mi = mat[i]
                for j in range(col, n + 1):
                    mi[j] = (mi[j] - f * pr[j]) % mod_p
    return [mat[i][n] for i in range(n)]


def mod_solve_square_torch(B_i32, y_i64, mod_p: int) -> list[int]:
    device = B_i32.device
    n = B_i32.shape[0]
    mat = torch.empty((n, n + 1), device=device, dtype=torch.int64)
    mat[:, :n] = torch.remainder(B_i32.to(torch.int64), mod_p)
    mat[:, n] = torch.remainder(y_i64, mod_p)
    for col in range(n):
        nz = torch.nonzero(mat[col:, col], as_tuple=False)
        if nz.numel() == 0:
            raise ValueError("Singular square subsystem mod P")
        piv = col + int(nz[0, 0].item())
        if piv != col:
            tmp = mat[col].clone()
            mat[col] = mat[piv]
            mat[piv] = tmp
        inv = pow(int(mat[col, col].item()), -1, mod_p)
        mat[col, col:] = (mat[col, col:] * inv) % mod_p
        factors = mat[:, col].clone()
        factors[col] = 0
        mask = factors != 0
        if bool(mask.any().item()):
            neg_f = (mod_p - factors[mask]).unsqueeze(1)
            mat[mask, col:] = (mat[mask, col:] + neg_f * mat[col, col:].unsqueeze(0)) % mod_p
    return [int(x) for x in mat[:, n].cpu().tolist()]


def compute_farkas_cert_stdlib(A, rhs, piv_rows, piv_cols, bad_row, mod_p: int):
    """Solve A_sub^T * y = 0 mod P with y[bad_row] = 1 to certify rhs inconsistency."""
    sel_rows = piv_rows + [bad_row]
    B = [[A[r][c] for r in piv_rows] for c in piv_cols]
    y_rhs = [(-A[bad_row][c]) % mod_p for c in piv_cols]
    y_piv = mod_solve_square_stdlib(B, y_rhs, mod_p)
    y_full = {r: v for r, v in zip(piv_rows, y_piv) if v != 0}
    y_full[bad_row] = 1
    dot_rhs = sum(v * rhs[r] for r, v in y_full.items()) % mod_p
    ok_a = True
    n_vars = len(A[0])
    for c in range(n_vars):
        if sum(v * A[r][c] for r, v in y_full.items()) % mod_p != 0:
            ok_a = False
            break
    return {
        "prime": mod_p,
        "support_size": len(y_full),
        "dot_rhs_mod_p": dot_rhs,
        "verified_AT_y_zero": ok_a,
        "verified_infeasible": ok_a and (dot_rhs != 0),
    }


def compute_farkas_cert_torch(A_i32, rhs_i64, piv_rows, piv_cols, bad_row, mod_p: int):
    device = A_i32.device
    pr_t = torch.tensor(piv_rows, device=device, dtype=torch.int64)
    pc_t = torch.tensor(piv_cols, device=device, dtype=torch.int64)
    B = A_i32.index_select(0, pr_t).index_select(1, pc_t).T.contiguous()
    y_rhs = (-A_i32[bad_row].index_select(0, pc_t).to(torch.int64)) % mod_p
    y_piv = mod_solve_square_torch(B, y_rhs, mod_p)
    y_vec = torch.zeros(A_i32.shape[0], device=device, dtype=torch.int64)
    y_vec[pr_t] = torch.tensor(y_piv, device=device, dtype=torch.int64)
    y_vec[bad_row] = 1
    # Check A^T y == 0 mod P in chunks to avoid overflow
    ok_a = True
    nz_rows = torch.nonzero(y_vec, as_tuple=False).squeeze(1)
    y_nz = y_vec.index_select(0, nz_rows)
    A_nz = A_i32.index_select(0, nz_rows)
    acc = torch.zeros(A_i32.shape[1], device=device, dtype=torch.int64)
    for k in range(0, nz_rows.numel(), 256):
        end = min(nz_rows.numel(), k + 256)
        prod = torch.remainder(A_nz[k:end].to(torch.int64), mod_p) * y_nz[k:end].unsqueeze(1)
        acc = (acc + prod.sum(dim=0)) % mod_p
    ok_a = bool((acc == 0).all().item())
    dot_rhs = int(((torch.remainder(rhs_i64, mod_p) * y_vec) % mod_p).sum().item() % mod_p)
    return {
        "prime": mod_p,
        "support_size": int(nz_rows.numel()),
        "dot_rhs_mod_p": dot_rhs,
        "verified_AT_y_zero": ok_a,
        "verified_infeasible": ok_a and (dot_rhs != 0),
    }


def eval_score_exact(s0: int, m: int, d: int, S_int: int, psi_int: list[int]) -> dict:
    """Independently verify exact integer Walsh potential via full big-int FWHT."""
    w = m + 2
    k0 = 1 - s0
    size_w = 1 << w
    O = [0] * size_w
    for v in range(size_w):
        spin0 = -1 if ((v >> k0) & 1) else 1
        su = step_window(v, m)
        cu = (v >> 1) & ((1 << m) - 1)
        O[v] = S_int * spin0 + psi_int[su] - psi_int[cu]
    hat = fwht_exact(O)
    low_nz = 0
    for msk in range(size_w):
        if msk.bit_count() < d and hat[msk] != 0:
            low_nz += 1
    l2_num = sum(x * x for x in O)
    l2_norm = math.sqrt(l2_num / size_w) / S_int
    linf_norm = max(abs(x) for x in O) / S_int
    osc_psi = (max(psi_int) - min(psi_int)) / S_int
    l1_spec = sum(abs(x) for x in hat) / (size_w * S_int)
    return {
        "verified_all_low_zero": (low_nz == 0),
        "low_nonzero_count": low_nz,
        "S_int": S_int,
        "osc_int": max(psi_int) - min(psi_int),
        "min_psi_int": min(psi_int),
        "max_psi_int": max(psi_int),
        "l2_over_S": l2_norm,
        "linf_over_S": linf_norm,
        "osc_over_S": osc_psi,
        "spectral_l1_over_S": l1_spec,
    }


def extract_int_solution_stdlib(s0, m, d, A, rhs, piv_rows, piv_cols, free_cols, psi_float_opt=None):
    n_vars = len(A[0])
    B = [[A[r][c] for c in piv_cols] for r in piv_rows]
    candidates = [(1, [0] * len(free_cols))]
    if psi_float_opt is not None:
        for K in (1, 2, 4, 8, 12, 16, 24):
            candidates.append((K, [int(round(K * psi_float_opt[c])) for c in free_cols]))

    best = None
    best_psi = None
    for K, fvals in candidates:
        y_int = []
        for r in piv_rows:
            val = K * rhs[r] - sum(A[r][fc] * fv for fc, fv in zip(free_cols, fvals))
            y_int.append(val)
        res_by_prime = [mod_solve_square_stdlib(B, y_int, p) for p in PRIMES]
        mod_all = math.prod(PRIMES)
        piv_rats = []
        ok = True
        for i in range(len(piv_cols)):
            x = crt_combine([res_by_prime[pi][i] for pi in range(len(PRIMES))], PRIMES)
            rr = rat_recon(x, mod_all)
            if rr is None:
                ok = False
                break
            piv_rats.append(rr)
        if not ok:
            continue
        lcm_den = 1
        for _, den in piv_rats:
            lcm_den = math.lcm(lcm_den, den)
        S_raw = K * lcm_den
        psi_raw = [0] * (n_vars + 1)
        for col_i, (num, den) in zip(piv_cols, piv_rats):
            psi_raw[col_i + 1] = num * (lcm_den // den)
        for fc, fv in zip(free_cols, fvals):
            psi_raw[fc + 1] = fv * lcm_den
        # Shift psi so min+max is centered, reduce gcd(S, all diffs)
        lo, hi = min(psi_raw), max(psi_raw)
        shift = (lo + hi) // 2
        psi_c = [x - shift for x in psi_raw]
        g = S_raw
        for x in psi_c:
            g = math.gcd(g, abs(x))
        S_int = S_raw // g
        psi_int = [x // g for x in psi_c]
        ev = eval_score_exact(s0, m, d, S_int, psi_int)
        if ev["verified_all_low_zero"]:
            score = (ev["osc_int"], ev["S_int"], ev["osc_over_S"])
            if best is None or score < (best["osc_int"], best["S_int"], best["osc_over_S"]):
                best = ev
                best_psi = psi_int
    return best, best_psi


def compute_float_opt_torch(s0: int, m: int, A_i32, rhs_i64, piv_rows, piv_cols, free_cols):
    """Compute min-L2 and IRLS min-Linf continuous solution on GPU/CPU in float64."""
    device = A_i32.device
    w = m + 2
    k0 = 1 - s0
    size_w = 1 << w
    n_vars = A_i32.shape[1]

    # Build continuous constraints on pivot rows (full row rank)
    pr_t = torch.tensor(piv_rows, device=device, dtype=torch.int64)
    A_f = A_i32.index_select(0, pr_t).to(torch.float64)
    b_f = rhs_i64.index_select(0, pr_t).to(torch.float64)
    # Solve minimum-norm psi (proxy for low L2 score; also refine in nullspace for exact O L2)
    sol_lstsq = torch.linalg.lstsq(A_f, b_f).solution
    # Nullspace optimization for exact L2 norm of O = spin0 + (step - curr) psi
    res_l2 = float(torch.linalg.norm(A_f @ sol_lstsq - b_f).item() / max(1.0, float(torch.linalg.norm(b_f).item())))

    # Evaluate exact O for sol_lstsq
    vs = torch.arange(size_w, device=device, dtype=torch.int64)
    step_t = torch.zeros(size_w, device=device, dtype=torch.int64)
    for j in range(m):
        step_t |= (((vs >> j) & 1) ^ (((vs >> (j + 1)) & 1) | ((vs >> (j + 2)) & 1))) << j
    curr_t = (vs >> 1) & ((1 << m) - 1)
    spin0 = torch.where(((vs >> k0) & 1) == 1, -1.0, 1.0).to(torch.float64)

    psi_full = torch.zeros(n_vars + 1, device=device, dtype=torch.float64)
    psi_full[1:] = sol_lstsq
    O_init = spin0 + psi_full[step_t] - psi_full[curr_t]
    l2_init = float(torch.sqrt(torch.mean(O_init * O_init)).item())
    linf_init = float(torch.max(torch.abs(O_init)).item())
    osc_init = float((torch.max(psi_full) - torch.min(psi_full)).item())

    psi_best = sol_lstsq.clone()
    best_stats = {
        "lstsq_rel_residual": res_l2,
        "psi_minnorm_l2_over_S": l2_init,
        "psi_minnorm_linf_over_S": linf_init,
        "psi_minnorm_osc_over_S": osc_init,
    }

    # If nullity is manageable (<= 600), optimize exact L2 of O directly on the nullspace
    nullity = len(free_cols)
    if 0 < nullity <= 600:
        pc_t = torch.tensor(piv_cols, device=device, dtype=torch.int64)
        fc_t = torch.tensor(free_cols, device=device, dtype=torch.int64)
        B = A_f.index_select(1, pc_t)
        F = A_f.index_select(1, fc_t)
        # Basis columns Z: Z[free] = I, Z[piv] = -B^{-1} F
        RHS_Z = torch.cat([b_f.unsqueeze(1), -F], dim=1)
        SOL_Z = torch.linalg.solve(B, RHS_Z)
        x0 = torch.zeros(n_vars + 1, device=device, dtype=torch.float64)
        x0[1 + pc_t] = SOL_Z[:, 0]
        O0 = spin0 + x0[step_t] - x0[curr_t]

        # Build action matrix M = (step - curr) Z of shape (size_w, nullity)
        M = torch.zeros((size_w, nullity), device=device, dtype=torch.float64)
        Z = torch.zeros((n_vars + 1, nullity), device=device, dtype=torch.float64)
        Z[1 + pc_t] = SOL_Z[:, 1:]
        Z[1 + fc_t] = torch.eye(nullity, device=device, dtype=torch.float64)
        M = Z[step_t] - Z[curr_t]

        # Min-L2 of O0 + M * alpha
        alpha_l2 = torch.linalg.lstsq(M, -O0).solution
        O_l2 = O0 + M @ alpha_l2
        psi_l2 = x0 + Z @ alpha_l2
        best_stats["opt_l2_over_S"] = float(torch.sqrt(torch.mean(O_l2 * O_l2)).item())
        best_stats["opt_l2_linf_over_S"] = float(torch.max(torch.abs(O_l2)).item())
        best_stats["opt_l2_osc_over_S"] = float((torch.max(psi_l2) - torch.min(psi_l2)).item())
        psi_best = psi_l2[1:].clone()

        # Quick damped IRLS (weighted L2 up to p=64) to shrink oscillation / L_inf
        alpha = alpha_l2.clone()
        for _ in range(12):
            O_cur = O0 + M @ alpha
            wt = torch.pow(torch.abs(O_cur) + 1e-4, 2.0)
            wt = wt / torch.mean(wt)
            sw = torch.sqrt(wt).unsqueeze(1)
            alpha_new = torch.linalg.lstsq(M * sw, -O0 * sw.squeeze(1)).solution
            alpha = 0.5 * alpha + 0.5 * alpha_new
        O_inf = O0 + M @ alpha
        psi_inf = x0 + Z @ alpha
        best_stats["irls_l2_over_S"] = float(torch.sqrt(torch.mean(O_inf * O_inf)).item())
        best_stats["irls_linf_over_S"] = float(torch.max(torch.abs(O_inf)).item())
        best_stats["irls_osc_over_S"] = float((torch.max(psi_inf) - torch.min(psi_inf)).item())
        if best_stats["irls_osc_over_S"] < best_stats["opt_l2_osc_over_S"]:
            psi_best = psi_inf[1:].clone()
        del B, F, RHS_Z, SOL_Z, M, Z

    del A_f, b_f, vs, step_t, curr_t, spin0, psi_full, O_init
    return [float(x) for x in psi_best.cpu().tolist()], best_stats


def extract_int_solution_torch(s0, m, d, A_i32, rhs_i64, piv_rows, piv_cols, free_cols, psi_float_opt=None):
    device = A_i32.device
    n_vars = A_i32.shape[1]
    pr_t = torch.tensor(piv_rows, device=device, dtype=torch.int64)
    pc_t = torch.tensor(piv_cols, device=device, dtype=torch.int64)
    B = A_i32.index_select(0, pr_t).index_select(1, pc_t).contiguous()
    A_pr = A_i32.index_select(0, pr_t)
    rhs_pr = rhs_i64.index_select(0, pr_t)
    fc_t = torch.tensor(free_cols, device=device, dtype=torch.int64) if free_cols else None
    A_fr = A_pr.index_select(1, fc_t) if fc_t is not None else None

    candidates = [(1, [0] * len(free_cols))]
    if psi_float_opt is not None:
        k_list = (1, 2, 4, 8, 12, 16, 24) if len(piv_cols) <= 1000 else (1, 2, 4)
        for K in k_list:
            candidates.append((K, [int(round(K * psi_float_opt[c])) for c in free_cols]))

    best = None
    best_psi = None
    for K, fvals in candidates:
        y = K * rhs_pr.clone()
        if A_fr is not None and len(fvals) > 0:
            fv_t = torch.tensor(fvals, device=device, dtype=torch.int64)
            y = y - (A_fr.to(torch.int64) * fv_t.unsqueeze(0)).sum(dim=1)
        res_by_prime: list[list[int]] = []
        used_primes: list[int] = []
        piv_rats = None
        # Try 8 primes (~248-bit CRT) first, escalating to 24 primes (~744-bit) only if needed
        for target_n in (8, len(PRIMES)):
            while len(used_primes) < target_n:
                p = PRIMES[len(used_primes)]
                res_by_prime.append(mod_solve_square_torch(B, y, p))
                used_primes.append(p)
            mod_cur = math.prod(used_primes)
            cand_rats = []
            ok = True
            for i in range(len(piv_cols)):
                x = crt_combine([res_by_prime[pi][i] for pi in range(len(used_primes))], used_primes)
                rr = rat_recon(x, mod_cur)
                if rr is None:
                    ok = False
                    break
                cand_rats.append(rr)
            if ok:
                piv_rats = cand_rats
                break
        if piv_rats is None:
            continue
        lcm_den = 1
        for _, den in piv_rats:
            lcm_den = math.lcm(lcm_den, den)
        if lcm_den > 10**150:
            continue
        S_raw = K * lcm_den
        psi_raw = [0] * (n_vars + 1)
        for col_i, (num, den) in zip(piv_cols, piv_rats):
            psi_raw[col_i + 1] = num * (lcm_den // den)
        for fc, fv in zip(free_cols, fvals):
            psi_raw[fc + 1] = fv * lcm_den
        lo, hi = min(psi_raw), max(psi_raw)
        shift = (lo + hi) // 2
        psi_c = [x - shift for x in psi_raw]
        g = S_raw
        for x in psi_c:
            g = math.gcd(g, abs(x))
        S_int = S_raw // g
        psi_int = [x // g for x in psi_c]
        ev = eval_score_exact(s0, m, d, S_int, psi_int)
        if ev["verified_all_low_zero"]:
            score = (ev["osc_int"], ev["S_int"], ev["osc_over_S"])
            if best is None or score < (best["osc_int"], best["S_int"], best["osc_over_S"]):
                best = ev
                best_psi = psi_int
    return best, best_psi


def solve_small_int_milp_scipy(
    s0: int, m: int, d: int, A_piv_np, rhs_piv_np, max_S: int = 16, time_limit: float = 45.0
):
    """Search for a minimal-oscillation exact integer potential via HiGHS MILP.

    Variables: [psi_1 .. psi_{n_vars}, S, lo, hi] with psi_0 = 0, 1 <= S <= max_S,
    lo <= 0 <= hi, lo <= psi_u <= hi, and A_piv @ psi - rhs_piv * S = 0.
    """
    if scipy_opt is None or scipy_sparse is None or np is None:
        return None, None, {"status": "scipy_unavailable"}
    n_rows, n_vars = A_piv_np.shape
    # Column indices: 0..n_vars-1 = psi, n_vars = S, n_vars+1 = lo, n_vars+2 = hi
    n_tot = n_vars + 3
    idx_S = n_vars
    idx_lo = n_vars + 1
    idx_hi = n_vars + 2

    c = np.zeros(n_tot, dtype=np.float64)
    c[idx_hi] = 1.0
    c[idx_lo] = -1.0
    c[idx_S] = 0.01

    lb = np.full(n_tot, -10000.0, dtype=np.float64)
    ub = np.full(n_tot, 10000.0, dtype=np.float64)
    lb[idx_S] = 1.0
    ub[idx_S] = float(max_S)
    ub[idx_lo] = 0.0
    lb[idx_hi] = 0.0

    integrality = np.ones(n_tot, dtype=np.int8)

    # Equality constraints: A_piv @ psi - rhs_piv * S = 0
    eq_rows = []
    eq_cols = []
    eq_vals = []
    nz_r, nz_c = np.nonzero(A_piv_np)
    eq_rows.append(nz_r)
    eq_cols.append(nz_c)
    eq_vals.append(A_piv_np[nz_r, nz_c].astype(np.float64))
    rhs_nz = np.nonzero(rhs_piv_np)[0]
    eq_rows.append(rhs_nz)
    eq_cols.append(np.full(rhs_nz.shape, idx_S, dtype=np.int64))
    eq_vals.append(-rhs_piv_np[rhs_nz].astype(np.float64))

    # Bound constraints:
    #   lo - psi_u <= 0   (rows n_rows .. n_rows + n_vars - 1)
    #   psi_u - hi <= 0   (rows n_rows + n_vars .. n_rows + 2*n_vars - 1)
    u_idx = np.arange(n_vars, dtype=np.int64)
    lo_r = n_rows + u_idx
    hi_r = n_rows + n_vars + u_idx
    rows_all = np.concatenate(eq_rows + [lo_r, lo_r, hi_r, hi_r])
    cols_all = np.concatenate(eq_cols + [np.full(n_vars, idx_lo), u_idx, u_idx, np.full(n_vars, idx_hi)])
    vals_all = np.concatenate(eq_vals + [np.ones(n_vars), -np.ones(n_vars), np.ones(n_vars), -np.ones(n_vars)])
    M = scipy_sparse.csc_matrix((vals_all, (rows_all, cols_all)), shape=(n_rows + 2 * n_vars, n_tot))

    c_lb = np.full(n_rows + 2 * n_vars, -np.inf, dtype=np.float64)
    c_ub = np.zeros(n_rows + 2 * n_vars, dtype=np.float64)
    c_lb[:n_rows] = 0.0

    t0 = time.time()
    try:
        res = scipy_opt.milp(
            c=c,
            integrality=integrality,
            bounds=scipy_opt.Bounds(lb, ub),
            constraints=scipy_opt.LinearConstraint(M, c_lb, c_ub),
            options={"time_limit": time_limit, "disp": False},
        )
    except Exception as exc:
        return None, None, {"status": "milp_error", "error": str(exc), "sec": round(time.time() - t0, 3)}

    info = {
        "status": "ok" if res.success else f"status_{res.status}",
        "message": str(getattr(res, "message", "")),
        "sec": round(time.time() - t0, 3),
    }
    if res.x is None:
        return None, None, info
    S_raw = int(round(float(res.x[idx_S])))
    if S_raw < 1:
        info["status"] = "invalid_S"
        return None, None, info
    psi_raw = [0] + [int(round(float(x))) for x in res.x[:n_vars]]
    lo, hi = min(psi_raw), max(psi_raw)
    shift = (lo + hi) // 2
    psi_c = [x - shift for x in psi_raw]
    g = S_raw
    for x in psi_c:
        g = math.gcd(g, abs(x))
    S_int = S_raw // g
    psi_int = [x // g for x in psi_c]
    ev = eval_score_exact(s0, m, d, S_int, psi_int)
    if ev["verified_all_low_zero"]:
        info["verified"] = True
        return ev, psi_int, info
    info["verified"] = False
    info["low_nonzero_count"] = ev["low_nonzero_count"]
    return None, None, info


def run_walsh_window(d: int, s0: int, m: int, out_dir: Path, use_torch: bool, device) -> dict:
    t0 = time.time()
    w = m + 2
    rec = {
        "order_d": d,
        "s0": s0,
        "m": m,
        "window": [s0 - 1, s0 + m],
        "window_width": w,
        "n_vars": (1 << m) - 1,
        "backend": "torch:" + str(device) if use_torch else "stdlib",
    }
    print(f"[walsh] d={d} psi=[{s0},{s0+m-1}] obs=[{s0-1},{s0+m}] m={m} backend={rec['backend']}", flush=True)
    if use_torch:
        masks, row0, A, rhs = build_walsh_system_torch(s0, m, d, device)
        rec["n_rows"] = len(masks)
        t_asm = time.time() - t0
        r1 = mod_rref_torch(A, rhs, PRIMES[0], need_rref=False)
        r2 = mod_rref_torch(A, rhs, PRIMES[1], need_rref=False)
        rec["rank_p1"] = r1["rank"]
        rec["rank_p2"] = r2["rank"]
        rec["nullity"] = rec["n_vars"] - r1["rank"]
        rec["infeasible_p1"] = r1["infeasible"]
        rec["infeasible_p2"] = r2["infeasible"]
        rec["assembly_sec"] = round(t_asm, 3)
        if r1["rank"] != r2["rank"] or r1["infeasible"] != r2["infeasible"]:
            rec["status"] = "prime_mismatch"
        elif r1["infeasible"]:
            rec["status"] = "infeasible"
            rec["farkas_cert"] = compute_farkas_cert_torch(
                A, rhs, r1["piv_rows"], r1["piv_cols"], r1["infeasible_row"], PRIMES[0]
            )
        else:
            rec["status"] = "feasible"
            piv_set = set(r1["piv_cols"])
            free_cols = [c for c in range(rec["n_vars"]) if c not in piv_set]
            psi_f = None
            if w <= 16:
                try:
                    psi_f, fstats = compute_float_opt_torch(s0, m, A, rhs, r1["piv_rows"], r1["piv_cols"], free_cols)
                    rec["float_opt"] = fstats
                except RuntimeError as exc:
                    rec["float_opt_error"] = str(exc)
                    if torch.cuda.is_available():
                        torch.cuda.empty_cache()
            if len(r1["piv_cols"]) <= 5000 and w <= 14:
                best, best_psi = extract_int_solution_torch(
                    s0, m, d, A, rhs, r1["piv_rows"], r1["piv_cols"], free_cols, psi_f
                )
                # Also try HiGHS MILP for minimal-oscillation small-integer potential
                if np is not None and scipy_opt is not None and rec["n_vars"] <= 2048:
                    pr_t = torch.tensor(r1["piv_rows"], device=device, dtype=torch.int64)
                    A_pr_np = A.index_select(0, pr_t).cpu().numpy()
                    rhs_pr_np = rhs.index_select(0, pr_t).cpu().numpy()
                    milp_ev, milp_psi, milp_info = solve_small_int_milp_scipy(
                        s0, m, d, A_pr_np, rhs_pr_np, max_S=16, time_limit=45.0
                    )
                    rec["milp_info"] = milp_info
                    if milp_ev is not None:
                        if best is None or (milp_ev["osc_int"], milp_ev["S_int"]) < (best["osc_int"], best["S_int"]):
                            best, best_psi = milp_ev, milp_psi
                            rec["int_cert_source"] = "milp"
                if best is not None:
                    rec.setdefault("int_cert_source", "crt")
                    rec["int_cert"] = best
                    if len(best_psi) <= 4096:
                        rec["psi_int_file"] = f"walsh_d{d}_s{s0}_m{m}_psi.json"
                        (out_dir / rec["psi_int_file"]).write_text(json.dumps({
                            "order_d": d, "s0": s0, "m": m,
                            "source": rec["int_cert_source"],
                            "S_int": best["S_int"], "psi_int": best_psi,
                        }))
        del A, rhs
        if torch.cuda.is_available():
            torch.cuda.empty_cache()
    else:
        masks, row0, A, rhs = build_walsh_system_stdlib(s0, m, d)
        rec["n_rows"] = len(masks)
        rec["assembly_sec"] = round(time.time() - t0, 3)
        r1 = mod_rref_stdlib(A, rhs, PRIMES[0])
        r2 = mod_rref_stdlib(A, rhs, PRIMES[1])
        rec["rank_p1"] = r1["rank"]
        rec["rank_p2"] = r2["rank"]
        rec["nullity"] = rec["n_vars"] - r1["rank"]
        rec["infeasible_p1"] = r1["infeasible"]
        rec["infeasible_p2"] = r2["infeasible"]
        if r1["rank"] != r2["rank"] or r1["infeasible"] != r2["infeasible"]:
            rec["status"] = "prime_mismatch"
        elif r1["infeasible"]:
            rec["status"] = "infeasible"
            rec["farkas_cert"] = compute_farkas_cert_stdlib(
                A, rhs, r1["piv_rows"], r1["piv_cols"], r1["infeasible_row"], PRIMES[0]
            )
        else:
            rec["status"] = "feasible"
            piv_set = set(r1["piv_cols"])
            free_cols = [c for c in range(rec["n_vars"]) if c not in piv_set]
            best, best_psi = extract_int_solution_stdlib(
                s0, m, d, A, rhs, r1["piv_rows"], r1["piv_cols"], free_cols, None
            )
            if best is not None:
                rec["int_cert"] = best
                rec["psi_int_file"] = f"walsh_d{d}_s{s0}_m{m}_psi.json"
                (out_dir / rec["psi_int_file"]).write_text(json.dumps({
                    "order_d": d, "s0": s0, "m": m,
                    "S_int": best["S_int"], "psi_int": best_psi,
                }))
    rec["elapsed_sec"] = round(time.time() - t0, 3)
    print(f"[walsh] done d={d} m={m} status={rec['status']} rank={rec.get('rank_p1')}/{rec['n_rows']} "
          f"nullity={rec.get('nullity')} sec={rec['elapsed_sec']}", flush=True)
    return rec


# ---------------------------------------------------------------------------
# Part 2: Two-column eastern-strip subset DFA & super-eigenvector certificates
# ---------------------------------------------------------------------------

def build_strip_dfa(W: int, max_states: int = 250000) -> dict:
    """Build exact eastern-strip subset DFA for width W cells (W-1 tail bits in u).

    State S is a bitmask over tails u in {0 .. 2^(W-1) - 1} representing x_{a+2..a+W}.
    Given current center bit b = x_{a+1} and OR output o = b | x_{a+2}, each tail u
    consistent with o expands over x_{a+W+1} in {0, 1} into next tails u_next.
    """
    t0 = time.time()
    k = W - 1
    n_tails = 1 << k
    tail_mask = n_tails - 1
    # Byte-chunk lookup tables for fast transition computation even at k = 7 (128 tails)
    n_bytes = max(1, (n_tails + 7) // 8)
    pairs = [(0, 0), (0, 1), (1, 1)]
    single_trans = {bo: [0] * n_tails for bo in pairs}
    for b, o in pairs:
        for u in range(n_tails):
            if (b | (u & 1)) != o:
                continue
            nxt_mask = 0
            for ext in (0, 1):
                # x_0 = b, x_1..x_k = u, x_{k+1} = ext
                full = b | (u << 1) | (ext << (k + 1))
                nu = 0
                for j in range(k):
                    nu |= rule30((full >> j) & 1, (full >> (j + 1)) & 1, (full >> (j + 2)) & 1) << j
                nxt_mask |= 1 << nu
            single_trans[(b, o)][u] = nxt_mask

    byte_tables = {}
    for bo in pairs:
        tbls = []
        st = single_trans[bo]
        for bi in range(n_bytes):
            base = bi * 8
            tbl = [0] * 256
            for byte_val in range(1, 256):
                acc = 0
                bv = byte_val
                while bv:
                    lsb = bv & -bv
                    bit = lsb.bit_length() - 1
                    if base + bit < n_tails:
                        acc |= st[base + bit]
                    bv ^= lsb
                tbl[byte_val] = acc
            tbls.append(tbl)
        byte_tables[bo] = tbls

    def step_subset(s_mask: int, bo: tuple[int, int]) -> int:
        if n_bytes == 1:
            return byte_tables[bo][0][s_mask]
        acc = 0
        tbls = byte_tables[bo]
        m_cur = s_mask
        bi = 0
        while m_cur:
            bv = m_cur & 0xFF
            if bv:
                acc |= tbls[bi][bv]
            m_cur >>= 8
            bi += 1
        return acc

    start_state = (1 << n_tails) - 1
    idx = {start_state: 0}
    states = [start_state]
    trans: list[list[int]] = []
    q = deque([start_state])
    capped = False
    while q:
        s = q.popleft()
        row = []
        for bo in pairs:
            ns = step_subset(s, bo)
            if ns == 0:
                row.append(-1)
            else:
                ni = idx.get(ns)
                if ni is None:
                    if len(states) >= max_states:
                        capped = True
                        row.append(-1)
                        continue
                    ni = len(states)
                    idx[ns] = ni
                    states.append(ns)
                    q.append(ns)
                row.append(ni)
        trans.append(row)
        if capped:
            break
    return {
        "W": W,
        "n_tails": n_tails,
        "n_states": len(states),
        "capped": capped,
        "states": states,
        "trans": trans,
        "build_sec": round(time.time() - t0, 3),
    }


def minimize_strip_dfa(trans: list[list[int]]) -> list[list[int]]:
    """Moore partition refinement minimizing a 3-letter partial DFA (all states accepting).

    Preserves the exact accepted language, Perron-Frobenius root, and super-eigenvectors.
    Start state 0 stays mapped to class 0.
    """
    n = len(trans)
    if n <= 1:
        return [list(r) for r in trans]
    # Initial partition by alive transition pattern
    sig_to_cls: dict[tuple[int, ...], int] = {}
    cls = [0] * n
    for i, row in enumerate(trans):
        sig = tuple(0 if j < 0 else 1 for j in row)
        cid = sig_to_cls.get(sig)
        if cid is None:
            cid = len(sig_to_cls)
            sig_to_cls[sig] = cid
        cls[i] = cid
    n_cls = len(sig_to_cls)
    while True:
        new_sig: dict[tuple[int, ...], int] = {}
        new_cls = [0] * n
        for i, row in enumerate(trans):
            sig = tuple(-1 if j < 0 else cls[j] for j in row)
            cid = new_sig.get(sig)
            if cid is None:
                cid = len(new_sig)
                new_sig[sig] = cid
            new_cls[i] = cid
        if len(new_sig) == n_cls:
            break
        cls = new_cls
        n_cls = len(new_sig)
    # Ensure start state 0 maps to class 0
    c0 = cls[0]
    if c0 != 0:
        swap = list(range(n_cls))
        swap[0], swap[c0] = c0, 0
        cls = [swap[x] for x in cls]
    min_trans: list[list[int]] = [[-1, -1, -1] for _ in range(n_cls)]
    filled = [False] * n_cls
    for i, row in enumerate(trans):
        ci = cls[i]
        if not filled[ci]:
            min_trans[ci] = [-1 if j < 0 else cls[j] for j in row]
            filled[ci] = True
    return min_trans


def certify_strip_eigenvector(
    dfa: dict, max_q: int = 10000, use_torch: bool = False, device=None, out_dir: Path | None = None
) -> dict:
    """Minimize the DFA, compute Perron root rho, and certify 24-bit integer w with Q*(T w) <= P*w."""
    t0 = time.time()
    W = dfa["W"]
    raw_n = dfa["n_states"]
    out = {
        "W": W,
        "n_tails": dfa["n_tails"],
        "raw_states": raw_n,
        "n_states": raw_n,
        "capped": dfa["capped"],
        "build_sec": dfa["build_sec"],
    }
    if dfa["capped"]:
        out["status"] = "state_cap_reached"
        return out

    trans = minimize_strip_dfa(dfa["trans"])
    n = len(trans)
    out["min_states"] = n
    out["n_states"] = n
    out["minimize_sec"] = round(time.time() - t0, 3)

    # Power iteration for rho and positive eigenvector w
    if use_torch and torch is not None and n >= 500:
        t0_mat = torch.tensor(trans, device=device, dtype=torch.int64)
        valid = t0_mat >= 0
        safe_idx = torch.clamp(t0_mat, min=0)
        w = torch.ones(n, device=device, dtype=torch.float64)
        for _ in range(300):
            tw = (w[safe_idx] * valid).sum(dim=1)
            mx = float(torch.max(tw).item())
            w_new = tw / mx
            if float(torch.max(torch.abs(w_new - w)).item()) < 1e-12:
                w = w_new
                break
            w = w_new
        tw = (w[safe_idx] * valid).sum(dim=1)
        rho_est = float(torch.max(tw / torch.clamp(w, min=1e-15)).item())
        w_list = [float(x) for x in w.cpu().tolist()]
        del t0_mat, valid, safe_idx, w, tw
    else:
        w = [1.0] * n
        for _ in range(400):
            tw = [0.0] * n
            for i, row in enumerate(trans):
                s = 0.0
                for j in row:
                    if j >= 0:
                        s += w[j]
                tw[i] = s
            mx = max(tw)
            w_new = [x / mx for x in tw]
            diff = max(abs(a - b) for a, b in zip(w_new, w))
            w = w_new
            if diff < 1e-13:
                break
        ratios = []
        for i, row in enumerate(trans):
            s = sum(w[j] for j in row if j >= 0)
            ratios.append(s / max(w[i], 1e-15))
        rho_est = max(ratios)
        w_list = w

    # Quantize w to 24-bit positive integers with floor margin to absorb rounding
    max_w = max(w_list)
    scale = ((1 << 24) - 1024) / max_w
    w_int = [max(1, int(round(x * scale))) for x in w_list]
    # Ensure exact max <= 2^24 - 1
    assert max(w_int) <= (1 << 24) - 1

    # Compute exact worst ratio max_i (T w_int)[i] / w_int[i] as a Fraction
    worst_num = 0
    worst_den = 1
    for i, row in enumerate(trans):
        s = sum(w_int[j] for j in row if j >= 0)
        if s * worst_den > worst_num * w_int[i]:
            worst_num, worst_den = s, w_int[i]
    exact_frac = Fraction(worst_num, worst_den)
    # Find tight upper rational P/Q with Q <= max_q and P/Q >= exact_frac
    best_p, best_q = math.ceil(exact_frac), 1
    for q in range(1, max_q + 1):
        p = (worst_num * q + worst_den - 1) // worst_den
        if p * best_q < best_p * q:
            best_p, best_q = p, q
    # Independently verify Q * (T w_int)[i] <= P * w_int[i] for every state i
    bad = 0
    for i, row in enumerate(trans):
        s = sum(w_int[j] for j in row if j >= 0)
        if best_q * s > best_p * w_int[i]:
            bad += 1

    out.update({
        "status": "certified" if bad == 0 else "verify_failed",
        "rho_float": round(rho_est, 10),
        "cert_P": best_p,
        "cert_Q": best_q,
        "cert_ratio": round(best_p / best_q, 10),
        "log2_cert_ratio": round(math.log2(best_p / best_q), 10),
        "w_min": min(w_int),
        "w_0": w_int[0],
        "w_max": max(w_int),
        "verified_violations": bad,
        "verified_all_states": (bad == 0),
        "eig_sec": round(time.time() - t0, 3),
    })
    if out_dir is not None and bad == 0 and n <= 100000:
        cert_name = f"strip_W{W}_cert.json"
        (out_dir / cert_name).write_text(json.dumps({
            "W": W, "raw_states": raw_n, "min_states": n,
            "cert_P": best_p, "cert_Q": best_q,
            "w_min": min(w_int), "w_0": w_int[0], "w_max": max(w_int),
            "trans_min": trans, "w_int": w_int,
        }))
        out["cert_file"] = cert_name
    print(f"[strip] W={W} raw={raw_n} min={n} rho={out['rho_float']:.6f} cert={best_p}/{best_q} "
          f"({out['log2_cert_ratio']:.6f} bits/step) bad={bad} sec={out['eig_sec']}", flush=True)
    return out


def env_info() -> dict:
    info = {
        "python": platform.python_version(),
        "platform": platform.platform(),
        "cpu_count": os.cpu_count(),
        "torch_version": torch.__version__ if torch is not None else None,
        "cuda_available": bool(torch is not None and torch.cuda.is_available()),
        "numpy_version": np.__version__ if np is not None else None,
        "scipy_version": scipy.__version__ if scipy is not None else None,
    }
    if info["cuda_available"]:
        props = torch.cuda.get_device_properties(0)
        info["gpu_name"] = props.name
        info["gpu_vram_gb"] = round(props.total_memory / (1024 ** 3), 2)
    return info


def _system_ram_gb() -> float:
    try:
        for line in Path("/proc/meminfo").read_text().splitlines():
            if line.startswith("MemTotal:"):
                return int(line.split()[1]) / (1024 * 1024)
    except OSError:
        pass
    return 32.0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", choices=["smoke", "full"], default="smoke")
    ap.add_argument("--out", default="out")
    ap.add_argument("--max-vram-frac", type=float, default=0.9)
    args = ap.parse_args()

    t_start = time.time()
    out_dir = Path(args.out)
    out_dir.mkdir(parents=True, exist_ok=True)
    info = env_info()
    ram_gb = round(_system_ram_gb(), 2)
    info["ram_gb"] = ram_gb
    use_torch = bool(torch is not None and (info["cuda_available"] or args.mode == "full"))
    device = torch.device("cuda" if info["cuda_available"] else "cpu") if use_torch else None
    if use_torch and args.max_vram_frac < 0.9:
        if info["cuda_available"]:
            torch.cuda.set_per_process_memory_fraction(args.max_vram_frac)
        torch.set_num_threads(min(4, os.cpu_count() or 4))
    print(f"[env] mode={args.mode} max_vram_frac={args.max_vram_frac} {json.dumps(info)}", flush=True)

    if args.mode == "smoke":
        walsh_jobs = [
            (3, 0, 5),   # [-1, 5], 31 vars
            (4, 0, 7),   # [-1, 7], 127 vars (matches kit/portal psi4!)
        ]
        strip_widths = [4, 5]
        strip_max_states = 50000
    else:
        walsh_jobs = [
            (4, 0, 7),    # sanity benchmark
            (5, 0, 9),    # sanity benchmark
            (6, 0, 11),   # tight 13-site [-1, 11], 2047 vars
            (6, -1, 11),  # shifted tight 13-site [-2, 10], 2047 vars
            (6, 0, 12),   # 14-site [-1, 12], 4095 vars
            (6, -1, 12),  # shifted 14-site [-2, 11], 4095 vars
            (7, 0, 13),   # tight 15-site [-1, 13], 8191 vars
            (7, -1, 13),  # shifted tight 15-site [-2, 12], 8191 vars
            (7, 0, 14),   # 16-site [-1, 14], 16383 vars
        ]
        strip_widths = [4, 5, 6, 7, 8, 9]
        strip_max_states = 800000 if ram_gb >= 28.0 else 350000

    walsh_results = []
    for d, s0, m in walsh_jobs:
        if args.mode == "full" and (time.time() - t_start) > 1800:
            print(f"[walsh] time budget guard hit, skipping d={d} s0={s0} m={m}", flush=True)
            break
        walsh_results.append(run_walsh_window(d, s0, m, out_dir, use_torch, device))
    (out_dir / "walsh_results.json").write_text(json.dumps(walsh_results, indent=2))
    # Persist intermediate Walsh results right away so later steps cannot lose them

    strip_results = []
    for W in strip_widths:
        if args.mode == "full" and (time.time() - t_start) > 2400:
            print(f"[strip] time budget guard hit, skipping W={W}", flush=True)
            break
        dfa = build_strip_dfa(W, max_states=strip_max_states)
        rec = certify_strip_eigenvector(dfa, max_q=10000, use_torch=use_torch, device=device, out_dir=out_dir)
        strip_results.append(rec)
    (out_dir / "twocol_entropy_results.json").write_text(json.dumps(strip_results, indent=2))

    summary = {
        "mode": args.mode,
        "env": info,
        "total_sec": round(time.time() - t_start, 3),
        "walsh_count": len(walsh_results),
        "walsh_overview": [
            {
                "d": r["order_d"],
                "window": r["window"],
                "status": r["status"],
                "rank": r.get("rank_p1"),
                "n_rows": r.get("n_rows"),
                "nullity": r.get("nullity"),
                "int_osc_over_S": r.get("int_cert", {}).get("osc_over_S"),
                "opt_l2_over_S": r.get("float_opt", {}).get("opt_l2_over_S"),
                "verified_infeasible": r.get("farkas_cert", {}).get("verified_infeasible"),
                "sec": r["elapsed_sec"],
            }
            for r in walsh_results
        ],
        "strip_overview": [
            {
                "W": r["W"],
                "raw_states": r.get("raw_states"),
                "min_states": r.get("min_states", r["n_states"]),
                "capped": r["capped"],
                "status": r["status"],
                "cert": f"{r['cert_P']}/{r['cert_Q']}" if "cert_P" in r else None,
                "log2_bits": r.get("log2_cert_ratio"),
                "verified": r.get("verified_all_states"),
            }
            for r in strip_results
        ],
    }
    (out_dir / "summary.json").write_text(json.dumps(summary, indent=2))
    print(f"[done] total_sec={summary['total_sec']}", flush=True)


if __name__ == "__main__":
    main()
