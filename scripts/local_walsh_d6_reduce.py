#!/usr/bin/env python3
"""Option 1: Order-6 Walsh coboundary reduction & syzygy/nullity analysis.

Runs locally on CPU using NumPy/SciPy (HiGHS LP & MILP) plus exact integer CRT
and independent big-int FWHT verification from scripts/colab_witness_search.py.
Saves summary JSON to data/local_explorations/walsh_d6_reduced.json and any
dramatically smaller verified integer d=6 potentials alongside it.
"""

from __future__ import annotations

from fractions import Fraction
import json
import math
from pathlib import Path
import sys
import time

import numpy as np
from scipy import optimize as scipy_opt
from scipy import sparse as scipy_sparse

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import colab_witness_search as sw  # noqa: E402

OUT_DIR = ROOT / "data/local_explorations"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def fwht_int64_batch(mat: np.ndarray) -> np.ndarray:
    """In-place-like exact FWHT along last axis for int64 array."""
    a = mat.copy()
    n = a.shape[-1]
    h = 1
    while h < n:
        step = h * 2
        view = a.reshape(a.shape[:-1] + (n // step, 2, h))
        u = view[..., 0, :].copy()
        v = view[..., 1, :].copy()
        view[..., 0, :] = u + v
        view[..., 1, :] = u - v
        h = step
    return a


def build_walsh_basis_system(s0: int, m: int, d: int):
    """Build exact integer system 2^m * P_{<d}((T - I) chi_R) = -S * 2^m * z_0.

    Returns:
      masks_row: list[int] of weight 1..d-1 masks in [1, 2^w - 1]
      row0: index of center spin mask 1 << (1 - s0)
      cols_R: list[int] = [1, 2, ..., 2^m - 1]
      M_int: sparse CSR (n_rows x n_vars) int64 matrix representing
             2^m * hat((T - I) chi_R)(msk), exact integer entries!
             (Wait: hat(f)(msk) = (1/2^w) sum_v f(v) chi_msk(v); for any
              R subset [0..m-1], 2^m * hat(T chi_R)(msk) is exact integer.)
      rhs_int: int64 array with rhs_int[row0] = -(1 << m).
    """
    w = m + 2
    k0 = 1 - s0
    size_w = 1 << w
    size_m = 1 << m
    masks_row = sw.low_weight_masks(w, d)
    n_rows = len(masks_row)
    n_vars = size_m - 1
    mask0 = 1 << k0
    row0 = masks_row.index(mask0)

    # Compute exact step_arr in [0, 2^m - 1] for every v in [0, 2^w - 1]
    vs = np.arange(size_w, dtype=np.int64)
    step_arr = np.zeros(size_w, dtype=np.int64)
    for j in range(m):
        l = (vs >> j) & 1
        c = (vs >> (j + 1)) & 1
        r = (vs >> (j + 2)) & 1
        step_arr |= (l ^ (c | r)) << j

    # Precompute parity lookup tables for step_arr and vs
    # For each R in 1..2^m - 1, chi_R(step(v)) = (-1)^{popcount(step(v) & R)}
    # and chi_R(curr(v)) = chi_{R << 1}(v)
    row_idx_arr = np.array(masks_row, dtype=np.int64)
    # Build Walsh transform matrix rows using chunked exact int64 FWHT:
    # For a single column R: f(v) = chi_R(step(v)) -> hat_sum[msk] = sum_v f(v) chi_msk(v)
    # Note: hat_sum[msk] is divisible by 2^2 = 4 (since m = w - 2, 2^w / 2^m = 4)!
    # So (1 << m) * hat(f)(msk) = hat_sum[msk] // 4, exact integer!
    rows_list = []
    cols_list = []
    vals_list = []

    chunk = 64
    # Precompute popcount parity of step_arr & R? Use vectorized bit-parity for chunk of R
    mask_to_row = {msk: i for i, msk in enumerate(masks_row)}
    # Precompute bit arrays for step_arr
    step_bits = np.array([(step_arr >> j) & 1 for j in range(m)], dtype=np.uint8)  # (m, size_w)

    for start in range(1, size_m, chunk):
        end = min(size_m, start + chunk)
        rs = np.arange(start, end, dtype=np.int64)
        # parity[i, v] = sum_j (rs[i] bit j) * step_bits[j, v] mod 2
        r_bits = np.array([(rs >> j) & 1 for j in range(m)], dtype=np.uint8)  # (m, B)
        par = (r_bits.T @ step_bits) & 1  # (B, size_w) in {0, 1}
        f_batch = (1 - 2 * par.astype(np.int64))  # (B, size_w) in {-1, +1}
        hat = fwht_int64_batch(f_batch)  # (B, size_w)
        # Extract only low-weight rows
        sub = hat[:, row_idx_arr]  # (B, n_rows)
        assert np.all((sub & 3) == 0), "Expected hat_sum divisible by 4"
        sub = sub >> 2  # exact 2^m * hat(T chi_R)(msk)
        # Subtract 2^m * I(chi_R)(msk) = (1 << m) at msk = R << 1 if present in row_idx_arr
        for bi, r_val in enumerate(rs):
            mr = int(r_val) << 1
            ri = mask_to_row.get(mr)
            if ri is not None:
                sub[bi, ri] -= size_m
        nz_b, nz_r = np.nonzero(sub)
        if nz_b.size > 0:
            rows_list.append(nz_r.astype(np.int32))
            cols_list.append((start - 1 + nz_b).astype(np.int32))
            vals_list.append(sub[nz_b, nz_r].astype(np.int64))

    M_int = scipy_sparse.csr_matrix(
        (np.concatenate(vals_list), (np.concatenate(rows_list), np.concatenate(cols_list))),
        shape=(n_rows, n_vars),
        dtype=np.int64,
    )
    rhs_int = np.zeros(n_rows, dtype=np.int64)
    rhs_int[row0] = -size_m
    return masks_row, row0, M_int, rhs_int


def mod_rank_sparse_or_dense(M_dense: np.ndarray, mod_p: int) -> tuple[int, list[int], list[int]]:
    """Exact Gaussian elimination mod prime on int64 matrix (rows x cols)."""
    n_rows, n_cols = M_dense.shape
    mat = np.remainder(M_dense.astype(np.int64), mod_p)
    piv_rows = []
    piv_cols = []
    r = 0
    for c in range(n_cols):
        if r >= n_rows:
            break
        nz = np.nonzero(mat[r:, c])[0]
        if nz.size == 0:
            continue
        piv = r + int(nz[0])
        if piv != r:
            tmp = mat[r].copy()
            mat[r] = mat[piv]
            mat[piv] = tmp
        inv = pow(int(mat[r, c]), -1, mod_p)
        mat[r, c:] = (mat[r, c:] * inv) % mod_p
        if r + 1 < n_rows:
            factors = mat[r + 1 :, c].copy()
            nz_r = np.nonzero(factors)[0]
            if nz_r.size > 0:
                idx = r + 1 + nz_r
                neg_f = (mod_p - factors[nz_r])[:, None]
                mat[idx, c:] = (mat[idx, c:] + neg_f * mat[r, c:][None, :]) % mod_p
        piv_rows.append(r)
        piv_cols.append(c)
        r += 1
    return r, piv_rows, piv_cols


def mod_rank_only_rows_cols(M_dense: np.ndarray, mod_p: int) -> tuple[int, list[int], list[int]]:
    """Return (rank, original_pivot_row_indices, pivot_col_indices)."""
    n_rows, n_cols = M_dense.shape
    mat = np.remainder(M_dense.astype(np.int64), mod_p)
    row_perm = list(range(n_rows))
    piv_rows = []
    piv_cols = []
    r = 0
    for c in range(n_cols):
        if r >= n_rows:
            break
        nz = np.nonzero(mat[r:, c])[0]
        if nz.size == 0:
            continue
        piv = r + int(nz[0])
        if piv != r:
            tmp = mat[r].copy()
            mat[r] = mat[piv]
            mat[piv] = tmp
            row_perm[r], row_perm[piv] = row_perm[piv], row_perm[r]
        inv = pow(int(mat[r, c]), -1, mod_p)
        mat[r, c:] = (mat[r, c:] * inv) % mod_p
        if r + 1 < n_rows:
            factors = mat[r + 1 :, c].copy()
            nz_r = np.nonzero(factors)[0]
            if nz_r.size > 0:
                idx = r + 1 + nz_r
                neg_f = (mod_p - factors[nz_r])[:, None]
                mat[idx, c:] = (mat[idx, c:] + neg_f * mat[r, c:][None, :]) % mod_p
        piv_rows.append(row_perm[r])
        piv_cols.append(c)
        r += 1
    return r, piv_rows, piv_cols


def mod_solve_square_np(B: np.ndarray, y: list[int], mod_p: int) -> list[int]:
    n = B.shape[0]
    mat = np.empty((n, n + 1), dtype=np.int64)
    mat[:, :n] = np.remainder(B.astype(np.int64), mod_p)
    mat[:, n] = np.array([val % mod_p for val in y], dtype=np.int64)
    for col in range(n):
        nz = np.nonzero(mat[col:, col])[0]
        if nz.size == 0:
            raise ValueError("Singular square matrix mod p")
        piv = col + int(nz[0])
        if piv != col:
            tmp = mat[col].copy()
            mat[col] = mat[piv]
            mat[piv] = tmp
        inv = pow(int(mat[col, col]), -1, mod_p)
        mat[col, col:] = (mat[col, col:] * inv) % mod_p
        factors = mat[:, col].copy()
        factors[col] = 0
        nz_r = np.nonzero(factors)[0]
        if nz_r.size > 0:
            neg_f = (mod_p - factors[nz_r])[:, None]
            mat[nz_r, col:] = (mat[nz_r, col:] + neg_f * mat[col, col:][None, :]) % mod_p
    return [int(v) for v in mat[:, n]]


def syzygy_analysis(d: int) -> dict:
    """Analyze Walsh-basis rank/nullity by monomial weight for tight window [-1, 2d-1]."""
    m = 2 * d - 1
    t0 = time.time()
    masks_row, row0, M_int, rhs_int = build_walsh_basis_system(0, m, d)
    n_rows, n_vars = M_int.shape
    nnz = M_int.nnz
    density = nnz / (n_rows * n_vars)

    # Identify trivial zero columns (weight >= d and T chi_R has zero projection on weight < d)
    col_nnz = np.diff(M_int.tocsc().indptr)
    zero_cols = [i + 1 for i, c in enumerate(col_nnz) if c == 0]
    zero_by_wt = {}
    for r_val in zero_cols:
        wt = r_val.bit_count()
        zero_by_wt[wt] = zero_by_wt.get(wt, 0) + 1

    # Rank profile as we include Walsh columns of weight <= k
    M_dense = M_int.toarray()
    P1 = sw.PRIMES[0]
    wts = np.array([(r_val).bit_count() for r_val in range(1, 1 << m)], dtype=np.int32)
    rank_by_max_wt = {}
    cols_by_max_wt = {}
    prev_rank = 0
    syzygy_by_wt = {}
    for k in range(1, m + 1):
        sel = np.nonzero(wts <= k)[0]
        rk, _, _ = mod_rank_only_rows_cols(M_dense[:, sel], P1)
        n_sel = int(sel.size)
        prev_sel = cols_by_max_wt.get(str(k - 1), 0)
        n_new = n_sel - prev_sel
        d_rk = rk - prev_rank
        n_new_zero = sum(1 for r_val in zero_cols if r_val.bit_count() == k)
        n_new_syz = n_new - d_rk - n_new_zero
        rank_by_max_wt[str(k)] = rk
        cols_by_max_wt[str(k)] = n_sel
        syzygy_by_wt[str(k)] = {
            "new_cols": n_new,
            "rank_gain": d_rk,
            "new_zero_cols": n_new_zero,
            "new_nontrivial_syzygies": n_new_syz,
        }
        prev_rank = rk

    # Check exact rank mod 2 of the normalized system? Wait: mod 2 of integer M_int is trivial
    # because all entries are divisible by 2^{m - ...}; check max power of 2 dividing each col!
    col_v2 = {}
    M_csc = M_int.tocsc()
    for i in range(n_vars):
        data = M_csc.data[M_csc.indptr[i] : M_csc.indptr[i + 1]]
        if data.size == 0:
            continue
        g = 0
        for v in data:
            g = math.gcd(g, int(abs(v)))
        v2 = (g & -g).bit_length() - 1
        wt = (i + 1).bit_count()
        key = f"wt={wt}"
        col_v2.setdefault(key, set()).add(v2)
    col_v2_sorted = {k: sorted(v) for k, v in sorted(col_v2.items())}

    # Check whether rhs lies in column space over Z (specifically check solvability mod p=2,3,5,7 after dividing col gcds)
    total_nullity = n_vars - prev_rank
    guess = 2 * (3 ** (d - 2)) + 1
    return {
        "d": d,
        "m": m,
        "window": [-1, m],
        "n_rows": n_rows,
        "n_vars": n_vars,
        "nnz": int(nnz),
        "density": round(density, 5),
        "avg_nnz_per_col": round(nnz / n_vars, 2),
        "rank": int(prev_rank),
        "nullity": int(total_nullity),
        "prev_formula_2_3dm2_p1": guess,
        "excess_over_formula": int(total_nullity - guess),
        "zero_cols_total": len(zero_cols),
        "zero_cols_by_wt": {str(k): v for k, v in sorted(zero_by_wt.items())},
        "rank_by_max_wt": rank_by_max_wt,
        "syzygy_by_wt": syzygy_by_wt,
        "col_min_v2_by_wt": col_v2_sorted,
        "elapsed_sec": round(time.time() - t0, 3),
    }


def walsh_vec_to_psi_int(m: int, c_walsh: list[int], S_walsh: int) -> tuple[int, list[int]]:
    """Convert integer Walsh coeffs c_R (R=1..2^m-1) at scale S_walsh to centered reduced (S, psi)."""
    size_m = 1 << m
    # psi(u) = sum_{R=1}^{2^m-1} c_R * chi_R(u) = FWHT( [0, c_1, c_2, ...] )[u]
    arr = [0] + [int(x) for x in c_walsh]
    psi_raw = sw.fwht_exact(arr)
    psi_raw = [x - psi_raw[0] for x in psi_raw]
    lo, hi = min(psi_raw), max(psi_raw)
    shift = (lo + hi) // 2
    psi_c = [x - shift for x in psi_raw]
    g = abs(S_walsh)
    for x in psi_c:
        g = math.gcd(g, abs(x))
    return S_walsh // g, [x // g for x in psi_c]


def reconstruct_from_basis(M_int: scipy_sparse.csr_matrix, rhs_int: np.ndarray,
                           piv_rows: list[int], basis_cols: list[int],
                           n_primes: int = 8) -> tuple[int, list[int]] | None:
    """Solve B * c_basis = rhs over Q via CRT + rational reconstruction."""
    n_piv = len(piv_rows)
    assert len(basis_cols) == n_piv
    B = M_int[piv_rows, :][:, basis_cols].toarray()
    y = [int(rhs_int[r]) for r in piv_rows]
    primes = sw.PRIMES[:n_primes]
    sols = []
    for p in primes:
        try:
            sols.append(mod_solve_square_np(B, y, p))
        except ValueError:
            return None
    mod_all = math.prod(primes)
    rats = []
    for i in range(n_piv):
        x = sw.crt_combine([sols[pi][i] for pi in range(n_primes)], primes)
        rr = sw.rat_recon(x, mod_all)
        if rr is None:
            return None
        rats.append(rr)
    lcm_den = 1
    for _, den in rats:
        lcm_den = math.lcm(lcm_den, den)
    c_full = [0] * M_int.shape[1]
    for col, (num, den) in zip(basis_cols, rats):
        c_full[col] = num * (lcm_den // den)
    return lcm_den, c_full


def solve_walsh_lp_and_extract(d: int, s0: int, m: int, milp_scales: list[int],
                               milp_time_limit: float = 35.0) -> dict:
    t0 = time.time()
    rec = {"d": d, "s0": s0, "m": m, "window": [s0 - 1, s0 + m]}
    masks_row, row0, M_int, rhs_int = build_walsh_basis_system(s0, m, d)
    n_rows, n_vars = M_int.shape
    M_dense = M_int.toarray()
    rk1, piv_rows, piv_cols = mod_rank_only_rows_cols(M_dense, sw.PRIMES[0])
    rk2, _, _ = mod_rank_only_rows_cols(M_dense, sw.PRIMES[1])
    assert rk1 == rk2, f"Prime rank mismatch {rk1} vs {rk2}"
    rec["rank"] = rk1
    rec["n_rows"] = n_rows
    rec["n_vars"] = n_vars
    rec["nullity"] = n_vars - rk1
    rec["nnz"] = int(M_int.nnz)

    # Full-row-rank sparse matrix A_eq (rk1 x n_vars)
    A_eq = M_int[piv_rows, :].tocsc()
    b_eq = rhs_int[piv_rows].astype(np.float64)
    # 1. Sparse Walsh-basis L1 LP: min sum |c_R| s.t. A_eq c = b_eq
    # Split c = cp - cn, cp, cn >= 0
    A_l1 = scipy_sparse.hstack([A_eq, -A_eq], format="csc")
    c_l1 = np.ones(2 * n_vars, dtype=np.float64)
    t_lp = time.time()
    res_l1 = scipy_opt.linprog(c_l1, A_eq=A_l1, b_eq=b_eq, bounds=(0, None), method="highs")
    rec["walsh_l1_lp"] = {
        "ok": bool(res_l1.success),
        "obj": float(res_l1.fun) if res_l1.success else None,
        "sec": round(time.time() - t_lp, 3),
    }

    best_int = None
    best_psi = None
    best_src = None

    def consider(S_int: int, psi_int: list[int], src: str, extra: dict | None = None):
        nonlocal best_int, best_psi, best_src
        if S_int <= 0:
            return
        ev = sw.eval_score_exact(s0, m, d, S_int, psi_int)
        if ev["verified_all_low_zero"]:
            # Also record bit length if S is huge
            entry = {
                "src": src,
                "S_digits": len(str(ev["S_int"])),
                "osc_digits": len(str(ev["osc_int"])),
                "S_int": ev["S_int"] if ev["S_int"] < 10**18 else str(ev["S_int"]),
                "osc_int": ev["osc_int"] if ev["osc_int"] < 10**18 else str(ev["osc_int"]),
                "linf_over_S": round(ev["linf_over_S"], 4),
                "l2_over_S": round(ev["l2_over_S"], 4),
                "osc_over_S": round(ev["osc_over_S"], 4),
                "spectral_l1_over_S": round(ev["spectral_l1_over_S"], 4),
                "verified_all_low_zero": True,
            }
            if extra:
                entry.update(extra)
            rec.setdefault("verified_candidates", []).append(entry)
            key = (ev["osc_int"], ev["S_int"])
            if best_int is None or key < (best_int["osc_int"], best_int["S_int"]):
                best_int = ev
                best_psi = psi_int
                best_src = src

    # Try exact rational reconstruction on the HiGHS L1-LP sparse vertex!
    if res_l1.success:
        x_sol = res_l1.x
        cp = x_sol[:n_vars]
        cn = x_sol[n_vars:]
        c_sol = cp - cn
        support = np.nonzero(np.abs(c_sol) > 1e-10)[0]
        rec["walsh_l1_lp"]["nnz_support"] = int(support.size)
        # Try rounding c_sol directly at S_mult = 2^k, etc.
        # Better: reconstruct exact vertex from support! (If support.size == rk1, it's a nonsingular basis!)
        if support.size <= rk1:
            # Pad with piv_cols if degenerate
            sup_list = list(map(int, support))
            sup_set = set(sup_list)
            for pc in piv_cols:
                if len(sup_list) == rk1:
                    break
                if pc not in sup_set:
                    sup_list.append(pc)
                    sup_set.add(pc)
            rr = reconstruct_from_basis(M_int, rhs_int, piv_rows, sup_list, n_primes=12)
            if rr is not None:
                lcm_den, c_int = rr
                S_i, psi_i = walsh_vec_to_psi_int(m, c_int, lcm_den)
                consider(S_i, psi_i, "walsh_l1_lp_vertex", {"raw_lcm_den_digits": len(str(lcm_den))})

    # 2. Sparse Walsh-basis HiGHS MILP minimizing sum |c_R| for integer c_R (psi guaranteed Z!)
    # Divide each row of A_eq by its row gcd to tighten MILP!
    A_eq_csr = A_eq.tocsr()
    b_eq_int = rhs_int[piv_rows].copy()
    row_scales = np.ones(rk1, dtype=np.int64)
    for r_i in range(rk1):
        s_idx, e_idx = A_eq_csr.indptr[r_i], A_eq_csr.indptr[r_i + 1]
        g = abs(int(b_eq_int[r_i]))
        for v in A_eq_csr.data[s_idx:e_idx]:
            g = math.gcd(g, abs(int(v)))
        if g > 1:
            A_eq_csr.data[s_idx:e_idx] //= g
            b_eq_int[r_i] //= g
            row_scales[r_i] = g

    # Variables: [c_0..c_{n_vars-1} (int, unbounded), t_0..t_{n_vars-1} (cont >= 0)]
    # Constraints: A_eq c = S * b_eq, -t <= c <= t -> c - t <= 0, -c - t <= 0
    milp_attempts = []
    if milp_scales and n_vars <= 2500:
        eye_v = scipy_sparse.eye(n_vars, format="csc")
        A_ub_m = scipy_sparse.vstack(
            [
                scipy_sparse.hstack([eye_v, -eye_v], format="csc"),
                scipy_sparse.hstack([-eye_v, -eye_v], format="csc"),
            ],
            format="csc",
        )
        A_eq_m = scipy_sparse.hstack([A_eq_csr.tocsc().astype(np.float64), scipy_sparse.csc_matrix((rk1, n_vars))], format="csc")
        A_all = scipy_sparse.vstack([A_eq_m, A_ub_m], format="csc")
        c_obj = np.concatenate([np.zeros(n_vars), np.ones(n_vars)])
        integrality = np.concatenate([np.ones(n_vars), np.zeros(n_vars)])
        lb_var = np.concatenate([np.full(n_vars, -1e6), np.zeros(n_vars)])
        ub_var = np.concatenate([np.full(n_vars, 1e6), np.full(n_vars, 1e6)])
        bounds_var = scipy_opt.Bounds(lb_var, ub_var)
        lb_c_ub = np.full(2 * n_vars, -np.inf)
        ub_c_ub = np.zeros(2 * n_vars)
        for S_try in milp_scales:
            t_m = time.time()
            rhs_m = (S_try * b_eq_int).astype(np.float64)
            constr = scipy_opt.LinearConstraint(
                A_all,
                np.concatenate([rhs_m, lb_c_ub]),
                np.concatenate([rhs_m, ub_c_ub]),
            )
            res_m = scipy_opt.milp(
                c_obj,
                integrality=integrality,
                bounds=bounds_var,
                constraints=constr,
                options={"time_limit": milp_time_limit, "presolve": True},
            )
            att = {
                "S_walsh": S_try,
                "status": int(res_m.status),
                "message": str(res_m.message),
                "sec": round(time.time() - t_m, 3),
                "verified": False,
            }
            if res_m.x is not None:
                c_cand = [int(round(v)) for v in res_m.x[:n_vars]]
                S_i, psi_i = walsh_vec_to_psi_int(m, c_cand, S_try)
                ev = sw.eval_score_exact(s0, m, d, S_i, psi_i)
                att["verified"] = ev["verified_all_low_zero"]
                att["low_nz"] = ev["low_nonzero_count"]
                if ev["verified_all_low_zero"]:
                    consider(S_i, psi_i, f"walsh_milp_S{S_try}")
            milp_attempts.append(att)
            if att["verified"] and best_int is not None and best_int["osc_int"] < 500:
                break
    rec["walsh_milp_attempts"] = milp_attempts

    # 3. Also test exact point-basis min-oscillation LP and vertex reconstruction
    #    (For small m <= 11 only, since dense point-basis is fast up to m=11.)
    if m <= 11:
        t_pt = time.time()
        # Solve exact point-basis min-oscillation LP: vars = [psi_1..psi_{n_vars}, lo, hi]
        # psi_0 = 0 pinned, lo <= 0 <= hi, lo <= psi_u <= hi, minimize hi - lo.
        _, row0_pt, A_pt, rhs_pt = sw.build_walsh_system_stdlib(s0, m, d)
        A_pt_np = np.array(A_pt, dtype=np.int64)
        rhs_pt_np = np.array(rhs_pt, dtype=np.int64)
        # Use same independent row subset? Compute pivot rows on point system
        rk_p, pr_p, pc_p = mod_rank_only_rows_cols(A_pt_np, sw.PRIMES[0])
        assert rk_p == rk1
        A_eq_p = scipy_sparse.hstack(
            [scipy_sparse.csc_matrix(A_pt_np[pr_p, :].astype(np.float64)), scipy_sparse.csc_matrix((rk_p, 2))],
            format="csc",
        )
        # lo - psi_u <= 0, psi_u - hi <= 0
        eye_p = scipy_sparse.eye(n_vars, format="csc")
        ones_col = scipy_sparse.csc_matrix(np.ones((n_vars, 1)))
        zeros_col = scipy_sparse.csc_matrix((n_vars, 1))
        A_ub_p = scipy_sparse.vstack(
            [
                scipy_sparse.hstack([-eye_p, ones_col, zeros_col], format="csc"),
                scipy_sparse.hstack([eye_p, zeros_col, -ones_col], format="csc"),
            ],
            format="csc",
        )
        b_ub_p = np.zeros(2 * n_vars, dtype=np.float64)
        c_p = np.zeros(n_vars + 2, dtype=np.float64)
        c_p[n_vars] = -1.0
        c_p[n_vars + 1] = 1.0
        bounds_p = [(None, None)] * n_vars + [(None, 0.0), (0.0, None)]
        res_osc = scipy_opt.linprog(
            c_p, A_ub=A_ub_p, b_ub=b_ub_p, A_eq=A_eq_p, b_eq=rhs_pt_np[pr_p].astype(np.float64),
            bounds=bounds_p, method="highs",
        )
        rec["point_osc_lp"] = {
            "ok": bool(res_osc.success),
            "min_osc_over_S": round(float(res_osc.fun), 5) if res_osc.success else None,
            "sec": round(time.time() - t_pt, 3),
        }
        # Also test rounding psi_osc around K * psi_osc for K in 1..64 via exact pivot solve
        if res_osc.success:
            psi_opt = res_osc.x[:n_vars]
            pc_set = set(pc_p)
            free_p = [c for c in range(n_vars) if c not in pc_set]
            B_p = A_pt_np[pr_p, :][:, pc_p]
            # Check integer reconstruction of free_p = round(K * psi_opt[free_p])
            #Wait: we also try Walsh-basis free vars rounded from walsh_l1_lp!
            if res_l1.success:
                c_opt = res_l1.x[:n_vars] - res_l1.x[n_vars:]
                piv_set_w = set(piv_cols)
                free_w = [c for c in range(n_vars) if c not in piv_set_w]
                for K_try in (1, 2, 4, 8, 16, 32, 64, 128, 256):
                    fvals = [int(round(K_try * c_opt[fc])) for fc in free_w]
                    y_k = [int(K_try * rhs_int[r]) for r in piv_rows]
                    # subtract A_free * fvals
                    sub_free = M_int[piv_rows, :][:, free_w].dot(np.array(fvals, dtype=np.int64))
                    y_k = [y_k[i] - int(sub_free[i]) for i in range(rk1)]
                    # Solve B_w * c_piv = y_k via 20 primes (fast mod solve)
                    primes = sw.PRIMES[:12]
                    B_w = M_int[piv_rows, :][:, piv_cols].toarray()
                    sols = [mod_solve_square_np(B_w, y_k, p) for p in primes]
                    mod_all = math.prod(primes)
                    rats = []
                    ok_r = True
                    for i in range(rk1):
                        xv = sw.crt_combine([sols[pi][i] for pi in range(len(primes))], primes)
                        rr = sw.rat_recon(xv, mod_all)
                        if rr is None:
                            ok_r = False
                            break
                        rats.append(rr)
                    if ok_r:
                        lcm_d = 1
                        for _, den in rats:
                            lcm_d = math.lcm(lcm_d, den)
                        c_full = [0] * n_vars
                        for col, (num, den) in zip(piv_cols, rats):
                            c_full[col] = num * (lcm_d // den)
                        for col, fv in zip(free_w, fvals):
                            c_full[col] = fv * lcm_d
                        S_i, psi_i = walsh_vec_to_psi_int(m, c_full, K_try * lcm_d)
                        consider(S_i, psi_i, f"walsh_round_K{K_try}", {"lcm_den": lcm_d if lcm_d < 10**18 else len(str(lcm_d))})
                        if best_int is not None and best_int["osc_int"] < 500:
                            break
            # Point-basis L_inf LP for d=6, m=11
            if d == 6 and m == 11:
                t_inf = time.time()
                # vars = [psi_1..psi_{n_vars}, t]
                # |S*spin0 + psi(step(v)) - psi(curr(v))| <= t
                size_w = 1 << (m + 2)
                k0 = 1 - s0
                rr_i, cc_i, vv_i = [], [], []
                rhs_s = np.zeros(size_w, dtype=np.float64)
                for v in range(size_w):
                    spin0 = -1.0 if ((v >> k0) & 1) else 1.0
                    rhs_s[v] = spin0
                    su = sw.step_window(v, m)
                    cu = (v >> 1) & ((1 << m) - 1)
                    if su != cu:
                        if su != 0:
                            rr_i.append(v); cc_i.append(su - 1); vv_i.append(1.0)
                        if cu != 0:
                            rr_i.append(v); cc_i.append(cu - 1); vv_i.append(-1.0)
                D_mat = scipy_sparse.csc_matrix((vv_i, (rr_i, cc_i)), shape=(size_w, n_vars))
                t_col = scipy_sparse.csc_matrix(np.ones((size_w, 1)))
                A_ub_inf = scipy_sparse.vstack(
                    [
                        scipy_sparse.hstack([D_mat, -t_col], format="csc"),
                        scipy_sparse.hstack([-D_mat, -t_col], format="csc"),
                    ],
                    format="csc",
                )
                b_ub_inf = np.concatenate([-rhs_s, rhs_s])
                c_inf = np.zeros(n_vars + 1, dtype=np.float64)
                c_inf[n_vars] = 1.0
                A_eq_inf = scipy_sparse.hstack(
                    [scipy_sparse.csc_matrix(A_pt_np[pr_p, :].astype(np.float64)), scipy_sparse.csc_matrix((rk_p, 1))],
                    format="csc",
                )
                res_inf = scipy_opt.linprog(
                    c_inf, A_ub=A_ub_inf, b_ub=b_ub_inf,
                    A_eq=A_eq_inf, b_eq=rhs_pt_np[pr_p].astype(np.float64),
                    bounds=[(None, None)] * n_vars + [(0.0, None)],
                    method="highs",
                )
                rec["point_linf_lp"] = {
                    "ok": bool(res_inf.success),
                    "min_linf_over_S": round(float(res_inf.fun), 5) if res_inf.success else None,
                    "sec": round(time.time() - t_inf, 3),
                }

    # Test 2-adic exactness: for integer Walsh coords c_R, solve M_int * c = 2^K * rhs mod 2^P?
    # Actually simplest check: solve for exact sparse pivot c_piv when ALL free_w = 0!
    if best_int is None or best_int["S_int"] > 16:
        rr0 = reconstruct_from_basis(M_int, rhs_int, piv_rows, piv_cols, n_primes=16)
        if rr0 is not None:
            lcm0, c0_int = rr0
            S_i, psi_i = walsh_vec_to_psi_int(m, c0_int, lcm0)
            consider(S_i, psi_i, "walsh_pivot_free0", {"raw_lcm_den_digits": len(str(lcm0))})

    if best_int is not None:
        rec["best_int_src"] = best_src
        rec["best_int"] = {
            "S_int": best_int["S_int"] if best_int["S_int"] < 10**18 else str(best_int["S_int"]),
            "S_digits": len(str(best_int["S_int"])),
            "osc_int": best_int["osc_int"] if best_int["osc_int"] < 10**18 else str(best_int["osc_int"]),
            "osc_digits": len(str(best_int["osc_int"])),
            "min_psi_int": best_int["min_psi_int"] if abs(best_int["min_psi_int"]) < 10**18 else str(best_int["min_psi_int"]),
            "max_psi_int": best_int["max_psi_int"] if abs(best_int["max_psi_int"]) < 10**18 else str(best_int["max_psi_int"]),
            "l2_over_S": round(best_int["l2_over_S"], 4),
            "linf_over_S": round(best_int["linf_over_S"], 4),
            "osc_over_S": round(best_int["osc_over_S"], 4),
            "spectral_l1_over_S": round(best_int["spectral_l1_over_S"], 4),
            "verified_all_low_zero": best_int["verified_all_low_zero"],
        }
        if best_int["S_int"] < 10**12:
            out_psi = OUT_DIR / f"walsh_d{d}_s{s0}_m{m}_reduced_psi.json"
            out_psi.write_text(
                json.dumps(
                    {
                        "order_d": d,
                        "s0": s0,
                        "m": m,
                        "source": best_src,
                        "S_int": best_int["S_int"],
                        "osc_int": best_int["osc_int"],
                        "psi_int": best_psi,
                    }
                )
            )
            rec["saved_psi_file"] = str(out_psi)

    rec["elapsed_sec"] = round(time.time() - t0, 3)
    return rec


def main() -> None:
    t_all = time.time()
    print("=== Option 1: Walsh syzygy & nullity analysis (d=3..6) ===", flush=True)
    syz = []
    for d in (3, 4, 5, 6):
        r = syzygy_analysis(d)
        syz.append(r)
        print(
            f"d={d} m={r['m']}: rank={r['rank']}/{r['n_rows']} nullity={r['nullity']} "
            f"(formula={r['prev_formula_2_3dm2_p1']}, excess={r['excess_over_formula']}) "
            f"zero_cols={r['zero_cols_total']} avg_nnz={r['avg_nnz_per_col']} sec={r['elapsed_sec']}",
            flush=True,
        )
        print(f"   zero_by_wt={r['zero_cols_by_wt']}", flush=True)
        for k, info in r["syzygy_by_wt"].items():
            if info["new_nontrivial_syzygies"] != 0 or info["new_zero_cols"] != 0:
                print(f"   wt={k}: {info}", flush=True)

    print("\n=== Option 1: Continuous LPs & small-integer extraction ===", flush=True)
    extractions = []
    for d, m, scales, tlim in [
        (4, 7, [1, 2, 4, 8], 15.0),
        (5, 9, [1, 2, 4, 8, 16, 32], 20.0),
        (6, 11, [1, 2, 4, 8, 16, 32, 64, 128, 256, 512], 35.0),
        (6, 12, [1, 2, 4, 8, 16, 32, 64], 35.0),
    ]:
        print(f"Running d={d} m={m} ...", flush=True)
        rec = solve_walsh_lp_and_extract(d, 0, m, scales, milp_time_limit=tlim)
        extractions.append(rec)
        print(
            f"  done d={d} m={m}: l1_lp={rec['walsh_l1_lp']} "
            f"osc_lp={rec.get('point_osc_lp')} linf_lp={rec.get('point_linf_lp')} "
            f"best={rec.get('best_int_src')} -> {rec.get('best_int')}",
            flush=True,
        )

    out = {
        "total_sec": round(time.time() - t_all, 3),
        "syzygy_analysis": syz,
        "extractions": extractions,
    }
    out_path = OUT_DIR / "walsh_d6_reduced.json"
    out_path.write_text(json.dumps(out, indent=2))
    print(f"\nSaved {out_path} in {out['total_sec']} s", flush=True)


if __name__ == "__main__":
    main()
