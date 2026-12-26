#!/usr/bin/env python3
"""Generate exact small-integer LLL-optimized 1-step Walsh coboundary potentials
for Rule 30 at orders d = 4 (M = 7, window [-1, 7]) and d = 5 (M = 9, window [-1, 9]).

Outputs:
  - docs/avenue1_certificates.json
  - Lean 4 Vec tree definitions printed to stdout
"""

import json
import math
import time
from pathlib import Path


def step_window(x: int, w: int) -> int:
    out = 0
    for j in range(w - 2):
        b = ((x >> j) & 1) ^ (((x >> (j + 1)) & 1) | ((x >> (j + 2)) & 1))
        out |= b << j
    return out


def fwht(arr):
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


def rat_recon(a: int, mod_m: int):
    r0, r1 = mod_m, a % mod_m
    t0, t1 = 0, 1
    bound = math.isqrt(mod_m // 2)
    while r1 > bound:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
    if t1 < 0:
        r1, t1 = -r1, -t1
    g = math.gcd(abs(r1), t1)
    return r1 // g, t1 // g


def ext_gcd(a: int, b: int):
    # Returns (g, u, v) with u*a + v*b = g >= 0
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    if old_r < 0:
        return -old_r, -old_s, -old_t
    return old_r, old_s, old_t


def hnf_reduce_rows(rows, mod_d: int):
    """Reduce a list of integer rows (length k) spanning a lattice containing mod_d * I_k
    to an upper-triangular row-HNF matrix of shape k x k with 0 <= H[i][j] < H[j][j] <= mod_d.
    """
    k = len(rows[0])
    # Copy rows and keep non-zero rows
    work = [list(r) for r in rows]
    h = [[0] * k for _ in range(k)]
    # Process columns 0..k-1
    active = work
    for c in range(k):
        # Find pivot row with smallest positive abs entry in column c using gcd swaps
        piv_idx = None
        for idx, row in enumerate(active):
            if row[c] != 0:
                piv_idx = idx
                break
        if piv_idx is None:
            # Should not happen since mod_d * I_k is in the lattice
            raise RuntimeError(f"Unexpected singular column {c}")
        piv_row = active.pop(piv_idx)
        if piv_row[c] < 0:
            piv_row = [-v for v in piv_row]
        new_active = []
        for row in active:
            if row[c] == 0:
                new_active.append(row)
                continue
            g, u, v = ext_gcd(piv_row[c], row[c])
            # comb1 = u * piv_row + v * row has col c == g
            # comb2 = (-row[c]//g) * piv_row + (piv_row[c]//g) * row has col c == 0
            a_coef = -row[c] // g
            b_coef = piv_row[c] // g
            comb1 = [(u * piv_row[j] + v * row[j]) % mod_d if j > c else (u * piv_row[j] + v * row[j]) for j in range(k)]
            comb2 = [(a_coef * piv_row[j] + b_coef * row[j]) % mod_d if j > c else (a_coef * piv_row[j] + b_coef * row[j]) for j in range(k)]
            if comb1[c] < 0:
                comb1 = [-x for x in comb1]
            piv_row = comb1
            if any(x != 0 for x in comb2[c + 1 :]):
                new_active.append(comb2)
        # Keep pivot <= mod_d by reducing with mod_d * e_c if needed (safe because mod_d*e_c is in lattice)
        if piv_row[c] > mod_d:
            # mod_d is in the lattice at col c
            g, u, v = ext_gcd(piv_row[c], mod_d)
            comb1 = [(u * piv_row[j]) % mod_d if j > c else (u * piv_row[j]) for j in range(k)]
            comb1[c] += v * mod_d
            piv_row = comb1
        piv_row = [piv_row[j] % mod_d if j > c else piv_row[j] for j in range(k)]
        h[c] = piv_row
        # Reduce previous rows above diagonal modulo h[c][c]
        diag = h[c][c]
        for r in range(c):
            q = h[r][c] // diag
            if q != 0:
                for j in range(c, k):
                    h[r][j] = (h[r][j] - q * h[c][j]) % mod_d if j > c else (h[r][j] - q * h[c][j])
        active = new_active
    # Also reduce active rows modulo remaining? None left for cols >= k
    return h


def intersect_congruence_hnf(vk, mod_d: int):
    """Find the exact row-HNF basis H (K x K) of {m in Z^K : forall j, mod_d | sum_k m_k * vk[k][j]}."""
    k = len(vk)
    n = len(vk[0])
    h = [[1 if i == j else 0 for j in range(k)] for i in range(k)]
    # Invariant: D * I_k is inside rowspace(H) at all times.
    # For each column j, impose sum_i c_i * r_i == 0 (mod D) where r_i = (H[i] . vk[:, j]) % D.
    for j in range(n):
        res = [sum(h[i][t] * vk[t][j] for t in range(k)) % mod_d for i in range(k)]
        if all(r == 0 for r in res):
            continue
        # Combine rows via unimodular ops so only pivot row carries nonzero residue mod D.
        # Keep a copy of rows in `cur`
        cur = [list(row) for row in h]
        piv = next(i for i, r in enumerate(res) if r != 0)
        for i in range(piv + 1, k):
            if res[i] == 0:
                continue
            g, u, v = ext_gcd(res[piv], res[i])
            a_coef = -res[i] // g
            b_coef = res[piv] // g
            rp = [(u * cur[piv][t] + v * cur[i][t]) % mod_d for t in range(k)]
            ri = [(a_coef * cur[piv][t] + b_coef * cur[i][t]) % mod_d for t in range(k)]
            cur[piv] = rp
            cur[i] = ri
            res[piv] = g % mod_d
            res[i] = 0
        g = math.gcd(res[piv], mod_d)
        mult = mod_d // g
        cur[piv] = [(mult * x) % mod_d for x in cur[piv]]
        # Include mod_d * I_k explicitly before HNF reduction to guarantee exact lattice & bounded entries <= D
        eye_d = [[mod_d if i == t else 0 for t in range(k)] for i in range(k)]
        h = hnf_reduce_rows(cur + eye_d, mod_d)
    # Verify exactness
    for i in range(k):
        for j in range(n):
            assert sum(h[i][t] * vk[t][j] for t in range(k)) % mod_d == 0
    return h


def solve_mod_pe(x0, vk, s_val: int, p: int, pe: int):
    k = len(vk)
    n = len(x0)
    m_pe = [[vk[t][j] % pe for t in range(k)] + [(-s_val * x0[j]) % pe] for j in range(n)]
    pivs = []
    r = 0
    for c in range(k):
        best_i, best_vp = None, 999
        for i in range(r, n):
            val = m_pe[i][c] % pe
            if val == 0:
                continue
            vp_i = 0
            tmp = val
            while tmp % p == 0:
                tmp //= p
                vp_i += 1
            if vp_i < best_vp:
                best_vp, best_i = vp_i, i
        if best_i is None:
            continue
        m_pe[r], m_pe[best_i] = m_pe[best_i], m_pe[r]
        p_pow = p ** best_vp
        unit = (m_pe[r][c] // p_pow) % pe
        inv_u = pow(unit, -1, pe)
        row_r = m_pe[r]
        for j2 in range(c, k + 1):
            row_r[j2] = (row_r[j2] * inv_u) % pe
        for i in range(n):
            if i != r and m_pe[i][c] != 0 and m_pe[i][c] % p_pow == 0:
                q = (m_pe[i][c] // p_pow) % pe
                row_i = m_pe[i]
                for j2 in range(c, k + 1):
                    row_i[j2] = (row_i[j2] - q * row_r[j2]) % pe
        pivs.append((r, c, p_pow))
        r += 1
    piv_rows = {pr for pr, _, _ in pivs}
    for i in range(n):
        if i not in piv_rows and m_pe[i][k] % pe != 0:
            return None
    for pr, _, pp in pivs:
        if m_pe[pr][k] % pp != 0:
            return None
    m_sol = [0] * k
    for pr, pc, pp in reversed(pivs):
        rhs_val = (m_pe[pr][k] - sum(m_pe[pr][c2] * m_sol[c2] for c2 in range(pc + 1, k))) % pe
        if rhs_val % pp != 0:
            return None
        m_sol[pc] = (rhs_val // pp) % (pe // pp)
    for j in range(n):
        if (s_val * x0[j] + sum(vk[t][j] * m_sol[t] for t in range(k))) % pe != 0:
            return None
    return m_sol


def factor_int(num: int):
    rem = num
    out = []
    p = 2
    while p * p <= rem:
        if rem % p == 0:
            pe = 1
            while rem % p == 0:
                rem //= p
                pe *= p
            out.append((p, pe))
        p += 1 if p == 2 else 2
    if rem > 1:
        out.append((rem, rem))
    return out


def lll_reduce(basis):
    """260-bit fixed-point integer lazy-GS LLL reduction (exact integer basis updates)."""
    b = [list(v) for v in basis]
    m = len(b)
    dim = len(b[0])
    shift = 260
    half = 1 << (shift - 1)
    bstar = [[0] * dim for _ in range(m)]
    mu = [[0] * m for _ in range(m)]
    bnorm = [0] * m
    gs_upto = 0

    def ensure_gs(target_k):
        nonlocal gs_upto
        while gs_upto <= target_k:
            i = gs_upto
            bi = b[i]
            vi = [x << shift for x in bi]
            for j in range(i):
                nj = bnorm[j]
                if nj > 0:
                    bj = bstar[j]
                    dot_ij = sum(bi[t] * bj[t] for t in range(dim))
                    mij = (dot_ij << shift) // nj
                    mu[i][j] = mij
                    for t in range(dim):
                        vi[t] -= (mij * bj[t]) >> shift
                else:
                    mu[i][j] = 0
            bstar[i] = vi
            bnorm[i] = sum(x * x for x in vi) >> shift
            gs_upto += 1

    ensure_gs(0)
    k = 1
    while k < m:
        ensure_gs(k)
        reduced_any = False
        for j in range(k - 1, -1, -1):
            q = (mu[k][j] + half) >> shift
            if q != 0:
                reduced_any = True
                bk, bj = b[k], b[j]
                for t in range(dim):
                    bk[t] -= q * bj[t]
                for t in range(j):
                    mu[k][t] -= q * mu[j][t]
                mu[k][j] -= q << shift
        if reduced_any:
            gs_upto = k
            ensure_gs(k)
        lhs = bnorm[k] << (2 * shift)
        rhs_lov = ((3 << (2 * shift - 2)) - mu[k][k - 1] * mu[k][k - 1]) * bnorm[k - 1]
        if lhs >= rhs_lov:
            k += 1
        else:
            b[k], b[k - 1] = b[k - 1], b[k]
            gs_upto = k - 1
            k = max(k - 1, 1)
    return b


def babai_reduce(target, basis):
    """260-bit fixed-point 2-pass Babai nearest-plane reduction."""
    m = len(basis)
    dim = len(target)
    shift = 260
    bstar = [[0] * dim for _ in range(m)]
    bnorm = [0] * m
    for i in range(m):
        bi = basis[i]
        vi = [x << shift for x in bi]
        for j in range(i):
            nj = bnorm[j]
            if nj > 0:
                bj = bstar[j]
                mij = (sum(bi[t] * bj[t] for t in range(dim)) << shift) // nj
                for t in range(dim):
                    vi[t] -= (mij * bj[t]) >> shift
        bstar[i] = vi
        bnorm[i] = sum(x * x for x in vi) >> shift
    cur = list(target)
    for _ in range(2):
        for i in range(m - 1, -1, -1):
            ni = bnorm[i]
            if ni > 0:
                bi_star = bstar[i]
                num = sum(cur[t] * bi_star[t] for t in range(dim))
                c = (2 * num + ni) // (2 * ni)
                if c != 0:
                    bi = basis[i]
                    for t in range(dim):
                        cur[t] -= c * bi[t]
    return cur


def vec_o_sq(psi, s_val, u_tab, n_w, n_psi):
    o_sq = 0
    for x in range(n_w):
        z0 = s_val * (-1 if ((x >> 1) & 1) else 1)
        val = z0 + psi[u_tab[x]] - psi[(x >> 1) & (n_psi - 1)]
        o_sq += val * val
    return o_sq


def vec_metrics(psi, s_val, u_tab, n_psi, n_w):
    lo = min(psi)
    hi = max(psi)
    osc = hi - lo
    linf = max(-lo, hi)
    return (osc, linf, vec_o_sq(psi, s_val, u_tab, n_w, n_psi))


def local_search(psi, basis, s_val, u_tab, n_psi, n_w, max_passes=60):
    cur = list(psi)
    shift = (max(cur) + min(cur)) // 2
    cur = [v - shift for v in cur]
    best_m = vec_metrics(cur, s_val, u_tab, n_psi, n_w)
    m = len(basis)
    for _ in range(max_passes):
        improved = False
        for i in range(m):
            bi = basis[i]
            for sgn in (-1, 1):
                cand = [cur[t] + sgn * bi[t] for t in range(n_psi)]
                lo = min(cand)
                hi = max(cand)
                sh = (hi + lo) // 2
                if sh != 0:
                    cand = [v - sh for v in cand]
                    lo -= sh
                    hi -= sh
                osc = hi - lo
                linf = max(-lo, hi)
                if (osc, linf) > best_m[:2]:
                    continue
                cm = (osc, linf, vec_o_sq(cand, s_val, u_tab, n_w, n_psi))
                if cm < best_m:
                    cur = cand
                    best_m = cm
                    improved = True
                    break
        if improved:
            continue
        for i in range(m):
            bi = basis[i]
            for j in range(i + 1, m):
                bj = basis[j]
                for si, sj in ((1, 1), (1, -1), (-1, 1), (-1, -1)):
                    cand = [cur[t] + si * bi[t] + sj * bj[t] for t in range(n_psi)]
                    lo = min(cand)
                    hi = max(cand)
                    sh = (hi + lo) // 2
                    if sh != 0:
                        cand = [v - sh for v in cand]
                        lo -= sh
                        hi -= sh
                    osc = hi - lo
                    linf = max(-lo, hi)
                    if (osc, linf) > best_m[:2]:
                        continue
                    cm = (osc, linf, vec_o_sq(cand, s_val, u_tab, n_w, n_psi))
                    if cm < best_m:
                        cur = cand
                        best_m = cm
                        improved = True
                        break
                if improved:
                    break
            if improved:
                break
        if not improved:
            break
    return cur, best_m


def solve_continuous_target(tgt, basis):
    m = len(basis)
    n = len(tgt)
    weights = [1.0] * n
    alpha = [0.0] * m
    # First solve unweighted L2 for Psi
    for it in range(25):
        g_mat = [[0.0] * m for _ in range(m)]
        rhs = [0.0] * m
        for y in range(n):
            w = weights[y]
            ty = float(tgt[y])
            for i in range(m):
                vi = float(basis[i][y]) * w
                rhs[i] -= vi * ty
                bi_y = basis[i][y]
                for j in range(i, m):
                    g_mat[i][j] += vi * float(basis[j][y])
        for i in range(m):
            for j in range(i):
                g_mat[i][j] = g_mat[j][i]
            g_mat[i][i] += 1e-10
        aug = [g_mat[i] + [rhs[i]] for i in range(m)]
        for i in range(m):
            pv = max(range(i, m), key=lambda r: abs(aug[r][i]))
            aug[i], aug[pv] = aug[pv], aug[i]
            div = aug[i][i]
            if abs(div) < 1e-15:
                continue
            for j in range(i, m + 1):
                aug[i][j] /= div
            for r in range(m):
                if r != i:
                    f = aug[r][i]
                    for j in range(i, m + 1):
                        aug[r][j] -= f * aug[i][j]
        alpha = [aug[i][m] for i in range(m)]
        if it == 0:
            alpha_l2 = list(alpha)
        cur = [float(tgt[y]) + sum(alpha[k] * float(basis[k][y]) for k in range(m)) for y in range(n)]
        p_exp = min(2.0 * (1.16 ** it), 32.0)
        mx = max(abs(v) for v in cur) or 1.0
        weights = [(abs(v) / mx + 1e-3) ** (p_exp - 2.0) for v in cur]
    return alpha_l2, alpha


def build_for_order(d: int):
    t0 = time.time()
    m_bits = 2 * d - 1
    w_bits = 2 * d + 1
    n_psi = 1 << m_bits
    n_w = 1 << w_bits
    u_tab = [step_window(x, w_bits) for x in range(n_w)]
    low_masks = [mask for mask in range(n_w) if mask.bit_count() < d]

    rows = []
    rhs = []
    for mask in low_masks:
        acc = [0] * n_psi
        for x in range(n_w):
            sgn = -1 if ((x & mask).bit_count() & 1) else 1
            acc[u_tab[x]] += sgn
            acc[(x >> 1) & (n_psi - 1)] -= sgn
        rows.append(acc[1:])
        rhs.append(-n_w if mask == 2 else 0)

    m_eq = len(rows)
    n_var = n_psi - 1
    mod_p = (1 << 255) - 19
    mat = [[v % mod_p for v in r] + [b % mod_p] for r, b in zip(rows, rhs)]
    piv_cols = []
    r_idx = 0
    for c in range(n_var):
        piv = next((i for i in range(r_idx, m_eq) if mat[i][c] != 0), None)
        if piv is None:
            continue
        mat[r_idx], mat[piv] = mat[piv], mat[r_idx]
        inv = pow(mat[r_idx][c], mod_p - 2, mod_p)
        rr = mat[r_idx]
        for j in range(c, n_var + 1):
            rr[j] = (rr[j] * inv) % mod_p
        for i in range(m_eq):
            if i != r_idx and mat[i][c] != 0:
                f = mat[i][c]
                ri = mat[i]
                for j in range(c, n_var + 1):
                    ri[j] = (ri[j] - f * rr[j]) % mod_p
        piv_cols.append(c)
        r_idx += 1

    piv_set = set(piv_cols)
    free_cols = [c for c in range(n_var) if c not in piv_set]
    k_dim = len(free_cols)

    x0_p, x0_q = [0] * n_var, [1] * n_var
    for ri, pc in enumerate(piv_cols):
        x0_p[pc], x0_q[pc] = rat_recon(mat[ri][n_var], mod_p)

    vp = [[0] * n_var for _ in range(k_dim)]
    vq = [[1] * n_var for _ in range(k_dim)]
    for k, fc in enumerate(free_cols):
        vp[k][fc] = 1
        for ri, pc in enumerate(piv_cols):
            vp[k][pc], vq[k][pc] = rat_recon((-mat[ri][fc]) % mod_p, mod_p)

    def lcm(a, b):
        return a * b // math.gcd(a, b)

    mod_d = 1
    for q in x0_q:
        mod_d = lcm(mod_d, q)
    for k in range(k_dim):
        for q in vq[k]:
            mod_d = lcm(mod_d, q)

    x0 = [x0_p[j] * (mod_d // x0_q[j]) for j in range(n_var)]
    vk = [[vp[k][j] * (mod_d // vq[k][j]) for j in range(n_var)] for k in range(k_dim)]

    for i in range(m_eq):
        assert sum(rows[i][j] * x0[j] for j in range(n_var)) == mod_d * rhs[i]
        for k in range(k_dim):
            assert sum(rows[i][j] * vk[k][j] for j in range(n_var)) == 0

    print(f"[d={d}] linear algebra done in {time.time() - t0:.2f}s: rank={len(piv_cols)}, K={k_dim}, D={mod_d}", flush=True)

    # Exact HNF of integer nullspace lattice
    t1 = time.time()
    h = intersect_congruence_hnf(vk, mod_d)
    det_h = 1
    for i in range(k_dim):
        det_h *= h[i][i]
    print(f"[d={d}] HNF done in {time.time() - t1:.2f}s, det(H)={det_h}", flush=True)

    w_basis = [[1] * n_psi]
    for i in range(k_dim):
        vec = [0]
        for j in range(n_var):
            num = sum(h[i][t] * vk[t][j] for t in range(k_dim))
            assert num % mod_d == 0
            vec.append(num // mod_d)
        w_basis.append(vec)

    # Check every nullspace basis vector annihilates all low Walsh modes
    for vec in w_basis:
        o_v = [vec[u_tab[x]] - vec[(x >> 1) & (n_psi - 1)] for x in range(n_w)]
        w_v = fwht(o_v)
        assert all(w_v[mask] == 0 for mask in low_masks)

    t2 = time.time()
    # LLL-reduce the non-constant basis vectors first (keep [1]*n_psi separately!)
    reduced_nonconst = lll_reduce(w_basis[1:])
    # Also include constant vector for Babai rounding (mean-zero projection)
    reduced_full = lll_reduce([[1] * n_psi] + reduced_nonconst)
    print(f"[d={d}] LLL done in {time.time() - t2:.2f}s, min vector L2={math.sqrt(min(sum(x*x for x in v) for v in reduced_full)):.3f}", flush=True)

    # Find smallest S_min in [1, 2, 4, 8] with exact CRT solution
    pe_list = factor_int(mod_d)
    s_min = None
    psi_part = None
    for s_try in [1, 2, 4, 8]:
        sols = []
        ok_all = True
        for p, pe in pe_list:
            sp = solve_mod_pe(x0, vk, s_try, p, pe)
            if sp is None:
                ok_all = False
                break
            sols.append((pe, sp))
        if not ok_all:
            continue
        m_crt = [0] * k_dim
        for k in range(k_dim):
            val = 0
            for pe, sp in sols:
                mi = mod_d // pe
                inv = pow(mi, -1, pe)
                val = (val + sp[k] * mi * inv) % mod_d
            m_crt[k] = val
        psi_try = [0]
        for j in range(n_var):
            num_j = s_try * x0[j] + sum(m_crt[k] * vk[k][j] for k in range(k_dim))
            assert num_j % mod_d == 0
            psi_try.append(num_j // mod_d)
        s_min = s_try
        psi_part = psi_try
        break

    assert s_min is not None and psi_part is not None

    # Optimize for mult in [1, 2, 4, 8]
    candidates = []
    for mult in [1, 2, 4, 8]:
        s_val = s_min * mult
        tgt = [mult * v for v in psi_part]
        # Candidate A: direct Babai rounding on LLL basis
        c_babai = babai_reduce(tgt, reduced_full)
        c_babai, m_babai = local_search(c_babai, reduced_nonconst, s_val, u_tab, n_psi, n_w, max_passes=60)
        # Candidate B: round around continuous L2 / IRLS optimum (using HNF? Wait: apply Babai to remainder!)
        best_c, best_m = c_babai, m_babai
        # Verify exact FWHT!
        o_arr = [
            (s_val * (-1 if ((x >> 1) & 1) else 1)) + best_c[u_tab[x]] - best_c[(x >> 1) & (n_psi - 1)]
            for x in range(n_w)
        ]
        w_arr = fwht(o_arr)
        assert all(w_arr[mask] == 0 for mask in low_masks)
        osc, linf, o_sq = best_m
        l2_norm = math.sqrt(o_sq / n_w) / s_val
        linf_o = max(abs(v) for v in o_arr) / s_val
        info = {
            "d": d,
            "S": s_val,
            "M": m_bits,
            "W": w_bits,
            "osc": osc,
            "osc_over_S": round(osc / s_val, 4),
            "min_val": min(best_c),
            "max_val": max(best_c),
            "psi_linf": linf,
            "O_l2_over_S": round(l2_norm, 4),
            "O_linf_over_S": round(linf_o, 4),
            "walsh_verified": True,
            "psi": best_c,
        }
        candidates.append(info)
        print(
            f"  [d={d}, S={s_val}] osc={osc} (osc/S={osc/s_val:.3f}), "
            f"range=[{min(best_c)}, {max(best_c)}], ||O||_2/S={l2_norm:.3f}, ||O||_inf/S={linf_o:.3f}",
            flush=True,
        )

    # Pick smallest S meeting target slack; otherwise best osc/S
    target_cap = 32.0 if d == 4 else 75.0
    chosen = next((c for c in candidates if c["osc_over_S"] <= target_cap), None)
    if chosen is None:
        chosen = min(candidates, key=lambda c: (c["osc_over_S"], c["S"]))
    print(f"[d={d}] CHOSEN S={chosen['S']}, osc={chosen['osc']} (osc/S={chosen['osc_over_S']}), total={time.time()-t0:.2f}s")
    return chosen, candidates


def to_lean_vec(vals, depth: int, indent: str = "  ") -> str:
    """Format a list of 2^depth ints as a Lean Vec depth tree in MSB-first site order!
    IMPORTANT:
      In Python, bit 0 of index y is site 0, bit 1 is site 1, ..., bit (M-1) is site M-1!
      In Lean Vec.eval (.node l r) row off:
        if row off then eval r row (off + 1) else eval l row (off + 1)
      So at the TOP of the tree we branch on site 0 (bit 0 of y),
      recursing on even y (l: bit 0 = 0) and odd y (r: bit 0 = 1) shifted right by 1!
    """
    if depth == 0:
        assert len(vals) == 1
        return f".leaf ({vals[0]})" if vals[0] < 0 else f".leaf {vals[0]}"
    evens = vals[0::2]
    odds = vals[1::2]
    if depth <= 3:
        return f"(.node {to_lean_vec(evens, depth - 1, '')} {to_lean_vec(odds, depth - 1, '')})"
    nxt = indent + "  "
    return (
        f"(.node\n{nxt}{to_lean_vec(evens, depth - 1, nxt)}\n"
        f"{nxt}{to_lean_vec(odds, depth - 1, nxt)})"
    )


def verify_lean_tree_convention(chosen):
    """Double-check MSB-first/site-0-first Vec.eval matches Python step_window."""
    d = chosen["d"]
    m_bits = chosen["M"]
    w_bits = chosen["W"]
    s_val = chosen["S"]
    psi = chosen["psi"]

    def build_tree(vals, depth):
        if depth == 0:
            return vals[0]
        return (build_tree(vals[0::2], depth - 1), build_tree(vals[1::2], depth - 1))

    tree = build_tree(psi, m_bits)

    def eval_tree(t, row_bits, off):
        if isinstance(t, int):
            return t
        return eval_tree(t[1] if row_bits[off] else t[0], row_bits, off + 1)

    for x in range(1 << w_bits):
        row = {p: ((x >> (p + 1)) & 1) for p in range(-1, w_bits - 1)}
        step_row = {p: row[p - 1] ^ (row[p] | row[p + 1]) for p in range(0, m_bits)}
        z0 = s_val * (-1 if row[0] else 1)
        val_lean = z0 + eval_tree(tree, step_row, 0) - eval_tree(tree, row, 0)
        val_py = z0 + psi[step_window(x, w_bits)] - psi[(x >> 1) & ((1 << m_bits) - 1)]
        assert val_lean == val_py
    print(f"[d={d}] Lean Vec.eval convention cross-check PASSED on all {1 << w_bits} windows!")


def main():
    c4, all4 = build_for_order(4)
    verify_lean_tree_convention(c4)
    c5, all5 = build_for_order(5)
    verify_lean_tree_convention(c5)

    out_json = Path(__file__).resolve().parents[1] / "docs/avenue1_certificates.json"
    out_json.write_text(
        json.dumps(
            {
                "chosen_d4": c4,
                "candidates_d4": [{k: v for k, v in x.items() if k != "psi"} for x in all4],
                "chosen_d5": c5,
                "candidates_d5": [{k: v for k, v in x.items() if k != "psi"} for x in all5],
            },
            indent=2,
        )
    )
    out_lean_trees = Path(__file__).resolve().parents[1] / "scripts/avenue1_trees.txt"
    out_lean_trees.write_text(
        f"-- psi4 (d=4, M=7, S={c4['S']}, osc={c4['osc']})\n"
        f"{to_lean_vec(c4['psi'], 7, '  ')}\n\n"
        f"-- psi5 (d=5, M=9, S={c5['S']}, osc={c5['osc']})\n"
        f"{to_lean_vec(c5['psi'], 9, '  ')}\n"
    )
    print(f"Wrote {out_json} and {out_lean_trees}")


if __name__ == "__main__":
    main()
