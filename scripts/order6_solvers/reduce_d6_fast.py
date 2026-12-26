#!/usr/bin/env python3
"""Collapse 115-digit Order-6 HNF basis to tiny integers via exact unimodular 1D LLL,
then run exact BigInt LLL + Babai + 1-opt/2-opt local search for psi6."""

from __future__ import annotations

import os
import json
import math
from pathlib import Path
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import colab_witness_search as sw  # noqa: E402
import build_avenue1_certificates as bac  # noqa: E402

SCRATCH = Path(os.environ.get("ORDER6_SCRATCH", Path(__file__).resolve().parents[2] / "data/order_six_walsh"))


def small_lll_1d(vals: list[int], scale_e: int = 1, delta_num: int = 99, delta_den: int = 100) -> list[list[int]]:
    m = len(vals)
    max_v = max(abs(x) for x in vals)
    shift = max(120, max_v.bit_length() + 64)
    half = 1 << (shift - 1)
    B = [[scale_e if j == i else 0 for j in range(m)] + [vals[i]] for i in range(m)]
    B.sort(key=lambda r: abs(r[-1]))
    bstar = [[0] * (m + 1) for _ in range(m)]
    mu = [[0] * m for _ in range(m)]
    bnorm = [0] * m
    gs_upto = 0

    def ensure_gs(tk: int):
        nonlocal gs_upto
        while gs_upto <= tk:
            i = gs_upto
            bi = B[i]
            vi = [x << shift for x in bi]
            for j in range(i):
                nj = bnorm[j]
                if nj > 0:
                    bj = bstar[j]
                    dot_ij = sum(bi[t] * bj[t] for t in range(m + 1))
                    mij = (dot_ij << shift) // nj
                    mu[i][j] = mij
                    for t in range(m + 1):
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
        red = False
        for j in range(k - 1, -1, -1):
            q = (mu[k][j] + half) >> shift
            if q != 0:
                red = True
                bk, bj = B[k], B[j]
                for t in range(m + 1):
                    bk[t] -= q * bj[t]
                for t in range(j):
                    mu[k][t] -= q * mu[j][t]
                mu[k][j] -= q << shift
        if red:
            gs_upto = k
            ensure_gs(k)
        lhs = bnorm[k] * delta_den << (2 * shift)
        rhs = (delta_num * (1 << (2 * shift)) - delta_den * mu[k][k - 1] * mu[k][k - 1]) * bnorm[k - 1]
        if lhs < rhs:
            B[k], B[k - 1] = B[k - 1], B[k]
            gs_upto = k - 1
            k = max(k - 1, 1)
        else:
            k += 1
    return B


def apply_block(rows: list[list[int]], idxs: list[int], dim: int, col_ref: int = 1):
    sub_vals = [rows[i][col_ref] for i in idxs]
    if max(abs(x) for x in sub_vals) < 10**6:
        return
    B = small_lll_1d(sub_vals, scale_e=1)
    m = len(idxs)
    new_vecs = []
    for r in B:
        u = r[:-1]
        vec = [0] * dim
        for ii in range(m):
            ui = u[ii]
            if ui == 0:
                continue
            src = rows[idxs[ii]]
            for c in range(dim):
                vec[c] += ui * src[c]
        new_vecs.append(vec)
    for ii, idx in enumerate(idxs):
        rows[idx] = new_vecs[ii]


def reduce_target_by_basis(tgt: list[int], rows: list[list[int]], col_ref: int = 1):
    # First greedy exact Euclidean on col_ref
    for _ in range(30):
        best_i = None
        best_val = None
        for i, r in enumerate(rows):
            v = abs(r[col_ref])
            if v > 0 and (best_val is None or v < best_val):
                best_val = v
                best_i = i
        if best_i is None or abs(tgt[col_ref]) < best_val:
            break
        q = (2 * tgt[col_ref] + (rows[best_i][col_ref] if tgt[col_ref] * rows[best_i][col_ref] > 0 else -rows[best_i][col_ref])) // (2 * rows[best_i][col_ref])
        if q == 0:
            break
        ri = rows[best_i]
        for c in range(len(tgt)):
            tgt[c] -= q * ri[c]


def main():
    t0 = time.time()
    p_in = SCRATCH / "lll_primal_d6.in"
    with open(p_in) as f:
        m, dim, ht = map(int, f.readline().split())
        rows = [list(map(int, f.readline().split())) for _ in range(m)]
        tgt = list(map(int, f.readline().split()))
    print(f"Loaded {m}x{dim} basis in {time.time()-t0:.2f}s", flush=True)

    # Round 1: 4 disjoint blocks covering rows[5..173] (169 rows)
    big_idxs = list(range(5, m))
    blocks = [big_idxs[0:42], big_idxs[42:84], big_idxs[84:126], big_idxs[126:]]
    for bi, blk in enumerate(blocks):
        apply_block(rows, blk, dim, col_ref=1)
        mx = max(max(abs(x) for x in rows[i]) for i in blk)
        print(f"Round 1 block {bi} ({len(blk)} rows): max|entry|={mx} (digits={len(str(mx))}) [{time.time()-t0:.2f}s]", flush=True)

    # Round 2: mix across blocks (4 staggered blocks of ~42 rows) to drop 10^13 -> ~10^3!
    # Also reduce every row against the shortest vector in rows[5:] on col_ref=1!
    for r_it in range(3):
        big_idxs.sort(key=lambda i: max(abs(x) for x in rows[i]), reverse=True)
        mx_all = max(max(abs(x) for x in rows[i]) for i in big_idxs)
        print(f"Before mixing round {r_it}: max|entry|={mx_all} (digits={len(str(mx_all))})", flush=True)
        if mx_all < 10**6:
            break
        # Strided blocks of ~43 rows so each block mixes huge & tiny!
        for off in range(4):
            blk = big_idxs[off::4]
            # Wait: check if max_val in blk is still > 10^6
            apply_block(rows, blk, dim, col_ref=1)
        mx_all2 = max(max(abs(x) for x in rows[i]) for i in big_idxs)
        print(f"After mixing round {r_it}: max|entry|={mx_all2} (digits={len(str(mx_all2))}) [{time.time()-t0:.2f}s]", flush=True)
        if mx_all2 < 10**6:
            break

    # Reduce target against rows[5:] on col_ref=1!
    reduce_target_by_basis(tgt, rows[5:], col_ref=1)
    print(f"After target col1 reduction: max|tgt|={max(abs(x) for x in tgt)} (digits={len(str(max(abs(x) for x in tgt)))})", flush=True)

    # Verify EVERY row still satisfies allLowZero 6!
    n_psi = 1 << 11
    n_w = 1 << 13
    low_masks = [0] + sw.low_weight_masks(13, 6)
    u_tab = [sw.step_window(x, 11) for x in range(n_w)]
    for i, v in enumerate(rows):
        ov = [v[u_tab[x]] - v[(x >> 1) & (n_psi - 1)] for x in range(n_w)]
        wv = sw.fwht_exact(ov)
        assert all(wv[msk] == 0 for msk in low_masks), f"Row {i} corrupted!"
    o0 = [(-1 if ((x >> 1) & 1) else 1) + tgt[u_tab[x]] - tgt[(x >> 1) & (n_psi - 1)] for x in range(n_w)]
    w0 = sw.fwht_exact(o0)
    assert all(w0[msk] == 0 for msk in low_masks), "Target corrupted!"
    print(f"ALL 174 rows + target verified exact in {time.time()-t0:.2f}s!", flush=True)

    # Write compact basis and run lll_bigint (now max|entry| <= ~10^4, exact in long double!)
    p_mid = SCRATCH / "lll_primal_d6_mid.in"
    p_out = SCRATCH / "lll_primal_d6_final.out"
    with open(p_mid, "w") as f:
        f.write(f"{m} {dim} 1\n")
        for r in rows:
            f.write(" ".join(str(x) for x in r) + "\n")
        f.write(" ".join(str(x) for x in tgt) + "\n")
    print("Running lll_bigint on compact basis...", flush=True)
    subprocess.check_call([str(SCRATCH / "lll_bigint"), str(p_mid), str(p_out), "99"])

    with open(p_out) as f:
        mm, d2, ht2 = map(int, f.readline().split())
        red_basis = [list(map(int, f.readline().split())) for _ in range(mm)]
        red_tgt = list(map(int, f.readline().split()))

    # Verify & center & 1-opt!
    nonconst = [v for v in red_basis if any(x != v[0] for x in v)]
    def eval_cand(s_val, cand, label):
        lo, hi = min(cand), max(cand)
        sh = (lo + hi) // 2
        c2 = [x - sh for x in cand]
        o_arr = [(s_val * (-1 if ((x >> 1) & 1) else 1)) + c2[u_tab[x]] - c2[(x >> 1) & (n_psi - 1)] for x in range(n_w)]
        w_arr = sw.fwht_exact(o_arr)
        assert all(w_arr[msk] == 0 for msk in low_masks)
        osc = max(c2) - min(c2)
        l2 = math.sqrt(sum(v * v for v in o_arr) / n_w) / s_val
        linf_o = max(abs(v) for v in o_arr) / s_val
        print(f"  [d=6 {label}] S={s_val} range=[{min(c2)}, {max(c2)}] osc={osc} (osc/S={osc/s_val:.3f}) L2/S={l2:.3f} Linf/S={linf_o:.3f}", flush=True)
        return {"d": 6, "m": 11, "S": s_val, "osc": osc, "min_val": min(c2), "max_val": max(c2), "l2_over_S": l2, "linf_over_S": linf_o, "psi": c2}

    best = eval_cand(1, red_tgt, "babai_S1")
    cur = list(best["psi"])
    best_osc = max(cur) - min(cur)
    best_linf = max(-min(cur), max(cur))
    for _ in range(40):
        imp = False
        for bi in nonconst:
            for sgn in (-1, 1):
                cand = [cur[t] + sgn * bi[t] for t in range(n_psi)]
                lo, hi = min(cand), max(cand)
                sh = (lo + hi) // 2
                lo -= sh; hi -= sh
                osc = hi - lo
                linf = max(-lo, hi)
                if (osc, linf) < (best_osc, best_linf):
                    cur = [v - sh for v in cand]
                    best_osc = osc
                    best_linf = linf
                    imp = True
                    break
        if not imp:
            break
    c1 = eval_cand(1, cur, "1opt_S1")
    if c1["osc"] < best["osc"]:
        best = c1

    out_p = SCRATCH / "psi_d6.json"
    out_p.write_text(json.dumps(best))
    print(f"Saved {out_p} in {time.time()-t0:.2f}s!", flush=True)


if __name__ == "__main__":
    main()
