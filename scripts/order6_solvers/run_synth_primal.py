#!/usr/bin/env python3
"""Run exact HNF + BigInt-LLL + Babai + local search on primal d=2,3,6."""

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
sys.path.insert(0, str(SCRATCH))
import probe_order6_walsh as po  # noqa: E402


def verify_and_save(d: int, m: int, n_primes: int, mults=(1, 2)):
    t0 = time.time()
    primes = po.PRIMES32[:n_primes]
    fout = SCRATCH / f"primal_d{d}_m{m}.out"
    rk, n_free, np_used, piv_cols, free_cols, raw = po.read_output(fout)
    res = po.crt_reconstruct_all(raw, primes, rk, 1 + n_free, n_free)
    assert res is not None
    D, x0_pq, vk_pq = res
    x0_int = [p * (D // q) for p, q in x0_pq]
    vk_int = [[vk_pq[k][i][0] * (D // vk_pq[k][i][1]) for i in range(rk)] for k in range(n_free)]

    H_aug = po.intersect_congruence_hnf_fast([x0_int] + vk_int, D)
    S_min = H_aug[0][0]
    print(f"[d={d} m={m}] S_min={S_min}", flush=True)
    # Full basis length n_psi = 2^m
    n_psi = 1 << m
    n_w = 1 << (m + 2)
    low_masks = sw.low_weight_masks(m + 2, d)
    low_masks_with0 = [0] + low_masks
    u_tab = [sw.step_window(x, m) for x in range(n_w)]

    def vec_from_hrow(hrow, include_x0: bool):
        vec = [0] * n_psi
        if include_x0:
            s_val = hrow[0]
            ms = hrow[1:]
        else:
            s_val = 0
            ms = hrow
        for i, col in enumerate(piv_cols):
            num = (s_val * x0_int[i]) + sum(ms[k] * vk_int[k][i] for k in range(n_free))
            assert num % D == 0
            vec[col + 1] = num // D
        for k, fc in enumerate(free_cols):
            vec[fc + 1] = ms[k]
        return vec

    psi_part = vec_from_hrow(H_aug[0], True)
    # Verify particular solution!
    o0 = [(S_min * (-1 if ((x >> 1) & 1) else 1)) + psi_part[u_tab[x]] - psi_part[(x >> 1) & (n_psi - 1)] for x in range(n_w)]
    w0 = sw.fwht_exact(o0)
    assert all(w0[msk] == 0 for msk in low_masks_with0), "psi_part verification failed!"

    w_basis = [[1] * n_psi]
    for i in range(n_free):
        v = vec_from_hrow(H_aug[1 + i][1:], False)
        ov = [v[u_tab[x]] - v[(x >> 1) & (n_psi - 1)] for x in range(n_w)]
        wv = sw.fwht_exact(ov)
        assert all(wv[msk] == 0 for msk in low_masks_with0), f"nullvec {i} failed!"
        w_basis.append(v)

    # First LLL-reduce w_basis[1:] (and include [1]*n_psi for Babai!)
    lll_in = SCRATCH / f"lll_primal_d{d}.in"
    lll_out = SCRATCH / f"lll_primal_d{d}.out"
    with open(lll_in, "w") as f:
        f.write(f"{len(w_basis)} {n_psi} 1\n")
        for row in w_basis:
            f.write(" ".join(str(x) for x in row) + "\n")
        f.write(" ".join(str(x) for x in psi_part) + "\n")
    print(f"[d={d}] Calling lll_bigint ({len(w_basis)} x {n_psi})...", flush=True)
    subprocess.check_call([str(SCRATCH / "lll_bigint"), str(lll_in), str(lll_out), "99"])

    with open(lll_out) as f:
        mm, dim, ht = map(int, f.readline().split())
        red_basis = [list(map(int, f.readline().split())) for _ in range(mm)]
        red_target = list(map(int, f.readline().split()))

    # Verify reduced vectors still satisfy nullspace!
    nonconst = []
    for v in red_basis:
        if any(x != v[0] for x in v):
            nonconst.append(v)
        ov = [v[u_tab[x]] - v[(x >> 1) & (n_psi - 1)] for x in range(n_w)]
        wv = sw.fwht_exact(ov)
        assert all(wv[msk] == 0 for msk in low_masks_with0)

    def check_cand(s_val, cand, label):
        lo, hi = min(cand), max(cand)
        sh = (lo + hi) // 2
        c2 = [x - sh for x in cand]
        o_arr = [(s_val * (-1 if ((x >> 1) & 1) else 1)) + c2[u_tab[x]] - c2[(x >> 1) & (n_psi - 1)] for x in range(n_w)]
        w_arr = sw.fwht_exact(o_arr)
        assert all(w_arr[msk] == 0 for msk in low_masks_with0)
        osc = max(c2) - min(c2)
        l2 = math.sqrt(sum(v * v for v in o_arr) / n_w) / s_val
        linf_o = max(abs(v) for v in o_arr) / s_val
        print(f"  [d={d} {label}] S={s_val} range=[{min(c2)}, {max(c2)}] osc={osc} (osc/S={osc/s_val:.3f}) L2/S={l2:.3f} Linf/S={linf_o:.3f}", flush=True)
        return {"S": s_val, "osc": osc, "min_val": min(c2), "max_val": max(c2), "l2_over_S": l2, "linf_over_S": linf_o, "psi": c2}

    best = check_cand(S_min, red_target, "babai_raw")
    # Run quick 1-opt/2-opt local search (for d <= 3 full, for d == 6 1-opt!)
    if d <= 3:
        cur, met = bac.local_search(red_target, nonconst, S_min, u_tab, n_psi, n_w, max_passes=40)
        cand_ls = check_cand(S_min, cur, "local_search")
        if (cand_ls["osc"], cand_ls["S"]) < (best["osc"], best["S"]):
            best = cand_ls
    else:
        # 1-opt pass on d=6 (fast!) + try mult=2 Babai!
        cur = list(red_target)
        lo, hi = min(cur), max(cur)
        sh = (lo + hi) // 2
        cur = [x - sh for x in cur]
        best_osc = max(cur) - min(cur)
        best_linf = max(-min(cur), max(cur))
        for p_it in range(30):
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
        cand_1 = check_cand(S_min, cur, "1opt_S1")
        if cand_1["osc"] < best["osc"]:
            best = cand_1
        # Also test S=2 via Babai in red_basis!
        for mult in mults:
            if mult == 1:
                continue
            tgt2 = [mult * x for x in red_target]
            b2_in = SCRATCH / f"lll_primal_d{d}_m{mult}.in"
            b2_out = SCRATCH / f"lll_primal_d{d}_m{mult}.out"
            # Run only Babai? Better: just do Python Babai on red_basis (fast for 174 x 2048!)
            c2 = bac.babai_reduce(tgt2, red_basis)
            cand_m = check_cand(S_min * mult, c2, f"babai_S{S_min * mult}")
            if cand_m["osc"] / cand_m["S"] < best["osc"] / best["S"] - 0.1:
                print(f"    (note: S={S_min * mult} improves osc/S!)", flush=True)

    out_p = SCRATCH / f"psi_d{d}.json"
    out_p.write_text(json.dumps({"d": d, "m": m, **best}))
    print(f"[d={d}] Saved {out_p} in {time.time()-t0:.2f}s\n", flush=True)


def main():
    verify_and_save(2, 3, 8)
    verify_and_save(3, 5, 8)
    verify_and_save(6, 11, 28, mults=(1, 2))


if __name__ == "__main__":
    main()
