#!/usr/bin/env python3
"""Synthesize compact exact physical dual witnesses physDual2..physDual6 for
sharp minimum-width impossibility proofs (m = 2*d - 2, d = 2..6)."""

from __future__ import annotations

import os
import json
import math
from pathlib import Path
import random
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import colab_witness_search as sw  # noqa: E402

SCRATCH = Path(os.environ.get("ORDER6_SCRATCH", Path(__file__).resolve().parents[2] / "data/order_six_walsh"))
sys.path.insert(0, str(SCRATCH))
import probe_order6_walsh as po  # noqa: E402
import reduce_d6_fast as rd  # noqa: E402


def verify_phys_dual(d: int, m: int, pd: list[int]) -> tuple[bool, int]:
    w = m + 2
    nw = 1 << w
    nm = 1 << m
    assert len(pd) == nw
    # 1. Check allHighZero d (fwht pd)
    fw = sw.fwht_exact(pd)
    for msk in range(nw):
        if msk.bit_count() >= d and fw[msk] != 0:
            return False, 0
    # 2. Check A_pt^T pd == 0 (i.e. adjPullStep pd == adjPad pd for every u in 0..2^m-1)
    adj_pull = [0] * nm
    adj_pad = [0] * nm
    for v in range(nw):
        adj_pull[sw.step_window(v, m)] += pd[v]
        adj_pad[(v >> 1) & (nm - 1)] += pd[v]
    if adj_pull != adj_pad:
        return False, 0
    # 3. Check dot(pd, spin0Vec(1, m)) != 0
    dot0 = sum(pd[v] * (-1 if ((v >> 1) & 1) else 1) for v in range(nw))
    return (dot0 != 0), dot0


def synth_dual(d: int, m: int, n_primes: int, max_free: int, n_trials_small: int = 8):
    t0 = time.time()
    bin_path = SCRATCH / "order6_walsh_helper"
    masks = sw.low_weight_masks(m + 2, d)
    row0 = masks.index(2)
    dual_map = [i for i in range(len(masks)) if i != row0]
    w = m + 2
    nw = 1 << w

    if d <= 4:
        rng = random.Random(200 + d)
        best = None
        for tr in range(n_trials_small):
            order = list(range(len(dual_map)))
            if tr == 0:
                order.sort(key=lambda idx: (masks[dual_map[idx]].bit_count(), masks[dual_map[idx]]))
            else:
                rng.shuffle(order)
            fin = SCRATCH / f"sdual_d{d}.in"
            fout = SCRATCH / f"sdual_d{d}.out"
            po.write_input(fin, 0, m, d, po.PRIMES32[:n_primes], col_order=order)
            subprocess.check_call([str(bin_path), "1", str(fin), str(fout), "0"])
            rk, n_free, np_u, piv_cols, free_cols, raw = po.read_output(fout)
            res = po.crt_reconstruct_all(raw, po.PRIMES32[:n_primes], rk, 1, 0)
            if res is None:
                continue
            D, x0_pq, _ = res
            y = [0] * nw
            y[masks[row0]] = D
            for i, col in enumerate(piv_cols):
                p, q = x0_pq[i]
                y[masks[dual_map[col]]] = p * (D // q)
            pd = sw.fwht_exact(y)
            g = math.gcd(*[abs(v) for v in pd if v != 0])
            pd = [v // g for v in pd]
            ok, dot0 = verify_phys_dual(d, m, pd)
            assert ok
            mx = max(abs(v) for v in pd)
            if best is None or mx < best[0]:
                best = (mx, dot0, pd)
        mx, dot0, pd = best
        out = {"d": d, "m": m, "max_abs": mx, "dot0": dot0, "phys_dual": pd}
        (SCRATCH / f"dual_d{d}.json").write_text(json.dumps(out))
        print(f"[dual d={d} m={m}] max|leaf|={mx}, dot0={dot0} ({time.time()-t0:.2f}s)", flush=True)
        return

    # For d = 5 and d = 6: use full or max_free dual nullspace + HNF + 1D-LLL + BigInt-LLL!
    order = list(range(len(dual_map)))
    # Put low-weight masks in pivot columns first so high-weight masks become free!
    order.sort(key=lambda idx: (masks[dual_map[idx]].bit_count(), masks[dual_map[idx]]))
    fin = SCRATCH / f"sdual_d{d}.in"
    fout = SCRATCH / f"sdual_d{d}.out"
    po.write_input(fin, 0, m, d, po.PRIMES32[:n_primes], col_order=order)
    subprocess.check_call([str(bin_path), "1", str(fin), str(fout), str(max_free)])
    rk, n_free, np_u, piv_cols, free_cols, raw = po.read_output(fout)
    res = po.crt_reconstruct_all(raw, po.PRIMES32[:n_primes], rk, 1 + n_free, n_free)
    assert res is not None, f"CRT failed on dual d={d} with {n_primes} primes"
    D, x0_pq, vk_pq = res
    print(f"[dual d={d} m={m}] rk={rk} n_free={n_free} D_digits={len(str(D))} crt={time.time()-t0:.2f}s", flush=True)

    # Compute exact integer dual basis in y-space (only nonzero on `masks`, length len(masks))
    # First check direct y_0 and vk_i after gcd!
    x0_int = [p * (D // q) for p, q in x0_pq]
    vk_int = [[vk_pq[k][i][0] * (D // vk_pq[k][i][1]) for i in range(rk)] for k in range(n_free)]

    # Build HNF of [x0_int] + vk_int mod D
    H_aug = po.intersect_congruence_hnf_fast([x0_int] + vk_int, D)
    print(f"[dual d={d}] H_aug ({n_free+1}x{n_free+1}) y0[row0]={H_aug[0][0]} [{time.time()-t0:.2f}s]", flush=True)

    # Represent each dual vector directly in compact `masks`-space (len = len(masks))!
    # Wait: even better, remember physDual = fwht(y), which is orthogonal, so LLL on y_full == LLL on physDual!
    # Wait: y_full has zeros outside `masks`, so ||physDual||^2 = 2^w * ||y||^2!!
    # Reducing in `masks`-space (len = 385 for d=5, 1585 for d=6) is MUCH faster than len = 4096!
    n_m = len(masks)
    def y_from_hrow(hrow, inc_x0: bool):
        y = [0] * n_m
        if inc_x0:
            s_val = hrow[0]
            ms = hrow[1:]
        else:
            s_val = 0
            ms = hrow
        y[row0] = s_val
        for i, col in enumerate(piv_cols):
            num = s_val * x0_int[i] + sum(ms[k] * vk_int[k][i] for k in range(n_free))
            assert num % D == 0
            y[dual_map[col]] = num // D
        for k, fc in enumerate(free_cols):
            y[dual_map[fc]] = ms[k]
        return y

    y_tgt = y_from_hrow(H_aug[0], True)
    y_basis = [y_from_hrow(H_aug[1 + i][1:], False) for i in range(n_free)]

    # Collapse huge coordinates via exact unimodular 1D LLL on blocks of 40!
    # Find reference column with largest median |entry|
    big_col = max(range(n_m), key=lambda c: max(abs(r[c]) for r in y_basis))
    print(f"[dual d={d}] before 1D-LLL: max|y| digits={len(str(max(max(abs(x) for x in r) for r in y_basis)))}, ref_col={big_col}", flush=True)
    for r_it in range(4):
        idxs = [i for i in range(n_free) if max(abs(x) for x in y_basis[i]) > 10**6]
        if not idxs:
            break
        # Sort by size descending and take blocks of ~40 with stride
        idxs.sort(key=lambda i: max(abs(x) for x in y_basis[i]), reverse=True)
        n_blk = max(1, (len(idxs) + 39) // 40)
        if r_it == 0:
            blks = [idxs[b * 40 : (b + 1) * 40] for b in range(n_blk)]
        else:
            blks = [idxs[b::n_blk] for b in range(n_blk)]
        for blk in blks:
            if len(blk) >= 2:
                rd.apply_block(y_basis, blk, n_m, col_ref=big_col)
        mx_b = max(max(abs(x) for x in r) for r in y_basis)
        print(f"[dual d={d}] 1D-LLL round {r_it}: max|y| digits={len(str(mx_b))} [{time.time()-t0:.2f}s]", flush=True)
        if mx_b < 10**6:
            break

    # Also reduce y_tgt against y_basis on big_col!
    rd.reduce_target_by_basis(y_tgt, y_basis, col_ref=big_col)
    print(f"[dual d={d}] y_tgt after col-reduce: max|y| digits={len(str(max(abs(x) for x in y_tgt)))}", flush=True)

    # Run lll_bigint on [y_basis] + [y_tgt]! (Note: include y_tgt in lattice reduction with small weight or reduce y_basis first then Babai!)
    lll_in = SCRATCH / f"lll_dual_d{d}.in"
    lll_out = SCRATCH / f"lll_dual_d{d}.out"
    with open(lll_in, "w") as f:
        f.write(f"{len(y_basis)} {n_m} 1\n")
        for r in y_basis:
            f.write(" ".join(str(x) for x in r) + "\n")
        f.write(" ".join(str(x) for x in y_tgt) + "\n")
    print(f"[dual d={d}] Running lll_bigint ({len(y_basis)} x {n_m})...", flush=True)
    subprocess.check_call([str(SCRATCH / "lll_bigint"), str(lll_in), str(lll_out), "99"])

    with open(lll_out) as f:
        mm, d2, ht2 = map(int, f.readline().split())
        red_y = [list(map(int, f.readline().split())) for _ in range(mm)]
        red_tgt = list(map(int, f.readline().split()))

    # Convert red_tgt AND any short vector in red_y with y[row0] != 0 to physDual, pick smallest max|leaf|!
    best = None
    cands = [("tgt", red_tgt)] + [(f"b{i}", v) for i, v in enumerate(red_y) if v[row0] != 0]
    for label, yv in cands:
        yf = [0] * nw
        for msk, val in zip(masks, yv):
            yf[msk] = val
        pd = sw.fwht_exact(yf)
        g = math.gcd(*[abs(v) for v in pd if v != 0])
        pd = [v // g for v in pd]
        ok, dot0 = verify_phys_dual(d, m, pd)
        if not ok:
            continue
        mx = max(abs(v) for v in pd)
        if best is None or mx < best[0]:
            best = (mx, dot0, label, pd)
    assert best is not None, f"No valid dual candidate found for d={d}!"
    mx, dot0, label, pd = best
    out = {"d": d, "m": m, "max_abs": mx, "dot0": dot0, "src": label, "phys_dual": pd}
    (SCRATCH / f"dual_d{d}.json").write_text(json.dumps(out))
    print(f"[dual d={d} m={m}] BEST ({label}): max|leaf|={mx} (digits={len(str(mx))}), dot0={dot0} [{time.time()-t0:.2f}s]", flush=True)


def main():
    synth_dual(2, 2, 8, 0)
    synth_dual(3, 4, 8, 0)
    synth_dual(4, 6, 12, 0)
    synth_dual(5, 8, 16, 129)
    synth_dual(6, 10, 28, 180)


if __name__ == "__main__":
    main()
