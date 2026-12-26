#!/usr/bin/env python3
"""
Milestone 2 Cheap Feasibility Gate on Avenue 2 (0 teammate tokens).

Tests whether sw1sh's 2^Omega(N) light-cone apex lower bound via
Rule30ApexModels.even_zero_cleared_bounds (or directly via TriangularApexFamily)
has a provable inductive / triangular structure:

  Test A1: First/last differing output bit distribution for strided psiOdd (s=5, off=0, r=3m).
           Distinguishes true triangularity from birthday-paradox pseudorandom non-collision.
  Test A2: Search over short block codewords g0, g1 in {0,1}^s (s=2,3,4) for triangular psiOdd.
  Test B:  Opus 5.6's exact incremental extension gate (r=2..6):
           does a minimal clearing seed ev' of L_drop or L_trunc extend by <= 3 bits to clear L?
  Test C1: Multi-pulse direct TriangularApexFamily search with white-corridor prefixes.
  Test C2: Exact/greedy max triangular chain M_tri(N) and F2-rank of delta(L ++ R) for N=3..7.
"""

from __future__ import annotations

import json
import time
from collections import defaultdict
from pathlib import Path

DOCS_DIR = Path(__file__).resolve().parents[1] / "docs"
JSON_OUT = DOCS_DIR / "avenue2_feasibility_gate.json"
MD_OUT = DOCS_DIR / "avenue2_feasibility_gate.md"


def step_int(x: int) -> int:
    return x ^ ((x >> 1) | (x >> 2))


def apex_int(x: int, t: int) -> int:
    for _ in range(t):
        x = x ^ ((x >> 1) | (x >> 2))
    return x & 1


def delta_even(x: int, half_len: int) -> int:
    """delta(w) for even length 2*half_len: apex(w ++ [0]) ^ apex(w ++ [1])."""
    a0 = apex_int(x, half_len)
    a1 = apex_int(x | (1 << (2 * half_len)), half_len)
    return a0 ^ a1


def in_g0(x: int, half_len: int) -> bool:
    """InG0(w) for even length 2*half_len: all odd-index suffixes have apex 0."""
    for q in range(half_len):
        if apex_int(x >> (2 * q + 1), half_len - 1 - q):
            return False
    return True


def make_g0_from_bits(ev: list[int]) -> int:
    w = 0
    w_half = 0
    for a in reversed(ev):
        b = apex_int(w << 1, w_half)
        w = a | (b << 1) | (w << 2)
        w_half += 1
    return w


def make_g0_from_int(d: int, mask: int) -> int:
    w = 0
    for k in range(d - 1, -1, -1):
        a = (mask >> k) & 1
        b = apex_int(w << 1, d - 1 - k)
        w = a | (b << 1) | (w << 2)
    return w


def psi_odd_mask(r: int, w_int: int, d: int) -> int:
    """
    Returns r-bit int where bit k (0..r-1) is b_k:
      k = 0 is closest to w_int (L[2r-1]), k = r-1 is leftmost (L[1]).
    """
    cur = w_int
    cur_half = d
    out = 0
    for k in range(r):
        b = apex_int(cur << 1, cur_half)
        if b:
            out |= 1 << k
        cur = (b << 1) | (cur << 2)
        cur_half += 1
    return out


def odd_apices_int(L_odd_mask: int, r: int, S_int: int, d: int) -> int:
    """
    L_odd_mask has bit q (0..r-1) = L[2q+1].
    Returns r-bit mask of apices at odd indices 2q+1 (q=0..r-1) of L ++ S.
    Note: psi_odd_mask bit k corresponds to L[2*(r-1-k)+1] (reverse order of q).
    """
    L = 0
    for q in range(r):
        if (L_odd_mask >> q) & 1:
            L |= 1 << (2 * q + 1)
    x = L | (S_int << (2 * r))
    t = r + d
    out = 0
    for q in range(r):
        if apex_int(x >> (2 * q + 1), t - 1 - q):
            out |= 1 << q
    return out


def rev_bits(x: int, n: int) -> int:
    r = 0
    for i in range(n):
        if (x >> i) & 1:
            r |= 1 << (n - 1 - i)
    return r


def self_test() -> None:
    for d in range(1, 6):
        for m in range(1 << d):
            w = make_g0_from_int(d, m)
            assert in_g0(w, d), f"makeG0 not in G0 at d={d}, m={m}"
            assert delta_even(w, d) == 1, f"delta(makeG0) != 1 at d={d}, m={m}"
            # Verify odd_apices_int(rev_bits(psi_odd_mask(r, w, d), r), r, w, d) == 0
            if d <= 3:
                for r in [1, 2, 3]:
                    pm = psi_odd_mask(r, w, d)
                    Lm = rev_bits(pm, r)
                    assert odd_apices_int(Lm, r, w, d) == 0, f"psiOdd mismatch d={d}, r={r}, m={m}"


def test_a_psi_odd_triangularity() -> dict:
    print("=== TEST A1: First/Last Differing Output Bit for strided psiOdd (s=5, off=0, r=3m) ===")
    a1_rows = []
    for m in range(1, 8):
        s, off, r_mul = 5, 0, 3
        d = s * m
        r = r_mul * m
        vals = []
        for mask in range(1 << m):
            ev = [0] * d
            for j in range(m):
                ev[s * j + off] = (mask >> j) & 1
            w = make_g0_from_bits(ev)
            vals.append(psi_odd_mask(r, w, d))

        by_jmin: dict[int, list[int]] = defaultdict(list)
        by_jmax: dict[int, list[int]] = defaultdict(list)
        by_jmin_last: dict[int, list[int]] = defaultdict(list)
        by_jmax_last: dict[int, list[int]] = defaultdict(list)
        kfirst_zero_jmin: dict[int, int] = defaultdict(int)
        kfirst_cnt_jmin: dict[int, int] = defaultdict(int)
        collisions = 0

        for i in range(len(vals)):
            vi = vals[i]
            for j in range(i + 1, len(vals)):
                diff = vi ^ vals[j]
                if diff == 0:
                    collisions += 1
                    continue
                md = i ^ j
                jmin = (md & -md).bit_length() - 1
                jmax = md.bit_length() - 1
                kfirst = (diff & -diff).bit_length() - 1
                klast = diff.bit_length() - 1
                by_jmin[jmin].append(kfirst)
                by_jmax[jmax].append(kfirst)
                by_jmin_last[jmin].append(klast)
                by_jmax_last[jmax].append(klast)
                kfirst_cnt_jmin[jmin] += 1
                if kfirst == 0:
                    kfirst_zero_jmin[jmin] += 1

        jmin_ranges = {
            k: [min(v), max(v), round(kfirst_zero_jmin[k] / kfirst_cnt_jmin[k], 3)]
            for k, v in sorted(by_jmin.items())
        }
        jmax_ranges = {
            k: [min(v), max(v)]
            for k, v in sorted(by_jmax.items())
        }
        jmin_last_ranges = {
            k: [min(v), max(v)]
            for k, v in sorted(by_jmin_last.items())
        }
        jmax_last_ranges = {
            k: [min(v), max(v)]
            for k, v in sorted(by_jmax_last.items())
        }
        print(
            f"  m={m} (r={r}, collisions={collisions}): "
            f"k_first by j_min [lo,hi,P(0)]={jmin_ranges} | k_last by j_max={jmax_last_ranges}"
        )
        a1_rows.append({
            "m": m,
            "r": r,
            "d": d,
            "collisions": collisions,
            "kfirst_by_jmin": jmin_ranges,
            "kfirst_by_jmax": jmax_ranges,
            "klast_by_jmin": jmin_last_ranges,
            "klast_by_jmax": jmax_last_ranges,
        })

    print("\n=== TEST A2: Block Codeword Search (g0, g1 in {0,1}^s, s=2,3,4) for Triangular psiOdd ===")
    a2_hits = []
    for s in [2, 3, 4]:
        n_codes = 1 << s
        # Check for triangularity at m = 4 with r = s * m (and r = 2 * s * m for s=2,3)
        m = 4 if s <= 3 else 3
        r = 2 * s * m if s <= 2 else s * m
        best_sep = None
        triangular_codes = []
        injective_count = 0
        tested = 0
        for g0 in range(n_codes):
            b0 = [(g0 >> i) & 1 for i in range(s)]
            for g1 in range(g0 + 1, n_codes):
                b1 = [(g1 >> i) & 1 for i in range(s)]
                tested += 1
                vals = []
                for mask in range(1 << m):
                    ev = []
                    for j in range(m):
                        ev.extend(b1 if ((mask >> j) & 1) else b0)
                    vals.append(psi_odd_mask(r, make_g0_from_bits(ev), s * m))
                if len(set(vals)) < (1 << m):
                    continue
                injective_count += 1
                # Check if kfirst or klast separates jmin or jmax into strictly disjoint monotonic intervals
                ranges_kf_jmin = [[999, -1] for _ in range(m)]
                ranges_kl_jmin = [[999, -1] for _ in range(m)]
                ranges_kf_jmax = [[999, -1] for _ in range(m)]
                ranges_kl_jmax = [[999, -1] for _ in range(m)]
                for i in range(len(vals)):
                    for j in range(i + 1, len(vals)):
                        diff = vals[i] ^ vals[j]
                        md = i ^ j
                        jmin = (md & -md).bit_length() - 1
                        jmax = md.bit_length() - 1
                        kf = (diff & -diff).bit_length() - 1
                        kl = diff.bit_length() - 1
                        for arr, idx, val in [
                            (ranges_kf_jmin, jmin, kf),
                            (ranges_kl_jmin, jmin, kl),
                            (ranges_kf_jmax, jmax, kf),
                            (ranges_kl_jmax, jmax, kl),
                        ]:
                            if val < arr[idx][0]:
                                arr[idx][0] = val
                            if val > arr[idx][1]:
                                arr[idx][1] = val

                def is_disjoint_mono(rs: list[list[int]]) -> bool:
                    # Strictly increasing or strictly decreasing intervals
                    inc = all(rs[k][1] < rs[k + 1][0] for k in range(len(rs) - 1))
                    dec = all(rs[k][0] > rs[k + 1][1] for k in range(len(rs) - 1))
                    return inc or dec

                for name, rs in [
                    ("kf_jmin", ranges_kf_jmin),
                    ("kl_jmin", ranges_kl_jmin),
                    ("kf_jmax", ranges_kf_jmax),
                    ("kl_jmax", ranges_kl_jmax),
                ]:
                    if is_disjoint_mono(rs):
                        # Double check at m+1!
                        m2 = m + 1
                        r2 = (2 * s * m2) if s <= 2 else (s * m2)
                        vals2 = []
                        for mask in range(1 << m2):
                            ev = []
                            for j in range(m2):
                                ev.extend(b1 if ((mask >> j) & 1) else b0)
                            vals2.append(psi_odd_mask(r2, make_g0_from_bits(ev), s * m2))
                        r2_arr = [[999, -1] for _ in range(m2)]
                        ok2 = len(set(vals2)) == (1 << m2)
                        if ok2:
                            for i in range(len(vals2)):
                                for j in range(i + 1, len(vals2)):
                                    diff = vals2[i] ^ vals2[j]
                                    md = i ^ j
                                    idx = ((md & -md).bit_length() - 1) if "jmin" in name else (md.bit_length() - 1)
                                    val = ((diff & -diff).bit_length() - 1) if name.startswith("kf") else (diff.bit_length() - 1)
                                    if val < r2_arr[idx][0]:
                                        r2_arr[idx][0] = val
                                    if val > r2_arr[idx][1]:
                                        r2_arr[idx][1] = val
                            ok2 = is_disjoint_mono(r2_arr)
                        rec = {"s": s, "g0": b0, "g1": b1, "metric": name, "m_ranges": rs, "holds_at_m_plus_1": ok2, "m2_ranges": r2_arr if ok2 else None}
                        triangular_codes.append(rec)
                        if ok2:
                            a2_hits.append(rec)

        print(f"  s={s} (m={m}, r={r}, tested={tested}): injective={injective_count}, triangular_at_m={len(triangular_codes)}, survive_m+1={sum(1 for t in triangular_codes if t['holds_at_m_plus_1'])}")
        for t in triangular_codes[:6]:
            print(f"    g0={t['g0']} g1={t['g1']} {t['metric']} m_ranges={t['m_ranges']} m+1={t['holds_at_m_plus_1']}")
        if best_sep is None and triangular_codes:
            best_sep = triangular_codes[:6]

    return {"a1_strided_s5": a1_rows, "a2_block_hits_m_plus_1": a2_hits}


def test_b_incremental_extension() -> dict:
    print("\n=== TEST B: Opus 5.6 Incremental Clearing Extension Gate (r=2..5, plus r=6 sample) ===")
    # Precompute makeG0(d, m) for d <= 10 (only 1024 at d=10, super fast!)
    g0_by_d: dict[int, list[int]] = {}
    for d in range(0, 11):
        g0_by_d[d] = [make_g0_from_int(d, m) for m in range(1 << d)]

    # For r = 1..5, compute Clear(r, L_odd_mask) = list of (d, m) with d <= max_d[r] that clear L
    # Note: keep d <= 2r (for r=5, d <= 10!)
    # Optimize using psi_odd_mask directly!! Wait:
    # A suffix S = makeG0(d, m) clears L_odd_mask iff psi_odd_mask(r, S, d) == rev_bits(L_odd_mask, r)!!
    # That is 100x faster than iterating over all L x S!
    clear_map: dict[int, dict[int, set[tuple[int, int]]]] = {}
    min_seeds: dict[int, dict[int, list[tuple[int, int]]]] = {}
    max_d_for_r = {1: 4, 2: 5, 3: 7, 4: 9, 5: 10, 6: 10}

    for r in range(1, 6):
        cm: dict[int, set[tuple[int, int]]] = {L: set() for L in range(1 << r)}
        for d in range(0, max_d_for_r[r] + 1):
            for m, S in enumerate(g0_by_d[d]):
                pm = psi_odd_mask(r, S, d)
                Lm = rev_bits(pm, r)
                cm[Lm].add((d, m))
        clear_map[r] = cm
        ms: dict[int, list[tuple[int, int]]] = {}
        for L in range(1 << r):
            if cm[L]:
                md = min(dm[0] for dm in cm[L])
                ms[L] = sorted(dm for dm in cm[L] if dm[0] == md)
            else:
                ms[L] = []
        min_seeds[r] = ms
        d_worst = max(ms[L][0][0] for L in range(1 << r) if ms[L])
        unc = sum(1 for L in range(1 << r) if not ms[L])
        print(f"  Precomputed r={r} (d<={max_d_for_r[r]}): worst d_min={d_worst}, uncleared={unc}")

    def is_extension(child: tuple[int, int], parent: tuple[int, int], max_extra: int) -> bool:
        """True if parent (d2, m2) is obtained from child (d1, m1) by prepending or appending <= max_extra bits."""
        d1, m1 = child
        d2, m2 = parent
        if d2 < d1 or d2 - d1 > max_extra:
            return False
        # Appending at low end (ev2 = ev1 ++ p): m2 >> (d2 - d1) == m1
        # Prepending at high end (ev2 = p ++ ev1): m2 & ((1 << d1) - 1) == m1
        extra = d2 - d1
        mask1 = (1 << d1) - 1
        return ((m2 >> extra) == m1) or ((m2 & mask1) == m1)

    results = []
    for r in range(2, 6):
        for kind in ["drop_left", "drop_right"]:
            row = {"r": r, "kind": kind, "total_L": 1 << r}
            for c in [1, 2, 3]:
                b1_ok = 0
                b2_ok = 0
                for L in range(1 << r):
                    # L_odd_mask bit q = L[2q+1], q=0 is leftmost (index 1), q=r-1 is rightmost (index 2r-1)
                    if kind == "drop_left":
                        Lp = L >> 1  # removes q=0 (leftmost pair [0, b_{r-1}])
                    else:
                        Lp = L & ((1 << (r - 1)) - 1)  # removes q=r-1 (rightmost pair [0, b_0])
                    p_seeds = min_seeds[r - 1][Lp]
                    cand_parents = clear_map[r][L]
                    if p_seeds and any(is_extension(p_seeds[0], par, c) for par in cand_parents):
                        b1_ok += 1
                    if any(is_extension(ps, par, c) for ps in p_seeds for par in cand_parents):
                        b2_ok += 1
                row[f"B1_c{c}"] = round(b1_ok / (1 << r), 4)
                row[f"B2_c{c}"] = round(b2_ok / (1 << r), 4)
                row[f"B1_c{c}_cnt"] = b1_ok
                row[f"B2_c{c}_cnt"] = b2_ok
            print(
                f"  r={r} {kind:10s}: "
                f"B1(c=1,2,3)={row['B1_c1_cnt']},{row['B1_c2_cnt']},{row['B1_c3_cnt']}/{row['total_L']} | "
                f"B2(c=1,2,3)={row['B2_c1_cnt']},{row['B2_c2_cnt']},{row['B2_c3_cnt']}/{row['total_L']}"
            )
            results.append(row)

    # Quick r=6 check extending minimal r=5 seeds (with <= 3 extra bits, both sides)
    r6_res = []
    for kind in ["drop_left", "drop_right"]:
        for c in [1, 2, 3]:
            b1_ok = 0
            b2_ok = 0
            for L in range(1 << 6):
                Lp = (L >> 1) if kind == "drop_left" else (L & 31)
                p_seeds = min_seeds[5][Lp]
                target_pm = rev_bits(L, 6)

                def check_seed(ps: tuple[int, int]) -> bool:
                    d1, m1 = ps
                    mask1 = (1 << d1) - 1
                    for ex in range(0, c + 1):
                        d2 = d1 + ex
                        for pbits in range(1 << ex):
                            # Prepend pbits (high end)
                            m_pre = (pbits << d1) | m1
                            if psi_odd_mask(6, make_g0_from_int(d2, m_pre), d2) == target_pm:
                                return True
                            # Append pbits (low end)
                            if ex > 0:
                                m_app = (m1 << ex) | pbits
                                if psi_odd_mask(6, make_g0_from_int(d2, m_app), d2) == target_pm:
                                    return True
                    return False

                if p_seeds and check_seed(p_seeds[0]):
                    b1_ok += 1
                if any(check_seed(ps) for ps in p_seeds[:8]):
                    b2_ok += 1
            print(f"  r=6 {kind:10s} c={c}: B1={b1_ok}/64 | B2(<=8 min seeds)={b2_ok}/64")
            r6_res.append({"r": 6, "kind": kind, "c": c, "B1_cnt": b1_ok, "B2_cnt": b2_ok, "total": 64})

    return {"r2_to_r5": results, "r6_from_min_r5": r6_res}


def greedy_max_triangular(rows_masks: list[int], num_cols: int) -> tuple[int, list[int]]:
    """
    Finds a large upper-triangular submatrix: D[i, i] = 1 and D[i, j] = 0 for i < j.
    In column order j = M-1 down to 0, pick a row i with bit j = 1 that hasn't been picked,
    then restrict remaining rows to those with bit j = 0!
    Wait: that finds a submatrix where D[r_0, c_0]=1, and all r_k (k>0) have D[r_k, c_0]=0 -> lower-triangular!
    Equivalently: reversing order gives upper-triangular!
    Heuristic: at each step pick the column j with the MOST 0s among active rows that also has >= 1 one!
    """
    active_rows = list(range(len(rows_masks)))
    chain = []
    # Build integer bitset of active rows? Simple list is fine for <= 256 rows.
    # For speed, only consider columns that are nonzero on at least one active row!
    cols = list(range(num_cols))
    while active_rows:
        best_c = -1
        best_zeros = -1
        best_row = -1
        for c in cols:
            bit = 1 << c
            zeros = 0
            one_row = -1
            for ri in active_rows:
                if rows_masks[ri] & bit:
                    one_row = ri
                else:
                    zeros += 1
            if one_row != -1 and zeros > best_zeros:
                best_zeros = zeros
                best_c = c
                best_row = one_row
        if best_c == -1:
            break
        chain.append((best_row, best_c))
        bit = 1 << best_c
        active_rows = [ri for ri in active_rows if not (rows_masks[ri] & bit)]
        cols.remove(best_c)
    return len(chain), [x[0] for x in chain]


def f2_rank(rows_masks: list[int]) -> int:
    basis: dict[int, int] = {}
    for x in rows_masks:
        v = x
        while v:
            piv = v.bit_length() - 1
            if piv in basis:
                v ^= basis[piv]
            else:
                basis[piv] = v
                break
    return len(basis)


def test_c_direct_triangular() -> dict:
    print("\n=== TEST C1: Multi-Pulse Corridor Prefixes -> Max Triangular Chain M_tri ===")
    c1_res = []
    # Build prefix family L(x) with bits x_0..x_{m-1} separated by corridors of 0^g
    configs = [
        (3, [2, 2], 4),
        (3, [3, 3], 4),
        (3, [2, 4], 4),
        (4, [2, 2, 2], 4),
        (4, [2, 3, 4], 4),
    ]
    for m, gaps, max_s_extra in configs:
        positions = [0]
        for g in gaps:
            positions.append(positions[-1] + g + 1)
        K = positions[-1] + 1
        # Choose horizon N so K + max_slen <= 2*N + 1 with max_slen = K + max_s_extra
        N = (K + (K + max_s_extra) - 1 + 1) // 2
        max_slen = 2 * N + 1 - K
        if max_slen > 11:
            max_slen = 11
            N = (K + max_slen - 1) // 2
        prefixes = []
        for x in range(1 << m):
            L = 0
            for j in range(m):
                if (x >> j) & 1:
                    L |= 1 << positions[j]
            prefixes.append(L)
        # Candidate suffix pairs: fixed suffix length slen with (K + slen) odd, flipping last bit!
        row_masks = [0] * len(prefixes)
        col_idx = 0
        # Limit to slen <= min(max_slen, 9) so <= ~512 cols
        cap_s = min(max_slen, 9)
        for slen in range(1, cap_s + 1):
            if (K + slen) % 2 == 0:
                continue
            half_t = (K + slen - 1) // 2
            for sm in range(1 << (slen - 1)):
                R0 = sm << K
                R1 = R0 | (1 << (K + slen - 1))
                col_bits = 0
                for ri, L in enumerate(prefixes):
                    dval = apex_int(L | R0, half_t) ^ apex_int(L | R1, half_t)
                    if dval:
                        row_masks[ri] |= 1 << col_idx
                if col_bits == 0:
                    pass
                col_idx += 1
        rk = f2_rank(row_masks)
        mtri, _ = greedy_max_triangular(row_masks, col_idx)
        lin_rec = (N + 1) // 2 + 1
        print(f"  m={m} gaps={gaps} K={K} N={N} cols={col_idx}: F2-rank={rk}/{1<<m}, M_tri={mtri}/{1<<m} vs kit_linear={lin_rec}")
        c1_res.append({"m": m, "gaps": gaps, "K": K, "N": N, "cols": col_idx, "rank": rk, "M_tri": mtri, "kit_linear": lin_rec})

    print("\n=== TEST C2: Full Arbitrary-Prefix Matrix D[L, (R, R flip last)] at K=N, N=3..6 ===")
    c2_res = []
    for N in [3, 4, 5, 6]:
        K = N
        max_slen = N + 1
        # Collect pairs (slen, sm) where (K + slen) is odd and slen <= N + 1
        # For N=6: 2^6 = 64 prefixes, slen in {1,3,5,7} -> 1+4+16+64 = 85 pairs (tiny and exact!)
        prefixes = list(range(1 << K))
        row_masks = [0] * len(prefixes)
        col_idx = 0
        for slen in range(1, max_slen + 1):
            if (K + slen) % 2 == 0:
                continue
            half_t = (K + slen - 1) // 2
            for sm in range(1 << (slen - 1)):
                R0 = sm << K
                R1 = R0 | (1 << (K + slen - 1))
                for ri, L in enumerate(prefixes):
                    if apex_int(L | R0, half_t) ^ apex_int(L | R1, half_t):
                        row_masks[ri] |= 1 << col_idx
                col_idx += 1
        rk = f2_rank(row_masks)
        mtri, _ = greedy_max_triangular(row_masks, col_idx)
        lin_rec = (N + 1) // 2 + 1
        # Also compare against even_zero_cleared_bounds M at horizon N (using r + d_min(r) <= N from Opus table)
        ez_map = {3: 2, 4: 4, 5: 4, 6: 4}  # r=1->N=2, r=2->N=4, r=3->N=7
        print(f"  N={N} (K={K}, prefixes={1<<K}, cols={col_idx}): F2-rank={rk}, M_tri(greedy)={mtri}, kit_linear={lin_rec}, ez_2^r={ez_map[N]}")
        c2_res.append({"N": N, "K": K, "prefixes": 1 << K, "cols": col_idx, "rank": rk, "M_tri_greedy": mtri, "kit_linear": lin_rec, "ez_pow2": ez_map[N]})

    # Also test N = 7 with K = 6 (64 prefixes, slen in {2,4,6,8} -> 2+8+32+128 = 170 cols, super fast!)
    for N, K in [(7, 6), (8, 7)]:
        max_slen = 2 * N + 1 - K
        prefixes = list(range(1 << K))
        row_masks = [0] * len(prefixes)
        col_idx = 0
        for slen in range(1, max_slen + 1):
            if (K + slen) % 2 == 0:
                continue
            half_t = (K + slen - 1) // 2
            for sm in range(1 << (slen - 1)):
                R0 = sm << K
                R1 = R0 | (1 << (K + slen - 1))
                for ri, L in enumerate(prefixes):
                    if apex_int(L | R0, half_t) ^ apex_int(L | R1, half_t):
                        row_masks[ri] |= 1 << col_idx
                col_idx += 1
        rk = f2_rank(row_masks)
        mtri, _ = greedy_max_triangular(row_masks, col_idx)
        lin_rec = (N + 1) // 2 + 1
        print(f"  N={N} (K={K}, prefixes={1<<K}, cols={col_idx}): F2-rank={rk}, M_tri(greedy)={mtri}, kit_linear={lin_rec}")
        c2_res.append({"N": N, "K": K, "prefixes": 1 << K, "cols": col_idx, "rank": rk, "M_tri_greedy": mtri, "kit_linear": lin_rec})

    return {"c1_corridor": c1_res, "c2_full_matrix": c2_res}


def write_md(payload: dict) -> None:
    lines = [
        "# Milestone 2 — Avenue 2 Feasibility Gate Report",
        "",
        "> **Mode:** Coordinator-only pure-Python probe (`0` teammate tokens).  ",
        "> **Script:** [gate_avenue2_feasibility.py](../scripts/gate_avenue2_feasibility.py)  ",
        f"> **Runtime:** `{payload['runtime_sec']}s`",
        "",
        "## 1. Test A1 — `psiOdd` First/Last Differing Bit Analysis (`s=5, off=0, r=3m`)",
        "",
        "| `m` | `r` | Collisions | `k_first` by `j_min` (`[lo, hi, P(0)]`) | `k_last` by `j_max` (`[lo, hi]`) |",
        "| :--- | :--- | :--- | :--- | :--- |",
    ]
    for row in payload["test_a"]["a1_strided_s5"]:
        lines.append(
            f"| `{row['m']}` | `{row['r']}` | `{row['collisions']}` | `{row['kfirst_by_jmin']}` | `{row['klast_by_jmax']}` |"
        )
    lines += [
        "",
        f"## 2. Test A2 — Block Codeword Triangularity Search (`s = 2, 3, 4`)",
        "",
        f"- Hits surviving `m -> m + 1`: **`{len(payload['test_a']['a2_block_hits_m_plus_1'])}`**",
        "",
        "## 3. Test B — Incremental Clearing Extension Gate (`r = 2..5` and `r = 6`)",
        "",
        "| `r` | Parent drop | `B1` (`c=1,2,3`) | `B2` (`c=1,2,3`) |",
        "| :--- | :--- | :--- | :--- |",
    ]
    for row in payload["test_b"]["r2_to_r5"]:
        t = row["total_L"]
        lines.append(
            f"| `{row['r']}` | `{row['kind']}` | "
            f"`{row['B1_c1_cnt']},{row['B1_c2_cnt']},{row['B1_c3_cnt']}/{t}` | "
            f"`{row['B2_c1_cnt']},{row['B2_c2_cnt']},{row['B2_c3_cnt']}/{t}` |"
        )
    lines += [
        "",
        "### `r = 6` extension from minimal `r = 5` seeds",
        "",
        "| Parent drop | `c` | `B1` | `B2 (<=8 min seeds)` |",
        "| :--- | :--- | :--- | :--- |",
    ]
    for row in payload["test_b"]["r6_from_min_r5"]:
        lines.append(f"| `{row['kind']}` | `{row['c']}` | `{row['B1_cnt']}/{row['total']}` | `{row['B2_cnt']}/{row['total']}` |")
    lines += [
        "",
        "## 4. Test C — Direct `TriangularApexFamily` & $\\mathbb{F}_2$-Rank Measurements",
        "",
        "### C1 — Multi-pulse corridor prefixes",
        "",
        "| `m` | `gaps` | `K` | `N` | `cols` | $\\mathbb{F}_2$-rank | `M_tri` (greedy) | Kit linear `(N+1)/2+1` |",
        "| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |",
    ]
    for row in payload["test_c"]["c1_corridor"]:
        lines.append(
            f"| `{row['m']}` | `{row['gaps']}` | `{row['K']}` | `{row['N']}` | `{row['cols']}` | "
            f"`{row['rank']}/{1<<row['m']}` | `{row['M_tri']}/{1<<row['m']}` | `{row['kit_linear']}` |"
        )
    lines += [
        "",
        "### C2 — Full arbitrary-prefix matrix `D[L, (R, R flip last)]`",
        "",
        "| `N` | `K` | Prefixes | `cols` | $\\mathbb{F}_2$-rank | `M_tri` (greedy) | Kit linear `(N+1)/2+1` |",
        "| :--- | :--- | :--- | :--- | :--- | :--- | :--- |",
    ]
    for row in payload["test_c"]["c2_full_matrix"]:
        lines.append(
            f"| `{row['N']}` | `{row['K']}` | `{row['prefixes']}` | `{row['cols']}` | "
            f"`{row['rank']}` | `{row['M_tri_greedy']}` | `{row['kit_linear']}` |"
        )
    MD_OUT.write_text("\n".join(lines) + "\n", encoding="utf-8")


def main() -> None:
    t0 = time.monotonic()
    self_test()
    print("Self-test passed: makeG0 in G0, delta=1, psiOdd matches odd_apices_int==0.")
    ta = test_a_psi_odd_triangularity()
    tb = test_b_incremental_extension()
    tc = test_c_direct_triangular()
    payload = {
        "runtime_sec": round(time.monotonic() - t0, 2),
        "test_a": ta,
        "test_b": tb,
        "test_c": tc,
    }
    JSON_OUT.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    write_md(payload)
    print(f"\nDone in {payload['runtime_sec']}s. Wrote {MD_OUT} and {JSON_OUT}.")


if __name__ == "__main__":
    main()
