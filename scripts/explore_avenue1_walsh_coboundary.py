#!/usr/bin/env python3
"""
Avenue 1 Exploration: Higher-Order 1-Step Walsh Coboundary Staircase for Rule 30 Problem 2.

Spin convention (matching Rule30FixedWalsh.lean):
    z_p = spin(x_p) = -1 if x_p == 1 else +1   (i.e. (-1)^{x_p}).
Rule 30 physical step:
    x'(p) = x(p - 1) ^ (x(p) | x(p + 1)).
Koopman pullback T(f) = f o U:
    T(z_p) = (1/2) * z_{p-1} * (-1 + z_p + z_{p+1} + z_p * z_{p+1}).

Experiments:
  1. Universal Monomial Degree-Raising Hypothesis:
     For each mask S with min(S) = 0 and |S| = k (k = 1, 2, 3, 4), test whether
     there exists a local coboundary phi_S such that chi_S + (T - I)(phi_S) has
     only Walsh terms of weight >= k + 1.
  2. Exact Integer 1-Step Potentials Psi_d on [0, 2d - 2] (window [-1, 2d - 1])
     for d = 2, 3, 4, 5, plus weight-bounded mod-p probes for d = 6, 7.
  3. Single-seed trajectory diagnostics (N = 8192 steps) and Period-5 3/5-density torus.
"""

from __future__ import annotations

import itertools
import json
import math
import time
from fractions import Fraction
from pathlib import Path

MOD = 1_000_000_007
INV2 = (MOD + 1) // 2
NINV2 = MOD - INV2

DOCS_DIR = Path(__file__).resolve().parents[1] / "docs"
JSON_OUT = DOCS_DIR / "avenue1_exploration_results.json"
MD_OUT = DOCS_DIR / "avenue1_exploration_results.md"


def koopman_step_exact(poly: dict[int, Fraction], bit_idx: int) -> dict[int, Fraction]:
    b0 = 1 << bit_idx
    b1 = 1 << (bit_idx + 1)
    b2 = 1 << (bit_idx + 2)
    terms = (
        (b0, Fraction(-1, 2)),
        (b0 ^ b1, Fraction(1, 2)),
        (b0 ^ b2, Fraction(1, 2)),
        (b0 ^ b1 ^ b2, Fraction(1, 2)),
    )
    out: dict[int, Fraction] = {}
    for pm, pv in poly.items():
        for tm, tv in terms:
            nm = pm ^ tm
            nv = out.get(nm, Fraction(0)) + pv * tv
            if nv:
                out[nm] = nv
            elif nm in out:
                del out[nm]
    return out


def koopman_mask_exact(mask: int) -> dict[int, Fraction]:
    """Pullback T(chi_mask) where bit k of mask is site p0+k; output base is p0-1."""
    poly = {0: Fraction(1)}
    k = 0
    m = mask
    while m:
        if m & 1:
            poly = koopman_step_exact(poly, k)
        m >>= 1
        k += 1
    return poly


def koopman_step_mod(poly: dict[int, int], bit_idx: int) -> dict[int, int]:
    b0 = 1 << bit_idx
    b1 = 1 << (bit_idx + 1)
    b2 = 1 << (bit_idx + 2)
    terms = (
        (b0, NINV2),
        (b0 ^ b1, INV2),
        (b0 ^ b2, INV2),
        (b0 ^ b1 ^ b2, INV2),
    )
    out: dict[int, int] = {}
    for pm, pv in poly.items():
        for tm, tv in terms:
            nm = pm ^ tm
            nv = (out.get(nm, 0) + pv * tv) % MOD
            if nv:
                out[nm] = nv
            elif nm in out:
                del out[nm]
    return out


def koopman_cache_mod(max_bits: int) -> list[dict[int, int]]:
    kp: list[dict[int, int]] = [{0: 1}] + [{} for _ in range((1 << max_bits) - 1)]
    for j in range(max_bits):
        step_bit = 1 << j
        for low in range(step_bit):
            kp[low | step_bit] = koopman_step_mod(kp[low], j)
    return kp


def koopman_mask_mod(mask: int) -> dict[int, int]:
    poly = {0: 1}
    k = 0
    m = mask
    while m:
        if m & 1:
            poly = koopman_step_mod(poly, k)
        m >>= 1
        k += 1
    return poly


def coboundary_col_mod(s: int, kp_poly: dict[int, int]) -> dict[int, int]:
    c = dict(kp_poly)
    sh = s << 1
    nv = (c.get(sh, 0) - 1) % MOD
    if nv:
        c[sh] = nv
    elif sh in c:
        del c[sh]
    return c


def coboundary_col_exact(s: int) -> dict[int, Fraction]:
    c = koopman_mask_exact(s)
    sh = s << 1
    nv = c.get(sh, Fraction(0)) - Fraction(1)
    if nv:
        c[sh] = nv
    elif sh in c:
        del c[sh]
    return c


def eval_chi(mask: int, w: int) -> int:
    return -1 if (mask & w).bit_count() & 1 else 1


def step_word(w: int, out_width: int) -> int:
    out = 0
    for j in range(out_width):
        b0 = (w >> j) & 1
        b1 = (w >> (j + 1)) & 1
        b2 = (w >> (j + 2)) & 1
        out |= (b0 ^ (b1 | b2)) << j
    return out


def fwht_int(arr: list[int]) -> list[int]:
    a = list(arr)
    n = len(a)
    h = 1
    while h < n:
        step = h * 2
        for i in range(0, n, step):
            for j in range(i, i + h):
                x = a[j]
                y = a[j + h]
                a[j] = x + y
                a[j + h] = x - y
        h = step
    return a


def format_mask_sites(mask: int, base: int) -> str:
    sites = [str(base + j) for j in range(mask.bit_length()) if (mask >> j) & 1]
    return "{" + ",".join(sites) + "}"


def format_poly_exact(poly: dict[int, Fraction], base: int, max_terms: int = 24) -> str:
    items = sorted(poly.items(), key=lambda kv: (kv[0].bit_count(), kv[0]))
    if len(items) > max_terms:
        shown = items[:max_terms]
        tail = f" ... (+{len(items) - max_terms} more terms)"
    else:
        shown = items
        tail = ""
    parts = []
    for m, v in shown:
        if m == 0:
            parts.append(f"{v}")
        else:
            sites = [f"z_{base + j}" for j in range(m.bit_length()) if (m >> j) & 1]
            parts.append(f"({v})*{'*'.join(sites)}")
    return " + ".join(parts) + tail


def self_test_koopman() -> None:
    for s in range(16):
        p = koopman_mask_exact(s)
        for w in range(64):
            lhs = sum(float(v) * eval_chi(m, w) for m, v in p.items())
            rhs = eval_chi(s, step_word(w, 4))
            assert abs(lhs - rhs) < 1e-12, f"Koopman mismatch at s={s}, w={w}: {lhs} != {rhs}"


def solve_mod_with_combo(
    cols_list: list[tuple[int, dict[int, int]]],
    tgt_mask: int,
    deg_lt: int,
    max_time: float = 15.0,
) -> tuple[bool, list[int] | None, int, bool]:
    """
    Checks if -chi_{tgt_mask} lies in span of low-degree projections (|m| < deg_lt) of cols_list.
    Returns (solved, used_local_masks, rank, timed_out).
    """
    t0 = time.monotonic()
    basis: dict[int, tuple[dict[int, int], int, dict[int, int]]] = {}
    for s_mask, col in cols_list:
        if time.monotonic() - t0 > max_time:
            return False, None, len(basis), True
        vec = {m: v for m, v in col.items() if m.bit_count() < deg_lt}
        if not vec:
            continue
        combo = {s_mask: 1}
        while vec:
            piv = min(vec.keys())
            if piv in basis:
                bvec, inv_bp, bcombo = basis[piv]
                fac = (vec[piv] * inv_bp) % MOD
                for bm, bv in bvec.items():
                    nv = (vec.get(bm, 0) - fac * bv) % MOD
                    if nv:
                        vec[bm] = nv
                    else:
                        vec.pop(bm, None)
                for bm, bv in bcombo.items():
                    nv = (combo.get(bm, 0) - fac * bv) % MOD
                    if nv:
                        combo[bm] = nv
                    else:
                        combo.pop(bm, None)
            else:
                basis[piv] = (vec, pow(vec[piv], MOD - 2, MOD), combo)
                break
        # Check early if target is already solvable!
        if len(basis) % 64 == 0:
            if _reduce_target_mod(basis, tgt_mask, deg_lt) is not None:
                sol_combo = _reduce_target_mod(basis, tgt_mask, deg_lt)
                assert sol_combo is not None
                return True, sorted(sol_combo.keys()), len(basis), False

    sol_combo = _reduce_target_mod(basis, tgt_mask, deg_lt)
    if sol_combo is not None:
        return True, sorted(sol_combo.keys()), len(basis), False
    return False, None, len(basis), False


def _reduce_target_mod(
    basis: dict[int, tuple[dict[int, int], int, dict[int, int]]],
    tgt_mask: int,
    deg_lt: int,
) -> dict[int, int] | None:
    if tgt_mask.bit_count() >= deg_lt:
        return {}
    tgt = {tgt_mask: MOD - 1}
    sol: dict[int, int] = {}
    while tgt:
        piv = min(tgt.keys())
        if piv not in basis:
            return None
        bvec, inv_bp, bcombo = basis[piv]
        fac = (tgt[piv] * inv_bp) % MOD
        for bm, bv in bvec.items():
            nv = (tgt.get(bm, 0) - fac * bv) % MOD
            if nv:
                tgt[bm] = nv
            else:
                tgt.pop(bm, None)
        for bm, bv in bcombo.items():
            nv = (sol.get(bm, 0) + fac * bv) % MOD
            if nv:
                sol[bm] = nv
            else:
                sol.pop(bm, None)
    return sol


def solve_mod_fast(
    cols_list: list[tuple[int, dict[int, int]]],
    tgt_mask: int,
    deg_lt: int,
    max_time: float = 15.0,
) -> tuple[bool, int, bool]:
    t0 = time.monotonic()
    basis: dict[int, tuple[dict[int, int], int]] = {}
    for _s_mask, col in cols_list:
        if time.monotonic() - t0 > max_time:
            return False, len(basis), True
        vec = {m: v for m, v in col.items() if m.bit_count() < deg_lt}
        while vec:
            piv = min(vec.keys())
            if piv in basis:
                bvec, inv_bp = basis[piv]
                fac = (vec[piv] * inv_bp) % MOD
                for bm, bv in bvec.items():
                    nv = (vec.get(bm, 0) - fac * bv) % MOD
                    if nv:
                        vec[bm] = nv
                    else:
                        vec.pop(bm, None)
            else:
                basis[piv] = (vec, pow(vec[piv], MOD - 2, MOD))
                break
    tgt = {tgt_mask: MOD - 1} if tgt_mask.bit_count() < deg_lt else {}
    while tgt:
        piv = min(tgt.keys())
        if piv not in basis:
            return False, len(basis), False
        bvec, inv_bp = basis[piv]
        fac = (tgt[piv] * inv_bp) % MOD
        for bm, bv in bvec.items():
            nv = (tgt.get(bm, 0) - fac * bv) % MOD
            if nv:
                tgt[bm] = nv
            else:
                tgt.pop(bm, None)
    return True, len(basis), False


def solve_exact_on_subset(
    used_masks: list[int],
    tgt_mask: int,
    deg_lt: int,
) -> dict[int, Fraction] | None:
    """Solves exact rational linear system restricted to used_masks."""
    basis: dict[int, tuple[dict[int, Fraction], dict[int, Fraction]]] = {}
    for s_mask in used_masks:
        col = coboundary_col_exact(s_mask)
        vec = {m: v for m, v in col.items() if m.bit_count() < deg_lt}
        combo = {s_mask: Fraction(1)}
        while vec:
            piv = min(vec.keys())
            if piv in basis:
                bvec, bcombo = basis[piv]
                fac = vec[piv] / bvec[piv]
                for bm, bv in bvec.items():
                    nv = vec.get(bm, Fraction(0)) - fac * bv
                    if nv:
                        vec[bm] = nv
                    else:
                        vec.pop(bm, None)
                for bm, bv in bcombo.items():
                    nv = combo.get(bm, Fraction(0)) - fac * bv
                    if nv:
                        combo[bm] = nv
                    else:
                        combo.pop(bm, None)
            else:
                basis[piv] = (vec, combo)
                break
    tgt = {tgt_mask: Fraction(-1)} if tgt_mask.bit_count() < deg_lt else {}
    sol: dict[int, Fraction] = {}
    while tgt:
        piv = min(tgt.keys())
        if piv not in basis:
            return None
        bvec, bcombo = basis[piv]
        fac = tgt[piv] / bvec[piv]
        for bm, bv in bvec.items():
            nv = tgt.get(bm, Fraction(0)) - fac * bv
            if nv:
                tgt[bm] = nv
            else:
                tgt.pop(bm, None)
        for bm, bv in bcombo.items():
            nv = sol.get(bm, Fraction(0)) + fac * bv
            if nv:
                sol[bm] = nv
            else:
                sol.pop(bm, None)
    return sol


def verify_exact_lift(
    sol_psi: dict[int, Fraction],
    tgt_mask: int,
    deg_lt: int,
) -> tuple[bool, int, dict[int, Fraction]]:
    """Computes full exact Walsh expansion of chi_{tgt_mask} + (T - I)(sol_psi)."""
    total: dict[int, Fraction] = {tgt_mask: Fraction(1)}
    for s_mask, coeff in sol_psi.items():
        col = coboundary_col_exact(s_mask)
        for m, v in col.items():
            nv = total.get(m, Fraction(0)) + coeff * v
            if nv:
                total[m] = nv
            elif m in total:
                del total[m]
    min_deg = min((m.bit_count() for m in total), default=999)
    return min_deg >= deg_lt, min_deg, total


def generate_masks_by_deg(n_bits: int, max_deg: int, max_cols: int | None = None) -> list[int]:
    masks: list[int] = []
    for d in range(1, min(n_bits, max_deg) + 1):
        for comb in itertools.combinations(range(n_bits), d):
            m = 0
            for b in comb:
                m |= 1 << b
            masks.append(m)
            if max_cols is not None and len(masks) >= max_cols:
                return masks
    return masks


def build_cols_for_support(min_site: int, max_site: int, max_deg: int | None = None) -> list[tuple[int, dict[int, int]]]:
    """
    phi supported on [min_site, max_site].
    Output masks are represented relative to base = min_site - 1.
    """
    m_width = max_site - min_site + 1
    deg_cap = m_width if max_deg is None else min(m_width, max_deg)
    masks = generate_masks_by_deg(m_width, deg_cap)
    if m_width <= 10:
        kp = koopman_cache_mod(m_width)
        return [(s, coboundary_col_mod(s, kp[s])) for s in masks]
    return [(s, coboundary_col_mod(s, koopman_mask_mod(s))) for s in masks]


def experiment_1_monomial_lifting() -> dict:
    print("=== EXPERIMENT 1: Universal Monomial Degree-Raising ===")
    results: dict = {}

    # 1a. Check explicit gadget phi_{0} = -4 * z_1 * z_2 * z_3
    # With base min_site = 0, mask for {1, 2, 3} is 0b1110; shifted to base -1, z_0 is bit 1.
    phi0 = {0b1110: Fraction(-4)}
    ok0, min_deg0, rem0 = verify_exact_lift(phi0, 1 << 1, 2)
    print(f"Explicit gadget -4*z1*z2*z3 for z0: ok={ok0}, min_deg={min_deg0}, num_terms={len(rem0)}")
    print(f"  Expansion (base=-1): {format_poly_exact(rem0, -1, max_terms=16)}")
    # Check whether site -1 appears at all
    touches_m1 = any((m & 1) != 0 for m in rem0)
    print(f"  Touches site -1? {touches_m1}")
    results["explicit_z0_gadget"] = {
        "phi": "-4*z_1*z_2*z_3",
        "ok": ok0,
        "min_deg": min_deg0,
        "num_terms": len(rem0),
        "touches_site_minus1": touches_m1,
        "expansion": format_poly_exact(rem0, -1, max_terms=24),
    }

    # Helper to search minimal overhang ov for lifting S (0 in S, sorted)
    def search_mask(
        sites: list[int],
        allow_left: bool,
        max_m_width: int = 10,
        max_deg_cap: int | None = None,
        exact_gadget: bool = False,
        max_time: float = 8.0,
    ) -> dict:
        min_site = 0 if allow_left else 1
        max_s = max(sites)
        k = len(sites)
        # In base = min_site - 1: site p corresponds to bit p - (min_site - 1)
        out_base = min_site - 1
        tgt_mask = 0
        for p in sites:
            tgt_mask |= 1 << (p - out_base)
        for ov in range(0, 8):
            max_site = max_s + ov
            m_width = max_site - min_site + 1
            if m_width > max_m_width:
                return {
                    "sites": sites,
                    "allow_left": allow_left,
                    "found": False,
                    "reason": f"hit m_width cap {max_m_width} (last ov={ov-1})",
                }
            cap = m_width if max_deg_cap is None else min(m_width, max_deg_cap)
            # First try smaller degree caps to find sparsest gadget if exact_gadget
            if exact_gadget:
                for dcap in range(k, cap + 1):
                    if m_width >= 10 and dcap > 6:
                        continue
                    cols = build_cols_for_support(min_site, max_site, max_deg=dcap)
                    ok, used, rank, to = solve_mod_with_combo(cols, tgt_mask, k + 1, max_time=max_time)
                    if ok and used is not None:
                        sol = solve_exact_on_subset(used, tgt_mask, k + 1)
                        assert sol is not None
                        vok, vmind, vrem = verify_exact_lift(sol, tgt_mask, k + 1)
                        assert vok
                        return {
                            "sites": sites,
                            "allow_left": allow_left,
                            "found": True,
                            "min_overhang": ov,
                            "phi_support": [min_site, max_site],
                            "phi_width": m_width,
                            "phi_max_deg": max(s.bit_count() for s in sol),
                            "phi_terms": len(sol),
                            "out_terms": len(vrem),
                            "min_surviving_deg": vmind,
                            "phi_expr": format_poly_exact(sol, min_site, max_terms=18),
                        }
                    if to:
                        return {
                            "sites": sites,
                            "allow_left": allow_left,
                            "found": False,
                            "reason": f"timeout at ov={ov}, dcap={dcap}",
                        }
            else:
                cols = build_cols_for_support(min_site, max_site, max_deg=cap)
                ok, rank, to = solve_mod_fast(cols, tgt_mask, k + 1, max_time=max_time)
                if ok:
                    return {
                        "sites": sites,
                        "allow_left": allow_left,
                        "found": True,
                        "min_overhang": ov,
                        "phi_support": [min_site, max_site],
                        "phi_width": m_width,
                        "deg_cap_used": cap,
                        "rank": rank,
                    }
                if to:
                    return {
                        "sites": sites,
                        "allow_left": allow_left,
                        "found": False,
                        "reason": f"timeout at ov={ov}",
                    }
        return {"sites": sites, "allow_left": allow_left, "found": False, "reason": "ov > 7"}

    # 1b. k = 1
    k1_res = []
    for al in [False, True]:
        r = search_mask([0], allow_left=al, max_m_width=7, exact_gadget=True)
        print(f"  k=1 S=[0] allow_left={al}: {r}")
        k1_res.append(r)
    results["k1"] = k1_res

    # 1c. k = 2: S = {0, delta} for delta = 1..6
    k2_res = []
    for delta in range(1, 7):
        for al in [False, True]:
            ex = delta <= 4 and al is False
            r = search_mask(
                [0, delta],
                allow_left=al,
                max_m_width=10,
                max_deg_cap=(6 if delta >= 5 else None),
                exact_gadget=(delta <= 4),
                max_time=10.0,
            )
            tag = f"ov={r.get('min_overhang')}" if r["found"] else f"FAIL({r.get('reason')})"
            expr = f" | {r['phi_expr']}" if "phi_expr" in r and delta <= 4 and al else ""
            print(f"  k=2 S=[0,{delta}] allow_left={str(al):5s}: {tag} support={r.get('phi_support')} deg={r.get('phi_max_deg')} terms={r.get('phi_terms')}{expr}")
            k2_res.append(r)
    results["k2"] = k2_res

    # Explicit test of gap-3 factorization: phi_{0,3} = (-4 * z1 z2 z3) * z3 = -4 * z1 * z2? Wait!
    # Because z_3^2 = 1! Check!
    phi_03_fact = {0b0110: Fraction(-4)}  # z_1 * z_2 (base 0)
    ok_03, md_03, rem_03 = verify_exact_lift(phi_03_fact, (1 << 1) | (1 << 4), 3)
    print(f"  Factor check (-4*z1*z2) for z0*z3: ok={ok_03}, min_deg={md_03}, num_terms={len(rem_03)}")
    # Also check (-4 * z1 z2 z3) * (z3 -> shifted) for gap 4: S={0,4}, phi = -4*z1*z2*z3*z4
    phi_04_fact = {0b11110: Fraction(-4)}  # z_1 z_2 z_3 z_4 (base 0)
    ok_04, md_04, rem_04 = verify_exact_lift(phi_04_fact, (1 << 1) | (1 << 5), 3)
    print(f"  Factor check (-4*z1*z2*z3*z4) for z0*z4: ok={ok_04}, min_deg={md_04}, num_terms={len(rem_04)}")
    results["gap_factor_checks"] = {
        "S_0_3_minus4_z1z2": {"ok": ok_03, "min_deg": md_03, "num_terms": len(rem_03)},
        "S_0_4_minus4_z1z2z3z4": {"ok": ok_04, "min_deg": md_04, "num_terms": len(rem_04)},
    }

    # 1d. k = 3: ALL masks [0, a, b] with 0 < a < b <= 7 (21 masks)
    print("  Testing all 21 weight-3 masks [0, a, b], 0 < a < b <= 7 (allow_left=True):")
    k3_res = []
    for a, b in itertools.combinations(range(1, 8), 2):
        sites = [0, a, b]
        r = search_mask(sites, allow_left=True, max_m_width=10, max_deg_cap=6, exact_gadget=False, max_time=8.0)
        tag = f"ov={r.get('min_overhang')} w={r.get('phi_width')}" if r["found"] else f"FAIL({r.get('reason')})"
        print(f"    k=3 S={sites}: {tag}")
        k3_res.append(r)
    results["k3"] = k3_res

    # Also test allow_left=False on the tightest clustered k=3 masks
    k3_strict = []
    for sites in [[0, 1, 2], [0, 1, 3], [0, 2, 3], [0, 2, 4]]:
        r = search_mask(sites, allow_left=False, max_m_width=10, max_deg_cap=6, exact_gadget=False, max_time=8.0)
        tag = f"ov={r.get('min_overhang')} w={r.get('phi_width')}" if r["found"] else f"FAIL({r.get('reason')})"
        print(f"    k=3 (strict right) S={sites}: {tag}")
        k3_strict.append(r)
    results["k3_strict_right"] = k3_strict

    # 1e. k = 4: clustered masks (allow_left=True)
    print("  Testing clustered weight-4 masks (allow_left=True, mod p):")
    k4_res = []
    for sites in [[0, 1, 2, 3], [0, 1, 2, 4], [0, 1, 3, 4], [0, 2, 3, 4]]:
        r = search_mask(sites, allow_left=True, max_m_width=10, max_deg_cap=6, exact_gadget=False, max_time=12.0)
        if not r["found"] and "m_width" in str(r.get("reason", "")):
            # Try slightly wider with deg cap 5
            r = search_mask(sites, allow_left=True, max_m_width=11, max_deg_cap=5, exact_gadget=False, max_time=15.0)
        tag = f"ov={r.get('min_overhang')} w={r.get('phi_width')}" if r["found"] else f"FAIL({r.get('reason')})"
        print(f"    k=4 S={sites}: {tag}")
        k4_res.append(r)
    results["k4"] = k4_res

    return results


def build_exact_potential_tables(
    d: int,
    sol_psi_frac: dict[int, Fraction],
) -> dict:
    """
    Converts exact rational Walsh expansion of Psi_d on [0, M-1] (M = 2d - 1)
    to primitive integer tables Psi_d : {0,1}^M -> Z and O_d : {0,1}^W -> Z (W = M + 2)
    such that O_d(w) = Psi_d(U w) - Psi_d(w) + S_d * z_0(w).
    """
    M = 2 * d - 1
    W = 2 * d + 1
    # Compute rational values of Psi_d(v) for all v in 0..2^M-1
    psi_frac_vals = [Fraction(0)] * (1 << M)
    for s_mask, coeff in sol_psi_frac.items():
        for v in range(1 << M):
            psi_frac_vals[v] += coeff if eval_chi(s_mask, v) == 1 else -coeff
    lcm_den = 1
    for q in psi_frac_vals:
        lcm_den = math.lcm(lcm_den, q.denominator)
    psi_int = [int(q * lcm_den) for q in psi_frac_vals]
    # Reduce by gcd with lcm_den
    g = lcm_den
    for val in psi_int:
        g = math.gcd(g, abs(val))
    S_d = lcm_den // g
    psi_int = [val // g for val in psi_int]

    # Build O_d(w) on W bits (bit 0 = site -1, bit 1 = site 0, ..., bit W-1 = site 2d-1)
    obs_int = [0] * (1 << W)
    mask_M = (1 << M) - 1
    for w in range(1 << W):
        u = step_word(w, M)
        cur = (w >> 1) & mask_M
        z0 = -1 if ((w >> 1) & 1) else 1
        obs_int[w] = psi_int[u] - psi_int[cur] + S_d * z0

    # Verify exact integer FWHT has zero coeffs for all weight < d
    spec = fwht_int(obs_int)
    for m in range(1 << W):
        if m.bit_count() < d:
            assert spec[m] == 0, f"Nonzero Walsh coeff at d={d}, m={bin(m)}: {spec[m]}"
    min_surv = min(m.bit_count() for m in range(1 << W) if spec[m] != 0)
    assert min_surv == d, f"Expected min surviving degree {d}, got {min_surv}"

    psi_linf = max(abs(x) for x in psi_int)
    obs_linf = max(abs(x) for x in obs_int)
    obs_l2 = math.sqrt(sum(x * x for x in obs_int) / (1 << W)) / S_d
    spec_l1 = sum(abs(c) for c in spec) / ((1 << W) * S_d)
    nnz_spec = sum(1 for c in spec if c != 0)

    # Also record Walsh degree distribution of Psi_d
    psi_deg_counts: dict[int, int] = {}
    for s_mask in sol_psi_frac:
        deg = s_mask.bit_count()
        psi_deg_counts[deg] = psi_deg_counts.get(deg, 0) + 1

    # Check period-5 3/5-density crystal average!
    return {
        "d": d,
        "window": [-1, 2 * d - 1],
        "W": W,
        "M": M,
        "scale_S_d": S_d,
        "psi_terms": len(sol_psi_frac),
        "psi_max_deg": max(s.bit_count() for s in sol_psi_frac),
        "psi_deg_counts": psi_deg_counts,
        "psi_linf": psi_linf,
        "endpoint_err_norm": 2.0 * psi_linf / S_d,
        "obs_linf": obs_linf,
        "obs_linf_norm": obs_linf / S_d,
        "obs_l2_norm": obs_l2,
        "spectral_l1_norm": spec_l1,
        "nnz_spectrum": nnz_spec,
        "min_surviving_deg": min_surv,
        "psi_table": psi_int,
        "obs_table": obs_int,
    }


def experiment_2_staircase_potentials() -> tuple[dict, dict[int, dict]]:
    print("\n=== EXPERIMENT 2: Exact 1-Step Walsh Coboundary Staircase ===")
    summary: dict = {}
    exact_models: dict[int, dict] = {}

    for d in [2, 3, 4, 5]:
        M = 2 * d - 1
        W = 2 * d + 1
        tgt_mask = 1 << 1  # site 0 in [-1 .. 2d-1]
        kp = koopman_cache_mod(M)
        # Find minimum max-degree r_min of masks in Psi_d
        r_min = None
        used_for_rmin = None
        for r in range(1, M + 1):
            masks = generate_masks_by_deg(M, r)
            cols = [(s, coboundary_col_mod(s, kp[s])) for s in masks]
            ok, used, rank, to = solve_mod_with_combo(cols, tgt_mask, d, max_time=20.0)
            print(f"  d={d} [-1,{2*d-1}] (M={M},W={W}) max_deg(Psi)<={r} (cols={len(masks)}): ok={ok}, rank={rank}, used={len(used) if used else None}, to={to}")
            if ok and used is not None:
                r_min = r
                used_for_rmin = used
                break

        entry: dict = {"d": d, "M": M, "W": W, "r_min": r_min}
        if r_min is not None and used_for_rmin is not None:
            t0 = time.monotonic()
            # Only run exact Fraction solver directly if used_for_rmin is modest
            if d <= 4:
                sol_frac = solve_exact_on_subset(used_for_rmin, tgt_mask, d)
                assert sol_frac is not None
                vok, vmind, _ = verify_exact_lift(sol_frac, tgt_mask, d)
                assert vok and vmind == d
                model = build_exact_potential_tables(d, sol_frac)
                exact_models[d] = model
                dt = time.monotonic() - t0
                print(
                    f"  -> EXACT d={d} verified in {dt:.2f}s: S_d={model['scale_S_d']}, "
                    f"||Psi||_inf={model['psi_linf']}, endpt={model['endpoint_err_norm']:.2f}, "
                    f"||O||_inf/S={model['obs_linf_norm']:.2f}, ||O||_2/S={model['obs_l2_norm']:.3f}, "
                    f"spec_L1={model['spectral_l1_norm']:.2f}, psi_terms={model['psi_terms']}"
                )
                entry.update({k: v for k, v in model.items() if k not in ("psi_table", "obs_table")})
            else:
                # For d = 5, also solve exact Fraction on used_for_rmin with time guard
                print(f"  -> Solving EXACT d=5 on {len(used_for_rmin)} pivot columns...")
                sol_frac = solve_exact_on_subset(used_for_rmin, tgt_mask, d)
                dt = time.monotonic() - t0
                if sol_frac is not None:
                    vok, vmind, _ = verify_exact_lift(sol_frac, tgt_mask, d)
                    assert vok and vmind == d
                    model = build_exact_potential_tables(d, sol_frac)
                    exact_models[d] = model
                    print(
                        f"  -> EXACT d=5 verified in {dt:.2f}s: S_d={model['scale_S_d']}, "
                        f"||Psi||_inf={model['psi_linf']}, endpt={model['endpoint_err_norm']:.2f}, "
                        f"||O||_inf/S={model['obs_linf_norm']:.2f}, ||O||_2/S={model['obs_l2_norm']:.3f}, "
                        f"spec_L1={model['spectral_l1_norm']:.2f}, psi_terms={model['psi_terms']}"
                    )
                    entry.update({k: v for k, v in model.items() if k not in ("psi_table", "obs_table")})
        summary[f"d{d}"] = entry

    # Weight-bounded mod-p probes for d = 6 ([-1, 11], M=11, W=13) and d = 7 ([-1, 13], M=13, W=15)
    probes = []
    for d in [6, 7]:
        M = 2 * d - 1
        tgt_mask = 1 << 1
        for r in [3, 4, 5, 6]:
            masks = generate_masks_by_deg(M, r)
            if len(masks) > 2500:
                print(f"  d={d} [-1,{2*d-1}] max_deg(Psi)<={r}: skipped ({len(masks)} cols > 2500 cap)")
                probes.append({"d": d, "M": M, "r": r, "cols": len(masks), "skipped": True})
                continue
            cols = [(s, coboundary_col_mod(s, koopman_mask_mod(s))) for s in masks]
            ok, rank, to = solve_mod_fast(cols, tgt_mask, d, max_time=12.0)
            print(f"  d={d} [-1,{2*d-1}] max_deg(Psi)<={r} (cols={len(masks)}): ok={ok}, rank={rank}, to={to}")
            probes.append({"d": d, "M": M, "r": r, "cols": len(masks), "ok": ok, "rank": rank, "timeout": to})
            if ok:
                break
    summary["higher_probes_mod_p"] = probes
    return summary, exact_models


def find_period5_torus_rows() -> list[list[int]]:
    """Finds all spatially 5-periodic Rule 30 rows with black density 3/5 and prints their orbits."""
    found = []
    seen: set[int] = set()
    for base in range(32):
        if base in seen:
            continue
        orbit = []
        cur = base
        while cur not in orbit:
            orbit.append(cur)
            nxt = 0
            for j in range(5):
                b0 = (cur >> ((j - 1) % 5)) & 1
                b1 = (cur >> j) & 1
                b2 = (cur >> ((j + 1) % 5)) & 1
                nxt |= (b0 ^ (b1 | b2)) << j
            cur = nxt
        cyc_start = orbit.index(cur)
        cyc = orbit[cyc_start:]
        for r in cyc:
            seen.add(r)
        if len(cyc) > 1:
            avg_black = sum(r.bit_count() for r in cyc) / (5 * len(cyc))
            if abs(avg_black - 0.6) < 1e-9:
                found.append(cyc)
    return found


def experiment_3_trajectory_and_torus(exact_models: dict[int, dict]) -> dict:
    print("\n=== EXPERIMENT 3: Single-Seed Trajectory (N=8192) & Period-5 Torus ===")
    N = 8192
    center_bit = N + 16
    row = 1 << center_bit
    center_bits = []
    # Store window bits [-1 .. 9] (11 bits) at each time t = 0..N
    win_mask = (1 << 11) - 1
    windows_11 = []
    for _t in range(N + 1):
        center_bits.append((row >> center_bit) & 1)
        windows_11.append((row >> (center_bit - 1)) & win_mask)
        row = (row << 1) ^ (row | (row >> 1))

    assert center_bits[:10] == [1, 1, 0, 1, 1, 1, 0, 0, 1, 1], f"Bad Rule 30 center: {center_bits[:10]}"
    print(f"Verified Rule 30 center[0..9] = {center_bits[:10]}")

    z0_seq = [-1 if b else 1 for b in center_bits[:N]]
    sum_z0 = sum(z0_seq)
    blacks_N = sum(center_bits[:N])
    print(f"At N={N}: blackCount={blacks_N} ({blacks_N/N:.6f}), sum(z0)={sum_z0}")

    # Find period-5 3/5-density torus orbits
    torus_orbits = find_period5_torus_rows()
    print(f"Found {len(torus_orbits)} period-5 3/5-density torus orbit(s): {[[bin(r) for r in o] for o in torus_orbits]}")
    torus_orbit = torus_orbits[0] if torus_orbits else []

    traj_results: dict = {
        "N": N,
        "blackCount": blacks_N,
        "density": blacks_N / N,
        "sum_z0": sum_z0,
        "torus_orbits": torus_orbits,
        "models": {},
    }

    # Include baseline d = 1
    models_to_run: list[tuple[int, int, list[int], list[int]]] = [
        (1, 1, [0, 0], [1, -1])  # dummy for d=1 handled separately
    ]
    for d in sorted(exact_models.keys()):
        m = exact_models[d]
        models_to_run.append((d, m["scale_S_d"], m["psi_table"], m["obs_table"]))

    for d, S_d, psi_tab, obs_tab in models_to_run:
        if d == 1:
            vals = [float(z) for z in z0_seq]
            telescoping_err = 0
        else:
            M = 2 * d - 1
            W = 2 * d + 1
            wmask = (1 << W) - 1
            pmask = (1 << M) - 1
            int_vals = [obs_tab[windows_11[t] & wmask] for t in range(N)]
            psi_0 = psi_tab[(windows_11[0] >> 1) & pmask]
            psi_N = psi_tab[(windows_11[N] >> 1) & pmask]
            telescoping_err = sum(int_vals) - (S_d * sum_z0 + psi_N - psi_0)
            assert telescoping_err == 0, f"Telescoping error at d={d}: {telescoping_err}"
            vals = [v / S_d for v in int_vals]

        rms = math.sqrt(sum(v * v for v in vals) / N)
        max_abs = max(abs(v) for v in vals)
        # Lag autocorrelations
        var = sum(v * v for v in vals) / N
        autocorr = {}
        for lag in [1, 2, 4]:
            cov = sum(vals[t] * vals[t + lag] for t in range(N - lag)) / (N - lag)
            autocorr[f"lag{lag}"] = round(cov / var, 5) if var > 0 else 0.0

        # Dyadic shell block energy on [2^k, 2^{k+1}) for k = 8..12 (normalized by 2^k * block_len for len=16,64)
        shell_energies = {}
        for k in [8, 9, 10, 11, 12]:
            start = 1 << k
            sh_len = 1 << k
            # Energy of 16-tick blocks
            bl = 16
            nb = sh_len // bl
            e16 = sum((sum(vals[start + a * bl : start + (a + 1) * bl])) ** 2 for a in range(nb)) / (sh_len * bl)
            shell_energies[f"k{k}_b16"] = round(e16, 4)

        # Period-5 torus diagnostics (average over all 5 spatial phases x all rows in orbit)
        torus_stats = None
        if torus_orbit:
            t_vals = []
            for r5 in torus_orbit:
                for ph in range(5):
                    if d == 1:
                        bit = (r5 >> ph) & 1
                        t_vals.append(-1.0 if bit else 1.0)
                    else:
                        W = 2 * d + 1
                        w = 0
                        for j in range(W):
                            site_bit = (r5 >> ((ph + j - 1) % 5)) & 1
                            w |= site_bit << j
                        t_vals.append(obs_tab[w] / S_d)
            t_mean = sum(t_vals) / len(t_vals)
            t_rms = math.sqrt(sum(v * v for v in t_vals) / len(t_vals))
            assert abs(t_mean - (-0.2)) < 1e-9, f"Torus mean mismatch at d={d}: {t_mean}"
            torus_stats = {
                "mean": round(t_mean, 6),
                "rms": round(t_rms, 4),
                "max_abs": round(max(abs(v) for v in t_vals), 4),
            }

        print(
            f"  d={d}: tel_err={telescoping_err}, RMS={rms:.4f}, max|O/S|={max_abs:.3f}, "
            f"autocorr={autocorr}, torus={torus_stats}"
        )
        traj_results["models"][f"d{d}"] = {
            "d": d,
            "telescoping_err": telescoping_err,
            "rms": round(rms, 5),
            "max_abs": round(max_abs, 4),
            "autocorr": autocorr,
            "shell_energy_b16": shell_energies,
            "torus_period5": torus_stats,
        }

    return traj_results


def write_markdown_report(data: dict) -> None:
    lines: list[str] = []
    lines.append("# Avenue 1 Exploration Results: Higher-Order 1-Step Walsh Coboundary Staircase")
    lines.append("")
    lines.append("> Generated by [explore_avenue1_walsh_coboundary.py](../scripts/explore_avenue1_walsh_coboundary.py)  ")
    lines.append("> Spin convention (matching [Rule30FixedWalsh.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30FixedWalsh.lean)): $z_p = (-1)^{x_p}$, $T(z_p) = \\frac{1}{2}z_{p-1}(-1 + z_p + z_{p+1} + z_p z_{p+1})$.")
    lines.append("")
    lines.append("## 1. Experiment 1 — Universal Monomial Degree-Raising Hypothesis")
    lines.append("")
    e1 = data["exp1"]
    eg = e1["explicit_z0_gadget"]
    lines.append(f"- **Explicit `z_0` gadget `{eg['phi']}`:** `ok={eg['ok']}`, `min_deg={eg['min_deg']}`, `num_terms={eg['num_terms']}`, `touches_site_minus1={eg['touches_site_minus1']}`.")
    lines.append(f"  - Expansion (base `-1`): `{eg['expansion']}`")
    lines.append("")
    lines.append("### Weight `k = 1` and `k = 2`")
    lines.append("")
    lines.append("| Mask `S` | `allow_left` | Found? | Min Overhang `ov` | `phi` Support | `max_deg(phi)` | Terms | Notes |")
    lines.append("| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |")
    for r in e1["k1"] + e1["k2"]:
        notes = r.get("reason", r.get("phi_expr", ""))
        lines.append(
            f"| `{r['sites']}` | `{r['allow_left']}` | `{r['found']}` | `{r.get('min_overhang', '-')}` | "
            f"`{r.get('phi_support', '-')}` | `{r.get('phi_max_deg', '-')}` | `{r.get('phi_terms', '-')}` | `{notes}` |"
        )
    lines.append("")
    gf = e1["gap_factor_checks"]
    lines.append(f"- Gap factorization check `{gf}`")
    lines.append("")
    lines.append("### Weight `k = 3` (all 21 masks `[0, a, b]`, `0 < a < b <= 7`, `allow_left = True`)")
    lines.append("")
    lines.append("| Mask `S` | Found? | Min Overhang `ov` | `phi` Width | Notes |")
    lines.append("| :--- | :--- | :--- | :--- | :--- |")
    for r in e1["k3"]:
        lines.append(
            f"| `{r['sites']}` | `{r['found']}` | `{r.get('min_overhang', '-')}` | `{r.get('phi_width', '-')}` | `{r.get('reason', '')}` |"
        )
    lines.append("")
    lines.append("### Weight `k = 3` strict right (`allow_left = False`) & Weight `k = 4` clustered (`allow_left = True`)")
    lines.append("")
    lines.append("| `k` | Mask `S` | `allow_left` | Found? | Min Overhang `ov` | `phi` Width | Notes |")
    lines.append("| :--- | :--- | :--- | :--- | :--- | :--- | :--- |")
    for r in e1["k3_strict_right"] + e1["k4"]:
        lines.append(
            f"| `{len(r['sites'])}` | `{r['sites']}` | `{r['allow_left']}` | `{r['found']}` | "
            f"`{r.get('min_overhang', '-')}` | `{r.get('phi_width', '-')}` | `{r.get('reason', '')}` |"
        )
    lines.append("")
    lines.append("## 2. Experiment 2 — Exact 1-Step Walsh Coboundary Staircase (`[-1, 2d - 1]`)")
    lines.append("")
    lines.append("| Order `d` | Window | Width `W` | `M` | `r_min(Psi)` | Scale `S_d` | `||Psi||_inf` | Endpoint `2||Psi||/S` | `||O||_inf/S` | `||O||_2/S` | Spectral `L1` | `Psi` Terms |")
    lines.append("| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |")
    e2 = data["exp2"]
    for key in ["d2", "d3", "d4", "d5"]:
        m = e2[key]
        lines.append(
            f"| `{m['d']}` | `[-1, {2*m['d']-1}]` | `{m['W']}` | `{m['M']}` | `{m['r_min']}` | "
            f"`{m.get('scale_S_d', '-')}` | `{m.get('psi_linf', '-')}` | "
            f"`{round(m['endpoint_err_norm'], 2) if 'endpoint_err_norm' in m else '-'}` | "
            f"`{round(m['obs_linf_norm'], 2) if 'obs_linf_norm' in m else '-'}` | "
            f"`{round(m['obs_l2_norm'], 3) if 'obs_l2_norm' in m else '-'}` | "
            f"`{round(m['spectral_l1_norm'], 2) if 'spectral_l1_norm' in m else '-'}` | "
            f"`{m.get('psi_terms', '-')}` |"
        )
    lines.append("")
    lines.append("### Higher-order weight-bounded mod-`p` probes (`d = 6, 7`)")
    lines.append("")
    lines.append("| `d` | `M` | `r` | Cols | Result |")
    lines.append("| :--- | :--- | :--- | :--- | :--- |")
    for p in e2["higher_probes_mod_p"]:
        if p.get("skipped"):
            res = "skipped (>2500 cols)"
        else:
            res = f"ok={p['ok']}, rank={p['rank']}, timeout={p['timeout']}"
        lines.append(f"| `{p['d']}` | `{p['M']}` | `{p['r']}` | `{p['cols']}` | `{res}` |")
    lines.append("")
    lines.append("## 3. Experiment 3 — Single-Seed Trajectory (`N = 8192`) & Period-5 Torus")
    lines.append("")
    e3 = data["exp3"]
    lines.append(f"- Single-seed at `N = {e3['N']}`: `blackCount = {e3['blackCount']}` (`{e3['density']:.6f}`), `sum(z_0) = {e3['sum_z0']}`.")
    lines.append("")
    lines.append("| `d` | Tel Err | RMS | `max|O/S|` | Lag-1 AC | Lag-2 AC | Lag-4 AC | `E16(2^12)` | Torus Mean | Torus RMS | Torus `max|O/S|` |")
    lines.append("| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |")
    for key in sorted(e3["models"].keys()):
        m = e3["models"][key]
        ac = m["autocorr"]
        ts = m["torus_period5"] or {}
        lines.append(
            f"| `{m['d']}` | `{m['telescoping_err']}` | `{m['rms']}` | `{m['max_abs']}` | "
            f"`{ac['lag1']}` | `{ac['lag2']}` | `{ac['lag4']}` | `{m['shell_energy_b16']['k12_b16']}` | "
            f"`{ts.get('mean', '-')}` | `{ts.get('rms', '-')}` | `{ts.get('max_abs', '-')}` |"
        )
    lines.append("")
    MD_OUT.write_text("\n".join(lines) + "\n", encoding="utf-8")


def main() -> None:
    t_start = time.monotonic()
    self_test_koopman()
    print("Koopman self-test passed (all 16 masks x 64 words).")

    exp1 = experiment_1_monomial_lifting()
    exp2, exact_models = experiment_2_staircase_potentials()
    exp3 = experiment_3_trajectory_and_torus(exact_models)

    payload = {
        "runtime_sec": round(time.monotonic() - t_start, 2),
        "exp1": exp1,
        "exp2": exp2,
        "exp3": exp3,
    }
    JSON_OUT.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    write_markdown_report(payload)
    print(f"\nDone in {payload['runtime_sec']}s. Wrote {MD_OUT} and {JSON_OUT}.")


if __name__ == "__main__":
    main()
