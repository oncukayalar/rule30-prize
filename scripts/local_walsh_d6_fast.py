#!/usr/bin/env python3
"""Fast Option 1 run: Walsh syzygy analysis, exact LP optima, LP-vertex CRT,
and 2-adic/point-basis denominator inspection for d=3..6 (m=5,7,9,11,12).
"""

from __future__ import annotations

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
import local_walsh_d6_reduce as lw  # noqa: E402

OUT_DIR = ROOT / "data/local_explorations"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def mask_to_sites(msk: int) -> list[int]:
    out = []
    i = 0
    while msk:
        if msk & 1:
            out.append(i)
        msk >>= 1
        i += 1
    return out


def analyze_zero_cols(d: int, m: int, M_int: scipy_sparse.csr_matrix) -> list[list[int]]:
    col_nnz = np.diff(M_int.tocsc().indptr)
    return [mask_to_sites(i + 1) for i, c in enumerate(col_nnz) if c == 0]


def fast_case(d: int, s0: int, m: int, run_point_lps: bool = True) -> dict:
    t0 = time.time()
    rec = {"d": d, "s0": s0, "m": m, "window": [s0 - 1, s0 + m]}
    masks_row, row0, M_int, rhs_int = lw.build_walsh_basis_system(s0, m, d)
    n_rows, n_vars = M_int.shape
    rec["n_rows"] = n_rows
    rec["n_vars"] = n_vars
    rec["nnz"] = int(M_int.nnz)
    rec["avg_nnz_per_col"] = round(M_int.nnz / n_vars, 2)
    rec["zero_col_sites"] = analyze_zero_cols(d, m, M_int)

    M_dense = M_int.toarray()
    rk1, piv_rows, piv_cols = lw.mod_rank_only_rows_cols(M_dense, sw.PRIMES[0])
    rk2, _, _ = lw.mod_rank_only_rows_cols(M_dense, sw.PRIMES[1])
    assert rk1 == rk2, f"Prime rank mismatch {rk1} vs {rk2}"
    rec["rank"] = rk1
    rec["nullity"] = n_vars - rk1
    print(f"[d={d} m={m}] rank={rk1}/{n_rows} nullity={n_vars - rk1} nnz={M_int.nnz} "
          f"zero_cols={rec['zero_col_sites']}", flush=True)

    # Syzygy breakdown by monomial weight for tight window
    if m == 2 * d - 1:
        wts = np.array([r_val.bit_count() for r_val in range(1, 1 << m)], dtype=np.int32)
        syz = {}
        prev_rk = 0
        prev_sel = 0
        z_wts = {}
        for sites in rec["zero_col_sites"]:
            z_wts[len(sites)] = z_wts.get(len(sites), 0) + 1
        for k in range(1, m + 1):
            sel = np.nonzero(wts <= k)[0]
            rk_k, _, _ = lw.mod_rank_only_rows_cols(M_dense[:, sel], sw.PRIMES[0])
            n_sel = int(sel.size)
            n_new = n_sel - prev_sel
            d_rk = rk_k - prev_rk
            n_z = z_wts.get(k, 0)
            syz[str(k)] = {
                "new_cols": n_new,
                "rank_gain": d_rk,
                "new_zero_cols": n_z,
                "new_nontrivial_syzygies": n_new - d_rk - n_z,
            }
            prev_rk = rk_k
            prev_sel = n_sel
        rec["syzygy_by_wt"] = syz

    # Sparse Walsh-basis L1 LP: min sum |c_R| s.t. A_eq c = b_eq
    A_eq = M_int[piv_rows, :].tocsc()
    b_eq = rhs_int[piv_rows].astype(np.float64)
    A_l1 = scipy_sparse.hstack([A_eq, -A_eq], format="csc")
    c_l1 = np.ones(2 * n_vars, dtype=np.float64)
    t_lp = time.time()
    res_l1 = scipy_opt.linprog(c_l1, A_eq=A_l1, b_eq=b_eq, bounds=(0, None), method="highs")
    rec["walsh_l1_lp"] = {
        "ok": bool(res_l1.success),
        "obj": round(float(res_l1.fun), 5) if res_l1.success else None,
        "sec": round(time.time() - t_lp, 3),
    }

    candidates = []
    best_ev = None
    best_psi = None
    best_src = None

    def consider(S_int: int, psi_int: list[int], src: str, extra: dict | None = None):
        nonlocal best_ev, best_psi, best_src
        if S_int <= 0:
            return
        ev = sw.eval_score_exact(s0, m, d, S_int, psi_int)
        if ev["verified_all_low_zero"]:
            # Factor out powers of 2 from S_int for reporting
            s_val = ev["S_int"]
            v2 = (s_val & -s_val).bit_length() - 1
            odd_part = s_val >> v2
            entry = {
                "src": src,
                "S_digits": len(str(s_val)),
                "S_v2": v2,
                "S_odd_digits": len(str(odd_part)),
                "S_int": s_val if s_val < 10**18 else str(s_val),
                "S_odd": odd_part if odd_part < 10**18 else str(odd_part),
                "osc_digits": len(str(ev["osc_int"])),
                "osc_int": ev["osc_int"] if ev["osc_int"] < 10**18 else str(ev["osc_int"]),
                "linf_over_S": round(ev["linf_over_S"], 4),
                "l2_over_S": round(ev["l2_over_S"], 4),
                "osc_over_S": round(ev["osc_over_S"], 4),
                "spectral_l1_over_S": round(ev["spectral_l1_over_S"], 4),
                "verified": True,
            }
            if extra:
                entry.update(extra)
            candidates.append(entry)
            print(f"    [VERIFIED {src}] S_digits={entry['S_digits']} (2^{v2} * odd[{entry['S_odd_digits']}d]) "
                  f"osc_digits={entry['osc_digits']} osc/S={entry['osc_over_S']} linf/S={entry['linf_over_S']}", flush=True)
            key = (ev["osc_int"], ev["S_int"])
            if best_ev is None or key < (best_ev["osc_int"], best_ev["S_int"]):
                best_ev = ev
                best_psi = psi_int
                best_src = src

    # Test exact reconstruction of the sparse Walsh L1 LP vertex!
    if res_l1.success:
        x_sol = res_l1.x
        c_sol = x_sol[:n_vars] - x_sol[n_vars:]
        sup = np.nonzero(np.abs(c_sol) > 1e-9)[0]
        rec["walsh_l1_lp"]["nnz_support"] = int(sup.size)
        # Reconstruct with 24 primes (~744 bits)
        if sup.size <= rk1:
            sup_list = list(map(int, sup))
            sup_set = set(sup_list)
            for pc in piv_cols:
                if len(sup_list) == rk1:
                    break
                if pc not in sup_set:
                    sup_list.append(pc)
                    sup_set.add(pc)
            rr = lw.reconstruct_from_basis(M_int, rhs_int, piv_rows, sup_list, n_primes=20)
            if rr is not None:
                lcm_d, c_int = rr
                S_i, psi_i = lw.walsh_vec_to_psi_int(m, c_int, lcm_d)
                consider(S_i, psi_i, "walsh_l1_vertex", {"raw_lcm_digits": len(str(lcm_d))})
            else:
                rec["walsh_l1_lp"]["vertex_crt_ok"] = False

    # Test default weight-ordered Walsh pivot solve (free_w = 0)!
    # Notice: piv_cols from mod_rank_only_rows_cols is in binary mask order, NOT weight order.
    # Reorder columns by (popcount(R), R) so low-weight monomials fill the basis cleanly!
    col_order = sorted(range(n_vars), key=lambda i: ((i + 1).bit_count(), i + 1))
    M_ord = M_dense[:, col_order]
    rk_o, pr_o, pc_o_idx = lw.mod_rank_only_rows_cols(M_ord, sw.PRIMES[0])
    assert rk_o == rk1
    pc_o = [col_order[i] for i in pc_o_idx]
    rr_o = lw.reconstruct_from_basis(M_int, rhs_int, pr_o, pc_o, n_primes=20)
    if rr_o is not None:
        lcm_o, c_o = rr_o
        S_i, psi_i = lw.walsh_vec_to_psi_int(m, c_o, lcm_o)
        consider(S_i, psi_i, "walsh_wt_ordered_pivot", {"raw_lcm_digits": len(str(lcm_o))})
    else:
        rec["walsh_wt_ordered_pivot_crt"] = "exceeded_20_primes"

    # Check exact denominators of the weight-ordered Walsh pivot basis via 2-adic / prime divisibility
    # Test pure point-basis min-osc LP & min-Linf LP (exact continuous optima + LP vertex rounding!)
    if run_point_lps and m <= 11:
        t_pt = time.time()
        _, _, A_pt, rhs_pt = sw.build_walsh_system_stdlib(s0, m, d)
        A_pt_np = np.array(A_pt, dtype=np.int64)
        rhs_pt_np = np.array(rhs_pt, dtype=np.int64)
        rk_p, pr_p, pc_p = lw.mod_rank_only_rows_cols(A_pt_np, sw.PRIMES[0])
        assert rk_p == rk1

        # Min-osc LP: vars = [psi_1..psi_{n_vars}, lo, hi]
        eye_p = scipy_sparse.eye(n_vars, format="csc")
        ones_col = scipy_sparse.csc_matrix(np.ones((n_vars, 1)))
        zeros_col = scipy_sparse.csc_matrix((n_vars, 1))
        A_eq_p = scipy_sparse.hstack(
            [scipy_sparse.csc_matrix(A_pt_np[pr_p, :].astype(np.float64)), scipy_sparse.csc_matrix((rk_p, 2))],
            format="csc",
        )
        A_ub_p = scipy_sparse.vstack(
            [
                scipy_sparse.hstack([-eye_p, ones_col, zeros_col], format="csc"),
                scipy_sparse.hstack([eye_p, zeros_col, -ones_col], format="csc"),
            ],
            format="csc",
        )
        c_p = np.zeros(n_vars + 2, dtype=np.float64)
        c_p[n_vars] = -1.0
        c_p[n_vars + 1] = 1.0
        res_osc = scipy_opt.linprog(
            c_p, A_ub=A_ub_p, b_ub=np.zeros(2 * n_vars),
            A_eq=A_eq_p, b_eq=rhs_pt_np[pr_p].astype(np.float64),
            bounds=[(None, None)] * n_vars + [(None, 0.0), (0.0, None)],
            method="highs",
        )
        rec["point_osc_lp"] = {
            "ok": bool(res_osc.success),
            "min_osc_over_S": round(float(res_osc.fun), 5) if res_osc.success else None,
            "sec": round(time.time() - t_pt, 3),
        }
        print(f"    point_osc_lp={rec['point_osc_lp']}", flush=True)

        # Min-Linf LP: vars = [psi_1..psi_{n_vars}, t]
        t_inf = time.time()
        size_w = 1 << (m + 2)
        k0 = 1 - s0
        rr_i, cc_i, vv_i = [], [], []
        rhs_s = np.zeros(size_w, dtype=np.float64)
        for v in range(size_w):
            rhs_s[v] = -1.0 if ((v >> k0) & 1) else 1.0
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
        A_eq_inf = scipy_sparse.hstack(
            [scipy_sparse.csc_matrix(A_pt_np[pr_p, :].astype(np.float64)), scipy_sparse.csc_matrix((rk_p, 1))],
            format="csc",
        )
        c_inf = np.zeros(n_vars + 1, dtype=np.float64)
        c_inf[n_vars] = 1.0
        res_inf = scipy_opt.linprog(
            c_inf, A_ub=A_ub_inf, b_ub=np.concatenate([-rhs_s, rhs_s]),
            A_eq=A_eq_inf, b_eq=rhs_pt_np[pr_p].astype(np.float64),
            bounds=[(None, None)] * n_vars + [(0.0, None)],
            method="highs",
        )
        rec["point_linf_lp"] = {
            "ok": bool(res_inf.success),
            "min_linf_over_S": round(float(res_inf.fun), 5) if res_inf.success else None,
            "sec": round(time.time() - t_inf, 3),
        }
        print(f"    point_linf_lp={rec['point_linf_lp']}", flush=True)

        # Quick rounding test in POINT basis (fast, K=1,2,4,8,16):
        # Round free_p to K * psi_opt[free_p] and solve exact pivot subsystem!
        # Wait: even better, also inspect res_l1 dual / rounding in Walsh basis at small K=1,2,4,8
        # with integer-rounded values of ALL 2047 Walsh coefficients scaled by 2^m!
        if res_osc.success:
            psi_opt = res_osc.x[:n_vars]
            # Round psi_opt directly (NOT just free vars!) to check how close K * psi_opt is to integer!
            for label, vec in [("osc_lp", psi_opt), ("linf_lp", res_inf.x[:n_vars] if res_inf.success else None)]:
                if vec is None:
                    continue
                for K_try in (1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 64):
                    psi_cand = [0] + [int(round(K_try * float(x))) for x in vec]
                    lo, hi = min(psi_cand), max(psi_cand)
                    sh = (lo + hi) // 2
                    psi_c = [x - sh for x in psi_cand]
                    ev = sw.eval_score_exact(s0, m, d, K_try, psi_c)
                    if ev["verified_all_low_zero"]:
                        consider(K_try, psi_c, f"direct_round_{label}_K{K_try}")
                        break

        # Also check exact CRT reconstruction of point-basis pivot with free_p = round(K * psi_osc[free_p])
        # (Use 16 primes -> ~496 bits; check whether osc_lp's basis reduces denominator!)
        if res_osc.success:
            psi_opt = res_osc.x[:n_vars]
            piv_set_p = set(pc_p)
            free_p = [c for c in range(n_vars) if c not in piv_set_p]
            B_p = A_pt_np[pr_p, :][:, pc_p]
            primes_p = sw.PRIMES[:24]
            mod_all_p = math.prod(primes_p)
            for K_try in (1, 2, 4, 8):
                fvals = [int(round(K_try * float(psi_opt[fc]))) for fc in free_p]
                sub_f = A_pt_np[pr_p, :][:, free_p].dot(np.array(fvals, dtype=np.int64))
                y_p = [int(K_try * rhs_pt_np[r] - sub_f[i]) for i, r in enumerate(pr_p)]
                sols = [lw.mod_solve_square_np(B_p, y_p, p) for p in primes_p]
                rats = []
                ok_r = True
                for i in range(rk_p):
                    xv = sw.crt_combine([sols[pi][i] for pi in range(len(primes_p))], primes_p)
                    rr = sw.rat_recon(xv, mod_all_p)
                    if rr is None:
                        ok_r = False
                        break
                    rats.append(rr)
                if ok_r:
                    lcm_d = 1
                    for _, den in rats:
                        lcm_d = math.lcm(lcm_d, den)
                    psi_raw = [0] * (n_vars + 1)
                    for col, (num, den) in zip(pc_p, rats):
                        psi_raw[col + 1] = num * (lcm_d // den)
                    for col, fv in zip(free_p, fvals):
                        psi_raw[col + 1] = fv * lcm_d
                    lo, hi = min(psi_raw), max(psi_raw)
                    sh = (lo + hi) // 2
                    psi_c = [x - sh for x in psi_raw]
                    S_raw = K_try * lcm_d
                    g = S_raw
                    for x in psi_c:
                        g = math.gcd(g, abs(x))
                    consider(S_raw // g, [x // g for x in psi_c], f"pt_osc_free_round_K{K_try}",
                             {"raw_lcm_digits": len(str(lcm_d))})

    rec["verified_candidates"] = candidates
    if best_ev is not None:
        rec["best_src"] = best_src
        rec["best"] = {
            "S_digits": len(str(best_ev["S_int"])),
            "osc_digits": len(str(best_ev["osc_int"])),
            "S_int": best_ev["S_int"] if best_ev["S_int"] < 10**18 else str(best_ev["S_int"]),
            "osc_int": best_ev["osc_int"] if best_ev["osc_int"] < 10**18 else str(best_ev["osc_int"]),
            "linf_over_S": round(best_ev["linf_over_S"], 4),
            "l2_over_S": round(best_ev["l2_over_S"], 4),
            "osc_over_S": round(best_ev["osc_over_S"], 4),
            "spectral_l1_over_S": round(best_ev["spectral_l1_over_S"], 4),
        }
        if best_ev["S_int"] < 10**12:
            p_out = OUT_DIR / f"walsh_d{d}_s{s0}_m{m}_reduced_psi.json"
            p_out.write_text(json.dumps({
                "order_d": d, "s0": s0, "m": m, "source": best_src,
                "S_int": best_ev["S_int"], "osc_int": best_ev["osc_int"],
                "psi_int": best_psi,
            }))
            rec["saved_psi"] = str(p_out)
    rec["elapsed_sec"] = round(time.time() - t0, 3)
    return rec


def main() -> None:
    t0 = time.time()
    out = {"cases": []}
    for d, m, run_pt in [(3, 5, True), (4, 7, True), (5, 9, True), (6, 11, True), (6, 12, False)]:
        out["cases"].append(fast_case(d, 0, m, run_point_lps=run_pt))
    out["total_sec"] = round(time.time() - t0, 3)
    p = OUT_DIR / "walsh_d6_reduced.json"
    p.write_text(json.dumps(out, indent=2))
    print(f"\nSaved {p} in {out['total_sec']} s", flush=True)


if __name__ == "__main__":
    main()
