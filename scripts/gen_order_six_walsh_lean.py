#!/usr/bin/env python3
"""Generate Rule30Certificates/OrderSixWalsh.lean from cached LLL bases.

Runs exact 520+-bit Babai nearest-plane reduction for dual_d5, dual_d6, and psi6,
continuous IRLS min-oscillation optimization + 1-opt local search for psi6,
independent Python cross-checks of every Lean definition (allHighZero, adjPullStep,
adjPad, treeDot, MSB-first Vec.eval, packed-Nat SIMD FWHT), and emits
lean/Ruliology/CellularAutomata/Rule30Certificates/OrderSixWalsh.lean.
"""

from __future__ import annotations

import os
import json
import math
from pathlib import Path
import random
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import colab_witness_search as sw  # noqa: E402

SCRATCH = Path(os.environ.get("ORDER6_SCRATCH", ROOT / "data/order_six_walsh"))
OUT_LEAN = Path(os.environ.get("ORDER6_OUT_LEAN", ROOT / "lean_contributions/Ruliology/CellularAutomata/Rule30Certificates/OrderSixWalsh.lean"))


def rule30(a: bool, b: bool, c: bool) -> bool:
    return a ^ (b or c)


def round_div(num: int, den: int) -> int:
    # den > 0
    if num >= 0:
        return (2 * num + den) // (2 * den)
    return -((-2 * num + den) // (2 * den))


def exact_babai(target: list[int], basis: list[list[int]], max_passes: int = 8) -> list[int]:
    m = len(basis)
    dim = len(target)
    max_b = max(max(abs(x) for x in r) for r in basis)
    max_t = max(abs(x) for x in target)
    shift = max(520, max_t.bit_length() + max_b.bit_length() + 128)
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
    for _ in range(max_passes):
        changed = False
        for i in range(m - 1, -1, -1):
            ni = bnorm[i]
            if ni > 0:
                bi_star = bstar[i]
                num = sum(cur[t] * bi_star[t] for t in range(dim))
                c = round_div(num, ni)
                if c != 0:
                    bi = basis[i]
                    for t in range(dim):
                        cur[t] -= c * bi[t]
                    changed = True
        if not changed:
            break
    return cur


def load_basis(path: Path) -> list[list[int]]:
    with open(path) as f:
        m, dim, _ = map(int, f.readline().split())
        return [list(map(int, f.readline().split())) for _ in range(m)]


def load_target(path: Path) -> list[int]:
    with open(path) as f:
        m, dim, ht = map(int, f.readline().split())
        assert ht == 1
        for _ in range(m):
            f.readline()
        return list(map(int, f.readline().split()))


def verify_phys_dual(d: int, m: int, pd: list[int]) -> tuple[bool, int]:
    w = m + 2
    nw = 1 << w
    nm = 1 << m
    assert len(pd) == nw
    fw = sw.fwht_exact(pd)
    for msk in range(nw):
        if msk.bit_count() >= d and fw[msk] != 0:
            return False, 0
    adj_pull = [0] * nm
    adj_pad = [0] * nm
    for v in range(nw):
        adj_pull[sw.step_window(v, m)] += pd[v]
        adj_pad[(v >> 1) & (nm - 1)] += pd[v]
    if adj_pull != adj_pad:
        return False, 0
    dot0 = sum(pd[v] * (-1 if ((v >> 1) & 1) else 1) for v in range(nw))
    return (dot0 != 0), dot0


def verify_primal(d: int, m: int, s_val: int, psi: list[int]) -> dict:
    n_psi = 1 << m
    n_w = 1 << (m + 2)
    u_tab = [sw.step_window(x, m) for x in range(n_w)]
    o_arr = [
        (s_val * (-1 if ((x >> 1) & 1) else 1)) + psi[u_tab[x]] - psi[(x >> 1) & (n_psi - 1)]
        for x in range(n_w)
    ]
    w_arr = sw.fwht_exact(o_arr)
    for msk in range(n_w):
        if msk.bit_count() < d:
            assert w_arr[msk] == 0, f"Low Walsh coeff nonzero at msk={msk}: {w_arr[msk]}"
    lo, hi = min(psi), max(psi)
    return {
        "S": s_val,
        "min_val": lo,
        "max_val": hi,
        "osc": hi - lo,
        "cob_min": min(o_arr),
        "cob_max": max(o_arr),
        "l2_over_S": math.sqrt(sum(v * v for v in o_arr) / n_w) / s_val,
        "linf_over_S": max(abs(v) for v in o_arr) / s_val,
    }


def optimize_psi_irls_cpp(tgt: list[int], basis: list[list[int]], n_iters: int = 16) -> list[int]:
    """Use C++ -O3 weighted normal equations to shift tgt into minimal L_inf/osc coset point."""
    cpp = r"""
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <algorithm>

int main(int argc, char** argv) {
    FILE* fin = fopen(argv[1], "r");
    int k, n, n_it;
    if (fscanf(fin, "%d %d %d", &k, &n, &n_it) != 3) return 1;
    std::vector<double> tgt(n);
    for (int y = 0; y < n; ++y) if (fscanf(fin, "%lf", &tgt[y]) != 1) return 1;
    std::vector<double> B((size_t)k * n);
    for (int i = 0; i < k; ++i)
        for (int y = 0; y < n; ++y)
            if (fscanf(fin, "%lf", &B[(size_t)i * n + y]) != 1) return 1;
    fclose(fin);

    std::vector<double> w(n, 1.0);
    std::vector<double> alpha(k, 0.0);
    std::vector<double> cur(n);
    std::vector<double> aug((size_t)k * (k + 1));

    for (int it = 0; it < n_it; ++it) {
        std::fill(aug.begin(), aug.end(), 0.0);
        for (int y = 0; y < n; ++y) {
            double wy = w[y];
            double ty = tgt[y];
            for (int i = 0; i < k; ++i) {
                double bi = B[(size_t)i * n + y];
                double v = bi * wy;
                aug[(size_t)i * (k + 1) + k] -= v * ty;
                for (int j = i; j < k; ++j) {
                    aug[(size_t)i * (k + 1) + j] += v * B[(size_t)j * n + y];
                }
            }
        }
        for (int i = 0; i < k; ++i) {
            for (int j = 0; j < i; ++j) aug[(size_t)i * (k + 1) + j] = aug[(size_t)j * (k + 1) + i];
            aug[(size_t)i * (k + 1) + i] += 1e-9;
        }
        for (int i = 0; i < k; ++i) {
            int pv = i;
            double best = fabs(aug[(size_t)i * (k + 1) + i]);
            for (int r = i + 1; r < k; ++r) {
                double v = fabs(aug[(size_t)r * (k + 1) + i]);
                if (v > best) { best = v; pv = r; }
            }
            if (pv != i) {
                for (int j = i; j <= k; ++j) std::swap(aug[(size_t)i * (k + 1) + j], aug[(size_t)pv * (k + 1) + j]);
            }
            double div = aug[(size_t)i * (k + 1) + i];
            if (fabs(div) < 1e-18) continue;
            for (int j = i; j <= k; ++j) aug[(size_t)i * (k + 1) + j] /= div;
            for (int r = 0; r < k; ++r) {
                if (r == i) continue;
                double f = aug[(size_t)r * (k + 1) + i];
                if (f == 0.0) continue;
                for (int j = i; j <= k; ++j) aug[(size_t)r * (k + 1) + j] -= f * aug[(size_t)i * (k + 1) + j];
            }
        }
        for (int i = 0; i < k; ++i) alpha[i] = aug[(size_t)i * (k + 1) + k];
        double mx = 0.0;
        for (int y = 0; y < n; ++y) {
            double val = tgt[y];
            for (int i = 0; i < k; ++i) val += alpha[i] * B[(size_t)i * n + y];
            cur[y] = val;
            mx = std::max(mx, fabs(val));
        }
        if (mx == 0.0) mx = 1.0;
        double p_exp = std::min(2.0 * pow(1.22, it), 28.0);
        for (int y = 0; y < n; ++y) {
            w[y] = pow(fabs(cur[y]) / mx + 1e-3, p_exp - 2.0);
        }
    }
    FILE* fout = fopen(argv[2], "w");
    for (int i = 0; i < k; ++i) fprintf(fout, "%lld%c", (long long)llround(alpha[i]), (i + 1 == k) ? '\n' : ' ');
    fclose(fout);
    return 0;
}
"""
    cpp_p = SCRATCH / "irls_psi.cpp"
    bin_p = SCRATCH / "irls_psi"
    cpp_p.write_text(cpp)
    subprocess.check_call(["g++", "-O3", str(cpp_p), "-lm", "-o", str(bin_p)])
    in_p = SCRATCH / "irls_psi.in"
    out_p = SCRATCH / "irls_psi.out"
    k = len(basis)
    n = len(tgt)
    with open(in_p, "w") as f:
        f.write(f"{k} {n} {n_iters}\n")
        f.write(" ".join(str(x) for x in tgt) + "\n")
        for r in basis:
            f.write(" ".join(str(x) for x in r) + "\n")
    subprocess.check_call([str(bin_p), str(in_p), str(out_p)])
    alphas = list(map(int, out_p.read_text().split()))
    res = list(tgt)
    for a, r in zip(alphas, basis):
        if a != 0:
            for y in range(n):
                res[y] += a * r[y]
    return res


def one_opt(psi: list[int], nonconst: list[list[int]], s_val: int, m: int, max_passes: int = 40) -> list[int]:
    n_psi = 1 << m
    n_w = 1 << (m + 2)
    u_tab = [sw.step_window(x, m) for x in range(n_w)]

    def o_sq(arr):
        tot = 0
        for x in range(n_w):
            v = s_val * (-1 if ((x >> 1) & 1) else 1) + arr[u_tab[x]] - arr[(x >> 1) & (n_psi - 1)]
            tot += v * v
        return tot

    cur = list(psi)
    lo, hi = min(cur), max(cur)
    sh = (lo + hi) // 2
    cur = [v - sh for v in cur]
    best_key = (max(cur) - min(cur), max(-min(cur), max(cur)), o_sq(cur))
    for _ in range(max_passes):
        imp = False
        for bi in nonconst:
            for sgn in (-1, 1):
                cand = [cur[t] + sgn * bi[t] for t in range(n_psi)]
                lo, hi = min(cand), max(cand)
                sh = (lo + hi) // 2
                lo -= sh
                hi -= sh
                osc = hi - lo
                linf = max(-lo, hi)
                if (osc, linf) > best_key[:2]:
                    continue
                if sh != 0:
                    cand = [v - sh for v in cand]
                key = (osc, linf, o_sq(cand))
                if key < best_key:
                    cur = cand
                    best_key = key
                    imp = True
                    break
        if not imp:
            break
    return cur


def process_dual_5_and_6():
    # Dual 5
    y5_tgt = load_target(SCRATCH / "lll_dual_d5.in")
    red_y5 = load_basis(SCRATCH / "lll_dual_d5.out")
    y5_babai = exact_babai(y5_tgt, red_y5)
    masks5 = sw.low_weight_masks(10, 5)
    row0_5 = masks5.index(2)
    best5 = None
    for label, yv in [("babai", y5_babai)] + [(f"b{i}", r) for i, r in enumerate(red_y5) if r[row0_5] != 0]:
        yf = [0] * 1024
        for msk, val in zip(masks5, yv):
            yf[msk] = val
        pd = sw.fwht_exact(yf)
        g = math.gcd(*[abs(v) for v in pd if v != 0])
        pd = [v // g for v in pd]
        ok, dot0 = verify_phys_dual(5, 8, pd)
        if ok:
            mx = max(abs(v) for v in pd)
            if best5 is None or mx < best5[0]:
                best5 = (mx, dot0, label, pd)
    assert best5 is not None
    mx, dot0, label, pd = best5
    (SCRATCH / "dual_d5.json").write_text(json.dumps({"d": 5, "m": 8, "max_abs": mx, "dot0": dot0, "src": label, "phys_dual": pd}))
    print(f"[dual d=5] src={label} max|leaf|={mx} dot0={dot0}", flush=True)

    # Dual 6
    y6_tgt = load_target(SCRATCH / "lll_dual_d6.in")
    red_y6 = load_basis(SCRATCH / "lll_dual_d6_red.out")
    red_y6 = [r for r in red_y6 if any(x != 0 for x in r)]
    y6_babai = exact_babai(y6_tgt, red_y6)
    masks6 = sw.low_weight_masks(12, 6)
    row0_6 = masks6.index(2)
    # Also try IRLS on y6_babai if there are short basis vectors with y[row0] == 0
    best6 = None
    cands6 = [("babai", y6_babai)] + [(f"b{i}", r) for i, r in enumerate(red_y6) if r[row0_6] != 0]
    for label, yv in cands6:
        yf = [0] * 4096
        for msk, val in zip(masks6, yv):
            yf[msk] = val
        pd = sw.fwht_exact(yf)
        g = math.gcd(*[abs(v) for v in pd if v != 0])
        pd = [v // g for v in pd]
        ok, dot0 = verify_phys_dual(6, 10, pd)
        if ok:
            mx = max(abs(v) for v in pd)
            if best6 is None or mx < best6[0]:
                best6 = (mx, dot0, label, pd)
    assert best6 is not None
    mx, dot0, label, pd = best6
    # Try shrinking dual d=6 further via IRLS in y-space if max|leaf| > 2000
    if mx > 2000:
        yv_start = y6_babai if label == "babai" else red_y6[int(label[1:])]
        z_basis = [r for r in red_y6 if r[row0_6] == 0 and max(abs(x) for x in r) < 10**6]
        if z_basis:
            try:
                y_opt = optimize_psi_irls_cpp(yv_start, z_basis, n_iters=14)
                yf = [0] * 4096
                for msk, val in zip(masks6, y_opt):
                    yf[msk] = val
                pd2 = sw.fwht_exact(yf)
                g2 = math.gcd(*[abs(v) for v in pd2 if v != 0])
                pd2 = [v // g2 for v in pd2]
                ok2, dot2 = verify_phys_dual(6, 10, pd2)
                if ok2 and max(abs(v) for v in pd2) < mx:
                    mx, dot0, label, pd = max(abs(v) for v in pd2), dot2, label + "_irls", pd2
            except Exception as exc:
                print(f"  [dual d=6 irls skipped: {exc}]", flush=True)
    (SCRATCH / "dual_d6.json").write_text(json.dumps({"d": 6, "m": 10, "max_abs": mx, "dot0": dot0, "src": label, "phys_dual": pd}))
    print(f"[dual d=6] src={label} max|leaf|={mx} (digits={len(str(mx))}) dot0={dot0}", flush=True)


def process_primal_6():
    p_tgt = load_target(SCRATCH / "lll_primal_d6_mid.in")
    red_b = load_basis(SCRATCH / "lll_primal_d6_red.out")
    red_b = [r for r in red_b if any(x != 0 for x in r)]
    print(f"[psi6] Loaded reduced basis: {len(red_b)} rows, max|entry|={max(max(abs(x) for x in r) for r in red_b)}", flush=True)

    # First verify every basis vector still satisfies allLowZero 6!
    n_psi, n_w = 2048, 8192
    u_tab = [sw.step_window(x, 11) for x in range(n_w)]
    for i, v in enumerate(red_b):
        ov = [v[u_tab[x]] - v[(x >> 1) & (n_psi - 1)] for x in range(n_w)]
        wv = sw.fwht_exact(ov)
        for msk in range(n_w):
            if msk.bit_count() < 6:
                assert wv[msk] == 0, f"Basis row {i} corrupted!"

    nonconst = [v for v in red_b if any(x != v[0] for x in v)]
    psi_babai = exact_babai(p_tgt, red_b)
    info_b = verify_primal(6, 11, 1, psi_babai)
    print(f"[psi6 S=1 babai] {info_b}", flush=True)

    # Optimize with IRLS + Babai + 1-opt!
    psi_irls = optimize_psi_irls_cpp(psi_babai, nonconst, n_iters=18)
    psi_irls = exact_babai(psi_irls, red_b, max_passes=4)
    info_i = verify_primal(6, 11, 1, psi_irls)
    print(f"[psi6 S=1 irls ] {info_i}", flush=True)

    psi_best = psi_irls if info_i["osc"] <= info_b["osc"] else psi_babai
    psi_1opt = one_opt(psi_best, nonconst, 1, 11, max_passes=40)
    info_1 = verify_primal(6, 11, 1, psi_1opt)
    print(f"[psi6 S=1 1opt ] {info_1}", flush=True)

    # Also test S = 2 for comparison (prefer S = 1 unless osc/S is >4x worse!)
    best_s, best_psi, best_info = 1, psi_1opt, info_1
    psi2_start = [2 * v for v in psi_1opt]
    psi2_irls = optimize_psi_irls_cpp(psi2_start, nonconst, n_iters=18)
    psi2_irls = exact_babai(psi2_irls, red_b, max_passes=4)
    psi2_1opt = one_opt(psi2_irls, nonconst, 2, 11, max_passes=30)
    info_2 = verify_primal(6, 11, 2, psi2_1opt)
    print(f"[psi6 S=2 1opt ] {info_2}", flush=True)
    if (info_1["osc"] / 1.0) > 4.0 * (info_2["osc"] / 2.0):
        best_s, best_psi, best_info = 2, psi2_1opt, info_2
        print("  -> Selecting S=2 (more than 4x better osc/S)", flush=True)
    else:
        print("  -> Keeping unit scale S=1!", flush=True)

    # Center best_psi
    lo, hi = min(best_psi), max(best_psi)
    sh = (lo + hi) // 2
    best_psi = [v - sh for v in best_psi]
    best_info = verify_primal(6, 11, best_s, best_psi)
    (SCRATCH / "psi_d6.json").write_text(json.dumps({"d": 6, "m": 11, "psi": best_psi, **best_info}))
    print(f"[psi6] Saved psi_d6.json: {best_info}", flush=True)


def python_crosscheck_helpers():
    """Verify exact equivalence of allHighZero, adjPullStep, adjPad, treeDot, and MSB-first Vec.eval."""
    def to_tree(vals, depth):
        if depth == 0:
            return vals[0]
        return (to_tree(vals[0::2], depth - 1), to_tree(vals[1::2], depth - 1))

    def tree_dot(a, b):
        if isinstance(a, int):
            return a * b
        return tree_dot(a[0], b[0]) + tree_dot(a[1], b[1])

    def vec_add(a, b):
        if isinstance(a, int):
            return a + b
        return (vec_add(a[0], b[0]), vec_add(a[1], b[1]))

    def const_vec(d, c):
        if d == 0:
            return c
        sub = const_vec(d - 1, c)
        return (sub, sub)

    def pull_aux(psi, a, b):
        if isinstance(psi, int):
            return psi
        l, r = psi
        return (
            pull_aux(r if rule30(a, b, False) else l, b, False),
            pull_aux(r if rule30(a, b, True) else l, b, True),
        )

    def pull_step(psi):
        return (
            (pull_aux(psi, False, False), pull_aux(psi, False, True)),
            (pull_aux(psi, True, False), pull_aux(psi, True, True)),
        )

    def adj_pull_aux(v, m, a, b):
        if m == 0:
            return v
        vl, vr = v
        c0 = adj_pull_aux(vl, m - 1, b, False)
        c1 = adj_pull_aux(vr, m - 1, b, True)
        r0 = rule30(a, b, False)
        r1 = rule30(a, b, True)
        z = const_vec(m - 1, 0)
        left_acc = vec_add(c0, c1) if (not r0 and not r1) else (c0 if not r0 else (c1 if not r1 else z))
        right_acc = vec_add(c0, c1) if (r0 and r1) else (c0 if r0 else (c1 if r1 else z))
        return (left_acc, right_acc)

    def adj_pull(u, m):
        (u00, u01), (u10, u11) = u
        return vec_add(
            vec_add(adj_pull_aux(u00, m, False, False), adj_pull_aux(u01, m, False, True)),
            vec_add(adj_pull_aux(u10, m, True, False), adj_pull_aux(u11, m, True, True)),
        )

    def pad_right(v):
        if isinstance(v, int):
            return (v, v)
        return (pad_right(v[0]), pad_right(v[1]))

    def pad_left(v):
        return (v, v)

    def adj_pad_right(v):
        l, r = v
        if isinstance(l, int):
            return l + r
        return (adj_pad_right(l), adj_pad_right(r))

    def adj_pad(u):
        return adj_pad_right(vec_add(u[0], u[1]))

    def all_high_zero(d, w, f):
        if d == 0:
            if w == 0:
                return f == 0
            return all_high_zero(0, w - 1, f[0]) and all_high_zero(0, w - 1, f[1])
        if w == 0:
            return True
        return all_high_zero(d, w - 1, f[0]) and all_high_zero(d - 1, w - 1, f[1])

    def fwht_tree(v):
        if isinstance(v, int):
            return v
        fl = fwht_tree(v[0])
        fr = fwht_tree(v[1])
        def sub(a, b):
            if isinstance(a, int):
                return a - b
            return (sub(a[0], b[0]), sub(a[1], b[1]))
        return (vec_add(fl, fr), sub(fl, fr))

    def eval_tree(t, bits, off):
        if isinstance(t, int):
            return t
        return eval_tree(t[1] if bits[off] else t[0], bits, off + 1)

    rng = random.Random(77)
    for m in (0, 1, 2, 3, 4):
        for _ in range(10):
            u = to_tree([rng.randint(-9, 9) for _ in range(1 << (m + 2))], m + 2)
            psi = to_tree([rng.randint(-9, 9) for _ in range(1 << m)], m)
            assert tree_dot(u, pull_step(psi)) == tree_dot(adj_pull(u, m), psi)
            assert tree_dot(u, pad_left(pad_right(psi))) == tree_dot(adj_pad(u), psi)
            fu = fwht_tree(u)
            for d in range(m + 4):
                cond_all = all(
                    eval_tree(fu, [(msk >> i) & 1 for i in range(m + 2)], 0) == 0
                    for msk in range(1 << (m + 2))
                    if msk.bit_count() >= d
                )
                assert all_high_zero(d, m + 2, fu) == cond_all
    print("[crosscheck] allHighZero, adjPullStep, adjPad, treeDot PASSED 100%!", flush=True)


def to_lean_vec(vals: list[int], depth: int, indent: str = "  ") -> str:
    if depth == 0:
        assert len(vals) == 1
        return f"(.leaf ({vals[0]}))" if vals[0] < 0 else f"(.leaf {vals[0]})"
    evens = vals[0::2]
    odds = vals[1::2]
    if depth <= 3:
        return f"(.node {to_lean_vec(evens, depth - 1, '')} {to_lean_vec(odds, depth - 1, '')})"
    nxt = indent + "  "
    return (
        f"(.node\n{nxt}{to_lean_vec(evens, depth - 1, nxt)}\n"
        f"{nxt}{to_lean_vec(odds, depth - 1, nxt)})"
    )


def to_lean_chunked(name: str, vals: list[int], depth: int, chunk_depth: int = 8) -> tuple[str, str]:
    """Emit chunked private sub-definitions of depth `chunk_depth` so Lean never hits maxRecDepth."""
    if depth <= chunk_depth:
        return "", to_lean_vec(vals, depth)
    k = depth - chunk_depth
    n_chunks = 1 << k
    # Split recursively by MSB-first tree order (evens/odds on bit 0..k-1)
    def split_vals(vs, rem):
        if rem == 0:
            return [vs]
        return split_vals(vs[0::2], rem - 1) + split_vals(vs[1::2], rem - 1)
    chunks = split_vals(vals, k)
    assert len(chunks) == n_chunks
    defs = []
    for i, ch in enumerate(chunks):
        defs.append(f"def {name}_c{i} : Vec {chunk_depth} :=\n{to_lean_vec(ch, chunk_depth)}")
    def combine(idx_list, rem):
        if rem == 0:
            return f"{name}_c{idx_list[0]}"
        half = len(idx_list) // 2
        return f"(.node {combine(idx_list[:half], rem - 1)} {combine(idx_list[half:], rem - 1)})"
    return "\n\n".join(defs) + "\n\n", combine(list(range(n_chunks)), k)


def choose_lane_bits(max_abs: int, w: int) -> tuple[int, int]:
    # Need 2^w * 2 * bias < 2^lane_bits with bias > max_abs, bias a power of 2
    needed_bias = 1
    while needed_bias <= max_abs:
        needed_bias <<= 1
    needed_total = needed_bias * 2 * (1 << w)
    lane_bits = 32
    while (1 << lane_bits) <= needed_total:
        lane_bits *= 2
    return lane_bits, needed_bias


def emit_lane_defs(prefix: str, lane_bits: int, max_w: int) -> str:
    # Build 2^lane_bits purely by squaring 4294967296 = 2^32 (no large literal exponents -> 0 warnings)
    lines = [f"/-- Lane modulus base `2 ^ {lane_bits}` for packed SIMD transforms. -/"]
    if lane_bits == 32:
        lines.append(f"def {prefix}Mod0 : Nat := 4294967296")
    elif lane_bits == 64:
        lines.append(f"def {prefix}Mod0 : Nat := 4294967296 * 4294967296")
    elif lane_bits == 128:
        lines.append(f"def {prefix}Mod0 : Nat := let m64 := 4294967296 * 4294967296; m64 * m64")
    elif lane_bits == 256:
        lines.append(
            f"def {prefix}Mod0 : Nat := "
            "let m64 := 4294967296 * 4294967296; let m128 := m64 * m64; m128 * m128"
        )
    else:
        raise ValueError(f"Unsupported lane_bits={lane_bits}")
    lines.append("")
    lines.append(f"def {prefix}Rep0 : Nat := 1")
    for k in range(1, max_w + 1):
        sh = lane_bits * (1 << (k - 1))
        lines.append(f"def {prefix}Rep{k} : Nat := {prefix}Rep{k - 1} + ({prefix}Rep{k - 1} <<< {sh})")
    lines.append("")
    lines.append(f"def {prefix}RepAt : Nat → Nat")
    for k in range(max_w):
        lines.append(f"  | {k} => {prefix}Rep{k}")
    lines.append(f"  | _ => {prefix}Rep{max_w}")
    lines.append("")
    lines.append(f"def {prefix}FwhtPacked (B : Nat) : {{w : Nat}} → Vec w → Nat")
    lines.append("  | 0, .leaf z => (z + (B : Int)).toNat")
    lines.append("  | w + 1, .node l r =>")
    lines.append(f"    let fl := {prefix}FwhtPacked B l")
    lines.append(f"    let fr := {prefix}FwhtPacked B r")
    lines.append("    let bw2 := (2 * B) <<< w")
    lines.append(f"    let shift := {lane_bits} * (1 <<< w)")
    lines.append(f"    (fl + fr) + (((fl + bw2 * {prefix}RepAt w) - fr) <<< shift)")
    return "\n".join(lines)


def emit_lean():
    p2 = json.loads((SCRATCH / "psi_d2.json").read_text())
    p3 = json.loads((SCRATCH / "psi_d3.json").read_text())
    p6 = json.loads((SCRATCH / "psi_d6.json").read_text())
    d2 = json.loads((SCRATCH / "dual_d2.json").read_text())
    d3 = json.loads((SCRATCH / "dual_d3.json").read_text())
    d4 = json.loads((SCRATCH / "dual_d4.json").read_text())
    d5 = json.loads((SCRATCH / "dual_d5.json").read_text())
    d6 = json.loads((SCRATCH / "dual_d6.json").read_text())

    # Double-check all witnesses against exact Python definitions
    for p in (p2, p3, p6):
        verify_primal(p["d"], p["m"], p["S"], p["psi"])
    for dd in (d2, d3, d4, d5, d6):
        ok, dot0 = verify_phys_dual(dd["d"], dd["m"], dd["phys_dual"])
        assert ok and dot0 == dd["dot0"]

    # Choose laneBits for p6 (Vec 13) and d6 (Vec 12)
    # Bound coboundary structurally by |S| + 2 * max|psi| so no redundant kernel min/max sweep is needed
    psi6_max_abs = max(abs(p6["min_val"]), abs(p6["max_val"]))
    cob6_bound = abs(p6["S"]) + 2 * psi6_max_abs
    lb_p6, bias_p6 = choose_lane_bits(cob6_bound, 13)
    lb_d6, bias_d6 = choose_lane_bits(d6["max_abs"], 12)
    print(f"[emit] psi6: S={p6['S']}, osc={p6['osc']}, cob_bound={cob6_bound} -> laneBits={lb_p6}, bias={bias_p6}")
    print(f"[emit] dual6: max_abs={d6['max_abs']} -> laneBits={lb_d6}, bias={bias_d6}")

    # Test exact packed FWHT in Python matches!
    def check_packed_py(vals, lane_bits, bias, w, d_ord, is_high):
        # MSB-first tree order -> flatten leaves in tree order
        def build_pack(vs, depth):
            if depth == 0:
                z = vs[0]
                assert -bias < z < bias
                return z + bias
            fl = build_pack(vs[0::2], depth - 1)
            fr = build_pack(vs[1::2], depth - 1)
            rep = 0
            for idx in range(1 << (depth - 1)):
                rep |= 1 << (lane_bits * idx)
            bw2 = (2 * bias) << (depth - 1)
            sh = lane_bits * (1 << (depth - 1))
            return (fl + fr) + (((fl + bw2 * rep) - fr) << sh)

        pk = build_pack(vals, w)
        target_b = bias << w
        def chk(d_cur, w_cur, v):
            if is_high:
                if d_cur == 0:
                    if w_cur == 0:
                        return v == target_b
                    sh = lane_bits * (1 << (w_cur - 1))
                    return chk(0, w_cur - 1, v & ((1 << sh) - 1)) and chk(0, w_cur - 1, v >> sh)
                if w_cur == 0:
                    return True
                sh = lane_bits * (1 << (w_cur - 1))
                return chk(d_cur, w_cur - 1, v & ((1 << sh) - 1)) and chk(d_cur - 1, w_cur - 1, v >> sh)
            else:
                if d_cur == 0:
                    return True
                if w_cur == 0:
                    return v == target_b
                sh = lane_bits * (1 << (w_cur - 1))
                return chk(d_cur, w_cur - 1, v & ((1 << sh) - 1)) and chk(d_cur - 1, w_cur - 1, v >> sh)
        assert chk(d_ord, w, pk)

    u6 = [sw.step_window(x, 11) for x in range(8192)]
    cob6 = [p6["S"] * (-1 if ((x >> 1) & 1) else 1) + p6["psi"][u6[x]] - p6["psi"][(x >> 1) & 2047] for x in range(8192)]
    check_packed_py(cob6, lb_p6, bias_p6, 13, 6, False)
    check_packed_py(d6["phys_dual"], lb_d6, bias_d6, 12, 6, True)
    print("[emit] Packed SIMD FWHT Python cross-check PASSED for both psi6 and dual6!", flush=True)

    # Also emit lane defs (if lb_p6 == lb_d6, share one set of defs!)
    if lb_p6 == lb_d6:
        lane_section = emit_lane_defs("p", lb_p6, 12)
        p6_fwht, p6_bits = "pFwhtPacked", lb_p6
        d6_fwht, d6_bits = "pFwhtPacked", lb_d6
    else:
        lane_section = emit_lane_defs("p", lb_p6, 12) + "\n\n" + emit_lane_defs("d", lb_d6, 11)
        p6_fwht, p6_bits = "pFwhtPacked", lb_p6
        d6_fwht, d6_bits = "dFwhtPacked", lb_d6

    p6_chunks, p6_body = to_lean_chunked("psi6", p6['psi'], 11, chunk_depth=8)
    d6_chunks, d6_body = to_lean_chunked("dual6", d6['phys_dual'], 12, chunk_depth=8)

    OUT_LEAN.parent.mkdir(parents=True, exist_ok=True)
    text = f"""module

public import Ruliology.CellularAutomata.Rule30Certificates.OneStepWalsh

/-!
# Certificates for order-2, order-3, and order-6 Walsh coboundaries and minimum-width duals

Binary decision trees from `Rule30Certificates.OneStepWalsh` encode three primal potentials
completing the one-step Walsh coboundary staircase through order `6` (`psi2` on `[0, 2]`,
`psi3` on `[0, 4]`, and `psi6` on `[0, 10]`), together with five physical-space dual witnesses
(`physDual2` through `physDual6`) certifying infeasibility at width `m = 2 * d - 2`.

To keep verification memory bounded on 12- and 13-site trees, `psi6` and `physDual6` are checked
through unsigned bit-packed lane-parallel fast Walsh-Hadamard transforms (`pFwhtPacked` and
`checkLowPacked` / `checkHighPacked`). `Rule30OrderSixWalsh` proves soundness of the packed
transform and connects these certificates to `Rule30Prize.Problem2`.
-/

@[expose] public section

set_option Elab.async false

namespace Ruliology.CellularAutomata.Rule30OrderSixWalsh

open Rule30Jen Rule30OneStepWalshBarriers

/-- Test whether every entry of a Walsh-Hadamard tree at Hamming weight `≥ d` is `0`. -/
def allHighZero : Nat → {{w : Nat}} → Vec w → Bool
  | 0, 0, .leaf v => v == 0
  | 0, _ + 1, .node l r => allHighZero 0 l && allHighZero 0 r
  | _ + 1, 0, .leaf _ => true
  | d + 1, _ + 1, .node l r => allHighZero (d + 1) l && allHighZero d r

/-- Pointwise inner product of two `Vec w` trees over all `2 ^ w` leaves. -/
def treeDot : {{w : Nat}} → Vec w → Vec w → Int
  | 0, .leaf a, .leaf b => a * b
  | _ + 1, .node l1 r1, .node l2 r2 => treeDot l1 l2 + treeDot r1 r2

/-- Test whether every leaf of a `Vec w` tree is `0`. -/
def isZeroVec : {{w : Nat}} → Vec w → Bool
  | 0, .leaf v => v == 0
  | _ + 1, .node l r => isZeroVec l && isZeroVec r

/-- Adjoint of `padRight` with respect to `treeDot`. -/
def adjPadRight : {{w : Nat}} → Vec (w + 1) → Vec w
  | 0, .node (.leaf a) (.leaf b) => .leaf (a + b)
  | _ + 1, .node l r => .node (adjPadRight l) (adjPadRight r)

/-- Adjoint of `fun psi => padLeft (padRight psi)` with respect to `treeDot`. -/
def adjPad {{m : Nat}} (u : Vec (m + 2)) : Vec m :=
  match u with
  | .node l r => adjPadRight (Vec.add l r)

/-- Adjoint of `pullStepAux` with respect to `treeDot`. -/
def adjPullStepAux : {{m : Nat}} → Vec m → Bool → Bool → Vec m
  | 0, .leaf x, _, _ => .leaf x
  | m + 1, .node vl vr, a, b =>
    let c0 := adjPullStepAux vl b false
    let c1 := adjPullStepAux vr b true
    let leftAcc :=
      match rule a b false, rule a b true with
      | false, false => Vec.add c0 c1
      | false, true => c0
      | true, false => c1
      | true, true => constVec m 0
    let rightAcc :=
      match rule a b false, rule a b true with
      | true, true => Vec.add c0 c1
      | true, false => c0
      | false, true => c1
      | false, false => constVec m 0
    .node leftAcc rightAcc

/-- Adjoint of `pullStep` with respect to `treeDot`. -/
def adjPullStep {{m : Nat}} (u : Vec (m + 2)) : Vec m :=
  match u with
  | .node (.node u00 u01) (.node u10 u11) =>
    Vec.add
      (Vec.add (adjPullStepAux u00 false false) (adjPullStepAux u01 false true))
      (Vec.add (adjPullStepAux u10 true false) (adjPullStepAux u11 true true))

/-- Check that every low-weight lane (weight `< d`) of a packed FWHT word equals `bias`. -/
def checkLowPacked (laneBits bias : Nat) : Nat → (w : Nat) → Nat → Bool
  | 0, _, _ => true
  | _ + 1, 0, v => v == bias
  | d + 1, w + 1, v =>
    let shift := laneBits * (1 <<< w)
    let lo := v % (1 <<< shift)
    let hi := v >>> shift
    checkLowPacked laneBits bias (d + 1) w lo && checkLowPacked laneBits bias d w hi

/-- Check that every high-weight lane (weight `≥ d`) of a packed FWHT word equals `bias`. -/
def checkHighPacked (laneBits bias : Nat) : Nat → (w : Nat) → Nat → Bool
  | 0, 0, v => v == bias
  | 0, w + 1, v =>
    let shift := laneBits * (1 <<< w)
    let lo := v % (1 <<< shift)
    let hi := v >>> shift
    checkHighPacked laneBits bias 0 w lo && checkHighPacked laneBits bias 0 w hi
  | _ + 1, 0, _ => true
  | d + 1, w + 1, v =>
    let shift := laneBits * (1 <<< w)
    let lo := v % (1 <<< shift)
    let hi := v >>> shift
    checkHighPacked laneBits bias (d + 1) w lo && checkHighPacked laneBits bias d w hi

{lane_section}

/-- Three-site integer potential on `[0, 2]` for the five-site order-2 coboundary. -/
def psi2 : Vec 3 :=
{to_lean_vec(p2['psi'], 3)}

/-- Minimum leaf value of `psi2`. -/
theorem psi2_min : Vec.minVal psi2 = {p2['min_val']} := by decide +kernel

/-- Maximum leaf value of `psi2`. -/
theorem psi2_max : Vec.maxVal psi2 = {p2['max_val']} := by decide +kernel

/-- All Walsh coefficients of `coboundaryVec {p2['S']} psi2` of weight below `2` vanish. -/
theorem psi2_low_zero : allLowZero 2 (Vec.fwht (coboundaryVec {p2['S']} psi2)) = true := by
  decide +kernel

/-- Five-site integer potential on `[0, 4]` for the seven-site order-3 coboundary. -/
def psi3 : Vec 5 :=
{to_lean_vec(p3['psi'], 5)}

/-- Minimum leaf value of `psi3`. -/
theorem psi3_min : Vec.minVal psi3 = {p3['min_val']} := by decide +kernel

/-- Maximum leaf value of `psi3`. -/
theorem psi3_max : Vec.maxVal psi3 = {p3['max_val']} := by decide +kernel

/-- All Walsh coefficients of `coboundaryVec {p3['S']} psi3` of weight below `3` vanish. -/
theorem psi3_low_zero : allLowZero 3 (Vec.fwht (coboundaryVec {p3['S']} psi3)) = true := by
  decide +kernel

/-- Scale factor for the 13-site order-6 coboundary. -/
def S6 : Int := {p6['S']}

{p6_chunks}/-- Eleven-site integer potential on `[0, 10]` for the thirteen-site order-6 coboundary. -/
def psi6 : Vec 11 :=
{p6_body}

/-- Minimum leaf value of `psi6`. -/
theorem psi6_min : Vec.minVal psi6 = {p6['min_val']} := by decide +kernel

/-- Maximum leaf value of `psi6`. -/
theorem psi6_max : Vec.maxVal psi6 = {p6['max_val']} := by decide +kernel

/-- Packed SIMD verification that all order `< 6` Walsh coefficients of `coboundaryVec S6 psi6` vanish. -/
theorem psi6_packed_ok :
    checkLowPacked {p6_bits} ({bias_p6} <<< 13) 6 13 ({p6_fwht} {bias_p6} (coboundaryVec S6 psi6)) = true := by
  decide +kernel

/-- Dual witness ruling out order-2 one-step coboundaries of potential width `≤ 2`. -/
def physDual2 : Vec 4 :=
{to_lean_vec(d2['phys_dual'], 4)}

theorem dual2_high_zero : allHighZero 2 (Vec.fwht physDual2) = true := by decide +kernel
theorem dual2_adj_ok : isZeroVec (Vec.sub (adjPullStep physDual2) (adjPad physDual2)) = true := by
  decide +kernel
theorem dual2_dot_ne_zero : decide (treeDot physDual2 (spin0Vec 1 2) ≠ 0) = true := by decide +kernel

/-- Dual witness ruling out order-3 one-step coboundaries of potential width `≤ 4`. -/
def physDual3 : Vec 6 :=
{to_lean_vec(d3['phys_dual'], 6)}

theorem dual3_high_zero : allHighZero 3 (Vec.fwht physDual3) = true := by decide +kernel
theorem dual3_adj_ok : isZeroVec (Vec.sub (adjPullStep physDual3) (adjPad physDual3)) = true := by
  decide +kernel
theorem dual3_dot_ne_zero : decide (treeDot physDual3 (spin0Vec 1 4) ≠ 0) = true := by decide +kernel

/-- Dual witness ruling out order-4 one-step coboundaries of potential width `≤ 6`. -/
def physDual4 : Vec 8 :=
{to_lean_vec(d4['phys_dual'], 8)}

theorem dual4_high_zero : allHighZero 4 (Vec.fwht physDual4) = true := by decide +kernel
theorem dual4_adj_ok : isZeroVec (Vec.sub (adjPullStep physDual4) (adjPad physDual4)) = true := by
  decide +kernel
theorem dual4_dot_ne_zero : decide (treeDot physDual4 (spin0Vec 1 6) ≠ 0) = true := by decide +kernel

/-- Dual witness ruling out order-5 one-step coboundaries of potential width `≤ 8`. -/
def physDual5 : Vec 10 :=
{to_lean_vec(d5['phys_dual'], 10)}

theorem dual5_high_zero : allHighZero 5 (Vec.fwht physDual5) = true := by decide +kernel
theorem dual5_adj_ok : isZeroVec (Vec.sub (adjPullStep physDual5) (adjPad physDual5)) = true := by
  decide +kernel
theorem dual5_dot_ne_zero : decide (treeDot physDual5 (spin0Vec 1 8) ≠ 0) = true := by decide +kernel

{d6_chunks}/-- Dual witness ruling out order-6 one-step coboundaries of potential width `≤ 10`. -/
def physDual6 : Vec 12 :=
{d6_body}

theorem dual6_min_gt : decide (-({bias_d6} : Int) < Vec.minVal physDual6) = true := by
  decide +kernel
theorem dual6_max_lt : decide (Vec.maxVal physDual6 < ({bias_d6} : Int)) = true := by
  decide +kernel
theorem dual6_high_packed_ok :
    checkHighPacked {d6_bits} ({bias_d6} <<< 12) 6 12 ({d6_fwht} {bias_d6} physDual6) = true := by
  decide +kernel
theorem dual6_adj_ok : isZeroVec (Vec.sub (adjPullStep physDual6) (adjPad physDual6)) = true := by
  decide +kernel
theorem dual6_dot_ne_zero : decide (treeDot physDual6 (spin0Vec 1 10) ≠ 0) = true := by
  decide +kernel

end Ruliology.CellularAutomata.Rule30OrderSixWalsh
"""
    OUT_LEAN.write_text(text)
    print(f"[emit] Wrote {OUT_LEAN} ({len(text)} bytes)", flush=True)


def main():
    t0 = time.time()
    python_crosscheck_helpers()
    process_dual_5_and_6()
    process_primal_6()
    emit_lean()
    print(f"Done in {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
