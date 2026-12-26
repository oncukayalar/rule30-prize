#!/usr/bin/env python3
"""Generate Rule30Certificates/LeftRichnessEight.lean from strip_W7/W8 certificates.

Builds a refined width-8 (7 eastern tail bits, 128-bit subset masks) cover DFA
with K < 8192 states by keeping the top K_fine stationary-ranked minimized W=8
states and routing remaining transitions to their minimal-popcount enclosing
widened W=7 class (m64 | (m64 << 64)). Verifies 100% cover soundness against
both the 256-bit reversible Rule-30 butterfly and nibble tables, computes a
primitive integer super-eigenvector for the 12-step extremal operator
5 * (M_c w)[q] <= 48 * w[q] (bad = 0 across all K * 4096 state-word pairs),
and emits a standalone Core Lean 4.35.0 certificate using decide +kernel.
"""

from __future__ import annotations

import json
import math
import sys
from pathlib import Path

import torch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import colab_witness_search as sw  # noqa: E402
import gen_twocol_w8_lean as g8  # noqa: E402

CERT7_JSON = ROOT / "data/colab/r30-search1/out/strip_W7_cert.json"
CERT8_JSON = ROOT / "data/colab/r30-search1/out/strip_W8_cert.json"
OUT_LEAN = (
    ROOT
    / "lean_contributions/Ruliology/CellularAutomata/Rule30Certificates/LeftRichnessEight.lean"
)

ALL128 = g8.ALL128
EIG_P = 48
EIG_Q = 5
WBITS = 28
K_BSUF = 10
K_BHI = 2
LANES = 1 << K_BSUF
LIM27 = (1 << (WBITS - 1)) - 1


def get_min_U(W: int, cert_tr: list[list[int]]):
    dfa = sw.build_strip_dfa(W, max_states=100000)
    assert not dfa["capped"]
    raw_s, raw_t = dfa["states"], dfa["trans"]
    n = len(raw_t)
    cls = [0] * n
    sm: dict[tuple[int, ...], int] = {}
    for i, r in enumerate(raw_t):
        cls[i] = sm.setdefault(tuple(0 if x < 0 else 1 for x in r), len(sm))
    while True:
        nsm: dict[tuple[int, ...], int] = {}
        ncls = [0] * n
        for i, r in enumerate(raw_t):
            ncls[i] = nsm.setdefault((cls[i],) + tuple(-1 if x < 0 else cls[x] for x in r), len(nsm))
        if len(nsm) == len(sm):
            cls = ncls
            break
        sm, cls = nsm, ncls
    remap = {cls[0]: 0}
    for c in cls:
        if c not in remap:
            remap[c] = len(remap)
    cls = [remap[c] for c in cls]
    K = len(remap)
    U = [0] * K
    mtr = [[-1, -1, -1] for _ in range(K)]
    for i, m in enumerate(raw_s):
        U[cls[i]] |= m
        mtr[cls[i]] = [-1 if x < 0 else cls[x] for x in raw_t[i]]
    assert mtr == cert_tr, f"W={W} minimized transitions mismatch"
    return U, raw_s, cls


def widen7(m64: int) -> int:
    return m64 | (m64 << 64)


def proj6(m128: int) -> int:
    return (m128 & ((1 << 64) - 1)) | (m128 >> 64)


def build_refined_cover(K_fine: int, U7, raw7_to_min7, U8, raw8_to_min8, tr8, order8, q7_with_bit, all_q7_mask, pop7):
    def find_enclosing_q7(m64: int) -> int:
        if m64 in raw7_to_min7:
            return raw7_to_min7[m64]
        cand = all_q7_mask
        x = m64
        while x:
            lsb = (x & -x).bit_length() - 1
            cand &= q7_with_bit[lsb]
            x &= x - 1
        assert cand != 0, "no enclosing W=7 class"
        best_q, best_p = -1, 999
        while cand:
            q = (cand & -cand).bit_length() - 1
            if pop7[q] < best_p:
                best_p, best_q = pop7[q], q
            cand &= cand - 1
        return best_q

    fine_q8 = order8[:K_fine]
    q8_to_state = {q8: i for i, q8 in enumerate(fine_q8)}
    u8_to_state = {U8[q8]: i for i, q8 in enumerate(fine_q8)}
    q7_to_state: dict[int, int] = {}
    masks = [U8[q8] for q8 in fine_q8]
    trans: list[list[int]] = []

    idx = 0
    while idx < len(masks):
        mq = masks[idx]
        is_fine = idx < K_fine
        q8_orig = fine_q8[idx] if is_fine else -1
        row = [-1, -1, -1]
        for bi, (b, o) in enumerate([(0, 0), (0, 1), (1, 1)]):
            if is_fine:
                nq8 = tr8[q8_orig][bi]
                if nq8 < 0:
                    row[bi] = -1
                    continue
                if nq8 in q8_to_state:
                    row[bi] = q8_to_state[nq8]
                    continue
            sm = g8.step_subset_fast(b, o, mq)
            if sm == 0:
                row[bi] = -1
            elif sm in raw8_to_min8 and raw8_to_min8[sm] in q8_to_state:
                row[bi] = q8_to_state[raw8_to_min8[sm]]
            elif sm in u8_to_state:
                row[bi] = u8_to_state[sm]
            else:
                q7 = find_enclosing_q7(proj6(sm))
                wm = widen7(U7[q7])
                assert (sm & ~wm) == 0
                if wm in u8_to_state:
                    row[bi] = u8_to_state[wm]
                else:
                    if q7 not in q7_to_state:
                        q7_to_state[q7] = len(masks)
                        masks.append(wm)
                    row[bi] = q7_to_state[q7]
        trans.append(row)
        idx += 1

    return masks, trans


def eval_T12(w: torch.Tensor, e0: torch.Tensor, e1: torch.Tensor, e2: torch.Tensor) -> torch.Tensor:
    S = w.unsqueeze(1)
    for _ in range(10):
        S = torch.cat([S[e0] + S[e1], S[e2]], dim=1)
    best = torch.zeros_like(w)
    for p in range(4):
        vec = S
        for bit in range(2):
            if (p >> bit) & 1:
                vec = vec[e2]
            else:
                vec = vec[e0] + vec[e1]
        best = torch.maximum(best, vec.max(dim=1).values)
    best[-1] = 0.0
    return best


def verify_all_words_exact(K: int, trans: list[list[int]], wi: list[int]) -> int:
    """Pure integer check of 5 * (M_c wi)[q] <= 48 * wi[q] over all K * 4096 pairs."""
    e0 = [K if r[0] < 0 else r[0] for r in trans] + [K]
    e1 = [K if r[1] < 0 else r[1] for r in trans] + [K]
    e2 = [K if r[2] < 0 else r[2] for r in trans] + [K]
    w_pad = wi + [0]

    # Build exact int64 matrix on CPU/CUDA via torch.int64!
    dev = "cuda" if torch.cuda.is_available() else "cpu"
    e0t = torch.tensor(e0, dtype=torch.long, device=dev)
    e1t = torch.tensor(e1, dtype=torch.long, device=dev)
    e2t = torch.tensor(e2, dtype=torch.long, device=dev)
    wt = torch.tensor(w_pad, dtype=torch.int64, device=dev)
    S = wt.unsqueeze(1)
    for _ in range(10):
        S = torch.cat([S[e0t] + S[e1t], S[e2t]], dim=1)
    bad = 0
    rhs = EIG_P * wt[:K]
    for p in range(4):
        vec = S
        for bit in range(2):
            if (p >> bit) & 1:
                vec = vec[e2t]
            else:
                vec = vec[e0t] + vec[e1t]
        bad += int((EIG_Q * vec[:K] > rhs.unsqueeze(1)).sum().item())
    return bad


def fmt_tree(leaves: list[int], depth: int, base: int = 0) -> str:
    if depth == 0:
        return hex(leaves[base])
    half = 1 << (depth - 1)
    return f"(S{depth}.mk {fmt_tree(leaves, depth - 1, base)} {fmt_tree(leaves, depth - 1, base + half)})"


def pack_words(values: list[int], per_leaf: int, width_bits: int, n_leaves: int) -> list[int]:
    leaves = [0] * n_leaves
    for idx, val in enumerate(values):
        leaves[idx // per_leaf] |= val << ((idx % per_leaf) * width_bits)
    return leaves


def main() -> None:
    cert7 = json.loads(CERT7_JSON.read_text())
    cert8 = json.loads(CERT8_JSON.read_text())
    M7, tr7 = cert7["min_states"], cert7["trans_min"]
    M8, tr8 = cert8["min_states"], cert8["trans_min"]

    U7, raw7_s, cls7 = get_min_U(7, tr7)
    U8, raw8_s, cls8 = get_min_U(8, tr8)
    raw7_to_min7 = {m: cls7[i] for i, m in enumerate(raw7_s)}
    raw8_to_min8 = {m: cls8[i] for i, m in enumerate(raw8_s)}

    # Also build nibble tables for cross-verification against butterfly
    _, _, nib_tables = g8.build_union_masks_and_nibbles(8, tr8)

    q7_with_bit = [0] * 64
    all_q7_mask = (1 << M7) - 1
    for q7 in range(M7):
        u = U7[q7]
        for b in range(64):
            if (u >> b) & 1:
                q7_with_bit[b] |= 1 << q7
    pop7 = [U7[q7].bit_count() for q7 in range(M7)]

    dev = "cuda" if torch.cuda.is_available() else "cpu"
    tr8_t = torch.tensor(tr8, dtype=torch.long, device=dev)
    pi = torch.ones(M8, dtype=torch.float64, device=dev) / M8
    for _ in range(120):
        npi = torch.zeros_like(pi)
        for col in range(3):
            valid = tr8_t[:, col] >= 0
            npi.scatter_add_(0, tr8_t[valid, col], pi[valid])
        pi = 0.5 * pi + 0.5 * (npi / npi.sum())
    order8 = torch.argsort(pi, descending=True).cpu().tolist()
    if 0 in order8:
        order8.remove(0)
    order8 = [0] + order8

    chosen = None
    for K_fine in (5636, 6090):
        masks, trans = build_refined_cover(
            K_fine, U7, raw7_to_min7, U8, raw8_to_min8, tr8, order8, q7_with_bit, all_q7_mask, pop7
        )
        K = len(masks)
        assert K < 8192, f"K={K} >= 8192"
        assert masks[0] == ALL128

        tr_c = torch.tensor(trans, dtype=torch.long, device=dev)
        Mt = torch.tensor([K], dtype=torch.long, device=dev)
        e0 = torch.cat([torch.where(tr_c[:, 0] < 0, K, tr_c[:, 0]), Mt])
        e1 = torch.cat([torch.where(tr_c[:, 1] < 0, K, tr_c[:, 1]), Mt])
        e2 = torch.cat([torch.where(tr_c[:, 2] < 0, K, tr_c[:, 2]), Mt])

        w = torch.ones(K + 1, dtype=torch.float64, device=dev)
        w[K] = 0.0
        for _ in range(100):
            nw = eval_T12(w, e0, e1, e2)
            w = 0.5 * w + 0.5 * (nw / nw[0])
        nw = eval_T12(w, e0, e1, e2)
        rmax = float((nw[:K] / w[:K]).max().item())
        print(f"Try K_fine={K_fine} -> K={K}: float lam={rmax:.6f} ({math.log2(rmax)/12:.6f} b/c)")
        if rmax >= EIG_P / EIG_Q:
            continue

        wi = torch.round(w * 2048).to(torch.int64)
        wi[:K] = torch.clamp(wi[:K], min=1)
        wi[K] = 0
        ok = False
        for _ in range(40):
            nwi = eval_T12(wi.to(torch.float64), e0, e1, e2).round().to(torch.int64)
            bad = int((EIG_Q * nwi[:K] > EIG_P * wi[:K]).sum().item())
            if bad == 0:
                ok = True
                break
            wi[:K] = torch.maximum(wi[:K], (EIG_Q * nwi[:K] + EIG_P - 1) // EIG_P)
        if not ok:
            print(f"  integer relaxation did not converge for K_fine={K_fine}")
            continue
        wi_list = wi[:K].cpu().tolist()
        g = math.gcd(*wi_list)
        if g > 1:
            wi_list = [x // g for x in wi_list]
        exact_bad = verify_all_words_exact(K, trans, wi_list)
        print(f"  K_fine={K_fine} K={K}: gcd={g} exact_bad={exact_bad} w_min={min(wi_list)} w_0={wi_list[0]} w_max={max(wi_list)}")
        if exact_bad == 0:
            chosen = (K_fine, K, masks, trans, wi_list)
            break

    assert chosen is not None, "Failed to find valid 48/5 certificate"
    K_fine, K, masks, trans, wi_list = chosen
    w_min = min(wi_list)
    w_0 = wi_list[0]
    w_max = max(wi_list)
    g0m = math.gcd(w_min, w_0)
    assert 1 <= w_min <= w_max <= 4095
    assert EIG_P * w_max <= LIM27
    assert EIG_Q * (4096 * w_max) <= LIM27
    assert LIM27 + EIG_Q * (4096 * w_max) < (1 << WBITS)

    # Cross-check all 3 * K transitions against BOTH butterfly and nibble tables
    bad_cover = 0
    recs = [0] * 8192
    for q in range(K):
        e00, e01, e11 = (K if x < 0 else x for x in trans[q])
        wq = wi_list[q]
        assert 0 <= e00 <= K and 0 <= e01 <= K and 0 <= e11 <= K
        recs[q] = e00 | (e01 << 16) | (e11 << 32) | (wq << 48)
        assert recs[q] != 0
        for bo, nq in zip([(0, 0), (0, 1), (1, 1)], [e00, e01, e11]):
            sm_bf = g8.step_subset_fast(bo[0], bo[1], masks[q])
            sm_nib = g8.nib_loop_32(nib_tables[bo], masks[q])
            assert sm_bf == sm_nib, f"butterfly/nibble mismatch at q={q} bo={bo}"
            if nq == K:
                if sm_bf != 0:
                    bad_cover += 1
            else:
                if (sm_bf & (ALL128 ^ masks[nq])) != 0:
                    bad_cover += 1
    assert bad_cover == 0, f"bad_cover={bad_cover}"
    for q in range(K, 8192):
        assert recs[q] == 0

    mask_leaves = pack_words(masks, per_leaf=32, width_bits=128, n_leaves=256)
    mask_str = fmt_tree(mask_leaves, 8)
    rs_str = fmt_tree(recs, 13)

    rep_hex = hex(int("0000001" * LANES, 16))
    msb_hex = hex(int("8000000" * LANES, 16))
    sh_list = [WBITS * (1 << d) for d in range(K_BSUF)]

    lines = [
        "module",
        "",
        "public import Ruliology.CellularAutomata.Rule30TwoColumnEntropy",
        "",
        "/-!",
        "# Rule 30 width-8 eastern-strip cover DFA and 12-step 48/5 certificate",
        "",
        f"Kernel-checked binary-tree certificate for a refined {K}-state width-8 eastern-strip",
        "cover automaton (seven tail bits `x 1 .. x 7`). It retains the top stationary-ranked",
        "minimized width-8 states and closes remaining transitions through minimal-popcount",
        "enclosing widened width-7 classes. Each active state stores a 128-bit subset mask",
        "(`maskTree8R`), three 16-bit transition indices (dead transitions encoded as `kM8R`),",
        f"and a positive integer weight (`rsTree8R`) satisfying",
        "`5 * (M_c w) q ≤ 48 * w q` across all 4,096 length-12 center words `c`.",
        "Subset transitions use a 256-bit reversible Rule-30 butterfly checked on all 128",
        "singleton tail states (`step_single8R_ok`), and the 12-step bound is checked by",
        "1,024-lane 28-bit SIMD arithmetic (`block12_8R_ok`).",
        "-/",
        "",
        "set_option Elab.async false",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 0",
        "",
        "@[expose] public section",
        "",
        "namespace Ruliology.CellularAutomata.Rule30Certificates.LeftRichnessEight",
        "",
        "open Ruliology.CellularAutomata",
        "open Rule30Jen Rule30LeftRichnessStripCert Rule30TwoColumnEntropy",
        "",
        "structure S13 where (a b : S12)",
        "",
        f"def kM8R : Nat := {K}",
        f"def eigP8R : Nat := {EIG_P}",
        f"def eigQ8R : Nat := {EIG_Q}",
        f"def wMin8R : Nat := {w_min}",
        f"def w0_8R : Nat := {w_0}",
        f"def wMax8R : Nat := {w_max}",
        f"def all128 : Nat := {hex(ALL128)}",
        f"def lo64 : Nat := {hex(g8.LO64)}",
        f"def even128 : Nat := {hex(g8.EVEN128)}",
        f"def odd128 : Nat := {hex(g8.ODD128)}",
        "def mask16 : Nat := 0xffff",
        f"def lim27 : Nat := {LIM27}",
        f"def repL8R : Nat := {rep_hex}",
        f"def msbL8R : Nat := {msb_hex}",
        f"def d64 : Nat := {hex(g8.D64)}",
        f"def d32 : Nat := {hex(g8.D32)}",
        f"def d16 : Nat := {hex(g8.D16)}",
        f"def d8 : Nat := {hex(g8.D8)}",
        f"def d4 : Nat := {hex(g8.D4)}",
        f"def d2 : Nat := {hex(g8.D2)}",
        f"def d1 : Nat := {hex(g8.D1)}",
    ]
    for j in range(6):
        lines.append(f"def keep{j} : Nat := {hex(g8.KEEP[j])}")
        lines.append(f"def loSw{j} : Nat := {hex(g8.LO_SWAP[j])}")
        lines.append(f"def hiSw{j} : Nat := {hex(g8.HI_SWAP[j])}")

    lines.extend([
        "",
        "def code7 (f : Nat → Bool) : Nat :=",
        "  (if f 0 then 1 else 0) + (if f 1 then 2 else 0) + (if f 2 then 4 else 0) +",
        "  (if f 3 then 8 else 0) + (if f 4 then 16 else 0) + (if f 5 then 32 else 0) +",
        "  (if f 6 then 64 else 0)",
        "",
        "def nextCode7 (c0 : Bool) (s : Nat) (ext : Bool) : Nat :=",
        "  code7 fun j =>",
        "    if j = 0 then rule c0 (s.testBit 0) (s.testBit 1)",
        "    else if j = 1 then rule (s.testBit 0) (s.testBit 1) (s.testBit 2)",
        "    else if j = 2 then rule (s.testBit 1) (s.testBit 2) (s.testBit 3)",
        "    else if j = 3 then rule (s.testBit 2) (s.testBit 3) (s.testBit 4)",
        "    else if j = 4 then rule (s.testBit 3) (s.testBit 4) (s.testBit 5)",
        "    else if j = 5 then rule (s.testBit 4) (s.testBit 5) (s.testBit 6)",
        "    else rule (s.testBit 5) (s.testBit 6) ext",
        "",
        "noncomputable def dilate128 (x : Nat) : Nat :=",
        "  let x := Nat.land (Nat.lor x (Nat.shiftLeft x 64)) d64",
        "  let x := Nat.land (Nat.lor x (Nat.shiftLeft x 32)) d32",
        "  let x := Nat.land (Nat.lor x (Nat.shiftLeft x 16)) d16",
        "  let x := Nat.land (Nat.lor x (Nat.shiftLeft x 8)) d8",
        "  let x := Nat.land (Nat.lor x (Nat.shiftLeft x 4)) d4",
        "  let x := Nat.land (Nat.lor x (Nat.shiftLeft x 2)) d2",
        "  Nat.land (Nat.lor x (Nat.shiftLeft x 1)) d1",
        "",
        "noncomputable def runSwaps (v : Nat) : Nat :=",
        "  let v := Nat.lor (Nat.lor (Nat.land v keep0) (Nat.shiftLeft (Nat.land v loSw0) 1)) (Nat.shiftRight (Nat.land v hiSw0) 1)",
        "  let v := Nat.lor (Nat.lor (Nat.land v keep1) (Nat.shiftLeft (Nat.land v loSw1) 2)) (Nat.shiftRight (Nat.land v hiSw1) 2)",
        "  let v := Nat.lor (Nat.lor (Nat.land v keep2) (Nat.shiftLeft (Nat.land v loSw2) 4)) (Nat.shiftRight (Nat.land v hiSw2) 4)",
        "  let v := Nat.lor (Nat.lor (Nat.land v keep3) (Nat.shiftLeft (Nat.land v loSw3) 8)) (Nat.shiftRight (Nat.land v hiSw3) 8)",
        "  let v := Nat.lor (Nat.lor (Nat.land v keep4) (Nat.shiftLeft (Nat.land v loSw4) 16)) (Nat.shiftRight (Nat.land v hiSw4) 16)",
        "  let v := Nat.lor (Nat.lor (Nat.land v keep5) (Nat.shiftLeft (Nat.land v loSw5) 32)) (Nat.shiftRight (Nat.land v hiSw5) 32)",
        "  let lo := Nat.land v all128",
        "  let u := Nat.lor lo (Nat.shiftRight v 128)",
        "  Nat.lor lo (Nat.lor (Nat.shiftLeft (Nat.land u lo64) 64) (Nat.shiftRight u 64))",
        "",
        "noncomputable def step00 (mq : Nat) : Nat := runSwaps (dilate128 (Nat.land mq even128))",
        "noncomputable def step01 (mq : Nat) : Nat := runSwaps (dilate128 (Nat.land mq odd128))",
        "noncomputable def step11 (mq : Nat) : Nat := runSwaps (Nat.shiftLeft (dilate128 mq) 1)",
        "",
        "noncomputable def fg1 (t : S1) (i : Nat) : Nat := Bool.rec t.b t.a (Nat.beq (Nat.land i 1) 0)",
    ])
    for d in range(2, 14):
        lines.append(
            f"noncomputable def fg{d} (t : S{d}) (i : Nat) : Nat := "
            f"Bool.rec (fg{d-1} t.b i) (fg{d-1} t.a i) (Nat.beq (Nat.land i {1 << (d - 1)}) 0)"
        )
    lines.append("")
    lines.append("noncomputable def mp0 (f : Nat → Nat) (r : Nat) : Nat := Bool.rec (f r) 0 (Nat.beq r 0)")
    lines.append("noncomputable def mp1 (f : Nat → Nat) (r : S1) : S1 := S1.mk (mp0 f r.a) (mp0 f r.b)")
    for d in range(2, 14):
        lines.append(
            f"noncomputable def mp{d} (f : Nat → Nat) (r : S{d}) : S{d} := "
            f"S{d}.mk (mp{d-1} f r.a) (mp{d-1} f r.b)"
        )
    lines.append("")
    lines.append("noncomputable def al0 (f : Nat → Nat → Bool) (r v : Nat) : Bool := Bool.rec (f r v) true (Nat.beq r 0)")
    lines.append("noncomputable def al1 (f : Nat → Nat → Bool) (r v : S1) : Bool := Bool.rec false (al0 f r.b v.b) (al0 f r.a v.a)")
    for d in range(2, 14):
        lines.append(
            f"noncomputable def al{d} (f : Nat → Nat → Bool) (r v : S{d}) : Bool := "
            f"Bool.rec false (al{d-1} f r.b v.b) (al{d-1} f r.a v.a)"
        )

    lines.extend([
        "",
        f"def maskTree8R : S8 := {mask_str}",
        "",
        f"def rsTree8R : S13 := {rs_str}",
        "",
        "noncomputable def maskOf8R (q : Nat) : Nat :=",
        "  Nat.land (Nat.shiftRight (fg8 maskTree8R (Nat.shiftRight q 5)) (Nat.shiftLeft (Nat.land q 31) 7)) all128",
        "",
        "noncomputable def recOf8R (q : Nat) : Nat := fg13 rsTree8R q",
        "noncomputable def e00_8R (q : Nat) : Nat := Nat.land (recOf8R q) mask16",
        "noncomputable def e01_8R (q : Nat) : Nat := Nat.land (Nat.shiftRight (recOf8R q) 16) mask16",
        "noncomputable def e11_8R (q : Nat) : Nat := Nat.land (Nat.shiftRight (recOf8R q) 32) mask16",
        "noncomputable def wRaw8R (q : Nat) : Nat := Nat.land (Nat.shiftRight (recOf8R q) 48) mask16",
        "noncomputable def wWf8R (q : Nat) : Nat := Bool.rec 0 (wRaw8R q) (Nat.ble (Nat.add q 1) kM8R)",
        "",
        "noncomputable def chkEdge8R (sm q1 : Nat) : Bool :=",
        "  Bool.rec (Nat.beq sm 0)",
        "    (Nat.beq (Nat.land sm (Nat.xor all128 (maskOf8R q1))) 0)",
        "    (Nat.ble (Nat.add q1 1) kM8R)",
        "",
        "noncomputable def chkCoverNode8R (q : Nat) : Bool :=",
        "  Bool.rec (Nat.beq (fg13 rsTree8R q) 0)",
        "    (let mq := maskOf8R q",
        "     let r := recOf8R q",
        "     let e0 := Nat.land r mask16",
        "     let e1 := Nat.land (Nat.shiftRight r 16) mask16",
        "     let e2 := Nat.land (Nat.shiftRight r 32) mask16",
        "     let wq := Nat.land (Nat.shiftRight r 48) mask16",
        "     Bool.and",
        "       (Bool.and (Bool.not (Nat.beq r 0))",
        "         (Bool.and (Bool.and (Nat.ble wMin8R wq) (Nat.ble wq wMax8R))",
        "           (Bool.and (Bool.and (Nat.ble e0 kM8R) (Nat.ble e1 kM8R)) (Nat.ble e2 kM8R))))",
        "       (Bool.and (Bool.and (chkEdge8R (step00 mq) e0) (chkEdge8R (step01 mq) e1))",
        "                 (chkEdge8R (step11 mq) e2)))",
        "    (Nat.ble (Nat.add q 1) kM8R)",
        "",
        "noncomputable def chkSingleAt8R (s : Nat) : Bool :=",
        "  let bit := Nat.shiftLeft 1 s",
        "  let ok00 := Bool.rec true",
        "    (Bool.and ((step00 bit).testBit (nextCode7 false s false))",
        "              ((step00 bit).testBit (nextCode7 false s true)))",
        "    (Bool.not (s.testBit 0))",
        "  let ok01 := Bool.rec true",
        "    (Bool.and ((step01 bit).testBit (nextCode7 false s false))",
        "              ((step01 bit).testBit (nextCode7 false s true)))",
        "    (s.testBit 0)",
        "  let ok11 := Bool.and ((step11 bit).testBit (nextCode7 true s false))",
        "                       ((step11 bit).testBit (nextCode7 true s true))",
        "  Bool.and ok00 (Bool.and ok01 ok11)",
        "",
        "noncomputable def stepStr8R (rs tr : S13) (sh : Nat) : S13 :=",
        "  mp13 (fun r =>",
        "    Nat.lor",
        "      (Nat.add (fg13 tr (Nat.land r mask16)) (fg13 tr (Nat.land (Nat.shiftRight r 16) mask16)))",
        "      (Nat.shiftLeft (fg13 tr (Nat.land (Nat.shiftRight r 32) mask16)) sh)) rs",
        "",
        "noncomputable def stepLtr8R (rs tr : S13) : S13 :=",
        "  mp13 (fun r =>",
        "    Nat.add (fg13 tr (Nat.land r mask16)) (fg13 tr (Nat.land (Nat.shiftRight r 16) mask16))) rs",
        "",
        "noncomputable def stepRtr8R (rs tr : S13) : S13 :=",
        "  mp13 (fun r => fg13 tr (Nat.land (Nat.shiftRight r 32) mask16)) rs",
        "",
        "noncomputable def mul5 (vi : Nat) : Nat :=",
        "  let v2 := Nat.add vi vi",
        "  Nat.add (Nat.add v2 v2) vi",
        "",
        "noncomputable def chkV8R (rs tr : S13) : Bool :=",
        "  al13 (fun r vi =>",
        "    let w := Nat.land (Nat.shiftRight r 48) mask16",
        "    Nat.beq (Nat.land (Nat.add (Nat.mul (Nat.sub lim27 (Nat.mul eigP8R w)) repL8R) (mul5 vi)) msbL8R) 0) rs tr",
        "",
        "noncomputable def runSuf8R (rs : S13) : List Nat → S13 → S13 :=",
        "  List.rec (fun tr => tr) (fun sh _ ih tr => ih (stepStr8R rs tr sh))",
        "",
        "noncomputable def walkHi8R (rs : S13) : Nat → S13 → Bool :=",
        "  Nat.rec (chkV8R rs) (fun _ ih tr => Bool.rec false (ih (stepRtr8R rs tr)) (ih (stepLtr8R rs tr)))",
        "",
        f"def shList8R : List Nat := {sh_list}",
        "",
        "noncomputable def checkBlock12_8R : Bool :=",
        "  let tr0 := mp13 (fun r => Nat.land (Nat.shiftRight r 48) mask16) rsTree8R",
        f"  walkHi8R rsTree8R {K_BHI} (runSuf8R rsTree8R shList8R tr0)",
        "",
        "theorem step_single8R_ok : allPow2 chkSingleAt8R 7 0 = true := by decide +kernel",
        "",
        "theorem cover8R_ok :",
        "    Bool.and (Bool.and (Nat.beq (maskOf8R 0) all128) (Nat.beq (wRaw8R 0) w0_8R))",
        "             (allPow2 chkCoverNode8R 13 0) = true := by decide +kernel",
        "",
        "theorem block12_8R_ok : checkBlock12_8R = true := by decide +kernel",
        "",
        "end Ruliology.CellularAutomata.Rule30Certificates.LeftRichnessEight",
        "",
    ])

    OUT_LEAN.parent.mkdir(parents=True, exist_ok=True)
    OUT_LEAN.write_text("\n".join(lines))
    print(f"Wrote {OUT_LEAN} ({OUT_LEAN.stat().st_size} bytes)")
    print(f"SUMMARY: K_fine={K_fine} K={K} P={EIG_P} Q={EIG_Q} w_min={w_min} w_0={w_0} w_max={w_max} gcd(w_min,w_0)={g0m} coprime=({w_min//g0m}, {w_0//g0m}) bad_cover={bad_cover}")


if __name__ == "__main__":
    main()
