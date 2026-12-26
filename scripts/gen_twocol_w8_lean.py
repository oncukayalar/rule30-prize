#!/usr/bin/env python3
"""Generate Rule30Certificates/TwoColumnEntropyEight.lean from strip_W8_cert.json.

Rebuilds the exact width-8 eastern-strip subset DFA and Moore minimization using
scripts/colab_witness_search.py, verifies the partition matches strip_W8_cert.json
1-for-1, verifies the table-free 256-bit reversible Rule-30 butterfly transition
operator against nib_loop_32 across all 32,615 * 3 = 97,845 transitions, checks
every cover and super-eigenvector inequality, and emits a Core Lean 4.35.0
certificate module using decide +kernel (no native_decide, no sorry).
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import colab_witness_search as sw  # noqa: E402

CERT_JSON = ROOT / "data/colab/r30-search1/out/strip_W8_cert.json"
OUT_LEAN = (
    ROOT
    / "lean_contributions/Ruliology/CellularAutomata/Rule30Certificates/TwoColumnEntropyEight.lean"
)

ALL128 = (1 << 128) - 1
LO64 = (1 << 64) - 1
EVEN128 = int("55" * 16, 16)
ODD128 = int("aa" * 16, 16)
K_M = 32615

D64 = 0x0000000000000000FFFFFFFFFFFFFFFF0000000000000000FFFFFFFFFFFFFFFF
D32 = 0x00000000FFFFFFFF00000000FFFFFFFF00000000FFFFFFFF00000000FFFFFFFF
D16 = 0x0000FFFF0000FFFF0000FFFF0000FFFF0000FFFF0000FFFF0000FFFF0000FFFF
D8 = 0x00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF
D4 = 0x0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F
D2 = 0x3333333333333333333333333333333333333333333333333333333333333333
D1 = 0x5555555555555555555555555555555555555555555555555555555555555555


def compute_butterfly_masks():
    keep = []
    lo_swap = []
    hi_swap = []
    for j in range(6):
        k = lo = hi = 0
        for z in range(256):
            cond = ((z >> (j + 1)) & 1) | ((z >> (j + 2)) & 1)
            if cond == 0:
                k |= 1 << z
            elif ((z >> j) & 1) == 0:
                lo |= 1 << z
            else:
                hi |= 1 << z
        keep.append(k)
        lo_swap.append(lo)
        hi_swap.append(hi)
    return keep, lo_swap, hi_swap


KEEP, LO_SWAP, HI_SWAP = compute_butterfly_masks()


def dilate128(x: int) -> int:
    x = (x | (x << 64)) & D64
    x = (x | (x << 32)) & D32
    x = (x | (x << 16)) & D16
    x = (x | (x << 8)) & D8
    x = (x | (x << 4)) & D4
    x = (x | (x << 2)) & D2
    x = (x | (x << 1)) & D1
    return x


def step_subset_fast(b: int, o: int, mq: int) -> int:
    if b == 0 and o == 0:
        m0 = mq & EVEN128
    elif b == 0 and o == 1:
        m0 = mq & ODD128
    else:
        m0 = mq
    v = dilate128(m0)
    if b == 1:
        v <<= 1
    for j in range(6):
        sh = 1 << j
        v = (v & KEEP[j]) | ((v & LO_SWAP[j]) << sh) | ((v & HI_SWAP[j]) >> sh)
    lo128 = v & ALL128
    hi128 = v >> 128
    u128 = lo128 | hi128
    sw_mask = ((u128 & LO64) << 64) | (u128 >> 64)
    return lo128 | sw_mask


def build_union_masks_and_nibbles(W: int, cert_trans_min: list[list[int]]):
    k = W - 1
    assert k == 7
    n_tails = 1 << k
    assert n_tails == 128

    dfa = sw.build_strip_dfa(W, max_states=100000)
    assert not dfa["capped"], "W=8 DFA unexpectedly hit max_states cap"
    raw_states = dfa["states"]
    raw_trans = dfa["trans"]
    n = len(raw_trans)
    assert n == 65798, f"unexpected raw state count {n}"

    sig_to_cls: dict[tuple[int, ...], int] = {}
    cls = [0] * n
    for i, row in enumerate(raw_trans):
        sig = tuple(0 if j < 0 else 1 for j in row)
        cid = sig_to_cls.get(sig)
        if cid is None:
            cid = len(sig_to_cls)
            sig_to_cls[sig] = cid
        cls[i] = cid
    n_cls = len(sig_to_cls)
    while True:
        new_sig: dict[tuple[int, ...], int] = {}
        new_cls = [0] * n
        for i, row in enumerate(raw_trans):
            sig = (cls[i],) + tuple(-1 if j < 0 else cls[j] for j in row)
            cid = new_sig.get(sig)
            if cid is None:
                cid = len(new_sig)
                new_sig[sig] = cid
            new_cls[i] = cid
        cls = new_cls
        if len(new_sig) == n_cls:
            break
        n_cls = len(new_sig)

    start_cls = cls[0]
    remap = {start_cls: 0}
    next_id = 1
    for c in range(n_cls):
        if c not in remap:
            remap[c] = next_id
            next_id += 1
    cls = [remap[c] for c in cls]

    min_trans = [[-1, -1, -1] for _ in range(n_cls)]
    for i, row in enumerate(raw_trans):
        ci = cls[i]
        min_trans[ci] = [-1 if j < 0 else cls[j] for j in row]

    assert n_cls == K_M, f"expected {K_M} minimized states, got {n_cls}"
    assert min_trans == cert_trans_min, "minimized DFA does not match strip_W8_cert.json"

    U = [0] * n_cls
    for i, s_mask in enumerate(raw_states):
        U[cls[i]] |= s_mask
    assert U[0] == ALL128, "start class union mask is not all 128 tails"

    pairs = [(0, 0), (0, 1), (1, 1)]
    single_trans = {bo: [0] * n_tails for bo in pairs}
    for b, o in pairs:
        for u in range(n_tails):
            if (b | (u & 1)) != o:
                continue
            nxt_mask = 0
            for ext in (0, 1):
                full = b | (u << 1) | (ext << (k + 1))
                nu = 0
                for j in range(k):
                    nu |= (
                        sw.rule30((full >> j) & 1, (full >> (j + 1)) & 1, (full >> (j + 2)) & 1)
                        << j
                    )
                nxt_mask |= 1 << nu
            single_trans[(b, o)][u] = nxt_mask

    nib_tables = {}
    for bo in pairs:
        st = single_trans[bo]
        arr = [0] * 512
        for j in range(32):
            base = j * 4
            for v in range(16):
                acc = 0
                for r in range(4):
                    if (v >> r) & 1:
                        acc |= st[base + r]
                arr[(j << 4) | v] = acc
        nib_tables[bo] = arr

    return U, min_trans, nib_tables


def nib_loop_32(nt: list[int], m: int) -> int:
    acc = 0
    for j in range(32):
        v = (m >> (4 * j)) & 15
        if v:
            acc |= nt[(j << 4) | v]
    return acc


def pack_words(values: list[int], per_leaf: int, width_bits: int, n_leaves: int) -> list[int]:
    leaves = [0] * n_leaves
    for idx, val in enumerate(values):
        leaf = idx // per_leaf
        slot = idx % per_leaf
        leaves[leaf] |= val << (slot * width_bits)
    return leaves


def fmt_tree(leaves: list[int], depth: int, base: int = 0) -> str:
    if depth == 0:
        return hex(leaves[base])
    half = 1 << (depth - 1)
    left = fmt_tree(leaves, depth - 1, base)
    right = fmt_tree(leaves, depth - 1, base + half)
    return f"(S{depth}.mk {left} {right})"


def main() -> None:
    cert = json.loads(CERT_JSON.read_text())
    assert cert["W"] == 8
    assert cert["raw_states"] == 65798
    assert cert["min_states"] == K_M
    eig_p = cert["cert_P"]
    eig_q = cert["cert_Q"]
    w_min = cert["w_min"]
    w_0 = cert["w_0"]
    w_int = cert["w_int"]
    trans_min = cert["trans_min"]

    assert (eig_p, eig_q, w_min, w_0) == (5235, 2321, 694114, 16776192)
    assert len(w_int) == K_M
    assert w_int[0] == w_0
    assert min(w_int) == w_min
    assert max(w_int) < (1 << 24)

    U, min_trans, nib_tables = build_union_masks_and_nibbles(8, trans_min)

    bad_cover = 0
    bad_eig = 0
    recs = [0] * K_M
    for q in range(K_M):
        e00, e01, e11 = (K_M if x < 0 else x for x in min_trans[q])
        wq = w_int[q]
        assert 0 <= e00 <= K_M and 0 <= e01 <= K_M and 0 <= e11 <= K_M
        assert w_min <= wq <= (1 << 24) - 1
        recs[q] = e00 | (e01 << 16) | (e11 << 32) | (wq << 48)

        for bo, nq in zip([(0, 0), (0, 1), (1, 1)], [e00, e01, e11]):
            sm_nib = nib_loop_32(nib_tables[bo], U[q])
            sm_bf = step_subset_fast(bo[0], bo[1], U[q])
            assert sm_bf == sm_nib, f"butterfly mismatch at q={q} bo={bo}"
            if nq == K_M:
                if sm_bf != 0:
                    bad_cover += 1
            else:
                if (sm_bf & (ALL128 ^ U[nq])) != 0:
                    bad_cover += 1

        s = (
            (0 if e00 == K_M else w_int[e00])
            + (0 if e01 == K_M else w_int[e01])
            + (0 if e11 == K_M else w_int[e11])
        )
        if eig_q * s > eig_p * wq:
            bad_eig += 1

    assert bad_cover == 0, f"bad_cover={bad_cover}"
    assert bad_eig == 0, f"bad_eig={bad_eig}"

    mask_leaves = pack_words(U, per_leaf=32, width_bits=128, n_leaves=1024)
    rec_leaves = pack_words(recs, per_leaf=32, width_bits=72, n_leaves=1024)

    mask_str = fmt_tree(mask_leaves, 10)
    rec_str = fmt_tree(rec_leaves, 10)

    lines = [
        "module",
        "",
        "public import Ruliology.CellularAutomata.Rule30TwoColumnEntropy",
        "",
        "/-!",
        "# Rule 30 width-8 eastern-strip DFA and super-eigenvector certificate",
        "",
        "Kernel-checked binary-tree certificate for the minimized 32,615-state width-8 eastern-strip",
        "subset automaton (seven tail bits `x (a + 2) .. x (a + 8)`). Each minimized class stores a",
        "128-bit union subset mask (`maskTree8`), three 16-bit transition indices (dead transitions",
        "encoded as `kM8 = 32615`), and a 24-bit integer weight (`recTree8`) satisfying",
        "`2321 * (w (e00 q) + w (e01 q) + w (e11 q)) ≤ 5235 * w q` with `wMin8 = 694114` and",
        "`w0_8 = 16776192`. Subset transitions are computed by a table-free 256-bit reversible Rule-30",
        "butterfly operator (`dilate128`, `runSwaps`, `step00`, `step01`, `step11`), verified on all",
        "128 singleton tail states in `step_single_ok` and extended to arbitrary subsets by bitwise",
        "monotonicity.",
        "-/",
        "",
        "set_option Elab.async false",
        "",
        "@[expose] public section",
        "",
        "namespace Ruliology.CellularAutomata.Rule30Certificates.TwoColumnEntropyEight",
        "",
        "open Ruliology.CellularAutomata",
        "open Rule30Jen Rule30LeftRichnessStripCert Rule30TwoColumnEntropy",
        "",
        "def kM8 : Nat := 32615",
        "def eigP8 : Nat := 5235",
        "def eigQ8 : Nat := 2321",
        "def wMin8 : Nat := 694114",
        "def w0_8 : Nat := 16776192",
        f"def all128 : Nat := {hex(ALL128)}",
        f"def lo64 : Nat := {hex(LO64)}",
        f"def even128 : Nat := {hex(EVEN128)}",
        f"def odd128 : Nat := {hex(ODD128)}",
        "def mask16 : Nat := 0xffff",
        "def mask72 : Nat := 0xffffffffffffffffff",
        f"def d64 : Nat := {hex(D64)}",
        f"def d32 : Nat := {hex(D32)}",
        f"def d16 : Nat := {hex(D16)}",
        f"def d8 : Nat := {hex(D8)}",
        f"def d4 : Nat := {hex(D4)}",
        f"def d2 : Nat := {hex(D2)}",
        f"def d1 : Nat := {hex(D1)}",
    ]
    for j in range(6):
        lines.append(f"def keep{j} : Nat := {hex(KEEP[j])}")
        lines.append(f"def loSw{j} : Nat := {hex(LO_SWAP[j])}")
        lines.append(f"def hiSw{j} : Nat := {hex(HI_SWAP[j])}")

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
        f"def maskTree8 : S10 := {mask_str}",
        "",
        f"def recTree8 : S10 := {rec_str}",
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
        "noncomputable def fg2 (t : S2) (i : Nat) : Nat := Bool.rec (fg1 t.b i) (fg1 t.a i) (Nat.beq (Nat.land i 2) 0)",
        "noncomputable def fg3 (t : S3) (i : Nat) : Nat := Bool.rec (fg2 t.b i) (fg2 t.a i) (Nat.beq (Nat.land i 4) 0)",
        "noncomputable def fg4 (t : S4) (i : Nat) : Nat := Bool.rec (fg3 t.b i) (fg3 t.a i) (Nat.beq (Nat.land i 8) 0)",
        "noncomputable def fg5 (t : S5) (i : Nat) : Nat := Bool.rec (fg4 t.b i) (fg4 t.a i) (Nat.beq (Nat.land i 16) 0)",
        "noncomputable def fg6 (t : S6) (i : Nat) : Nat := Bool.rec (fg5 t.b i) (fg5 t.a i) (Nat.beq (Nat.land i 32) 0)",
        "noncomputable def fg7 (t : S7) (i : Nat) : Nat := Bool.rec (fg6 t.b i) (fg6 t.a i) (Nat.beq (Nat.land i 64) 0)",
        "noncomputable def fg8 (t : S8) (i : Nat) : Nat := Bool.rec (fg7 t.b i) (fg7 t.a i) (Nat.beq (Nat.land i 128) 0)",
        "noncomputable def fg9 (t : S9) (i : Nat) : Nat := Bool.rec (fg8 t.b i) (fg8 t.a i) (Nat.beq (Nat.land i 256) 0)",
        "noncomputable def fg10 (t : S10) (i : Nat) : Nat := Bool.rec (fg9 t.b i) (fg9 t.a i) (Nat.beq (Nat.land i 512) 0)",
        "",
        "noncomputable def maskOf8 (q : Nat) : Nat :=",
        "  Nat.land (Nat.shiftRight (fg10 maskTree8 (Nat.shiftRight q 5)) (Nat.shiftLeft (Nat.land q 31) 7)) all128",
        "",
        "noncomputable def recOf8 (q : Nat) : Nat :=",
        "  Nat.land (Nat.shiftRight (fg10 recTree8 (Nat.shiftRight q 5)) (Nat.mul 72 (Nat.land q 31))) mask72",
        "",
        "noncomputable def e00_8 (q : Nat) : Nat := Nat.land (recOf8 q) mask16",
        "noncomputable def e01_8 (q : Nat) : Nat := Nat.land (Nat.shiftRight (recOf8 q) 16) mask16",
        "noncomputable def e11_8 (q : Nat) : Nat := Nat.land (Nat.shiftRight (recOf8 q) 32) mask16",
        "noncomputable def wRaw8 (q : Nat) : Nat := Nat.land (Nat.shiftRight (recOf8 q) 48) mask24",
        "noncomputable def wWf8 (q : Nat) : Nat := Bool.rec 0 (wRaw8 q) (Nat.ble (Nat.add q 1) kM8)",
        "",
        "noncomputable def chkEdge8 (sm q1 : Nat) : Bool :=",
        "  Bool.rec (Nat.beq sm 0)",
        "    (Nat.beq (Nat.land sm (Nat.xor all128 (maskOf8 q1))) 0)",
        "    (Nat.ble (Nat.add q1 1) kM8)",
        "",
        "noncomputable def chkNode8 (q : Nat) : Bool :=",
        "  Bool.rec true",
        "    (let mq := maskOf8 q",
        "     let r := recOf8 q",
        "     let e0 := Nat.land r mask16",
        "     let e1 := Nat.land (Nat.shiftRight r 16) mask16",
        "     let e2 := Nat.land (Nat.shiftRight r 32) mask16",
        "     let wq := Nat.land (Nat.shiftRight r 48) mask24",
        "     let s := Nat.add (Nat.add (wWf8 e0) (wWf8 e1)) (wWf8 e2)",
        "     Bool.and",
        "       (Bool.and (Bool.and (Nat.ble wMin8 wq) (Nat.ble (Nat.mul eigQ8 s) (Nat.mul eigP8 wq)))",
        "                 (Bool.and (Bool.and (Nat.ble e0 kM8) (Nat.ble e1 kM8)) (Nat.ble e2 kM8)))",
        "       (Bool.and (Bool.and (chkEdge8 (step00 mq) e0)",
        "                           (chkEdge8 (step01 mq) e1))",
        "                 (chkEdge8 (step11 mq) e2)))",
        "    (Nat.ble (Nat.add q 1) kM8)",
        "",
        "noncomputable def chkSingleAt (s : Nat) : Bool :=",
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
        "theorem step_single_ok : allPow2 chkSingleAt 7 0 = true := by decide +kernel",
        "",
        "theorem init8_ok :",
        "    Bool.and (Nat.beq (maskOf8 0) all128) (Nat.beq (wRaw8 0) w0_8) = true := by decide +kernel",
        "",
        "theorem cert8_ok : allPow2 chkNode8 15 0 = true := by decide +kernel",
        "",
        "end Ruliology.CellularAutomata.Rule30Certificates.TwoColumnEntropyEight",
        "",
    ])

    OUT_LEAN.parent.mkdir(parents=True, exist_ok=True)
    OUT_LEAN.write_text("\n".join(lines))
    print(f"Wrote {OUT_LEAN} ({OUT_LEAN.stat().st_size} bytes)")
    print(f"Verified: raw=65798 min={K_M} butterfly_matches=97845 bad_cover={bad_cover} bad_eig={bad_eig}")


if __name__ == "__main__":
    main()
