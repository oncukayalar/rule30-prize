"""Generate and live-check zero-sorry Core Lean 4.35.0 proofs for blind umwelt discoveries."""

from __future__ import annotations

import math
from pathlib import Path
import subprocess


def _bool_list_lit(bits: list[int]) -> str:
    return "[" + ", ".join("true" if b else "false" for b in bits) + "]"


def _build_btree(items: list[str], depth: int, default: str, idx: int = 0) -> str:
    if depth == 0:
        val = items[idx] if idx < len(items) else default
        return f"(BTree.leaf {val})"
    half = 1 << (depth - 1)
    left = _build_btree(items, depth - 1, default, idx)
    right = _build_btree(items, depth - 1, default, idx + half)
    return f"(BTree.node {left} {right})"


def _compute_integer_weights(
    n_states: int, transitions: dict[tuple[int, int], int], scale: int = 1000
) -> tuple[list[int], int, int, int, int]:
    """Compute positive integer super-eigenvector weights (weights, p_num, w_min, w0, c_mult)."""
    vec = [1.0] * n_states
    for _ in range(120):
        nxt = [0.0] * n_states
        for (src, _), dst in transitions.items():
            nxt[src] += vec[dst]
        m = max(nxt) if nxt else 1.0
        vec = [v / m for v in nxt]
    weights = [max(1, int(round(v * 1_000_000))) for v in vec]
    worst_ratio = max(
        sum(weights[dst] for (s, _), dst in transitions.items() if s == src)
        / weights[src]
        for src in range(n_states)
    )
    p_num = int(math.ceil(worst_ratio * scale + 1e-12))
    w_min = min(weights)
    w0 = weights[0]
    c_mult = (w0 + w_min - 1) // w_min
    return weights, p_num, w_min, w0, c_mult


def _pack_w_def(width: int) -> str:
    params = " ".join(f"b{j}" for j in range(width))
    terms = " + ".join(f"(if b{j} then {1 << j} else 0)" for j in range(width))
    return f"def packW ({params} : Bool) : Nat :=\n  {terms}"


def _single_strip_mask_def(width: int) -> str:
    lines = [
        "def singleStripMask (sym st : Nat) : Nat :=",
        "  if stripMatchesSym st sym then",
    ]
    if width == 2:
        lines.append("    let mid := 0")
    else:
        for j in range(1, width - 1):
            lines.append(
                f"    let bit{j} := (((st >>> {j - 1}) &&& 1) ^^^ (((st >>> {j}) &&& 1) ||| ((st >>> {j + 1}) &&& 1))) <<< {j}"
            )
        mid_expr = " ||| ".join(f"bit{j}" for j in range(1, width - 1))
        lines.append(f"    let mid := {mid_expr}")
    lines.append(f"    let lE := (st >>> {width - 2}) &&& 1")
    lines.append(f"    let cE := (st >>> {width - 1}) &&& 1")
    lines.append(f"    let mv0 := mid ||| ((lE ^^^ cE) <<< {width - 1})")
    lines.append(f"    let mv1 := mid ||| ((lE ^^^ (cE ||| 1)) <<< {width - 1})")
    lines.append(
        "    (1 <<< mv0) ||| (1 <<< (mv0 ||| 1)) ||| (1 <<< mv1) ||| (1 <<< (mv1 ||| 1))"
    )
    lines.append("  else 0")
    return "\n".join(lines)


def _pack_step_theorem(width: int) -> str:
    total_bits = width + 2
    let_lines = "\n".join(
        f"      let b{j} := code.testBit {j}" for j in range(width)
    )
    s_args = " ".join(f"b{j}" for j in range(width))
    next_args = ["bNew0"] + [f"(rule b{j - 1} b{j} b{j + 1})" for j in range(1, width - 1)]
    next_args.append(f"(rule b{width - 2} b{width - 1} rIn)")
    s_next_expr = "packW " + " ".join(next_args)

    bcons_vars = [f"b{j}" for j in range(width)] + ["bNew0", "rIn"]
    code_expr = "0"
    for v in reversed(bcons_vars):
        code_expr = f"(bcons {v} {code_expr})"

    lt_proof = "Nat.zero_lt_one"
    for _ in range(total_bits):
        lt_proof = f"(bcons_lt {lt_proof})"

    phys_args = " ".join(
        f"(evol y t {j})" for j in range(width)
    )
    rw_eqs = "\n".join(
        f"  have h{j} : evol y (t + 1) {j} = rule (evol y t {j - 1}) (evol y t {j}) (evol y t {j + 1}) := rfl"
        for j in range(1, width)
    )
    rw_list = ", ".join(f"h{j}" for j in range(1, width))
    call_args = " ".join(f"(evol y t {j})" for j in range(width))
    call_args += " (evol y (t + 1) 0)"
    call_args += f" (evol y t {width})"

    return f"""private theorem packStep_tbl_ok :
    allPow2 (fun code =>
{let_lines}
      let bNew0 := code.testBit {width}
      let rIn := code.testBit {width + 1}
      let s := packW {s_args}
      let sNext := {s_next_expr}
      decide (s < {1 << width}) &&
      stripMatchesSym s (symOfPair b0 b1) &&
      (singleStripMask (symOfPair b0 b1) s).testBit sNext) {total_bits} 0 = true := by decide +kernel

private theorem packW_step_mem ({s_args} bNew0 rIn : Bool) :
    let s := packW {s_args}
    let sNext := {s_next_expr}
    s < {1 << width} ∧
    stripMatchesSym s (symOfPair b0 b1) = true ∧
    (singleStripMask (symOfPair b0 b1) s).testBit sNext = true := by
  let code := {code_expr}
  have hlt : code < 2 ^ {total_bits} := {lt_proof}
  have htbl := allPow2_spec _ {total_bits} 0 code hlt packStep_tbl_ok
  rw [Nat.zero_add] at htbl
  simp only [code, testBit_bcons_zero, testBit_bcons_succ, Bool.and_eq_true, decide_eq_true_eq] at htbl
  exact ⟨htbl.1.1, htbl.1.2, htbl.2⟩

/-- Physical width-{width} eastern strip code along trajectory `evol y t`. -/
def physStrip (y : Int → Bool) (t : Nat) : Nat :=
  packW {phys_args}

theorem physStrip_step_mem (y : Int → Bool) (t : Nat) :
    physStrip y t < {1 << width} ∧
    stripMatchesSym (physStrip y t) (symOfPair (evol y t 0) (evol y t 1)) = true ∧
    (singleStripMask (symOfPair (evol y t 0) (evol y t 1)) (physStrip y t)).testBit
      (physStrip y (t + 1)) = true := by
{rw_eqs}
  unfold physStrip
  rw [{rw_list}]
  exact packW_step_mem {call_args}"""


def export_lean_certificate(report: dict[str, object], out_path: Path) -> Path:
    """Emit a zero-sorry, zero-native_decide Core Lean 4.35.0 certificate."""
    seam = report["seam_cover_cegar"]  # type: ignore[assignment]
    exp = seam["export_automaton"]  # type: ignore[index]
    width = int(exp["width"])
    if width < 2 or width > 6:
        raise ValueError(f"Lean certificate export supports width in [2, 6], got {width}.")
    states: list[int] = list(exp["states"])
    n_states = len(states)
    raw_trans: dict[str, int] = dict(exp["transitions"])
    trans: dict[tuple[int, int], int] = {}
    for k, dst in raw_trans.items():
        s_str, sym_str = k.split(",")
        trans[(int(s_str), int(sym_str))] = int(dst)

    scale = 1000
    weights, p_num, w_min, w0, c_mult = _compute_integer_weights(n_states, trans, scale=scale)
    st_depth = max(1, (n_states - 1).bit_length())
    full_mask = (1 << (1 << width)) - 1

    mask_tree = _build_btree([str(m) for m in states], st_depth, "0")
    weight_tree = _build_btree([str(w) for w in weights], st_depth, "0")
    step_trees: list[str] = []
    for sym in range(4):
        entries = [
            f"(some {trans[(s, sym)]})" if (s, sym) in trans else "none"
            for s in range(n_states)
        ]
        step_trees.append(_build_btree(entries, st_depth, "none"))

    emit_hedlund = p_num < 3 * scale
    m_hed = 1
    if emit_hedlund:
        while c_mult * (p_num ** (m_hed + 1)) >= 4 * scale * ((3 * scale) ** m_hed):
            m_hed += 1

    hedlund_block = ""
    hedlund_axioms = ""
    if emit_hedlund:
        hedlund_block = f"""
set_option exponentiation.threshold 2048 in
private theorem umwelt_pow_lt_hedlund : ∀ m : Nat, {m_hed} ≤ m →
    {c_mult} * {p_num} ^ (m + 1) < 4 * {scale} * {3 * scale} ^ m
  | 0, hm => absurd hm (by decide)
  | m + 1, hm => by
    by_cases hbase : m + 1 = {m_hed}
    · rw [hbase]; decide
    · have ih := umwelt_pow_lt_hedlund m (by omega)
      calc {c_mult} * {p_num} ^ (m + 1 + 1)
          = {p_num} * ({c_mult} * {p_num} ^ (m + 1)) := by rw [Nat.pow_succ]; ac_rfl
        _ < {p_num} * (4 * {scale} * {3 * scale} ^ m) := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ ≤ {3 * scale} * (4 * {scale} * {3 * scale} ^ m) := Nat.mul_le_mul_right _ (by decide)
        _ = 4 * {scale} * {3 * scale} ^ (m + 1) := by rw [Nat.pow_succ]; ac_rfl

/-- Strict improvement over Hedlund's `4 * 3 ^ m` two-column bound for all `m ≥ {m_hed}`. -/
theorem umwelt_twoColCount_lt_hedlund (a : Int) {{m : Nat}} (hm : {m_hed} ≤ m) :
    twoColCount a (m + 1) < 4 * 3 ^ m := by
  have h1 := umwelt_twoColCount_mul_le a (m + 1)
  have h2 := umwelt_pow_lt_hedlund m hm
  have hrhs : 4 * {scale} * {3 * scale} ^ m = {scale} ^ (m + 1) * (4 * 3 ^ m) := by
    rw [show ({3 * scale} : Nat) = {scale} * 3 by decide, Nat.mul_pow, Nat.pow_succ]
    ac_rfl
  rw [hrhs] at h2
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt h1 h2)
"""
        hedlund_axioms = "\n#print axioms umwelt_twoColCount_lt_hedlund"

    valve = report["valve_clearing_cegar"]  # type: ignore[assignment]
    pairs: list[dict[str, list[int]]] = list(valve["verified_pairs"])  # type: ignore[index]
    m_count = len(pairs)
    r_half = int(valve["prefix_half_len"])
    max_d = max((len(x["suffix"]) // 2 for x in pairs), default=0)
    is_saturated = bool(valve.get("saturated", False)) and m_count == (1 << r_half)

    if is_saturated:
        by_code: dict[int, list[int]] = {}
        for item in pairs:
            pref = item["prefix"]
            code = sum(((pref[2 * k + 1] & 1) << k) for k in range(r_half))
            by_code[code] = item["suffix"]
        s_items = [_bool_list_lit(by_code[c]) for c in range(m_count)]
        s_tree = _build_btree(s_items, r_half, "[]")
        valve_section = f"""/-- Canonical even-white prefix of length `2 * k` encoding odd bits from `c`. -/
def evenZeroPref : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, c => false :: c.testBit 0 :: evenZeroPref k (c / 2)

private theorem length_evenZeroPref : ∀ (k c : Nat), (evenZeroPref k c).length = 2 * k
  | 0, _ => rfl
  | k + 1, c => by
    simp only [evenZeroPref, List.length_cons]
    have ih := length_evenZeroPref k (c / 2)
    omega

private theorem evenZeroPref_evenWhite : ∀ (k c j : Nat), j < k →
    (evenZeroPref k c).getD (2 * j) false = false
  | 0, _, _, hj => by omega
  | k + 1, c, 0, _ => rfl
  | k + 1, c, j + 1, hj => by
    have ih := evenZeroPref_evenWhite k (c / 2) j (by omega)
    simpa [evenZeroPref, show 2 * (j + 1) = 2 * j + 1 + 1 by omega] using ih

private theorem evenZeroPref_inj : ∀ (k a b : Nat),
    a < 2 ^ k → b < 2 ^ k → evenZeroPref k a = evenZeroPref k b → a = b
  | 0, a, b, ha, hb, _ => by omega
  | k + 1, a, b, ha, hb, heq => by
    simp only [evenZeroPref, List.cons.injEq, true_and] at heq
    have hbit : a.testBit 0 = b.testBit 0 := heq.1
    have hrest : a / 2 = b / 2 :=
      evenZeroPref_inj k (a / 2) (b / 2)
        (by rw [Nat.pow_succ] at ha; omega) (by rw [Nat.pow_succ] at hb; omega) heq.2
    have hmod : a % 2 = b % 2 := by
      have ha0 : a.testBit 0 = decide (a % 2 = 1) := by rw [Nat.testBit_zero]
      have hb0 : b.testBit 0 = decide (b % 2 = 1) := by rw [Nat.testBit_zero]
      rw [ha0, hb0] at hbit
      cases Nat.mod_two_eq_zero_or_one a <;> cases Nat.mod_two_eq_zero_or_one b <;> simp_all
    omega

/-- Binary lookup tree storing the {m_count} CEGAR-discovered clearing suffixes. -/
private def sTree : BTree (List Bool) :=
  {s_tree}

/-- CEGAR-discovered even-zero prefixes of length `{2 * r_half}`. -/
def umweltL (i : Fin {m_count}) : List Bool := evenZeroPref {r_half} i.val

/-- CEGAR-discovered clearing suffixes of even length at most `{2 * max_d}`. -/
def umweltS (i : Fin {m_count}) : List Bool := BTree.lookup [] {r_half} sTree i.val

theorem umwelt_lenL : ∀ i : Fin {m_count}, (umweltL i).length = 2 * {r_half} :=
  fun i => length_evenZeroPref {r_half} i.val

theorem umwelt_injL : ∀ i j : Fin {m_count}, umweltL i = umweltL j → i = j := by
  intro i j h
  exact Fin.ext (evenZeroPref_inj {r_half} i.val j.val i.isLt j.isLt h)

theorem umwelt_evenWhite (i : Fin {m_count}) (k : Nat) (hk : k < {r_half}) :
    (umweltL i).getD (2 * k) false = false :=
  evenZeroPref_evenWhite {r_half} i.val k hk

private def chkValvePair (idx : Nat) : Bool :=
  let s := BTree.lookup [] {r_half} sTree idx
  decide (s.length % 2 = 0) && decide (s.length ≤ 2 * {max_d}) &&
    inG0Bool (evenZeroPref {r_half} idx ++ s)

private theorem umwelt_valve_all_ok : allPow2 chkValvePair {r_half} 0 = true := by
  decide +kernel

theorem umwelt_evenS (j : Fin {m_count}) : (umweltS j).length % 2 = 0 := by
  have h := allPow2_spec chkValvePair {r_half} 0 j.val j.isLt umwelt_valve_all_ok
  rw [Nat.zero_add] at h
  unfold chkValvePair at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem umwelt_bndS (j : Fin {m_count}) : (umweltS j).length ≤ 2 * {max_d} := by
  have h := allPow2_spec chkValvePair {r_half} 0 j.val j.isLt umwelt_valve_all_ok
  rw [Nat.zero_add] at h
  unfold chkValvePair at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

theorem umwelt_cleared_inG0 (i : Fin {m_count}) : InG0 (umweltL i ++ umweltS i) := by
  have h := allPow2_spec chkValvePair {r_half} 0 i.val i.isLt umwelt_valve_all_ok
  rw [Nat.zero_add] at h
  unfold chkValvePair at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact inG0_of_inG0Bool h.2"""
    else:
        v_depth = max(1, (m_count - 1).bit_length())
        l_tree = _build_btree([_bool_list_lit(p["prefix"]) for p in pairs], v_depth, "[]")
        s_tree = _build_btree([_bool_list_lit(p["suffix"]) for p in pairs], v_depth, "[]")
        valve_section = f"""private def lTree : BTree (List Bool) :=
  {l_tree}

private def sTree : BTree (List Bool) :=
  {s_tree}

/-- CEGAR-discovered even-zero prefixes of length `{2 * r_half}`. -/
def umweltL (i : Fin {m_count}) : List Bool := BTree.lookup [] {v_depth} lTree i.val

/-- CEGAR-discovered clearing suffixes of even length at most `{2 * max_d}`. -/
def umweltS (i : Fin {m_count}) : List Bool := BTree.lookup [] {v_depth} sTree i.val

theorem umwelt_lenL : ∀ i : Fin {m_count}, (umweltL i).length = 2 * {r_half} := by decide

theorem umwelt_injL : ∀ i j : Fin {m_count}, umweltL i = umweltL j → i = j := by decide

theorem umwelt_evenWhite (i : Fin {m_count}) (k : Nat) (hk : k < {r_half}) :
    (umweltL i).getD (2 * k) false = false := by
  have hall : ∀ (j : Fin {m_count}) (idx : Fin {r_half}),
      (umweltL j).getD (2 * idx.val) false = false := by decide
  exact hall i ⟨k, hk⟩

private def chkValvePair (idx : Nat) : Bool :=
  if idx < {m_count} then
    let l := BTree.lookup [] {v_depth} lTree idx
    let s := BTree.lookup [] {v_depth} sTree idx
    decide (s.length % 2 = 0) && decide (s.length ≤ 2 * {max_d}) && inG0Bool (l ++ s)
  else true

private theorem umwelt_valve_all_ok : allPow2 chkValvePair {v_depth} 0 = true := by
  decide +kernel

theorem umwelt_evenS (j : Fin {m_count}) : (umweltS j).length % 2 = 0 := by
  have h := allPow2_spec chkValvePair {v_depth} 0 j.val
    (Nat.lt_trans j.isLt (by decide)) umwelt_valve_all_ok
  rw [Nat.zero_add] at h
  unfold chkValvePair at h
  simp only [j.isLt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem umwelt_bndS (j : Fin {m_count}) : (umweltS j).length ≤ 2 * {max_d} := by
  have h := allPow2_spec chkValvePair {v_depth} 0 j.val
    (Nat.lt_trans j.isLt (by decide)) umwelt_valve_all_ok
  rw [Nat.zero_add] at h
  unfold chkValvePair at h
  simp only [j.isLt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

theorem umwelt_cleared_inG0 (i : Fin {m_count}) : InG0 (umweltL i ++ umweltS i) := by
  have h := allPow2_spec chkValvePair {v_depth} 0 i.val
    (Nat.lt_trans i.isLt (by decide)) umwelt_valve_all_ok
  rw [Nat.zero_add] at h
  unfold chkValvePair at h
  simp only [i.isLt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
  exact inG0_of_inG0Bool h.2"""

    lean_src = f"""import Ruliology.CellularAutomata.Rule30Jen
import Ruliology.CellularAutomata.Rule30Realization
import Ruliology.CellularAutomata.Rule30TwoColumnEntropy
import Ruliology.CellularAutomata.Rule30ApexModels

/-!
# Machine-discovered Rule 30 Umwelt formal certificate (v0.2.0)

Generated automatically by Firewall 2 from the blind discovery and co-resident
Rival CEGAR report. Free of incomplete proofs and compiler-trust tactics; uses
standard Lean 4.35.0 axioms only.
-/

namespace Rule30UmweltCertified

open Ruliology.CellularAutomata
open Rule30Jen Rule30Realization Rule30TwoColumnEntropy Rule30ApexModels

/-! ## 0. Balanced binary lookup trees and power-of-two checker -/

inductive BTree (α : Type) where
  | leaf : α → BTree α
  | node : BTree α → BTree α → BTree α

def BTree.lookup {{α : Type}} (dflt : α) : Nat → BTree α → Nat → α
  | 0, BTree.leaf v, _ => v
  | d + 1, BTree.node l r, idx =>
    if idx < 2 ^ d then BTree.lookup dflt d l idx else BTree.lookup dflt d r (idx - 2 ^ d)
  | _, _, _ => dflt

def allPow2 (f : Nat → Bool) : Nat → Nat → Bool
  | 0, base => f base
  | d + 1, base => allPow2 f d base && allPow2 f d (base + 2 ^ d)

theorem allPow2_spec (f : Nat → Bool) : ∀ (d base i : Nat),
    i < 2 ^ d → allPow2 f d base = true → f (base + i) = true
  | 0, base, i, hi, h => by
    have hi0 : i = 0 := by omega
    subst hi0
    simpa [allPow2] using h
  | d + 1, base, i, hi, h => by
    have ⟨hL, hR⟩ := (Bool.and_eq_true _ _).mp h
    by_cases hlt : i < 2 ^ d
    · exact allPow2_spec f d base i hlt hL
    · have hi' : i - 2 ^ d < 2 ^ d := by rw [Nat.pow_succ] at hi; omega
      have hrec := allPow2_spec f d (base + 2 ^ d) (i - 2 ^ d) hi' hR
      rwa [show base + 2 ^ d + (i - 2 ^ d) = base + i by omega] at hrec

private def bcons (b : Bool) (rest : Nat) : Nat :=
  (if b then 1 else 0) + 2 * rest

private theorem bcons_lt {{b : Bool}} {{rest k : Nat}} (h : rest < 2 ^ k) :
    bcons b rest < 2 ^ (k + 1) := by
  unfold bcons
  rw [Nat.pow_succ]
  cases b <;> simp <;> omega

private theorem testBit_bcons_zero (b : Bool) (rest : Nat) :
    (bcons b rest).testBit 0 = b := by
  unfold bcons
  rw [Nat.testBit_zero]
  cases b <;> simp [Nat.add_mod]

private theorem testBit_bcons_succ (b : Bool) (rest k : Nat) :
    (bcons b rest).testBit (k + 1) = rest.testBit k := by
  unfold bcons
  rw [show k + 1 = 1 + k by omega, ← Nat.testBit_shiftRight, Nat.shiftRight_eq_div_pow]
  simp only [Nat.pow_one]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
      show 2 * rest / 2 = rest by omega]
  · simp only [↓reduceIte, show (1 + 2 * rest) / 2 = rest by omega]

/-! ## 1. Minimized width-{width} causal seam quotient cover and physical `twoColCount` bound -/

/-- Number of states in the quotient-minimized width-{width} cover automaton. -/
def umweltStateCount : Nat := {n_states}

private def maskTree : BTree Nat :=
  {mask_tree}

private def weightTree : BTree Nat :=
  {weight_tree}

private def stepTree0 : BTree (Option Nat) :=
  {step_trees[0]}

private def stepTree1 : BTree (Option Nat) :=
  {step_trees[1]}

private def stepTree2 : BTree (Option Nat) :=
  {step_trees[2]}

private def stepTree3 : BTree (Option Nat) :=
  {step_trees[3]}

/-- Union strip bitmask (over {1 << width} length-{width} eastern strips) for quotient state `s`. -/
def umweltMask (s : Nat) : Nat :=
  if s < umweltStateCount then BTree.lookup 0 {st_depth} maskTree s else 0

/-- Integer Perron super-eigenvector weights certifying growth base `{p_num}/{scale}`. -/
def umweltWeight (s : Nat) : Nat :=
  if s < umweltStateCount then BTree.lookup 0 {st_depth} weightTree s else 0

/-- Deterministic transition function over anonymized seam symbols `0..3` (`b0*2 + b1`). -/
def umweltStep (s sym : Nat) : Option Nat :=
  if s < umweltStateCount then
    match sym with
    | 0 => BTree.lookup none {st_depth} stepTree0 s
    | 1 => BTree.lookup none {st_depth} stepTree1 s
    | 2 => BTree.lookup none {st_depth} stepTree2 s
    | 3 => BTree.lookup none {st_depth} stepTree3 s
    | _ => none
  else none

/-- Encode a two-column pair `(b0, b1)` as an anonymized seam symbol in `0..3`. -/
def symOfPair (b0 b1 : Bool) : Nat :=
  (if b0 then 2 else 0) + (if b1 then 1 else 0)

theorem symOfPair_lt (b0 b1 : Bool) : symOfPair b0 b1 < 4 := by
  cases b0 <;> cases b1 <;> decide

/-- Check whether eastern strip `st` matches seam symbol `sym` on sites 0 and 1. -/
def stripMatchesSym (st sym : Nat) : Bool :=
  let b0 := (sym >>> 1) &&& 1
  let b1 := sym &&& 1
  ((st &&& 1) == b0) && (((st >>> 1) &&& 1) == b1)

{_pack_w_def(width)}

{_single_strip_mask_def(width)}

{_pack_step_theorem(width)}

theorem umwelt_init_mask : umweltMask 0 = {full_mask} := by decide

private def chkCoverSym (s sym : Nat) : Bool :=
  allPow2 (fun st =>
    if (umweltMask s).testBit st && stripMatchesSym st sym then
      match umweltStep s sym with
      | none => false
      | some t =>
        decide (t < umweltStateCount) &&
        decide ((singleStripMask sym st &&& umweltMask t) = singleStripMask sym st)
    else true) {width} 0

private def chkCoverState (s : Nat) : Bool :=
  if s < umweltStateCount then
    chkCoverSym s 0 && chkCoverSym s 1 && chkCoverSym s 2 && chkCoverSym s 3
  else true

/-- Kernel-checked inductive union-mask closure of the minimized width-{width} quotient cover. -/
theorem umwelt_cover_closed_sound :
    allPow2 chkCoverState {st_depth} 0 = true := by decide +kernel

private theorem umwelt_cover_step {{q sym st : Nat}} (hq : q < umweltStateCount)
    (hsym : sym < 4) (hst : st < {1 << width})
    (hmem : (umweltMask q).testBit st = true)
    (hmatch : stripMatchesSym st sym = true) :
    ∃ q', umweltStep q sym = some q' ∧ q' < umweltStateCount ∧
      (singleStripMask sym st &&& umweltMask q') = singleStripMask sym st := by
  have hs := allPow2_spec chkCoverState {st_depth} 0 q
    (Nat.lt_trans hq (by decide)) umwelt_cover_closed_sound
  rw [Nat.zero_add] at hs
  unfold chkCoverState at hs
  simp only [hq, ↓reduceIte, Bool.and_eq_true] at hs
  have hchk : chkCoverSym q sym = true := by
    match sym, hsym with
    | 0, _ => exact hs.1.1.1
    | 1, _ => exact hs.1.1.2
    | 2, _ => exact hs.1.2
    | 3, _ => exact hs.2
  have hst_ok := allPow2_spec _ {width} 0 st hst hchk
  rw [Nat.zero_add, hmem, hmatch] at hst_ok
  simp only [Bool.and_self, ↓reduceIte] at hst_ok
  cases hstep : umweltStep q sym with
  | none => rw [hstep] at hst_ok; cases hst_ok
  | some q' =>
    rw [hstep] at hst_ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hst_ok
    exact ⟨q', rfl, hst_ok.1, hst_ok.2⟩

theorem physStrip_cover_step (y : Int → Bool) (t q : Nat)
    (hq : q < umweltStateCount)
    (hmem : (umweltMask q).testBit (physStrip y t) = true) :
    ∃ q', umweltStep q (symOfPair (evol y t 0) (evol y t 1)) = some q' ∧
      q' < umweltStateCount ∧
      (umweltMask q').testBit (physStrip y (t + 1)) = true := by
  have ⟨hst_lt, hmatch, hnext⟩ := physStrip_step_mem y t
  have ⟨q', hstep, hq', hand⟩ :=
    umwelt_cover_step hq (symOfPair_lt _ _) hst_lt hmem hmatch
  have hb := congrArg (fun z => z.testBit (physStrip y (t + 1))) hand
  rw [Nat.testBit_and, hnext, Bool.true_and] at hb
  exact ⟨q', hstep, hq', hb⟩

/-- Sum of successor Perron weights out of state `s`. -/
def umweltOutWeight (s : Nat) : Nat :=
  (match umweltStep s 0 with | none => 0 | some t => umweltWeight t) +
  (match umweltStep s 1 with | none => 0 | some t => umweltWeight t) +
  (match umweltStep s 2 with | none => 0 | some t => umweltWeight t) +
  (match umweltStep s 3 with | none => 0 | some t => umweltWeight t)

private def chkPerronState (s : Nat) : Bool :=
  if s < umweltStateCount then
    decide ({w_min} ≤ umweltWeight s) &&
    decide ({scale} * umweltOutWeight s ≤ {p_num} * umweltWeight s)
  else true

/-- Kernel-checked integer Perron weight inequality certifying base `{p_num}/{scale}`. -/
theorem umwelt_perron_weight_ok :
    allPow2 chkPerronState {st_depth} 0 = true := by decide +kernel

private def chkStepLtState (s : Nat) : Bool :=
  if s < umweltStateCount then
    (match umweltStep s 0 with | none => true | some t => decide (t < umweltStateCount)) &&
    (match umweltStep s 1 with | none => true | some t => decide (t < umweltStateCount)) &&
    (match umweltStep s 2 with | none => true | some t => decide (t < umweltStateCount)) &&
    (match umweltStep s 3 with | none => true | some t => decide (t < umweltStateCount))
  else true

/-- Kernel-checked target-state range check for every transition of `umweltStep`. -/
theorem umwelt_step_target_lt :
    allPow2 chkStepLtState {st_depth} 0 = true := by decide +kernel

/-- Count of length-`n` symbol words accepted by `umweltStep` starting at state `s`. -/
def umweltWordCount : Nat → Nat → Nat
  | 0, _ => 1
  | n + 1, s =>
    (match umweltStep s 0 with | none => 0 | some t => umweltWordCount n t) +
    (match umweltStep s 1 with | none => 0 | some t => umweltWordCount n t) +
    (match umweltStep s 2 with | none => 0 | some t => umweltWordCount n t) +
    (match umweltStep s 3 with | none => 0 | some t => umweltWordCount n t)

/-- Explicit list of length-`n` two-column words accepted by `umweltStep` from state `q`. -/
def umweltAcceptedWords : Nat → Nat → List (List (Bool × Bool))
  | 0, _ => [[]]
  | n + 1, q =>
    (match umweltStep q 0 with | none => [] | some t => (umweltAcceptedWords n t).map ((false, false) :: ·)) ++
    (match umweltStep q 1 with | none => [] | some t => (umweltAcceptedWords n t).map ((false, true) :: ·)) ++
    (match umweltStep q 2 with | none => [] | some t => (umweltAcceptedWords n t).map ((true, false) :: ·)) ++
    (match umweltStep q 3 with | none => [] | some t => (umweltAcceptedWords n t).map ((true, true) :: ·))

theorem umweltAcceptedWords_length : ∀ (n q : Nat),
    (umweltAcceptedWords n q).length = umweltWordCount n q
  | 0, _ => rfl
  | n + 1, q => by
    simp only [umweltAcceptedWords, umweltWordCount, List.length_append]
    have hlen (sym : Nat) (p : Bool × Bool) :
        (match umweltStep q sym with | none => [] | some t => (umweltAcceptedWords n t).map (p :: ·)).length =
        (match umweltStep q sym with | none => 0 | some t => umweltWordCount n t) := by
      cases umweltStep q sym with
      | none => rfl
      | some t => simp [umweltAcceptedWords_length n t]
    rw [hlen 0 (false, false), hlen 1 (false, true), hlen 2 (true, false), hlen 3 (true, true)]

private def twoColSeg0 (y : Int → Bool) : Nat → Nat → List (Bool × Bool)
  | _, 0 => []
  | t, k + 1 => (evol y t 0, evol y t 1) :: twoColSeg0 y (t + 1) k

private theorem map_range_add_seg0 {{α : Type}} (f : Nat → α) : ∀ (n t : Nat),
    (List.range n).map (fun k => f (t + k)) =
      match n with
      | 0 => []
      | k + 1 => f t :: (List.range k).map (fun j => f (t + 1 + j))
  | 0, _ => rfl
  | k + 1, t => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro j _
    show f (t + (j + 1)) = f (t + 1 + j)
    congr 1; omega

private theorem twoColWord_eq_seg0 (a : Int) (n : Nat) (x : Int → Bool) :
    twoColWord a n x = twoColSeg0 (fun q => x (q + a)) 0 n := by
  let y : Int → Bool := fun q => x (q + a)
  have step : ∀ (k t : Nat),
      (List.range k).map (fun j => (evol x (t + j) a, evol x (t + j) (a + 1))) =
        twoColSeg0 y t k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro t
      rw [map_range_add_seg0 (fun s => (evol x s a, evol x s (a + 1))) (k + 1) t]
      dsimp only [twoColSeg0]
      rw [← ih (t + 1)]
      congr 1
      have h1 := evol_shift x a t 0
      have h2 := evol_shift x a t 1
      rw [show (0 : Int) + a = a by omega] at h1
      rw [show (1 : Int) + a = a + 1 by omega] at h2
      exact Prod.ext h1.symm h2.symm
  simpa [twoColWord] using step n 0

private theorem twoColSeg0_mem_aux (y : Int → Bool) : ∀ (n t q : Nat),
    q < umweltStateCount →
    (umweltMask q).testBit (physStrip y t) = true →
    twoColSeg0 y t n ∈ umweltAcceptedWords n q
  | 0, _, _, _, _ => by simp [twoColSeg0, umweltAcceptedWords]
  | n + 1, t, q, hq, hmem => by
    have ⟨q', hstep, hq', hmem'⟩ := physStrip_cover_step y t q hq hmem
    have ih := twoColSeg0_mem_aux y n (t + 1) q' hq' hmem'
    dsimp only [twoColSeg0, umweltAcceptedWords]
    cases hb0 : evol y t 0 <;> cases hb1 : evol y t 1 <;>
      simp [hb0, hb1, symOfPair] at hstep ⊢ <;>
      simp [hstep, ih]

/-- Every realized length-`n` Rule 30 two-column word is accepted from quotient state `0`. -/
theorem twoColWord_mem_umwelt (a : Int) (n : Nat) (x : Int → Bool) :
    twoColWord a n x ∈ umweltAcceptedWords n 0 := by
  rw [twoColWord_eq_seg0]
  apply twoColSeg0_mem_aux _ n 0 0 (by decide)
  rw [umwelt_init_mask, show ({full_mask} : Nat) = 2 ^ {1 << width} - 1 by decide,
    Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (physStrip_step_mem _ 0).1

/-- End-to-end physical bound: `twoColCount a n` is bounded by `umweltWordCount n 0`. -/
theorem umwelt_twoColCount_le_wordCount (a : Int) (n : Nat) :
    twoColCount a n ≤ umweltWordCount n 0 := by
  rw [← umweltAcceptedWords_length n 0]
  exact twoColCount_le_cover (twoColWord_mem_umwelt a n)

/-- All-`n` weighted growth bound for the minimized quotient cover automaton. -/
theorem umwelt_cover_growth_bound_all_n :
    ∀ n s, s < umweltStateCount →
      {scale} ^ n * {w_min} * umweltWordCount n s ≤ {p_num} ^ n * umweltWeight s := by
  intro n
  induction n with
  | zero =>
    intro s hs
    have hp := allPow2_spec chkPerronState {st_depth} 0 s
      (Nat.lt_trans hs (by decide)) umwelt_perron_weight_ok
    rw [Nat.zero_add] at hp
    unfold chkPerronState at hp
    simp only [hs, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hp
    simp only [umweltWordCount, Nat.pow_zero, Nat.one_mul, Nat.mul_one]
    exact hp.1
  | succ n ih =>
    intro s hs
    have hw := allPow2_spec chkPerronState {st_depth} 0 s
      (Nat.lt_trans hs (by decide)) umwelt_perron_weight_ok
    rw [Nat.zero_add] at hw
    unfold chkPerronState at hw
    simp only [hs, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hw
    have hstep_ineq : {scale} * umweltOutWeight s ≤ {p_num} * umweltWeight s := hw.2
    unfold umweltOutWeight at hstep_ineq
    have hlt_all := allPow2_spec chkStepLtState {st_depth} 0 s
      (Nat.lt_trans hs (by decide)) umwelt_step_target_lt
    rw [Nat.zero_add] at hlt_all
    unfold chkStepLtState at hlt_all
    simp only [hs, ↓reduceIte, Bool.and_eq_true] at hlt_all
    have hbound_sym : ∀ (sym : Nat),
        (match umweltStep s sym with | none => true | some t => decide (t < umweltStateCount)) = true →
        {scale} ^ n * {w_min} * (match umweltStep s sym with | none => 0 | some t => umweltWordCount n t) ≤
        {p_num} ^ n * (match umweltStep s sym with | none => 0 | some t => umweltWeight t) := by
      intro sym hsym
      cases hst : umweltStep s sym with
      | none => simp
      | some t =>
        rw [hst, decide_eq_true_eq] at hsym
        exact ih t hsym
    have h0 := hbound_sym 0 hlt_all.1.1.1
    have h1 := hbound_sym 1 hlt_all.1.1.2
    have h2 := hbound_sym 2 hlt_all.1.2
    have h3 := hbound_sym 3 hlt_all.2
    calc {scale} ^ (n + 1) * {w_min} * umweltWordCount (n + 1) s
        = {scale} * ({scale} ^ n * {w_min} * (match umweltStep s 0 with | none => 0 | some t => umweltWordCount n t) +
                 {scale} ^ n * {w_min} * (match umweltStep s 1 with | none => 0 | some t => umweltWordCount n t) +
                 {scale} ^ n * {w_min} * (match umweltStep s 2 with | none => 0 | some t => umweltWordCount n t) +
                 {scale} ^ n * {w_min} * (match umweltStep s 3 with | none => 0 | some t => umweltWordCount n t)) := by
            simp only [umweltWordCount, Nat.pow_succ, Nat.mul_add]
            ac_rfl
      _ ≤ {scale} * ({p_num} ^ n * (match umweltStep s 0 with | none => 0 | some t => umweltWeight t) +
                 {p_num} ^ n * (match umweltStep s 1 with | none => 0 | some t => umweltWeight t) +
                 {p_num} ^ n * (match umweltStep s 2 with | none => 0 | some t => umweltWeight t) +
                 {p_num} ^ n * (match umweltStep s 3 with | none => 0 | some t => umweltWeight t)) := by
            exact Nat.mul_le_mul_left {scale} (by omega)
      _ = {p_num} ^ n * ({scale} * ((match umweltStep s 0 with | none => 0 | some t => umweltWeight t) +
                 (match umweltStep s 1 with | none => 0 | some t => umweltWeight t) +
                 (match umweltStep s 2 with | none => 0 | some t => umweltWeight t) +
                 (match umweltStep s 3 with | none => 0 | some t => umweltWeight t))) := by
            simp only [← Nat.mul_add]
            rw [Nat.mul_left_comm]
      _ ≤ {p_num} ^ n * ({p_num} * umweltWeight s) := Nat.mul_le_mul_left _ hstep_ineq
      _ = {p_num} ^ (n + 1) * umweltWeight s := by
            rw [Nat.pow_succ, Nat.mul_assoc]

/-- End-to-end physical Rule 30 two-column growth bound from the blind quotient cover. -/
theorem umwelt_twoColCount_mul_le (a : Int) (n : Nat) :
    {scale} ^ n * twoColCount a n ≤ {c_mult} * {p_num} ^ n := by
  have hcov : twoColCount a n ≤ umweltWordCount n 0 := umwelt_twoColCount_le_wordCount a n
  have hw := umwelt_cover_growth_bound_all_n n 0 (by decide)
  have hw0 : umweltWeight 0 = {w0} := by decide
  rw [hw0] at hw
  have hc : {w0} ≤ {w_min} * {c_mult} := by decide
  have hscaled : {w_min} * ({scale} ^ n * twoColCount a n) ≤ {w_min} * ({c_mult} * {p_num} ^ n) :=
    calc {w_min} * ({scale} ^ n * twoColCount a n)
        ≤ {w_min} * ({scale} ^ n * umweltWordCount n 0) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcov)
      _ = {scale} ^ n * {w_min} * umweltWordCount n 0 := by ac_rfl
      _ ≤ {p_num} ^ n * {w0} := hw
      _ ≤ {p_num} ^ n * ({w_min} * {c_mult}) := Nat.mul_le_mul_left _ hc
      _ = {w_min} * ({c_mult} * {p_num} ^ n) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left hscaled (by decide : 0 < {w_min})
{hedlund_block}
/-! ## 2. Rival-verified valve-clearing family bridged to `Rule30ApexModels.even_zero_cleared_bounds` -/

/-- Exact Boolean checker for `Rule30ApexModels.InG0` via the light-cone derivative. -/
def inG0Bool (w : List Bool) : Bool :=
  xor (apex (w ++ [false])) (apex (w ++ [true]))

theorem inG0_of_inG0Bool {{w : List Bool}} (h : inG0Bool w = true) : InG0 w := by
  unfold InG0 delta
  exact h

{valve_section}

/-- Full instantiation of all 8 conclusions of `Rule30ApexModels.even_zero_cleared_bounds`
for the CEGAR-discovered `{m_count}`-prefix family at horizon `N = {r_half} + {max_d}`. -/
theorem umwelt_cleared_bounds :
    let F := evenZeroClearedFamily umweltL umweltS umwelt_lenL umwelt_injL
      umwelt_evenWhite umwelt_evenS umwelt_bndS umwelt_cleared_inG0
    (∀ i j : Fin {m_count}, delta (umweltL i ++ umweltS j) = decide (i = j)) ∧
    (∀ S1 S0 (N1 : NFA S1) (N0 : NFA S0),
      N1.RecognizesUpTo true ({r_half} + {max_d}) → N0.RecognizesUpTo false ({r_half} + {max_d}) → {m_count} ≤ S1 * S0) ∧
    (∀ St (A : NFA St), A.RecognizesUpTo true ({r_half} + {max_d}) → {m_count} ≤ St * (St + 1)) ∧
    (∀ St (A : XorNFA St), A.CorrectUpTo ({r_half} + {max_d}) → {m_count} ≤ St) ∧
    (∀ St (U : UFA St ({r_half} + {max_d})), U.toNFA.RecognizesUpTo true ({r_half} + {max_d}) → {m_count} ≤ St) ∧
    (∀ St (A : DFA St), A.CorrectUpTo ({r_half} + {max_d}) → {m_count} ≤ St) ∧
    (∀ (T : CommTree (Fin {m_count}) (Fin {m_count} × Bool)),
      (∀ i j,
        T.eval i (j, false) = apex (F.L i ++ F.R0 j) ∧
        T.eval i (j, true) = apex (F.L i ++ F.R1 j)) →
      {m_count} ≤ T.leaves ∧ {m_count} ≤ 2 ^ T.depth) ∧
    (1 ≤ {r_half} → ∀ St c fuel (A : TwoWayDFA St),
      (∀ i j,
        A.runCut (2 * {r_half}) (F.L i ++ F.R0 j) fuel A.start 1 c = some (apex (F.L i ++ F.R0 j)) ∧
        A.runCut (2 * {r_half}) (F.L i ++ F.R1 j) fuel A.start 1 c = some (apex (F.L i ++ F.R1 j))) →
      {m_count} ≤ 2 * (St + 1) ^ c) :=
  even_zero_cleared_bounds umweltL umweltS umwelt_lenL umwelt_injL
    umwelt_evenWhite umwelt_evenS umwelt_bndS umwelt_cleared_inG0

#print axioms umwelt_cover_closed_sound
#print axioms umwelt_perron_weight_ok
#print axioms umwelt_twoColCount_mul_le{hedlund_axioms}
#print axioms umwelt_cleared_inG0
#print axioms umwelt_cleared_bounds

end Rule30UmweltCertified
"""
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(lean_src, encoding="utf-8")
    return out_path


def verify_lean_certificate(
    lean_file: Path,
    kit_lean_dir: Path,
    watchdog_script: Path | None = None,
) -> dict[str, object]:
    """Compile the generated Lean 4.35.0 certificate against prebuilt kit oleans."""
    base_cmd = [
        "lake",
        "--dir",
        str(kit_lean_dir),
        "env",
        "lean",
        str(lean_file),
    ]
    cmd = ["bash", str(watchdog_script), *base_cmd] if watchdog_script else base_cmd
    proc = subprocess.run(cmd, capture_output=True, text=True, timeout=180)
    axioms_lines = [l for l in proc.stdout.splitlines() if "depends on axioms:" in l]
    has_sorry = "sorryAx" in proc.stdout
    has_native = "Lean.ofReduceBool" in proc.stdout or "Lean.trustCompiler" in proc.stdout
    peak_kb = None
    for l in proc.stderr.splitlines():
        if l.startswith("WATCHDOG_PEAK_RSS_KB="):
            peak_kb = int(l.split("=", 1)[1])
    ok = proc.returncode == 0 and not has_sorry and not has_native
    res: dict[str, object] = {
        "returncode": proc.returncode,
        "ok": ok,
        "has_sorryAx": has_sorry,
        "has_native_decide": has_native,
        "axioms_output": axioms_lines,
        "peak_rss_kb": peak_kb,
    }
    if not ok:
        defang = lambda s: s.replace(str(lean_file.parent), "<artifacts>").replace(str(kit_lean_dir), "<kit_lean>")
        res["stdout"] = defang(proc.stdout[-1500:])
        res["stderr"] = defang(proc.stderr[-1500:])
    return res
