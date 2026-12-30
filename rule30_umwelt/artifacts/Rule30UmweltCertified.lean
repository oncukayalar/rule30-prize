import Ruliology.CellularAutomata.Rule30Jen
import Ruliology.CellularAutomata.Rule30Realization
import Ruliology.CellularAutomata.Rule30ApexModels

/-!
# Machine-discovered Rule 30 Umwelt formal certificate

Generated automatically by Firewall 2 from the blind discovery and co-resident
Rival CEGAR report. Free of incomplete proofs and compiler-trust tactics; uses standard Lean 4.35.0 axioms only.
-/

namespace Rule30UmweltCertified

open Ruliology.CellularAutomata
open Rule30Jen Rule30Realization Rule30ApexModels

/-! ## 1. Rival-hardened width-3 causal seam subset-cover grammar -/

/-- Number of states in the CEGAR-discovered width-3 subset cover automaton. -/
def umweltStateCount : Nat := 9

/-- Strip bitmask (over 8 length-3 eastern strips) for state `s`. -/
def umweltMask : Nat → Nat
  | 0 => 255
  | 1 => 243
  | 2 => 204
  | 3 => 252
  | 4 => 51
  | 5 => 12
  | 6 => 3
  | 7 => 192
  | 8 => 48
  | _ => 0

/-- Deterministic transition function over anonymized seam symbols `0..3` (`b0*2 + b1`). -/
def umweltStep : Nat → Nat → Option Nat
  | 0, 0 => some 1
  | 0, 1 => some 2
  | 0, 2 => some 3
  | 0, 3 => some 4
  | 1, 0 => some 1
  | 1, 1 => some 5
  | 1, 2 => some 3
  | 1, 3 => some 6
  | 2, 1 => some 2
  | 2, 3 => some 4
  | 3, 0 => some 7
  | 3, 1 => some 2
  | 3, 2 => some 8
  | 3, 3 => some 4
  | 4, 0 => some 1
  | 4, 2 => some 3
  | 5, 1 => some 2
  | 5, 3 => some 4
  | 6, 0 => some 4
  | 6, 2 => some 2
  | 7, 1 => some 5
  | 7, 3 => some 6
  | 8, 0 => some 7
  | 8, 2 => some 8
  | _, _ => none

/-- Integer Perron super-eigenvector weights certifying sub-4 growth base `253/100`. -/
def umweltWeight : Nat → Nat
  | 0 => 10000
  | 1 => 9180
  | 2 => 3966
  | 3 => 6034
  | 4 => 6034
  | 5 => 3966
  | 6 => 3966
  | 7 => 3146
  | 8 => 2068
  | _ => 0

/-- Exact bit-parallel one-step nondeterministic Rule 30 eastern-strip update at width 3. -/
def stripNextMask (mask sym : Nat) : Nat :=
  let b0 := (sym >>> 1) &&& 1
  let b1 := sym &&& 1
  (List.range 8).foldl (fun acc s =>
    if ((mask >>> s) &&& 1) == 1 && (s &&& 1) == b0 && ((s >>> 1) &&& 1) == b1 then
      (List.range 2).foldl (fun acc2 rIn =>
        let mid := (List.range (3 - 2)).foldl (fun mv k =>
          let j := k + 1
          let lV := (s >>> (j - 1)) &&& 1
          let cV := (s >>> j) &&& 1
          let rV := (s >>> (j + 1)) &&& 1
          mv ||| ((lV ^^^ (cV ||| rV)) <<< j)) 0
        let lE := (s >>> (3 - 2)) &&& 1
        let cE := (s >>> (3 - 1)) &&& 1
        let mv := mid ||| ((lE ^^^ (cE ||| rIn)) <<< (3 - 1))
        acc2 ||| (1 <<< mv) ||| (1 <<< (mv ||| 1))) acc
    else acc) 0

/-- Check whether state `s` contains at least one strip compatible with symbol `sym`. -/
def stripCompat (mask sym : Nat) : Bool :=
  let b0 := (sym >>> 1) &&& 1
  let b1 := sym &&& 1
  (List.range 8).any (fun s =>
    ((mask >>> s) &&& 1) == 1 && (s &&& 1) == b0 && ((s >>> 1) &&& 1) == b1)

/-- Kernel-checked inductive closure of the CEGAR-discovered cover automaton. -/
theorem umwelt_cover_closed_sound :
    (List.range umweltStateCount).all (fun s =>
      (List.range 4).all (fun sym =>
        if stripCompat (umweltMask s) sym then
          match umweltStep s sym with
          | none => false
          | some t =>
            decide (t < umweltStateCount) &&
            decide ((stripNextMask (umweltMask s) sym &&& umweltMask t) =
              stripNextMask (umweltMask s) sym)
        else true)) = true := by decide +kernel

/-- Kernel-checked target-state range check for every transition of `umweltStep`. -/
theorem umwelt_step_target_lt :
    (List.range umweltStateCount).all (fun s =>
      (List.range 4).all (fun sym =>
        match umweltStep s sym with
        | none => true
        | some t => decide (t < umweltStateCount))) = true := by decide +kernel

/-- Sum of successor Perron weights out of state `s`. -/
def umweltOutWeight (s : Nat) : Nat :=
  (match umweltStep s 0 with | none => 0 | some t => umweltWeight t) +
  (match umweltStep s 1 with | none => 0 | some t => umweltWeight t) +
  (match umweltStep s 2 with | none => 0 | some t => umweltWeight t) +
  (match umweltStep s 3 with | none => 0 | some t => umweltWeight t)

/-- Kernel-checked integer Perron weight inequality certifying base `253/100`. -/
theorem umwelt_perron_weight_ok :
    (List.range umweltStateCount).all (fun s =>
      decide (0 < umweltWeight s) &&
      decide (100 * umweltOutWeight s ≤ 253 * umweltWeight s)) = true := by decide +kernel

/-- Count of length-`n` symbol words accepted by `umweltStep` starting at state `s`. -/
def umweltWordCount : Nat → Nat → Nat
  | 0, _ => 1
  | n + 1, s =>
    (match umweltStep s 0 with | none => 0 | some t => umweltWordCount n t) +
    (match umweltStep s 1 with | none => 0 | some t => umweltWordCount n t) +
    (match umweltStep s 2 with | none => 0 | some t => umweltWordCount n t) +
    (match umweltStep s 3 with | none => 0 | some t => umweltWordCount n t)

/-- All-`n` weighted growth bound for the CEGAR-discovered seam cover automaton. -/
theorem umwelt_cover_growth_bound_all_n :
    ∀ n s, s < umweltStateCount →
      100 ^ n * umweltWordCount n s ≤ 253 ^ n * umweltWeight s := by
  intro n
  induction n with
  | zero =>
    intro s hs
    have hp := List.all_eq_true.mp umwelt_perron_weight_ok s (List.mem_range.mpr hs)
    have hpos : 0 < umweltWeight s :=
      of_decide_eq_true (Bool.and_eq_true .. |>.mp hp).1
    simp only [umweltWordCount, Nat.pow_zero, Nat.mul_one, Nat.one_mul]
    omega
  | succ n ih =>
    intro s hs
    have hw := List.all_eq_true.mp umwelt_perron_weight_ok s (List.mem_range.mpr hs)
    have hstep_ineq : 100 * umweltOutWeight s ≤ 253 * umweltWeight s :=
      of_decide_eq_true (Bool.and_eq_true .. |>.mp hw).2
    unfold umweltOutWeight at hstep_ineq
    have hlt_all := List.all_eq_true.mp umwelt_step_target_lt s (List.mem_range.mpr hs)
    have hbound_sym : ∀ sym : Nat, sym < 4 →
        100 ^ n * (match umweltStep s sym with | none => 0 | some t => umweltWordCount n t) ≤
        253 ^ n * (match umweltStep s sym with | none => 0 | some t => umweltWeight t) := by
      intro sym hsym
      have hsym_lt := List.all_eq_true.mp hlt_all sym (List.mem_range.mpr hsym)
      cases hst : umweltStep s sym with
      | none => simp
      | some t =>
        simp only [hst, decide_eq_true_eq] at hsym_lt
        exact ih t hsym_lt
    have h0 := hbound_sym 0 (by decide)
    have h1 := hbound_sym 1 (by decide)
    have h2 := hbound_sym 2 (by decide)
    have h3 := hbound_sym 3 (by decide)
    calc 100 ^ (n + 1) * umweltWordCount (n + 1) s
        = 100 * (100 ^ n * (match umweltStep s 0 with | none => 0 | some t => umweltWordCount n t) +
                 100 ^ n * (match umweltStep s 1 with | none => 0 | some t => umweltWordCount n t) +
                 100 ^ n * (match umweltStep s 2 with | none => 0 | some t => umweltWordCount n t) +
                 100 ^ n * (match umweltStep s 3 with | none => 0 | some t => umweltWordCount n t)) := by
            simp only [umweltWordCount, Nat.pow_succ, Nat.mul_add, Nat.mul_assoc,
              Nat.mul_left_comm (100 ^ n) 100]
      _ ≤ 100 * (253 ^ n * (match umweltStep s 0 with | none => 0 | some t => umweltWeight t) +
                 253 ^ n * (match umweltStep s 1 with | none => 0 | some t => umweltWeight t) +
                 253 ^ n * (match umweltStep s 2 with | none => 0 | some t => umweltWeight t) +
                 253 ^ n * (match umweltStep s 3 with | none => 0 | some t => umweltWeight t)) := by
            exact Nat.mul_le_mul_left 100 (by omega)
      _ = 253 ^ n * (100 * ((match umweltStep s 0 with | none => 0 | some t => umweltWeight t) +
                 (match umweltStep s 1 with | none => 0 | some t => umweltWeight t) +
                 (match umweltStep s 2 with | none => 0 | some t => umweltWeight t) +
                 (match umweltStep s 3 with | none => 0 | some t => umweltWeight t))) := by
            simp only [← Nat.mul_add]
            rw [Nat.mul_left_comm]
      _ ≤ 253 ^ n * (253 * umweltWeight s) := Nat.mul_le_mul_left _ hstep_ineq
      _ = 253 ^ (n + 1) * umweltWeight s := by
            rw [Nat.pow_succ, Nat.mul_assoc]

/-! ## 2. Rival-verified valve-clearing family bridged to `Rule30ApexModels.even_zero_cleared_bounds` -/

/-- Exact Boolean checker for `Rule30ApexModels.InG0` via the light-cone derivative. -/
def inG0Bool (w : List Bool) : Bool :=
  xor (apex (w ++ [false])) (apex (w ++ [true]))

theorem inG0_of_inG0Bool {w : List Bool} (h : inG0Bool w = true) : InG0 w := by
  unfold InG0 delta
  exact h

/-- CEGAR-discovered even-zero prefixes of length `6`. -/
def umweltL : Fin 8 → List Bool
  | ⟨0, _⟩ => [false, false, false, false, false, false]
  | ⟨1, _⟩ => [false, true, false, false, false, false]
  | ⟨2, _⟩ => [false, false, false, true, false, false]
  | ⟨3, _⟩ => [false, true, false, true, false, false]
  | ⟨4, _⟩ => [false, false, false, false, false, true]
  | ⟨5, _⟩ => [false, true, false, false, false, true]
  | ⟨6, _⟩ => [false, false, false, true, false, true]
  | ⟨7, _⟩ => [false, true, false, true, false, true]

/-- CEGAR-discovered clearing suffixes of even length at most `8`. -/
def umweltS : Fin 8 → List Bool
  | ⟨0, _⟩ => [false, false]
  | ⟨1, _⟩ => [false, true, true, true, true, true, true, false]
  | ⟨2, _⟩ => [true, false, false, false]
  | ⟨3, _⟩ => [false, true, true, false, false, false, false, false]
  | ⟨4, _⟩ => [true, false]
  | ⟨5, _⟩ => [true, false, false, false, false, false]
  | ⟨6, _⟩ => [true, true, true, false]
  | ⟨7, _⟩ => [true, false, true, false, false, false]

theorem umwelt_lenL : ∀ i : Fin 8, (umweltL i).length = 2 * 3 := by decide

theorem umwelt_injL : ∀ i j : Fin 8, umweltL i = umweltL j → i = j := by decide

theorem umwelt_evenWhite (i : Fin 8) (k : Nat) (hk : k < 3) :
    (umweltL i).getD (2 * k) false = false := by
  have hall : ∀ (j : Fin 8) (idx : Fin 3),
      (umweltL j).getD (2 * idx.val) false = false := by decide
  exact hall i ⟨k, hk⟩

theorem umwelt_evenS : ∀ j : Fin 8, (umweltS j).length % 2 = 0 := by decide

theorem umwelt_bndS : ∀ j : Fin 8, (umweltS j).length ≤ 2 * 4 := by decide

theorem umwelt_cleared_inG0 (i : Fin 8) : InG0 (umweltL i ++ umweltS i) :=
  inG0_of_inG0Bool ((by decide : ∀ j : Fin 8, inG0Bool (umweltL j ++ umweltS j) = true) i)

/-- Direct instantiation of `Rule30ApexModels.even_zero_cleared_bounds` for the
CEGAR-discovered `8`-prefix family at horizon `N = 3 + 4`. -/
theorem umwelt_cleared_bounds :
    (∀ i j : Fin 8, delta (umweltL i ++ umweltS j) = decide (i = j)) ∧
    (∀ St (A : DFA St), A.CorrectUpTo (3 + 4) → 8 ≤ St) ∧
    (∀ St (A : XorNFA St), A.CorrectUpTo (3 + 4) → 8 ≤ St) ∧
    (∀ St (U : UFA St (3 + 4)), U.toNFA.RecognizesUpTo true (3 + 4) → 8 ≤ St) ∧
    (∀ St (A : NFA St), A.RecognizesUpTo true (3 + 4) → 8 ≤ St * (St + 1)) := by
  have h := even_zero_cleared_bounds umweltL umweltS umwelt_lenL umwelt_injL
    umwelt_evenWhite umwelt_evenS umwelt_bndS umwelt_cleared_inG0
  exact ⟨h.1, h.2.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.1⟩

#print axioms umwelt_cover_closed_sound
#print axioms umwelt_perron_weight_ok
#print axioms umwelt_cover_growth_bound_all_n
#print axioms umwelt_cleared_inG0
#print axioms umwelt_cleared_bounds

end Rule30UmweltCertified
