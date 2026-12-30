"""Generate and live-check zero-sorry Core Lean 4.35.0 proofs for blind umwelt discoveries."""

from __future__ import annotations

import math
from pathlib import Path
import subprocess


def _bool_list_lit(bits: list[int]) -> str:
    return "[" + ", ".join("true" if b else "false" for b in bits) + "]"


def _compute_integer_weights(
    n_states: int, transitions: dict[tuple[int, int], int], scale: int = 100
) -> tuple[list[int], int]:
    """Compute strictly positive integer Perron super-eigenvector weights (num, den=scale)."""
    vec = [1.0] * n_states
    for _ in range(40):
        nxt = [0.0] * n_states
        for (src, _), dst in transitions.items():
            nxt[src] += vec[dst]
        m = max(nxt) if nxt else 1.0
        vec = [v / m for v in nxt]
    weights = [max(100, int(round(v * 10000))) for v in vec]
    worst_ratio = 0.0
    for src in range(n_states):
        out_sum = sum(weights[dst] for (s, _), dst in transitions.items() if s == src)
        worst_ratio = max(worst_ratio, out_sum / weights[src])
    num = int(math.ceil(worst_ratio * scale))
    return weights, num


def export_lean_certificate(report: dict[str, object], out_path: Path) -> Path:
    """Emit a zero-sorry, zero-native_decide Core Lean 4.35.0 certificate."""
    seam = report["seam_cover_cegar"]  # type: ignore[assignment]
    exp = seam["export_automaton"]  # type: ignore[index]
    width = int(exp["width"])
    states: list[int] = list(exp["states"])
    raw_trans: dict[str, int] = dict(exp["transitions"])
    trans: dict[tuple[int, int], int] = {}
    for k, dst in raw_trans.items():
        s_str, sym_str = k.split(",")
        trans[(int(s_str), int(sym_str))] = int(dst)
    weights, p_num = _compute_integer_weights(len(states), trans, scale=100)

    valve = report["valve_clearing_cegar"]  # type: ignore[assignment]
    pairs: list[dict[str, list[int]]] = list(valve["verified_pairs"])  # type: ignore[index]
    m_count = len(pairs)
    r_half = int(valve["prefix_half_len"])
    max_d = max(len(x["suffix"]) // 2 for x in pairs)

    state_cases = "\n".join(f"  | {i} => {m}" for i, m in enumerate(states))
    weight_cases = "\n".join(f"  | {i} => {w}" for i, w in enumerate(weights))
    trans_cases = "\n".join(
        f"  | {s}, {sym} => some {d}"
        for (s, sym), d in sorted(trans.items())
    )
    pair_defs_L = "\n".join(
        f"  | ⟨{i}, _⟩ => {_bool_list_lit(p['prefix'])}" for i, p in enumerate(pairs)
    )
    pair_defs_S = "\n".join(
        f"  | ⟨{i}, _⟩ => {_bool_list_lit(p['suffix'])}" for i, p in enumerate(pairs)
    )

    lean_src = f"""import Ruliology.CellularAutomata.Rule30Jen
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

/-! ## 1. Rival-hardened width-{width} causal seam subset-cover grammar -/

/-- Number of states in the CEGAR-discovered width-{width} subset cover automaton. -/
def umweltStateCount : Nat := {len(states)}

/-- Strip bitmask (over {1 << width} length-{width} eastern strips) for state `s`. -/
def umweltMask : Nat → Nat
{state_cases}
  | _ => 0

/-- Deterministic transition function over anonymized seam symbols `0..3` (`b0*2 + b1`). -/
def umweltStep : Nat → Nat → Option Nat
{trans_cases}
  | _, _ => none

/-- Integer Perron super-eigenvector weights certifying sub-4 growth base `{p_num}/100`. -/
def umweltWeight : Nat → Nat
{weight_cases}
  | _ => 0

/-- Exact bit-parallel one-step nondeterministic Rule 30 eastern-strip update at width {width}. -/
def stripNextMask (mask sym : Nat) : Nat :=
  let b0 := (sym >>> 1) &&& 1
  let b1 := sym &&& 1
  (List.range {1 << width}).foldl (fun acc s =>
    if ((mask >>> s) &&& 1) == 1 && (s &&& 1) == b0 && ((s >>> 1) &&& 1) == b1 then
      (List.range 2).foldl (fun acc2 rIn =>
        let mid := (List.range ({width} - 2)).foldl (fun mv k =>
          let j := k + 1
          let lV := (s >>> (j - 1)) &&& 1
          let cV := (s >>> j) &&& 1
          let rV := (s >>> (j + 1)) &&& 1
          mv ||| ((lV ^^^ (cV ||| rV)) <<< j)) 0
        let lE := (s >>> ({width} - 2)) &&& 1
        let cE := (s >>> ({width} - 1)) &&& 1
        let mv := mid ||| ((lE ^^^ (cE ||| rIn)) <<< ({width} - 1))
        acc2 ||| (1 <<< mv) ||| (1 <<< (mv ||| 1))) acc
    else acc) 0

/-- Check whether state `s` contains at least one strip compatible with symbol `sym`. -/
def stripCompat (mask sym : Nat) : Bool :=
  let b0 := (sym >>> 1) &&& 1
  let b1 := sym &&& 1
  (List.range {1 << width}).any (fun s =>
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

/-- Kernel-checked integer Perron weight inequality certifying base `{p_num}/100`. -/
theorem umwelt_perron_weight_ok :
    (List.range umweltStateCount).all (fun s =>
      decide (0 < umweltWeight s) &&
      decide (100 * umweltOutWeight s ≤ {p_num} * umweltWeight s)) = true := by decide +kernel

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
      100 ^ n * umweltWordCount n s ≤ {p_num} ^ n * umweltWeight s := by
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
    have hstep_ineq : 100 * umweltOutWeight s ≤ {p_num} * umweltWeight s :=
      of_decide_eq_true (Bool.and_eq_true .. |>.mp hw).2
    unfold umweltOutWeight at hstep_ineq
    have hlt_all := List.all_eq_true.mp umwelt_step_target_lt s (List.mem_range.mpr hs)
    have hbound_sym : ∀ sym : Nat, sym < 4 →
        100 ^ n * (match umweltStep s sym with | none => 0 | some t => umweltWordCount n t) ≤
        {p_num} ^ n * (match umweltStep s sym with | none => 0 | some t => umweltWeight t) := by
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
      _ ≤ 100 * ({p_num} ^ n * (match umweltStep s 0 with | none => 0 | some t => umweltWeight t) +
                 {p_num} ^ n * (match umweltStep s 1 with | none => 0 | some t => umweltWeight t) +
                 {p_num} ^ n * (match umweltStep s 2 with | none => 0 | some t => umweltWeight t) +
                 {p_num} ^ n * (match umweltStep s 3 with | none => 0 | some t => umweltWeight t)) := by
            exact Nat.mul_le_mul_left 100 (by omega)
      _ = {p_num} ^ n * (100 * ((match umweltStep s 0 with | none => 0 | some t => umweltWeight t) +
                 (match umweltStep s 1 with | none => 0 | some t => umweltWeight t) +
                 (match umweltStep s 2 with | none => 0 | some t => umweltWeight t) +
                 (match umweltStep s 3 with | none => 0 | some t => umweltWeight t))) := by
            simp only [← Nat.mul_add]
            rw [Nat.mul_left_comm]
      _ ≤ {p_num} ^ n * ({p_num} * umweltWeight s) := Nat.mul_le_mul_left _ hstep_ineq
      _ = {p_num} ^ (n + 1) * umweltWeight s := by
            rw [Nat.pow_succ, Nat.mul_assoc]

/-! ## 2. Rival-verified valve-clearing family bridged to `Rule30ApexModels.even_zero_cleared_bounds` -/

/-- Exact Boolean checker for `Rule30ApexModels.InG0` via the light-cone derivative. -/
def inG0Bool (w : List Bool) : Bool :=
  xor (apex (w ++ [false])) (apex (w ++ [true]))

theorem inG0_of_inG0Bool {{w : List Bool}} (h : inG0Bool w = true) : InG0 w := by
  unfold InG0 delta
  exact h

/-- CEGAR-discovered even-zero prefixes of length `{2 * r_half}`. -/
def umweltL : Fin {m_count} → List Bool
{pair_defs_L}

/-- CEGAR-discovered clearing suffixes of even length at most `{2 * max_d}`. -/
def umweltS : Fin {m_count} → List Bool
{pair_defs_S}

theorem umwelt_lenL : ∀ i : Fin {m_count}, (umweltL i).length = 2 * {r_half} := by decide

theorem umwelt_injL : ∀ i j : Fin {m_count}, umweltL i = umweltL j → i = j := by decide

theorem umwelt_evenWhite (i : Fin {m_count}) (k : Nat) (hk : k < {r_half}) :
    (umweltL i).getD (2 * k) false = false := by
  have hall : ∀ (j : Fin {m_count}) (idx : Fin {r_half}),
      (umweltL j).getD (2 * idx.val) false = false := by decide
  exact hall i ⟨k, hk⟩

theorem umwelt_evenS : ∀ j : Fin {m_count}, (umweltS j).length % 2 = 0 := by decide

theorem umwelt_bndS : ∀ j : Fin {m_count}, (umweltS j).length ≤ 2 * {max_d} := by decide

theorem umwelt_cleared_inG0 (i : Fin {m_count}) : InG0 (umweltL i ++ umweltS i) :=
  inG0_of_inG0Bool ((by decide : ∀ j : Fin {m_count}, inG0Bool (umweltL j ++ umweltS j) = true) i)

/-- Direct instantiation of `Rule30ApexModels.even_zero_cleared_bounds` for the
CEGAR-discovered `{m_count}`-prefix family at horizon `N = {r_half} + {max_d}`. -/
theorem umwelt_cleared_bounds :
    (∀ i j : Fin {m_count}, delta (umweltL i ++ umweltS j) = decide (i = j)) ∧
    (∀ St (A : DFA St), A.CorrectUpTo ({r_half} + {max_d}) → {m_count} ≤ St) ∧
    (∀ St (A : XorNFA St), A.CorrectUpTo ({r_half} + {max_d}) → {m_count} ≤ St) ∧
    (∀ St (U : UFA St ({r_half} + {max_d})), U.toNFA.RecognizesUpTo true ({r_half} + {max_d}) → {m_count} ≤ St) ∧
    (∀ St (A : NFA St), A.RecognizesUpTo true ({r_half} + {max_d}) → {m_count} ≤ St * (St + 1)) := by
  have h := even_zero_cleared_bounds umweltL umweltS umwelt_lenL umwelt_injL
    umwelt_evenWhite umwelt_evenS umwelt_bndS umwelt_cleared_inG0
  exact ⟨h.1, h.2.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.1⟩

#print axioms umwelt_cover_closed_sound
#print axioms umwelt_perron_weight_ok
#print axioms umwelt_cover_growth_bound_all_n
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
