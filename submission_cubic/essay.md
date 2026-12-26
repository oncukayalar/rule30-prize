---
Template: ComputationalEssay
Name: Cubic Reversible Factors, Sharpness of Quadratic Left-Closing, and Iterate Degrees for Rule 30
Author: Oncu Kayalar; Antigravity
Date: 2026
Description: Reversible factor closure, an infinite cubic reversible non-iterate factor family (Patt rules on width 3s + 1) proving sharpness of quadratic left-closing rigidity at ANF degree 2, exact ANF degree 3 for two-step Rule 30, and degree >= 5 for three-step Rule 30.
Abstract: We prove reversible factor closure for bi-infinite Rule 30, construct an infinite family of minimal-span cubic reversible non-permutive, non-iterate local factors on widths 3s + 1 for every s >= 1 and lag k >= 1 (showing that degree-2 left-closing rigidity fails at ANF degree 3), verify that the width-5 two-step Rule 30 iterate has exact ANF degree 3, and verify that the width-7 three-step iterate has ANF degree at least 5. These structural theorems concern arbitrary bi-infinite Rule 30 configurations; Rule 30 Prize Problems 1, 2, and 3 remain open.
Keywords: [rule 30, cellular automaton, local factors, reversible cellular automata, algebraic normal form, ANF degree, left-closing, Lean 4, LeanLink]
Sources: ["[Announcing the Rule 30 Prizes](https://writings.stephenwolfram.com/2019/10/announcing-the-rule-30-prizes/)", "[The Rule 30 Prize kit](https://github.com/WolframInstitute/Rule30PrizeKit)"]
Links: ["[Rule 30 Prizes](https://rule30prize.org/)", "[What Is a Computational Essay?](https://writings.stephenwolfram.com/2017/11/what-is-a-computational-essay/)"]
---

*This computational essay presents a **partial structural result** on local Boolean sliding-block factors of bi-infinite Rule 30 (`Ruliology.CellularAutomata.Rule30Realization.evol`). Rule 30 Prize Problems 1, 2, and 3 remain open.*

We establish structural results on local Boolean sliding-block factors of bi-infinite Rule 30 (`Ruliology.CellularAutomata.Rule30Realization.evol`) beyond algebraic normal form (ANF) degree two, proving five main theorems in `Rule30Submission`:

1. **Reversible factor closure** (`Rule30Submission.reversible_is_local_factor`, `Rule30Submission.reversible_comp_local_factor`): every shift-commuting local map $M$ with a shift-commuting local left inverse $M^{-1}$ is a local factor of `evol · k` at every lag $k$ with shift-commuting update of radius $r_M + k + r_{\mathrm{inv}}$, and post-composing any shift-commuting local factor $\pi$ of `evol · k` with $M$ yields another local factor of `evol · k`.
2. **Infinite Patt cubic reversible non-iterate factor family** (`Rule30Submission.patt_involutive_shift`, `Rule30Submission.patt_cubic_non_iterate_factor`): for every spacing $s \ge 1$, lag $k \ge 1$, and offset $q_0 \in \{0,1\}$, the width-$(3s + 1)$ rule $\Phi_{s,q_0}(u) = u_s \oplus (u_0 \wedge \neg u_{2s} \wedge u_{3s}) \oplus q_0$ has minimal span, exact ANF degree $3$ (`HasDegreeAtMost 3` and `¬ HasDegreeAtMostTwo`), is reversible with explicit two-sided local shift-commuting inverse `pattInv s q0` (strictly involutive up to spatial shift $2s$ when $q_0 = 0$), is not left-permutive, admits a shift-commuting local update of radius $5s + k$ at lag $k$, and is not equal to any shifted Rule 30 iterate $x \mapsto (i \mapsto \operatorname{evol}(x, t, i + t) \oplus c)$.
3. **Sharpness of quadratic left-closing rigidity** (`Rule30Submission.quadratic_left_closing_not_cubic`): taking $s = 1$ (width $4$) gives an explicit minimal-span cubic left-closing (injective) local factor of `evol · k` for every $k \ge 1$ that is neither left-permutive nor a shifted iterate, showing that the degree-$2$ rigidity theorems of `Rule30QuadraticFactors` (`quadratic_left_closing_imp_left_permutive` and `quadratic_all_width_all_lag_factor_classification`) fail at ANF degree $3$.
4. **Exact cubic degree of two-step Rule 30** (`Rule30Submission.evol_two_exact_degree_three`): the width-$5$ two-step shifted Rule 30 iterate `evolRule 2 q0` is minimal-span, left-permutive, a local factor of `evol · k` with update radius $k$ for every $k$, and has exact ANF degree $3$ (`HasDegreeAtMost 3` and `¬ HasDegreeAtMostTwo`).
5. **Degree jump at three steps** (`Rule30Submission.evol_three_not_degree_four`): the width-$7$ three-step Rule 30 iterate `evolRule 3 q0` has a nonvanishing $5$th-order discrete derivative on $[2, 3, 4, 5, 6]$, proving `¬ HasDegreeAtMost 4` and `¬ HasDegreeAtMost 3` (consistent with the general $2t - 1$ ANF degree formula of `Rule30AlgebraicDegree` for $t \ge 2$).

Together these results refute both naive degree-$3$ conjectures (that no minimal-span local factor has ANF degree $3$, or that all local factors are shifted Rule 30 iterates) via two independent obstructions: `evol · 2` is itself a left-permutive cubic factor, and reversible cellular automata generate infinite non-permutive, non-iterate cubic factors at every lag. These statements concern arbitrary bi-infinite Rule 30 configurations; Rule 30 Prize Problems 1, 2, and 3 remain open.

## The question

Elementary cellular automaton **Rule 30** acts on bi-infinite Boolean configurations $x : \mathbb{Z} \to \{0,1\}$ by
$$(Ux)_p = x_{p-1} \oplus (x_p \lor x_{p+1}).$$
A unit-stride sliding-block observation $\Pi_\Phi(x)_i = \Phi(x_i, x_{i+1}, \dots, x_{i+w-1})$ of minimal span ($\Phi$ depends genuinely on both endpoints $0$ and $w - 1$) is a **local Boolean factor** of $U^k$ ($k \ge 1$) if there exists a local cellular automaton $G$ of some finite radius $r$ such that
$$\forall x \in \{0,1\}^{\mathbb{Z}}, \qquad \Pi_\Phi(U^k x) = G(\Pi_\Phi(x)).$$

In the Rule 30 Prize kit catalog, `Rule30QuadraticFactors` established a sharp rigidity theorem at algebraic normal form (ANF) degree $\le 2$: every minimal-span quadratic local factor of $U^k$ ($k \ge 1$) is left-closing, left-closing quadratic rules are automatically left-permutive, and the only minimal-span quadratic local factors are the width-$1$ projections $x_i \oplus q_0$ ($t = 0$) and width-$3$ shifted one-step iterates $(Ux)_{i+1} \oplus q_0$ ($t = 1$).

Two natural questions arise immediately at ANF degree $3$:

1. **Does left-closing rigidity persist at degree $3$?** If a minimal-span cubic rule $\Phi$ yields a left-closing sliding-block map (or a local factor of $U^k$), must $\Phi$ be left-permutive, or a shifted Rule 30 iterate?
2. **What is the ANF degree of shifted Rule 30 iterates $U^t$ for $t \ge 2$?** Does $U^2$ have degree $3$ or $4$, and where does the next jump occur?

Both naive expectations fail for two completely independent reasons:

- **Reversible cellular automata:** Every shift-commuting local map $M$ with a shift-commuting local inverse $M^{-1}$ conjugates $U^k$ into the local update $G = M \circ U^k \circ M^{-1}$, automatically making $M$ a local factor of $U^k$ at every lag $k$. Patt's cubic reversible family
  $$\Phi_{s,q_0}(u_0, \dots, u_{3s}) = u_s \oplus (u_0 \land \neg u_{2s} \land u_{3s}) \oplus q_0$$
  on width $3s + 1$ ($s \ge 1$) is minimal-span, exact ANF degree $3$, involutive up to shift $2s$ (for $q_0 = 0$), injective (hence left-closing), not left-permutive, and not equal to any shifted iterate of Rule 30.
- **Exact cubic degree of $U^2$:** The two-step Rule 30 iterate $(U^2 x)_{i+2}$ on width $5$ does not have degree $4$; its $4$th-order derivative vanishes identically, giving exact ANF degree $3$, before jumping directly to degree $5$ at $t = 3$ (and $2t - 1$ for all $t \ge 2$).

## Exploration

We verify both phenomena directly in Wolfram Language using an exact integer Möbius transform over $\mathbb{F}_2$ to compute the ANF of finite Boolean rules.

First, we test Patt's cubic family for spacings $s = 1, 2, 3$ (widths $4, 7, 10$), checking the exact ANF degree ($3$), the exact $7$-bit involution identity $M_s(M_s(x))_i = x_{i+2s}$ over all $2^7 = 128$ inputs, non-left-permutivity, and visualizing the conjugated spacetime diagram $M_1(U^t x)$ alongside Rule 30:

```wl
anfMobius[tab_List, n_Integer] := Module[{a = tab, step = 1, m},
  Do[
    For[m = 0, m < 2^n, m++,
      If[BitAnd[m, step] != 0,
        a[[m + 1]] = BitXor[a[[m + 1]], a[[BitXor[m, step] + 1]]]
      ]
    ];
    step *= 2,
    {n}
  ];
  a
];

anfDegree[tab_List, n_Integer] := Module[{anf = anfMobius[tab, n], nz},
  nz = Select[Range[0, 2^n - 1], anf[[# + 1]] != 0 &];
  If[nz === {}, 0, Max[DigitCount[#, 2, 1] & /@ nz]]
];

pattRule[s_Integer, u_List] := BitXor[u[[s + 1]], BitAnd[u[[1]], 1 - u[[2 s + 1]], u[[3 s + 1]]]];

pattCheck[s_Integer] := Module[{w = 3 s + 1, tab, deg, invOK, lpOK},
  tab = Table[pattRule[s, Table[BitGet[m, j], {j, 0, w - 1}]], {m, 0, 2^w - 1}];
  deg = anfDegree[tab, w];
  invOK = And @@ Table[
    Module[{v = Table[BitGet[m, j], {j, 0, 6}], y},
      y = Table[BitXor[v[[j + 2]], BitAnd[v[[j + 1]], 1 - v[[j + 3]], v[[j + 4]]]], {j, 0, 3}];
      BitXor[y[[2]], BitAnd[y[[1]], 1 - y[[3]], y[[4]]]] == v[[3]]
    ],
    {m, 0, 127}
  ];
  lpOK = And @@ Table[tab[[m + 1]] != tab[[BitXor[m, 1] + 1]], {m, 0, 2^w - 1}];
  {s, w, deg, invOK, lpOK}
];

pattTable = Grid[
  Prepend[
    Table[pattCheck[s], {s, 1, 3}],
    {"Spacing s", "Width 3s + 1", "ANF degree", "M(M(x))_i = x_(i+2s)?", "Left-permutive?"}
  ],
  Frame -> All, Alignment -> Center
];

pattApplyRing[s_Integer, row_List] := Module[{L = Length[row]},
  Table[
    pattRule[s, Table[row[[Mod[i + j - 1, L] + 1]], {j, 0, 3 s}]],
    {i, 1, L}
  ]
];

r30Evolution = CellularAutomaton[30, {{1}, 0}, 60];
pattEvolution = pattApplyRing[1, #] & /@ r30Evolution;
ringInvOK = And @@ Table[
  pattApplyRing[1, pattApplyRing[1, r30Evolution[[t]]]] === RotateLeft[r30Evolution[[t]], 2],
  {t, 1, Length[r30Evolution]}
];

Column[{
  pattTable,
  Row[{"Ring involution M_1(M_1(row)) == RotateLeft[row, 2] on all 61 rows: ", ringInvOK}],
  Row[{
    ArrayPlot[r30Evolution, ColorRules -> {0 -> White, 1 -> GrayLevel[0.15]}, PlotLabel -> "Rule 30 (60 steps)", ImageSize -> 320],
    ArrayPlot[pattEvolution, ColorRules -> {0 -> White, 1 -> GrayLevel[0.15]}, PlotLabel -> "Patt s = 1 cubic factor M_1(U^t x)", ImageSize -> 320]
  }, Spacer[18]]
}, Spacings -> 1]
```

Second, we compute the exact ANF degrees and top-degree monomials of the shifted Rule 30 iterates $U^t$ for $t = 0, 1, 2, 3, 4$ (widths $1, 3, 5, 7, 9$), confirming the sequence $1, 2, 3, 5, 7$ ($2t - 1$ for $t \ge 2$) and the even-degree gap at $d = 4, 6$:

```wl
rule30[a_, b_, c_] := BitXor[a, BitOr[b, c]];
evolRow[bits_List, t_Integer] := Nest[
  Table[rule30[#[[i]], #[[i + 1]], #[[i + 2]]], {i, 1, Length[#] - 2}] &,
  bits, t
][[1]];

iterRows = Table[
  Module[{w = 2 t + 1, tab, anf, nz, deg, topMasks},
    tab = Table[evolRow[Table[BitGet[m, j], {j, 0, w - 1}], t], {m, 0, 2^w - 1}];
    anf = anfMobius[tab, w];
    nz = Select[Range[0, 2^w - 1], anf[[# + 1]] != 0 &];
    deg = Max[DigitCount[#, 2, 1] & /@ nz];
    topMasks = Table[Select[Range[0, w - 1], BitGet[m, #] == 1 &], {m, Select[nz, DigitCount[#, 2, 1] == deg &]}];
    {t, w, deg, Length[topMasks], topMasks}
  ],
  {t, 0, 4}
];

Grid[
  Prepend[iterRows, {"Iterate t", "Width 2t + 1", "Exact ANF degree", "# top monomials", "Top monomials (0-indexed)"}],
  Frame -> All, Alignment -> Center
]
```

## The idea of the proof

The self-contained Lean 4 formalization (`Rule30Submission`) imports only `Rule30PrizeKit`, `Rule30Realization`, and `Rule30LightCone`:

1. **Discrete Boolean derivatives and ANF degree (`HasDegreeAtMost`, `hasDegreeAtMost_two_iff`, `hasDegreeAtMost_mono`).** We define the iterated discrete derivative `iterBoolDeriv w coords Phi` via single-coordinate flips `flipAtFin` and `boolDeriv`, and define `HasDegreeAtMost d w Phi` as vanishing of every `(d + 1)`-order derivative along a duplicate-free coordinate list `DistinctList coords`. Commutativity of `boolDeriv` yields permutation invariance (`iterBoolDeriv_perm`), linearity over `xor`, vanishing whenever any coordinate in `coords` is irrelevant (`iterBoolDeriv_zero_of_indep`), monotonicity in `d`, and exact equivalence between `HasDegreeAtMost 2` and the ordered third-derivative predicate `HasDegreeAtMostTwo`.

2. **Reversible factor closure (`reversible_is_local_factor`, `reversible_comp_local_factor`).** Given any shift-commuting local map `M` (`OriginLocal rM M`) with a shift-commuting local left inverse `Minv` (`OriginLocal rInv Minv`, `∀ x, Minv (M x) = x`), the conjugated map `G y := M (evol (Minv y) k)` is shift-commuting, has `OriginLocal (rM + k + rInv) G`, and satisfies `M (evol x k) = G (M x)` for all `x`. More generally, for any shift-commuting local factor `pi` with update `G` (`OriginLocal rG G`), normalizing `Gsh y i := G (shiftCfg i y) 0` produces a shift-commuting update `G' z := M (Gsh (Minv z))` of radius `rM + rG + rInv` for `M ∘ pi`.

3. **Infinite Patt cubic reversible family (`patt_involutive_shift`, `patt_cubic_non_iterate_factor`, `quadratic_left_closing_not_cubic`).** For `pattRule s q0` on `Fin (3 * s + 1)`, evaluating `PiB (pattRule s false)` twice reduces to a `7`-bit Boolean identity showing `y0 && !y2 && y3 = b && !d && e`, which cancels the nonlinear perturbation identically and leaves `x (i + 2 * s)` (`patt_involutive_shift`). Shifting left by `2 * s` and removing `q0` yields the two-sided local inverse `pattInv s q0` of radius `2 * s`, supplying a radius-`(5 * s + k)` local update at every lag `k` via `reversible_is_local_factor`. Minimal span follows from explicit 1-bit flip witnesses at coordinates `0` and `3 * s`; ANF degree `≤ 3` follows by pigeonhole on 4 distinct coordinates outside `{0, 2s, 3s}`; degree `> 2` is witnessed by `[0, 2s, 3s]` at `fun _ => false`; non-left-permutivity is witnessed by flipping coordinate `0` on `fun _ => false`; and non-equality to any shifted iterate `xor (evol x t (i + t)) c` follows immediately from `Rule30LightCone.evol_flip_leftmost`. Setting `s = 1` (`w = 4`) gives `quadratic_left_closing_not_cubic`.

4. **Exact cubic degree of `evol · 2` and jump at `evol · 3` (`evol_two_exact_degree_three`, `evol_three_not_degree_four`).** Writing `evolRule 2 q0 u = xor (xor (u 0) (rest u)) q0` separates the linear coordinate `0` from `rest` on `{1, 2, 3, 4}`. Any 4-element `DistinctList` either contains `0` (killing both `u 0` and `rest`) or permutes `[1, 2, 3, 4]`, where the 4th derivative of `rest` vanishes across all 16 Boolean assignments, while `[2, 3, 4]` gives third derivative `true`. For `t = 3` (`w = 7`), kernel evaluation of the 5th derivative of `evolRule 3 q0` along `[2, 3, 4, 5, 6]` at `fun _ => false` yields `true`, ruling out both degree 4 and degree 3.

## The formal proof

Load LeanLink and locate the Rule 30 Prize kit:

```wl
Needs["Wolfram`LeanLink`"];
$Rule30PrizeKit = Replace[Environment["RULE30PRIZE_KIT"], $Failed -> FileNameJoin[{Directory[], "Rule30PrizeKit"}]];
DirectoryQ[$Rule30PrizeKit]
```

Import the complete self-contained proof source as `rule30Submission`:

```wl
rule30Submission = LeanImportString[(*Iconize["Lean source"]*)"import Rule30PrizeKit
import Ruliology.CellularAutomata.Rule30Realization
import Ruliology.CellularAutomata.Rule30LightCone

/-!
# Cubic reversible factors, sharpness of quadratic left-closing, and iterate degrees for Rule 30

Partial structural results on sliding-block local Boolean factors of bi-infinite Rule 30
(`Ruliology.CellularAutomata.Rule30Realization.evol`). These theorems concern arbitrary
bi-infinite configurations and make no claim about Rule 30 Prize Problems 1, 2, or 3.

1. Reversible factor closure (`reversible_is_local_factor`, `reversible_comp_local_factor`):
   every shift-commuting local map `M` with a shift-commuting local left inverse `Minv` is a local
   factor of `evol · k` for every lag `k`, and post-composing any shift-commuting local factor `pi`
   with `M` preserves the local factor property.
2. Infinite Patt cubic reversible non-iterate family (`pattRule`, `pattInv`,
   `patt_involutive_shift`, `patt_cubic_non_iterate_factor`, `quadratic_left_closing_not_cubic`):
   for every spacing `s ≥ 1`, lag `k ≥ 1`, and Boolean offset `q0`, the width-`(3 * s + 1)` rule
   `u ↦ xor (xor (u s) (u 0 && !(u (2 * s)) && u (3 * s))) q0` has minimal span, exact algebraic
   normal form (ANF) degree 3 (`HasDegreeAtMost 3` and `¬ HasDegreeAtMostTwo`), is not
   left-permutive, has a two-sided local shift-commuting inverse `pattInv s q0` (involutive up to
   shift `2 * s` when `q0 = false`), is a local factor of `evol · k` with radius `5 * s + k`, and
   is not equal to any shifted Rule 30 iterate `fun x i => xor (evol x t (i + t)) c`. Taking
   `s = 1` (`w = 4`) witnesses that left-closingness plus minimal span fails to force
   left-permutivity or shifted-iterate form at ANF degree 3.
3. Exact cubic degree of `evol · 2` and degree jump at `evol · 3` (`evol_two_exact_degree_three`,
   `evol_three_not_degree_four`): the width-5 two-step Rule 30 iterate `evolRule 2 q0` is
   minimal-span, left-permutive, a local factor at every lag `k`, and has exact ANF degree 3,
   whereas the width-7 three-step iterate `evolRule 3 q0` has ANF degree at least 5
   (`¬ HasDegreeAtMost 4`, hence `¬ HasDegreeAtMost 3`).
-/

namespace Rule30Submission
set_option autoImplicit false

open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30LightCone
  (evol_window evol_const_false evol_flip_leftmost evol_flip_rightmost_iff)

/-! ## Section 1: Sliding-block maps, locality, and ANF degree -/

/-- Spatial shift of a bi-infinite Boolean configuration by integer offset `d`. -/
def shiftCfg (d : Int) (x : Int → Bool) (i : Int) : Bool := x (i + d)

/-- Shift-equivariance of a global map on `Int → Bool`. -/
def ShiftCommutes (G : (Int → Bool) → (Int → Bool)) : Prop :=
  ∀ (d : Int) (x : Int → Bool) (i : Int), G (shiftCfg d x) i = shiftCfg d (G x) i

/-- Radius-`r` locality at the origin. -/
def OriginLocal (r : Nat) (G : (Int → Bool) → (Int → Bool)) : Prop :=
  ∀ x y : Int → Bool, (∀ j : Int, -(r : Int) ≤ j → j ≤ (r : Int) → x j = y j) → G x 0 = G y 0

/-- Unit-stride sliding-block map induced by a width-`w` local Boolean rule `Phi`. -/
def PiB {w : Nat} (Phi : (Fin w → Bool) → Bool) (x : Int → Bool) (i : Int) : Bool :=
  Phi (fun j => x (i + (j.val : Int)))

/-- Minimal span `[0, w - 1]`: `Phi` depends genuinely on both endpoints `0` and `w - 1`. -/
def MinimalSpan {w : Nat} (_hw : 1 ≤ w) (Phi : (Fin w → Bool) → Bool) : Prop :=
  (∃ u1 u2 : Fin w → Bool, (∀ j : Fin w, j.val ≠ 0 → u1 j = u2 j) ∧ Phi u1 ≠ Phi u2) ∧
  (∃ v1 v2 : Fin w → Bool, (∀ j : Fin w, j.val ≠ w - 1 → v1 j = v2 j) ∧ Phi v1 ≠ Phi v2)

/-- Left-permutivity: flipping coordinate `0` unconditionally flips the output. -/
def IsLeftPermutive (w : Nat) (Phi : (Fin w → Bool) → Bool) : Prop :=
  ∃ (hw : 1 ≤ w),
  ∀ v1 v2 : Fin w → Bool,
    (∀ j : Fin w, j.val ≠ 0 → v1 j = v2 j) →
    v1 ⟨0, by omega⟩ ≠ v2 ⟨0, by omega⟩ →
    Phi v1 ≠ Phi v2

/-- Flip coordinate `i` of a width-`w` Boolean vector `u`. -/
def flipAtFin (w : Nat) (i : Fin w) (u : Fin w → Bool) : Fin w → Bool :=
  fun j => if j = i then !(u j) else u j

/-- First-order discrete Boolean derivative of `Phi` in coordinate `i`. -/
def boolDeriv (w : Nat) (i : Fin w) (Phi : (Fin w → Bool) → Bool) (u : Fin w → Bool) : Bool :=
  xor (Phi u) (Phi (flipAtFin w i u))

/-- Duplicate-free predicate on lists. -/
inductive DistinctList {α : Type} : List α → Prop
  | nil : DistinctList []
  | cons {x : α} {xs : List α} : x ∉ xs → DistinctList xs → DistinctList (x :: xs)

/-- Iterated discrete Boolean derivative along a list of coordinates. -/
def iterBoolDeriv (w : Nat) : List (Fin w) → ((Fin w → Bool) → Bool) → (Fin w → Bool) → Bool
  | [], Phi => Phi
  | i :: is, Phi => boolDeriv w i (iterBoolDeriv w is Phi)

/-- A width-`w` Boolean rule `Phi` has ANF degree at most `d` if every `(d + 1)`-order discrete
Boolean derivative along distinct coordinates vanishes identically. -/
def HasDegreeAtMost (d w : Nat) (Phi : (Fin w → Bool) → Bool) : Prop :=
  ∀ (coords : List (Fin w)), DistinctList coords → coords.length = d + 1 →
    ∀ u : Fin w → Bool, iterBoolDeriv w coords Phi u = false

/-- ANF degree at most two via ordered third-order discrete derivatives. -/
def HasDegreeAtMostTwo (w : Nat) (Phi : (Fin w → Bool) → Bool) : Prop :=
  ∀ (i1 i2 i3 : Fin w), i1.val < i2.val → i2.val < i3.val →
    ∀ u : Fin w → Bool,
      boolDeriv w i1 (boolDeriv w i2 (boolDeriv w i3 Phi)) u = false

private theorem flipAtFin_comm (w : Nat) (i1 i2 : Fin w) (u : Fin w → Bool) :
    flipAtFin w i1 (flipAtFin w i2 u) = flipAtFin w i2 (flipAtFin w i1 u) := by
  funext j
  unfold flipAtFin
  by_cases h1 : j = i1
  · subst h1
    by_cases h2 : j = i2
    · subst h2; simp
    · simp [h2]
  · by_cases h2 : j = i2
    · subst h2; simp [h1]
    · simp [h1, h2]

private theorem boolDeriv_comm (w : Nat) (i1 i2 : Fin w) (Phi : (Fin w → Bool) → Bool)
    (u : Fin w → Bool) :
    boolDeriv w i1 (boolDeriv w i2 Phi) u = boolDeriv w i2 (boolDeriv w i1 Phi) u := by
  unfold boolDeriv
  rw [flipAtFin_comm w i2 i1 u]
  cases Phi u <;> cases Phi (flipAtFin w i2 u) <;> cases Phi (flipAtFin w i1 u) <;>
    cases Phi (flipAtFin w i1 (flipAtFin w i2 u)) <;> rfl

private theorem boolDeriv_xor (w : Nat) (i : Fin w) (f g : (Fin w → Bool) → Bool)
    (u : Fin w → Bool) :
    boolDeriv w i (fun v => xor (f v) (g v)) u = xor (boolDeriv w i f u) (boolDeriv w i g u) := by
  unfold boolDeriv
  dsimp only
  cases f u <;> cases g u <;> cases f (flipAtFin w i u) <;> cases g (flipAtFin w i u) <;> rfl

private theorem iterBoolDeriv_xor (w : Nat) (coords : List (Fin w)) (f g : (Fin w → Bool) → Bool)
    (u : Fin w → Bool) :
    iterBoolDeriv w coords (fun v => xor (f v) (g v)) u =
      xor (iterBoolDeriv w coords f u) (iterBoolDeriv w coords g u) := by
  induction coords generalizing u with
  | nil => rfl
  | cons i is ih =>
    change boolDeriv w i (iterBoolDeriv w is (fun v => xor (f v) (g v))) u = _
    have hfun : iterBoolDeriv w is (fun v => xor (f v) (g v)) =
        fun v => xor (iterBoolDeriv w is f v) (iterBoolDeriv w is g v) :=
      funext ih
    rw [hfun, boolDeriv_xor]
    rfl

private theorem iterBoolDeriv_const (w : Nat) (coords : List (Fin w)) (hne : coords ≠ [])
    (c : Bool) (u : Fin w → Bool) :
    iterBoolDeriv w coords (fun _ => c) u = false := by
  induction coords generalizing u with
  | nil => exact False.elim (hne rfl)
  | cons i is ih =>
    cases is with
    | nil =>
      change xor c c = false
      exact Bool.xor_self c
    | cons j js =>
      have hfun : iterBoolDeriv w (j :: js) (fun _ => c) = fun _ => false :=
        funext (ih (by simp))
      change boolDeriv w i (iterBoolDeriv w (j :: js) (fun _ => c)) u = false
      rw [hfun]
      rfl

private theorem iterBoolDeriv_xor_const (w : Nat) (coords : List (Fin w)) (hne : coords ≠ [])
    (f : (Fin w → Bool) → Bool) (c : Bool) (u : Fin w → Bool) :
    iterBoolDeriv w coords (fun v => xor (f v) c) u = iterBoolDeriv w coords f u := by
  rw [iterBoolDeriv_xor, iterBoolDeriv_const w coords hne c u, Bool.xor_false]

private theorem iterBoolDeriv_comm_head (w : Nat) (a b : Fin w) (is : List (Fin w))
    (f : (Fin w → Bool) → Bool) (u : Fin w → Bool) :
    iterBoolDeriv w (a :: b :: is) f u = iterBoolDeriv w (b :: a :: is) f u :=
  boolDeriv_comm w a b (iterBoolDeriv w is f) u

private theorem iterBoolDeriv_zero_of_indep (w : Nat) (coords : List (Fin w))
    (f : (Fin w → Bool) → Bool) (k : Fin w) (hk : k ∈ coords)
    (hind : ∀ v, f (flipAtFin w k v) = f v) (u : Fin w → Bool) :
    iterBoolDeriv w coords f u = false := by
  induction coords generalizing u with
  | nil => cases hk
  | cons i is ih =>
    rcases List.mem_cons.mp hk with rfl | hmem
    · have hinner : ∀ v, iterBoolDeriv w is f (flipAtFin w k v) = iterBoolDeriv w is f v := by
        clear u ih hk
        induction is with
        | nil => exact hind
        | cons j js ihj =>
          intro v
          change xor (iterBoolDeriv w js f (flipAtFin w k v))
                     (iterBoolDeriv w js f (flipAtFin w j (flipAtFin w k v))) =
                 xor (iterBoolDeriv w js f v)
                     (iterBoolDeriv w js f (flipAtFin w j v))
          rw [flipAtFin_comm w j k v, ihj v, ihj (flipAtFin w j v)]
      change xor (iterBoolDeriv w is f u) (iterBoolDeriv w is f (flipAtFin w k u)) = false
      rw [hinner u, Bool.xor_self]
    · change xor (iterBoolDeriv w is f u) (iterBoolDeriv w is f (flipAtFin w i u)) = false
      rw [ih hmem u, ih hmem (flipAtFin w i u)]
      rfl

private theorem iterBoolDeriv_pull (w : Nat) (a : Fin w) :
    ∀ (vs : List (Fin w)), DistinctList vs → a ∈ vs →
      ∃ rest : List (Fin w),
        DistinctList rest ∧ a ∉ rest ∧ rest.length + 1 = vs.length ∧
        (∀ z : Fin w, z ∈ vs ↔ z = a ∨ z ∈ rest) ∧
        (∀ (f : (Fin w → Bool) → Bool) (u : Fin w → Bool),
          iterBoolDeriv w vs f u = iterBoolDeriv w (a :: rest) f u)
  | [], _, hm => nomatch hm
  | x :: xs, .cons hx hxs, hm => by
    rcases List.mem_cons.mp hm with rfl | hmem
    · exact ⟨xs, hxs, hx, rfl, fun z => List.mem_cons, fun _ _ => rfl⟩
    · obtain ⟨r0, hr0d, har0, hlen, hiff, heval⟩ := iterBoolDeriv_pull w a xs hxs hmem
      have hxa : x ≠ a := fun h => hx (h ▸ hmem)
      refine ⟨x :: r0, .cons (fun hxr0 => hx ((hiff x).mpr (Or.inr hxr0))) hr0d,
        fun hax => ?_, by simp [hlen], fun z => ?_, fun f u => ?_⟩
      · rcases List.mem_cons.mp hax with h1 | h2
        · exact hxa h1.symm
        · exact har0 h2
      · simp only [List.mem_cons, hiff]
        constructor
        · rintro (rfl | rfl | hz)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hz)
        · rintro (rfl | rfl | hz)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hz)
      · change boolDeriv w x (iterBoolDeriv w xs f) u = _
        have hfun : iterBoolDeriv w xs f = iterBoolDeriv w (a :: r0) f := funext (heval f)
        rw [hfun]
        exact iterBoolDeriv_comm_head w x a r0 f u

private theorem iterBoolDeriv_perm (w : Nat) : ∀ (v1 v2 : List (Fin w)),
    DistinctList v1 → DistinctList v2 → (∀ z : Fin w, z ∈ v1 ↔ z ∈ v2) →
    ∀ (f : (Fin w → Bool) → Bool) (u : Fin w → Bool),
      iterBoolDeriv w v1 f u = iterBoolDeriv w v2 f u
  | [], [], _, _, _, _, _ => rfl
  | [], b :: _, _, _, hiff, _, _ => nomatch (hiff b).mpr (.head _)
  | a :: vs1, v2, .cons ha1 hvs1, hd2, hiff, f, u => by
    obtain ⟨r2, hr2d, har2, _, hr2iff, hr2ev⟩ :=
      iterBoolDeriv_pull w a v2 hd2 ((hiff a).mp (.head _))
    rw [hr2ev f u]
    have hsub : ∀ z : Fin w, z ∈ vs1 ↔ z ∈ r2 := fun z => ⟨fun hz => by
      rcases (hr2iff z).mp ((hiff z).mp (List.mem_cons_of_mem a hz)) with rfl | hzr
      · exact False.elim (ha1 hz)
      · exact hzr, fun hzr => by
      rcases List.mem_cons.mp ((hiff z).mpr ((hr2iff z).mpr (Or.inr hzr))) with rfl | hzv
      · exact False.elim (har2 hzr)
      · exact hzv⟩
    have hfun : iterBoolDeriv w vs1 f = iterBoolDeriv w r2 f :=
      funext (iterBoolDeriv_perm w vs1 r2 hvs1 hr2d hsub f)
    change boolDeriv w a (iterBoolDeriv w vs1 f) u = boolDeriv w a (iterBoolDeriv w r2 f) u
    rw [hfun]

private theorem pigeonhole_fin_subset (w : Nat) : ∀ (u v : List (Fin w)),
    DistinctList u → DistinctList v → (∀ z : Fin w, z ∈ u → z ∈ v) →
    v.length ≤ u.length → (∀ z : Fin w, z ∈ u ↔ z ∈ v)
  | [], [], _, _, _, _ => fun _ => Iff.rfl
  | [], _ :: _, _, _, _, hlen => by simp at hlen
  | a :: us, v, .cons hau hus, hdv, hsub, hlen => by
    obtain ⟨rv, hrvd, _, hrvlen, hrviff, _⟩ := iterBoolDeriv_pull w a v hdv (hsub a (.head _))
    have hus_rv : ∀ z : Fin w, z ∈ us → z ∈ rv := fun z hz => by
      rcases (hrviff z).mp (hsub z (List.mem_cons_of_mem a hz)) with rfl | hzr
      · exact False.elim (hau hz)
      · exact hzr
    have hiff_rest := pigeonhole_fin_subset w us rv hus hrvd hus_rv (by simp at hlen; omega)
    intro z
    rw [List.mem_cons, hrviff, hiff_rest z]

/-- ANF degree bounds are monotone in the degree `d`. -/
theorem hasDegreeAtMost_mono {d d' w : Nat} {Phi : (Fin w → Bool) → Bool}
    (hle : d ≤ d') (hDeg : HasDegreeAtMost d w Phi) :
    HasDegreeAtMost d' w Phi := by
  have hstep : ∀ k : Nat, HasDegreeAtMost k w Phi → HasDegreeAtMost (k + 1) w Phi := by
    intro k hk coords hd hlen u
    cases coords with
    | nil => simp at hlen
    | cons i is =>
      cases hd with
      | cons _ hdis =>
        have his_len : is.length = k + 1 := by simp at hlen; omega
        change xor (iterBoolDeriv w is Phi u) (iterBoolDeriv w is Phi (flipAtFin w i u)) = false
        rw [hk is hdis his_len u, hk is hdis his_len (flipAtFin w i u)]
        rfl
  obtain ⟨m, rfl⟩ : ∃ m : Nat, d' = d + m := ⟨d' - d, by omega⟩
  clear hle
  induction m with
  | zero => exact hDeg
  | succ m ih => exact hstep (d + m) ih

/-- `HasDegreeAtMost 2` coincides with `HasDegreeAtMostTwo`. -/
theorem hasDegreeAtMost_two_iff (w : Nat) (Phi : (Fin w → Bool) → Bool) :
    HasDegreeAtMost 2 w Phi ↔ HasDegreeAtMostTwo w Phi := by
  constructor
  · intro h i1 i2 i3 h12 h23 u
    have hd : DistinctList [i1, i2, i3] := by
      refine .cons ?_ (.cons ?_ (.cons (by simp) .nil))
      · intro hm
        rcases List.mem_cons.mp hm with h1 | hm2
        · have := congrArg Fin.val h1; omega
        · rcases List.mem_cons.mp hm2 with h2 | hm3
          · have := congrArg Fin.val h2; omega
          · cases hm3
      · intro hm
        rcases List.mem_cons.mp hm with h2 | hm3
        · have := congrArg Fin.val h2; omega
        · cases hm3
    exact h [i1, i2, i3] hd rfl u
  · intro h coords hd hlen u
    rcases coords with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · rcases hd with _ | ⟨ha, hd2⟩
      rcases hd2 with _ | ⟨hb, _⟩
      have hab : a.val ≠ b.val := fun heq => ha (List.mem_cons.mpr (Or.inl (Fin.ext heq)))
      have hac : a.val ≠ c.val := fun heq =>
        ha (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (Fin.ext heq)))))
      have hbc : b.val ≠ c.val := fun heq => hb (List.mem_cons.mpr (Or.inl (Fin.ext heq)))
      have hswap23 : ∀ x y z : Fin w,
          iterBoolDeriv w [x, y, z] Phi u = iterBoolDeriv w [x, z, y] Phi u := by
        intro x y z
        change boolDeriv w x (boolDeriv w y (boolDeriv w z Phi)) u =
               boolDeriv w x (boolDeriv w z (boolDeriv w y Phi)) u
        congr 1; funext v; exact boolDeriv_comm w y z Phi v
      by_cases h1 : a.val < b.val
      · by_cases h2 : b.val < c.val
        · exact h a b c h1 h2 u
        · by_cases h3 : a.val < c.val
          · rw [hswap23 a b c]; exact h a c b h3 (by omega) u
          · rw [hswap23 a b c, iterBoolDeriv_comm_head w a c [b]]
            exact h c a b (by omega) h1 u
      · by_cases h2 : a.val < c.val
        · rw [iterBoolDeriv_comm_head w a b [c]]
          exact h b a c (by omega) h2 u
        · by_cases h3 : b.val < c.val
          · rw [iterBoolDeriv_comm_head w a b [c], hswap23 b a c]
            exact h b c a h3 (by omega) u
          · rw [iterBoolDeriv_comm_head w a b [c], hswap23 b a c, iterBoolDeriv_comm_head w b c [a]]
            exact h c b a (by omega) (by omega) u
    · simp at hlen

/-! ## Section 2: Reversible factor closure -/

private theorem shiftCfg_add (d1 d2 : Int) (x : Int → Bool) :
    shiftCfg d1 (shiftCfg d2 x) = shiftCfg (d1 + d2) x := by
  funext i; unfold shiftCfg; congr 1; omega

private theorem shiftCfg_zero (x : Int → Bool) : shiftCfg 0 x = x := by
  funext i; unfold shiftCfg; simp

private theorem evol_shift_comm (k : Nat) : ShiftCommutes (fun x => evol x k) := by
  intro d x i
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    change rule (evol (shiftCfg d x) k (i - 1))
                (evol (shiftCfg d x) k i)
                (evol (shiftCfg d x) k (i + 1)) =
           rule (evol x k (i + d - 1))
                (evol x k (i + d))
                (evol x k (i + d + 1))
    have h1 := ih (i - 1)
    have h2 := ih i
    have h3 := ih (i + 1)
    dsimp only [shiftCfg] at h1 h2 h3
    rw [h1, h2, h3]
    rw [show i - 1 + d = i + d - 1 by omega, show i + 1 + d = i + d + 1 by omega]

private theorem evol_add_eq (a b : Nat) (x : Int → Bool) :
    evol x (a + b) = evol (evol x a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    funext i
    change rule (evol x (a + b) (i - 1)) (evol x (a + b) i) (evol x (a + b) (i + 1)) =
           rule (evol (evol x a) b (i - 1)) (evol (evol x a) b i) (evol (evol x a) b (i + 1))
    rw [ih]

private theorem evol_originLocal (k : Nat) : OriginLocal k (fun x => evol x k) := by
  intro x y hag
  exact evol_window (fun q h1 h2 => hag q (by omega) (by omega))

private theorem local_at_site {r : Nat} {F : (Int → Bool) → (Int → Bool)}
    (hSC : ShiftCommutes F) (hLoc : OriginLocal r F)
    {x y : Int → Bool} (i : Int)
    (hag : ∀ j : Int, i - (r : Int) ≤ j → j ≤ i + (r : Int) → x j = y j) :
    F x i = F y i := by
  have hx : F x i = F (shiftCfg i x) 0 := by
    have h := hSC i x 0
    unfold shiftCfg at h
    rw [Int.zero_add] at h
    exact h.symm
  have hy : F y i = F (shiftCfg i y) 0 := by
    have h := hSC i y 0
    unfold shiftCfg at h
    rw [Int.zero_add] at h
    exact h.symm
  rw [hx, hy]
  apply hLoc
  intro j hj1 hj2
  unfold shiftCfg
  exact hag (j + i) (by omega) (by omega)

private theorem shiftCommutes_comp {F H : (Int → Bool) → (Int → Bool)}
    (hF : ShiftCommutes F) (hH : ShiftCommutes H) :
    ShiftCommutes (fun x => F (H x)) := by
  intro d x i
  dsimp only
  have hHd : H (shiftCfg d x) = shiftCfg d (H x) := funext (hH d x)
  rw [hHd]
  exact hF d (H x) i

private theorem originLocal_comp {rF rH : Nat} {F H : (Int → Bool) → (Int → Bool)}
    (hLocF : OriginLocal rF F) (hSH : ShiftCommutes H) (hLocH : OriginLocal rH H) :
    OriginLocal (rF + rH) (fun x => F (H x)) := by
  intro x y hag
  apply hLocF
  intro j hj1 hj2
  exact local_at_site hSH hLocH j (fun q hq1 hq2 => hag q (by omega) (by omega))

/-- Reversible factor closure: every shift-commuting local map `M` with a shift-commuting local
left inverse `Minv` is a local factor of `evol · k` for every lag `k`, with shift-commuting update
of radius `rM + k + rInv`. -/
theorem reversible_is_local_factor
    (rM rInv k : Nat)
    (M Minv : (Int → Bool) → (Int → Bool))
    (hSCM : ShiftCommutes M) (hLocM : OriginLocal rM M)
    (hSCInv : ShiftCommutes Minv) (hLocInv : OriginLocal rInv Minv)
    (hLeftInv : ∀ x : Int → Bool, Minv (M x) = x) :
    ∃ G : (Int → Bool) → (Int → Bool),
      ShiftCommutes G ∧ OriginLocal (rM + k + rInv) G ∧
      ∀ x : Int → Bool, M (evol x k) = G (M x) := by
  let G : (Int → Bool) → (Int → Bool) := fun y => M (evol (Minv y) k)
  refine ⟨G, ?_, ?_, ?_⟩
  · exact shiftCommutes_comp hSCM (shiftCommutes_comp (evol_shift_comm k) hSCInv)
  · have hInnerSC : ShiftCommutes (fun y => evol (Minv y) k) :=
      shiftCommutes_comp (evol_shift_comm k) hSCInv
    have hInnerLoc : OriginLocal (k + rInv) (fun y => evol (Minv y) k) :=
      originLocal_comp (evol_originLocal k) hSCInv hLocInv
    have hComp := originLocal_comp hLocM hInnerSC hInnerLoc
    rwa [← Nat.add_assoc] at hComp
  · intro x
    dsimp only [G]
    rw [hLeftInv x]

/-- Composition closure under reversible post-processing: if `pi` is a shift-commuting local factor
of `evol · k` under `OriginLocal rG G`, and `M` has shift-commuting local left inverse `Minv`,
then `fun x => M (pi x)` is a local factor of `evol · k` with update radius `rM + rG + rInv`. -/
theorem reversible_comp_local_factor
    (rM rInv rG k : Nat)
    (M Minv pi G : (Int → Bool) → (Int → Bool))
    (hSCM : ShiftCommutes M) (hLocM : OriginLocal rM M)
    (hSCInv : ShiftCommutes Minv) (hLocInv : OriginLocal rInv Minv)
    (hLeftInv : ∀ y : Int → Bool, Minv (M y) = y)
    (hSCpi : ShiftCommutes pi)
    (hLocG : OriginLocal rG G)
    (hFac : ∀ x : Int → Bool, pi (evol x k) = G (pi x)) :
    ∃ G' : (Int → Bool) → (Int → Bool),
      ShiftCommutes G' ∧ OriginLocal (rM + rG + rInv) G' ∧
      ∀ x : Int → Bool, M (pi (evol x k)) = G' (M (pi x)) := by
  let Gsh : (Int → Bool) → (Int → Bool) := fun y i => G (shiftCfg i y) 0
  have hSCGsh : ShiftCommutes Gsh := by
    intro d y i
    dsimp only [Gsh, shiftCfg]
    rw [shiftCfg_add]
  have hLocGsh : OriginLocal rG Gsh := by
    intro y1 y2 hag
    dsimp only [Gsh]
    rw [shiftCfg_zero, shiftCfg_zero]
    exact hLocG y1 y2 hag
  have hFacSh : ∀ x : Int → Bool, pi (evol x k) = Gsh (pi x) := by
    intro x
    funext i
    dsimp only [Gsh]
    have h1 : shiftCfg i (pi x) = pi (shiftCfg i x) := (funext (hSCpi i x)).symm
    rw [h1, ← congrFun (hFac (shiftCfg i x)) 0]
    have h2 : evol (shiftCfg i x) k = shiftCfg i (evol x k) := funext (evol_shift_comm k i x)
    rw [h2, hSCpi i (evol x k) 0]
    unfold shiftCfg
    rw [Int.zero_add]
  let G' : (Int → Bool) → (Int → Bool) := fun z => M (Gsh (Minv z))
  refine ⟨G', ?_, ?_, ?_⟩
  · exact shiftCommutes_comp hSCM (shiftCommutes_comp hSCGsh hSCInv)
  · have hInnerSC : ShiftCommutes (fun z => Gsh (Minv z)) :=
      shiftCommutes_comp hSCGsh hSCInv
    have hInnerLoc : OriginLocal (rG + rInv) (fun z => Gsh (Minv z)) :=
      originLocal_comp hLocGsh hSCInv hLocInv
    have hComp := originLocal_comp hLocM hInnerSC hInnerLoc
    rwa [← Nat.add_assoc] at hComp
  · intro x
    dsimp only [G']
    rw [hLeftInv (pi x), ← hFacSh x]

/-! ## Section 3: Infinite Patt cubic reversible non-iterate family and degree-2 sharpness -/

/-- Patt cubic reversible rule of spacing `s` on width `3 * s + 1`. -/
def pattRule (s : Nat) (q0 : Bool) (u : Fin (3 * s + 1) → Bool) : Bool :=
  xor (xor (u ⟨s, by omega⟩)
           (u ⟨0, by omega⟩ && !(u ⟨2 * s, by omega⟩) && u ⟨3 * s, by omega⟩)) q0

/-- Explicit two-sided local inverse of `PiB (pattRule s q0)`. -/
def pattInv (s : Nat) (q0 : Bool) (y : Int → Bool) (i : Int) : Bool :=
  PiB (pattRule s false) (fun j => xor (y j) q0) (i - (2 * s : Int))

private theorem patt_seven_bit_identity (a b c d e f h : Bool) :
    let y0 := xor b (a && !c && d)
    let y2 := xor d (c && !e && f)
    let y3 := xor e (d && !f && h)
    (y0 && !y2 && y3) = (b && !d && e) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases h <;> rfl

/-- For `q0 = false`, `PiB (pattRule s false)` is involutive up to spatial shift `2 * s`. -/
theorem patt_involutive_shift (s : Nat) (x : Int → Bool) (i : Int) :
    PiB (pattRule s false) (PiB (pattRule s false) x) i = x (i + (2 * s : Int)) := by
  have hpi : ∀ (z : Int → Bool) (p : Int),
      PiB (pattRule s false) z p =
        xor (z (p + (s : Int))) (z p && !(z (p + (2 * s : Int))) && z (p + (3 * s : Int))) := by
    intro z p
    unfold PiB pattRule
    simp only [Bool.xor_false]
    congr 1
    congr 1
    congr 1
    congr 1
    omega
  rw [hpi, hpi, hpi, hpi, hpi]
  have h1 : i + (s : Int) + (s : Int) = i + (2 * s : Int) := by omega
  have h2 : i + (s : Int) + (2 * s : Int) = i + (3 * s : Int) := by omega
  have h3 : i + (s : Int) + (3 * s : Int) = i + (4 * s : Int) := by omega
  have h4 : i + (2 * s : Int) + (s : Int) = i + (3 * s : Int) := by omega
  have h5 : i + (2 * s : Int) + (2 * s : Int) = i + (4 * s : Int) := by omega
  have h6 : i + (2 * s : Int) + (3 * s : Int) = i + (5 * s : Int) := by omega
  have h7 : i + (3 * s : Int) + (s : Int) = i + (4 * s : Int) := by omega
  have h8 : i + (3 * s : Int) + (2 * s : Int) = i + (5 * s : Int) := by omega
  have h9 : i + (3 * s : Int) + (3 * s : Int) = i + (6 * s : Int) := by omega
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  have hid := patt_seven_bit_identity
    (x i) (x (i + (s : Int))) (x (i + (2 * s : Int)))
    (x (i + (3 * s : Int))) (x (i + (4 * s : Int)))
    (x (i + (5 * s : Int))) (x (i + (6 * s : Int)))
  dsimp only at hid
  rw [hid]
  cases x (i + (2 * s : Int)) <;>
    cases (x (i + (s : Int)) && !(x (i + (3 * s : Int))) && x (i + (4 * s : Int))) <;> rfl

private theorem piB_shiftCommutes {w : Nat} (Phi : (Fin w → Bool) → Bool) :
    ShiftCommutes (PiB Phi) := by
  intro d x i
  unfold PiB shiftCfg
  congr 1; funext j; congr 1; omega

private theorem piB_originLocal {w : Nat} (Phi : (Fin w → Bool) → Bool) :
    OriginLocal (w - 1) (PiB Phi) := by
  intro x y hag
  unfold PiB
  congr 1; funext j
  exact hag (0 + (j.val : Int)) (by omega) (by omega)

private theorem pattInv_shiftCommutes (s : Nat) (q0 : Bool) :
    ShiftCommutes (pattInv s q0) := by
  intro d y i
  unfold pattInv shiftCfg PiB
  congr 1; funext j; dsimp only; congr 1; congr 1; omega

private theorem pattInv_originLocal (s : Nat) (q0 : Bool) :
    OriginLocal (2 * s) (pattInv s q0) := by
  intro y1 y2 hag
  unfold pattInv PiB
  congr 1; funext j
  dsimp only
  have hlt := j.isLt
  rw [hag ((0 - (2 * s : Int)) + (j.val : Int)) (by omega) (by omega)]

private theorem patt_left_inv (s : Nat) (q0 : Bool) (x : Int → Bool) :
    pattInv s q0 (PiB (pattRule s q0) x) = x := by
  funext i
  unfold pattInv
  have hcancel : (fun j : Int => xor (PiB (pattRule s q0) x j) q0) = PiB (pattRule s false) x := by
    funext j
    unfold PiB pattRule
    cases (xor (x (j + ((s : Nat) : Int)))
      (x (j + ((0 : Nat) : Int)) &&
        !(x (j + ((2 * s : Nat) : Int))) &&
        x (j + ((3 * s : Nat) : Int)))) <;>
    cases q0 <;> rfl
  rw [hcancel, patt_involutive_shift s x (i - (2 * s : Int))]
  congr 1; omega

private theorem patt_right_inv (s : Nat) (q0 : Bool) (y : Int → Bool) :
    PiB (pattRule s q0) (pattInv s q0 y) = y := by
  funext i
  have hq : PiB (pattRule s q0) (pattInv s q0 y) i =
      xor (PiB (pattRule s false) (pattInv s q0 y) i) q0 := by
    unfold PiB pattRule
    simp only [Bool.xor_false]
  rw [hq]
  have hsh : pattInv s q0 y = shiftCfg (-(2 * s : Int)) (PiB (pattRule s false) (fun j => xor (y j) q0)) := by
    funext j; unfold pattInv shiftCfg; congr 1
  rw [hsh, piB_shiftCommutes (pattRule s false) (-(2 * s : Int)) _ i]
  unfold shiftCfg
  rw [patt_involutive_shift s (fun j => xor (y j) q0) (i + -(2 * s : Int))]
  rw [show i + -(2 * s : Int) + (2 * s : Int) = i by omega]
  cases y i <;> cases q0 <;> rfl

private theorem patt_minimalSpan (s : Nat) (hs : 1 ≤ s) (q0 : Bool) :
    MinimalSpan (by omega : 1 ≤ 3 * s + 1) (pattRule s q0) := by
  constructor
  · refine ⟨fun j => decide (j.val = 3 * s),
            fun j => decide (j.val = 0 ∨ j.val = 3 * s),
            fun j hj => by simp [hj], ?_⟩
    unfold pattRule
    simp only [show 0 ≠ 3 * s by omega, show s ≠ 3 * s by omega, show 2 * s ≠ 3 * s by omega,
               show s ≠ 0 by omega, show 2 * s ≠ 0 by omega,
               decide_false, decide_true, or_false, or_true, Bool.not_false, Bool.and_true,
               Bool.false_xor]
    cases q0 <;> decide
  · refine ⟨fun j => decide (j.val = 0),
            fun j => decide (j.val = 0 ∨ j.val = 3 * s),
            fun j hj => by
              have hne : j.val ≠ 3 * s := by omega
              simp [hne], ?_⟩
    unfold pattRule
    simp only [show 0 ≠ 3 * s by omega, show s ≠ 3 * s by omega, show 2 * s ≠ 3 * s by omega,
               show s ≠ 0 by omega, show 2 * s ≠ 0 by omega, show 3 * s ≠ 0 by omega,
               decide_false, decide_true, or_false, or_true, Bool.not_false, Bool.and_true,
               Bool.and_false, Bool.false_xor]
    cases q0 <;> decide

private theorem patt_degree_le_three (s : Nat) (q0 : Bool) :
    HasDegreeAtMost 3 (3 * s + 1) (pattRule s q0) := by
  intro coords hd hlen u
  have hne : coords ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  unfold pattRule
  rw [iterBoolDeriv_xor_const (3 * s + 1) coords hne _ q0 u,
      iterBoolDeriv_xor (3 * s + 1) coords]
  have hlin : iterBoolDeriv (3 * s + 1) coords (fun v => v ⟨s, by omega⟩) u = false := by
    rcases coords with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hlen
    · simp at hlen
    · rcases hd with _ | ⟨ha, _⟩
      have hab : a ≠ b := fun h => ha (h ▸ List.mem_cons_self ..)
      have hpick : ∃ k ∈ (a :: b :: rest), k ≠ ⟨s, by omega⟩ := by
        by_cases has : a = ⟨s, by omega⟩
        · exact ⟨b, List.mem_cons_of_mem a (List.mem_cons_self ..), fun hb => hab (has.trans hb.symm)⟩
        · exact ⟨a, List.mem_cons_self .., has⟩
      obtain ⟨k, hkmem, hkne⟩ := hpick
      exact iterBoolDeriv_zero_of_indep (3 * s + 1) (a :: b :: rest) _ k hkmem
        (fun v => by unfold flipAtFin; simp [Ne.symm hkne]) u
  have hcub : iterBoolDeriv (3 * s + 1) coords
      (fun v => v ⟨0, by omega⟩ && !(v ⟨2 * s, by omega⟩) && v ⟨3 * s, by omega⟩) u = false := by
    rcases coords with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · rcases hd with _ | ⟨ha, hd2⟩
      rcases hd2 with _ | ⟨hb, hd3⟩
      rcases hd3 with _ | ⟨hc, _⟩
      have hab : a ≠ b := fun h => ha (by simp [h])
      have hac : a ≠ c := fun h => ha (by simp [h])
      have had : a ≠ d := fun h => ha (by simp [h])
      have hbc : b ≠ c := fun h => hb (by simp [h])
      have hbd : b ≠ d := fun h => hb (by simp [h])
      have hcd : c ≠ d := fun h => hc (by simp [h])
      let p0 : Fin (3 * s + 1) := ⟨0, by omega⟩
      let p2 : Fin (3 * s + 1) := ⟨2 * s, by omega⟩
      let p3 : Fin (3 * s + 1) := ⟨3 * s, by omega⟩
      have hout : ∃ k ∈ [a, b, c, d], k ≠ p0 ∧ k ≠ p2 ∧ k ≠ p3 := by
        apply Classical.byContradiction
        intro hno
        have hin : ∀ x ∈ [a, b, c, d], x = p0 ∨ x = p2 ∨ x = p3 := by
          intro x hx
          apply Classical.byContradiction
          intro hnot
          apply hno
          exact ⟨x, hx, fun h => hnot (Or.inl h), fun h => hnot (Or.inr (Or.inl h)),
                        fun h => hnot (Or.inr (Or.inr h))⟩
        rcases hin a (by simp) with h0 | h0 | h0 <;>
        rcases hin b (by simp) with h1 | h1 | h1 <;>
        rcases hin c (by simp) with h2 | h2 | h2 <;>
        rcases hin d (by simp) with h3 | h3 | h3 <;>
        first | exact hab (h0.trans h1.symm) | exact hac (h0.trans h2.symm) |
                exact had (h0.trans h3.symm) | exact hbc (h1.trans h2.symm) |
                exact hbd (h1.trans h3.symm) | exact hcd (h2.trans h3.symm)
      obtain ⟨k, hk4, hk0, hk2, hk3⟩ := hout
      have hkmem : k ∈ a :: b :: c :: d :: rest := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk4
        rcases hk4 with rfl | rfl | rfl | rfl <;> simp
      exact iterBoolDeriv_zero_of_indep (3 * s + 1) (a :: b :: c :: d :: rest) _ k hkmem
        (fun v => by
          dsimp only [flipAtFin]
          rw [ite_eq_right (Ne.symm hk0), ite_eq_right (Ne.symm hk2), ite_eq_right (Ne.symm hk3)]) u
  rw [hlin, hcub]
  rfl

private theorem patt_not_degree_le_two (s : Nat) (hs : 1 ≤ s) (q0 : Bool) :
    ¬ HasDegreeAtMostTwo (3 * s + 1) (pattRule s q0) := by
  intro hDeg
  let p0 : Fin (3 * s + 1) := ⟨0, by omega⟩
  let ps : Fin (3 * s + 1) := ⟨s, by omega⟩
  let p2 : Fin (3 * s + 1) := ⟨2 * s, by omega⟩
  let p3 : Fin (3 * s + 1) := ⟨3 * s, by omega⟩
  have h0 := hDeg p0 p2 p3 (by dsimp only [p0, p2]; omega) (by dsimp only [p2, p3]; omega) (fun _ => false)
  have hne0s : p0 ≠ ps := fun h => by have := congrArg Fin.val h; dsimp only [p0, ps] at this; omega
  have hne02 : p0 ≠ p2 := fun h => by have := congrArg Fin.val h; dsimp only [p0, p2] at this; omega
  have hne03 : p0 ≠ p3 := fun h => by have := congrArg Fin.val h; dsimp only [p0, p3] at this; omega
  have hne23 : p2 ≠ p3 := fun h => by have := congrArg Fin.val h; dsimp only [p2, p3] at this; omega
  change iterBoolDeriv (3 * s + 1) [p0, p2, p3] (pattRule s q0) (fun _ => false) = false at h0
  unfold pattRule at h0
  rw [iterBoolDeriv_xor_const (3 * s + 1) [p0, p2, p3] (by simp) _ q0,
      iterBoolDeriv_xor (3 * s + 1) [p0, p2, p3]] at h0
  have hlin : iterBoolDeriv (3 * s + 1) [p0, p2, p3] (fun v => v ps) (fun _ => false) = false :=
    iterBoolDeriv_zero_of_indep (3 * s + 1) [p0, p2, p3] _ p0 (List.mem_cons_self ..)
      (fun v => by unfold flipAtFin; simp [Ne.symm hne0s]) (fun _ => false)
  rw [hlin, Bool.false_xor] at h0
  change boolDeriv (3 * s + 1) p0 (boolDeriv (3 * s + 1) p2 (boolDeriv (3 * s + 1) p3
    (fun v => v p0 && !(v p2) && v p3))) (fun _ => false) = false at h0
  unfold boolDeriv flipAtFin at h0
  simp only [hne02, hne03, hne23, Ne.symm hne02, Ne.symm hne03, Ne.symm hne23,
             ↓reduceIte, Bool.not_false, Bool.not_true, Bool.and_false,
             Bool.and_true, Bool.xor_false, Bool.false_xor] at h0
  cases h0

private theorem patt_not_leftPermutive (s : Nat) (hs : 1 ≤ s) (q0 : Bool) :
    ¬ IsLeftPermutive (3 * s + 1) (pattRule s q0) := by
  rintro ⟨_, hLP⟩
  let u1 : Fin (3 * s + 1) → Bool := fun _ => false
  let u2 : Fin (3 * s + 1) → Bool := flipAtFin (3 * s + 1) ⟨0, by omega⟩ u1
  have hne := hLP u1 u2
    (fun j hj => by
      dsimp only [u2, flipAtFin]
      have hne0 : j ≠ ⟨0, by omega⟩ := fun h => hj (congrArg Fin.val h)
      rw [ite_eq_right hne0])
    (by dsimp only [u1, u2, flipAtFin]; simp)
  apply hne
  dsimp only [pattRule, u1, u2, flipAtFin]
  have hnes : (⟨s, by omega⟩ : Fin (3 * s + 1)) ≠ ⟨0, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp only at this; omega
  have hne2 : (⟨2 * s, by omega⟩ : Fin (3 * s + 1)) ≠ ⟨0, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp only at this; omega
  have hne3 : (⟨3 * s, by omega⟩ : Fin (3 * s + 1)) ≠ ⟨0, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp only at this; omega
  rw [ite_eq_right hnes, ite_eq_right hne2, ite_eq_right hne3]
  simp only [Bool.and_false]

private theorem patt_not_shifted_iterate (s : Nat) (hs : 1 ≤ s) (q0 : Bool)
    (t : Nat) (c : Bool) :
    PiB (pattRule s q0) ≠ fun x i => xor (evol x t (i + (t : Int))) c := by
  intro heq
  let x1 : Int → Bool := fun _ => false
  let x2 : Int → Bool := fun j => decide (j = 0)
  have h1 := congrFun (congrFun heq x1) 0
  have h2 := congrFun (congrFun heq x2) 0
  have hp_eq : PiB (pattRule s q0) x1 0 = PiB (pattRule s q0) x2 0 := by
    unfold PiB pattRule x1 x2
    simp only [Int.zero_add,
               show ((s : Nat) : Int) ≠ 0 by omega,
               show ((2 * s : Nat) : Int) ≠ 0 by omega,
               show ((3 * s : Nat) : Int) ≠ 0 by omega,
               decide_false, Bool.and_false]
  rw [h1, h2] at hp_eq
  rw [Int.zero_add] at hp_eq
  have hflip : evol x2 t (t : Int) = !(evol x1 t (t : Int)) :=
    evol_flip_leftmost t (t : Int)
      (fun q hq1 _ => by dsimp only [x1, x2]; simp [show q ≠ 0 by omega])
      (by dsimp only [x1, x2]; rw [show (t : Int) - (t : Int) = 0 by omega]; rfl)
  rw [hflip] at hp_eq
  cases evol x1 t (t : Int) <;> cases c <;> simp at hp_eq

/-- Infinite family of cubic reversible non-iterate local factors of Rule 30: for every spacing
`s ≥ 1`, lag `k ≥ 1`, and Boolean offset `q0`, `pattRule s q0` on width `3 * s + 1` has minimal
span, exact ANF degree 3, is not left-permutive, has two-sided local inverse `pattInv s q0`,
admits a shift-commuting local update of radius `5 * s + k` at lag `k`, and is not equal to any
shifted Rule 30 iterate. -/
theorem patt_cubic_non_iterate_factor (s k : Nat) (hs : 1 ≤ s) (_hk : 1 ≤ k) (q0 : Bool) :
    MinimalSpan (by omega : 1 ≤ 3 * s + 1) (pattRule s q0) ∧
    HasDegreeAtMost 3 (3 * s + 1) (pattRule s q0) ∧
    ¬ HasDegreeAtMostTwo (3 * s + 1) (pattRule s q0) ∧
    ¬ IsLeftPermutive (3 * s + 1) (pattRule s q0) ∧
    (∀ x : Int → Bool, pattInv s q0 (PiB (pattRule s q0) x) = x) ∧
    (∀ y : Int → Bool, PiB (pattRule s q0) (pattInv s q0 y) = y) ∧
    (∃ G : (Int → Bool) → (Int → Bool), ShiftCommutes G ∧ OriginLocal (5 * s + k) G ∧
      ∀ x : Int → Bool, PiB (pattRule s q0) (evol x k) = G (PiB (pattRule s q0) x)) ∧
    (∀ (t : Nat) (c : Bool),
      PiB (pattRule s q0) ≠ fun x i => xor (evol x t (i + (t : Int))) c) := by
  have hRev := reversible_is_local_factor (3 * s) (2 * s) k
    (PiB (pattRule s q0)) (pattInv s q0)
    (piB_shiftCommutes (pattRule s q0))
    (by simpa using piB_originLocal (pattRule s q0))
    (pattInv_shiftCommutes s q0)
    (pattInv_originLocal s q0)
    (patt_left_inv s q0)
  obtain ⟨G, hSCG, hLocG, hFacG⟩ := hRev
  have hRad : 3 * s + k + 2 * s = 5 * s + k := by omega
  rw [hRad] at hLocG
  exact ⟨patt_minimalSpan s hs q0, patt_degree_le_three s q0, patt_not_degree_le_two s hs q0,
         patt_not_leftPermutive s hs q0, patt_left_inv s q0, patt_right_inv s q0,
         ⟨G, hSCG, hLocG, hFacG⟩, patt_not_shifted_iterate s hs q0⟩

/-- Sharpness of degree-2 left-closing rigidity: at ANF degree 3 (`s = 1`, width `w = 4`),
`pattRule 1 false` has minimal span, is left-closing (injective), admits a local update at every
lag `k ≥ 1`, yet is neither left-permutive nor any shifted Rule 30 iterate. -/
theorem quadratic_left_closing_not_cubic :
    ∃ (w : Nat) (hw : 1 ≤ w) (Phi : (Fin w → Bool) → Bool),
      MinimalSpan hw Phi ∧
      HasDegreeAtMost 3 w Phi ∧
      ¬ HasDegreeAtMostTwo w Phi ∧
      (∀ x y : Int → Bool, PiB Phi x = PiB Phi y →
        (∃ b : Int, ∀ i : Int, b ≤ i → x i = y i) → x = y) ∧
      ¬ IsLeftPermutive w Phi ∧
      (∀ k : Nat, 1 ≤ k → ∃ (r : Nat) (G : (Int → Bool) → (Int → Bool)),
        OriginLocal r G ∧ ∀ x : Int → Bool, PiB Phi (evol x k) = G (PiB Phi x)) ∧
      (∀ (t : Nat) (c : Bool), PiB Phi ≠ fun x i => xor (evol x t (i + (t : Int))) c) := by
  refine ⟨4, by omega, pattRule 1 false, patt_minimalSpan 1 (by omega) false,
          patt_degree_le_three 1 false, patt_not_degree_le_two 1 (by omega) false,
          ?_, patt_not_leftPermutive 1 (by omega) false, ?_, patt_not_shifted_iterate 1 (by omega) false⟩
  · intro x y hPi _
    have hx := patt_left_inv 1 false x
    have hy := patt_left_inv 1 false y
    rw [← hx, ← hy, hPi]
  · intro k hk
    obtain ⟨_, _, _, _, _, _, ⟨G, _, hLoc, hFac⟩, _⟩ :=
      patt_cubic_non_iterate_factor 1 k (by omega) hk false
    exact ⟨5 * 1 + k, G, hLoc, hFac⟩

/-! ## Section 4: Exact cubic degree of `evol · 2` and degree jump at `evol · 3` -/

/-- Canonical width-`(2 * t + 1)` local Boolean rule of the shifted `t`-step Rule 30 iterate. -/
def evolRule (t : Nat) (q0 : Bool) (u : Fin (2 * t + 1) → Bool) : Bool :=
  xor (evol (fun i =>
    if h : 0 ≤ i ∧ i < (2 * t + 1 : Int) then u ⟨i.toNat, by omega⟩ else false) t (t : Int)) q0

private def step2 (a b c d e : Bool) : Bool :=
  rule (rule a b c) (rule b c d) (rule c d e)

private def step3 (a b c d e f g : Bool) : Bool :=
  rule (step2 a b c d e) (step2 b c d e f) (step2 c d e f g)

private theorem evolRule_two_eq (q0 : Bool) (u : Fin 5 → Bool) :
    evolRule 2 q0 u =
      xor (u ⟨0, by omega⟩)
          (xor (xor (u ⟨1, by omega⟩ || u ⟨2, by omega⟩)
                    (rule (u ⟨1, by omega⟩) (u ⟨2, by omega⟩) (u ⟨3, by omega⟩) ||
                     rule (u ⟨2, by omega⟩) (u ⟨3, by omega⟩) (u ⟨4, by omega⟩))) q0) := by
  have hev : evolRule 2 q0 u =
      xor (step2 (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) (u ⟨2, by omega⟩)
                 (u ⟨3, by omega⟩) (u ⟨4, by omega⟩)) q0 := rfl
  rw [hev]
  unfold step2 rule
  cases u ⟨0, by omega⟩ <;> cases u ⟨1, by omega⟩ <;> cases u ⟨2, by omega⟩ <;>
    cases u ⟨3, by omega⟩ <;> cases u ⟨4, by omega⟩ <;> cases q0 <;> rfl

private theorem evolRule_three_eq (q0 : Bool) (u : Fin 7 → Bool) :
    evolRule 3 q0 u =
      xor (step3 (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) (u ⟨2, by omega⟩)
                 (u ⟨3, by omega⟩) (u ⟨4, by omega⟩) (u ⟨5, by omega⟩) (u ⟨6, by omega⟩)) q0 := rfl

private theorem evolRule_leftPermutive (t : Nat) (q0 : Bool) :
    IsLeftPermutive (2 * t + 1) (evolRule t q0) := by
  refine ⟨by omega, ?_⟩
  intro v1 v2 htail hdiff0
  unfold evolRule
  let x1 : Int → Bool := fun i =>
    if h : 0 ≤ i ∧ i < (2 * t + 1 : Int) then v1 ⟨i.toNat, by omega⟩ else false
  let x2 : Int → Bool := fun i =>
    if h : 0 ≤ i ∧ i < (2 * t + 1 : Int) then v2 ⟨i.toNat, by omega⟩ else false
  have hflip : evol x2 t (t : Int) = !(evol x1 t (t : Int)) := by
    apply evol_flip_leftmost t (t : Int)
    · intro q hq1 hq2
      dsimp only [x1, x2]
      have hin : 0 ≤ q ∧ q < (2 * t + 1 : Int) := by omega
      rw [dite_eq_left hin, dite_eq_left hin]
      exact (htail ⟨q.toNat, by omega⟩ (by dsimp only; omega)).symm
    · dsimp only [x1, x2]
      have h0 : 0 ≤ (t : Int) - (t : Int) ∧ (t : Int) - (t : Int) < (2 * t + 1 : Int) := by omega
      rw [dite_eq_left h0, dite_eq_left h0]
      have hidx : (⟨((t : Int) - (t : Int)).toNat, by omega⟩ : Fin (2 * t + 1)) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx]
      cases h1 : v1 ⟨0, by omega⟩ <;> cases h2 : v2 ⟨0, by omega⟩ <;> simp_all
  change xor (evol x1 t (t : Int)) q0 ≠ xor (evol x2 t (t : Int)) q0
  rw [hflip]
  cases evol x1 t (t : Int) <;> cases q0 <;> decide

private theorem evolRule_minimalSpan (t : Nat) (q0 : Bool) :
    MinimalSpan (by omega : 1 ≤ 2 * t + 1) (evolRule t q0) := by
  constructor
  · obtain ⟨_, hLP⟩ := evolRule_leftPermutive t q0
    refine ⟨fun _ => false, flipAtFin (2 * t + 1) ⟨0, by omega⟩ (fun _ => false), ?_, ?_⟩
    · intro j hj
      dsimp only [flipAtFin]
      have hne0 : j ≠ ⟨0, by omega⟩ := fun h => hj (congrArg Fin.val h)
      rw [ite_eq_right hne0]
    · exact hLP _ _
        (fun j hj => by
          dsimp only [flipAtFin]
          have hne0 : j ≠ ⟨0, by omega⟩ := fun h => hj (congrArg Fin.val h)
          rw [ite_eq_right hne0])
        (by dsimp only [flipAtFin]; simp)
  · let v1 : Fin (2 * t + 1) → Bool := fun _ => false
    let v2 : Fin (2 * t + 1) → Bool := flipAtFin (2 * t + 1) ⟨2 * t, by omega⟩ v1
    refine ⟨v1, v2, ?_, ?_⟩
    · intro j hj
      dsimp only [v2, flipAtFin]
      have hne : j ≠ ⟨2 * t, by omega⟩ := fun h => hj (by have := congrArg Fin.val h; dsimp only at this; omega)
      rw [ite_eq_right hne]
    · unfold evolRule
      let x1 : Int → Bool := fun i =>
        if h : 0 ≤ i ∧ i < (2 * t + 1 : Int) then v1 ⟨i.toNat, by omega⟩ else false
      let x2 : Int → Bool := fun i =>
        if h : 0 ≤ i ∧ i < (2 * t + 1 : Int) then v2 ⟨i.toNat, by omega⟩ else false
      have hx1 : x1 = fun _ => false := by
        funext i; dsimp only [x1, v1]; split <;> rfl
      have hflip : evol x2 t (t : Int) = !(evol x1 t (t : Int)) := by
        apply (evol_flip_rightmost_iff t (t : Int) ?_ ?_).mpr
        · intro s _
          rw [hx1]
          exact evol_const_false s _
        · intro q hq1 hq2
          dsimp only [x1, x2, v1, v2, flipAtFin]
          have hin : 0 ≤ q ∧ q < (2 * t + 1 : Int) := by omega
          rw [dite_eq_left hin, dite_eq_left hin]
          have hne : (⟨q.toNat, by omega⟩ : Fin (2 * t + 1)) ≠ ⟨2 * t, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega
          simp [hne]
        · dsimp only [x1, x2, v1, v2, flipAtFin]
          have hin : 0 ≤ (t : Int) + (t : Int) ∧ (t : Int) + (t : Int) < (2 * t + 1 : Int) := by omega
          rw [dite_eq_left hin, dite_eq_left hin]
          have hidx : (⟨((t : Int) + (t : Int)).toNat, by omega⟩ : Fin (2 * t + 1)) = ⟨2 * t, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          simp [hidx]
      change xor (evol x1 t (t : Int)) q0 ≠ xor (evol x2 t (t : Int)) q0
      rw [hflip]
      cases evol x1 t (t : Int) <;> cases q0 <;> decide

private theorem piB_evolRule_eq (t : Nat) (q0 : Bool) (x : Int → Bool) (i : Int) :
    PiB (evolRule t q0) x i = xor (evol x t (i + (t : Int))) q0 := by
  unfold PiB evolRule
  congr 1
  have hsh : evol x t (i + (t : Int)) = evol (shiftCfg i x) t (t : Int) := by
    have h := evol_shift_comm t i x (t : Int)
    unfold shiftCfg at h
    rw [show (t : Int) + i = i + (t : Int) by omega] at h
    exact h.symm
  rw [hsh]
  exact evol_window (fun q hq1 hq2 => by
    dsimp only [shiftCfg]
    have hin : 0 ≤ q ∧ q < (2 * t + 1 : Int) := by omega
    rw [dite_eq_left hin]
    congr 1; omega)

private theorem evolRule_is_local_factor (t k : Nat) (q0 : Bool) :
    ∃ G : (Int → Bool) → (Int → Bool), ShiftCommutes G ∧ OriginLocal k G ∧
      ∀ x : Int → Bool, PiB (evolRule t q0) (evol x k) = G (PiB (evolRule t q0) x) := by
  let G : (Int → Bool) → (Int → Bool) := fun z i => xor (evol (fun j => xor (z j) q0) k i) q0
  refine ⟨G, ?_, ?_, ?_⟩
  · intro d z i
    dsimp only [G, shiftCfg]
    congr 1
    have hsc := evol_shift_comm k d (fun j => xor (z j) q0) i
    dsimp only [shiftCfg] at hsc
    exact hsc
  · intro z1 z2 hag
    dsimp only [G]
    congr 1
    exact evol_window (fun q h1 h2 => by rw [hag q (by omega) (by omega)])
  · intro x
    funext i
    rw [piB_evolRule_eq t q0 (evol x k) i]
    dsimp only [G]
    congr 1
    have hcancel : (fun j : Int => xor (PiB (evolRule t q0) x j) q0) =
        shiftCfg (t : Int) (evol x t) := by
      funext j
      rw [piB_evolRule_eq t q0 x j]
      unfold shiftCfg
      cases evol x t (j + (t : Int)) <;> cases q0 <;> rfl
    rw [hcancel]
    have hsc := evol_shift_comm k (t : Int) (evol x t) i
    dsimp only [shiftCfg] at hsc
    rw [hsc, ← evol_add_eq t k x, ← evol_add_eq k t x, Nat.add_comm]

private theorem evol_two_four_deriv_zero (b c d e : Bool) :
    let f : (Fin 5 → Bool) → Bool := fun v =>
      xor (v ⟨1, by omega⟩ || v ⟨2, by omega⟩)
          (rule (v ⟨1, by omega⟩) (v ⟨2, by omega⟩) (v ⟨3, by omega⟩) ||
           rule (v ⟨2, by omega⟩) (v ⟨3, by omega⟩) (v ⟨4, by omega⟩))
    let u0 : Fin 5 → Bool := fun j =>
      if j.val = 1 then b else if j.val = 2 then c else if j.val = 3 then d else if j.val = 4 then e else false
    iterBoolDeriv 5 [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩] f u0 = false := by
  cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- Exact cubic ANF degree of the width-5 two-step Rule 30 iterate `evolRule 2 q0`: it has minimal
span, is left-permutive, has `HasDegreeAtMost 3` and `¬ HasDegreeAtMostTwo`, realizes
`fun x i => xor (evol x 2 (i + 2)) q0`, and is a local factor of `evol · k` with update radius `k`
for every lag `k`. -/
theorem evol_two_exact_degree_three (q0 : Bool) :
    MinimalSpan (by omega : 1 ≤ 5) (evolRule 2 q0) ∧
    IsLeftPermutive 5 (evolRule 2 q0) ∧
    HasDegreeAtMost 3 5 (evolRule 2 q0) ∧
    ¬ HasDegreeAtMostTwo 5 (evolRule 2 q0) ∧
    (∀ (x : Int → Bool) (i : Int), PiB (evolRule 2 q0) x i = xor (evol x 2 (i + 2)) q0) ∧
    (∀ k : Nat, ∃ G : (Int → Bool) → (Int → Bool), ShiftCommutes G ∧ OriginLocal k G ∧
      ∀ x : Int → Bool, PiB (evolRule 2 q0) (evol x k) = G (PiB (evolRule 2 q0) x)) := by
  let rest : (Fin 5 → Bool) → Bool := fun v =>
    xor (v ⟨1, by omega⟩ || v ⟨2, by omega⟩)
        (rule (v ⟨1, by omega⟩) (v ⟨2, by omega⟩) (v ⟨3, by omega⟩) ||
         rule (v ⟨2, by omega⟩) (v ⟨3, by omega⟩) (v ⟨4, by omega⟩))
  have hsplit : evolRule 2 q0 = fun v => xor (xor (v ⟨0, by omega⟩) (rest v)) q0 := by
    funext v
    rw [evolRule_two_eq]
    exact (Bool.xor_assoc _ _ _).symm
  refine ⟨evolRule_minimalSpan 2 q0, evolRule_leftPermutive 2 q0, ?_, ?_,
          piB_evolRule_eq 2 q0, fun k => evolRule_is_local_factor 2 k q0⟩
  · intro coords hd hlen u
    have hne : coords ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    rw [hsplit, iterBoolDeriv_xor_const 5 coords hne _ q0 u, iterBoolDeriv_xor 5 coords]
    have hlin : iterBoolDeriv 5 coords (fun v => v ⟨0, by omega⟩) u = false := by
      rcases coords with _ | ⟨a, _ | ⟨b, xs⟩⟩
      · simp at hlen
      · simp at hlen
      · rcases hd with _ | ⟨ha, _⟩
        have hab : a ≠ b := fun h => ha (h ▸ List.mem_cons_self ..)
        have hpick : ∃ k ∈ (a :: b :: xs), k ≠ ⟨0, by omega⟩ := by
          by_cases ha0 : a = ⟨0, by omega⟩
          · exact ⟨b, List.mem_cons_of_mem a (List.mem_cons_self ..), fun hb => hab (ha0.trans hb.symm)⟩
          · exact ⟨a, List.mem_cons_self .., ha0⟩
        obtain ⟨k, hkmem, hkne⟩ := hpick
        exact iterBoolDeriv_zero_of_indep 5 (a :: b :: xs) _ k hkmem
          (fun v => by dsimp only [flipAtFin]; rw [ite_eq_right (Ne.symm hkne)]) u
    rw [hlin, Bool.false_xor]
    by_cases h0 : (⟨0, by omega⟩ : Fin 5) ∈ coords
    · exact iterBoolDeriv_zero_of_indep 5 coords rest ⟨0, by omega⟩ h0
        (fun v => by
          dsimp only [rest, flipAtFin]
          have h1 : (⟨1, by omega⟩ : Fin 5) ≠ ⟨0, by omega⟩ := by simp
          have h2 : (⟨2, by omega⟩ : Fin 5) ≠ ⟨0, by omega⟩ := by simp
          have h3 : (⟨3, by omega⟩ : Fin 5) ≠ ⟨0, by omega⟩ := by simp
          have h4 : (⟨4, by omega⟩ : Fin 5) ≠ ⟨0, by omega⟩ := by simp
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]) u
    · let tail4 : List (Fin 5) := [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩]
      have hdt4 : DistinctList tail4 :=
        .cons (by simp) (.cons (by simp) (.cons (by simp) (.cons (by simp) .nil)))
      have hsub : ∀ z : Fin 5, z ∈ coords → z ∈ tail4 := by
        intro z hz
        have hz0 : z ≠ ⟨0, by omega⟩ := fun h => h0 (h ▸ hz)
        rcases z with ⟨zv, hzv⟩
        have hzv0 : zv ≠ 0 := fun h => hz0 (Fin.ext h)
        have hcases : zv = 1 ∨ zv = 2 ∨ zv = 3 ∨ zv = 4 := by omega
        rcases hcases with rfl | rfl | rfl | rfl <;> simp [tail4]
      have hiff := pigeonhole_fin_subset 5 coords tail4 hd hdt4 hsub (by simp [tail4, hlen])
      rw [iterBoolDeriv_perm 5 coords tail4 hd hdt4 hiff rest u]
      let u0 : Fin 5 → Bool := fun j =>
        if j.val = 1 then u ⟨1, by omega⟩
        else if j.val = 2 then u ⟨2, by omega⟩
        else if j.val = 3 then u ⟨3, by omega⟩
        else if j.val = 4 then u ⟨4, by omega⟩
        else false
      have hu_eq : ∀ (xs : List (Fin 5)) (v1 v2 : Fin 5 → Bool),
          (∀ j : Fin 5, j.val ≠ 0 → v1 j = v2 j) →
          iterBoolDeriv 5 xs rest v1 = iterBoolDeriv 5 xs rest v2 := by
        intro xs
        induction xs with
        | nil =>
          intro v1 v2 hv
          dsimp only [iterBoolDeriv, rest]
          rw [hv ⟨1, by omega⟩ (by simp), hv ⟨2, by omega⟩ (by simp),
              hv ⟨3, by omega⟩ (by simp), hv ⟨4, by omega⟩ (by simp)]
        | cons a as ihas =>
          intro v1 v2 hv
          change xor (iterBoolDeriv 5 as rest v1) (iterBoolDeriv 5 as rest (flipAtFin 5 a v1)) =
                 xor (iterBoolDeriv 5 as rest v2) (iterBoolDeriv 5 as rest (flipAtFin 5 a v2))
          rw [ihas v1 v2 hv, ihas (flipAtFin 5 a v1) (flipAtFin 5 a v2) (fun j hj => by
            unfold flipAtFin
            by_cases hja : j = a
            · subst hja; simp [hv j hj]
            · simp [hja, hv j hj])]
      rw [hu_eq tail4 u u0 (fun j hj => by
        rcases j with ⟨jv, hjv⟩
        dsimp only at hj
        dsimp only [u0]
        have : jv = 1 ∨ jv = 2 ∨ jv = 3 ∨ jv = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> rfl)]
      exact evol_two_four_deriv_zero (u ⟨1, by omega⟩) (u ⟨2, by omega⟩) (u ⟨3, by omega⟩) (u ⟨4, by omega⟩)
  · intro hDeg
    have h0 := hDeg ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩ (by decide) (by decide) (fun _ => false)
    change iterBoolDeriv 5 [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩] (evolRule 2 q0) (fun _ => false) = false at h0
    rw [hsplit, iterBoolDeriv_xor_const 5 _ (by simp) _ q0, iterBoolDeriv_xor 5] at h0
    have hlin : iterBoolDeriv 5 [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩]
        (fun v => v ⟨0, by omega⟩) (fun _ => false) = false :=
      iterBoolDeriv_zero_of_indep 5 _ _ ⟨2, by omega⟩ (List.mem_cons_self ..)
        (fun v => by dsimp only [flipAtFin]; rw [ite_eq_right (by decide)]) (fun _ => false)
    rw [hlin, Bool.false_xor] at h0
    have htrue : iterBoolDeriv 5 [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩] rest (fun _ => false) = true := by
      decide
    rw [htrue] at h0
    cases h0

/-- The width-7 three-step Rule 30 iterate `evolRule 3 q0` has ANF degree at least 5: its
5th-order discrete derivative along `[2, 3, 4, 5, 6]` does not vanish, ruling out both degree 4
and degree 3. -/
theorem evol_three_not_degree_four (q0 : Bool) :
    ¬ HasDegreeAtMost 4 7 (evolRule 3 q0) ∧ ¬ HasDegreeAtMost 3 7 (evolRule 3 q0) := by
  have hnot4 : ¬ HasDegreeAtMost 4 7 (evolRule 3 q0) := by
    intro hDeg
    let cs : List (Fin 7) := [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩]
    have hd : DistinctList cs :=
      .cons (by decide) (.cons (by decide) (.cons (by decide) (.cons (by decide) (.cons (by decide) .nil))))
    have hzero := hDeg cs hd rfl (fun _ => false)
    have hfun : evolRule 3 q0 = fun u =>
        xor (step3 (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) (u ⟨2, by omega⟩)
                   (u ⟨3, by omega⟩) (u ⟨4, by omega⟩) (u ⟨5, by omega⟩) (u ⟨6, by omega⟩)) q0 :=
      funext (evolRule_three_eq q0)
    rw [hfun, iterBoolDeriv_xor_const 7 cs (by simp [cs]) _ q0] at hzero
    have htrue : iterBoolDeriv 7 cs (fun u =>
        step3 (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) (u ⟨2, by omega⟩)
              (u ⟨3, by omega⟩) (u ⟨4, by omega⟩) (u ⟨5, by omega⟩) (u ⟨6, by omega⟩))
        (fun _ => false) = true := by
      decide
    rw [htrue] at hzero
    cases hzero
  exact ⟨hnot4, fun h3 => hnot4 (hasDegreeAtMost_mono (by omega : 3 ≤ 4) h3)⟩

end Rule30Submission
", "ProjectDir" -> $Rule30PrizeKit]
```

## The formal checks

Print Lean's own statement (`TypeForm`) for each of the headline theorems:

```wl
headlines = {
  "Rule30Submission.reversible_is_local_factor",
  "Rule30Submission.reversible_comp_local_factor",
  "Rule30Submission.patt_involutive_shift",
  "Rule30Submission.patt_cubic_non_iterate_factor",
  "Rule30Submission.quadratic_left_closing_not_cubic",
  "Rule30Submission.evol_two_exact_degree_three",
  "Rule30Submission.evol_three_not_degree_four"
};
Table[name -> rule30Submission[name]["TypeForm"], {name, headlines}] // Column
```

Inspect the supporting ANF degree theorems (`hasDegreeAtMost_mono` and `hasDegreeAtMost_two_iff`):

```wl
companions = {
  "Rule30Submission.hasDegreeAtMost_mono",
  "Rule30Submission.hasDegreeAtMost_two_iff"
};
Table[name -> rule30Submission[name]["TypeForm"], {name, companions}] // Column
```

Check the axioms used by every headline theorem:

```wl
Table[name -> rule30Submission[name]["Axioms"], {name, headlines}] // Column
```

Replay every declaration of the module through the Lean kernel:

```wl
rule30Submission["Rule30Submission.patt_cubic_non_iterate_factor"]["KernelCheck"]
```

Inspect the dependency call graphs of two headline theorems:

```wl
Row[{
  rule30Submission["Rule30Submission.patt_cubic_non_iterate_factor"]["CallGraph", "Depth" -> 2],
  rule30Submission["Rule30Submission.evol_two_exact_degree_three"]["CallGraph", "Depth" -> 2]
}, Spacer[20]]
```

## What is not proved

- **Rule 30 Prize Problems 1, 2, and 3 remain open:** All theorems here concern arbitrary bi-infinite Rule 30 configurations and make no claim about single-seed aperiodicity (`Problem1`), asymptotic center-column density (`Problem2`), or computational complexity (`Problem3`).
- **Complete classification of non-permutive cubic factors remains open:** While `patt_cubic_non_iterate_factor` exhibits an infinite family of reversible cubic non-iterate factors (and `evol_two_exact_degree_three` exhibits the left-permutive cubic iterate `evol · 2`), classifying all minimal-span cubic local factors across all widths and lags — and determining whether every local factor of Rule 30 factors as a reversible cellular automaton composed with a shifted iterate — remains open.
- **All-degree left-permutive classification and even-degree gap (`d ≥ 4`):** Because the portal kit snapshot (`5fb5915`) precedes the later catalog modules `Rule30PermutiveFactors` and `Rule30AlgebraicDegree`, this self-contained submission proves exact degree 3 for `evol · 2` and degree `≥ 5` for `evol · 3` directly. On the full catalog, combining `Rule30PermutiveFactors.permutive_all_lag_classification` with `Rule30AlgebraicDegree.rule30_exact_anf_degree_all_n` extends this to a complete classification of minimal-span left-permutive cubic local factors (`t ≤ 2`) and proves that no minimal-span left-permutive local factor has exact even ANF degree `d ≥ 4`.

## References

[1] S. Wolfram, [*Announcing the Rule 30 Prizes*](https://writings.stephenwolfram.com/2019/10/announcing-the-rule-30-prizes/), Wolfram Writings, 2019.

[2] Y. N. Patt, *Injections of neighborhood size three and four on the set of configurations from the infinite one-dimensional tessellation automata of two-state cells*, Technical Report, Army Electronics Command, 1971.

[3] G. A. Hedlund, *Endomorphisms and automorphisms of the shift dynamical system*, Mathematical Systems Theory 3 (1969) 320-375.

[4] Wolfram Institute, [*Rule30PrizeKit*](https://github.com/WolframInstitute/Rule30PrizeKit), commit `5fb591588cfa869bfdc47946799b5ddd70a903d1`, 2026.
