#!/usr/bin/env python3
"""Build submission_cubic/essay.md from the
verified Rule30CubicFactorsSubmission.lean source and abstract.md.
"""

import argparse
from pathlib import Path


def main():
    root = Path(__file__).resolve().parents[1]
    parser = argparse.ArgumentParser(description="Build submission_cubic/essay.md")
    parser.add_argument(
        "--lean-src",
        type=Path,
        default=root / "explorations" / "Rule30CubicFactorsSubmission.lean",
        help="Path to the Rule30Submission Lean source file",
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=root / "submission_cubic" / "essay.md",
        help="Output essay.md path",
    )
    args = parser.parse_args()

    lean_src = args.lean_src.read_text(encoding="utf-8")
    abstract_md = (root / "submission_cubic" / "abstract.md").read_text(encoding="utf-8").strip()

    assert lean_src.count('"') == 0, f"Unexpected double quote in {args.lean_src}"
    assert lean_src.count("\\") == 0, f"Unexpected backslash in {args.lean_src}"
    assert "sorry" not in lean_src, f"Unexpected sorry in {args.lean_src}"
    assert "native_decide" not in lean_src, f"Unexpected native_decide in {args.lean_src}"

    essay = f'''---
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

{abstract_md}

## The question

Elementary cellular automaton **Rule 30** acts on bi-infinite Boolean configurations $x : \\mathbb{{Z}} \\to \\{{0,1\\}}$ by
$$(Ux)_p = x_{{p-1}} \\oplus (x_p \\lor x_{{p+1}}).$$
A unit-stride sliding-block observation $\\Pi_\\Phi(x)_i = \\Phi(x_i, x_{{i+1}}, \\dots, x_{{i+w-1}})$ of minimal span ($\\Phi$ depends genuinely on both endpoints $0$ and $w - 1$) is a **local Boolean factor** of $U^k$ ($k \\ge 1$) if there exists a local cellular automaton $G$ of some finite radius $r$ such that
$$\\forall x \\in \\{{0,1\\}}^{{\\mathbb{{Z}}}}, \\qquad \\Pi_\\Phi(U^k x) = G(\\Pi_\\Phi(x)).$$

In the Rule 30 Prize kit catalog, `Rule30QuadraticFactors` established a sharp rigidity theorem at algebraic normal form (ANF) degree $\\le 2$: every minimal-span quadratic local factor of $U^k$ ($k \\ge 1$) is left-closing, left-closing quadratic rules are automatically left-permutive, and the only minimal-span quadratic local factors are the width-$1$ projections $x_i \\oplus q_0$ ($t = 0$) and width-$3$ shifted one-step iterates $(Ux)_{{i+1}} \\oplus q_0$ ($t = 1$).

Two natural questions arise immediately at ANF degree $3$:

1. **Does left-closing rigidity persist at degree $3$?** If a minimal-span cubic rule $\\Phi$ yields a left-closing sliding-block map (or a local factor of $U^k$), must $\\Phi$ be left-permutive, or a shifted Rule 30 iterate?
2. **What is the ANF degree of shifted Rule 30 iterates $U^t$ for $t \\ge 2$?** Does $U^2$ have degree $3$ or $4$, and where does the next jump occur?

Both naive expectations fail for two completely independent reasons:

- **Reversible cellular automata:** Every shift-commuting local map $M$ with a shift-commuting local inverse $M^{{-1}}$ conjugates $U^k$ into the local update $G = M \\circ U^k \\circ M^{{-1}}$, automatically making $M$ a local factor of $U^k$ at every lag $k$. Patt's cubic reversible family
  $$\\Phi_{{s,q_0}}(u_0, \\dots, u_{{3s}}) = u_s \\oplus (u_0 \\land \\neg u_{{2s}} \\land u_{{3s}}) \\oplus q_0$$
  on width $3s + 1$ ($s \\ge 1$) is minimal-span, exact ANF degree $3$, involutive up to shift $2s$ (for $q_0 = 0$), injective (hence left-closing), not left-permutive, and not equal to any shifted iterate of Rule 30.
- **Exact cubic degree of $U^2$:** The two-step Rule 30 iterate $(U^2 x)_{{i+2}}$ on width $5$ does not have degree $4$; its $4$th-order derivative vanishes identically, giving exact ANF degree $3$, before jumping directly to degree $5$ at $t = 3$ (and $2t - 1$ for all $t \\ge 2$).

## Exploration

We verify both phenomena directly in Wolfram Language using an exact integer Möbius transform over $\\mathbb{{F}}_2$ to compute the ANF of finite Boolean rules.

First, we test Patt's cubic family for spacings $s = 1, 2, 3$ (widths $4, 7, 10$), checking the exact ANF degree ($3$), the exact $7$-bit involution identity $M_s(M_s(x))_i = x_{{i+2s}}$ over all $2^7 = 128$ inputs, non-left-permutivity, and visualizing the conjugated spacetime diagram $M_1(U^t x)$ alongside Rule 30:

```wl
anfMobius[tab_List, n_Integer] := Module[{{a = tab, step = 1, m}},
  Do[
    For[m = 0, m < 2^n, m++,
      If[BitAnd[m, step] != 0,
        a[[m + 1]] = BitXor[a[[m + 1]], a[[BitXor[m, step] + 1]]]
      ]
    ];
    step *= 2,
    {{n}}
  ];
  a
];

anfDegree[tab_List, n_Integer] := Module[{{anf = anfMobius[tab, n], nz}},
  nz = Select[Range[0, 2^n - 1], anf[[# + 1]] != 0 &];
  If[nz === {{}}, 0, Max[DigitCount[#, 2, 1] & /@ nz]]
];

pattRule[s_Integer, u_List] := BitXor[u[[s + 1]], BitAnd[u[[1]], 1 - u[[2 s + 1]], u[[3 s + 1]]]];

pattCheck[s_Integer] := Module[{{w = 3 s + 1, tab, deg, invOK, lpOK}},
  tab = Table[pattRule[s, Table[BitGet[m, j], {{j, 0, w - 1}}]], {{m, 0, 2^w - 1}}];
  deg = anfDegree[tab, w];
  invOK = And @@ Table[
    Module[{{v = Table[BitGet[m, j], {{j, 0, 6}}], y}},
      y = Table[BitXor[v[[j + 2]], BitAnd[v[[j + 1]], 1 - v[[j + 3]], v[[j + 4]]]], {{j, 0, 3}}];
      BitXor[y[[2]], BitAnd[y[[1]], 1 - y[[3]], y[[4]]]] == v[[3]]
    ],
    {{m, 0, 127}}
  ];
  lpOK = And @@ Table[tab[[m + 1]] != tab[[BitXor[m, 1] + 1]], {{m, 0, 2^w - 1}}];
  {{s, w, deg, invOK, lpOK}}
];

pattTable = Grid[
  Prepend[
    Table[pattCheck[s], {{s, 1, 3}}],
    {{"Spacing s", "Width 3s + 1", "ANF degree", "M(M(x))_i = x_(i+2s)?", "Left-permutive?"}}
  ],
  Frame -> All, Alignment -> Center
];

pattApplyRing[s_Integer, row_List] := Module[{{L = Length[row]}},
  Table[
    pattRule[s, Table[row[[Mod[i + j - 1, L] + 1]], {{j, 0, 3 s}}]],
    {{i, 1, L}}
  ]
];

r30Evolution = CellularAutomaton[30, {{{{1}}, 0}}, 60];
pattEvolution = pattApplyRing[1, #] & /@ r30Evolution;
ringInvOK = And @@ Table[
  pattApplyRing[1, pattApplyRing[1, r30Evolution[[t]]]] === RotateLeft[r30Evolution[[t]], 2],
  {{t, 1, Length[r30Evolution]}}
];

Column[{{
  pattTable,
  Row[{{"Ring involution M_1(M_1(row)) == RotateLeft[row, 2] on all 61 rows: ", ringInvOK}}],
  Row[{{
    ArrayPlot[r30Evolution, ColorRules -> {{0 -> White, 1 -> GrayLevel[0.15]}}, PlotLabel -> "Rule 30 (60 steps)", ImageSize -> 320],
    ArrayPlot[pattEvolution, ColorRules -> {{0 -> White, 1 -> GrayLevel[0.15]}}, PlotLabel -> "Patt s = 1 cubic factor M_1(U^t x)", ImageSize -> 320]
  }}, Spacer[18]]
}}, Spacings -> 1]
```

Second, we compute the exact ANF degrees and top-degree monomials of the shifted Rule 30 iterates $U^t$ for $t = 0, 1, 2, 3, 4$ (widths $1, 3, 5, 7, 9$), confirming the sequence $1, 2, 3, 5, 7$ ($2t - 1$ for $t \\ge 2$) and the even-degree gap at $d = 4, 6$:

```wl
rule30[a_, b_, c_] := BitXor[a, BitOr[b, c]];
evolRow[bits_List, t_Integer] := Nest[
  Table[rule30[#[[i]], #[[i + 1]], #[[i + 2]]], {{i, 1, Length[#] - 2}}] &,
  bits, t
][[1]];

iterRows = Table[
  Module[{{w = 2 t + 1, tab, anf, nz, deg, topMasks}},
    tab = Table[evolRow[Table[BitGet[m, j], {{j, 0, w - 1}}], t], {{m, 0, 2^w - 1}}];
    anf = anfMobius[tab, w];
    nz = Select[Range[0, 2^w - 1], anf[[# + 1]] != 0 &];
    deg = Max[DigitCount[#, 2, 1] & /@ nz];
    topMasks = Table[Select[Range[0, w - 1], BitGet[m, #] == 1 &], {{m, Select[nz, DigitCount[#, 2, 1] == deg &]}}];
    {{t, w, deg, Length[topMasks], topMasks}}
  ],
  {{t, 0, 4}}
];

Grid[
  Prepend[iterRows, {{"Iterate t", "Width 2t + 1", "Exact ANF degree", "# top monomials", "Top monomials (0-indexed)"}}],
  Frame -> All, Alignment -> Center
]
```

## The idea of the proof

The self-contained Lean 4 formalization (`Rule30Submission`) imports only `Rule30PrizeKit`, `Rule30Realization`, and `Rule30LightCone`:

1. **Discrete Boolean derivatives and ANF degree (`HasDegreeAtMost`, `hasDegreeAtMost_two_iff`, `hasDegreeAtMost_mono`).** We define the iterated discrete derivative `iterBoolDeriv w coords Phi` via single-coordinate flips `flipAtFin` and `boolDeriv`, and define `HasDegreeAtMost d w Phi` as vanishing of every `(d + 1)`-order derivative along a duplicate-free coordinate list `DistinctList coords`. Commutativity of `boolDeriv` yields permutation invariance (`iterBoolDeriv_perm`), linearity over `xor`, vanishing whenever any coordinate in `coords` is irrelevant (`iterBoolDeriv_zero_of_indep`), monotonicity in `d`, and exact equivalence between `HasDegreeAtMost 2` and the ordered third-derivative predicate `HasDegreeAtMostTwo`.

2. **Reversible factor closure (`reversible_is_local_factor`, `reversible_comp_local_factor`).** Given any shift-commuting local map `M` (`OriginLocal rM M`) with a shift-commuting local left inverse `Minv` (`OriginLocal rInv Minv`, `∀ x, Minv (M x) = x`), the conjugated map `G y := M (evol (Minv y) k)` is shift-commuting, has `OriginLocal (rM + k + rInv) G`, and satisfies `M (evol x k) = G (M x)` for all `x`. More generally, for any shift-commuting local factor `pi` with update `G` (`OriginLocal rG G`), normalizing `Gsh y i := G (shiftCfg i y) 0` produces a shift-commuting update `G' z := M (Gsh (Minv z))` of radius `rM + rG + rInv` for `M ∘ pi`.

3. **Infinite Patt cubic reversible family (`patt_involutive_shift`, `patt_cubic_non_iterate_factor`, `quadratic_left_closing_not_cubic`).** For `pattRule s q0` on `Fin (3 * s + 1)`, evaluating `PiB (pattRule s false)` twice reduces to a `7`-bit Boolean identity showing `y0 && !y2 && y3 = b && !d && e`, which cancels the nonlinear perturbation identically and leaves `x (i + 2 * s)` (`patt_involutive_shift`). Shifting left by `2 * s` and removing `q0` yields the two-sided local inverse `pattInv s q0` of radius `2 * s`, supplying a radius-`(5 * s + k)` local update at every lag `k` via `reversible_is_local_factor`. Minimal span follows from explicit 1-bit flip witnesses at coordinates `0` and `3 * s`; ANF degree `≤ 3` follows by pigeonhole on 4 distinct coordinates outside `{{0, 2s, 3s}}`; degree `> 2` is witnessed by `[0, 2s, 3s]` at `fun _ => false`; non-left-permutivity is witnessed by flipping coordinate `0` on `fun _ => false`; and non-equality to any shifted iterate `xor (evol x t (i + t)) c` follows immediately from `Rule30LightCone.evol_flip_leftmost`. Setting `s = 1` (`w = 4`) gives `quadratic_left_closing_not_cubic`.

4. **Exact cubic degree of `evol · 2` and jump at `evol · 3` (`evol_two_exact_degree_three`, `evol_three_not_degree_four`).** Writing `evolRule 2 q0 u = xor (xor (u 0) (rest u)) q0` separates the linear coordinate `0` from `rest` on `{{1, 2, 3, 4}}`. Any 4-element `DistinctList` either contains `0` (killing both `u 0` and `rest`) or permutes `[1, 2, 3, 4]`, where the 4th derivative of `rest` vanishes across all 16 Boolean assignments, while `[2, 3, 4]` gives third derivative `true`. For `t = 3` (`w = 7`), kernel evaluation of the 5th derivative of `evolRule 3 q0` along `[2, 3, 4, 5, 6]` at `fun _ => false` yields `true`, ruling out both degree 4 and degree 3.

## The formal proof

Load LeanLink and locate the Rule 30 Prize kit:

```wl
Needs["Wolfram`LeanLink`"];
$Rule30PrizeKit = Replace[Environment["RULE30PRIZE_KIT"], $Failed -> FileNameJoin[{{Directory[], "Rule30PrizeKit"}}]];
DirectoryQ[$Rule30PrizeKit]
```

Import the complete self-contained proof source as `rule30Submission`:

```wl
rule30Submission = LeanImportString[(*Iconize["Lean source"]*)"{lean_src}", "ProjectDir" -> $Rule30PrizeKit]
```

## The formal checks

Print Lean's own statement (`TypeForm`) for each of the headline theorems:

```wl
headlines = {{
  "Rule30Submission.reversible_is_local_factor",
  "Rule30Submission.reversible_comp_local_factor",
  "Rule30Submission.patt_involutive_shift",
  "Rule30Submission.patt_cubic_non_iterate_factor",
  "Rule30Submission.quadratic_left_closing_not_cubic",
  "Rule30Submission.evol_two_exact_degree_three",
  "Rule30Submission.evol_three_not_degree_four"
}};
Table[name -> rule30Submission[name]["TypeForm"], {{name, headlines}}] // Column
```

Inspect the supporting ANF degree theorems (`hasDegreeAtMost_mono` and `hasDegreeAtMost_two_iff`):

```wl
companions = {{
  "Rule30Submission.hasDegreeAtMost_mono",
  "Rule30Submission.hasDegreeAtMost_two_iff"
}};
Table[name -> rule30Submission[name]["TypeForm"], {{name, companions}}] // Column
```

Check the axioms used by every headline theorem:

```wl
Table[name -> rule30Submission[name]["Axioms"], {{name, headlines}}] // Column
```

Replay every declaration of the module through the Lean kernel:

```wl
rule30Submission["Rule30Submission.patt_cubic_non_iterate_factor"]["KernelCheck"]
```

Inspect the dependency call graphs of two headline theorems:

```wl
Row[{{
  rule30Submission["Rule30Submission.patt_cubic_non_iterate_factor"]["CallGraph", "Depth" -> 2],
  rule30Submission["Rule30Submission.evol_two_exact_degree_three"]["CallGraph", "Depth" -> 2]
}}, Spacer[20]]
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
'''

    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(essay, encoding="utf-8")
    print(f"Wrote {args.out} ({len(essay.splitlines())} lines, {len(essay)} bytes)")


if __name__ == "__main__":
    main()
