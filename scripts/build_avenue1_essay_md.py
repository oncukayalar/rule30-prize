#!/usr/bin/env python3
"""Build submission_walsh/essay.md from the
verified Rule30Submission.lean source and avenue1_certificates.json.
"""

import json
from pathlib import Path


def wl_list(xs):
    return "{" + ", ".join(str(x) for x in xs) + "}"


def main():
    root = Path(__file__).resolve().parents[1]
    certs = json.loads((root / "docs" / "avenue1_certificates.json").read_text(encoding="utf-8"))
    lean_src = (root / "Rule30PrizeKit" / "Rule30Submission.lean").read_text(encoding="utf-8")
    abstract_md = (root / "submission_walsh" / "abstract.md").read_text(encoding="utf-8").strip()

    assert lean_src.count('"') == 0, "Unexpected double quote in Rule30Submission.lean"
    assert lean_src.count("\\") == 0, "Unexpected backslash in Rule30Submission.lean"
    assert "sorry" not in lean_src, "Unexpected sorry in Rule30Submission.lean"
    assert "native_decide" not in lean_src, "Unexpected native_decide in Rule30Submission.lean"

    psi4 = certs["chosen_d4"]["psi"]
    psi5 = certs["chosen_d5"]["psi"]
    assert len(psi4) == 128
    assert len(psi5) == 512

    psi4_wl = wl_list(psi4)
    psi5_wl = wl_list(psi5)

    essay = f'''---
Template: ComputationalEssay
Name: One-Step Walsh Coboundaries, Sparse Degree Raising, and Finite-Window Barriers for Rule 30
Author: Oncu Kayalar; Antigravity
Date: 2026
Description: One-step integer Walsh coboundaries annihilating weights below 4 on 9 sites (error 24) and below 5 on 11 sites (error 106, normalized 53), together with an all-width single-layer no-go theorem, a universal gap-3 sparse monomial degree-raising law, and finite-window density barriers for Rule 30.
Abstract: For Rule 30 Prize Problem 2, we construct one-step local integer Walsh coboundaries annihilating all Hamming weights below 4 on 9 sites (unit scale, all-interval endpoint error 24) and below 5 on 11 sites (scale 2, endpoint error 106, normalized 53), prove an all-width single-layer no-go theorem for order 4, establish a universal closed-form sparse monomial degree-raising identity for every gap-3 site set, and prove finite-window barriers: on full-line orbits with constant center column and on the 5-periodic density-3/5 torus, the score of every local potential grows linearly. Problem 2 remains open.
Keywords: [rule 30, cellular automaton, Rule 30 Prize, Problem 2, Walsh-Fourier analysis, coboundary, Koopman operator, LLL reduction, Lean 4, LeanLink]
Sources: ["[Announcing the Rule 30 Prizes](https://writings.stephenwolfram.com/2019/10/announcing-the-rule-30-prizes/)", "[The Rule 30 Prize kit](https://github.com/WolframInstitute/Rule30PrizeKit)"]
Links: ["[Rule 30 Prizes](https://rule30prize.org/)", "[What Is a Computational Essay?](https://writings.stephenwolfram.com/2017/11/what-is-a-computational-essay/)"]
---

*This computational essay presents a **partial result toward Rule 30 Prize Problem 2** (`Ruliology.CellularAutomata.Rule30Prize.Problem2`). Problem 2 remains open.*

{abstract_md}

## The question

Elementary cellular automaton **Rule 30** updates every cell of a bi-infinite Boolean row $x : \\mathbb{{Z}} \\to \\{{0,1\\}}$ synchronously by
$$(Ux)_p = x_{{p-1}} \\oplus (x_p \\lor x_{{p+1}}).$$
Encoding white ($0$) as $+1$ and black ($1$) as $-1$ via the spin variable $z_p(x) = (-1)^{{x_p}} = 1 - 2 x_p$, Problem 2 asks whether the center column $x_0(t)$ starting from a single black cell satisfies
$$\\sum_{{t=0}}^{{n-1}} z_0(U^t x^{{(0)}}) = o(n),$$
equivalently that for every integer $k > 0$, eventually $k \\cdot |2 \\cdot \\operatorname{{blackCount}}(n) - n| \\le n$.

```wl
pattern = CellularAutomaton[30, {{{{1}}, 0}}, 80];
evol1000 = CellularAutomaton[30, {{{{1}}, 0}}, 1000];
centerSpins = 1 - 2 evol1000[[All, 1001]];
cumSpin = Accumulate[centerSpins];
Row[{{
  ArrayPlot[
    ReplacePart[pattern, {{t_, 81}} :> 2 pattern[[t, 81]]],
    ColorRules -> {{0 -> White, 1 -> GrayLevel[0.15], 2 -> StandardRed}},
    ImageSize -> 360
  ],
  ListLinePlot[
    {{cumSpin, Table[2 Sqrt[n], {{n, 1, 1001}}], Table[-2 Sqrt[n], {{n, 1, 1001}}]}},
    PlotStyle -> {{Directive[StandardRed, Thickness[0.006]], Dashed, Dashed}},
    PlotRange -> All,
    Frame -> True,
    FrameLabel -> {{{{"Cumulative spin", None}}, {{"Step n", "Center-column walk vs +/-2 Sqrt[n]"}}}},
    ImageSize -> 360
  ]
}}, Spacer[18]]
```

A coboundary reduction adds a telescoping difference $\\Psi(Ux) - \\Psi(x)$ of a bounded local potential $\\Psi$ depending on $[0, m-1]$ to the scaled center spin $S z_0(x)$, producing a one-step local observable
$$\\mathcal{{O}}(x) = S z_0(x) + \\Psi(Ux) - \\Psi(x)$$
on the window $[-1, m]$ of width $W = m + 2$. Because $\\sum_{{t < n}} \\mathcal{{O}}(U^t x) - S \\sum_{{t < n}} z_0(U^t x) = \\Psi(U^n x) - \\Psi(x)$ is bounded in magnitude by the oscillation $\\operatorname{{osc}}(\\Psi) = \\max \\Psi - \\min \\Psi$, Problem 2 is equivalent to $\\sum_{{t < n}} \\mathcal{{O}}(U^t x^{{(0)}}) = o(n)$.

This essay investigates five questions:

1. How compactly can a one-step integer potential annihilate all Walsh coefficients of Hamming weight $< 4$ on $[-1, 7]$ (9 sites) compared to `Rule30FixedWalsh` (12 sites, two ticks, endpoint bound `296`)?
2. Does a small-integer one-step potential exist for order $< 5$ on $[-1, 9]$ (11 sites)?
3. Can a single-layer potential $\\Psi(x) = z_0 g_0(x_1,\\dots,x_m)$ ever annihilate all weights $< 4$?
4. Is there a uniform closed-form degree-raising potential valid for every weight $k$ on sufficiently sparse monomials?
5. What fundamental density bounds limit every bounded finite-window pointwise coboundary, regardless of order $d$ or width $m$?

## Exploration

We define a pure integer fast Walsh–Hadamard transform `fwht` and evaluate the one-step coboundary observables for order $d = 2$ (from Theorem 4 at $S = \\{{0\\}}$: $\\Psi_2 = 4 z_1 z_3$ on $[0, 3]$, window $[-1, 4]$), order $d = 4$ (our LLL-reduced integer potential `psi4` on $[0, 6]$, window $[-1, 7]$, scale $S_4 = 1$), and order $d = 5$ (our LLL-reduced integer potential `psi5` on $[0, 8]$, window $[-1, 9]$, scale $S_5 = 2$). Note that bit $j$ (0-indexed from the least significant bit) encodes site $j - 1$ for $\\mathcal{{O}}$ and site $j$ for $\\Psi$.

```wl
fwht[vec_List] := Module[{{a = vec, n = Length[vec], h = 1, i, j, u, v}},
  While[h < n,
    For[i = 1, i <= n, i += 2 h,
      For[j = 0, j < h, j++,
        u = a[[i + j]]; v = a[[i + j + h]];
        a[[i + j]] = u + v; a[[i + j + h]] = u - v;
      ]
    ];
    h *= 2;
  ];
  a
];

stepWindow[x_Integer, w_Integer] := Sum[
  BitXor[BitGet[x, j], BitOr[BitGet[x, j + 1], BitGet[x, j + 2]]] * 2^j,
  {{j, 0, w - 3}}
];

coboundaryTable[psi_List, s_Integer] := Module[{{m = Round[Log2[Length[psi]]], w, mask}},
  w = m + 2; mask = Length[psi] - 1;
  Table[
    s * If[BitGet[x, 1] == 1, -1, 1] +
      psi[[stepWindow[x, w] + 1]] -
      psi[[BitAnd[BitShiftRight[x, 1], mask] + 1]],
    {{x, 0, 2^w - 1}}
  ]
];

lowWalshZeroQ[obs_List, d_Integer] := Module[{{w = fwht[obs]}},
  And @@ Table[w[[m + 1]] == 0, {{m, Select[Range[0, Length[obs] - 1], DigitCount[#, 2, 1] < d &]}}]
];

psi2 = Table[
  With[{{z1 = If[BitGet[y, 1] == 1, -1, 1], z3 = If[BitGet[y, 3] == 1, -1, 1]}}, 4 z1 z3],
  {{y, 0, 15}}
];
psi4 = {psi4_wl};
psi5 = {psi5_wl};

obs2 = coboundaryTable[psi2, 1];
obs4 = coboundaryTable[psi4, 1];
obs5 = coboundaryTable[psi5, 2];

checks = {{lowWalshZeroQ[obs2, 2], lowWalshZeroQ[obs4, 4], lowWalshZeroQ[obs5, 5]}};
summaryGrid = Grid[
  {{
    {{"Order < d", "Window", "Sites", "Ticks", "Scale S", "osc(Psi)", "osc(Psi)/S", "||O||_2/S", "Low zero?"}},
    {{"< 2 (4 z1 z3)", "[-1, 4]", 6, 1, 1, Max[psi2] - Min[psi2], N[(Max[psi2] - Min[psi2])/1, 4], NumberForm[Sqrt[Mean[N[obs2]^2]], {{4, 2}}], checks[[1]]}},
    {{"< 4 (FixedWalsh)", "[-2, 9]", 12, 2, 1, 296, 296, "-", "True (kit)"}},
    {{"< 4 (this work)", "[-1, 7]", 9, 1, 1, Max[psi4] - Min[psi4], N[(Max[psi4] - Min[psi4])/1, 4], NumberForm[Sqrt[Mean[N[obs4]^2]], {{4, 2}}], checks[[2]]}},
    {{"< 5 (this work)", "[-1, 9]", 11, 1, 2, Max[psi5] - Min[psi5], N[(Max[psi5] - Min[psi5])/2, 4], NumberForm[Sqrt[Mean[N[obs5]^2]]/2, {{4, 2}}], checks[[3]]}}
  }},
  Frame -> All, Alignment -> Center
];
Column[{{checks, summaryGrid}}, Spacings -> 1]
```

Visualizing the normalized Walsh spectral energy per Hamming weight confirms exact cancellation below order $4$ for `obs4` and below order $5$ for `obs5`, while tracking the single-seed trajectory confirms that `score4` stays within the proved bound `24` of the center-column spin sum, and `score5` within `106` of twice that sum, over $2000$ steps:

```wl
weightEnergy[obs_List, s_Integer, maxW_Integer] := Module[{{w = fwht[obs], n = Length[obs], groups}},
  groups = GroupBy[Range[0, n - 1], DigitCount[#, 2, 1] &];
  Table[
    If[KeyExistsQ[groups, k], Total[N[w[[groups[k] + 1]]]^2] / (N[n]^2 * s^2), 0.0],
    {{k, 0, maxW}}
  ]
];

z0Obs = Table[If[BitGet[x, 1] == 1, -1, 1], {{x, 0, 511}}];
energyChart = BarChart[
  {{weightEnergy[z0Obs, 1, 11], weightEnergy[obs4, 1, 11], weightEnergy[obs5, 2, 11]}},
  ChartLegends -> {{"z_0", "O_4 (9 sites)", "O_5 (11 sites)"}},
  ChartLabels -> {{None, Range[0, 11]}},
  PlotLabel -> "Normalized Walsh energy by Hamming weight",
  AxesLabel -> {{"weight", "energy"}},
  ImageSize -> 370
];

evol2000 = CellularAutomaton[30, {{{{1}}, 0}}, 2000];
center2000 = evol2000[[All, 2001]];
spinSum2000 = Prepend[Accumulate[1 - 2 center2000[[1 ;; 2000]]], 0];
scoreEval[psi_List, s_Integer, m_Integer] := Module[{{bits, idx, oList}},
  bits = evol2000[[1 ;; 2000, 2000 ;; 2000 + m + 1]];
  idx = bits . (2^Range[0, m + 1]);
  oList = coboundaryTable[psi, s];
  Prepend[Accumulate[oList[[idx + 1]]], 0]
];
s4 = scoreEval[psi4, 1, 7];
s5 = scoreEval[psi5, 2, 9];
errChecks = {{Max[Abs[s4 - spinSum2000]] <= 24, Max[Abs[s5 - 2 spinSum2000]] <= 106}};
walkPlot = ListLinePlot[
  {{spinSum2000[[1 ;; 401]], s4[[1 ;; 401]], s5[[1 ;; 401]]/2}},
  PlotStyle -> {{Black, Directive[StandardRed, Dashed], Directive[Blue, Dotted]}},
  PlotLegends -> {{"center spin", "score4", "score5 / 2"}},
  Frame -> True,
  FrameLabel -> {{{{"Cumulative sum", None}}, {{"Step t", None}}}},
  ImageSize -> 370
];
Column[{{errChecks, Row[{{energyChart, walkPlot}}, Spacer[16]]}}, Spacings -> 1]
```

Finally, we check the universal sparse degree-raising identity on three gap-3 masks ($S = \\{{0\\}}, \\{{0,3\\}}, \\{{0,3,6\\}}$) and display the spatially and temporally $5$-periodic Rule 30 torus orbit (`torusWords = {{13, 21, 22, 26, 11}}`), verifying its exact $3/5$ black density and exact 5-step coboundary drift $-S$:

```wl
sparseMinWeight[sites_List] := Module[{{k = Length[sites], last = Last[sites], w, lift, tab, ft, nz}},
  lift = Append[sites + 1, last + 3];
  w = last + 5;
  tab = Table[
    With[{{
      chiS = Times @@ Table[If[BitGet[x, p] == 1, -1, 1], {{p, sites}}],
      chiL = Times @@ Table[If[BitGet[x, p] == 1, -1, 1], {{p, lift}}],
      chiLU = Times @@ Table[If[BitXor[BitGet[x, p - 1], BitOr[BitGet[x, p], BitGet[x, p + 1]]] == 1, -1, 1], {{p, lift}}]
    }},
      chiS + (-1)^(k + 1) * 2^(k + 1) * (chiLU - chiL)
    ],
    {{x, 0, 2^w - 1}}
  ];
  ft = fwht[tab];
  nz = Select[Range[0, 2^w - 1], ft[[# + 1]] != 0 &];
  Min[DigitCount[#, 2, 1] & /@ nz]
];

torusWords = {{13, 21, 22, 26, 11}};
torusCell[i_, t_] := BitGet[torusWords[[Mod[i, 5] + 1]], Mod[t, 5]];
torusGrid = Table[torusCell[i, t], {{t, 0, 4}}, {{i, 0, 4}}];
torusColBlacks = Table[Total[torusGrid[[All, i + 1]]], {{i, 0, 4}}];
torusDrift4 = Total[Table[
  obs4[[Sum[torusCell[p, t] * 2^(p + 1), {{p, -1, 7}}] + 1]], {{t, 0, 4}}
]];
torusDrift5 = Total[Table[
  obs5[[Sum[torusCell[p, t] * 2^(p + 1), {{p, -1, 9}}] + 1]], {{t, 0, 4}}
]];

Row[{{
  Grid[
    {{
      {{"Sparse S", "|S|", "Min weight after lift"}},
      {{"{{0}}", 1, sparseMinWeight[{{0}}]}},
      {{"{{0, 3}}", 2, sparseMinWeight[{{0, 3}}]}},
      {{"{{0, 3, 6}}", 3, sparseMinWeight[{{0, 3, 6}}]}}
    }},
    Frame -> All, Alignment -> Center
  ],
  ArrayPlot[torusGrid, ColorRules -> {{0 -> White, 1 -> GrayLevel[0.15]}}, Mesh -> True, PlotLabel -> "5x5 torus (3/5 black)", ImageSize -> 150],
  Grid[
    {{
      {{"Col blacks (per 5)", torusColBlacks}},
      {{"5-step drift O_4", torusDrift4}},
      {{"5-step drift O_5", torusDrift5}}
    }},
    Frame -> All
  ]
}}, Spacer[20]]
```

## The idea of the proof

The formalization operates in pure core Lean 4.35.0 on top of `Rule30Prize` and `Rule30Realization`:

1. **Binary decision trees and exact Walsh inversion (`Vec w`).** Functions on $w$ consecutive cells are represented as balanced binary trees `Vec w`. The one-step Rule 30 pullback `pullStep : Vec m -> Vec (m + 2)`, oscillation bounds `minVal`/`maxVal`, fast Walsh–Hadamard transform `fwht`, and low-weight zero checker `allLowZero` are defined structurally. A 10-line induction proves exact Walsh inversion `fullWalshEval (Vec.fwht v) = 2^w * v` and decomposes any low-zero observable into a finite `WalshPoly` supported purely on masks of Hamming weight $\\ge d$.

2. **LLL-reduced integer potentials `psi4` and `psi5`.** Solving the Koopman coboundary system $P_{{<d}}(z_0 + \\Psi \\circ U - \\Psi) = 0$ modulo $2^{{255}} - 19$ with rational reconstruction, computing the row Hermite normal form of the integer nullspace lattice, applying 260-bit fixed-point LLL reduction with 2-pass Babai rounding, and running pairwise oscillation descent produces exact integer potentials at unit scale $S_4 = 1$ (`osc = 24`, entries in `[-12, 12]`) for $d = 4$ and scale $S_5 = 2$ (`osc = 106`, entries in `[-53, 53]`) for $d = 5$. Kernel evaluation of `allLowZero` via `decide +kernel` verifies that all $130$ and $562$ Walsh coefficients of weight below $4$ and below $5$ vanish, computed over all $2^9 = 512$ and $2^{{11}} = 2048$ windows respectively, giving `nine_site_order_four_iff_problem2`, `eleven_site_order_five_iff_problem2`, and their high-order correlation sufficiency corollaries.

3. **All-width single-layer no-go (`no_single_layer_order_four_coboundary`).** For any width $m$ and potential $\\Psi$ on $[0, m]$, taking the linear combination of Walsh coefficients on the four masks $\\{{-1\\}}, \\{{-1,0\\}}, \\{{-1,1\\}}, \\{{-1,0,1\\}}$ (all of weight $\\le 3$) extracts $2 z_{{-1}} \\operatorname{{spin}}(x_0 \\lor x_1)$ against $T\\Psi$. By left-permutivity of Rule 30, $\\sum_{{b,c}} \\operatorname{{sum}}(\\operatorname{{pullStepAux}}\\,u\\,b\\,c) = 4 \\operatorname{{sum}}(u)$, forcing $\\widehat{{\\Psi}}(\\{{0\\}}) = 0$ (`order_four_potential_z0_walsh_zero`). For a single-layer potential $\\Psi = z_0 g_0(x_1,\\dots,x_m)$, this gives $\\operatorname{{sum}}(g_0) = 0$, which kills both $\\widehat{{T\\Psi}}(\\{{0\\}})$ and $\\widehat{{\\Psi}}(\\{{0\\}})$ and leaves the nonzero target term $4 \\cdot 2^{{m+1}} S$ at mask $\\{{0\\}}$.

4. **Universal sparse monomial degree raising (`sparse_monomial_degree_raising`).** Using $2 z_{{(Ux)_{{p+1}}}} = z_p(-1 + z_{{p+1}} + z_{{p+2}} + z_{{p+1}} z_{{p+2}})$ and $z_{{p+2}}^2 = 1$, we induct on any site list $S$ with consecutive gaps $\\ge 3$ (`Gap3 S`). The tail factor `liftStepPoly (q :: rest)` contributes leading monomial `-chi_(q::rest)` with all remaining terms strictly increasing, supported at sites $\\ge q$, and of weight $\\ge |q::rest| + 1$; multiplying by `-2 z_{{(Ux)_{{p+1}}}}` cancels `+chi_S` and preserves strict monotonicity because $p + 2 < p + 3 \\le q$. The companion `adjacent_pair_step_decomposition` expresses $2 z_{{(Ux)_{{p+1}}}} z_{{(Ux)_{{p+2}}}}$ as four monomials of weight $\\ge 2$.

5. **Finite-window pointwise coboundary barriers (`pointwise_coboundary_density_barriers`).** By left-permutive realization (`Rule30Realization.realize`), full-line Rule 30 trajectories realize both permanently white (density $0$) and permanently black (density $1$) center columns, forcing every bounded local coboundary to span $[-S, +S]$ per step (`single_column_coboundary_barrier`). On the explicit $5$-periodic torus `torusWords = [13, 21, 22, 26, 11]`, every column has exactly $3$ black cells per $5$ steps (`spinSum = -1`), so every local potential telescopes to zero over each period $5$ and leaves exact linear drift $-S$ per five steps (`periodic_torus_coboundary_barrier`).

## The formal proof

Load LeanLink and locate the Rule 30 Prize kit:

```wl
Needs["Wolfram`LeanLink`"];
$Rule30PrizeKit = Replace[Environment["RULE30PRIZE_KIT"], $Failed -> "./Rule30PrizeKit"];
DirectoryQ[$Rule30PrizeKit]
```

Import the complete self-contained proof source as `rule30Submission`:

```wl
rule30Submission = LeanImportString[(*Iconize["Lean source"]*)"{lean_src}", "ProjectDir" -> $Rule30PrizeKit]
```

## The formal checks

Print Lean's own statement (`TypeForm`) for each of the five headline theorems:

```wl
headlines = {{
  "Rule30Submission.nine_site_order_four_iff_problem2",
  "Rule30Submission.eleven_site_order_five_iff_problem2",
  "Rule30Submission.no_single_layer_order_four_coboundary",
  "Rule30Submission.sparse_monomial_degree_raising",
  "Rule30Submission.pointwise_coboundary_density_barriers"
}};
Table[name -> rule30Submission[name]["TypeForm"], {{name, headlines}}] // Column
```

Inspect the supporting companion theorems (low-order Walsh vanishing, telescoping constants, single-layer vanishing condition, and adjacent-pair decomposition):

```wl
companions = {{
  "Rule30Submission.nine_site_order_four_low_walsh_zero",
  "Rule30Submission.nine_site_order_four_telescoping",
  "Rule30Submission.eleven_site_order_five_low_walsh_zero",
  "Rule30Submission.eleven_site_order_five_telescoping",
  "Rule30Submission.order_four_potential_z0_walsh_zero",
  "Rule30Submission.adjacent_pair_step_decomposition"
}};
Table[name -> rule30Submission[name]["TypeForm"], {{name, companions}}] // Column
```

Check the axioms used by every headline theorem:

```wl
Table[name -> rule30Submission[name]["Axioms"], {{name, headlines}}] // Column
```

Replay every declaration of the module through the Lean kernel:

```wl
rule30Submission["Rule30Submission.pointwise_coboundary_density_barriers"]["KernelCheck"]
```

Inspect the dependency call graphs of two headline theorems:

```wl
Row[{{
  rule30Submission["Rule30Submission.nine_site_order_four_iff_problem2"]["CallGraph", "Depth" -> 2],
  rule30Submission["Rule30Submission.sparse_monomial_degree_raising"]["CallGraph", "Depth" -> 2]
}}, Spacer[20]]
```

## What is not proved

- **Problem 2 remains open:** Neither `score4` nor `score5` is proved to be $o(n)$ along the single-seed trajectory `cell`. Controlling the spatial spin correlations of weight $\\ge 4$ on `[-1, 7]` (or weight $\\ge 5$ on `[-1, 9]`) is not addressed.
- **No general cluster-lifting theorem for all $d$:** `sparse_monomial_degree_raising` covers every mask with consecutive gaps $\\ge 3$. Clusters (gaps $1$ or $2$) generate lower-weight back-flow under single-monomial lifts, so a uniform all-$d$ local staircase remains open, as does tight-window feasibility for $d \\ge 6$ on `[-1, 2d - 1]`.
- **Finite-window barriers do not rule out non-local arguments:** `pointwise_coboundary_density_barriers` excludes density bounds proved solely from bounded local potentials across all full-line trajectories. A proof of Problem 2 must use information specific to the single-black-cell seed (excluding the $5$-periodic torus and left-permutive constant-center orbits).
- **Relation to prior kit modules:** `Ruliology.CellularAutomata.Rule30FixedWalsh` (merged in later kit revisions) established an order-4 equivalence using a 12-site, two-tick observable with endpoint bound `296`, and `Ruliology.CellularAutomata.Rule30BulkStationaryDensity` formalized the 5-periodic density-`3/5` torus orbit for stationary bulk tiling bounds.

## References

[1] S. Wolfram, [*Announcing the Rule 30 Prizes*](https://writings.stephenwolfram.com/2019/10/announcing-the-rule-30-prizes/), Wolfram Writings, 2019.

[2] E. Jen, *Global properties of cellular automata*, Journal of Statistical Physics 43 (1986) 219-242.

[3] A. K. Lenstra, H. W. Lenstra, Jr., and L. Lovász, *Factoring polynomials with rational coefficients*, Mathematische Annalen 261 (1982) 515-534.

[4] Wolfram Institute, [*Rule30PrizeKit*](https://github.com/WolframInstitute/Rule30PrizeKit), commit `5fb591588cfa869bfdc47946799b5ddd70a903d1`, 2026.
'''

    out_path = root / "submission_walsh" / "essay.md"
    out_path.write_text(essay, encoding="utf-8")
    print(f"Wrote {out_path} ({len(essay.splitlines())} lines, {len(essay)} bytes)")


if __name__ == "__main__":
    main()
