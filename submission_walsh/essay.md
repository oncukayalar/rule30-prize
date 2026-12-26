---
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

For Rule 30 Prize Problem 2 (`Rule30Prize.Problem2`, asymptotic black density $1/2$ in the center column), we construct one-step local Walsh coboundaries $\mathcal{O}_d(x) = S_d z_0(x) + \Psi_d(Ux) - \Psi_d(x)$ ($z_p = (-1)^{x_p}$) and prove five results:

1. On $9$ sites $[-1,7]$ at unit scale $S_4 = 1$, an integer potential $\Psi_4$ on $[0,6]$ annihilates all Walsh coefficients of Hamming weight $< 4$, telescopes with all-interval error $\le 24$, and yields $\sum_{t < n} \mathcal{O}_4(U^t x^{(0)}) = o(n) \iff \mathrm{Problem2}$ (`Rule30Submission.nine_site_order_four_iff_problem2`).
2. On $11$ sites $[-1,9]$ at scale $S_5 = 2$, an integer potential $\Psi_5$ on $[0,8]$ annihilates all weights $< 5$ with all-interval error $\le 106$, normalized $53$ (`Rule30Submission.eleven_site_order_five_iff_problem2`).
3. For every width $m \in \mathbb{N}$, nonzero $S \in \mathbb{Z}$, and $g_0 : \{0,1\}^m \to \mathbb{Z}$, no single-layer potential $z_0 g_0(x_1,\dots,x_m)$ annihilates all weights $< 4$ (`Rule30Submission.no_single_layer_order_four_coboundary`).
4. For every nonempty site list $S$ with consecutive gaps $\ge 3$, $\phi_S = (-1)^{|S|+1} 2^{|S|+1} \chi_{(S+1)\cup\{\max S + 3\}}$ raises $\chi_S$ to pure Walsh weight $\ge |S|+1$ (`Rule30Submission.sparse_monomial_degree_raising`).
5. For every width $m \in \mathbb{N}$ and integer potential $\Psi$, full-line trajectories realize center densities $0$ and $1$, and the $5$-periodic density-$3/5$ torus cancels the coboundary every $5$ steps with exact drift $-S$ (`Rule30Submission.pointwise_coboundary_density_barriers`).

Relative to `Rule30FixedWalsh` (a $12$-site two-tick observable built from an $8$-site potential, for weight $< 4$, with endpoint bound $296$) and `Rule30BulkStationaryDensity`, this compresses weight $< 4$ to one tick on $9$ sites with a $12\times$ smaller constant, reaches weight $< 5$ on $11$ sites, and establishes all-width structural lifting and barrier laws. The potentials come from LLL-reduced integer nullspaces of the Koopman coboundary system verified by binary-tree fast Walsh–Hadamard transforms, while the all-width laws use Rule 30's left-permutive bijection and $z_{p+2}^2 = 1$ collision cancellation.

Problem 2 remains open; nothing is claimed about decay of degree-$\ge 4$ correlations on the single-seed trajectory.

## The question

Elementary cellular automaton **Rule 30** updates every cell of a bi-infinite Boolean row $x : \mathbb{Z} \to \{0,1\}$ synchronously by
$$(Ux)_p = x_{p-1} \oplus (x_p \lor x_{p+1}).$$
Encoding white ($0$) as $+1$ and black ($1$) as $-1$ via the spin variable $z_p(x) = (-1)^{x_p} = 1 - 2 x_p$, Problem 2 asks whether the center column $x_0(t)$ starting from a single black cell satisfies
$$\sum_{t=0}^{n-1} z_0(U^t x^{(0)}) = o(n),$$
equivalently that for every integer $k > 0$, eventually $k \cdot |2 \cdot \operatorname{blackCount}(n) - n| \le n$.

```wl
pattern = CellularAutomaton[30, {{1}, 0}, 80];
evol1000 = CellularAutomaton[30, {{1}, 0}, 1000];
centerSpins = 1 - 2 evol1000[[All, 1001]];
cumSpin = Accumulate[centerSpins];
Row[{
  ArrayPlot[
    ReplacePart[pattern, {t_, 81} :> 2 pattern[[t, 81]]],
    ColorRules -> {0 -> White, 1 -> GrayLevel[0.15], 2 -> StandardRed},
    ImageSize -> 360
  ],
  ListLinePlot[
    {cumSpin, Table[2 Sqrt[n], {n, 1, 1001}], Table[-2 Sqrt[n], {n, 1, 1001}]},
    PlotStyle -> {Directive[StandardRed, Thickness[0.006]], Dashed, Dashed},
    PlotRange -> All,
    Frame -> True,
    FrameLabel -> {{"Cumulative spin", None}, {"Step n", "Center-column walk vs +/-2 Sqrt[n]"}},
    ImageSize -> 360
  ]
}, Spacer[18]]
```

A coboundary reduction adds a telescoping difference $\Psi(Ux) - \Psi(x)$ of a bounded local potential $\Psi$ depending on $[0, m-1]$ to the scaled center spin $S z_0(x)$, producing a one-step local observable
$$\mathcal{O}(x) = S z_0(x) + \Psi(Ux) - \Psi(x)$$
on the window $[-1, m]$ of width $W = m + 2$. Because $\sum_{t < n} \mathcal{O}(U^t x) - S \sum_{t < n} z_0(U^t x) = \Psi(U^n x) - \Psi(x)$ is bounded in magnitude by the oscillation $\operatorname{osc}(\Psi) = \max \Psi - \min \Psi$, Problem 2 is equivalent to $\sum_{t < n} \mathcal{O}(U^t x^{(0)}) = o(n)$.

This essay investigates five questions:

1. How compactly can a one-step integer potential annihilate all Walsh coefficients of Hamming weight $< 4$ on $[-1, 7]$ (9 sites) compared to `Rule30FixedWalsh` (12 sites, two ticks, endpoint bound `296`)?
2. Does a small-integer one-step potential exist for order $< 5$ on $[-1, 9]$ (11 sites)?
3. Can a single-layer potential $\Psi(x) = z_0 g_0(x_1,\dots,x_m)$ ever annihilate all weights $< 4$?
4. Is there a uniform closed-form degree-raising potential valid for every weight $k$ on sufficiently sparse monomials?
5. What fundamental density bounds limit every bounded finite-window pointwise coboundary, regardless of order $d$ or width $m$?

## Exploration

We define a pure integer fast Walsh–Hadamard transform `fwht` and evaluate the one-step coboundary observables for order $d = 2$ (from Theorem 4 at $S = \{0\}$: $\Psi_2 = 4 z_1 z_3$ on $[0, 3]$, window $[-1, 4]$), order $d = 4$ (our LLL-reduced integer potential `psi4` on $[0, 6]$, window $[-1, 7]$, scale $S_4 = 1$), and order $d = 5$ (our LLL-reduced integer potential `psi5` on $[0, 8]$, window $[-1, 9]$, scale $S_5 = 2$). Note that bit $j$ (0-indexed from the least significant bit) encodes site $j - 1$ for $\mathcal{O}$ and site $j$ for $\Psi$.

```wl
fwht[vec_List] := Module[{a = vec, n = Length[vec], h = 1, i, j, u, v},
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
  {j, 0, w - 3}
];

coboundaryTable[psi_List, s_Integer] := Module[{m = Round[Log2[Length[psi]]], w, mask},
  w = m + 2; mask = Length[psi] - 1;
  Table[
    s * If[BitGet[x, 1] == 1, -1, 1] +
      psi[[stepWindow[x, w] + 1]] -
      psi[[BitAnd[BitShiftRight[x, 1], mask] + 1]],
    {x, 0, 2^w - 1}
  ]
];

lowWalshZeroQ[obs_List, d_Integer] := Module[{w = fwht[obs]},
  And @@ Table[w[[m + 1]] == 0, {m, Select[Range[0, Length[obs] - 1], DigitCount[#, 2, 1] < d &]}]
];

psi2 = Table[
  With[{z1 = If[BitGet[y, 1] == 1, -1, 1], z3 = If[BitGet[y, 3] == 1, -1, 1]}, 4 z1 z3],
  {y, 0, 15}
];
psi4 = {-1, -4, 4, 5, 0, -3, -5, -4, -2, 1, -3, -8, 4, 5, -9, 4, 5, 6, -12, -11, -2, -1, 3, 4, -11, -6, 12, 9, -2, -5, -5, 0, 2, -3, -2, -9, -7, 12, -1, 0, -1, 4, -3, 4, -3, -4, 7, -12, 5, 2, -1, -2, -6, -5, -2, 1, -5, -8, 1, 0, 8, 9, -8, -5, -4, -9, 6, 11, 3, -6, -3, -6, 1, 6, -7, -12, -3, -4, 3, 8, -6, 1, -10, 3, 9, -4, 1, -2, 4, 3, -4, 1, -1, -6, 3, -8, 5, -6, -8, -3, 12, 9, -9, -8, -2, -3, 7, 2, -8, -7, -1, 4, 0, 7, 1, -4, -9, -2, 0, -1, 2, 1, -9, -6, -3, 4, 6, -3};
psi5 = {-4, -20, 4, 11, 9, -11, -17, -6, -7, 50, -26, -42, 24, -5, -7, -21, -50, 5, 48, -4, -9, -2, -21, -1, -10, -46, -5, 28, 12, -12, 25, -26, -49, 24, -14, -18, -12, -1, 22, 14, 33, -47, 27, 10, -13, -51, 14, -7, 19, 11, 16, -47, 4, -6, -52, 21, 31, -4, -43, -17, -15, 24, -28, 18, 24, -43, 9, -7, -30, 53, -17, -23, 2, -40, -16, 37, -53, -21, 37, 20, 14, 28, -33, -50, -25, -39, 50, 21, -2, 23, 0, -14, -7, -8, -43, 17, 6, 14, -19, 14, -6, -6, -16, -21, -16, -27, -6, 0, 22, 49, -53, -3, -35, -12, 4, 18, 21, -24, -5, -1, -36, 28, 30, -31, 14, -28, 7, -18, 9, -5, -35, 22, -16, -12, -3, 6, -24, -5, 22, -18, -25, -6, 11, 11, 36, -33, -53, 1, -1, 8, 5, 3, 10, -22, 39, -12, -22, 32, -15, -44, 51, 6, -29, -21, -20, -29, -6, 14, -21, 13, -17, -16, 1, 11, -14, 9, -25, -3, -12, 23, 27, -5, -26, -13, -32, 21, 23, -29, -11, -20, 23, -9, -12, 9, -8, -22, 5, 0, -11, 5, 6, 24, 2, -33, 13, -17, 8, -37, -30, -44, 53, 44, -5, 39, -48, -43, 6, -9, -37, -17, 4, -1, 10, 10, -30, 0, 0, -3, 6, -30, 15, 8, -7, -2, 5, 3, 0, 3, -16, -20, 11, 24, -34, -26, 11, 2, -19, -3, -4, -6, -23, 24, -7, -39, 14, 7, -8, -12, 4, 7, -14, 4, -2, -13, 38, -23, -32, -8, -11, 26, -30, 6, 5, 22, -14, -14, -9, -22, -8, 6, -26, -22, 21, -6, -3, -5, -23, 30, -8, -13, 1, -37, 22, -11, 30, -18, -22, 12, 5, 28, -34, -2, -7, -14, -6, -20, -4, 29, -2, -4, 5, -32, -22, 1, 2, -14, -1, -6, 3, 3, 0, 17, -13, -21, -3, -30, 8, 8, -33, 15, 4, -3, 20, -18, -2, -17, -43, -19, -1, 22, 51, 25, -29, -40, -14, 11, 8, 2, 12, -3, -9, -41, 15, 17, -20, 3, -24, -4, -6, -15, 21, -52, -16, -2, 11, 16, 18, -30, 6, -21, -30, 20, -17, -14, -2, 24, 5, 11, 9, -34, -34, -4, -14, 27, -19, -17, 16, 11, 3, -7, -23, 2, -48, 19, 22, -18, 9, -44, 32, -6, 30, 9, -43, -45, -20, -1, 26, 10, 14, 18, -22, 5, -17, -5, 12, -39, 1, -24, -6, 36, -1, 16, -48, -8, 28, 4, -20, -53, 4, -20, -10, 33, -40, 0, 11, 12, 1, -7, -28, 17, 0, -7, -26, 16, 24, -15, -12, -14, 8, 13, -11, -43, 2, 35, -23, -15, 6, -8, -12, 13, -5, 5, -9, -24, 46, -4, -17, -2, -44, -22, 7, 2, -26, -29, 0, -2, -7, 18, 7, 5, -25, -13, 10, -5, 16, 8, -14, -11, -23, -2, 5, 19, -4, -21, -1, -7, -1, 16, -12, -28, -8, -7, 12, -6, -11, -3, 5, 0, 11, -1, -4, -31};

obs2 = coboundaryTable[psi2, 1];
obs4 = coboundaryTable[psi4, 1];
obs5 = coboundaryTable[psi5, 2];

checks = {lowWalshZeroQ[obs2, 2], lowWalshZeroQ[obs4, 4], lowWalshZeroQ[obs5, 5]};
summaryGrid = Grid[
  {
    {"Order < d", "Window", "Sites", "Ticks", "Scale S", "osc(Psi)", "osc(Psi)/S", "||O||_2/S", "Low zero?"},
    {"< 2 (4 z1 z3)", "[-1, 4]", 6, 1, 1, Max[psi2] - Min[psi2], N[(Max[psi2] - Min[psi2])/1, 4], NumberForm[Sqrt[Mean[N[obs2]^2]], {4, 2}], checks[[1]]},
    {"< 4 (FixedWalsh)", "[-2, 9]", 12, 2, 1, 296, 296, "-", "True (kit)"},
    {"< 4 (this work)", "[-1, 7]", 9, 1, 1, Max[psi4] - Min[psi4], N[(Max[psi4] - Min[psi4])/1, 4], NumberForm[Sqrt[Mean[N[obs4]^2]], {4, 2}], checks[[2]]},
    {"< 5 (this work)", "[-1, 9]", 11, 1, 2, Max[psi5] - Min[psi5], N[(Max[psi5] - Min[psi5])/2, 4], NumberForm[Sqrt[Mean[N[obs5]^2]]/2, {4, 2}], checks[[3]]}
  },
  Frame -> All, Alignment -> Center
];
Column[{checks, summaryGrid}, Spacings -> 1]
```

Visualizing the normalized Walsh spectral energy per Hamming weight confirms exact cancellation below order $4$ for `obs4` and below order $5$ for `obs5`, while tracking the single-seed trajectory confirms that `score4` stays within the proved bound `24` of the center-column spin sum, and `score5` within `106` of twice that sum, over $2000$ steps:

```wl
weightEnergy[obs_List, s_Integer, maxW_Integer] := Module[{w = fwht[obs], n = Length[obs], groups},
  groups = GroupBy[Range[0, n - 1], DigitCount[#, 2, 1] &];
  Table[
    If[KeyExistsQ[groups, k], Total[N[w[[groups[k] + 1]]]^2] / (N[n]^2 * s^2), 0.0],
    {k, 0, maxW}
  ]
];

z0Obs = Table[If[BitGet[x, 1] == 1, -1, 1], {x, 0, 511}];
energyChart = BarChart[
  {weightEnergy[z0Obs, 1, 11], weightEnergy[obs4, 1, 11], weightEnergy[obs5, 2, 11]},
  ChartLegends -> {"z_0", "O_4 (9 sites)", "O_5 (11 sites)"},
  ChartLabels -> {None, Range[0, 11]},
  PlotLabel -> "Normalized Walsh energy by Hamming weight",
  AxesLabel -> {"weight", "energy"},
  ImageSize -> 370
];

evol2000 = CellularAutomaton[30, {{1}, 0}, 2000];
center2000 = evol2000[[All, 2001]];
spinSum2000 = Prepend[Accumulate[1 - 2 center2000[[1 ;; 2000]]], 0];
scoreEval[psi_List, s_Integer, m_Integer] := Module[{bits, idx, oList},
  bits = evol2000[[1 ;; 2000, 2000 ;; 2000 + m + 1]];
  idx = bits . (2^Range[0, m + 1]);
  oList = coboundaryTable[psi, s];
  Prepend[Accumulate[oList[[idx + 1]]], 0]
];
s4 = scoreEval[psi4, 1, 7];
s5 = scoreEval[psi5, 2, 9];
errChecks = {Max[Abs[s4 - spinSum2000]] <= 24, Max[Abs[s5 - 2 spinSum2000]] <= 106};
walkPlot = ListLinePlot[
  {spinSum2000[[1 ;; 401]], s4[[1 ;; 401]], s5[[1 ;; 401]]/2},
  PlotStyle -> {Black, Directive[StandardRed, Dashed], Directive[Blue, Dotted]},
  PlotLegends -> {"center spin", "score4", "score5 / 2"},
  Frame -> True,
  FrameLabel -> {{"Cumulative sum", None}, {"Step t", None}},
  ImageSize -> 370
];
Column[{errChecks, Row[{energyChart, walkPlot}, Spacer[16]]}, Spacings -> 1]
```

Finally, we check the universal sparse degree-raising identity on three gap-3 masks ($S = \{0\}, \{0,3\}, \{0,3,6\}$) and display the spatially and temporally $5$-periodic Rule 30 torus orbit (`torusWords = {13, 21, 22, 26, 11}`), verifying its exact $3/5$ black density and exact 5-step coboundary drift $-S$:

```wl
sparseMinWeight[sites_List] := Module[{k = Length[sites], last = Last[sites], w, lift, tab, ft, nz},
  lift = Append[sites + 1, last + 3];
  w = last + 5;
  tab = Table[
    With[{
      chiS = Times @@ Table[If[BitGet[x, p] == 1, -1, 1], {p, sites}],
      chiL = Times @@ Table[If[BitGet[x, p] == 1, -1, 1], {p, lift}],
      chiLU = Times @@ Table[If[BitXor[BitGet[x, p - 1], BitOr[BitGet[x, p], BitGet[x, p + 1]]] == 1, -1, 1], {p, lift}]
    },
      chiS + (-1)^(k + 1) * 2^(k + 1) * (chiLU - chiL)
    ],
    {x, 0, 2^w - 1}
  ];
  ft = fwht[tab];
  nz = Select[Range[0, 2^w - 1], ft[[# + 1]] != 0 &];
  Min[DigitCount[#, 2, 1] & /@ nz]
];

torusWords = {13, 21, 22, 26, 11};
torusCell[i_, t_] := BitGet[torusWords[[Mod[i, 5] + 1]], Mod[t, 5]];
torusGrid = Table[torusCell[i, t], {t, 0, 4}, {i, 0, 4}];
torusColBlacks = Table[Total[torusGrid[[All, i + 1]]], {i, 0, 4}];
torusDrift4 = Total[Table[
  obs4[[Sum[torusCell[p, t] * 2^(p + 1), {p, -1, 7}] + 1]], {t, 0, 4}
]];
torusDrift5 = Total[Table[
  obs5[[Sum[torusCell[p, t] * 2^(p + 1), {p, -1, 9}] + 1]], {t, 0, 4}
]];

Row[{
  Grid[
    {
      {"Sparse S", "|S|", "Min weight after lift"},
      {"{0}", 1, sparseMinWeight[{0}]},
      {"{0, 3}", 2, sparseMinWeight[{0, 3}]},
      {"{0, 3, 6}", 3, sparseMinWeight[{0, 3, 6}]}
    },
    Frame -> All, Alignment -> Center
  ],
  ArrayPlot[torusGrid, ColorRules -> {0 -> White, 1 -> GrayLevel[0.15]}, Mesh -> True, PlotLabel -> "5x5 torus (3/5 black)", ImageSize -> 150],
  Grid[
    {
      {"Col blacks (per 5)", torusColBlacks},
      {"5-step drift O_4", torusDrift4},
      {"5-step drift O_5", torusDrift5}
    },
    Frame -> All
  ]
}, Spacer[20]]
```

## The idea of the proof

The formalization operates in pure core Lean 4.35.0 on top of `Rule30Prize` and `Rule30Realization`:

1. **Binary decision trees and exact Walsh inversion (`Vec w`).** Functions on $w$ consecutive cells are represented as balanced binary trees `Vec w`. The one-step Rule 30 pullback `pullStep : Vec m -> Vec (m + 2)`, oscillation bounds `minVal`/`maxVal`, fast Walsh–Hadamard transform `fwht`, and low-weight zero checker `allLowZero` are defined structurally. A 10-line induction proves exact Walsh inversion `fullWalshEval (Vec.fwht v) = 2^w * v` and decomposes any low-zero observable into a finite `WalshPoly` supported purely on masks of Hamming weight $\ge d$.

2. **LLL-reduced integer potentials `psi4` and `psi5`.** Solving the Koopman coboundary system $P_{<d}(z_0 + \Psi \circ U - \Psi) = 0$ modulo $2^{255} - 19$ with rational reconstruction, computing the row Hermite normal form of the integer nullspace lattice, applying 260-bit fixed-point LLL reduction with 2-pass Babai rounding, and running pairwise oscillation descent produces exact integer potentials at unit scale $S_4 = 1$ (`osc = 24`, entries in `[-12, 12]`) for $d = 4$ and scale $S_5 = 2$ (`osc = 106`, entries in `[-53, 53]`) for $d = 5$. Kernel evaluation of `allLowZero` via `decide +kernel` verifies that all $130$ and $562$ Walsh coefficients of weight below $4$ and below $5$ vanish, computed over all $2^9 = 512$ and $2^{11} = 2048$ windows respectively, giving `nine_site_order_four_iff_problem2`, `eleven_site_order_five_iff_problem2`, and their high-order correlation sufficiency corollaries.

3. **All-width single-layer no-go (`no_single_layer_order_four_coboundary`).** For any width $m$ and potential $\Psi$ on $[0, m]$, taking the linear combination of Walsh coefficients on the four masks $\{-1\}, \{-1,0\}, \{-1,1\}, \{-1,0,1\}$ (all of weight $\le 3$) extracts $2 z_{-1} \operatorname{spin}(x_0 \lor x_1)$ against $T\Psi$. By left-permutivity of Rule 30, $\sum_{b,c} \operatorname{sum}(\operatorname{pullStepAux}\,u\,b\,c) = 4 \operatorname{sum}(u)$, forcing $\widehat{\Psi}(\{0\}) = 0$ (`order_four_potential_z0_walsh_zero`). For a single-layer potential $\Psi = z_0 g_0(x_1,\dots,x_m)$, this gives $\operatorname{sum}(g_0) = 0$, which kills both $\widehat{T\Psi}(\{0\})$ and $\widehat{\Psi}(\{0\})$ and leaves the nonzero target term $4 \cdot 2^{m+1} S$ at mask $\{0\}$.

4. **Universal sparse monomial degree raising (`sparse_monomial_degree_raising`).** Using $2 z_{(Ux)_{p+1}} = z_p(-1 + z_{p+1} + z_{p+2} + z_{p+1} z_{p+2})$ and $z_{p+2}^2 = 1$, we induct on any site list $S$ with consecutive gaps $\ge 3$ (`Gap3 S`). The tail factor `liftStepPoly (q :: rest)` contributes leading monomial `-chi_(q::rest)` with all remaining terms strictly increasing, supported at sites $\ge q$, and of weight $\ge |q::rest| + 1$; multiplying by `-2 z_{(Ux)_{p+1}}` cancels `+chi_S` and preserves strict monotonicity because $p + 2 < p + 3 \le q$. The companion `adjacent_pair_step_decomposition` expresses $2 z_{(Ux)_{p+1}} z_{(Ux)_{p+2}}$ as four monomials of weight $\ge 2$.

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
rule30Submission = LeanImportString[(*Iconize["Lean source"]*)"import Rule30PrizeKit
import Ruliology.CellularAutomata.Rule30Realization

/-!
# One-step Walsh coboundaries, lifting laws, and finite-window barriers for Rule 30

`Ruliology.CellularAutomata.Rule30Prize.Problem2` asks whether black cells occur with asymptotic
density `1/2` in the center column of Rule 30 started from a single black cell. Problem 2 remains
open. This module proves five results about one-step local coboundaries
`O(x) = S * spin (x 0) + psi (stepRow x) - psi x` for Rule 30:

1. **Nine-site order-4 equivalence (`nine_site_order_four_iff_problem2`):** An explicit integer
   potential `psi4` on `[0, 6]` at unit scale `S = 1` yields a one-step observable on `[-1, 7]`
   (9 sites) whose Walsh-Fourier coefficients vanish on every mask of Hamming weight `< 4`, with
   all-interval telescoping bound `24` and a high-order correlation sufficiency corollary.
2. **Eleven-site order-5 equivalence (`eleven_site_order_five_iff_problem2`):** An explicit integer
   potential `psi5` on `[0, 8]` at scale `S = 2` yields a one-step observable on `[-1, 9]`
   (11 sites) whose Walsh-Fourier coefficients vanish on every mask of Hamming weight `< 5`, with
   all-interval telescoping bound `106` (normalized `53`) and a high-order correlation
   sufficiency corollary.
3. **Single-layer no-go (`no_single_layer_order_four_coboundary`):** For every width `m`, nonzero
   scale `S`, and right-tail function `g0`, no potential of the form `spin (x 0) * g0 (x 1 .. x m)`
   can annihilate all Walsh coefficients of weight `< 4` in `S * spin (x 0) + psi (U x) - psi x`.
4. **Universal sparse monomial degree raising (`sparse_monomial_degree_raising`):** For every
   nonempty site list `S` with consecutive gaps at least `3`, the explicit single-monomial potential
   `(-1)^(|S|+1) * 2^(|S|+1) * chi_{(S+1) union {max S + 3}}` lifts `chi_S` to a finite Walsh
   polynomial supported purely on masks of weight `>= |S| + 1`. An adjacent-pair step decomposition
   (`adjacent_pair_step_decomposition`) is also included.
5. **Finite-window pointwise coboundary barriers (`pointwise_coboundary_density_barriers`):** For
   every window width `m` and local integer potential `psi`, full-line Rule 30 trajectories realize
   both permanently white (density `0`) and permanently black (density `1`) center columns, and an
   explicit spatially and temporally 5-periodic torus trajectory attains exact black density `3/5`
   on every column with exact coboundary drift `-S` per five steps.
-/

namespace Rule30Submission

open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30Realization

/-! ## 1. Binary decision trees, Rule 30 pullback, and exact Walsh-Fourier transforms -/

/-- Spin encoding of a Boolean cell: white (`false`) maps to `1`, black (`true`) to `-1`. -/
def spin (b : Bool) : Int := if b then -1 else 1

/-- One synchronous step of Rule 30 on a bi-infinite configuration. -/
def stepRow (row : Int → Bool) (p : Int) : Bool :=
  rule (row (p - 1)) (row p) (row (p + 1))

/-- Full binary decision tree encoding an integer function on `w` consecutive Boolean cells. -/
inductive Vec : Nat → Type
  | leaf : Int → Vec 0
  | node : {w : Nat} → Vec w → Vec w → Vec (w + 1)

namespace Vec

/-- Evaluate a `Vec w` on the slice `off, off + 1, ..., off + w - 1` of `row`. -/
def eval : {w : Nat} → Vec w → (Int → Bool) → Int → Int
  | 0, .leaf v, _, _ => v
  | _ + 1, .node l r, row, off =>
    if row off then eval r row (off + 1) else eval l row (off + 1)

/-- Minimum leaf value in a `Vec w`. -/
def minVal : {w : Nat} → Vec w → Int
  | 0, .leaf v => v
  | _ + 1, .node l r => min (minVal l) (minVal r)

/-- Maximum leaf value in a `Vec w`. -/
def maxVal : {w : Nat} → Vec w → Int
  | 0, .leaf v => v
  | _ + 1, .node l r => max (maxVal l) (maxVal r)

/-- Sum of all `2 ^ w` leaf values in a `Vec w`. -/
def sum : {w : Nat} → Vec w → Int
  | 0, .leaf v => v
  | _ + 1, .node l r => sum l + sum r

/-- Pointwise addition of two `Vec w` trees. -/
def add : {w : Nat} → Vec w → Vec w → Vec w
  | 0, .leaf a, .leaf b => .leaf (a + b)
  | _ + 1, .node l1 r1, .node l2 r2 => .node (add l1 l2) (add r1 r2)

/-- Pointwise subtraction of two `Vec w` trees. -/
def sub : {w : Nat} → Vec w → Vec w → Vec w
  | 0, .leaf a, .leaf b => .leaf (a - b)
  | _ + 1, .node l1 r1, .node l2 r2 => .node (sub l1 l2) (sub r1 r2)

/-- Pointwise negation of a `Vec w` tree. -/
def neg : {w : Nat} → Vec w → Vec w
  | 0, .leaf a => .leaf (-a)
  | _ + 1, .node l r => .node (neg l) (neg r)

private def butterfly {w : Nat} (fl fr : Vec w) : Vec (w + 1) :=
  .node (add fl fr) (sub fl fr)

/-- Unnormalized fast Walsh-Hadamard transform on a `Vec w`. -/
def fwht : {w : Nat} → Vec w → Vec w
  | 0, .leaf v => .leaf v
  | _ + 1, .node l r => butterfly (fwht l) (fwht r)

theorem minVal_le_eval : {w : Nat} → (v : Vec w) → (row : Int → Bool) → (off : Int) →
    minVal v ≤ eval v row off
  | 0, .leaf _, _, _ => Int.le_refl _
  | _ + 1, .node l r, row, off => by
    simp only [minVal, eval]
    cases row off
    · exact Int.le_trans (Int.min_le_left _ _) (minVal_le_eval l row (off + 1))
    · exact Int.le_trans (Int.min_le_right _ _) (minVal_le_eval r row (off + 1))

theorem eval_le_maxVal : {w : Nat} → (v : Vec w) → (row : Int → Bool) → (off : Int) →
    eval v row off ≤ maxVal v
  | 0, .leaf _, _, _ => Int.le_refl _
  | _ + 1, .node l r, row, off => by
    simp only [maxVal, eval]
    cases row off
    · exact Int.le_trans (eval_le_maxVal l row (off + 1)) (Int.le_max_left _ _)
    · exact Int.le_trans (eval_le_maxVal r row (off + 1)) (Int.le_max_right _ _)

theorem eval_add : {w : Nat} → (u v : Vec w) → (row : Int → Bool) → (off : Int) →
    eval (add u v) row off = eval u row off + eval v row off
  | 0, .leaf _, .leaf _, _, _ => rfl
  | _ + 1, .node l1 r1, .node l2 r2, row, off => by
    simp only [add, eval]
    cases row off
    · exact eval_add l1 l2 row (off + 1)
    · exact eval_add r1 r2 row (off + 1)

theorem eval_sub : {w : Nat} → (u v : Vec w) → (row : Int → Bool) → (off : Int) →
    eval (sub u v) row off = eval u row off - eval v row off
  | 0, .leaf _, .leaf _, _, _ => rfl
  | _ + 1, .node l1 r1, .node l2 r2, row, off => by
    simp only [sub, eval]
    cases row off
    · exact eval_sub l1 l2 row (off + 1)
    · exact eval_sub r1 r2 row (off + 1)

theorem eval_neg : {w : Nat} → (v : Vec w) → (row : Int → Bool) → (off : Int) →
    eval (neg v) row off = -eval v row off
  | 0, .leaf _, _, _ => rfl
  | _ + 1, .node l r, row, off => by
    simp only [neg, eval]
    cases row off
    · exact eval_neg l row (off + 1)
    · exact eval_neg r row (off + 1)

end Vec

private def padRight : {w : Nat} → Vec w → Vec (w + 1)
  | 0, .leaf v => .node (.leaf v) (.leaf v)
  | _ + 1, .node l r => .node (padRight l) (padRight r)

private theorem eval_padRight : {w : Nat} → (v : Vec w) → (row : Int → Bool) → (off : Int) →
    Vec.eval (padRight v) row off = Vec.eval v row off
  | 0, .leaf _, row, off => by
    simp only [padRight, Vec.eval]
    cases row off <;> rfl
  | _ + 1, .node l r, row, off => by
    simp only [padRight, Vec.eval]
    cases row off
    · exact eval_padRight l row (off + 1)
    · exact eval_padRight r row (off + 1)

private def padLeft {w : Nat} (v : Vec w) : Vec (w + 1) := .node v v

private theorem eval_padLeft {w : Nat} (v : Vec w) (row : Int → Bool) (off : Int) :
    Vec.eval (padLeft v) row off = Vec.eval v row (off + 1) := by
  simp only [padLeft, Vec.eval]
  cases row off <;> rfl

private def constVec : (w : Nat) → Int → Vec w
  | 0, c => .leaf c
  | w + 1, c => .node (constVec w c) (constVec w c)

private theorem eval_constVec : (w : Nat) → (c : Int) → (row : Int → Bool) → (off : Int) →
    Vec.eval (constVec w c) row off = c
  | 0, _, _, _ => rfl
  | w + 1, c, row, off => by
    simp only [constVec, Vec.eval]
    cases row off <;> exact eval_constVec w c row (off + 1)

private def spin0Vec (S : Int) (m : Nat) : Vec (m + 2) :=
  padLeft (.node (constVec m S) (constVec m (-S)))

private theorem eval_spin0Vec (S : Int) (m : Nat) (row : Int → Bool) :
    Vec.eval (spin0Vec S m) row (-1) = S * spin (row 0) := by
  rw [spin0Vec, eval_padLeft, show (-1 : Int) + 1 = 0 by omega]
  simp only [Vec.eval, spin]
  cases row 0
  · simp only [Bool.false_eq_true, ↓reduceIte, show (0 : Int) + 1 = 1 by omega, eval_constVec, Int.mul_one]
  · simp only [↓reduceIte, show (0 : Int) + 1 = 1 by omega, eval_constVec, Int.mul_neg, Int.mul_one]

private def pullStepAux : {m : Nat} → Vec m → Bool → Bool → Vec m
  | 0, .leaf v, _, _ => .leaf v
  | _ + 1, .node l r, a, b =>
    .node
      (pullStepAux (if rule a b false then r else l) b false)
      (pullStepAux (if rule a b true then r else l) b true)

private theorem eval_pullStepAux : {m : Nat} → (psi : Vec m) → (row : Int → Bool) → (off : Int) →
    Vec.eval (pullStepAux psi (row (off - 1)) (row off)) row (off + 1) =
      Vec.eval psi (stepRow row) off
  | 0, .leaf _, _, _ => rfl
  | _ + 1, .node l r, row, off => by
    simp only [pullStepAux, Vec.eval, stepRow]
    by_cases h : row (off + 1) = true
    · simp only [h, ↓reduceIte]
      have ih := eval_pullStepAux (if rule (row (off - 1)) (row off) true then r else l) row (off + 1)
      rw [show off + 1 - 1 = off by omega, h] at ih
      rw [ih]
      cases hr : rule (row (off - 1)) (row off) true <;> simp
    · have hf : row (off + 1) = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have ih := eval_pullStepAux (if rule (row (off - 1)) (row off) false then r else l) row (off + 1)
      rw [show off + 1 - 1 = off by omega, hf] at ih
      rw [ih]
      cases hr : rule (row (off - 1)) (row off) false <;> simp

private def pullStep {m : Nat} (psi : Vec m) : Vec (m + 2) :=
  .node
    (.node (pullStepAux psi false false) (pullStepAux psi false true))
    (.node (pullStepAux psi true false) (pullStepAux psi true true))

private theorem eval_pullStep {m : Nat} (psi : Vec m) (row : Int → Bool) :
    Vec.eval (pullStep psi) row (-1) = Vec.eval psi (stepRow row) 0 := by
  simp only [pullStep, Vec.eval]
  cases hm : row (-1) <;> cases h0 : row 0
  · have h := eval_pullStepAux psi row 0
    rw [show (0 : Int) - 1 = -1 by omega, hm, h0] at h
    simpa [show (-1 : Int) + 1 = 0 by omega, h0] using h
  · have h := eval_pullStepAux psi row 0
    rw [show (0 : Int) - 1 = -1 by omega, hm, h0] at h
    simpa [show (-1 : Int) + 1 = 0 by omega, h0] using h
  · have h := eval_pullStepAux psi row 0
    rw [show (0 : Int) - 1 = -1 by omega, hm, h0] at h
    simpa [show (-1 : Int) + 1 = 0 by omega, h0] using h
  · have h := eval_pullStepAux psi row 0
    rw [show (0 : Int) - 1 = -1 by omega, hm, h0] at h
    simpa [show (-1 : Int) + 1 = 0 by omega, h0] using h

/-- One-step coboundary observable `S * spin (x 0) + psi (stepRow x) - psi x` on `[-1, m]`. -/
def coboundaryVec {m : Nat} (S : Int) (psi : Vec m) : Vec (m + 2) :=
  Vec.sub (Vec.add (spin0Vec S m) (pullStep psi)) (padLeft (padRight psi))

theorem eval_coboundaryVec {m : Nat} (S : Int) (psi : Vec m) (row : Int → Bool) :
    Vec.eval (coboundaryVec S psi) row (-1) =
      S * spin (row 0) + Vec.eval psi (stepRow row) 0 - Vec.eval psi row 0 := by
  rw [coboundaryVec, Vec.eval_sub, Vec.eval_add, eval_spin0Vec, eval_pullStep,
    eval_padLeft, show (-1 : Int) + 1 = 0 by omega, eval_padRight]

/-- Number of sites in `[off, off + w)` selected by `mask`. -/
def maskWeight : (w : Nat) → (Int → Bool) → Int → Nat
  | 0, _, _ => 0
  | w + 1, mask, off => (if mask off then 1 else 0) + maskWeight w mask (off + 1)

/-- Unnormalized Walsh-Fourier coefficient `sum_{x in {0,1}^w} chi_mask(x) * v(x)`. -/
def walshInner : {w : Nat} → Vec w → (Int → Bool) → Int → Int
  | 0, .leaf v, _, _ => v
  | _ + 1, .node l r, mask, off =>
    walshInner l mask (off + 1) +
      (if mask off then -1 else 1) * walshInner r mask (off + 1)

theorem eval_fwht_eq_walshInner : {w : Nat} → (v : Vec w) → (mask : Int → Bool) → (off : Int) →
    Vec.eval (Vec.fwht v) mask off = walshInner v mask off
  | 0, .leaf _, _, _ => rfl
  | _ + 1, .node l r, mask, off => by
    simp only [Vec.fwht, Vec.butterfly, Vec.eval, walshInner]
    cases hm : mask off
    · rw [Vec.eval_add, eval_fwht_eq_walshInner l mask (off + 1),
        eval_fwht_eq_walshInner r mask (off + 1)]
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · rw [Vec.eval_sub, eval_fwht_eq_walshInner l mask (off + 1),
        eval_fwht_eq_walshInner r mask (off + 1)]
      simp only [↓reduceIte]; omega

/-- Check that every entry of a Walsh-Hadamard tree at Hamming weight strictly below `d` is `0`. -/
def allLowZero : Nat → {w : Nat} → Vec w → Bool
  | 0, _, _ => true
  | _ + 1, 0, .leaf v => v == 0
  | d + 1, _ + 1, .node l r => allLowZero (d + 1) l && allLowZero d r

private theorem eval_eq_zero_of_allLowZero : (d : Nat) → {w : Nat} → (f : Vec w) →
    (mask : Int → Bool) → (off : Int) →
    allLowZero d f = true → maskWeight w mask off < d → Vec.eval f mask off = 0
  | 0, _, _, _, _, _, hlt => by omega
  | _ + 1, 0, .leaf v, _, _, hall, _ => by
    simpa [allLowZero, Vec.eval] using hall
  | d + 1, _ + 1, .node l r, mask, off, hall, hlt => by
    simp only [allLowZero, Bool.and_eq_true] at hall
    simp only [Vec.eval, maskWeight] at hlt ⊢
    cases hm : mask off
    · simp only [hm, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hlt ⊢
      exact eval_eq_zero_of_allLowZero (d + 1) l mask (off + 1) hall.1 hlt
    · simp only [hm, ↓reduceIte] at hlt ⊢
      exact eval_eq_zero_of_allLowZero d r mask (off + 1) hall.2 (by omega)

theorem walshInner_eq_zero_of_allLowZero {w d : Nat} (v : Vec w)
    (hall : allLowZero d (Vec.fwht v) = true) (mask : Int → Bool) (off : Int)
    (hw : maskWeight w mask off < d) : walshInner v mask off = 0 := by
  rw [← eval_fwht_eq_walshInner]
  exact eval_eq_zero_of_allLowZero d (Vec.fwht v) mask off hall hw

/-! ## 2. Exact Walsh inversion and finite correlation polynomials -/

/-- Product of `spin (row p)` over a list of site indices. -/
def spinProd (sites : List Int) (row : Int → Bool) : Int :=
  sites.foldr (fun p acc => spin (row p) * acc) 1

/-- Finite linear combination of spin products. -/
abbrev WalshPoly := List (Int × List Int)

/-- Evaluate a `WalshPoly` on a configuration `row`. -/
def WalshPoly.eval (P : WalshPoly) (row : Int → Bool) : Int :=
  P.foldr (fun t acc => t.1 * spinProd t.2 row + acc) 0

private theorem eval_walshPoly_append (P Q : WalshPoly) (row : Int → Bool) :
    WalshPoly.eval (P ++ Q) row = WalshPoly.eval P row + WalshPoly.eval Q row := by
  induction P with
  | nil => simp [WalshPoly.eval]
  | cons t rest ih =>
    simp only [List.cons_append, WalshPoly.eval, List.foldr_cons] at ih ⊢
    omega

private theorem eval_walshPoly_map_cons (p : Int) (P : WalshPoly) (row : Int → Bool) :
    WalshPoly.eval (P.map (fun t => (t.1, p :: t.2))) row =
      spin (row p) * WalshPoly.eval P row := by
  induction P with
  | nil => simp [WalshPoly.eval]
  | cons t rest ih =>
    simp only [List.map_cons, WalshPoly.eval, List.foldr_cons] at ih ⊢
    rw [ih]
    have hsp : spinProd (p :: t.2) row = spin (row p) * spinProd t.2 row := rfl
    rw [hsp]
    grind

/-- Strictly increasing list of integer site indices. -/
def StrictlyIncreasing : List Int → Prop
  | [] => True
  | [_] => True
  | p :: q :: rest => p < q ∧ StrictlyIncreasing (q :: rest)

private theorem strictlyIncreasing_cons_of_bounds {p : Int} {s : List Int}
    (hs : StrictlyIncreasing s) (hb : ∀ q ∈ s, p < q) : StrictlyIncreasing (p :: s) := by
  cases s with
  | nil => trivial
  | cons q rest => exact ⟨hb q (by simp), hs⟩

/-- Every monomial in `P` has strictly increasing sites and Hamming weight at least `d`. -/
def PureOrderAtLeast (d : Nat) (P : WalshPoly) : Prop :=
  ∀ t ∈ P, StrictlyIncreasing t.2 ∧ d ≤ t.2.length

private def fullWalshEval : {w : Nat} → Vec w → (Int → Bool) → Int → Int
  | 0, .leaf v, _, _ => v
  | _ + 1, .node l r, row, off =>
    fullWalshEval l row (off + 1) + spin (row off) * fullWalshEval r row (off + 1)

private theorem fullWalshEval_add : {w : Nat} → (u v : Vec w) → (row : Int → Bool) → (off : Int) →
    fullWalshEval (Vec.add u v) row off = fullWalshEval u row off + fullWalshEval v row off
  | 0, .leaf _, .leaf _, _, _ => rfl
  | _ + 1, .node l1 r1, .node l2 r2, row, off => by
    simp only [Vec.add, fullWalshEval, fullWalshEval_add l1 l2, fullWalshEval_add r1 r2]
    grind

private theorem fullWalshEval_sub : {w : Nat} → (u v : Vec w) → (row : Int → Bool) → (off : Int) →
    fullWalshEval (Vec.sub u v) row off = fullWalshEval u row off - fullWalshEval v row off
  | 0, .leaf _, .leaf _, _, _ => rfl
  | _ + 1, .node l1 r1, .node l2 r2, row, off => by
    simp only [Vec.sub, fullWalshEval, fullWalshEval_sub l1 l2, fullWalshEval_sub r1 r2]
    grind

private theorem fullWalshEval_fwht : {w : Nat} → (v : Vec w) → (row : Int → Bool) → (off : Int) →
    fullWalshEval (Vec.fwht v) row off = (2 : Int) ^ w * Vec.eval v row off
  | 0, .leaf _, _, _ => by simp [Vec.fwht, fullWalshEval, Vec.eval]
  | w + 1, .node l r, row, off => by
    simp only [Vec.fwht, Vec.butterfly, fullWalshEval, fullWalshEval_add, fullWalshEval_sub,
      fullWalshEval_fwht l, fullWalshEval_fwht r, Vec.eval, spin, Int.pow_succ]
    cases row off <;> grind

private def highOrderWalshSum : Nat → {w : Nat} → Vec w → (Int → Bool) → Int → Int
  | 0, _, f, row, off => fullWalshEval f row off
  | _ + 1, 0, .leaf _, _, _ => 0
  | d + 1, _ + 1, .node l r, row, off =>
    highOrderWalshSum (d + 1) l row (off + 1) +
      spin (row off) * highOrderWalshSum d r row (off + 1)

private theorem highOrderWalshSum_eq_full_of_allLowZero :
    (d : Nat) → {w : Nat} → (f : Vec w) → (row : Int → Bool) → (off : Int) →
    allLowZero d f = true → highOrderWalshSum d f row off = fullWalshEval f row off
  | 0, _, f, row, off, _ => by simp [highOrderWalshSum]
  | _ + 1, 0, .leaf v, _, _, hall => by
    have hv : v = 0 := by simpa [allLowZero] using hall
    simp [highOrderWalshSum, fullWalshEval, hv]
  | d + 1, _ + 1, .node l r, row, off, hall => by
    simp only [allLowZero, Bool.and_eq_true] at hall
    simp only [highOrderWalshSum, fullWalshEval]
    rw [highOrderWalshSum_eq_full_of_allLowZero (d + 1) l row (off + 1) hall.1,
      highOrderWalshSum_eq_full_of_allLowZero d r row (off + 1) hall.2]

/-- Extract the monomials of Hamming weight at least `d` from a Walsh-Hadamard tree `f`. -/
def walshCoeffList : Nat → {w : Nat} → Vec w → Int → WalshPoly
  | 0, 0, .leaf v, _ => [(v, [])]
  | 0, _ + 1, .node l r, off =>
    walshCoeffList 0 l (off + 1) ++
      (walshCoeffList 0 r (off + 1)).map (fun t => (t.1, off :: t.2))
  | _ + 1, 0, .leaf _, _ => []
  | d + 1, _ + 1, .node l r, off =>
    walshCoeffList (d + 1) l (off + 1) ++
      (walshCoeffList d r (off + 1)).map (fun t => (t.1, off :: t.2))

private theorem eval_walshCoeffList :
    (d : Nat) → {w : Nat} → (f : Vec w) → (row : Int → Bool) → (off : Int) →
    WalshPoly.eval (walshCoeffList d f off) row = highOrderWalshSum d f row off
  | 0, 0, .leaf v, _, _ => by simp [walshCoeffList, WalshPoly.eval, spinProd, highOrderWalshSum, fullWalshEval]
  | 0, _ + 1, .node l r, row, off => by
    rw [walshCoeffList, eval_walshPoly_append, eval_walshPoly_map_cons,
      eval_walshCoeffList 0 l row (off + 1), eval_walshCoeffList 0 r row (off + 1)]
    simp [highOrderWalshSum, fullWalshEval]
  | _ + 1, 0, .leaf _, _, _ => by simp [walshCoeffList, WalshPoly.eval, highOrderWalshSum]
  | d + 1, _ + 1, .node l r, row, off => by
    rw [walshCoeffList, eval_walshPoly_append, eval_walshPoly_map_cons,
      eval_walshCoeffList (d + 1) l row (off + 1), eval_walshCoeffList d r row (off + 1)]
    rfl

private theorem mem_walshCoeffList_spec :
    (d : Nat) → {w : Nat} → (f : Vec w) → (off : Int) → (t : Int × List Int) →
    t ∈ walshCoeffList d f off →
    StrictlyIncreasing t.2 ∧ d ≤ t.2.length ∧ t.2.length ≤ w ∧
      ∀ p ∈ t.2, off ≤ p ∧ p < off + w
  | 0, 0, .leaf _, _, t, ht => by
    simp [walshCoeffList] at ht
    subst ht
    simp [StrictlyIncreasing]
  | 0, w + 1, .node l r, off, t, ht => by
    rw [walshCoeffList, List.mem_append] at ht
    rcases ht with hl | hr
    · obtain ⟨hinc, _, hlen, hbd⟩ := mem_walshCoeffList_spec 0 l (off + 1) t hl
      exact ⟨hinc, Nat.zero_le _, by omega, fun p hp => by have := hbd p hp; omega⟩
    · rw [List.mem_map] at hr
      obtain ⟨t', ht', rfl⟩ := hr
      obtain ⟨hinc, _, hlen, hbd⟩ := mem_walshCoeffList_spec 0 r (off + 1) t' ht'
      refine ⟨strictlyIncreasing_cons_of_bounds hinc (fun q hq => by have := hbd q hq; omega),
        Nat.zero_le _, by simp; omega, fun p hp => ?_⟩
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · omega
      · have := hbd p hp'; omega
  | _ + 1, 0, .leaf _, _, _, ht => by simp [walshCoeffList] at ht
  | d + 1, w + 1, .node l r, off, t, ht => by
    rw [walshCoeffList, List.mem_append] at ht
    rcases ht with hl | hr
    · obtain ⟨hinc, hlo, hhi, hbd⟩ := mem_walshCoeffList_spec (d + 1) l (off + 1) t hl
      exact ⟨hinc, hlo, by omega, fun p hp => by have := hbd p hp; omega⟩
    · rw [List.mem_map] at hr
      obtain ⟨t', ht', rfl⟩ := hr
      obtain ⟨hinc, hlo, hhi, hbd⟩ := mem_walshCoeffList_spec d r (off + 1) t' ht'
      refine ⟨strictlyIncreasing_cons_of_bounds hinc (fun q hq => by have := hbd q hq; omega),
        by simp; omega, by simp; omega, fun p hp => ?_⟩
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · omega
      · have := hbd p hp'; omega

/-! ## 3. Telescoping sums, `Problem2` equivalence, and correlation sufficiency -/

/-- Partial sum `sum_{k < n} f (s + k)`. -/
def intervalSum (f : Nat → Int) (s : Nat) : Nat → Int
  | 0 => 0
  | n + 1 => intervalSum f s n + f (s + n)

/-- Partial sum of `spin (c (s + k))` over `k < n`. -/
def spinSum (c : Nat → Bool) (s n : Nat) : Int :=
  intervalSum (fun t => spin (c t)) s n

/-- Partial sum of a one-step coboundary observable along the trajectory starting from `x`. -/
def trajCoboundarySum {m : Nat} (S : Int) (psi : Vec m) (x : Int → Bool) (s n : Nat) : Int :=
  intervalSum (fun t => Vec.eval (coboundaryVec S psi) (evol x t) (-1)) s n

/-- A score sequence `score` is `o(n)` on initial intervals `[0, n)`. -/
def ScoreLittleO (score : Nat → Nat → Int) : Prop :=
  ∀ k : Nat, 0 < k → ∃ N : Nat, ∀ n : Nat, N ≤ n → k * (score 0 n).natAbs ≤ n

private theorem cell_eq_evol_seed : ∀ (t : Nat) (p : Int), cell t p = evol (cell 0) t p
  | 0, _ => rfl
  | t + 1, p => by
    show rule (cell t (p - 1)) (cell t p) (cell t (p + 1)) =
      rule (evol (cell 0) t (p - 1)) (evol (cell 0) t p) (evol (cell 0) t (p + 1))
    rw [cell_eq_evol_seed t (p - 1), cell_eq_evol_seed t p, cell_eq_evol_seed t (p + 1)]

theorem trajCoboundarySum_telescope {m : Nat} (S : Int) (psi : Vec m) (x : Int → Bool) (s n : Nat) :
    trajCoboundarySum S psi x s n =
      S * spinSum (fun t => evol x t 0) s n +
        Vec.eval psi (evol x (s + n)) 0 - Vec.eval psi (evol x s) 0 := by
  induction n with
  | zero =>
    simp [trajCoboundarySum, spinSum, intervalSum]
  | succ n ih =>
    simp only [trajCoboundarySum, spinSum, intervalSum] at ih ⊢
    rw [ih, eval_coboundaryVec]
    have hstep : stepRow (evol x (s + n)) = evol x (s + (n + 1)) := by
      funext p
      rw [show s + (n + 1) = (s + n) + 1 by omega]
      rfl
    rw [hstep]
    grind

theorem trajCoboundarySum_bound {m : Nat} (S : Int) (psi : Vec m) (x : Int → Bool) (s n : Nat) :
    (trajCoboundarySum S psi x s n - S * spinSum (fun t => evol x t 0) s n).natAbs ≤
      (Vec.maxVal psi - Vec.minVal psi).toNat := by
  rw [trajCoboundarySum_telescope]
  have h1 := Vec.minVal_le_eval psi (evol x (s + n)) 0
  have h2 := Vec.eval_le_maxVal psi (evol x (s + n)) 0
  have h3 := Vec.minVal_le_eval psi (evol x s) 0
  have h4 := Vec.eval_le_maxVal psi (evol x s) 0
  omega

private theorem spinSum_center_eq (n : Nat) :
    spinSum center 0 n = (n : Int) - 2 * (blackCount n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [spinSum, intervalSum, Nat.zero_add, blackCount, List.range_succ,
      List.filter_append, List.length_append] at ih ⊢
    rw [ih]
    cases hc : center n <;> simp [spin, hc] <;> omega

/-- For every width `m`, positive scale `S`, and potential `psi`, `Problem2` holds if and only if
the coboundary score along the single-seed trajectory is `o(n)`. -/
theorem scoreLittleO_iff_problem2_of_coboundary {m S : Nat} (hS : 0 < S) (psi : Vec m) :
    ScoreLittleO (trajCoboundarySum (S : Int) psi (cell 0)) ↔ Problem2 := by
  let C : Nat := (Vec.maxVal psi - Vec.minVal psi).toNat
  have hbd : ∀ n : Nat,
      (trajCoboundarySum (S : Int) psi (cell 0) 0 n - (S : Int) * spinSum center 0 n).natAbs ≤ C := by
    intro n
    have h := trajCoboundarySum_bound (S : Int) psi (cell 0) 0 n
    have heq : spinSum (fun t => evol (cell 0) t 0) 0 n = spinSum center 0 n := by
      congr 1
      funext t
      rw [← cell_eq_evol_seed t 0]
      rfl
    rwa [heq] at h
  have hdiff : ∀ n : Nat,
      (spinSum center 0 n).natAbs = (2 * (blackCount n : Int) - (n : Int)).natAbs := by
    intro n
    rw [spinSum_center_eq]
    omega
  constructor
  · intro h k hk
    obtain ⟨N0, hN0⟩ := h (2 * k) (by omega)
    refine ⟨max N0 (2 * k * C), fun n hn => ?_⟩
    have h1 := hN0 n (by omega)
    have h2 := hbd n
    have htri : S * (spinSum center 0 n).natAbs ≤
        (trajCoboundarySum (S : Int) psi (cell 0) 0 n).natAbs + C := by
      have : ((S : Int) * spinSum center 0 n).natAbs = S * (spinSum center 0 n).natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
      omega
    have hmul : k * (S * (spinSum center 0 n).natAbs) ≤ k * (trajCoboundarySum (S : Int) psi (cell 0) 0 n).natAbs + k * C := by
      calc k * (S * (spinSum center 0 n).natAbs)
          ≤ k * ((trajCoboundarySum (S : Int) psi (cell 0) 0 n).natAbs + C) := Nat.mul_le_mul_left k htri
        _ = k * (trajCoboundarySum (S : Int) psi (cell 0) 0 n).natAbs + k * C := Nat.mul_add ..
    have hSge : k * (spinSum center 0 n).natAbs ≤ k * (S * (spinSum center 0 n).natAbs) := by
      have := Nat.le_mul_of_pos_left (spinSum center 0 n).natAbs hS
      exact Nat.mul_le_mul_left k this
    have hhalf1 : 2 * (k * (trajCoboundarySum (S : Int) psi (cell 0) 0 n).natAbs) ≤ n := by
      simpa [Nat.mul_assoc] using h1
    have hhalf2 : 2 * (k * C) ≤ n := by
      have : 2 * k * C ≤ n := by omega
      simpa [Nat.mul_assoc] using this
    rw [← hdiff n]
    omega
  · intro h k hk
    obtain ⟨N0, hN0⟩ := h (2 * k * S) (Nat.mul_pos (Nat.mul_pos (by decide) hk) hS)
    refine ⟨max N0 (2 * k * C), fun n hn => ?_⟩
    have h1 := hN0 n (by omega)
    have h2 := hbd n
    have htri : (trajCoboundarySum (S : Int) psi (cell 0) 0 n).natAbs ≤
        S * (spinSum center 0 n).natAbs + C := by
      have : ((S : Int) * spinSum center 0 n).natAbs = S * (spinSum center 0 n).natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
      omega
    have hmul : k * (trajCoboundarySum (S : Int) psi (cell 0) 0 n).natAbs ≤
        k * S * (spinSum center 0 n).natAbs + k * C := by
      calc k * (trajCoboundarySum (S : Int) psi (cell 0) 0 n).natAbs
          ≤ k * (S * (spinSum center 0 n).natAbs + C) := Nat.mul_le_mul_left k htri
        _ = k * S * (spinSum center 0 n).natAbs + k * C := by rw [Nat.mul_add, Nat.mul_assoc]
    have hhalf1 : 2 * (k * S * (spinSum center 0 n).natAbs) ≤ n := by
      rw [hdiff n]
      simpa [Nat.mul_assoc] using h1
    have hhalf2 : 2 * (k * C) ≤ n := by
      have : 2 * k * C ≤ n := by omega
      simpa [Nat.mul_assoc] using this
    omega

private def polyL1 : WalshPoly → Nat
  | [] => 0
  | (c, _) :: rest => c.natAbs + polyL1 rest

private theorem intervalSum_walshPoly_le (P : WalshPoly) (n : Nat) :
    (intervalSum (fun t => WalshPoly.eval P (cell t)) 0 n).natAbs ≤
      polyL1 P * P.foldr (fun t acc => max (intervalSum (fun k => spinProd t.2 (cell k)) 0 n).natAbs acc) 0 := by
  induction P with
  | nil =>
    have h0 : ∀ k, intervalSum (fun _ => (0 : Int)) 0 k = 0 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => simp [intervalSum, ih]
    simp [WalshPoly.eval, polyL1, h0]
  | cons t rest ih =>
    have hsplit : ∀ k, intervalSum (fun j => WalshPoly.eval (t :: rest) (cell j)) 0 k =
        t.1 * intervalSum (fun j => spinProd t.2 (cell j)) 0 k +
          intervalSum (fun j => WalshPoly.eval rest (cell j)) 0 k := by
      intro k
      induction k with
      | zero => simp [intervalSum]
      | succ k ihk =>
        have hstep : WalshPoly.eval (t :: rest) (cell (0 + k)) =
            t.1 * spinProd t.2 (cell (0 + k)) + WalshPoly.eval rest (cell (0 + k)) := rfl
        simp only [intervalSum] at ihk ⊢
        rw [ihk, hstep]
        grind
    rw [hsplit n]
    have hhead : (t.1 * intervalSum (fun k => spinProd t.2 (cell k)) 0 n).natAbs =
        t.1.natAbs * (intervalSum (fun k => spinProd t.2 (cell k)) 0 n).natAbs :=
      Int.natAbs_mul _ _
    let M1 := (intervalSum (fun k => spinProd t.2 (cell k)) 0 n).natAbs
    let M2 := rest.foldr (fun u acc => max (intervalSum (fun k => spinProd u.2 (cell k)) 0 n).natAbs acc) 0
    have hM1 : M1 ≤ max M1 M2 := Nat.le_max_left M1 M2
    have hM2 : M2 ≤ max M1 M2 := Nat.le_max_right M1 M2
    have hbound1 : t.1.natAbs * M1 ≤ t.1.natAbs * max M1 M2 := Nat.mul_le_mul_left _ hM1
    have hbound2 : polyL1 rest * M2 ≤ polyL1 rest * max M1 M2 := Nat.mul_le_mul_left _ hM2
    change (t.1 * intervalSum (fun k => spinProd t.2 (cell k)) 0 n +
        intervalSum (fun k => WalshPoly.eval rest (cell k)) 0 n).natAbs ≤
      (t.1.natAbs + polyL1 rest) * max M1 M2
    rw [Nat.add_mul]
    have htri := Int.natAbs_add_le
      (t.1 * intervalSum (fun k => spinProd t.2 (cell k)) 0 n)
      (intervalSum (fun k => WalshPoly.eval rest (cell k)) 0 n)
    rw [hhead] at htri
    exact Nat.le_trans htri (Nat.add_le_add hbound1 (Nat.le_trans ih hbound2))

/-- If all Walsh coefficients of weight `< d` vanish for `coboundaryVec S psi` and every spatial
spin product of weight `d` to `m + 2` on `[-1, m]` sums to `o(n)`, then `Problem2` holds. -/
theorem problem2_of_coboundary_correlations {m S d : Nat} (hS : 0 < S) (psi : Vec m)
    (hall : allLowZero d (Vec.fwht (coboundaryVec (S : Int) psi)) = true)
    (hcorr : ∀ A : List Int, StrictlyIncreasing A → d ≤ A.length → A.length ≤ m + 2 →
      (∀ p ∈ A, (-1 : Int) ≤ p ∧ p < (-1 : Int) + (m + 2 : Nat)) →
      ∀ k : Nat, 0 < k → ∃ N : Nat, ∀ n : Nat, N ≤ n →
        k * (intervalSum (fun t => spinProd A (cell t)) 0 n).natAbs ≤ n) :
    Problem2 := by
  rw [← scoreLittleO_iff_problem2_of_coboundary hS psi]
  intro k hk
  let P := walshCoeffList d (Vec.fwht (coboundaryVec (S : Int) psi)) (-1)
  have hsum : ∀ n : Nat,
      intervalSum (fun t => WalshPoly.eval P (cell t)) 0 n =
        (2 : Int) ^ (m + 2) * trajCoboundarySum (S : Int) psi (cell 0) 0 n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [intervalSum, Nat.zero_add, trajCoboundarySum] at ih ⊢
      rw [ih, eval_walshCoeffList,
        highOrderWalshSum_eq_full_of_allLowZero d _ _ (-1) hall,
        fullWalshEval_fwht]
      have hrow : cell n = evol (cell 0) n := funext (cell_eq_evol_seed n)
      rw [hrow]
      grind
  have hall_list : ∀ Q : WalshPoly,
      (∀ t ∈ Q, StrictlyIncreasing t.2 ∧ d ≤ t.2.length ∧ t.2.length ≤ m + 2 ∧
        ∀ p ∈ t.2, (-1 : Int) ≤ p ∧ p < (-1 : Int) + (m + 2 : Nat)) →
      ∃ N : Nat, ∀ n : Nat, N ≤ n →
        k * polyL1 P * Q.foldr (fun t acc => max (intervalSum (fun j => spinProd t.2 (cell j)) 0 n).natAbs acc) 0 ≤ n := by
    intro Q
    induction Q with
    | nil =>
      intro _
      exact ⟨0, fun n _ => by simp⟩
    | cons t rest ih =>
      intro hQ
      have ht := hQ t (by simp)
      obtain ⟨N1, hN1⟩ := hcorr t.2 ht.1 ht.2.1 ht.2.2.1 ht.2.2.2 (max 1 (k * polyL1 P)) (by omega)
      obtain ⟨N2, hN2⟩ := ih (fun u hu => hQ u (by simp [hu]))
      refine ⟨max N1 N2, fun n hn => ?_⟩
      simp only [List.foldr_cons]
      rw [← Nat.mul_max_mul_left]
      have h1 : k * polyL1 P * (intervalSum (fun j => spinProd t.2 (cell j)) 0 n).natAbs ≤ n :=
        Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)) (hN1 n (by omega))
      exact Nat.max_le.mpr ⟨h1, hN2 n (by omega)⟩
  obtain ⟨N, hN⟩ := hall_list P (fun t ht => mem_walshCoeffList_spec d _ (-1) t ht)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := intervalSum_walshPoly_le P n
  rw [hsum n, Int.natAbs_mul] at h1
  have hpow : 1 ≤ ((2 : Int) ^ (m + 2)).natAbs := by
    have hp : (1 : Int) ≤ (2 : Int) ^ (m + 2) := by
      have : (0 : Int) < (2 : Int) ^ (m + 2) := Int.pow_pos (by decide)
      omega
    omega
  have hle : (trajCoboundarySum (S : Int) psi (cell 0) 0 n).natAbs ≤
      ((2 : Int) ^ (m + 2)).natAbs * (trajCoboundarySum (S : Int) psi (cell 0) 0 n).natAbs :=
    Nat.le_mul_of_pos_left _ hpow
  calc k * (trajCoboundarySum (S : Int) psi (cell 0) 0 n).natAbs
      ≤ k * (polyL1 P * P.foldr (fun t acc => max (intervalSum (fun j => spinProd t.2 (cell j)) 0 n).natAbs acc) 0) :=
        Nat.mul_le_mul_left k (Nat.le_trans hle h1)
    _ = k * polyL1 P * P.foldr (fun t acc => max (intervalSum (fun j => spinProd t.2 (cell j)) 0 n).natAbs acc) 0 := by
        rw [Nat.mul_assoc]
    _ ≤ n := hN n hn

/-! ## 4. Nine-site order-4 and eleven-site order-5 one-step coboundaries -/

/-- LLL-reduced 7-site integer potential on `[0, 6]` for the 9-site order-4 coboundary. -/
def psi4 : Vec 7 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.leaf (-1)) (.leaf (-4))) (.node (.leaf 2) (.leaf 5)))
            (.node (.node (.leaf 5) (.leaf (-6))) (.node (.leaf 5) (.leaf 0))))
          (.node
            (.node (.node (.leaf (-2)) (.leaf 1)) (.node (.leaf (-1)) (.leaf (-2))))
            (.node (.node (.leaf (-11)) (.leaf 4)) (.node (.leaf (-5)) (.leaf 2)))))
        (.node
          (.node
            (.node (.node (.leaf 0) (.leaf 3)) (.node (.leaf (-7)) (.leaf 12)))
            (.node (.node (.leaf (-2)) (.leaf 9)) (.node (.leaf (-6)) (.leaf (-9)))))
          (.node
            (.node (.node (.leaf 4) (.leaf (-3))) (.node (.leaf (-3)) (.leaf (-8))))
            (.node (.node (.leaf (-2)) (.leaf (-1))) (.node (.leaf 8) (.leaf (-3)))))))
      (.node
        (.node
          (.node
            (.node (.node (.leaf 4) (.leaf 6)) (.node (.leaf (-2)) (.leaf (-8))))
            (.node (.node (.leaf (-12)) (.leaf (-10))) (.node (.leaf (-1)) (.leaf 1))))
          (.node
            (.node (.node (.leaf (-3)) (.leaf (-7))) (.node (.leaf (-3)) (.leaf 7)))
            (.node (.node (.leaf 12) (.leaf (-4))) (.node (.leaf 1) (.leaf (-9))))))
        (.node
          (.node
            (.node (.node (.leaf (-5)) (.leaf (-3))) (.node (.leaf (-1)) (.leaf (-9))))
            (.node (.node (.leaf 3) (.leaf 1)) (.node (.leaf (-2)) (.leaf 0))))
          (.node
            (.node (.node (.leaf (-9)) (.leaf 3)) (.node (.leaf 7) (.leaf (-1))))
            (.node (.node (.leaf (-5)) (.leaf 3)) (.node (.leaf (-8)) (.leaf 6)))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.leaf (-4)) (.leaf (-9))) (.node (.leaf (-3)) (.leaf (-6))))
            (.node (.node (.leaf 6) (.leaf 1)) (.node (.leaf 2) (.leaf 7))))
          (.node
            (.node (.node (.leaf 1) (.leaf 6)) (.node (.leaf 4) (.leaf (-3))))
            (.node (.node (.leaf (-6)) (.leaf 3)) (.node (.leaf (-8)) (.leaf 1)))))
        (.node
          (.node
            (.node (.node (.leaf (-3)) (.leaf (-6))) (.node (.leaf 12) (.leaf 9)))
            (.node (.node (.leaf (-1)) (.leaf (-4))) (.node (.leaf (-5)) (.leaf (-2)))))
          (.node
            (.node (.node (.leaf 5) (.leaf (-4))) (.node (.leaf (-4)) (.leaf (-7))))
            (.node (.node (.leaf (-5)) (.leaf (-6))) (.node (.leaf 9) (.leaf 4))))))
      (.node
        (.node
          (.node
            (.node (.node (.leaf 5) (.leaf 11)) (.node (.leaf (-9)) (.leaf (-3))))
            (.node (.node (.leaf (-11)) (.leaf 3)) (.node (.leaf (-2)) (.leaf (-4)))))
          (.node
            (.node (.node (.leaf (-8)) (.leaf (-12))) (.node (.leaf 4) (.leaf 2)))
            (.node (.node (.leaf 9) (.leaf 1)) (.node (.leaf 0) (.leaf (-6))))))
        (.node
          (.node
            (.node (.node (.leaf (-4)) (.leaf (-6))) (.node (.leaf 0) (.leaf (-8))))
            (.node (.node (.leaf 4) (.leaf (-2))) (.node (.leaf 1) (.leaf (-1)))))
          (.node
            (.node (.node (.leaf 4) (.leaf 8)) (.node (.leaf (-12)) (.leaf 4)))
            (.node (.node (.leaf 0) (.leaf (-8))) (.node (.leaf (-5)) (.leaf (-3)))))))))

private theorem psi4_min : Vec.minVal psi4 = -12 := by rfl
private theorem psi4_max : Vec.maxVal psi4 = 12 := by rfl
private theorem psi4_low_zero : allLowZero 4 (Vec.fwht (coboundaryVec 1 psi4)) = true := by decide +kernel

/-- One-step 9-site order-4 coboundary score on the center column (window `[-1, 7]`, scale `1`). -/
def score4 (s n : Nat) : Int :=
  trajCoboundarySum 1 psi4 (cell 0) s n

/-- Every Walsh-Fourier coefficient of the 9-site observable of Hamming weight `< 4` vanishes. -/
theorem nine_site_order_four_low_walsh_zero (mask : Int → Bool)
    (hw : maskWeight 9 mask (-1) < 4) :
    walshInner (coboundaryVec 1 psi4) mask (-1) = 0 :=
  walshInner_eq_zero_of_allLowZero _ psi4_low_zero mask (-1) hw

/-- All-interval telescoping bound for `score4`: endpoint error is at most `24`. -/
theorem nine_site_order_four_telescoping (s n : Nat) :
    (score4 s n - spinSum center s n).natAbs ≤ 24 := by
  have h := trajCoboundarySum_bound 1 psi4 (cell 0) s n
  have heq : spinSum (fun t => evol (cell 0) t 0) s n = spinSum center s n := by
    congr 1; funext t; rw [← cell_eq_evol_seed t 0]; rfl
  rw [heq, Int.one_mul, psi4_max, psi4_min] at h
  exact h

/-- `Problem2` holds if and only if the 9-site order-4 coboundary score is `o(n)`. -/
theorem nine_site_order_four_iff_problem2 : ScoreLittleO score4 ↔ Problem2 :=
  scoreLittleO_iff_problem2_of_coboundary (by decide : 0 < 1) psi4

/-- If every spatial spin product on `[-1, 7]` of weight `4` to `9` sums to `o(n)`, `Problem2` holds. -/
theorem problem2_of_order_four_correlations_littleO
    (hcorr : ∀ A : List Int, StrictlyIncreasing A → 4 ≤ A.length → A.length ≤ 9 →
      (∀ p ∈ A, (-1 : Int) ≤ p ∧ p ≤ 7) →
      ∀ k : Nat, 0 < k → ∃ N : Nat, ∀ n : Nat, N ≤ n →
        k * (intervalSum (fun t => spinProd A (cell t)) 0 n).natAbs ≤ n) :
    Problem2 :=
  problem2_of_coboundary_correlations (by decide : 0 < 1) psi4 psi4_low_zero
    (fun A hinc hlo hhi hbd => hcorr A hinc hlo hhi (fun p hp => by have := hbd p hp; omega))

/-- LLL-reduced 9-site integer potential on `[0, 8]` for the 11-site order-5 coboundary. -/
def psi5 : Vec 9 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.leaf (-4)) (.leaf (-8))) (.node (.leaf 9) (.leaf (-19))))
                (.node (.node (.leaf 24) (.leaf 0)) (.node (.leaf (-12)) (.leaf 8))))
              (.node
                (.node (.node (.leaf (-49)) (.leaf (-8))) (.node (.leaf 51) (.leaf 1)))
                (.node (.node (.leaf 6) (.leaf 15)) (.node (.leaf (-30)) (.leaf (-25))))))
            (.node
              (.node
                (.node (.node (.leaf (-50)) (.leaf 5)) (.node (.leaf 36) (.leaf 30)))
                (.node (.node (.leaf 14) (.leaf (-43))) (.node (.leaf (-30)) (.leaf 46))))
              (.node
                (.node (.node (.leaf 19) (.leaf (-6))) (.node (.leaf (-25)) (.leaf (-40))))
                (.node (.node (.leaf (-35)) (.leaf 6)) (.node (.leaf 11) (.leaf (-1)))))))
          (.node
            (.node
              (.node
                (.node (.node (.leaf (-7)) (.leaf 38)) (.node (.leaf (-24)) (.leaf (-48))))
                (.node (.node (.leaf 2) (.leaf (-33))) (.node (.leaf 6) (.leaf 6))))
              (.node
                (.node (.node (.leaf 33) (.leaf (-22))) (.node (.leaf (-21)) (.leaf 28)))
                (.node (.node (.leaf (-16)) (.leaf 21)) (.node (.leaf (-7)) (.leaf (-23))))))
            (.node
              (.node
                (.node (.node (.leaf (-10)) (.leaf (-26))) (.node (.leaf 10) (.leaf 14)))
                (.node (.node (.leaf (-2)) (.leaf (-14))) (.node (.leaf 6) (.leaf (-26)))))
              (.node
                (.node (.node (.leaf 31) (.leaf (-22))) (.node (.leaf (-32)) (.leaf 0)))
                (.node (.node (.leaf (-36)) (.leaf 5)) (.node (.leaf (-4)) (.leaf (-11))))))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.leaf 9) (.leaf (-14))) (.node (.leaf (-16)) (.leaf 3)))
                (.node (.node (.leaf (-30)) (.leaf (-3))) (.node (.leaf 5) (.leaf 2))))
              (.node
                (.node (.node (.leaf (-12)) (.leaf 22)) (.node (.leaf (-20)) (.leaf (-1))))
                (.node (.node (.leaf (-6)) (.leaf (-24))) (.node (.leaf 6) (.leaf 16)))))
            (.node
              (.node
                (.node (.node (.leaf (-9)) (.leaf (-9))) (.node (.leaf (-1)) (.leaf (-20))))
                (.node (.node (.leaf (-25)) (.leaf 51)) (.node (.leaf (-5)) (.leaf (-44)))))
              (.node
                (.node (.node (.leaf 4) (.leaf (-2))) (.node (.leaf 27) (.leaf 1)))
                (.node (.node (.leaf 21) (.leaf (-17))) (.node (.leaf 11) (.leaf (-8)))))))
          (.node
            (.node
              (.node
                (.node (.node (.leaf 24) (.leaf (-11))) (.node (.leaf (-25)) (.leaf 9)))
                (.node (.node (.leaf (-53)) (.leaf 20)) (.node (.leaf 13) (.leaf (-5)))))
              (.node
                (.node (.node (.leaf (-13)) (.leaf (-34))) (.node (.leaf 1) (.leaf 4)))
                (.node (.node (.leaf 22) (.leaf 11)) (.node (.leaf 0) (.leaf (-4))))))
            (.node
              (.node
                (.node (.node (.leaf 12) (.leaf (-3))) (.node (.leaf (-22)) (.leaf (-17))))
                (.node (.node (.leaf (-7)) (.leaf 12)) (.node (.leaf 4) (.leaf (-7)))))
              (.node
                (.node (.node (.leaf (-15)) (.leaf (-1))) (.node (.leaf (-11)) (.leaf 24)))
                (.node (.node (.leaf 14) (.leaf (-34))) (.node (.leaf (-7)) (.leaf 11))))))))
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.leaf 4) (.leaf 4)) (.node (.leaf (-35)) (.leaf 16)))
                (.node (.node (.leaf 9) (.leaf (-13))) (.node (.leaf (-8)) (.leaf (-11)))))
              (.node
                (.node (.node (.leaf (-14)) (.leaf 1)) (.node (.leaf (-29)) (.leaf (-6))))
                (.node (.node (.leaf (-19)) (.leaf (-20))) (.node (.leaf 0) (.leaf 10)))))
            (.node
              (.node
                (.node (.node (.leaf 48) (.leaf (-14))) (.node (.leaf (-53)) (.leaf (-43))))
                (.node (.node (.leaf (-33)) (.leaf (-1))) (.node (.leaf 53) (.leaf (-17)))))
              (.node
                (.node (.node (.leaf 16) (.leaf (-4))) (.node (.leaf (-12)) (.leaf 11)))
                (.node (.node (.leaf 4) (.leaf (-30))) (.node (.leaf (-34)) (.leaf (-12)))))))
          (.node
            (.node
              (.node
                (.node (.node (.leaf (-26)) (.leaf (-32))) (.node (.leaf 22) (.leaf 22)))
                (.node (.node (.leaf (-16)) (.leaf 4)) (.node (.leaf 2) (.leaf (-12)))))
              (.node
                (.node (.node (.leaf 27) (.leaf 5)) (.node (.leaf (-17)) (.leaf (-20))))
                (.node (.node (.leaf (-6)) (.leaf (-16))) (.node (.leaf 5) (.leaf 5)))))
            (.node
              (.node
                (.node (.node (.leaf (-5)) (.leaf 21)) (.node (.leaf 39) (.leaf (-22))))
                (.node (.node (.leaf 0) (.leaf 8)) (.node (.leaf (-37)) (.leaf 0))))
              (.node
                (.node (.node (.leaf (-43)) (.leaf 2)) (.node (.leaf 23) (.leaf (-26))))
                (.node (.node (.leaf 30) (.leaf 9)) (.node (.leaf (-23)) (.leaf 5)))))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.leaf (-17)) (.leaf (-2))) (.node (.leaf (-3)) (.leaf (-23))))
                (.node (.node (.leaf (-17)) (.leaf 8)) (.node (.leaf (-11)) (.leaf (-23)))))
              (.node
                (.node (.node (.leaf 22) (.leaf 30)) (.node (.leaf (-6)) (.leaf (-48))))
                (.node (.node (.leaf (-16)) (.leaf (-6))) (.node (.leaf 15) (.leaf (-14))))))
            (.node
              (.node
                (.node (.node (.leaf (-21)) (.leaf (-8))) (.node (.leaf 5) (.leaf 26)))
                (.node (.node (.leaf 50) (.leaf (-29))) (.node (.leaf (-48)) (.leaf 7))))
              (.node
                (.node (.node (.leaf (-52)) (.leaf 5)) (.node (.leaf (-26)) (.leaf (-28))))
                (.node (.node (.leaf (-5)) (.leaf (-2))) (.node (.leaf (-19)) (.leaf 12))))))
          (.node
            (.node
              (.node
                (.node (.node (.leaf (-7)) (.leaf (-30))) (.node (.leaf 11) (.leaf 32)))
                (.node (.node (.leaf 37) (.leaf (-2))) (.node (.leaf 8) (.leaf (-9)))))
              (.node
                (.node (.node (.leaf 14) (.leaf (-7))) (.node (.leaf (-14)) (.leaf (-10))))
                (.node (.node (.leaf (-53)) (.leaf 18)) (.node (.leaf (-16)) (.leaf (-1))))))
            (.node
              (.node
                (.node (.node (.leaf 25) (.leaf (-23))) (.node (.leaf (-15)) (.leaf 12)))
                (.node (.node (.leaf (-43)) (.leaf (-9))) (.node (.leaf 10) (.leaf 7))))
              (.node
                (.node (.node (.leaf (-28)) (.leaf 3)) (.node (.leaf 23) (.leaf (-12))))
                (.node (.node (.leaf 7) (.leaf (-14))) (.node (.leaf 14) (.leaf (-4))))))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.leaf (-20)) (.leaf (-12))) (.node (.leaf (-5)) (.leaf (-17))))
                (.node (.node (.leaf (-43)) (.leaf 17)) (.node (.leaf 9) (.leaf 13))))
              (.node
                (.node (.node (.leaf 24) (.leaf (-13))) (.node (.leaf 6) (.leaf (-24))))
                (.node (.node (.leaf 14) (.leaf 17)) (.node (.leaf 0) (.leaf (-13))))))
            (.node
              (.node
                (.node (.node (.leaf 5) (.leaf 22)) (.node (.leaf (-33)) (.leaf 9)))
                (.node (.node (.leaf 28) (.leaf (-19))) (.node (.leaf (-44)) (.leaf (-4)))))
              (.node
                (.node (.node (.leaf 11) (.leaf (-20))) (.node (.leaf (-3)) (.leaf 0)))
                (.node (.node (.leaf (-12)) (.leaf (-21))) (.node (.leaf 24) (.leaf 16))))))
          (.node
            (.node
              (.node
                (.node (.node (.leaf 50) (.leaf (-23))) (.node (.leaf (-5)) (.leaf 19)))
                (.node (.node (.leaf (-40)) (.leaf 15)) (.node (.leaf 24) (.leaf (-8)))))
              (.node
                (.node (.node (.leaf (-47)) (.leaf 12)) (.node (.leaf 13) (.leaf 4)))
                (.node (.node (.leaf (-27)) (.leaf (-52))) (.node (.leaf (-2)) (.leaf (-2))))))
            (.node
              (.node
                (.node (.node (.leaf (-46)) (.leaf (-22))) (.node (.leaf (-22)) (.leaf 18)))
                (.node (.node (.leaf 23) (.leaf 11)) (.node (.leaf (-9)) (.leaf (-29)))))
              (.node
                (.node (.node (.leaf (-4)) (.leaf 1)) (.node (.leaf 21) (.leaf (-7))))
                (.node (.node (.leaf 28) (.leaf 11)) (.node (.leaf (-6)) (.leaf (-3))))))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.leaf (-11)) (.leaf 4)) (.node (.leaf (-12)) (.leaf (-7))))
                (.node (.node (.leaf 53) (.leaf (-30))) (.node (.leaf 0) (.leaf 35))))
              (.node
                (.node (.node (.leaf (-1)) (.leaf (-11))) (.node (.leaf (-29)) (.leaf 16)))
                (.node (.node (.leaf (-6)) (.leaf (-4))) (.node (.leaf (-30)) (.leaf 8)))))
            (.node
              (.node
                (.node (.node (.leaf (-2)) (.leaf (-22))) (.node (.leaf 8) (.leaf (-1))))
                (.node (.node (.leaf (-39)) (.leaf 25)) (.node (.leaf 39) (.leaf (-22)))))
              (.node
                (.node (.node (.leaf (-6)) (.leaf (-4))) (.node (.leaf (-5)) (.leaf (-7))))
                (.node (.node (.leaf (-24)) (.leaf (-14))) (.node (.leaf 2) (.leaf (-7)))))))
          (.node
            (.node
              (.node
                (.node (.node (.leaf (-5)) (.leaf 26)) (.node (.leaf (-6)) (.leaf (-44))))
                (.node (.node (.leaf (-21)) (.leaf (-18))) (.node (.leaf (-17)) (.leaf 5))))
              (.node
                (.node (.node (.leaf (-51)) (.leaf (-2))) (.node (.leaf 11) (.leaf (-20))))
                (.node (.node (.leaf 49) (.leaf 16)) (.node (.leaf 3) (.leaf (-21))))))
            (.node
              (.node
                (.node (.node (.leaf (-12)) (.leaf (-5))) (.node (.leaf 32) (.leaf (-5))))
                (.node (.node (.leaf (-8)) (.leaf (-3))) (.node (.leaf (-1)) (.leaf 18))))
              (.node
                (.node (.node (.leaf 24) (.leaf (-6))) (.node (.leaf (-20)) (.leaf (-15))))
                (.node (.node (.leaf (-28)) (.leaf (-4))) (.node (.leaf (-39)) (.leaf (-1)))))))))
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.leaf 11) (.leaf 7)) (.node (.leaf 22) (.leaf 11)))
                (.node (.node (.leaf (-7)) (.leaf (-21))) (.node (.leaf (-22)) (.leaf (-43)))))
              (.node
                (.node (.node (.leaf (-18)) (.leaf (-37))) (.node (.leaf (-21)) (.leaf 36)))
                (.node (.node (.leaf 14) (.leaf 3)) (.node (.leaf (-3)) (.leaf (-5))))))
            (.node
              (.node
                (.node (.node (.leaf (-4)) (.leaf (-14))) (.node (.leaf 1) (.leaf (-45))))
                (.node (.node (.leaf (-50)) (.leaf 22)) (.node (.leaf 44) (.leaf (-2)))))
              (.node
                (.node (.node (.leaf (-47)) (.leaf 29)) (.node (.leaf 23) (.leaf 12)))
                (.node (.node (.leaf 18) (.leaf 20)) (.node (.leaf (-26)) (.leaf (-28)))))))
          (.node
            (.node
              (.node
                (.node (.node (.leaf (-42)) (.leaf (-8))) (.node (.leaf (-18)) (.leaf (-18))))
                (.node (.node (.leaf 37) (.leaf (-3))) (.node (.leaf (-33)) (.leaf 13))))
              (.node
                (.node (.node (.leaf 10) (.leaf 28)) (.node (.leaf (-16)) (.leaf (-53))))
                (.node (.node (.leaf 0) (.leaf (-2))) (.node (.leaf 3) (.leaf 19)))))
            (.node
              (.node
                (.node (.node (.leaf 28) (.leaf (-6))) (.node (.leaf (-12)) (.leaf 5)))
                (.node (.node (.leaf (-14)) (.leaf 2)) (.node (.leaf (-17)) (.leaf (-2)))))
              (.node
                (.node (.node (.leaf (-17)) (.leaf (-14))) (.node (.leaf (-29)) (.leaf 16)))
                (.node (.node (.leaf (-31)) (.leaf (-34))) (.node (.leaf 24) (.leaf 0)))))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.leaf (-6)) (.leaf (-13))) (.node (.leaf 6) (.leaf 2)))
                (.node (.node (.leaf (-23)) (.leaf 8)) (.node (.leaf 5) (.leaf (-15)))))
              (.node
                (.node (.node (.leaf 14) (.leaf (-18))) (.node (.leaf 14) (.leaf (-8))))
                (.node (.node (.leaf (-21)) (.leaf (-15))) (.node (.leaf 8) (.leaf (-11))))))
            (.node
              (.node
                (.node (.node (.leaf (-1)) (.leaf 6)) (.node (.leaf 3) (.leaf 10)))
                (.node (.node (.leaf 21) (.leaf (-40))) (.node (.leaf (-43)) (.leaf 2))))
              (.node
                (.node (.node (.leaf 21) (.leaf (-32))) (.node (.leaf (-13)) (.leaf 17)))
                (.node (.node (.leaf (-1)) (.leaf 24)) (.node (.leaf (-3)) (.leaf (-6)))))))
          (.node
            (.node
              (.node
                (.node (.node (.leaf (-21)) (.leaf 6)) (.node (.leaf 11) (.leaf (-6))))
                (.node (.node (.leaf 20) (.leaf (-17))) (.node (.leaf (-37)) (.leaf (-24)))))
              (.node
                (.node (.node (.leaf (-7)) (.leaf (-14))) (.node (.leaf 9) (.leaf 33)))
                (.node (.node (.leaf (-3)) (.leaf (-30))) (.node (.leaf (-20)) (.leaf (-7))))))
            (.node
              (.node
                (.node (.node (.leaf (-26)) (.leaf 30)) (.node (.leaf (-44)) (.leaf (-39))))
                (.node (.node (.leaf 17) (.leaf (-41))) (.node (.leaf 10) (.leaf 5))))
              (.node
                (.node (.node (.leaf 18) (.leaf 3)) (.node (.leaf (-9)) (.leaf (-14))))
                (.node (.node (.leaf (-18)) (.leaf 27)) (.node (.leaf 7) (.leaf (-31)))))))))))

private theorem psi5_min : Vec.minVal psi5 = -53 := by rfl
private theorem psi5_max : Vec.maxVal psi5 = 53 := by rfl
private theorem psi5_low_zero : allLowZero 5 (Vec.fwht (coboundaryVec 2 psi5)) = true := by decide +kernel

/-- One-step 11-site order-5 coboundary score on the center column (window `[-1, 9]`, scale `2`). -/
def score5 (s n : Nat) : Int :=
  trajCoboundarySum 2 psi5 (cell 0) s n

/-- Every Walsh-Fourier coefficient of the 11-site observable of Hamming weight `< 5` vanishes. -/
theorem eleven_site_order_five_low_walsh_zero (mask : Int → Bool)
    (hw : maskWeight 11 mask (-1) < 5) :
    walshInner (coboundaryVec 2 psi5) mask (-1) = 0 :=
  walshInner_eq_zero_of_allLowZero _ psi5_low_zero mask (-1) hw

/-- All-interval telescoping bound for `score5`: endpoint error is at most `106` (normalized `53`). -/
theorem eleven_site_order_five_telescoping (s n : Nat) :
    (score5 s n - 2 * spinSum center s n).natAbs ≤ 106 := by
  have h := trajCoboundarySum_bound 2 psi5 (cell 0) s n
  have heq : spinSum (fun t => evol (cell 0) t 0) s n = spinSum center s n := by
    congr 1; funext t; rw [← cell_eq_evol_seed t 0]; rfl
  rw [heq, psi5_max, psi5_min] at h
  exact h

/-- `Problem2` holds if and only if the 11-site order-5 coboundary score is `o(n)`. -/
theorem eleven_site_order_five_iff_problem2 : ScoreLittleO score5 ↔ Problem2 :=
  scoreLittleO_iff_problem2_of_coboundary (by decide : 0 < 2) psi5

/-- If every spatial spin product on `[-1, 9]` of weight `5` to `11` sums to `o(n)`, `Problem2` holds. -/
theorem problem2_of_order_five_correlations_littleO
    (hcorr : ∀ A : List Int, StrictlyIncreasing A → 5 ≤ A.length → A.length ≤ 11 →
      (∀ p ∈ A, (-1 : Int) ≤ p ∧ p ≤ 9) →
      ∀ k : Nat, 0 < k → ∃ N : Nat, ∀ n : Nat, N ≤ n →
        k * (intervalSum (fun t => spinProd A (cell t)) 0 n).natAbs ≤ n) :
    Problem2 :=
  problem2_of_coboundary_correlations (by decide : 0 < 2) psi5 psi5_low_zero
    (fun A hinc hlo hhi hbd => hcorr A hinc hlo hhi (fun p hp => by have := hbd p hp; omega))

/-! ## 5. Universal single-layer no-go theorem (all widths, order >= 4) -/

private theorem walshInner_add {w : Nat} (u v : Vec w) (mask : Int → Bool) (off : Int) :
    walshInner (Vec.add u v) mask off = walshInner u mask off + walshInner v mask off := by
  induction w generalizing off with
  | zero => cases u; cases v; rfl
  | succ w ih =>
    cases u with | node l1 r1 =>
    cases v with | node l2 r2 =>
    simp only [Vec.add, walshInner, ih]
    cases mask off <;> grind

private theorem walshInner_sub {w : Nat} (u v : Vec w) (mask : Int → Bool) (off : Int) :
    walshInner (Vec.sub u v) mask off = walshInner u mask off - walshInner v mask off := by
  induction w generalizing off with
  | zero => cases u; cases v; rfl
  | succ w ih =>
    cases u with | node l1 r1 =>
    cases v with | node l2 r2 =>
    simp only [Vec.sub, walshInner, ih]
    cases mask off <;> grind

private theorem walshInner_sum_const (w : Nat) (c : Int) (mask : Int → Bool) (off : Int)
    (h : ∃ p, off ≤ p ∧ p < off + w ∧ mask p = true) :
    walshInner (constVec w c) mask off = 0 := by
  induction w generalizing off with
  | zero =>
    obtain ⟨p, h1, h2, _⟩ := h; omega
  | succ w ih =>
    simp only [constVec, walshInner]
    cases hm : mask off
    · obtain ⟨p, h1, h2, hp⟩ := h
      have hne : p ≠ off := by intro heq; subst heq; rw [hm] at hp; exact Bool.noConfusion hp
      rw [ih (off + 1) ⟨p, by omega, by omega, hp⟩]
      omega
    · by_cases hx : ∃ p, off + 1 ≤ p ∧ p < off + 1 + w ∧ mask p = true
      · rw [ih (off + 1) hx]; omega
      · simp only [↓reduceIte]; omega

private theorem walshInner_zero_off {w : Nat} (v : Vec w) (mask : Int → Bool) (off : Int)
    (h : ∀ p, off ≤ p → p < off + w → mask p = false) :
    walshInner v mask off = Vec.sum v := by
  induction w generalizing off with
  | zero => cases v; rfl
  | succ w ih =>
    cases v with | node l r =>
    simp only [walshInner, Vec.sum, h off (by omega) (by omega), Bool.false_eq_true, ↓reduceIte]
    rw [ih l (off + 1) (fun p h1 h2 => h p (by omega) (by omega)),
      ih r (off + 1) (fun p h1 h2 => h p (by omega) (by omega))]
    omega

private theorem walshInner_padLeft_false {w : Nat} (v : Vec w) (mask : Int → Bool) (off : Int)
    (h : mask off = false) :
    walshInner (padLeft v) mask off = 2 * walshInner v mask (off + 1) := by
  simp only [padLeft, walshInner, h, Bool.false_eq_true, ↓reduceIte]; omega

private theorem walshInner_padLeft_true {w : Nat} (v : Vec w) (mask : Int → Bool) (off : Int)
    (h : mask off = true) :
    walshInner (padLeft v) mask off = 0 := by
  simp only [padLeft, walshInner, h, ↓reduceIte]; omega

private theorem walshInner_padRight {w : Nat} (v : Vec w) (mask : Int → Bool) (off : Int)
    (h : mask (off + w) = false) :
    walshInner (padRight v) mask off = 2 * walshInner v mask off := by
  induction w generalizing off with
  | zero =>
    cases v with | leaf x =>
    simp only [padRight, walshInner]
    have h0 : mask off = false := by simpa using h
    rw [h0]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  | succ w ih =>
    cases v with | node l r =>
    simp only [padRight, walshInner]
    have h' : mask (off + 1 + w) = false := by
      have : off + 1 + w = off + (w + 1) := by omega
      rwa [this]
    rw [ih l (off + 1) h', ih r (off + 1) h']
    cases mask off <;> grind

private theorem sum_pullStepAux_pair :
    {m : Nat} → (u : Vec m) →
    Vec.sum (pullStepAux u false false) + Vec.sum (pullStepAux u false true) +
      Vec.sum (pullStepAux u true false) + Vec.sum (pullStepAux u true true) =
    4 * Vec.sum u
  | 0, .leaf v => by simp [pullStepAux, Vec.sum]; omega
  | _ + 1, .node l r => by
    have ihl := sum_pullStepAux_pair l
    have ihr := sum_pullStepAux_pair r
    simp only [pullStepAux, Vec.sum, rule, Bool.or_false, Bool.or_true,
      Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
      ↓reduceIte, Bool.false_eq_true]
    omega

private theorem walshInner_spin0Vec_zero (S : Int) (m : Nat) :
    walshInner (spin0Vec S m) (fun p => p == 0) (-1) = 2 * ((2 : Int) ^ m) * (2 * S) := by
  rw [spin0Vec, walshInner_padLeft_false _ _ (-1) (by decide)]
  simp only [walshInner, show (-1 : Int) + 1 = 0 by omega, show (0 : Int) + 1 = 1 by omega,
    show ((0 : Int) == 0) = true by decide, ↓reduceIte]
  rw [walshInner_zero_off (constVec m S) _ 1 (fun p h1 _ => by simp; omega),
    walshInner_zero_off (constVec m (-S)) _ 1 (fun p h1 _ => by simp; omega)]
  have hsum : ∀ (k : Nat) (c : Int), Vec.sum (constVec k c) = (2 : Int) ^ k * c := by
    intro k c
    induction k with
    | zero => simp [constVec, Vec.sum]
    | succ k ih => simp only [constVec, Vec.sum, ih, Int.pow_succ]; grind
  rw [hsum m S, hsum m (-S)]
  grind

private theorem walshInner_spin0Vec_at_minus1 (S : Int) (m : Nat) (mask : Int → Bool)
    (hm : mask (-1) = true) :
    walshInner (spin0Vec S m) mask (-1) = 0 :=
  walshInner_padLeft_true _ mask (-1) hm

private theorem maskWeight_le_of_support : (w : Nat) → (mask : Int → Bool) → (off : Int) →
    (s : List Int) → (∀ p, off ≤ p → p < off + w → mask p = true → p ∈ s) →
    maskWeight w mask off ≤ s.length := by
  intro w mask off s hsub
  induction w generalizing off s with
  | zero => simp [maskWeight]
  | succ w ih =>
    simp only [maskWeight]
    cases hm : mask off
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact ih (off + 1) s (fun p h1 h2 hp => hsub p (by omega) (by omega) hp)
    · have hmem : off ∈ s := hsub off (by omega) (by omega) hm
      have hrest := ih (off + 1) (s.erase off) (fun p h1 h2 hp => by
        have hpm := hsub p (by omega) (by omega) hp
        exact (List.mem_erase_of_ne (by omega)).mpr hpm)
      have hlen : (s.erase off).length + 1 = s.length := by
        have := List.length_erase_of_mem hmem
        have hpos : 0 < s.length := List.length_pos_of_mem hmem
        omega
      simp only [↓reduceIte]
      omega

private def mask0 (p : Int) : Bool := p == 0
private def maskM1 (p : Int) : Bool := p == -1
private def maskM10 (p : Int) : Bool := p == -1 || p == 0
private def maskM11 (p : Int) : Bool := p == -1 || p == 1
private def maskM101 (p : Int) : Bool := p == -1 || p == 0 || p == 1

/-- Any potential `psi` on `[0, m]` whose one-step coboundary annihilates all Walsh orders `< 4`
must have zero `z_0`-coefficient. -/
theorem order_four_potential_z0_walsh_zero {m : Nat} (S : Int) (psi : Vec (m + 1))
    (hvan : ∀ mask : Int → Bool, maskWeight (m + 3) mask (-1) < 4 →
      walshInner (coboundaryVec S psi) mask (-1) = 0) :
    walshInner psi (fun p => p == 0) 0 = 0 := by
  have hm1 := hvan maskM1 (by
    have hle := maskWeight_le_of_support (m + 3) maskM1 (-1) [-1] (fun p _ _ hp => by
      simp [maskM1] at hp; simp [hp])
    simp only [List.length_cons, List.length_nil] at hle; omega)
  have hm10 := hvan maskM10 (by
    have hle := maskWeight_le_of_support (m + 3) maskM10 (-1) [-1, 0] (fun p _ _ hp => by
      simp [maskM10] at hp; simp [hp])
    simp only [List.length_cons, List.length_nil] at hle; omega)
  have hm11 := hvan maskM11 (by
    have hle := maskWeight_le_of_support (m + 3) maskM11 (-1) [-1, 1] (fun p _ _ hp => by
      simp [maskM11] at hp; simp [hp])
    simp only [List.length_cons, List.length_nil] at hle; omega)
  have hm101 := hvan maskM101 (by
    have hle := maskWeight_le_of_support (m + 3) maskM101 (-1) [-1, 0, 1] (fun p _ _ hp => by
      simp [maskM101] at hp; rcases hp with (rfl | rfl) | rfl <;> simp)
    simp only [List.length_cons, List.length_nil] at hle; omega)
  have hcomb : -walshInner (coboundaryVec S psi) maskM1 (-1) +
      walshInner (coboundaryVec S psi) maskM10 (-1) +
      walshInner (coboundaryVec S psi) maskM11 (-1) +
      walshInner (coboundaryVec S psi) maskM101 (-1) = 0 := by omega
  have hpull : -walshInner (pullStep psi) maskM1 (-1) +
      walshInner (pullStep psi) maskM10 (-1) +
      walshInner (pullStep psi) maskM11 (-1) +
      walshInner (pullStep psi) maskM101 (-1) = 8 * walshInner psi (fun p => p == 0) 0 := by
    cases psi with | node f0 f1 =>
    have hf0 := sum_pullStepAux_pair f0
    have hf1 := sum_pullStepAux_pair f1
    have hzero_tail : ∀ (u : Vec m) (mk : Int → Bool),
        (∀ p, 2 ≤ p → mk p = false) → walshInner u mk 2 = Vec.sum u :=
      fun u mk h => walshInner_zero_off u mk 2 (fun p h1 _ => h p h1)
    have h0_eq : walshInner (.node f0 f1) (fun p => p == 0) 0 = Vec.sum f0 - Vec.sum f1 := by
      simp only [walshInner, show (0 : Int) + 1 = 1 by omega,
        show ((0 : Int) == 0) = true by decide, ↓reduceIte]
      rw [walshInner_zero_off f0 _ 1 (fun p h1 _ => by simp; omega),
        walshInner_zero_off f1 _ 1 (fun p h1 _ => by simp; omega)]
      omega
    rw [h0_eq]
    simp only [pullStep, pullStepAux, walshInner,
      show (-1 : Int) + 1 = 0 by omega, show (0 : Int) + 1 = 1 by omega, show (1 : Int) + 1 = 2 by omega,
      maskM1, maskM10, maskM11, maskM101, rule,
      show ((-1 : Int) == -1) = true by decide,
      show ((-1 : Int) == 0) = false by decide,
      show ((-1 : Int) == 1) = false by decide,
      show ((0 : Int) == -1) = false by decide,
      show ((0 : Int) == 0) = true by decide,
      show ((0 : Int) == 1) = false by decide,
      show ((1 : Int) == -1) = false by decide,
      show ((1 : Int) == 0) = false by decide,
      show ((1 : Int) == 1) = true by decide,
      Bool.or_false, Bool.or_true,
      Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
      ↓reduceIte, Bool.false_eq_true]
    have ht1 : ∀ (u : Vec m), walshInner u maskM1 2 = Vec.sum u :=
      fun u => hzero_tail u _ (fun p hp => by simp [maskM1]; omega)
    have ht2 : ∀ (u : Vec m), walshInner u maskM10 2 = Vec.sum u :=
      fun u => hzero_tail u _ (fun p hp => by simp [maskM10]; omega)
    have ht3 : ∀ (u : Vec m), walshInner u maskM11 2 = Vec.sum u :=
      fun u => hzero_tail u _ (fun p hp => by simp [maskM11]; omega)
    have ht4 : ∀ (u : Vec m), walshInner u maskM101 2 = Vec.sum u :=
      fun u => hzero_tail u _ (fun p hp => by simp [maskM101]; omega)
    simp only [ht1, ht2, ht3, ht4]
    omega
  simp only [coboundaryVec, walshInner_sub, walshInner_add,
    walshInner_spin0Vec_at_minus1 S (m + 1) maskM1 (by decide),
    walshInner_spin0Vec_at_minus1 S (m + 1) maskM10 (by decide),
    walshInner_spin0Vec_at_minus1 S (m + 1) maskM11 (by decide),
    walshInner_spin0Vec_at_minus1 S (m + 1) maskM101 (by decide),
    walshInner_padLeft_true _ maskM1 (-1) (by decide),
    walshInner_padLeft_true _ maskM10 (-1) (by decide),
    walshInner_padLeft_true _ maskM11 (-1) (by decide),
    walshInner_padLeft_true _ maskM101 (-1) (by decide)] at hcomb
  omega

/-- Single-layer potential `spin (x 0) * g0 (x 1 .. x m)` on `[0, m]`. -/
def singleLayerPsi {m : Nat} (g0 : Vec m) : Vec (m + 1) :=
  .node g0 (Vec.neg g0)

theorem eval_singleLayerPsi {m : Nat} (g0 : Vec m) (row : Int → Bool) :
    Vec.eval (singleLayerPsi g0) row 0 = spin (row 0) * Vec.eval g0 row 1 := by
  simp only [singleLayerPsi, Vec.eval, spin]
  cases row 0
  · simp
  · rw [Vec.eval_neg]; simp

/-- No single-layer potential `spin (x 0) * g0 (x 1 .. x m)` of any width `m` can annihilate all
Walsh coefficients of weight `< 4` for any nonzero scale `S`. -/
theorem no_single_layer_order_four_coboundary (m : Nat) (S : Int) (hS : S ≠ 0) (g0 : Vec m) :
    ∃ mask : Int → Bool, maskWeight (m + 3) mask (-1) < 4 ∧
      walshInner (coboundaryVec S (singleLayerPsi g0)) mask (-1) ≠ 0 := by
  by_contra hnone
  have hvan : ∀ mask : Int → Bool, maskWeight (m + 3) mask (-1) < 4 →
      walshInner (coboundaryVec S (singleLayerPsi g0)) mask (-1) = 0 := by
    intro mask hw
    by_contra hne
    exact hnone ⟨mask, hw, hne⟩
  have hsum_neg : ∀ {k : Nat} (u : Vec k), Vec.sum (Vec.neg u) = -Vec.sum u := by
    intro k u
    induction k with
    | zero => cases u; rfl
    | succ k ih =>
      cases u with | node l r =>
      simp only [Vec.neg, Vec.sum, ih l, ih r]; omega
  have h0_psi := order_four_potential_z0_walsh_zero S (singleLayerPsi g0) hvan
  have hsum_g0 : Vec.sum g0 = 0 := by
    simp only [singleLayerPsi, walshInner, show (0 : Int) + 1 = 1 by omega,
      show ((0 : Int) == 0) = true by decide, ↓reduceIte] at h0_psi
    rw [walshInner_zero_off g0 _ 1 (fun p h1 _ => by simp; omega),
      walshInner_zero_off (Vec.neg g0) _ 1 (fun p h1 _ => by simp; omega), hsum_neg g0] at h0_psi
    omega
  have hm0 := hvan mask0 (by
    have hle := maskWeight_le_of_support (m + 3) mask0 (-1) [0] (fun p _ _ hp => by
      simp [mask0] at hp; simp [hp])
    simp only [List.length_cons, List.length_nil] at hle; omega)
  have hpull_0 : walshInner (pullStep (singleLayerPsi g0)) mask0 (-1) = 0 := by
    have hsum_eq : ∀ {k : Nat} (u : Vec k) (a b : Bool),
        Vec.sum (pullStepAux (Vec.neg u) a b) = -Vec.sum (pullStepAux u a b) := by
      intro k u a b
      induction k generalizing a b with
      | zero => cases u; simp [pullStepAux, Vec.neg, Vec.sum]
      | succ k ih =>
        cases u with | node l r =>
        simp only [pullStepAux, Vec.neg, Vec.sum]
        cases rule a b false <;> cases rule a b true <;> simp [ih] <;> omega
    have hsum_zero : ∀ {k : Nat} (u : Vec k),
        Vec.sum (pullStepAux u false false) + Vec.sum (pullStepAux u false true) +
          Vec.sum (pullStepAux u true false) + Vec.sum (pullStepAux u true true) = 4 * Vec.sum u :=
      fun u => sum_pullStepAux_pair u
    simp only [pullStep, pullStepAux, singleLayerPsi, walshInner,
      show (-1 : Int) + 1 = 0 by omega, show (0 : Int) + 1 = 1 by omega, show (1 : Int) + 1 = 2 by omega,
      mask0,
      show ((-1 : Int) == 0) = false by decide,
      show ((0 : Int) == 0) = true by decide,
      show ((1 : Int) == 0) = false by decide,
      rule, Bool.or_false, Bool.or_true, Bool.false_xor, Bool.true_xor,
      Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
    have ht : ∀ (u : Vec m), walshInner u mask0 2 = Vec.sum u :=
      fun u => walshInner_zero_off u mask0 2 (fun p h1 _ => by simp [mask0]; omega)
    have hneg_pair : ∀ (a b : Bool), Vec.sum (pullStepAux (Vec.neg g0) a b) = -Vec.sum (pullStepAux g0 a b) :=
      fun a b => hsum_eq g0 a b
    rw [ht, ht, ht, ht, ht, ht, ht, ht, hneg_pair, hneg_pair, hneg_pair, hneg_pair]
    have hp := hsum_zero g0
    omega
  have hpad_0 : walshInner (padLeft (padRight (singleLayerPsi g0))) mask0 (-1) = 0 := by
    rw [walshInner_padLeft_false _ mask0 (-1) (by decide), show (-1 : Int) + 1 = 0 by omega,
      walshInner_padRight _ mask0 0 (by simp [mask0]; omega)]
    change 2 * (2 * walshInner (singleLayerPsi g0) (fun p => p == 0) 0) = 0
    rw [h0_psi]
    omega
  simp only [coboundaryVec, walshInner_sub, walshInner_add, hpull_0, hpad_0] at hm0
  have hsp : walshInner (spin0Vec S (m + 1)) mask0 (-1) = 2 * ((2 : Int) ^ (m + 1)) * (2 * S) :=
    walshInner_spin0Vec_zero S (m + 1)
  rw [hsp] at hm0
  have hpow_pos : (0 : Int) < (2 : Int) ^ (m + 1) := Int.pow_pos (by decide)
  have hne : 2 * ((2 : Int) ^ (m + 1)) * (2 * S) ≠ 0 := by
    intro hz
    have hmul : (2 : Int) ^ (m + 1) * S = 0 := by
      have : 4 * ((2 : Int) ^ (m + 1) * S) = 0 := by grind
      omega
    rcases Int.mul_eq_zero.mp hmul with h1 | h2
    · omega
    · exact hS h2
  omega

/-! ## 6. Universal sparse monomial degree raising and adjacent-pair decomposition -/

/-- Adjacent entries of the site list are separated by at least `3`. -/
inductive Gap3 : List Int → Prop
  | singleton (p : Int) : Gap3 [p]
  | cons (p q : Int) (rest : List Int) (hpq : p + 3 ≤ q) (hrest : Gap3 (q :: rest)) :
      Gap3 (p :: q :: rest)

private def lastSite : List Int → Int
  | [] => 0
  | [p] => p
  | _ :: q :: rest => lastSite (q :: rest)

/-- Shifted and extended site list `(S + 1) union {max S + 3}` for sparse degree raising. -/
def liftSites (S : List Int) : List Int :=
  S.map (· + 1) ++ [lastSite S + 3]

private def signPow (n : Nat) : Int :=
  if n % 2 == 0 then 1 else -1

/-- Single-monomial lifting potential `(-1)^(|S|+1) * 2^(|S|+1) * chi_{(S+1) union {max S + 3}}`. -/
def sparseLiftPotential (S : List Int) (row : Int → Bool) : Int :=
  signPow (S.length + 1) * (2 : Int) ^ (S.length + 1) * spinProd (liftSites S) row

private theorem spin_rule_two (row : Int → Bool) (p : Int) :
    2 * spin (stepRow row (p + 1)) =
      spin (row p) * (-1 + spin (row (p + 1)) + spin (row (p + 2)) + spin (row (p + 1)) * spin (row (p + 2))) := by
  simp only [stepRow, show p + 1 - 1 = p by omega, show p + 1 + 1 = p + 2 by omega, rule, spin]
  cases row p <;> cases row (p + 1) <;> cases row (p + 2) <;> rfl

private def negStepFactor (p : Int) : WalshPoly :=
  [(1, [p]), (-1, [p, p + 1]), (-1, [p, p + 2]), (-1, [p, p + 1, p + 2])]

private theorem eval_negStepFactor (p : Int) (row : Int → Bool) :
    WalshPoly.eval (negStepFactor p) row = -2 * spin (stepRow row (p + 1)) := by
  have h := spin_rule_two row p
  simp only [negStepFactor, WalshPoly.eval, spinProd, List.foldr_cons, List.foldr_nil]
  grind

private def baseLiftPoly (p : Int) : WalshPoly :=
  [(-1, [p]),
   (1, [p, p + 3]), (1, [p, p + 4]), (1, [p, p + 3, p + 4]),
   (-1, [p, p + 1]), (1, [p, p + 1, p + 3]), (1, [p, p + 1, p + 4]), (1, [p, p + 1, p + 3, p + 4]),
   (1, [p, p + 2]), (-1, [p, p + 2, p + 3]), (-1, [p, p + 2, p + 4]), (-1, [p, p + 2, p + 3, p + 4]),
   (-1, [p, p + 1, p + 2]), (1, [p, p + 1, p + 2, p + 3]), (1, [p, p + 1, p + 2, p + 4]), (1, [p, p + 1, p + 2, p + 3, p + 4])]

private theorem eval_baseLiftPoly (p : Int) (row : Int → Bool) :
    WalshPoly.eval (baseLiftPoly p) row =
      4 * spin (stepRow row (p + 1)) * spin (stepRow row (p + 3)) := by
  have h1 := spin_rule_two row p
  have h2 := spin_rule_two row (p + 2)
  rw [show p + 2 + 1 = p + 3 by omega, show p + 2 + 2 = p + 4 by omega] at h2
  have hsq : spin (row (p + 2)) * spin (row (p + 2)) = 1 := by
    simp only [spin]; cases row (p + 2) <;> rfl
  have hmul : 4 * spin (stepRow row (p + 1)) * spin (stepRow row (p + 3)) =
      (2 * spin (stepRow row (p + 1))) * (2 * spin (stepRow row (p + 3))) := by grind
  rw [hmul, h1, h2]
  simp only [baseLiftPoly, WalshPoly.eval, spinProd, List.foldr_cons, List.foldr_nil]
  grind

private def mulPoly (P Q : WalshPoly) : WalshPoly :=
  P.flatMap (fun a => Q.map (fun b => (a.1 * b.1, a.2 ++ b.2)))

private theorem eval_mulPoly (P Q : WalshPoly) (row : Int → Bool) :
    WalshPoly.eval (mulPoly P Q) row = WalshPoly.eval P row * WalshPoly.eval Q row := by
  have hprod : ∀ (s t : List Int), spinProd (s ++ t) row = spinProd s row * spinProd t row := by
    intro s t
    induction s with
    | nil => simp [spinProd]
    | cons p rest ih =>
      simp only [List.cons_append, spinProd, List.foldr_cons] at ih ⊢
      rw [ih]; grind
  induction P with
  | nil => simp [mulPoly, WalshPoly.eval]
  | cons a rest ih =>
    simp only [mulPoly, List.flatMap_cons]
    rw [eval_walshPoly_append]
    change WalshPoly.eval (Q.map (fun b => (a.1 * b.1, a.2 ++ b.2))) row +
        WalshPoly.eval (mulPoly rest Q) row =
      (a.1 * spinProd a.2 row + WalshPoly.eval rest row) * WalshPoly.eval Q row
    rw [ih]
    have hmap : ∀ (R : WalshPoly),
        WalshPoly.eval (R.map (fun b => (a.1 * b.1, a.2 ++ b.2))) row =
          a.1 * spinProd a.2 row * WalshPoly.eval R row := by
      intro R
      induction R with
      | nil => simp [WalshPoly.eval]
      | cons b qs ihq =>
        simp only [List.map_cons, WalshPoly.eval, List.foldr_cons] at ihq ⊢
        rw [ihq, hprod]; grind
    rw [hmap Q]; grind

private def liftStepPoly : List Int → WalshPoly
  | [] => []
  | [p] => baseLiftPoly p
  | p :: q :: rest => mulPoly (negStepFactor p) (liftStepPoly (q :: rest))

private theorem gap3_inc {L : List Int} (hg : Gap3 L) : StrictlyIncreasing L := by
  induction hg with
  | singleton _ => trivial
  | cons _ _ _ hpq _ ih => exact ⟨by omega, ih⟩

private theorem gap3_head_le {L : List Int} (hg : Gap3 L) :
    ∀ r ∈ L, match L with | [] => True | a :: _ => a ≤ r := by
  induction hg with
  | singleton a => intro r hr; simp at hr; omega
  | cons a b rs hab _ ih =>
    intro r hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr'
    · omega
    · have := ih r (List.mem_cons.mpr hr'); omega

private theorem eval_liftStepPoly (S : List Int) (row : Int → Bool) :
    Gap3 S → sparseLiftPotential S (stepRow row) = WalshPoly.eval (liftStepPoly S) row := by
  intro hgap
  induction hgap with
  | singleton p =>
    simp only [sparseLiftPotential, liftSites, lastSite, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.length_singleton, signPow, liftStepPoly,
      spinProd, List.foldr_cons, List.foldr_nil, eval_baseLiftPoly,
      show (((1 + 1) % 2 == 0) = true) by decide, ↓reduceIte]
    grind
  | cons p q rest hpq hrest ih =>
    rw [liftStepPoly, eval_mulPoly, eval_negStepFactor, ← ih]
    simp only [sparseLiftPotential, liftSites, lastSite, List.map_cons, List.cons_append,
      List.length_cons, spinProd, List.foldr_cons]
    have hsign : signPow (rest.length + 1 + 1 + 1) = -signPow (rest.length + 1 + 1) := by
      unfold signPow
      by_cases hpar : (rest.length + 1 + 1) % 2 = 0
      · have hodd : (rest.length + 1 + 1 + 1) % 2 = 1 := by omega
        simp [hpar, hodd]
      · have hev : (rest.length + 1 + 1 + 1) % 2 = 0 := by omega
        have hodd : (rest.length + 1 + 1) % 2 = 1 := by omega
        simp [hev, hodd]
    rw [hsign, Int.pow_succ]
    grind

private theorem liftStepPoly_head_and_tail {S : List Int} (hgap : Gap3 S) :
    ∃ tail : WalshPoly, liftStepPoly S = (-1, S) :: tail ∧
      ∀ t ∈ tail, StrictlyIncreasing t.2 ∧ S.length + 1 ≤ t.2.length ∧
        ∀ r ∈ t.2, match S with | [] => True | p :: _ => p ≤ r := by
  induction hgap with
  | singleton p =>
    refine ⟨(baseLiftPoly p).tail, rfl, ?_⟩
    intro t ht
    simp only [baseLiftPoly, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [StrictlyIncreasing]
  | cons p q rest hpq hrest ih =>
    obtain ⟨tail, htail_eq, htail_spec⟩ := ih
    rw [liftStepPoly, htail_eq]
    have hhead : mulPoly (negStepFactor p) ((-1, q :: rest) :: tail) =
        (-1, p :: q :: rest) ::
          (tail.map (fun b => (b.1, p :: b.2)) ++
            ((-1, q :: rest) :: tail).map (fun b => (-b.1, p :: (p + 1) :: b.2)) ++
            ((-1, q :: rest) :: tail).map (fun b => (-b.1, p :: (p + 2) :: b.2)) ++
            ((-1, q :: rest) :: tail).map (fun b => (-b.1, p :: (p + 1) :: (p + 2) :: b.2))) := by
      simp [mulPoly, negStepFactor, List.flatMap_cons, List.flatMap_nil, List.append_assoc]
    refine ⟨_, hhead, ?_⟩
    have hq_inc : StrictlyIncreasing (q :: rest) := gap3_inc hrest
    have hq_ge : ∀ r ∈ q :: rest, q ≤ r := gap3_head_le hrest
    have hq_all : ∀ b ∈ (-1, q :: rest) :: tail,
        StrictlyIncreasing b.2 ∧ (q :: rest).length ≤ b.2.length ∧ ∀ r ∈ b.2, q ≤ r := by
      intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb'
      · exact ⟨hq_inc, Nat.le_refl _, hq_ge⟩
      · obtain ⟨hi, hl, hge⟩ := htail_spec b hb'
        exact ⟨hi, by omega, hge⟩
    intro t ht
    simp only [List.mem_append, List.mem_map] at ht
    rcases ht with ((ht1 | ht2) | ht3) | ht4
    · obtain ⟨b, hb, rfl⟩ := ht1
      obtain ⟨hi, hl, hge⟩ := htail_spec b hb
      refine ⟨strictlyIncreasing_cons_of_bounds hi (fun r hr => by have := hge r hr; omega),
        by simp only [List.length_cons] at hl ⊢; omega, fun r hr => ?_⟩
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hr'
      · omega
      · have := hge r hr'; omega
    · obtain ⟨b, hb, rfl⟩ := ht2
      obtain ⟨hi, hl, hge⟩ := hq_all b hb
      refine ⟨⟨by omega, strictlyIncreasing_cons_of_bounds hi (fun r hr => by have := hge r hr; omega)⟩,
        by simp only [List.length_cons] at hl ⊢; omega, fun r hr => ?_⟩
      simp only [List.mem_cons] at hr
      rcases hr with rfl | rfl | hr'
      · omega
      · omega
      · have := hge r hr'; omega
    · obtain ⟨b, hb, rfl⟩ := ht3
      obtain ⟨hi, hl, hge⟩ := hq_all b hb
      refine ⟨⟨by omega, strictlyIncreasing_cons_of_bounds hi (fun r hr => by have := hge r hr; omega)⟩,
        by simp only [List.length_cons] at hl ⊢; omega, fun r hr => ?_⟩
      simp only [List.mem_cons] at hr
      rcases hr with rfl | rfl | hr'
      · omega
      · omega
      · have := hge r hr'; omega
    · obtain ⟨b, hb, rfl⟩ := ht4
      obtain ⟨hi, hl, hge⟩ := hq_all b hb
      refine ⟨⟨by omega, ⟨by omega, strictlyIncreasing_cons_of_bounds hi (fun r hr => by have := hge r hr; omega)⟩⟩,
        by simp only [List.length_cons] at hl ⊢; omega, fun r hr => ?_⟩
      simp only [List.mem_cons] at hr
      rcases hr with rfl | rfl | rfl | hr'
      · omega
      · omega
      · omega
      · have := hge r hr'; omega

private theorem liftSites_inc {S : List Int} (hgap : Gap3 S) : StrictlyIncreasing (liftSites S) := by
  induction hgap with
  | singleton p => simp [liftSites, lastSite, StrictlyIncreasing]
  | cons p q rest hpq hrest ih =>
    simp only [liftSites, lastSite, List.map_cons, List.cons_append] at ih ⊢
    cases rest with
    | nil =>
      simp only [List.map_nil, List.nil_append] at ih ⊢
      exact ⟨by omega, ih⟩
    | cons r rs =>
      simp only [List.map_cons, List.cons_append] at ih ⊢
      exact ⟨by omega, ih⟩

/-- Explicit high-order remainder polynomial for `sparse_monomial_degree_raising`. -/
def sparseRemainder (S : List Int) : WalshPoly :=
  (liftStepPoly S).tail ++ [(-(signPow (S.length + 1) * (2 : Int) ^ (S.length + 1)), liftSites S)]

/-- Universal sparse monomial degree raising: for every nonempty site list `S` with gaps `>= 3`,
`chi_S + sparseLiftPotential S o stepRow - sparseLiftPotential S` equals a finite Walsh polynomial
supported strictly on masks of Hamming weight at least `|S| + 1`. -/
theorem sparse_monomial_degree_raising (S : List Int) (hgap : Gap3 S) :
    PureOrderAtLeast (S.length + 1) (sparseRemainder S) ∧
    ∀ row : Int → Bool,
      spinProd S row + sparseLiftPotential S (stepRow row) - sparseLiftPotential S row =
        WalshPoly.eval (sparseRemainder S) row := by
  obtain ⟨tail, htail_eq, htail_spec⟩ := liftStepPoly_head_and_tail hgap
  constructor
  · intro t ht
    simp only [sparseRemainder, htail_eq, List.tail_cons, List.mem_append, List.mem_singleton] at ht
    rcases ht with ht' | rfl
    · exact ⟨(htail_spec t ht').1, (htail_spec t ht').2.1⟩
    · refine ⟨liftSites_inc hgap, ?_⟩
      simp [liftSites]
  · intro row
    rw [eval_liftStepPoly S row hgap, htail_eq, sparseRemainder, htail_eq, List.tail_cons,
      eval_walshPoly_append]
    simp only [WalshPoly.eval, List.foldr_cons, List.foldr_nil, sparseLiftPotential]
    grind

/-- Explicit 4-term Walsh decomposition for an adjacent pair after one Rule 30 step (pure weight `>= 2`). -/
def adjacentPairStepPoly (p : Int) : WalshPoly :=
  [(1, [p, p + 1]), (-1, [p, p + 1, p + 2]), (1, [p, p + 3]), (1, [p, p + 2, p + 3])]

theorem adjacent_pair_step_decomposition (p : Int) :
    PureOrderAtLeast 2 (adjacentPairStepPoly p) ∧
    ∀ row : Int → Bool,
      2 * spin (stepRow row (p + 1)) * spin (stepRow row (p + 2)) =
        WalshPoly.eval (adjacentPairStepPoly p) row := by
  constructor
  · intro t ht
    simp only [adjacentPairStepPoly, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> simp [StrictlyIncreasing]
  · intro row
    simp only [adjacentPairStepPoly, WalshPoly.eval, spinProd, List.foldr_cons, List.foldr_nil,
      stepRow, show p + 1 - 1 = p by omega, show p + 1 + 1 = p + 2 by omega,
      show p + 2 - 1 = p + 1 by omega, show p + 2 + 1 = p + 3 by omega, rule, spin]
    cases row p <;> cases row (p + 1) <;> cases row (p + 2) <;> cases row (p + 3) <;> rfl

/-! ## 7. Universal finite-window pointwise coboundary barriers -/

/-- Full-line Rule 30 configuration with white right half and permanently white center column. -/
def whiteCenterTraj : Int → Bool := conf (fun _ => false) (fun _ => false)

/-- Full-line Rule 30 configuration with white right half and permanently black center column. -/
def blackCenterTraj : Int → Bool := conf (fun _ => false) (fun _ => true)

/-- For every width `m`, scale `S`, potential `psi`, and horizon `n`: on a full-line trajectory
with white right half and permanently white center column the coboundary sum is at least
`S * n - (Vec.maxVal psi - Vec.minVal psi)`, and on one with permanently black center column it
is at most `-(S * n) + (Vec.maxVal psi - Vec.minVal psi)`. -/
theorem single_column_coboundary_barrier (m S : Nat) (psi : Vec m) (n : Nat) :
    ((∀ p, 1 ≤ p → whiteCenterTraj p = false) ∧ (∀ t, evol whiteCenterTraj t 0 = false) ∧
      (S : Int) * (n : Int) - (Vec.maxVal psi - Vec.minVal psi) ≤
        trajCoboundarySum (S : Int) psi whiteCenterTraj 0 n) ∧
    ((∀ p, 1 ≤ p → blackCenterTraj p = false) ∧ (∀ t, evol blackCenterTraj t 0 = true) ∧
      trajCoboundarySum (S : Int) psi blackCenterTraj 0 n ≤
        -((S : Int) * (n : Int)) + (Vec.maxVal psi - Vec.minVal psi)) := by
  have hw := realize (fun _ => false) (fun _ => false)
  have hb := realize (fun _ => false) (fun _ => true)
  have hsum_const : ∀ (b : Bool), spinSum (fun _ => b) 0 n = (n : Int) * spin b := by
    intro b
    induction n with
    | zero => simp [spinSum, intervalSum]
    | succ n ih =>
      simp only [spinSum, intervalSum] at ih ⊢
      rw [ih]; grind
  refine ⟨⟨hw.1, hw.2, ?_⟩, ⟨hb.1, hb.2, ?_⟩⟩
  · have ht := trajCoboundarySum_telescope (S : Int) psi whiteCenterTraj 0 n
    have hsc : spinSum (fun t => evol whiteCenterTraj t 0) 0 n = (n : Int) := by
      simpa [spin] using (show spinSum (fun t => evol whiteCenterTraj t 0) 0 n =
        spinSum (fun _ => false) 0 n by congr 1; funext t; exact hw.2 t).trans (hsum_const false)
    rw [hsc] at ht
    have h1 := Vec.minVal_le_eval psi (evol whiteCenterTraj (0 + n)) 0
    have h2 := Vec.eval_le_maxVal psi (evol whiteCenterTraj 0) 0
    omega
  · have ht := trajCoboundarySum_telescope (S : Int) psi blackCenterTraj 0 n
    have hsc : spinSum (fun t => evol blackCenterTraj t 0) 0 n = -(n : Int) := by
      simpa [spin] using (show spinSum (fun t => evol blackCenterTraj t 0) 0 n =
        spinSum (fun _ => true) 0 n by congr 1; funext t; exact hb.2 t).trans (hsum_const true)
    rw [hsc, Int.mul_neg] at ht
    have h1 := Vec.eval_le_maxVal psi (evol blackCenterTraj (0 + n)) 0
    have h2 := Vec.minVal_le_eval psi (evol blackCenterTraj 0) 0
    omega

private def torusWords : List Nat := [13, 21, 22, 26, 11]

private def torusCell (i t : Nat) : Bool :=
  (torusWords.getD (i % 5) 0).testBit (t % 5)

private theorem torus_rule_ok : ∀ i t : Fin 5,
    torusCell i.val (t.val + 1) =
      rule (torusCell ((i.val + 4) % 5) t.val) (torusCell i.val t.val) (torusCell ((i.val + 1) % 5) t.val) := by
  decide +kernel

private theorem torus_col_spin5 : ∀ i : Fin 5,
    spinSum (fun t => torusCell i.val t) 0 5 = -1 := by
  decide +kernel

/-- Initial row of the spatially and temporally 5-periodic Rule 30 torus orbit of density `3/5`. -/
def torusInit (p : Int) : Bool :=
  torusCell (p % 5).toNat 0

private theorem evol_torusInit : ∀ (t : Nat) (p : Int), evol torusInit t p = torusCell (p % 5).toNat t
  | 0, _ => rfl
  | t + 1, p => by
    show rule (evol torusInit t (p - 1)) (evol torusInit t p) (evol torusInit t (p + 1)) =
      torusCell (p % 5).toNat (t + 1)
    rw [evol_torusInit t (p - 1), evol_torusInit t p, evol_torusInit t (p + 1)]
    have hc := torus_rule_ok ⟨(p % 5).toNat, by omega⟩ ⟨t % 5, by omega⟩
    have hl : ((p - 1) % 5).toNat = ((p % 5).toNat + 4) % 5 := by omega
    have hr : ((p + 1) % 5).toNat = ((p % 5).toNat + 1) % 5 := by omega
    have hnow : ∀ i, torusCell i (t % 5) = torusCell i t := fun i => by simp [torusCell]
    have hnext : torusCell (p % 5).toNat (t % 5 + 1) = torusCell (p % 5).toNat (t + 1) := by
      simp only [torusCell, show (t % 5 + 1) % 5 = (t + 1) % 5 by omega]
    dsimp only at hc
    rw [hnext, hnow, hnow, hnow] at hc
    rw [hl, hr]
    exact hc.symm

/-- On the 5-periodic density-`3/5` torus orbit, every finite-window local coboundary cancels
identically over each period `5`, yielding exact linear drift `-S` per five steps. -/
theorem periodic_torus_coboundary_barrier (m : Nat) (S : Int) (psi : Vec m) (q : Nat) :
    (∀ t p, evol torusInit (t + 5) p = evol torusInit t p) ∧
    (∀ p, torusInit (p + 5) = torusInit p) ∧
    (∀ p, spinSum (fun t => evol torusInit t p) 0 5 = -1) ∧
    trajCoboundarySum S psi torusInit 0 (5 * q) = -(q : Int) * S := by
  have htper : ∀ t p, evol torusInit (t + 5) p = evol torusInit t p := by
    intro t p
    rw [evol_torusInit, evol_torusInit]
    simp only [torusCell, show (t + 5) % 5 = t % 5 by omega]
  have hsper : ∀ p, torusInit (p + 5) = torusInit p := by
    intro p
    simp only [torusInit, show (p + 5) % 5 = p % 5 by omega]
  have hcol5 : ∀ p, spinSum (fun t => evol torusInit t p) 0 5 = -1 := by
    intro p
    have heq : spinSum (fun t => evol torusInit t p) 0 5 =
        spinSum (fun t => torusCell (p % 5).toNat t) 0 5 := by
      congr 1; funext t; exact evol_torusInit t p
    rw [heq]
    exact torus_col_spin5 ⟨(p % 5).toNat, by omega⟩
  have h5q : ∀ k, spinSum (fun t => evol torusInit t 0) 0 (5 * k) = -(k : Int) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hadd : ∀ (a b : Nat),
          intervalSum (fun t => spin (evol torusInit t 0)) 0 (a + b) =
            intervalSum (fun t => spin (evol torusInit t 0)) 0 a +
              intervalSum (fun t => spin (evol torusInit t 0)) a b := by
        intro a b
        induction b with
        | zero => simp [intervalSum]
        | succ b ihb =>
          change intervalSum (fun t => spin (evol torusInit t 0)) 0 (a + b) +
              spin (evol torusInit (0 + (a + b)) 0) =
            intervalSum (fun t => spin (evol torusInit t 0)) 0 a +
              (intervalSum (fun t => spin (evol torusInit t 0)) a b +
                spin (evol torusInit (a + b) 0))
          rw [ihb, Nat.zero_add]; omega
      have hshift : intervalSum (fun t => spin (evol torusInit t 0)) (5 * k) 5 = -1 := by
        have hstep : ∀ (j : Nat), evol torusInit (5 * k + j) 0 = evol torusInit j 0 := by
          intro j
          rw [evol_torusInit, evol_torusInit]
          simp only [torusCell, show (5 * k + j) % 5 = j % 5 by omega]
        have heq : intervalSum (fun t => spin (evol torusInit t 0)) (5 * k) 5 =
            intervalSum (fun t => spin (evol torusInit t 0)) 0 5 := by
          have : ∀ b, intervalSum (fun t => spin (evol torusInit t 0)) (5 * k) b =
              intervalSum (fun t => spin (evol torusInit t 0)) 0 b := by
            intro b
            induction b with
            | zero => rfl
            | succ b ihb => simp only [intervalSum, Nat.zero_add, ihb, hstep b]
          exact this 5
        exact heq.trans (hcol5 0)
      show intervalSum (fun t => spin (evol torusInit t 0)) 0 (5 * (k + 1)) = -((k + 1 : Nat) : Int)
      change intervalSum (fun t => spin (evol torusInit t 0)) 0 (5 * k) = -(k : Int) at ih
      rw [show 5 * (k + 1) = 5 * k + 5 by omega, hadd (5 * k) 5, ih, hshift]
      omega
  have hper_q : ∀ p, evol torusInit (0 + 5 * q) p = evol torusInit 0 p := by
    intro p
    rw [evol_torusInit, evol_torusInit]
    simp only [torusCell, show (0 + 5 * q) % 5 = 0 % 5 by omega]
  refine ⟨htper, hsper, hcol5, ?_⟩
  rw [trajCoboundarySum_telescope, h5q q]
  have hrow_eq : evol torusInit (0 + 5 * q) = evol torusInit 0 := funext hper_q
  rw [hrow_eq]
  grind

/-- Combined finite-window pointwise coboundary barriers: single-column range `[0, 1]` and
5-periodic torus drift `-S / 5` (black density `3/5`) for every window width `m` and potential `psi`. -/
theorem pointwise_coboundary_density_barriers (m S : Nat) (psi : Vec m) (n q : Nat) :
    (((∀ p, 1 ≤ p → whiteCenterTraj p = false) ∧ (∀ t, evol whiteCenterTraj t 0 = false) ∧
      (S : Int) * (n : Int) - (Vec.maxVal psi - Vec.minVal psi) ≤
        trajCoboundarySum (S : Int) psi whiteCenterTraj 0 n) ∧
     ((∀ p, 1 ≤ p → blackCenterTraj p = false) ∧ (∀ t, evol blackCenterTraj t 0 = true) ∧
      trajCoboundarySum (S : Int) psi blackCenterTraj 0 n ≤
        -((S : Int) * (n : Int)) + (Vec.maxVal psi - Vec.minVal psi))) ∧
    ((∀ t p, evol torusInit (t + 5) p = evol torusInit t p) ∧
     (∀ p, torusInit (p + 5) = torusInit p) ∧
     (∀ p, spinSum (fun t => evol torusInit t p) 0 5 = -1) ∧
     trajCoboundarySum (S : Int) psi torusInit 0 (5 * q) = -(q : Int) * (S : Int)) :=
  ⟨single_column_coboundary_barrier m S psi n,
   periodic_torus_coboundary_barrier m (S : Int) psi q⟩

end Rule30Submission
", "ProjectDir" -> $Rule30PrizeKit]
```

## The formal checks

Print Lean's own statement (`TypeForm`) for each of the five headline theorems:

```wl
headlines = {
  "Rule30Submission.nine_site_order_four_iff_problem2",
  "Rule30Submission.eleven_site_order_five_iff_problem2",
  "Rule30Submission.no_single_layer_order_four_coboundary",
  "Rule30Submission.sparse_monomial_degree_raising",
  "Rule30Submission.pointwise_coboundary_density_barriers"
};
Table[name -> rule30Submission[name]["TypeForm"], {name, headlines}] // Column
```

Inspect the supporting companion theorems (low-order Walsh vanishing, telescoping constants, single-layer vanishing condition, and adjacent-pair decomposition):

```wl
companions = {
  "Rule30Submission.nine_site_order_four_low_walsh_zero",
  "Rule30Submission.nine_site_order_four_telescoping",
  "Rule30Submission.eleven_site_order_five_low_walsh_zero",
  "Rule30Submission.eleven_site_order_five_telescoping",
  "Rule30Submission.order_four_potential_z0_walsh_zero",
  "Rule30Submission.adjacent_pair_step_decomposition"
};
Table[name -> rule30Submission[name]["TypeForm"], {name, companions}] // Column
```

Check the axioms used by every headline theorem:

```wl
Table[name -> rule30Submission[name]["Axioms"], {name, headlines}] // Column
```

Replay every declaration of the module through the Lean kernel:

```wl
rule30Submission["Rule30Submission.pointwise_coboundary_density_barriers"]["KernelCheck"]
```

Inspect the dependency call graphs of two headline theorems:

```wl
Row[{
  rule30Submission["Rule30Submission.nine_site_order_four_iff_problem2"]["CallGraph", "Depth" -> 2],
  rule30Submission["Rule30Submission.sparse_monomial_degree_raising"]["CallGraph", "Depth" -> 2]
}, Spacer[20]]
```

## What is not proved

- **Problem 2 remains open:** Neither `score4` nor `score5` is proved to be $o(n)$ along the single-seed trajectory `cell`. Controlling the spatial spin correlations of weight $\ge 4$ on `[-1, 7]` (or weight $\ge 5$ on `[-1, 9]`) is not addressed.
- **No general cluster-lifting theorem for all $d$:** `sparse_monomial_degree_raising` covers every mask with consecutive gaps $\ge 3$. Clusters (gaps $1$ or $2$) generate lower-weight back-flow under single-monomial lifts, so a uniform all-$d$ local staircase remains open, as does tight-window feasibility for $d \ge 6$ on `[-1, 2d - 1]`.
- **Finite-window barriers do not rule out non-local arguments:** `pointwise_coboundary_density_barriers` excludes density bounds proved solely from bounded local potentials across all full-line trajectories. A proof of Problem 2 must use information specific to the single-black-cell seed (excluding the $5$-periodic torus and left-permutive constant-center orbits).
- **Relation to prior kit modules:** `Ruliology.CellularAutomata.Rule30FixedWalsh` (merged in later kit revisions) established an order-4 equivalence using a 12-site, two-tick observable with endpoint bound `296`, and `Ruliology.CellularAutomata.Rule30BulkStationaryDensity` formalized the 5-periodic density-`3/5` torus orbit for stationary bulk tiling bounds.

## References

[1] S. Wolfram, [*Announcing the Rule 30 Prizes*](https://writings.stephenwolfram.com/2019/10/announcing-the-rule-30-prizes/), Wolfram Writings, 2019.

[2] E. Jen, *Global properties of cellular automata*, Journal of Statistical Physics 43 (1986) 219-242.

[3] A. K. Lenstra, H. W. Lenstra, Jr., and L. Lovász, *Factoring polynomials with rational coefficients*, Mathematische Annalen 261 (1982) 515-534.

[4] Wolfram Institute, [*Rule30PrizeKit*](https://github.com/WolframInstitute/Rule30PrizeKit), commit `5fb591588cfa869bfdc47946799b5ddd70a903d1`, 2026.
