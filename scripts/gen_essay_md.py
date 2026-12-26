#!/usr/bin/env python3
"""Generate submission/essay.md (UTF-8)
with Rule30Submission.lean embedded verbatim inside (*Iconize["Lean source"]*)"...".
"""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN_FILE = ROOT / "Rule30PrizeKit" / "Rule30Submission.lean"
WITNESS_JSON = ROOT / "scripts" / "witnesses128.json"
OUT_MD = ROOT / "submission" / "essay.md"

lean_src = LEAN_FILE.read_text(encoding="utf-8")
assert '"' not in lean_src, "Rule30Submission.lean must contain zero double quotes"
assert "\\" not in lean_src, "Rule30Submission.lean must contain zero backslashes"
assert not any(tok in lean_src.split("namespace Rule30Submission", 1)[1]
               for tok in ["sorry", "native_decide", "bv_decide", "decide +native"]), \
    "Forbidden tactic found in Rule30Submission.lean"

witnesses = json.loads(WITNESS_JSON.read_text(encoding="utf-8"))
assert len(witnesses) == 128
# Format WL list of even-bit lists cleanly, 4 items per line
wl_items = ["{" + ",".join(str(b) for b in entry["ev"]) + "}" for entry in witnesses]
wl_witness_lines = []
for i in range(0, len(wl_items), 8):
    wl_witness_lines.append("  " + ", ".join(wl_items[i:i+8]))
wl_witnesses_expr = "{\n" + ",\n".join(wl_witness_lines) + "\n}"

essay = f"""---
Template: ComputationalEssay
Name: Nondeterministic, Parity, and Two-Way Crossing Lower Bounds for the Rule 30 Light-Cone Apex
Author: Oncu Kayalar; Antigravity
Date: 2026
Description: Unconditional lower bounds on DFAs, general NFAs, unambiguous NFAs, parity NFAs, two-way communication protocols, and bounded-crossing two-way DFAs for the Rule 30 light-cone apex, together with a white-suffix F2-rank cap and a 128x128 identity matrix shattering that cap.
Abstract: We prove a suite of unconditional partial results toward Rule 30 Prize Problem 3 in the row-as-input light-cone apex model, extending prior one-way DFA bounds to general nondeterministic finite automata (NFAs), unambiguous NFAs (UFAs), parity NFAs over F2, two-way deterministic communication protocols, and Hennie bounded-crossing two-way DFAs. Using a unified triangular difference-matrix engine over F2, we establish an all-N linear-order family attaining (N+1)/2 via the backward preimage lift00, prove that all-white suffix probes at cut 2r are capped at F2-rank N-r+1, and construct a kernel-verified 128x128 identity eastern-derivative matrix at cut 14 and horizon N=19 that shatters the white-suffix cap of 13 by nearly 10x.
Keywords: [rule 30, cellular automaton, Rule 30 Prize, Problem 3, light-cone apex, NFA, parity NFA, two-way automaton, communication complexity, Lean 4, LeanLink]
Sources: ["[Announcing the Rule 30 Prizes](https://writings.stephenwolfram.com/2019/10/announcing-the-rule-30-prizes/)", "[The Rule 30 Prize kit](https://github.com/WolframInstitute/Rule30PrizeKit)"]
Links: ["[Rule 30 Prizes](https://rule30prize.org/)", "[What Is a Computational Essay?](https://writings.stephenwolfram.com/2017/11/what-is-a-computational-essay/)"]
---

*This computational essay presents a **partial result toward Rule 30 Prize Problem 3** in the row-as-input light-cone apex model.*

For every horizon $N \\in \\mathbb{{N}}$, we prove unconditional lower bounds on machines computing the finite-row Rule 30 light-cone apex $\\operatorname{{apex}}(w)$ on odd-length rows of length $\\le 2N+1$ (`Rule30Submission.apex_machine_bounds_all_N`): at least $\\lfloor(N+1)/2\\rfloor$ states for every one-way DFA, unambiguous NFA (`UFA`), and parity NFA (`XorNFA`); $S(S+1) \\ge \\lfloor(N+1)/2\\rfloor$ for every general `NFA` (via first-bit self-duality, `Rule30Submission.nfa_states_sq_ge`, generalizing $M \\le S_1 S_0$ in `Rule30Submission.nfa_confa_product_ge`); leaf count $\\ge \\lfloor(N+1)/2\\rfloor$ for every two-way deterministic communication tree (`CommTree`); and $2(S+1)^c \\ge \\lfloor(N+1)/2\\rfloor$ for every `TwoWayDFA` making at most $c$ crossings across the cut (`Rule30Submission.two_way_crossing_states_ge`). In particular, no fixed-state `NFA` or `XorNFA` recognizes $\\operatorname{{apex}}$ for all $N$.

Prior row-as-input papers (`544d72`, `a7bb4f`, `6bdc22`, `b6659a`) proved one-way DFA lower bounds only and explicitly left nondeterministic, parity, and two-way models open. We also prove a sharp $\\mathbb{{F}}_2$-rank cap $M \\le N - r + 1$ for all-white suffix and white-corridor probe families at cut $2r \\le 2N$ (`Rule30Submission.white_suffix_f2_rank_cap`), and shatter it at $r = 7, N = 19$ (row length $\\le 39$, cap $13$) using a kernel-verified $128 \\times 128$ identity eastern-derivative matrix (`Rule30Submission.right_corner_identity_matrix`, `Rule30Submission.even_zero_shatters_white_cap_128`), forcing $S \\ge 128$ for DFAs, UFAs, and `XorNFA`s, $\\mathrm{{leaves}} \\ge 128$ ($\\mathrm{{depth}} \\ge 7$) for two-way protocols, and $S \\ge 11$ for general NFAs. Nothing is claimed for binary-index Turing machines (`Rule30Problem3.Problem3`) or for an all-$N$ exponential family.

## The question

Elementary cellular automaton **Rule 30** updates every cell from its left, center, and right neighbors by
$$a' = a \\oplus (b \\lor c).$$
Starting from a single black cell on a white background, its evolution forms a regular left boundary and an apparently random interior:

```wl
pattern = CellularAutomaton[30, {{{{1}}, 0}}, 80];
ArrayPlot[
  ReplacePart[pattern, {{t_, 81}} :> 2 pattern[[t, 81]]],
  ColorRules -> {{0 -> White, 1 -> GrayLevel[0.15], 2 -> StandardRed}},
  ImageSize -> 500
]
```

The three Rule 30 Prizes ask whether the red center column is non-periodic (Problem 1), has asymptotic black density $1/2$ (Problem 2), and requires at least $O(n)$ computational effort to evaluate its $n$-th cell (Problem 3).

One well-studied partial framework for Problem 3 is the **row-as-input light-cone apex model** (used in `R30-20261126-544d72`, `R30-20261128-a7bb4f`, `R30-20261217-6bdc22`, and `R30-20261218-b6659a`). A machine reads an arbitrary odd-length initial row $w \\in \\{{0,1\\}}^{{2t+1}}$ and outputs the single top cell $\\operatorname{{apex}}(w)$ obtained after $t$ shrinking steps of Rule 30. When $w = 0^t 1 0^t$, $\\operatorname{{apex}}(w)$ is exactly the official center-column cell `Rule30Jen.cell t 0` (formalized in `Rule30Submission.apex_eq_cell`).

Prior work established linear and quadratic lower bounds on **one-way deterministic finite automata (DFAs)** computing $\\operatorname{{apex}}$. Here we ask:

1. Do unconditional lower bounds also hold for **nondeterministic NFAs**, **unambiguous NFAs**, **parity NFAs over $\\mathbb{{F}}_2$**, **two-way communication protocols**, and **bounded-crossing two-way DFAs**?
2. What structural property separates Rule 30 from simpler rules (such as linear Rules 90 and 150, and nonlinear Rule 210) in this model?
3. What limits white-suffix probing, and can non-white clearing suffixes beat that barrier exponentially?

## Exploration

We define the shrinking step, the finite-row apex map, and the **discrete eastern derivative** $\\Delta(w) = \\operatorname{{apex}}(w0) \\oplus \\operatorname{{apex}}(w1)$ for even-length rows $w$, and check that our definition agrees with Mathematica's `CellularAutomaton[30, ...]`:

```wl
r30Step[row_List] := Table[BitXor[row[[i]], BitOr[row[[i + 1]], row[[i + 2]]]], {{i, Length[row] - 2}}];
r30Apex[row_List] := First[NestWhile[r30Step, row, Length[#] > 1 &]];
r30Delta[w_List] := BitXor[r30Apex[Append[w, 0]], r30Apex[Append[w, 1]]];
caStep[ruleNum_Integer][row_List] := CellularAutomaton[ruleNum, row, 1][[2, 2 ;; -2]];
caApex[ruleNum_Integer][row_List] := First[NestWhile[caStep[ruleNum], row, Length[#] > 1 &]];

And @@ Table[With[{{w = RandomInteger[{{0, 1}}, 2 t + 1]}}, r30Apex[w] === caApex[30][w]], {{t, 1, 8}}]
```

### Full Myhill-Nerode classes versus white-suffix probes

Reading prefixes $L \\in \\{{0,1\\}}^k$ left to right, arbitrary suffixes distinguish all $2^k$ prefixes (by length $k+1$, total row length $2k+1$), whereas restricting to all-white suffixes yields dramatically fewer classes:

```wl
l2rClasses[k_] := Module[{{prefixes, rLens, suffixes, classes}},
  prefixes = Tuples[{{0, 1}}, k];
  rLens = Range[If[EvenQ[k], 1, 0], k + 1, 2];
  suffixes = Flatten[Table[Tuples[{{0, 1}}, r], {{r, rLens}}], 1];
  classes = {{prefixes}};
  Do[
    classes = Flatten[Map[Function[cl, If[Length[cl] <= 1, {{cl}}, Values[GroupBy[cl, r30Apex[Join[#, s]] &]]]], classes], 1];
    If[Length[classes] == 2^k, Break[]],
    {{s, suffixes}}
  ];
  Length[classes]
];
whiteTraceClasses[k_] := Module[{{prefixes = Tuples[{{0, 1}}, k], suffixes}},
  suffixes = Table[ConstantArray[0, If[EvenQ[k], 2 d + 1, 2 d]], {{d, 0, Floor[k/2]}}];
  Length[Union[Table[Table[r30Apex[Join[L, s]], {{s, suffixes}}], {{L, prefixes}}]]]
];

Grid[
  Prepend[
    Table[{{k, 2^k, l2rClasses[k], whiteTraceClasses[k]}}, {{k, 1, 6}}],
    {{"k", "2^k", "Full L2R classes", "White suffixes (<= 2k+1)"}}
  ],
  Frame -> All, Alignment -> Center
]
```

### Separating Rule 30 from Rules 90, 150, and 210

Any valid proof idea for Rule 30 should fail on simpler rules whose center columns are eventually constant. Comparing the $\\mathbb{{F}}_2$-rank of the eastern-derivative matrix $M_{{L,S}} = \\operatorname{{apex}}(LS0) \\oplus \\operatorname{{apex}}(LS1)$ over $L, S \\in \\{{0,1\\}}^{{2r}}$ exposes a stark barrier:

```wl
ecaStep[rule_Integer][row_List] := Table[BitGet[rule, 4 row[[i]] + 2 row[[i + 1]] + row[[i + 2]]], {{i, Length[row] - 2}}];
ecaApex[rule_Integer][row_List] := First[NestWhile[ecaStep[rule], row, Length[#] > 1 &]];
rankTable = Table[
  Module[{{Ls = Tuples[{{0, 1}}, 2 r], Ss = Tuples[{{0, 1}}, 2 r]}},
    Prepend[
      Table[
        MatrixRank[
          Table[BitXor[ecaApex[rule][Join[L, S, {{0}}]], ecaApex[rule][Join[L, S, {{1}}]]], {{L, Ls}}, {{S, Ss}}],
          Modulus -> 2
        ],
        {{rule, {{30, 90, 150, 210}}}}
      ],
      r
    ]
  ],
  {{r, 1, 3}}
];
Grid[Prepend[rankTable, {{"r (cut 2r)", "Rule 30", "Rule 90", "Rule 150", "Rule 210"}}], Frame -> All, Alignment -> Center]
```

For linear Rules 90 and 150, and even for nonlinear non-right-permutive Rule 210, the eastern derivative is independent of the prefix $L$, collapsing the $\\mathbb{{F}}_2$-rank to $1$ at every cut. Rule 30 alone combines left-permutivity with nonlinear right-sensitivity gated by the condition $G_0 = \\{{w : \\Delta(w) = 1\\}}$, yielding rapidly growing $\\mathbb{{F}}_2$-rank $2, 4, 7$ for $r = 1, 2, 3$.

### White-corridor `lift00` triangle versus the $128 \\times 128$ `G0` identity matrix

Applying the backward preimage `lift00` (which recovers the unique preimage ending in $00$) to the seed $1^{{2r-1}}0$ produces an upper-triangular $\\mathbb{{F}}_2$ matrix using only white suffixes. In contrast, pairing $128$ even-zero prefixes $L_i$ with $128$ distinct clearing suffixes $S_j \\in G_0$ yields an exact $128 \\times 128$ identity matrix at cut $2r = 14$ and horizon $N = 19$ (row length $\\le 39$):

```wl
lift00[w_List] := Module[{{res = {{0, 0}}}},
  Do[PrependTo[res, BitXor[bit, BitOr[res[[1]], res[[2]]]]], {{bit, Reverse[w]}}];
  res
];
r6 = 6;
u0 = Join[ConstantArray[1, 2 r6 - 1], {{0}}];
Ls6 = Table[Take[Nest[lift00, u0, m], 2 r6], {{m, 0, r6 - 1}}];
matTri = Table[r30Delta[Join[Ls6[[m + 1]], ConstantArray[0, 2 j]]], {{m, 0, r6 - 1}}, {{j, 0, r6 - 1}}];

makeG0[ev_List] := Fold[Function[{{w, a}}, Join[{{a, r30Apex[Prepend[w, 0]]}}, w]], {{}}, Reverse[ev]];
evenZeroPrefix[r0_Integer, S_List] := Take[Nest[Function[w, Join[{{0, r30Apex[Prepend[w, 0]]}}, w]], S, r0], 2 r0];
witnessEvs128 = {wl_witnesses_expr};
Ss128 = makeG0 /@ witnessEvs128;
L128 = evenZeroPrefix[7, #] & /@ Ss128;
mat128 = Table[r30Delta[Join[L128[[i]], Ss128[[j]]]], {{i, 128}}, {{j, 128}}];

{{
  mat128 === IdentityMatrix[128],
  Max[Length /@ Ss128],
  GraphicsRow[
    {{
      ArrayPlot[matTri, PlotLabel -> "lift00 white corridor (6x6, rank 6)", FrameTicks -> None, ImageSize -> 210],
      ArrayPlot[mat128, PlotLabel -> "G0 clearing suffixes (128x128 = I)", FrameTicks -> None, ImageSize -> 210]
    }},
    Spacings -> 20
  ]
}}
```

## The idea of the proof

The formal proof in pure core Lean 4.35.0 (zero Mathlib imports, standard axioms only) builds directly on `Ruliology.CellularAutomata.Rule30LightCone` (and complements the eastern-influence and $G_0$-uniqueness results of `433248` and `56d87b`, without claiming uniqueness of $G_0$ completions as new) in four layers.

1. **Eastern sensitivity and the even rightmost-black law (`apex_flip_last_iff`, `g0_rightmost_true_even`).** Using `evol_flip_rightmost_iff` from `Rule30LightCone`, an even-length row $w$ of length $2t$ satisfies $\\operatorname{{InG0}}(w)$ (i.e. $\\Delta(w) = 1$) if and only if every odd-indexed suffix $w.\\mathrm{{drop}}(2j+1)$ ($j < t$) has apex $0$. Because flipping the leftmost cell of any odd-length row flips its apex (`apex_flip_head`) and all-white rows have apex $0$, no odd index can be the rightmost black cell of any row in $G_0$.

2. **Unified triangular difference-matrix engine (`TriangularApexFamily`).** A triangular apex-difference family of order $M$ at cut $k$ and horizon $N$ consists of prefixes $L_i$ ($|L_i|=k$) and suffix pairs $(R_{{0,j}}, R_{{1,j}})$ ($k + |R_{{b,j}}|$ odd and $\\le 2N+1$) such that the difference matrix
   $$D_{{i,j}} = \\operatorname{{apex}}(L_i R_{{1,j}}) \\oplus \\operatorname{{apex}}(L_i R_{{0,j}})$$
   is lower-triangular with $1$s on the main diagonal. From any such family we deduce:
   - **DFA (`dfa_states_ge_of_triangular`):** $M \\le S$ by direct pigeonhole on `Fin`.
   - **General NFA (`nfa_confa_product_ge`, `nfa_states_sq_ge`):** If $N_1$ recognizes $\\operatorname{{apex}}=1$ and $N_0$ recognizes $\\operatorname{{apex}}=0$, splicing accepting runs across the cut injects $[M]$ into $\\operatorname{{Fin}}(S_1 S_0)$, giving $M \\le S_1 S_0$. By leftmost permutivity (`apex_flip_head`), flipping the transition on the first input bit yields an exact $(S+1)$-state complement NFA (`complementNFA`), giving $M \\le S(S+1)$.
   - **Parity NFA and UFA (`xor_nfa_states_ge`, `ufa_and_xor_nfa_states_ge`):** A self-contained Gaussian pivot-elimination proof over $\\mathbb{{F}}_2$ (`f2_factor_triangular_le`) shows that any rank-$S$ factorization of a unit lower-triangular matrix forces $M \\le S$. Parity NFAs factor $D$ through dimension $S$, and every unambiguous NFA induces a parity NFA with the exact same state count.
   - **Two-way protocols and Hennie crossing DFAs (`comm_tree_leaves_ge`, `two_way_crossing_states_ge`):** Every deterministic two-way communication tree `CommTree` with $L$ leaves factors over $\\mathbb{{F}}_2$ through dimension $L$, forcing $M \\le L$ and $M \\le 2^{{\\mathrm{{depth}}}}$. Simulating a $c$-crossing `TwoWayDFA` across cut $k$ builds a protocol tree with at most $2(S+1)^c$ leaves, yielding $M \\le 2(S+1)^c$.

3. **White-suffix $\\mathbb{{F}}_2$-rank cap and unconditional all-$N$ attainment (`white_suffix_f2_rank_cap`, `apex_machine_bounds_all_N`).** At even cut $2r \\le 2N$, there are only $N - r + 1$ odd-length all-white suffixes $0^{{2d+1}}$ ($d \\le N - r$), so any white-suffix or white-corridor triangular family factors through dimension $N - r + 1$, capping its order at $M \\le N - r + 1$. Taking the seed $U_0(r) = 1^{{2r-1}}0$ and setting $L_m = (\\operatorname{{lift00}}^m(U_0(r))).\\mathrm{{take}}(2r)$ yields an explicit upper-triangular white-corridor family of order $\\lfloor(N+1)/2\\rfloor$ for every $N \\in \\mathbb{{N}}$ (zero finite search or `decide`).

4. **Right-corner activation identity matrix (`right_corner_identity_matrix`, `even_zero_shatters_white_cap_128`).** Suppose $(L_i, S_i)$ satisfy $\\operatorname{{InG0}}(L_i S_i)$ and any two distinct $L_i, L_j$ disagree at some odd rightmost index $2q+1 < 2r$. Then on the cross pair $L_i S_j$ ($i \\ne j$), the odd suffix $(L_i S_j).\\mathrm{{drop}}(2q+1)$ differs from $(L_j S_j).\\mathrm{{drop}}(2q+1)$ solely in its leftmost bit! By `apex_flip_head`, its apex flips from $0$ to $1$, destroying `InG0` and giving $\\Delta(L_i S_j) = \\delta_{{i,j}}$. Using a packed-`Nat` accelerator verified equivalent to `makeG0` and `apexN`, four `decide +kernel` chunks verify $128$ even-bit witnesses ($d \\le 12$) realizing all $128$ distinct 7-bit odd masks at $r = 7, N = 19$ (length $\\le 39$). Since the white-suffix cap is $19 - 7 + 1 = 13 < 128$, this immediately forces $S \\ge 128$ (DFA, UFA, `XorNFA`), $\\mathrm{{leaves}} \\ge 128$ and $\\mathrm{{depth}} \\ge 7$ (`CommTree`), and $S \\ge 11$ (general `NFA`, since $10 \\cdot 11 = 110 < 128$).

## The formal proof

Load LeanLink and point it at the Rule 30 Prize kit:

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

Print Lean's own statement (`TypeForm`) for each headline theorem:

```wl
headlines = {{
  "Rule30Submission.apex_flip_last_iff",
  "Rule30Submission.g0_rightmost_true_even",
  "Rule30Submission.nfa_confa_product_ge",
  "Rule30Submission.nfa_states_sq_ge",
  "Rule30Submission.ufa_and_xor_nfa_states_ge",
  "Rule30Submission.two_way_crossing_states_ge",
  "Rule30Submission.white_suffix_f2_rank_cap",
  "Rule30Submission.apex_machine_bounds_all_N",
  "Rule30Submission.right_corner_identity_matrix",
  "Rule30Submission.even_zero_shatters_white_cap_128"
}};
Table[name -> rule30Submission[name]["TypeForm"], {{name, headlines}}] // Column
```

Verify that both main theorems depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```wl
{{
  rule30Submission["Rule30Submission.apex_machine_bounds_all_N"]["Axioms"],
  rule30Submission["Rule30Submission.even_zero_shatters_white_cap_128"]["Axioms"]
}}
```

Replay every declaration in the module through the Lean kernel:

```wl
rule30Submission["Rule30Submission.even_zero_shatters_white_cap_128"]["KernelCheck"]
```

Inspect the dependency structure two levels down from the two primary results:

```wl
rule30Submission["Rule30Submission.even_zero_shatters_white_cap_128"]["CallGraph", "Depth" -> 2]
```

```wl
rule30Submission["Rule30Submission.apex_machine_bounds_all_N"]["CallGraph", "Depth" -> 2]
```

## What is not proved

- **Binary-index Turing machines:** This essay proves partial results in the row-as-input light-cone apex model; it does **not** solve `Rule30Problem3.Problem3`, which quantifies over Turing machines computing `center n` from $n$ in binary.
- **Unconditional all-$N$ exponential rate:** Our all-$N$ family (`allNWhiteTriangular`) achieves linear order $\\lfloor(N+1)/2\\rfloor$, giving $\\Omega(\\sqrt{{N}})$ states for general NFAs and $\\Omega(N)$ states for DFAs, UFAs, and parity NFAs. Our $128 \\times 128$ identity matrix shatters the white-suffix cap exponentially at $r = 7, N = 19$, but proving symbolically that all $2^r$ odd masks are reachable at $N = O(r)$ for infinitely many $r$ remains open.
- **Unbounded-crossing two-way DFAs and unrestricted branching programs:** `two_way_crossing_states_ge` bounds machines with at most $c$ crossings across cut $k$; extending to unrestricted two-way DFAs or log-space machines with arbitrary crossing count is not addressed.
- **Prior results not claimed as new:** `Ruliology.CellularAutomata.Rule30LightCone` supplies the core light-cone evolution and rightmost-flip lemmas (`evol_flip_rightmost_iff`, `rule_flip_left`, `evol_window`). Earlier submissions (`R30-20261126-544d72`, `R30-20261127-4cf921`, `R30-20261128-a7bb4f`, `R30-20261217-6bdc22`, `R30-20261218-b6659a`) proved one-way DFA bounds, and `R30-20261202-433248` and `R30-20261220-56d87b` established $2^{{t+1}}$ eastern-influence counts, a $5 \\times 5$ rank bound on `e2Row`, and uniqueness of $G_0$ completions.

## References

[1] S. Wolfram, [*Announcing the Rule 30 Prizes*](https://writings.stephenwolfram.com/2019/10/announcing-the-rule-30-prizes/), Wolfram Writings, 2019.

[2] E. Jen, *Global properties of cellular automata*, Journal of Statistical Physics 43 (1986) 219-242.

[3] F. C. Hennie, *One-tape, off-line Turing machine computations*, Information and Control 8 (1965) 553-578.

[4] I. Glaister and J. Shallit, *A lower bound technique for the size of nondeterministic finite automata*, Information Processing Letters 59 (1996) 75-77.

[5] Wolfram Institute, [*Rule30PrizeKit*](https://github.com/WolframInstitute/Rule30PrizeKit), commit `5fb591588cfa869bfdc47946799b5ddd70a903d1`, 2026.

[6] Prior Rule 30 Prize submissions in the light-cone apex model: `R30-20261126-544d72`, `R30-20261127-4cf921`, `R30-20261128-a7bb4f`, `R30-20261202-433248`, `R30-20261217-6bdc22`, `R30-20261218-b6659a`, and `R30-20261220-56d87b`.
"""

OUT_MD.parent.mkdir(parents=True, exist_ok=True)
OUT_MD.write_text(essay, encoding="utf-8")
print(f"Wrote {OUT_MD} ({len(essay)} bytes, {len(essay.splitlines())} lines)")
