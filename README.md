# Rule 30 Prize — Lean 4 Formalizations, Witness Synthesizers, and Research Notes

Companion repository for 13 pull requests to [WolframInstitute/Rule30PrizeKit](https://github.com/WolframInstitute/Rule30PrizeKit) (8 merged, 5 approved — 13/13 review-cleared) and 3 verified submissions to the [Wolfram Rule 30 Prizes](https://rule30prize.org/) portal, contributed by Oncu Kayalar with Antigravity.

**All three $10,000 Rule 30 Prize problems (`Problem1`, `Problem2`, and `Problem3`) remain open.** Everything here consists of machine-checked partial results (Core Lean 4.35.0, no `sorry`, no `native_decide`, standard axioms `propext`, `Classical.choice`, and `Quot.sound`), exact certificate generators, and frontier research notes.

## Pull Requests to `WolframInstitute/Rule30PrizeKit`

| PR | Status | Portal Entry | Lean Modules (`lean_contributions/`) | Summary |
| :--- | :--- | :--- | :--- | :--- |
| [#807](https://github.com/WolframInstitute/Rule30PrizeKit/pull/807) | Merged | [R30-20261224-ac53ad](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-ac53ad) | `Rule30ApexModels.lean` | NFA, UFA, parity-NFA, communication-tree, and two-way crossing lower bounds for the Rule 30 light-cone apex; `apex_flip_last_iff`, white-suffix rank cap, and `even_zero_cleared_bounds`. |
| [#818](https://github.com/WolframInstitute/Rule30PrizeKit/pull/818) | Merged | Kit only | `Rule30NonShadowing.lean` | Proves Rule 30 lacks both one-sided and two-sided shadowing (including metric and finite-horizon forms) and derives unbounded NFA state counts for column traces. |
| [#819](https://github.com/WolframInstitute/Rule30PrizeKit/pull/819) | Merged | [R30-20261225-ee0050](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261225-ee0050) | `Rule30OneStepWalshBarriers.lean`, `Rule30Certificates/OneStepWalsh.lean` | One-step Walsh coboundary framework: 9-site order-4 (scale 1, bound 24) and 11-site order-5 (scale 2, bound 106) certificates, single-layer impossibility, gap-3 degree raising, and density barriers. |
| [#820](https://github.com/WolframInstitute/Rule30PrizeKit/pull/820) | Merged | [R30-20261225-9aba46](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261225-9aba46) | `Rule30CubicFactors.lean` | Reversible local-factor closure, Patt's infinite cubic non-iterate family (refuting left-closing-implies-permutive at degree 3), left-permutive cubic classification, and exclusion of even degrees >= 4. |
| [#822](https://github.com/WolframInstitute/Rule30PrizeKit/pull/822) | Merged | Kit only | `Rule30ApexObstructions.lean` | Structural obstructions for `InG0` apex clearing: exact `2^N` bijection with even input bits, `(4^r + 2) / 3` cut rank cap, and anti-diagonal transducer characterization. |
| [#829](https://github.com/WolframInstitute/Rule30PrizeKit/pull/829) | Merged | Kit only | `Rule30TwoColumnEntropyEight.lean`, `Rule30Certificates/TwoColumnEntropyEight.lean`, `Rule30Certificates/StripButterfly.lean` | Minimized 32,615-state width-8 eastern-strip cover automaton and integer super-eigenvector proving `twoColCount a n <= 43 * (5235 / 2321)^n` (below `20 / 17` bits per step). |
| [#830](https://github.com/WolframInstitute/Rule30PrizeKit/pull/830) | Approved | Kit only | `Rule30LeftRichnessEight.lean`, `Rule30Certificates/LeftRichnessEight.lean`, `Rule30Certificates/StripButterfly.lean` | Refined 7,736-state width-8 strip cover and 12-step `48 / 5` super-eigenvector lowering the periodic left-word ceiling below `3 / 11` bits per cell and the hearing pair threshold to `3 / 22`. |
| [#832](https://github.com/WolframInstitute/Rule30PrizeKit/pull/832) | Merged | Kit only | `Rule30OrderSixWalsh.lean`, `Rule30Certificates/OrderSixWalsh.lean` | Completes the one-step Walsh staircase through order 6 (unit scale on 13 sites, bound 287,320, bit-packed SIMD FWHT), proves sharp minimum width `2d - 1` for orders 2–6 via Farkas-Parseval duals, and establishes all-order `PairGap3` syzygies and gauge invariance. |
| [#846](https://github.com/WolframInstitute/Rule30PrizeKit/pull/846) | Approved | Kit only | `Rule30SmallWidthFactors.lean` | Unconditional all-lag Boolean local-factor classification for widths 1 <= w <= 4 (8 dihedral Patt rules at width 4), infinite non-reversible composite family `pattAfterStep`, and failure of composition closure via `stepAfterPatt1`. |
| [#847](https://github.com/WolframInstitute/Rule30PrizeKit/pull/847) | Merged | Kit only | `Rule30PeriodicClockFork.lean` | Phase-aligned fork horizons beside periodic columns, exact renewal counts for multi-pulse double-black and odd-black metallic-ratio clocks, single-seed seven-cell bound `24 * 63^K / 53^K` with diagonal alignment, reader criteria, and finite-seed origin barriers. |
| [#857](https://github.com/WolframInstitute/Rule30PrizeKit/pull/857) | Approved | Kit only | `Rule30WidthFiveFactors.lean`, `Rule30Certificates/WidthFiveFactors.lean`, `Rule30Certificates/WidthFiveFactorsP0.lean`..`P7.lean` | Top-degree exclusion for all widths `w >= 2`, 18 quartic reversible families (36 with complements; 4 with asymmetric minimal inverse span 6), 38 distinct width-5 local factors, and 8-page byte-composed SIMD certificates classifying minimal-span width-5 cubic local factors as strictly `evolRule 2 q0`. |
| [#858](https://github.com/WolframInstitute/Rule30PrizeKit/pull/858) | Approved | Kit only | `Rule30AsymmetricReversibleFactors.lean` | Inverse-span rigidity for shift-commuting reversible Boolean maps, two-parameter marker-cascade family `cascadeRule` with exact minimal-span two-sided inverse `cascadeInvRule` (span gap `(m - 1) * s`, exact ANF degree `m + 2`), and realization of every degree `d >= 3` and lag `k` (including `k = 0`) as a contiguous width-`(d + 1)` non-permutive reversible factor filling the even-degree gap. |
| [#863](https://github.com/WolframInstitute/Rule30PrizeKit/pull/863) | Approved | Kit only | `Rule30OrderSevenWalshDual.lean`, `Rule30Certificates/OrderSevenWalshDual.lean` | Arbitrary spatial-offset Walsh coboundary obstructions for orders 2 through 5 at widths `m <= 2 * d - 2` via 17 interior spectral duals and algebraic edge exclusions, converse `PairGap3` monomial zero-column characterization, and non-monomial binomial-cluster (`ClusterGap3`) syzygies and gauge invariance (8 universal headlines; maintainer merges under the name `Rule30AnyOffsetWalsh`). |

## Directory Layout

- `lean_contributions/` — Snapshot of all 28 original Lean 4.35.0 modules and certificates mirroring `WolframInstitute/Rule30PrizeKit/lean/`.
- `scripts/` — Witness synthesis, automaton minimization, essay builders, and Lean certificate generators:
  - `colab_witness_search.py` — GPU/CPU Walsh nullspace and eastern-strip subset DFA search (`W = 4..8`).
  - `gen_twocol_w8_lean.py` — Emits `Rule30Certificates/TwoColumnEntropyEight.lean`.
  - `gen_left_richness_w8_lean.py` — Emits `Rule30Certificates/LeftRichnessEight.lean`.
  - `gen_order_six_walsh_lean.py` — Exact 520+-bit Babai + IRLS + 1-opt generator emitting `Rule30Certificates/OrderSixWalsh.lean`.
  - `synth_order_seven_walsh_dual.py` — Exact spectral dual synthesizer and Lean generator emitting `Rule30Certificates/OrderSevenWalshDual.lean`.
  - `build_avenue1_certificates.py`, `explore_avenue1_walsh_coboundary.py`, `gate_avenue2_feasibility.py`, `explore_g0_clearing.py`, `survey_frontiers.py`, and essay builders.
- `scripts/order6_solvers/` — Self-contained C++ (`-O3`) and Python solvers used to discover and LLL-reduce the order-6 primal and dual Walsh witnesses (`order6_walsh_helper.cpp`, `lll_int128.cpp`, `lll_bigint.cpp`, `probe_order6_walsh.py`, `reduce_d6_fast.py`, `run_synth_primal.py`, `synth_duals.py`).
- `data/` — Verified JSON certificates and probe outputs:
  - `data/order_six_walsh/` — Exact integer witnesses `psi_d2.json`, `psi_d3.json`, `psi_d6.json`, and `dual_d2.json` through `dual_d6.json`.
  - `data/order_seven_walsh/` — Verified 71-bit order-7 width-12 spectral duals (`spec_dual_d7.json`) and 17 interior-offset duals for orders 2 through 5 (`small_interior_duals.json`).
  - `data/colab/r30-search1/` — Tesla T4 search logs, `strip_W4..W8_cert.json`, and Walsh rank/feasibility outputs through order 7.
  - `data/local_explorations/` — Local doubles-separation and reduced Walsh probes.
- `submission/`, `submission_walsh/`, `submission_cubic/` — Abstracts, Markdown essays, and backup Lean files for the three Wolfram Prize portal submissions (compiled `.nb` notebooks are omitted from git; regenerate them via the official `MarkdownToNotebook.wl` tool from the portal).
- `rule30_umwelt/` — Two-Firewall blind causal discovery, counterfactual twin separation, co-resident Rival CEGAR, and Core Lean 4.35.0 certificate export prototype (`bridge/`, `learner/`, `narrator/`, `verify/`, `tests/`, `artifacts/`).
- `docs/` — Deep-research roadmap (`deep_research_avenues.md`), Avenue 1/2 analyses, and Round 1–5 synthesis reports.

## Blind Causal Discovery Prototype (`rule30_umwelt/` v0.2.0)

A self-contained Two-Firewall discovery testbed adapted to discrete causal media with variable bond rank (no fixed 24-bit words or constant bond rank 4):

- **Firewall 1 (`bridge/` + `learner/`):** Exposes only opaque stimulus-response handles (`ch_alpha` = hidden Rule 30, `ch_beta` = Rule 210, `ch_gamma` = Rule 90, `ch_tau5` = period-5 torus), fast eastern-strip transducers through width 7, and eastern even-slot drive probes (`probe_slot_drive`). An AST and token scanner (`assert_zero_rule30_math_leakage`) enforces 0 occurrences of 30 banned human Rule 30 math terms inside `learner/`.
- **Blind Variable-Rank Discovery & Twin Separation:** Exact GF(2) Gaussian elimination discovers rank staircase `[2, 6, 22, 86]` (recurrence `R_k = 4 * R_(k-1) - 2`) on `ch_alpha`, versus `[1, 1, 1, 1]` on `ch_beta` and `ch_gamma`, and separates all three counterfactual twins (`ch_beta` seam diverges at horizon 5: `200` vs `192`).
- **Quotient-Minimized Rival CEGAR & Super-Linear Pulse Discovery:** Loop 1 hardens a seam cover across widths `2..6` and applies iterative partition refinement with verified union-mask closure (`279 -> 185` states at width 6, growth base `2.34662`, multi-tick macro-token stats). Loop 2 refutes naive suffix-drive injectivity with a concrete absorption collision and saturates `128/128` collision-free cleared prefixes at `r = 7, d = 12` (`N = 19`). Sparse 2-pulse probing discovers silent pulses (`0, 3`), wave-extinguishing pairs (`(1, 3)` and `(2, 3)`), and quadratic clearing growth (`418` vs linear `(N + 1) / 2 = 24` at `r = 16, N = 48`).
- **Firewall 2 (`verify/` + `narrator/`):** Exports zero-placeholder Core Lean 4.35.0 proofs (`artifacts/Rule30UmweltCertified.lean`) using balanced `BTree` lookup and `allPow2` kernel checks to certify width-6 quotient closure, an end-to-end physical `Rule30TwoColumnEntropy.twoColCount` bound (`1000^n * twoColCount a n <= 19 * 2347^n`), strict improvement over Hedlund's `4 * 3^m` bound for all `m >= 10`, and all 8 conclusions (7 machine models) of `Rule30ApexModels.even_zero_cleared_bounds` on the saturated `M = 128` (`N = 19`) family, with post-hoc Rosetta attribution kept outside `learner/`.

```sh
python3 -m rule30_umwelt.cli
python3 -m unittest -v rule30_umwelt/tests/test_rule30_umwelt.py
# Optional live Lean 4.35.0 check against a prebuilt Rule30PrizeKit lean/ dir:
RULE30_KIT_LEAN_DIR=/path/to/Rule30PrizeKit/lean python3 -m rule30_umwelt.cli --verify-lean
```

## Reproducing the Lean Verification

Clone `WolframInstitute/Rule30PrizeKit` and follow its `setup.sh` to install Core Lean 4.35.0 (no Mathlib required for `Ruliology/`), then copy the modules into `Rule30PrizeKit/lean/`:

```sh
git clone https://github.com/WolframInstitute/Rule30PrizeKit
sh Rule30PrizeKit/setup.sh
cp -r lean_contributions/Ruliology Rule30PrizeKit/lean/
cd Rule30PrizeKit/lean
lake build Ruliology.CellularAutomata.Rule30Certificates.OrderSixWalsh
lake build Ruliology.CellularAutomata.Rule30OrderSixWalsh
lake env lean --run ../Check.lean Ruliology.CellularAutomata.Rule30OrderSixWalsh --claim partial \
  --headline Ruliology.CellularAutomata.Rule30OrderSixWalsh.thirteen_site_order_six_low_walsh_zero \
  --headline Ruliology.CellularAutomata.Rule30OrderSixWalsh.no_order_six_coboundary_width_le_ten \
  --headline Ruliology.CellularAutomata.Rule30OrderSixWalsh.pairGap3_coboundary_gauge_invariance
```

When compiling large certificate modules (`TwoColumnEntropyEight`, `LeftRichnessEight`, `OrderSixWalsh`), build one module at a time; peak RSS stays under 4.5 GB per module.

## Regenerating Certificates

To regenerate `OrderSixWalsh.lean` from the verified JSON witnesses in `data/order_six_walsh/`:

```sh
g++ -O3 scripts/order6_solvers/order6_walsh_helper.cpp -o /tmp/order6_walsh_helper
g++ -O3 scripts/order6_solvers/lll_int128.cpp -lm -o /tmp/lll_int128
python3 scripts/gen_twocol_w8_lean.py
python3 scripts/gen_left_richness_w8_lean.py
```

(`gen_order_six_walsh_lean.py` expects the intermediate LLL basis files generated by `scripts/order6_solvers/probe_order6_walsh.py` and `reduce_d6_fast.py` when run with `ORDER6_SCRATCH` pointing to a working directory.)
