# Round 2 Team Audit, Verified Walsh Resubmission, and Next Flagship Frontiers

Date: 2026-12-25. All four Round 2 read-only Claude teammates settled with succeeded outcomes. Protected deliverables (submission/ for R30-20261224-ac53ad and kit_pr_worktree for Rule30PrizeKit PR #807) were untouched. No portal submission was sent in this pass; resubmission waits for explicit user confirmation.

## 1. Ready Now — Polished and Round-Trip-Verified Walsh Submission (Supersedes R30-20261225-9a6fb3)

Audit source: Claude Fable 5.2 High #1 (ctx_c940bc03111c). Every check passed independently in Python before edits, and every edit has now been built and verified in Lean 4 and Wolfram 14.3.

### Applied fixes
- Lean module ([Rule30Submission.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/Rule30Submission.lean), mirrored to [Rule30OneStepWalshBarriers.lean](../explorations/Rule30OneStepWalshBarriers.lean)): dropped private on psi4 and psi5 with 1-line docstrings so LeanLink TypeForm prints clean names without dagger suffixes; deleted unused walshChar; made cell_eq_evol_seed private; promoted universal theorems scoreLittleO_iff_problem2_of_coboundary and problem2_of_coboundary_correlations to public; dropped "exact" before "all-interval telescoping bound" in the module docstring; tightened single_column_coboundary_barrier docstring to match its linear sum inequality.
- Prose fixes: [abstract.md](../submission_walsh/abstract.md) T1 corrected Rule30FixedWalsh description to a 12-site two-tick observable built from an 8-site potential; [build_avenue1_essay_md.py](../scripts/build_avenue1_essay_md.py) T2-T4 tightened wording on proved bounds 24/106, linear-growth barrier phrasing, and 130/562 vanishing coefficient counts over 512/2048 windows.
- Notebook newline box fix: [build_and_verify_walsh_essay.wl](../scripts/build_and_verify_walsh_essay.wl) applied the fixedIcon InterpretationBox patch to [essay.nb](../submission_walsh/essay.nb) and verified exact round-trip decoding via MakeExpression[leanCell, StandardForm].

### Verification results
- lake build Rule30Submission: Build completed successfully (4,067 jobs), 0 errors, 0 warnings.
- Check.lean --claim partial across all 5 headlines: verdict pass, 622 replayed constants (down from 627 after removing unused walshChar), importsStatements true, newAxioms empty, axioms restricted to propext, Classical.choice, and Quot.sound.
- Independent Python audit: psi4 has 128 leaves, range [-12, 12], oscillation 24, unit scale 1, 0/130 nonzero modes below weight 4, weights 4:70, 5:89, 6:67, 7:28, 8:7, z0 coeff 0, torus drift -1; psi5 has 512 leaves, range [-53, 53], oscillation 106, scale 2 (primitive GCD 1), 0/562 nonzero modes below weight 5, weights 5:292, 6:361, 7:281, 8:156, 9:54, 10:11, 11:1, z0 coeff 0, torus drift -2. Over 4,000 steps from a single black cell, largest gap is 16 (bound 24) and 73 (bound 106).
- Wolfram round-trip verification (session c8beQWHi): BUILD_SECONDS 36.7s, ICON_REPLACED_COUNT 1, FILE_BYTES 3,510,571, INPUT_CELLS 11, HAS_ICON True, HAS_MSG False, EXACT_LINE_COUNT 1,851, EXACT_SOURCE_MATCH True, HELD_STR_NEWLINES 1,850, HELD_STR_LEN 91,149, FRESH_EVAL_SECONDS 14.4s, ENV_HEAD LeanEnvironment, KERNEL_CHECK_HEAD Success -> KernelChecked, NO_DAGGER True, ALL_OK True.

### Main-branch Kit PR blueprint (for Rule30PrizeKit main)
- Split tables, Vec, fwht, allLowZero, pullStep, and decide +kernel checks into Rule30Certificates/OneStepWalsh.lean; keep universal theorems and proofs in Rule30OneStepWalshBarriers.lean.
- Reuse Rule30FixedWalsh.{spin, timeSum, centerSpin, center_count}, Rule30Realization.evol_seed, and Rule30BulkStationaryDensity.{torusCell, periodicRow, torus_realized}.
- Lead the PR with universal statements (scoreLittleO_iff_problem2_of_coboundary, problem2_of_coboundary_correlations, no_single_layer_order_four_coboundary, sparse_monomial_degree_raising, barriers) and frame psi4/psi5 as certificate witnesses.

## 2. Per-Problem 3-Model Triad Architecture Going Forward

Per user direction, each selected problem will run with a 3-model diverse triad: 1 Claude Fable 5.2 High + 1 Claude Opus 5.6 XHigh + 1 Gemini Neon XHigh. One constructs or extends the Lean formalization, while the other two bring independent angles and adversarially grill definitions, edge cases, novelty claims, and proof shortcuts before anything is merged or submitted.

## 3. Flagship Problem Portfolio Discovered in Round 2

### Triad 1 — Apex Clearing via East-Indexed Transducer Map (extending PR #807)
Source: Claude Opus 5.6 XHigh #1 (ctx_63b8d24553b2).

- Constructive collapse: Indexing row w of length 2N from the east (e_j = row[2N - j]), the mirrored recursion L_0[j] = e_j, L_{s+1}[j] = L_s[j+2] XOR (L_s[j+1] OR L_s[j]) gives InG0 w iff w[2N-1] = false and L_s[2] = L_s[3] for every s <= N-2. Verified against brute force for N = 2..8.
- Exact solve, not search: At every step, e_{3+2s} enters L_s[3] as a bare XOR summand, so for each choice of e_{2+2s} exactly one e_{3+2s} works. Measured branching histogram is identically 2 surviving extensions at every node ({2: 30} at N=6, {2: 510} at N=10, {2: 8190} at N=14, {2: 131070} at N=18), yielding exactly 2^N rows of length 2N.
- Core map: Even indices are free parameters and odd indices are forced. The entire clearing obligation for even_zero_cleared_bounds reduces to the image size of Phi_{r,d} : {0,1}^d -> {0,1}^r (free even suffix bits to forced odd prefix bits with prefix even bits pinned white).
- Exact M*(r,N) growth: Best M at N = 12..19 is 33 (r=6), 50 (r=6), 63 (r=7), 87 (r=7), 104 (r=7), 149 (r=8), 185 (r=8), 251 (r=9), compared to the kit's floor((N+1)/2) = 10 at N = 19 (25x gap, scaling as M ≈ 2^(0.42 N) ≈ 1.338^N).
- Full-family saturation d_min(r) = 1, 2, 4, 7, 9, 10, 12 for r = 1..7. Block concatenation (c >= 2) is strictly worse.
- Soliton tiers: k <= 1 gives r+1 at N ≈ 2.6r (strictly worse than N/2). k <= 2 gives (r^2+r+2)/2 (all 29/29 clear at r=7, d=11), yielding Omega(N^2) (≈ N^2/13.5) simultaneously across DFA, NFA, UFA, XorNFA, CommTree, and c-crossing TwoWayDFA — first super-linear universal bound in the kit for every model except DFA. Tier B targets d = 3r (slack everywhere, avoiding tight 2r-1), yielding 2^(N/4).
- Obstruction: Phi is nonlinear (XOR plus OR), so F_2 rank cannot prove surjectivity, and d_min increments (1, 2, 3, 2, 1, 2) are non-monotone.
- Triad plan: Construct Step 0 + Step 1 (east-indexed recursion and exact 2^N bijection) in Lean first, pursue Tier A (2-soliton Omega(N^2)), and use the other two models to grill potential proofs of Tier B (surjectivity for C = 3) and test alternative non-even-zero generalized prefix families.

### Triad 2 — Rule 30 Non-Shadowing and Two-Column Entropy
Source: Claude Opus 5.6 XHigh #2 (ctx_30b07e09c846).

- Compiled proof archived at [Rule30NonShadowing.lean](../explorations/Rule30NonShadowing.lean) (287 lines, Core Lean 4, no sorry or native_decide, incremental build under 0.5s, axioms propext, Classical.choice, Quot.sound).
- Theorems: fatal_jump (one jump outside |p| <= M yields a finite-horizon two-column history realized by no orbit), pseudo_not_traced, not_hasShadowing (one-sided time, already failing at radius R = 1), not_hasTwoSidedShadowing (two-sided time using left-permutive backward preimage pre_spec), and nfa_states_unbounded (for every k there is a finite horizon n where no k-state NFA recognizes TwoCol up to length n).
- Bypasses compactness, surjectivity, and subset construction entirely via Rule30TwoColumnNotRegular.separated plus infinite_pigeonhole.
- Two-column entropy data (still open as a theorem): exact K(m) and D(m) computed up to m = 17. K(17) = 3,171,159 and D(17) = 801,341 (D/D_prev ≈ 2.2037, D/2^17 = 6.114), versus Rule 210's K_210(17) = 1,245,184 and D_210(17) = 131,072. Balance identity D(m+1) = 2(D(m) - lost) + new with new / (2 * lost) ≈ 1.43 at m = 13, 14. D(m) >= K(m-2) holds for m = 2..17 (root 2.2056, likely overtaken eventually), making D(m) >= K(m-3) (root 2.1069) the safer asymptotic target. Finite-length DFA lower bounds for class words at n = 4..12: 3, 4, 6, 10, 16, 29, 59, 104, 164.
- Triad plan: Adversarially verify HasShadowing / HasTwoSidedShadowing against Kůrka and Jalonen–Kari literature, audit whether the module cleanly upgrades Rule30TwoColumnNotRegular for a main-branch PR + portal submission, and probe whether a quantitative D(m) >= K(m-3) injection or explicit NFA rate exists.

### Triad 3 — Cubic Reversible Factors and Left-Permutive Degree Gap
Source: Claude Fable 5.2 High #2 (ctx_c49034b4fb57).

- Refuted naive conjecture: "No minimal-span local factor has ANF degree 3" and "all lag-1 factors are shifted iterates" are both FALSE for two independent reasons.
  1. evol x 2 has exact ANF degree 3 (not 4); the iterate degree sequence is 1, 2, 3, 5, 7 for t = 0..4 (2t - 1 for t >= 2), matching Rule30AlgebraicDegree.
  2. Reversible cellular automata yield infinite non-permutive, non-iterate local factors at every lag. Patt's family Phi_s = x_s XOR (x_0 AND (NOT x_2s) AND x_3s) on width 3s + 1 is cubic, minimal-span, non-permutive, and involutive up to shift.
- Exhaustive search (widths 2..5, lags 1..3): width 2 has 0 factors; width 3 has 2 (Rule 30 & complement); width 4 has 8 (all 65,536 rules checked: all 8 cubic, reversible, non-permutive); width 5 has 19 up to complement out of 2^30 (evol x 2 plus 18 degree-4 reversible rules). Width 6 bounded cubic probe found 4 reversible rules (8 with complement), and the composite rho o F (width 6, degree 5, non-injective) is the first non-iterate, non-reversible factor.
- Corrected universal blueprint (Rule30CubicFactors, ~700-950 lines, 2-3 min build):
  - T1 (~350-450 lines): Infinite Patt reversible cubic family on width 3s + 1 plus general reversible-closure lemma (M o pi factor at lag k), proving quadratic_left_closing_imp_left_permutive is sharp at degree 2.
  - T2 (~350-500 lines): Left-permutive cubic classification (t <= 2) and all-degree gap (2t - 1 <= d, excluding every even degree >= 4 for left-permutive minimal-span factors).
- Triad plan: Formalize T1 and T2 (comparing direct FSM Route A vs bridge Route B to Rule30AlgebraicDegree), and grill the conjecture that every local factor is rho o (shifted iterate) and every right-closing factor is reversible.

## 4. Deprioritized Diagnostics (Save Budget)

- Avenue 5 (eastern k-cell Problem 1 ladder): Strictly descending, not formally circular, but geometrically converged. 4-cell threshold 0.160964 (1/6.2126) -> 5-cell 0.142701 (1/7.0077) -> 6-cell 0.141347 (1/7.0748). Gain collapsed 13.5x; remaining ladder worth roughly 0.0001 near 1/7.08. Masked channel lower bounds max_c #o for n = 3..10 are 4, 5, 7, 9, 11, 14, 18, 21 (ratios mostly above 1.1892 needed for 1/8). Do not spend further budget widening k.
- Avenue 3 (2D diagram base-2 automaticity): d(0..22) runs 1..55 (~2.4n), refuting E <= 16; not_finiteKernel_two_pow_of_d already uses the weakest hypothesis, and diagram non-automaticity does not imply Problem 1. Wait for new period-doubling mathematics.
