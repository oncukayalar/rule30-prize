# Round 4 — Four Audited and Verified Rule 30 Deliverables

Date: 2026-12-25. All four packages selected by the user have been built in isolated git worktrees, cross-model audited with zero blockers, polished, rebuilt with zero errors and zero warnings, and verified with Check.lean (standard axioms only, zero sorry, zero native_decide). Protected directories (kit_pr_worktree for PR #807, submission/ for R30-20261224-ac53ad, and submission_walsh/ for R30-20261225-ee0050) remain untouched, and no external push or portal submission has been sent yet.

## 1. Deliverable Summary

| Deliverable | Branch / Path | Lines | Replayed Constants | Headlines Passing Check.lean |
| :--- | :--- | :--- | :--- | :--- |
| Rule30NonShadowing & Linear NFA | rule30-non-shadowing (wt_nonshadowing) | 890 | 267 | 7 / 7 (not_hasShadowing, not_hasMetricShadowing, traced_iff_width, not_hasTwoSidedShadowing, cols_nfa_states_unbounded, twoCol_nfa_states_linear_ge, cols_nfa_states_linear_ge) |
| Walsh Main-Branch PR | rule30-one-step-walsh (wt_walsh_pr) | 1,404 + 464 (1,868) | 506 + 95 (601) | 17 / 17 (linking Lean Verified R30-20261225-ee0050) |
| Cubic Factors (main PR) | rule30-cubic-factors (wt_cubic_factors) | 1,232 | 241 | 11 / 11 (reversible_is_local_factor, patt_cubic_non_iterate_factor, quadratic_left_closing_not_cubic, left_permutive_cubic_factor_classification, no_left_permutive_even_degree_ge_four, plus 6 companions) |
| Cubic Factors (3rd portal submission) | submission_cubic/essay.nb (5fb5915) | 1,120 | 232 | 7 / 7 (reversible_is_local_factor, reversible_comp_local_factor, patt_involutive_shift, patt_cubic_non_iterate_factor, quadratic_left_closing_not_cubic, evol_two_exact_degree_three, evol_three_not_degree_four) |
| Apex Obstructions & Horizon-14 Cert | rule30-apex-obstructions (wt_apex_obstructions, stacked on PR #807) | 2,571 + 289 (2,860) | 635 + 83 (718) | 6 / 6 (makeG0_unique, inG0_count_eq_pow, cut_even_f2_rank_cap, fixed_suffix_image_not_monotone, or_absorption_collision_family, apex_bounds_14_220) |

Total new verified Lean code: 7,970 lines across 7 files.

## 2. Portal Notebook Verification (submission_cubic/essay.nb)

- Fresh Wolfram MCP round-trip verification (session HOM6KeIL, 14 seconds):
  - allOk: True
  - lines: 1,120 (1,119 preserved newlines)
  - bytes: 7,697,443
  - noMsg: True
  - noPersonalPath: True (fallback replaced with portable FileNameJoin[{Directory[], "Rule30PrizeKit"}])
  - envHead: LeanEnvironment
  - kcHead: Success (KernelChecked)
  - noDagger: True
- Source character checks on explorations/Rule30CubicFactorsSubmission.lean: 0 double quotes, 0 backslashes, 0 sorry, 0 native_decide.

## 3. Cross-Model Audit Fixes Applied

- Griller A (auditing wt_nonshadowing, wt_cubic_factors, and submission_cubic): added credit line to Rule30CubicFactors.lean, reverted build_all.sh to match origin/main convention, fixed ¬ HasDegreeAtMostTwo docstring accuracy, removed internal T0/T1/T2 section labels, and replaced hardcoded local path in build_cubic_essay_md.py and submission_cubic/essay.nb.
- Griller B (auditing wt_walsh_pr and wt_apex_obstructions): removed unused Rule30ApexTransducer import, made repeatBlock, bitsToNat, 6 helper lemmas, and addSeen private, kept length_natToBits public (needed by apexTriangular14), appended (not proved here) to unformalized tightness remarks, switched README col 1 to slash notation Rule30Certificates/ApexTriangular14, and removed redundant direct certificate imports from Ruliology.lean in both wt_walsh_pr and wt_apex_obstructions.

## 4. Wolfram Memory Hygiene and Colab GPU Offload Plan

- Cause of the crash: spawning four separate Wolfram MCP sessions in one conversation caused each kernel to retain a multi-gigabyte Mathlib LeanLink environment alongside parallel Lean builds. Going forward, reuse one single Wolfram session and clear rule30Submission + ClearSystemCache[] immediately after each verification. System RAM after restart is 60 GiB total, 48 GiB available.
- Colab GPU offload via colab-gpu (scripts/colab_job.py):
  - Good fit for Colab L4 (12 cores, 52 GB RAM, 23 GB GPU, ~2.73 units/hr) or A100 (12 cores, 83 GB RAM, 40 GB GPU, ~9.59 units/hr): heavy Python/CUDA searches (d = 6..7 Walsh LLL lattices, N >= 16 apex triangular certificates, D(m) transfer-matrix sweeps) and high-memory Lean builds.
  - Keep local (single cleared session): license-bound Wolfram Engine notebook export and portal API submission (no private Wolfram credentials uploaded to Colab).
