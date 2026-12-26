# Round 5 — Overnight Colab T4 GPU Witness Search Results

Date: 2026-12-26. Job r30-search1 ran on a Google Colab Tesla T4 (14.56 GB VRAM, 12.67 GB RAM, 2 CPUs, PyTorch 2.14.1+cu130, NumPy 2.4.6, SciPy 1.16.3) in 1,825.11 seconds (30m36s total including fetch and shutdown). Compute units used: 0.68 (2,152.85 -> 2,152.17). Confirmed 0 active Colab sessions remaining (usage rate 0.00/hr).

All fetched outputs live in [out/](../data/colab/r30-search1/out/), including [summary.json](../data/colab/r30-search1/out/summary.json), [walsh_results.json](../data/colab/r30-search1/out/walsh_results.json), [twocol_entropy_results.json](../data/colab/r30-search1/out/twocol_entropy_results.json), and [job.log](../data/colab/r30-search1/job.log).

## 1. High-Order One-Step Walsh Coboundaries (Orders d = 4..7)

Every tested window up to order d = 7 on the tight [-1, 2d - 1] window and shifted [-2, 2d - 2] window is **feasible** over both 31-bit primes (2147483647 and 2147483629) and to <= 9e-14 relative residual in float64.

| Order d | Obs Window | Vars | Rank / Rows | Nullity | Opt L2 / S (or min-norm L2) | IRLS L_inf / S | IRLS osc / S | Exact Int Cert | Time (s) |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 4 | [-1, 7] | 127 | 108 / 129 | 19 | 5.6228 | 16.2587 | 22.0463 | Verified (CRT, S=138,432) | 50.3 |
| 5 | [-1, 9] | 511 | 456 / 561 | 55 | 9.7836 | 33.0150 | 44.6620 | Verified (CRT) | 65.4 |
| 6 | [-1, 11] | 2,047 | 1,874 / 2,379 | 173 | 16.6529 | 57.9772 | 85.3203 | Verified (CRT, ~10^104 S) | 239.9 |
| 6 | [-2, 10] | 2,047 | 1,874 / 2,379 | 173 | 27.9822 | 102.2319 | 135.8416 | Verified (CRT, ~10^104 S) | 238.4 |
| 6 | [-1, 12] | 4,095 | 2,879 / 3,472 | 1,216 | 4.7710 (min-norm) | 21.6988 (min-norm) | 26.1515 (min-norm) | Verified (CRT, ~10^42 S) | 472.0 |
| 6 | [-2, 11] | 4,095 | 2,879 / 3,472 | 1,216 | 5.8992 (min-norm) | 32.1216 (min-norm) | 36.0149 (min-norm) | Verified (CRT, ~10^38 S) | 471.6 |
| 7 | [-1, 13] | 8,191 | 7,577 / 9,948 | 614 | 27.6504 (min-norm) | 140.6209 (min-norm) | 204.7213 (min-norm) | Feasible (skip >5000 piv) | 139.1 |
| 7 | [-2, 12] | 8,191 | 7,577 / 9,948 | 614 | 39.1829 (min-norm) | 177.7941 (min-norm) | 273.4179 (min-norm) | Feasible (skip >5000 piv) | 139.2 |

Key observations:
- The tight-window nullity sequence is 7, 19, 55, 173, 614 for d = 3..7, breaking above the earlier 2 * 3^(d - 2) + 1 guess (163 at d = 6, 487 at d = 7).
- True min-L2 growth on [-1, 2d - 1] is 5.6228 -> 9.7836 -> 16.6529 (ratios 1.74, 1.70).
- Giving d = 6 just one extra site ([-1, 12]) jumps nullity from 173 to 1,216 and cuts min-norm L2 from 16.90 down to 4.77 (oscillation 26.15).
- Note: d = 7 on [-1, 14] (16,383 vars) was cleanly skipped by the 1,800 s budget guard.
- Exact integer d = 6 potentials saved in walsh_d6_*_psi.json are mathematically verified (low_nonzero_count = 0), but need LLL/small-scale reduction before Lean 4 formalization because HiGHS hit the 45 s limit and CRT denominators are ~10^38 to 10^104.

## 2. Two-Column Eastern-Strip DFA Entropy Certificates (Widths W = 4..9)

| Width W | Raw States | Minimized States | Spectral Radius rho | Certified Bound P/Q | Bits per Step (log2 P/Q) | Violations | Cert File |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 4 | 26 | 17 | 2.392017 | 12106/5061 | 1.258228 | 0 | strip_W4_cert.json |
| 5 | 100 | 67 | 2.346617 | 22199/9460 | 1.230583 | 0 | strip_W5_cert.json |
| 6 | 598 | 373 | 2.307922 | 13109/5680 | 1.206595 | 0 | strip_W6_cert.json |
| 7 (kit baseline) | 4,594 | 2,555 | 2.276921 | 148/65 | 1.187086 | 0 | strip_W7_cert.json |
| 8 (NEW) | 65,798 | 32,615 | 2.255492 | 5235/2321 | 1.173443 | 0 | strip_W8_cert.json (920 KB) |
| 9 | 350,000+ (capped) | — | — | — | — | — | state_cap_reached at 7.2 s |

## 3. Recommended Next Lean 4 Building Block

Formalize the new width-8 eastern-strip certificate [strip_W8_cert.json](../data/colab/r30-search1/out/strip_W8_cert.json) (32,615 minimized states, 24-bit integer super-eigenvector, 0 violations) extending `Rule30TwoColumnEntropy` from 148/65 (1.187086 bits/step) down to 5235/2321 (1.173443 bits/step) — a sharp, directly checkable kit upgrade (and optionally run a fast local 48 GB RAM check for W = 9 if we want to see how much further it drops!). Note: 24-bit packed tree encoding of 32,615 states will be ~100 KB of hex literals, well suited for kernel-checked `decide +kernel` in Lean 4 once chunked cleanly.
