# Milestone 1 — Round 1 Team Brainstorm Synthesis

> **Date:** December 25, 2026  
> **Panel:** **Claude Fable 5.2 (High)** (`ctx_8fc420be7bd4`), **Claude Opus 5.6 (XHigh)** (`ctx_09a56805e8e5`), **Gemini Neon (XHigh)** (`ecccde66-770a-4554-a5e6-49a8e8796567`)  
> **Mode:** Strictly read-only across `.` (`kit_pr_worktree` PR `#807` untouched). All 3 teammates have completed and paused (**0 active background tokens**).

---

## 1. Unanimous 3-for-3 Consensus

1. **Avenue 1 (Walsh Coboundaries) cannot solo-solve Problem 2 ($10k) — `<1%` solo odds.**
   - *Opus:* The true blocker is not arbitrary-pivot blowup, it is the **Karp extremal cycle** ([avenue1_exploration_results.md](../docs/avenue1_exploration_results.md) §4): the period-5 `3/5`-density torus orbit forces density range `[0, 3/5]` on every finite-window pointwise coboundary for `K = 5, 6, 7`.
   - *Fable:* Because `criterion_iff_problem2` is an exact equivalence, coboundaries shift Birkhoff sums by $O(1)$ and keep mean `-0.2` on the period-5 torus at every $d$. Reaching `Problem2` requires single-seed order-$\ge d$ spatial correlations decaying faster than $\|\widehat{\mathcal{O}}_d\|_{\ell^1}$ (`7.66 -> 15.72 -> 68.07 -> 215.4` at the $L^2$ optimum). Moreover, $V_d$ is not $T$-invariant (`T^n z_0` order-1 mass plateaus near `5e-3` for `n = 6..8`).
   - *Verdict:* High-value **Kit Contribution + Portal Submission**, not a solo $10k route.

2. **Avenue 3 (Rowland doubling depth `d(n) = o(2^n)` for 2D base-2 automaticity) should be deprioritized.**
   - *Opus (direction correction):* In [Rule30DiagramAutomaticity.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30DiagramAutomaticity.lean), `diagram t t = center t`, so 2D non-automaticity is *weaker* than 1D center non-automaticity (**prize-neutral**). Note that `not_finiteKernel_two_pow_of_d` only needs any subexponential bound on `d(m)` (not full `o(2^n)`).
   - *Neon:* Proved the exact cycle equivalence (`d(n) = o(2^n) ↔ P(m) ≠ O(m)`), a new elementary lower bound `d(n) ≥ ⌊(3n + 1)/2⌋` (`no_consecutive_d_steps`, verified `n = 0..20`), and identified three severe obstacles to upper-bounding `d(n)`: infinitely many finite odd $\Phi$-cycles on $\mathbb{Z}_2$, a legal density-benign backward half-plane $\Phi^{-s}(1)$, and strict depth beyond `center (2^n) = true` i.o.

3. **Only Two Direct $10,000 Cash-Prize Routes Exist (Both High-Risk Moonshots):**
   - **Avenue 5** ([Rule30HearingSixAndBarriers.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30HearingSixAndBarriers.lean), `21^b < 2^(24a+b)`, collapsing all periods at once). *Opus's warning:* all existing census theorems are ceilings on `pairSum`, not floors, and `pairSum` fails for Rules 90/150/210 — run a cheap 6-vs-7-cell threshold scaling check before committing real budget to verify it is a genuine ladder rather than a restatement of `Problem1`.
   - **Stepanov–Frobenius on $\mathbb{F}_2[[X]]$** ([Christol.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/equivalents/Rule30Equivalents/Christol.lean)) — promoted by Opus above Avenue 3 on payoff (targets the strong center-column statement directly), though lacking a known source of high vanishing order.
   - **Avenue 4 (`CQ01` Period-2 exclusion):** Unconditional all-`T` Period-2 would be mathematically novel, but Opus flagged that `G_exact_val_drop` consumes 1 bit of 2-adic control per step and dual-tower theorems only eliminate rational orbits one by one — low scaling ceiling beyond Period 2.

---

## 2. How the Three Reports Unlocked Our Top Two Targets

### Target A — Avenue 2: `sw1sh`'s $2^{\Omega(N)}$ Exponential Light-Cone Bound ([Rule30ApexModels.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30ApexModels.lean))

Ranked **#1 for major new mathematical breakthrough** by both **Opus 5.6** and **Fable 5.2** (builds directly on approved PR `#807` across DFA, NFA, co-NFA, UFA, $\oplus$FA, CommTree, and 2-way crossing; note honestly that it is row-input apex complexity, **not** fixed-seed `Problem3`, without self-reducibility).

- **Opus's brute-force minimal variable-length clearing table (`r = 1..7`):**

| `r` | `1` | `2` | `3` | `4` | `5` | `6` | `7` |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Minimal clearing pairs `d_min(r)` | `1` | `2` | `4` | `7` | `9` | `10` | `12` |
| `sw1sh` envelope `2r - 1` | `1` | `3` | `5` | `7` | `9` | `11` | `13` |
| Increment over `r - 1` | — | `1` | `2` | `3` | `2` | `1` | `2` |

  - Do **not** chase the tight `2r - 1` bound (exact equality at `r = 4, 5`). Target a slack linear bound (`d <= 3*r`) — **any** linear `C * r` gives $2^{\Omega(N)}$ across all 7 models!
  - Proposed 1-hour gate: test inductive `<= 3`-pair extensibility from `L'` to `L` for `r = 3..7`.

- **Neon's structural breakthrough — surjectivity is NOT needed!**
  - Fixed-length `|S| = 2(2r-1)` actually **fails at `r = 5`** (`31/32`, missing `'11000'`), while cumulative `|S| <= 2d` succeeds (`1, 2, 4, 7, 9, 10`).
  - Trace capacity bottleneck: distinct `d`-step left-boundary 2-column traces of `G0_{2d}` grow only as `T(d) ~ 1.58^d` (`2, 4, 8, 14, 22, 40, 66, 108, 174, 278, 444, 694` for `d = 1..12`), forcing any surjective clearing proof to have `d >= 1.51*r`.
  - Influence of `ev ↦ b` at `r = 4, d = 7` is maximally scrambled (`0.33–0.62`), ruling out causal bit-by-bit selection; `Back^d(0^{2r})` misses `2/16` prefixes at `r = 4` up to `d = 13`.
  - **Key unlock (`apex_bounds_of_psiOdd_inj`):** Plugging `L i := (makeG0 (0^r ++ ev i)).take (2*r)` and `S i := makeG0 (ev i)` into `even_zero_cleared_bounds` **automatically discharges 5 of 6 hypotheses** using existing lemmas (`makeG0_append_split`, `length_makeG0`, `makeG0_inG0`, `makeG0_even_bit`). Only injectivity `Function.Injective (fun i => psiOdd r (ev i))` remains — so proving **`|Im(psiOdd_{r, Cr})| >= c^r` for *any* `c > 1`** proves the full $2^{\Omega(N)}$ theorem!

### Target B — Avenue 1: High-Impact `Kit Contribution` + Portal Submission Package

Ranked **#1 for cleanest, highest-certainty universal Lean 4 formalization** by **Gemini Neon** (and recommended by **Fable 5.2** and **Opus 5.6** as a crisp time-boxed deliverable).

- **Fable's nullspace $L^2$ minimization (float64; needs exact integer rounding before Lean):**

| `d` | Nullspace dim (`2·3^{d-2}+1`) | True min `||O_d||_2 / S` (old pivot) | Min `||O_d||_∞ / S` bracket (old pivot) | Spectral `l1` (old) | `osc(Psi)` endpoint bound (old) |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `2` | `3` | **`2.205`** (`3.00`) | `[2.21, 3.69]` (`5.0`) | `7.66` (`10.0`) | **`6.14`** (`6.0`) |
| `3` | `7` | **`2.499`** (`12.06`) | `[2.50, 6.21]` (`35.0`) | `15.72` (`69.67`) | **`9.69`** (`40.67`) |
| `4` | `19` | **`5.623`** (`45.11`) | `[5.62, 13.03]` (`137.32`) | `68.07` (`460.03`) | **`22.27`** (`164.27`) |
| `5` | `55` | **`9.784`** (`686.54`) | `[9.78, 24.73]` (`2226.08`) | `215.4` (`12862.17`) | **`47.24`** (`3032.67`) |

  - Adding just 2 extra sites cuts min $L^2$ by `2.2–2.5×` (`d = 4`: `5.62 → 2.26`, `osc(Psi) = 13.6`, $L^\infty = 8.25$); 4 extra sites drop `d = 2, 3` below `1`.
  - Yields a **1-tick 9-site `d = 4` sharpening** of [Rule30FixedWalsh.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30FixedWalsh.lean) cutting endpoint error from `296` (12 sites, 2 ticks) to **`~22`** (9 sites, 1 tick)!

- **Neon resolved `d = 6` in 2.7s (resolving Fable's #1 uncertainty & correcting Opus's `d = 5` ceiling impression):**
  - Via the exact left-permutive bidiagonal **$\mathcal{L}$-chain reduction**, **`d = 6` succeeds on `[-1, 11]` (`M = 11 = 2d - 1`) at `r_min = 8`** (verified mod `100003` and `100019`; `r = 6, 7` and `M = 10` all fail!).
  - Proved a **3-line Single-Layer No-Go Theorem** for `d >= 4` (`⟨(-1)^{x_1 ∨ x_2}, \mathcal{L} g_0⟩ = \widehat{g_0}(\emptyset)`).
  - Identified the exact critical mechanism of `M = 2d - 1` (adjacent pairs kill degree 1; gap-2 chain `{0, 2, ..., 2d-2}` first fits at `M = 2d - 1`) and the cleanest **Fredholm dual target** for `∀ d : Nat`.

- **Fable's extra universal (zero-table) Lean theorems ready to bundle:**
  1. **All-`k` Sparse Monomial Lift:** For any $S$ with all gaps $\ge 3$, `phi_S = (-1)^{k+1} 2^{k+1} chi_{(S+1) ∪ {max S + 3}}` lifts `chi_S` cleanly to order $\ge k + 1$ (verified on 200/200 random sparse masks).
  2. **All-`d, J` Iterated-Koopman Telescoping Identity:** `z_0 + (T - I) sum_{j<J} L_d^j z_0 = sum_{j<J} P_{>=d} T L_d^j z_0 + L_d^J z_0` (`d = 2` contracts at exact rate `2^-J`, giving `||Psi_2||_inf <= 2`, `||O_2||_2 = 1`).
  3. **Opus's Barrier 5:** Period-5 `3/5`-density torus witness proving no finite-window pointwise coboundary can beat density `3/5` (blocking wasted future effort).
  4. **Measure-rigidity corollary (`d <= 6`):** Any $U$-invariant measure with zero spatial correlations of order $\ge d$ has zero single-site bias.

---

## 3. Two-Track Strategic Comparison

| Criterion | Avenue 2 (`2^Omega(N)` Apex) | Avenue 1 (Walsh Package) | Avenue 5 (6-Cell Squeeze) | Avenue 4 (`CQ01` P2) | Avenue 3 (`d(n)`) |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **Cash Prize ($10k) Reach** | None directly (apex ≠ P3) | `<1%` solo (Karp 3/5) | **Direct P1 (all periods)** | Subcase P1 (period 2 only) | None (wrong direction) |
| **Novelty / Kit Impact** | **Very High** (7 models, `sw1sh`-invited) | **High** (10× tighter + barriers) | Infinite if solved | Moderate | Low (bonus lemma only) |
| **Proof Certainty** | Medium (needs `|Im(psiOdd)| >= c^r` or `<=3` extension) | **Very High (~100%)** | Very Low (circularity risk) | Low–Medium | Very Low (3 obstacles) |
| **Recommended Next Gate** | Test `|Im(psiOdd)| >= c^r` / `<= 3`-pair rule (`0` teammate tokens) | Single-agent exact Lean build | 6-vs-7-vs-8-cell threshold test (`0` teammate tokens) | Defer | Defer |

---

## 4. Disagreements & Corrections Reconciled
- **Bounded-weight ceiling at `d = 5` (Opus vs. Neon):** Opus interpreted `avenue1_exploration_results.md` mod-$p$ failures (`r <= 5` for `d = 6`) as a `d = 5` ceiling. **Neon resolved this conclusively:** `d = 6` passes on `[-1, 11]` at **`r_min = 8`** (`r = 6, 7` fail; verified modulo two primes `100003` and `100019`).
- **Exponential growth of `||O_d||_2` (initial script vs. Fable):** Our initial script's `3.00 → 12.06 → 45.11 → 686.54` was largely arbitrary-pivot bloat; **Fable showed** the true nullspace minimum is `2.21 → 2.50 → 5.62 → 9.78` (and only `2.26` at `d = 4` with 2 extra sites).
- **Avenue 3 direction to `Problem1` (Roadmap vs. Opus):** **Opus caught** that `diagram t t = center t` makes 2D non-automaticity *weaker* than 1D center non-automaticity, so closing base-2 2D automaticity gives **no** implication toward `Problem1`.
