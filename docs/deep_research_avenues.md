# Rule 30 Prize: Deep Research Roadmap Across Mathematical Branches & 2026 AI+Lean Breakthroughs

> **Date:** December 25, 2026  
> **Scope:** Comprehensive synthesis of viable attack avenues toward the three **$10,000 Rule 30 Prize problems**, grounded in the formalized equivalences of [CATALOG.md](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/equivalents/CATALOG.md), 724 verified portal submissions through December 24, 2026, and late-2026 AI+Lean mathematical breakthroughs.

> [!NOTE]
> Throughout this document, **proved theorems/barriers** in `Rule30PrizeKit`, **open sufficient reductions** (`problem1_of_*` / `problem2_of_*`), and **speculative cross-branch strategies** are explicitly distinguished. As of December 24, 2026, all three $10,000 prizes remain open.

---

## 1. Executive Overview & Logical Map of the Three Prizes

The Rule 30 Prize poses three questions about the single-black-cell evolution $c(t) = \mathrm{cell}(t, 0)$ under the local rule $x'(p) = x(p-1) \oplus (x(p) \lor x(p+1))$:

| Prize | Formal Statement in Kit | Value | Verified Partial Status |
| :--- | :--- | :--- | :--- |
| **Problem 1** | `Rule30Prize.Problem1`: `¬ EventuallyPeriodic center` | $10,000 | Excluded for $T + P < 131{,}055$ (and $P=1$ unconditionally; $P \le 4096, T \le 8192$ in kernel) |
| **Problem 2** | `Rule30Prize.Problem2`: limiting black density $1/2$ (`blackCount n / n → 1/2`) | $10,000 | Bulk stationary ceiling $3/5$ proved ([Rule30BulkStationaryDensity.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30BulkStationaryDensity.lean)); equivalent to order-$\ge 4$ Walsh score cancellation ([Rule30FixedWalsh.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30FixedWalsh.lean)) |
| **Problem 3** | `Rule30Problem3.Problem3`: no 1-tape TM computes `center n` from binary LSB-first $n$ in $C(n+1)$ steps (plus `Problem3Verbal` $o(n)$ and model-independent `Problem3Robust` $n^{o(1)}$) | $10,000 | Quadratic-time 1-tape TM upper bound known; light-cone apex lower bounds up to $\omega(N^2)$ DFA and $N$-width NFA/UFA/$\oplus$FA/2-way crossing ([Rule30ApexModels.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30ApexModels.lean)) |

```mermaid
flowchart TD
    Normal["Normality of c (base 2)"] --> Disj["Disjunctive (every word occurs)"]
    Normal --> P2["Problem 2 ($10k): Density 1/2"]
    Disj --> P1["Problem 1 ($10k): Non-periodic center"]
    P3["Problem 3 ($10k): No O(n) 1-tape TM"] --> P3V["Problem3Verbal: No o(n) 1-tape TM"]
    P3V --> P3R["Problem3Robust: No n^o(1) TM"]
    P3R --> NotAuto["Not 2-automatic / C(X) transc. over F2(X)"]
    NotAuto --> P1
    Walsh["Walsh Coboundary Cancellation (ord >= d)"] <--> P2
    CQ01["Coupled CQ01 (free_bits_no00_no11111)"] --> NoP2["No Eventual Period 2"]
    SixPairs["Eastern 6-Cell Pairs (21^b < 2^(24a+b))"] --> P1
    Diag2["Rowland d(n) = o(2^n)"] --> Not2D["2D Diagram Not 2-Automatic"]
    Frozen["Frozen-Boundary Conjecture (8 maps)"] --> FinConf["FinConf (no finite row EP)"]
    FinConf --> P1
```

Key structural relations:
- `Problem1` and `Problem2` are **logically independent** as properties of binary sequences (`(01)^∞` satisfies `P2` not `P1`; sparse aperiodic sequences fail `P2`).
- `Problem3` (even in its weakest model-independent form `Problem3Robust`) **implies `Problem1`**, because every eventually periodic (or 2-automatic) sequence is computable in $O(\log n)$ 1-tape TM steps.
- `Problem2` **plus** unbounded discrepancy $N(n) - n/2$ implies `Problem1`. Oscillating discrepancy (unbounded above and below) implies `Problem1` without assuming density $1/2$.
- **54 formal equivalences** of `Problem1` are cataloged in [CATALOG.md](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/equivalents/CATALOG.md) (163 `problem1_iff_*`, 49 `problem1_of_*`, 17 `problem2_iff_*`, and 4 `problem2_of_*` theorems).

---

## 2. The Four Proved Barriers Any Viable Attack Must Clear

Before selecting a branch of mathematics, any candidate proof must clear four **machine-checked barrier theorems** already in the kit:

### Barrier 1: The Linear / Left-Permutive Barrier
- **Source:** [Rule30Realization.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30Realization.lean) (`Rule30Realization.barrier`).
- **Statement:** Elementary Rules **90, 150, and 210** share Rule 30's left-permutivity ($l \oplus f(c,r)$), Jen's two-column aperiodicity theorem, masked Jen, surjective open trace map, fair-coin mixing, and Hedlund balance — yet **their single-seed center columns are eventually constant**.
- **Consequence:** Purely topological, left-permutive, or additive-invariant proofs cannot prove `Problem1` or `Problem2`. A viable proof **must** engage the quadratic carry/OR nonlinearity $c \lor r = c \oplus r \oplus cr$ (e.g., via Duhamel's formula `CenterFormulas.center_duhamel` separating Rule 30 from Rule 150).

### Barrier 2: The Finite-Abstraction & Local Ranking Barriers (`B1`, `B2`, `B6`)
- **Source:** [Rule30ZeroBoundaryBarriers.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30ZeroBoundaryBarriers.lean).
- **Statement:** On the uncoupled Period-2 integer iteration `Q01` ($F(Y) = (Y \gg 1) \oplus (Y \mathbin{|} 2Y)$), truncated alternating stripes `trunc n` survive for $n$ steps before dying at $n + 1$. Consequently:
  - **B1** (`no_finite_abstract_ranking`): no ranking through any finite state abstraction strictly decreases along surviving double steps.
  - **B2** (`no_local_ranking`): no function of `(width, wall window, edge window)` into `Nat` strictly decreases.
  - **B6** (`no_edge_dfa_ranking`): no edge-reading DFA of any state count yields a decreasing ranking.
  - **Two-sided barrier** (`no_joint_local_ranking`): truncations of the period-4 orbit `c7` (black at $p \equiv 6 \bmod 7$) keep column 0 alternating for $\approx 7N$ steps, defeating joint local rankings of `(left/right edges, center window, left-edge window, right-edge window)`.
- **Proved Escape Hatch (`trunc_not_left_half`):** For odd $n \ge 9$, `trunc n` emits free bits `11111`, which genuine Period-2 Rule 30 forbids ([Rule30ZeroBoundary.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30ZeroBoundary.lean), `free_bits_no00_no11111`). Thus **coupled two-half dynamics (`CQ01`)** and **global non-local invariants** escape `B1–B6`.

### Barrier 3: The Generic vs. Special Point Barrier (Measure vs. Category)
- **Source:** [Genericity.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/equivalents/Rule30Equivalents/Genericity.lean) and `RandomConfigurations.lean` / `TypicalConditions.lean`.
- **Statement:**
  - Under the uniform fair-coin measure $\mu_{1/2}$ on $\{0,1\}^\mathbb{Z}$, `Problem1`, `Problem2`, and `Problem3` **all hold almost surely** (`ae_prizeProblems_trace`), and the center column is normal, satisfies the LIL, has unit-circle natural boundary, and resists $2^k/(8k)$-gate circuits.
  - Under Baire category, a **comeager** set satisfies `Problem1` and `Problem3`, **but fails `Problem2`** (density $1/2$ is meager!).
  - The single black seed $\delta_0$ sits in a **countable, measure-zero, meager** set whose right-edge orbit closure is the zero-entropy **2-adic odometer**.
- **Consequence:** Soft ergodic/mixing theorems cannot directly reach $\delta_0$ without a *quantitative coboundary, measure-rigidity, or arithmetic-structure bridge*.

### Barrier 4: The Functional-Equation Barrier in Number Theory
- **Source:** [CATALOG.md](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/equivalents/CATALOG.md#L2846-L2853).
- **Statement:** Classical irrationality/transcendence machinery (Apéry–Beukers Padé approximations, Siegel–Shidlovskii, Mahler's method, Subspace Theorem) requires a linear ODE, Mahler equation, or early repetitions. For $0/1$ sequences:
  - D-finite $\iff$ eventually periodic (`DFinite.problem1_iff_not_dFinite`);
  - Mahler function $\iff$ automatic (believed false for $c(t)$).
- **Consequence:** Functional equations must be used **by contradiction** (e.g., proving $C(X)$ satisfies no Ore/Christol relation over $\mathbb{F}_2(X)$) rather than assumed directly.

---

## 3. Eight Mathematical Branches & Exact Formal Gateways

| Branch | Exact Formal Gateways in Kit | Core Mathematical Mechanism | Primary Target |
| :--- | :--- | :--- | :--- |
| **1. Commutative Algebra over $\mathbb{F}_p(X)$, Cartier & Automaticity** | [Christol.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/equivalents/Rule30Equivalents/Christol.lean), [Cobham.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/equivalents/Rule30Equivalents/Cobham.lean), [Rule30DiagramAutomaticity.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30DiagramAutomaticity.lean) | `Problem1 ↔` $C(X)$ transcendental over $\mathbb{F}_2(X)$ or $\mathbb{F}_3(X)$. In 2D, `Rule30DiagramAutomaticity` proves the spacetime diagram is **not $b$-automatic for every non-power-of-2 base $b \ge 2$**; base $2^v$ fails as soon as Rowland's doubling depth satisfies $\liminf d(n)/2^n = 0$ (empirically $d(40) = 93 \ll 2^{40}$). | $P_1$, $P_3$ |
| **2. $p$-Adic Dynamics, $T$-Functions & Carry-Cluster Arithmetic** | [TwoAdic.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/equivalents/Rule30Equivalents/TwoAdic.lean), [Rule30ZeroBoundary.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30ZeroBoundary.lean), [Rule30CarryClustersAndDualTowerQ01.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30CarryClustersAndDualTowerQ01.lean) | `Problem1 ↔` $\alpha_2 = \sum c(t)2^t \in \mathbb{Z}_2 \setminus \mathbb{Q}$. On Period-2 double steps $G$, XOR converts to exact carry arithmetic $2G(x) + x + (x \bmod 2) = 8K(x)$ with 3-sparse carry mask $K(x)$, linking death to $v_2(9x^2 - 1)$ while `free_bits_no00_no11111` excises the $1/3 \in \mathbb{Z}_2$ fixed point. | $P_1$ (Period 2 & $2^k$) |
| **3. Boolean Harmonic Analysis (Walsh–Fourier) & Coboundary Potentials** | [Rule30FixedWalsh.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30FixedWalsh.lean), [Rule30WalshFourier.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30WalshFourier.lean), [Rule30P2Bridge.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30P2Bridge.lean), [Rule30DilationAndHigherMoments.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30DilationAndHigherMoments.lean) | `Rule30FixedWalsh` (Dec 22, 2026) subtracts an 8-site two-tick potential so $\sum_{t<n}(1-2c_t)$ tracks a 12-site score of pure Walsh order $\ge 4$ within $\pm 296$ for all $n$. `Problem2` reduces purely to sublinear cancellation of high-order spatial spin correlations. Also includes spin-OR parity factorization `centerDiscDm (2M) = evenCenterSumDm M - westOrCorrDm M` and moving-dilation equivalences. | **$P_2$ ($10k)** |
| **4. Geometric Group Theory (Self-Similar Automaton Groups)** | [AutomatonGroup.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/equivalents/Rule30Equivalents/AutomatonGroup.lean), [Rule30AutomatonGroupFractal.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30AutomatonGroupFractal.lean) | Right-edge map $\Phi(x) = x \oplus (2x \lor 4x)$ is Mealy automaton `#2369`, generating ascending HNN extension $G_{2369} = N \rtimes \mathbb{Z}$ (elementary amenable, exponential growth, non-finitely-presented). West-diagonal group $G_{30}$ is a branching fractal group with level cover $\le 2/3$. The 8-map **Frozen-Boundary family** is closed under binary-tree sections, allowing inductive wreath-recursion descent. | $P_1$ (`FinConf`) |
| **5. Sideways Symbolic Topology & Information-Capacity Squeezes** | [Rule30SingletonTowerAvoidance.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30SingletonTowerAvoidance.lean), [Rule30HearingSixAndBarriers.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30HearingSixAndBarriers.lean), [Rule30MaskedAnchors.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30MaskedAnchors.lean) | Sideways evolution is deterministic; a periodic center acts as a lossy channel of capacity $< 1$ bit/step (21 masked outcomes per 6-cell block). `problem1_of_six_cell_pairs` collapses **all periods** once distinct eastern 6-cell pairs breach $21^b < 2^{24a+b}$. Complemented by singleton avoidance of Period-2/4 sideways lock towers and cofinal diamond-free anchors. | $P_1$ (all periods) |
| **6. Ergodic Measure Rigidity & All-Order Markov Destruction** | [Rule30AllOrderMarkovUniqueness.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30AllOrderMarkovUniqueness.lean), [Rule30BiasContraction.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30BiasContraction.lean) | Iterates of Rule 30 break shift-invariant full-support Markov measures of every order $m$ and strictly contract Bernoulli($p$) bias via Layer-1 Lucas/Hockey-Stick peeling. Coupling these with empirical Krylov–Bogolyubov limit measures constrained by Walsh coboundaries parallels Furstenberg / Host–Kra rigidity. | **$P_2$ ($10k)** |
| **7. Complex Function Theory, Gauss–Green Circulation & Tauberian Analysis** | [Szego.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/equivalents/Rule30Equivalents/Szego.lean), [Tauberian.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/equivalents/Rule30Equivalents/Tauberian.lean), [Rule30SpacetimeCirculation.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30SpacetimeCirculation.lean), [Rule30AntitheticGreenAndTauberian.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30AntitheticGreenAndTauberian.lean) | `Problem1 ↔` $|z|=1$ is a natural boundary of $\sum c(t)z^t$ (Szegő, formalized via Chebyshev notched-disk contours). `Problem2 ↔` $\lim_{x\to 1^-}(1-x)\sum c(t)x^t = 1/2$ (Hardy–Littlewood–Karamata), equivalently vanishing Fejér/moment-1 sums or western-cone additive null Green's charge `westConeChargeP2 N = o(N)`. | $P_1$, $P_2$ |
| **8. Algebraic ($\mathbb{F}_2$) Circuit Rank & Crossing Complexity** | [Rule30Problem3.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30Problem3.lean), [Rule30ApexModels.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30ApexModels.lean), [AlgebraicDegree.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/equivalents/Rule30Equivalents/AlgebraicDegree.lean) | The $t$-step cone polynomial over $\mathbb{F}_2$ has exact ANF degree $2t-1$ (unique top monomial $x_{2-t}\cdots x_t$ for $t \ge 3$). `Rule30ApexModels` turns $\mathbb{F}_2$-rank across spatial cuts into NFA/UFA/$\oplus$FA/2-way crossing lower bounds; `even_zero_cleared_bounds` reduces $2^{\Omega(N)}$ bounds to universal $G_0$-clearing. | **$P_3$ ($10k)** & Cone Bounds |

---

## 4. Applicability of Late-2026 AI+Lean Mathematical Breakthroughs

In late 2026, AI reasoning systems paired with Lean 4 resolved several landmark conjectures. Below is a realistic technical assessment of what transfers to Rule 30 and what does not.

### 4.1 $\text{VP} \neq \text{VNP}$ over Every Field Including Characteristic 2 (`anthropics/formal-math/vp-vnp`, Nov 23, 2026)
- **Key Innovation:** In characteristic 2, the permanent equals the determinant (hence lies in $\text{VP}$). The ~73k-line Lean 4 formalization proved $m^{\Omega(\log m)^{1/3}}$ arithmetic circuit / border-rank lower bounds over every field—including $\mathbb{F}_2$—using the **Hamiltonian cycle polynomial** and characteristic-2 rank/derivative measures.
- **Direct Transfer to Rule 30:**
  - Rule 30's $t$-step light-cone map $\Phi_t$ is natively a multilinear polynomial in $\mathbb{F}_2[x_{-t},\dots,x_t]/(x_i^2 - x_i)$ of degree $2t-1$.
  - Shifted-partial-derivative and skew-rank invariants over $\mathbb{F}_2$ extend [Rule30ApexModels.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30ApexModels.lean) from single-cut Hankel/Myhill–Nerode matrices to **multi-partition ABPs, weighted $\mathbb{F}_2$-automata, and bounded-depth algebraic circuits**.
- **Limitation:** Circuit hardness of the $(2t+1)$-input map $\Phi_t(x)$ does not automatically imply Turing hardness of fixed-seed evaluation $t \mapsto \Phi_t(\delta_0) = c(t)$ (`Problem3`) without a **self-reducibility embedding** (encoding arbitrary small blocks inside later rows of the single seed).

### 4.2 The Riemann Hypothesis & GRH (Levent Alpöge + Claude, Nov 20, 2026)
- **Key Innovation:** Transposed **Stepanov's auxiliary-polynomial method** from function fields to $\mathbb{Z}$ using primes inert in abelian CM fields as stand-ins for Frobenius, an **averaged Bost slope inequality** balancing degree against vanishing multiplicity, $\sqrt{x}$-scaled unitary theta lifts, and a **windowed Landau Tauberian theorem** (~17M lines Lean 4, subsequently modularized).
- **Direct Transfer to Rule 30:**
  - In **Christol transcendence** ([Christol.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/equivalents/Rule30Equivalents/Christol.lean)), $C(X) = \sum c(t)X^t \in \mathbb{F}_2[[X]]$ lives *natively* in characteristic 2, where exact Frobenius $C(X)^2 = C(X^2)$ and Cartier operators $\Lambda_0, \Lambda_1$ exist without needing artificial CM primes.
  - **Stepanov-for-Rule-30 blueprint:** Assume $C(X)$ satisfies an Ore relation $\sum_{i=0}^d p_i(X) C(X^{2^i}) = 0$ ($p_0 \neq 0$). Combine auxiliary Frobenius polynomials with dyadic pulse-shell decouplings (`Rule30SameAgeDyadicSplit`, `Rule30DyadicPulse`) to engineer a vanishing-order vs. degree contradiction $\implies$ `Problem1`.
  - Windowed Landau Tauberian arguments also interface directly with [Tauberian.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/equivalents/Rule30Equivalents/Tauberian.lean) to extract sharper Problem 2 bounds from smoothed Abel/Riesz moments.

### 4.3 Jacobian Conjecture Disproof ($n \ge 3$, July 2026) & Erdős Agent Swarms
- **Key Innovation:** Automated counterexample synthesis and algebraic-witness discovery verified in Lean 4.
- **Direct Transfer to Rule 30:** This is already the highest-yield methodology on the portal—falsifying false sub-conjectures (e.g., `AbsorptionT t001`, Hudcová–Mikolov at block size 48) and discovering exact non-obvious algebraic witnesses such as the 8-site Walsh-annihilating coboundary potential in [Rule30FixedWalsh.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30FixedWalsh.lean).

---

## 5. Top 5 Ranked Attack Avenues

| Rank | Avenue | Core Mechanism & Immediate Concrete Target | Prize Link / Payoff |
| :--- | :--- | :--- | :--- |
| **1** | **Higher-Order 1-Step Walsh Coboundary Staircase** | In spin coordinates $z_p = (-1)^{x_p}$, the 1-step Koopman pullback $T(z_p) = \frac{1}{2} z_{p-1}(-1 + z_p + z_{p+1} + z_p z_{p+1})$ lifts $z_0$ strictly to Walsh order $\ge d$ using $\Psi_d$ on only `[0, 2d-2]` (total window `[-1, 2d-1]`, width $2d+1$ — reaching $d=4$ on **9 sites** vs. 12 in `Rule30FixedWalsh`, and $d=5$ on **11 sites**!). Test **universal monomial degree-raising** (`∀ S`, lift $-\chi_S$ to weight $\ge |S|+1$) to see if an inductive `∀ d : Nat` theorem holds or hits a finite cohomological ceiling. | **$P_2$ ($10k)** + immediate sharper `Rule30FixedWalsh` |
| **2** | **$2^{\Omega(N)}$ Light-Cone Apex Bound via $\text{Back}^s(X, 0^{r+s})$** | Build on `even_zero_cleared_bounds` in [Rule30ApexModels.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30ApexModels.lean) (PR #807, approved by `sw1sh`) using $(2s+2)$-cell sliding-block backward lifting to prove universal $G_0$-clearing for every $r$. | First unconditional $2^{\Omega(N)}$ bound across DFA/NFA/UFA/$\oplus$FA/2-way crossing |
| **3** | **Full All-Base 2D Non-Automaticity ($d(n) = o(2^n)$)** | Finish the sole remaining base $b = 2^v$ in [Rule30DiagramAutomaticity.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30DiagramAutomaticity.lean) by proving $\liminf d(n)/2^n = 0$ for Rowland's doubling depth via `Rule30ClosingLaw` countdowns, then pursue 1D Stepanov–Frobenius non-automaticity. | Complete 2D non-automaticity + bridge to $P_1$ |
| **4** | **Coupled Carry-Cluster Attack on Period 2 (`CQ01`)** | Fuse $2G(x) + x + (x \bmod 2) = 8K(x)$ and $v_2(9x^2 - 1)$ ([Rule30CarryClustersAndDualTowerQ01.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30CarryClustersAndDualTowerQ01.lean)) with eastern `free_bits_no00_no11111` and [Rule30SingletonTowerAvoidance.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30SingletonTowerAvoidance.lean) to bypass Barriers `B1/B2/B6`. | Unconditional exclusion of eventual Period 2 |
| **5** | **All-Period Eastern Channel-Capacity Squeeze** | Lower-bound distinct 6-cell eastern boundary pairs or cofinal diamond-free anchors ([Rule30MaskedAnchors.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30MaskedAnchors.lean)) to breach the $21^b < 2^{24a+b}$ threshold in [Rule30HearingSixAndBarriers.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30HearingSixAndBarriers.lean). | **$P_1$ ($10k)** (all periods at once) |

> [!TIP]
> **Active Exploration:** Avenue 1 is now being investigated experimentally in [explore_avenue1_walsh_coboundary.py](../scripts/explore_avenue1_walsh_coboundary.py), with results written to [avenue1_exploration_results.md](../docs/avenue1_exploration_results.md).
