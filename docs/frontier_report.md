# Rule 30 Prize Frontier & Open-Problem Survey

- **Kit commit (verifier pinned)**: `5fb591588cfa869bfdc47946799b5ddd70a903d1` (2026-11-05T22:50:58+05:00)
- **Lean / Mathlib / LeanLink / Wolfram**: `4.35.0` / `56a005855e` / `1.2.8` / `15.0`
- **Submissions snapshot**: `2026-12-24T14:42:29Z` (720 total entries)
- **By problem**: {1: 576, 2: 83, 3: 61}
- **By claim**: {'partial': 720}
- **By status**: {'Lean Verified': 717, 'Lean Unverified': 3}
- **Tags**: {'Human Verified': 682, 'Kit Contribution': 625}

## 1. Exact Open Statements & Reductions in `Rule30PrizeKit`

### Core Official Statements (`Rule30Prize.lean`)
```lean
// lean/Ruliology/CellularAutomata/Rule30Prize.lean
38: /-- The center column: the color of the cell at position `0` at time `t`. -/
39: def center (t : Nat) : Bool := cell t 0
40: 
41: /-- **Problem 1**: the center column is not eventually periodic. -/
42: def Problem1 : Prop := ¬ EventuallyPeriodic center
43: 
44: /-- The number of black cells among `center 0, …, center (n - 1)`. -/
```
```lean
// lean/Ruliology/CellularAutomata/Rule30Prize.lean
44: /-- The number of black cells among `center 0, …, center (n - 1)`. -/
45: def blackCount (n : Nat) : Nat := ((List.range n).filter center).length
46: 
47: /-- **Problem 2**: black cells have density `1/2` in the center column, stated with integers:
48: for every `k > 0`, eventually `k · |2 · blackCount n − n| ≤ n`. -/
49: def Problem2 : Prop :=
50:   ∀ k : Nat, 0 < k → ∃ N, ∀ n, N ≤ n → k * (2 * (blackCount n : Int) - n).natAbs ≤ n
```

### Period 2 (`Rule30PeriodTwo.lean`)
```lean
// lean/Ruliology/CellularAutomata/Rule30PeriodTwo.lean
310: `m ≥ 1`, white beyond) keeps column `-1` black at every even step. Open. -/
311: def Q01 : Prop :=
312:   ∀ (m : Nat) (s : Int → Bool), 0 < m → (∀ p : Int, p < -(m : Int) → s p = false) →
313:     s (-(m : Int)) = true → ¬ ∀ k, L (fun _ => false) s (2 * k) (-1) = true
314: 
315: /-- **`Q₀₁` excludes period `2`.** If `Q01` holds, the center column is not eventually
316: 2-periodic, whatever the transient. -/
```
```lean
// lean/Ruliology/CellularAutomata/Rule30PeriodTwo.lean
316: 2-periodic, whatever the transient. -/
317: theorem not_eventually_period_two_of_Q01 (hQ : Q01) :
318:     ¬ ∃ T0, ∀ t, T0 ≤ t → center (t + 2) = center t := by
319:   rintro ⟨T0, hp⟩
320:   obtain ⟨T, hT⟩ := normalize hp
321:   -- one period later the start time is at least `1`, so the start has a leftmost black cell
322:   have h' : ∀ k, cell (T + 2 + 2 * k) 0 = true ∧ cell (T + 2 + 2 * k + 1) 0 = false := by
```

### Zero-Boundary & Integer Form (`Rule30ZeroBoundary.lean`)
```lean
// lean/Ruliology/CellularAutomata/Rule30ZeroBoundary.lean
764: /-- **`Q01`**: no finitely supported start keeps column `-1` black at every even step. Open. -/
765: def Q01 : Prop := ∀ L : Nat → Bool, FinSupp L → ¬ InX L
766: 
767: /-- **`Q01` in forced-row form**: for every choice of free bits the constrained start is not
768: finitely supported. -/
769: theorem Q01_iff_Theta : Q01 ↔ ∀ f, ¬ FinSupp (Theta f) := by
770:   constructor
```
```lean
// lean/Ruliology/CellularAutomata/Rule30ZeroBoundary.lean
1010: such a number (`IntegerForm.natOfRow`). -/
1011: theorem Q01_iff_integer :
1012:     Q01 ↔ ∀ Y : Nat, ∃ s, IntegerForm.iter IntegerForm.G s Y % 2 = 0 := by
1013:   constructor
1014:   · intro hQ Y
1015:     refine Classical.byContradiction fun hne => ?_
1016:     apply hQ (rowOfNat Y) (finSupp_rowOfNat Y)
```

### Zero-Boundary Period Lanes (`Rule30ZeroBoundaryPeriodLanes.lean`)
```lean
// lean/Ruliology/CellularAutomata/Rule30ZeroBoundaryPeriodLanes.lean
54: black cell (at `-m`, `m ≥ 1`, white beyond) keeps column `-1` black at every `P`-th step. -/
55: def QP (P : Nat) : Prop :=
56:   ∀ (m : Nat) (s : Int → Bool), 0 < m → (∀ p : Int, p < -(m : Int) → s p = false) →
57:     s (-(m : Int)) = true → ¬ ∀ k, L (fun _ => false) s (P * k) (-1) = true
58: 
59: /-- **`QP 2` is `Rule30PeriodTwo.Q01`**, the staged form of `Q01`. -/
60: theorem QP_two_iff_staged : QP 2 ↔ Rule30PeriodTwo.Q01 := Iff.rfl
```
```lean
// lean/Ruliology/CellularAutomata/Rule30ZeroBoundaryPeriodLanes.lean
62: /-- **`QP 2` is `Q01`** (`Rule30ZeroBoundary.Q01_iff_staged`). -/
63: theorem QP_two_iff_Q01 : QP 2 ↔ Rule30ZeroBoundary.Q01 :=
64:   QP_two_iff_staged.trans Rule30ZeroBoundary.Q01_iff_staged.symm
65: 
66: /-- **`QP 3` is `Q001`** (`Rule30EtherThree.Q001`), the kit's statement for the word `001`. -/
67: theorem QP_three_iff_Q001 : QP 3 ↔ Rule30EtherThree.Q001 := Iff.rfl
68: 
```
```lean
// lean/Ruliology/CellularAutomata/Rule30ZeroBoundaryPeriodLanes.lean
70: tail of the center column, whatever the transient. -/
71: theorem not_eventually_oneBlack_of_QP {P : Nat} (hP : 2 ≤ P) (hQ : QP P) :
72:     ¬ ∃ T, ∀ t, T ≤ t → center t = decide ((t - T) % P = P - 1) := by
73:   rintro ⟨T, hT⟩
74:   let T' := T + (P - 1) + P
75:   have hfun : (fun k => center (T' + k) && center (T' + k + 1)) = fun _ => false := by
76:     funext k
```
```lean
// lean/Ruliology/CellularAutomata/Rule30ZeroBoundaryPeriodLanes.lean
134: `Rule30StripCertificates.EventuallyWord (oneBlack P)`. -/
135: theorem not_eventuallyWord_oneBlack_of_QP {P : Nat} (hP : 2 ≤ P) (hQ : QP P) :
136:     ¬ Rule30StripCertificates.EventuallyWord (oneBlack P) := by
137:   rintro ⟨T, hT⟩
138:   apply not_eventually_oneBlack_of_QP hP hQ
139:   refine ⟨T, fun t ht => ?_⟩
140:   rw [show center t = cell t 0 from rfl, hT t ht, oneBlack_length (by omega),
```
```lean
// lean/Ruliology/CellularAutomata/Rule30ZeroBoundaryPeriodLanes.lean
187: whose column `-1` eventually fits the pattern of `0001` is black at the phase `3` steps. -/
188: theorem C3_0001_of_QP_four (hQ : QP 4) : Rule30PeriodFourSkeleton.C3 Rule30Ether.w0001 := by
189:   rintro s ⟨M, hM⟩ ⟨K, hK⟩
190:   have hdrv : (fun k => Rule30Ether.wordAt
191:       (Rule30PeriodFourSkeleton.effWord Rule30Ether.w0001) k) = fun _ => false := by
192:     funext k
193:     rw [Rule30PeriodFourSkeleton.effWord_0001]
```

### Coupled Period 2 (`Rule30PeriodTwoCoupled.lean`)
```lean
// lean/Ruliology/CellularAutomata/Rule30PeriodTwoCoupled.lean
48: black steps and is the complement of column `1` of the driven right half at the white steps. -/
49: def CQ01 : Prop :=
50:   ¬ ∃ L R : Nat → Bool, FinSupp L ∧ FinSupp R ∧ (∀ s, zrow L (2 * s) 1 = true) ∧
51:     ∀ s, zrow L (2 * s + 1) 1 = !drv altCol R (2 * s + 1) 1
52: 
53: /-- `Q01` implies `CQ01`. -/
54: theorem CQ01_of_Q01 (hQ : Q01) : CQ01 := by
```
```lean
// lean/Ruliology/CellularAutomata/Rule30PeriodTwoCoupled.lean
60: `Rule30PeriodTwo.normalize`.) -/
61: theorem no_eventual_period_two_of_CQ01 (hC : CQ01) :
62:     ¬ ∃ T0, ∀ t, T0 ≤ t → center (t + 2) = center t := by
63:   rintro ⟨T0, hT0⟩
64:   obtain ⟨T, hT⟩ := Rule30PeriodTwo.normalize hT0
65:   have hw : ∀ t, T ≤ t → (center t && center (t + 1)) = false := by
66:     intro t ht
```
```lean
// lean/Ruliology/CellularAutomata/Rule30PeriodTwoCoupled.lean
241: `Theta (fun s => !drv altCol R (2 * s + 1) 1)` is not finitely supported. -/
242: theorem CQ01_iff_no_finSupp_theta_drv :
243:     CQ01 ↔ ∀ R : Nat → Bool, FinSupp R → ¬ FinSupp (Theta (fun s => !drv altCol R (2 * s + 1) 1)) := by
244:   unfold CQ01
245:   constructor
246:   · intro hC R hR hTh
247:     refine hC ⟨Theta (fun s => !drv altCol R (2 * s + 1) 1), R, hTh, hR, ?_, ?_⟩
```
```lean
// lean/Ruliology/CellularAutomata/Rule30PeriodTwoCoupled.lean
259: left-half hypothesis `Rule30PeriodTwo.Q01` implies the coupled period-2 question `CQ01`. -/
260: theorem CQ01_of_staged_Q01 (hQ : Rule30PeriodTwo.Q01) : CQ01 :=
261:   CQ01_of_Q01 (Q01_iff_staged.mpr hQ)
262: 
263: /-- **Period-2 Law of `altCol` (`altCol_add_two`):** `altCol (t + 2) = altCol t`. -/
264: theorem altCol_add_two (t : Nat) : altCol (t + 2) = altCol t := by
265:   unfold altCol
```

### Q01Gap / Gate Trap (`Rule30GateTrap.lean`)
```lean
// lean/Ruliology/CellularAutomata/Rule30GateTrap.lean
321: one at distance `3` or `5`. -/
322: def Q01Gap : Prop := ∀ L : Nat → Bool, FinSupp L → InX L →
323:   ¬ ∃ s0, ∀ s, s0 ≤ s → GapOK (fun s => !zrow L (2 * s + 1) 1) s
324: 
325: /-- **`Q01` implies `Q01Gap`**: `Q01` excludes every finitely supported constrained start. -/
326: theorem Q01Gap_of_Q01 (h : Q01) : Q01Gap := fun L hf hX _ => h L hf hX
327: 
```
```lean
// lean/Ruliology/CellularAutomata/Rule30GateTrap.lean
329: left row `Psi R` has infinitely many black cells. -/
330: theorem not_finSupp_Psi_of_Q01Gap (hQ : Q01Gap) (R : Nat → Bool) {t0 : Nat} (h0 : t0 % 2 = 1)
331:     (hw : win R t0 ∈ trap) : ¬ FinSupp (Rule30PeriodTwoSideways.Psi R) := by
332:   intro hfin
333:   refine hQ _ hfin (Rule30PeriodTwoSideways.Psi_inX R) ⟨t0, fun s hs => ?_⟩
334:   have e : (fun s => !zrow (Rule30PeriodTwoSideways.Psi R) (2 * s + 1) 1) =
335:       Rule30PeriodTwoSideways.u R := by
```
```lean
// lean/Ruliology/CellularAutomata/Rule30GateTrap.lean
340: /-- **`CQ01Empty` follows from `Q01Gap`.** -/
341: theorem CQ01Empty_of_Q01Gap (hQ : Q01Gap) : Rule30PeriodTwoSideways.CQ01Empty :=
342:   not_finSupp_Psi_of_Q01Gap hQ _ (t0 := 293) (by decide) entry_empty
343: 
344: end Ruliology.CellularAutomata.Rule30GateTrap
```

### SEP / RW / BWH Bridges (`Rule30SEPToPeriodTwo.lean`)
```lean
// lean/Ruliology/CellularAutomata/Rule30SEPToPeriodTwo.lean
57: 
58: theorem pair_inverse_table : ∀ a b c d : Bool,
59:     phi (encodePair a b)
60:       (encodePair (xor c (b || a)) (xor d (c || b)))=encodePair c d := by decide
61: 
62: theorem encode_one_high_false : ∀ a b : Bool, encodePair a b=1 → a=false := by decide
63: theorem encode_xor_binary : ∀ a b : Bool, xor b a=true → binary (encodePair a b) := by
```
```lean
// lean/Ruliology/CellularAutomata/Rule30SEPToPeriodTwo.lean
66: 
67: theorem pair_backward (y : CAConfig) (t : Nat) (i : Int) :
68:     phi (cellPair y t i) (cellPair y (t+1) (i-1))=cellPair y t (i-2) := by
69:   have h1 : i-1-1=i-2 := by omega
70:   have h2 : i-1+1=i := by omega
71:   have h3 : i-2-1=i-3 := by omega
72:   have h4 : i-2+1=i-1 := by omega
```
```lean
// lean/Ruliology/CellularAutomata/Rule30SEPToPeriodTwo.lean
78: 
79: theorem center_odd (y : CAConfig) (hA : AlternatingCenter y)
80:     (o : Nat) (ho : caEvolve o y 0=false) (j : Nat) :
81:     caEvolve (o+2*j+1) y 0=true := by
82:   rw [center_flip y hA,center_even y (center_flip y hA) o ho j]
83:   rfl
84: 
```
```lean
// lean/Ruliology/CellularAutomata/Rule30SEPToPeriodTwo.lean
84: 
85: theorem actual_boundary (y : CAConfig) (hA : AlternatingCenter y)
86:     (o : Nat) (ho : caEvolve o y 0=false) (j : Nat) :
87:     boundary (actualEndpoint y o j)=cellPair y (o+2*j+1) (-2) := by
88:   have hc1 := center_odd y hA o ho j
89:   have hc0 : caEvolve ((o+2*j+1)+1) y 0=false := by
90:     have hi : (o+2*j+1)+1=o+2*(j+1) := by omega
```
```lean
// lean/Ruliology/CellularAutomata/Rule30SEPToPeriodTwo.lean
108: /-- Exact inverse-cone chart, with no negative-time row. -/
109: theorem actual_cone_chart (y : CAConfig) (hA : AlternatingCenter y)
110:     (o : Nat) (ho : caEvolve o y 0=false) (n : Nat) :
111:     ∀ j, cone (actualEndpoint y o) n j=
112:       cellPair y (o+2*j+n+1) (-(n+2 : Nat)) := by
113:   induction n using Nat.strongRecOn with
114:   | ind n ih =>
```
```lean
// lean/Ruliology/CellularAutomata/Rule30SEPToPeriodTwo.lean
135: 
136: theorem actual_peel_chart (y : CAConfig) (hA : AlternatingCenter y)
137:     (o : Nat) (ho : caEvolve o y 0=false) (d : Nat) :
138:     ∀ t, peelPow d (inverse (actualEndpoint y o)) t=
139:       cellPair y (o+t+1) (-(2*d+t+2 : Nat)) := by
140:   induction d with
141:   | zero =>
```
```lean
// lean/Ruliology/CellularAutomata/Rule30SEPToPeriodTwo.lean
153: 
154: theorem actual_endpoint_binary (y : CAConfig) (hA : AlternatingCenter y)
155:     (o : Nat) (ho : caEvolve o y 0=false) (j : Nat) :
156:     binary (actualEndpoint y o j) := by
157:   let t := o+2*j+2
158:   have ht : t=o+2*(j+1) := by dsimp [t]; omega
159:   have hc0 : caEvolve t y 0=false := by
```
```lean
// lean/Ruliology/CellularAutomata/Rule30SEPToPeriodTwo.lean
170: 
171: theorem pair_one_requires_right (y : CAConfig) (t : Nat)
172:     (hc0 : caEvolve t y 0=false) (hc1 : caEvolve (t+1) y 0=true)
173:     (hp : cellPair y t (-1)=1) : caEvolve t y 1=true := by
174:   have hl := encode_one_high_false _ _ hp
175:   rw [caEvolve_succ] at hc1
176:   change xor (caEvolve t y (-1)) (caEvolve t y 0 || caEvolve t y 1)=true at hc1
```
_... (11 more matching snippets in `lean/Ruliology/CellularAutomata/Rule30SEPToPeriodTwo.lean`)_

### Period 3 Left Reductions (`Rule30EtherThreeLeft.lean`)
```lean
// lean/Ruliology/CellularAutomata/Rule30EtherThreeLeft.lean
75: `m ≥ 1`, white beyond) keeps column `-1` black at every third step. -/
76: def Q001 : Prop :=
77:   ∀ (m : Nat) (s : Int → Bool), 0 < m → (∀ p : Int, p < -(m : Int) → s p = false) →
78:     s (-(m : Int)) = true → ¬ ∀ k, L (fun _ => false) s (3 * k) (-1) = true
79: 
80: /-- **`Q001` excludes `001^∞`** as a tail of the center column, for every transient. -/
81: theorem not_eventually_001_of_Q001 (hQ : Q001) :
```
```lean
// lean/Ruliology/CellularAutomata/Rule30EtherThreeLeft.lean
136: at its fixed phases for all large times. -/
137: def C3w (w : List Bool) : Prop :=
138:   ∀ s : Int → Bool, (∃ M : Nat, ∀ p : Int, p < -(M : Int) → s p = false) →
139:     ¬ ∃ K, ∀ k, K ≤ k → fits3 (colPattern3 w) (k % 3) (L (fun k => wordAt3 (effWord3 w) k) s k (-1)) = true
140: 
141: /-- **Column `-1` under `011`.** If `c(t) = [ (t - T) % 3 ≥ 1 ]` for `t ≥ T`, column `-1` is
142: (`!` column `1`, white, black) at the phases (`0, 1, 2`). -/
```
```lean
// lean/Ruliology/CellularAutomata/Rule30EtherThreeLeft.lean
187: /-- **`C3w w011` excludes `011^∞`** as a tail of the center column, for every transient. -/
188: theorem not_eventually_011_of_C3w (hC : C3w w011) :
189:     ¬ ∃ T, ∀ t, T ≤ t → cell t 0 = wordAt3 w011 (t - T) := by
190:   rintro ⟨T, hT⟩
191:   refine not_tail_of_C3w w011 hC T hT ⟨T, Nat.le_refl T, fun t ht => ?_⟩
192:   obtain ⟨-, s1, s2⟩ := col_m1_011 T hT t ht
193:   rw [fits3_011]
```
```lean
// lean/Ruliology/CellularAutomata/Rule30EtherThreeLeft.lean
351: tail of the center column, for every transient. -/
352: theorem not_eventually_001_of_C3w (hC : C3w w001) :
353:     ¬ ∃ T, ∀ t, T ≤ t → cell t 0 = wordAt3 w001 (t - T) := by
354:   rintro ⟨T, hT⟩
355:   refine not_tail_of_C3w w001 hC T hT ⟨T, Nat.le_refl T, fun t ht => ?_⟩
356:   obtain ⟨-, -, s2⟩ := col_m1_001 T hT t ht
357:   rw [fits3_001]
```

### Period 3 Skeleton (`Rule30EtherThreeSkeleton.lean`)
```lean
// lean/Ruliology/CellularAutomata/Rule30EtherThreeSkeleton.lean
52: 
53: theorem K001_checkb : Cert.checkb K001 k001_bad = true := by decide +kernel
54: theorem K001_checkGb : Cert.checkGb K001 k001_bad = true := by decide +kernel
55: theorem K001_badImp : Cert.badImp K001 k001_bad skel001 = true := by decide +kernel
56: 
57: /-- **Skeleton for `001`.** If the center column is `001`-periodic from `T`, then eventually column
58: `1` is white at phase `0`. -/
```
```lean
// lean/Ruliology/CellularAutomata/Rule30EtherThreeSkeleton.lean
58: `1` is white at phase `0`. -/
59: theorem skeleton_001 (T : Nat) (h : ∀ t, T ≤ t → cell t 0 = wordAt3 w001 (t - T)) :
60:     ∃ T', T ≤ T' ∧ ∀ t, T' ≤ t → (t - T) % 3 = 0 → cell t 1 = false := by
61:   have hP : K001.P = 3 := by decide
62:   have h' : ∀ t, T ≤ t → cell t 0 = K001.wAt ((t - T) % K001.P) := by
63:     intro t ht; rw [h t ht, hP]; rfl
64:   obtain ⟨T', hT', hp⟩ := Cert.eventually_pred K001 k001_bad skel001 K001_checkb K001_checkGb
```
```lean
// lean/Ruliology/CellularAutomata/Rule30EtherThreeSkeleton.lean
90: 
91: theorem K011_checkb : Cert.checkb K011 k011_bad = true := by decide +kernel
92: theorem K011_checkGb : Cert.checkGb K011 k011_bad = true := by decide +kernel
93: theorem K011_badImp : Cert.badImp K011 k011_bad skel011 = true := by decide +kernel
94: 
95: /-- **Skeleton for `011`.** If the center column is `011`-periodic from `T`, then eventually column
96: `1` is black at phase `1` and white at phase `2`. -/
```
```lean
// lean/Ruliology/CellularAutomata/Rule30EtherThreeSkeleton.lean
96: `1` is black at phase `1` and white at phase `2`. -/
97: theorem skeleton_011 (T : Nat) (h : ∀ t, T ≤ t → cell t 0 = wordAt3 w011 (t - T)) :
98:     ∃ T', T ≤ T' ∧ ∀ t, T' ≤ t →
99:       ((t - T) % 3 = 1 → cell t 1 = true) ∧ ((t - T) % 3 = 2 → cell t 1 = false) := by
100:   have hP : K011.P = 3 := by decide
101:   have h' : ∀ t, T ≤ t → cell t 0 = K011.wAt ((t - T) % K011.P) := by
102:     intro t ht; rw [h t ht, hP]; rfl
```
```lean
// lean/Ruliology/CellularAutomata/Rule30EtherThreeSkeleton.lean
120: phases (`0, 1, 2`). -/
121: theorem col_m1_001_skeleton (T : Nat) (h : ∀ t, T ≤ t → cell t 0 = wordAt3 w001 (t - T)) :
122:     ∃ T', T ≤ T' ∧ ∀ t, T' ≤ t →
123:       ((t - T) % 3 = 0 → cell t (-1) = false) ∧ ((t - T) % 3 = 1 → cell t (-1) = !cell t 1) ∧
124:       ((t - T) % 3 = 2 → cell t (-1) = true) := by
125:   obtain ⟨T', hT', hs⟩ := skeleton_001 T h
126:   refine ⟨T', hT', fun t ht => ⟨fun hφ => ?_, fun hφ => ?_, fun hφ => ?_⟩⟩
```
```lean
// lean/Ruliology/CellularAutomata/Rule30EtherThreeSkeleton.lean
135: keeps column `-1` equal to `(0, *, 1)` (phases `0, 1, 2`) for all large times. -/
136: def C3s001 : Prop :=
137:   ∀ s : Int → Bool, (∃ M : Nat, ∀ p : Int, p < -(M : Int) → s p = false) →
138:     ¬ ∃ K, ∀ k, K ≤ k → fits3 colPattern001s (k % 3) (L (fun _ => false) s k (-1)) = true
139: 
140: theorem fits3_001s (φ : Nat) (b : Bool) :
141:     fits3 colPattern001s φ b = (if φ = 0 then b == false else if φ = 2 then b == true else true) := by
```
```lean
// lean/Ruliology/CellularAutomata/Rule30EtherThreeSkeleton.lean
149: /-- **`C3s001` excludes `001^∞`** as a tail of the center column, for every transient. -/
150: theorem not_eventually_001_of_C3s (hC : C3s001) :
151:     ¬ ∃ T, ∀ t, T ≤ t → cell t 0 = wordAt3 w001 (t - T) := by
152:   rintro ⟨T, hT⟩
153:   obtain ⟨T', hT', hs⟩ := col_m1_001_skeleton T hT
154:   have hfun : (fun k => Rule30Prize.center (T + k) && Rule30Prize.center (T + k + 1)) = fun _ => false := by
155:     funext k
```
```lean
// lean/Ruliology/CellularAutomata/Rule30EtherThreeSkeleton.lean
180: (`(*, *, 1)`). -/
181: theorem fits3_001s_imp_fits3_001 (φ : Nat) (b : Bool)
182:     (h : fits3 colPattern001s φ b = true) :
183:     fits3 (colPattern3 w001) φ b = true := by
184:   rw [fits3_001s] at h
185:   rcases Nat.lt_or_ge φ 3 with hlt | hge
186:   · have : φ = 0 ∨ φ = 1 ∨ φ = 2 := by omega
```
_... (16 more matching snippets in `lean/Ruliology/CellularAutomata/Rule30EtherThreeSkeleton.lean`)_

### Period 3 Trap (`Rule30EtherThreeTrap.lean`)
```lean
// lean/Ruliology/CellularAutomata/Rule30EtherThreeTrap.lean
165: (any phase `φ`) eventually enters the trap with the label of the right phase. -/
166: def AbsorptionT (C : PTrap) : Prop :=
167:   ∀ (x : Nat → Bool) (n : Nat), (∀ p, n < p → x p = false) → ∀ φ : Nat,
168:     ∃ t1 i, i < C.n ∧ (t1 + φ) % 3 = C.lab i % 3 ∧
169:       EncF (drv (fun t => wordAt3 C.w (t + φ)) x) C.b t1 0 (C.st i)
170: 
171: /-- **Absorption into a checked trap excludes `w^∞`** as a tail of the center column. -/
```
```lean
// lean/Ruliology/CellularAutomata/Rule30EtherThreeTrap.lean
171: /-- **Absorption into a checked trap excludes `w^∞`** as a tail of the center column. -/
172: theorem absorptionT_excludes (C : PTrap) (hC : C.check = true) (hb : 0 < C.b)
173:     (hA : AbsorptionT C) : ¬ ∃ T, ∀ t, T ≤ t → cell t 0 = wordAt3 C.w (t - T) := by
174:   rintro ⟨T, hT⟩
175:   have hc : (fun t => cell (T + t) 0) = (fun t => wordAt3 C.w (t + 0)) := by
176:     funext t; rw [hT (T + t) (by omega)]; congr 1; omega
177:   have hfin : ∀ p, T < p → (fun p : Nat => cell T (p : Int)) p = false :=
```
```lean
// lean/Ruliology/CellularAutomata/Rule30EtherThreeTrap.lean
197: /-- The period-21 trap for `001`: width `47`, `815` labelled states. -/
198: def t001 : PTrap :=
199:   { w := w001, b := 47, m := 21, n := t001_n, lb := t001_lb, ib := t001_ib, u := t001_u,
200:     R := t001_R, L := t001_L, S := t001_S }
201: 
202: theorem t001_check : t001.check = true := by decide +kernel
203: 
```

### Period 4 Ether & Lock (`Rule30Ether.lean`)
```lean
// lean/Ruliology/CellularAutomata/Rule30Ether.lean
1035: the ether-and-wall family for one of the alignments. -/
1036: def Absorption (w : List Bool) (A : List (Nat × Nat)) : Prop :=
1037:   ∀ (x : Nat → Bool) (n : Nat), (∀ p, n < p → x p = false) → ∀ φ : Nat,
1038:     ∃ a ∈ A, ∃ t1, InFamily (drv (fun t => wordAt w (t + φ)) x) a.1 (a.2 + φ) t1
1039: 
1040: /-- **The absorption conjecture for `w` excludes `w^∞` as a tail of the center column.** -/
1041: theorem absorption_excludes (w : List Bool) (A : List (Nat × Nat))
```
```lean
// lean/Ruliology/CellularAutomata/Rule30Ether.lean
1077: transient (a rotation of `w` from time `T` is `w` itself from a later time). -/
1078: theorem least_period_four_of_absorption (h1 : Absorption w0001 A0001) (h2 : Absorption w0011 A0011)
1079:     (h3 : Absorption w0111 A0111) :
1080:     (¬ ∃ T, ∀ t, T ≤ t → cell t 0 = wordAt w0001 (t - T)) ∧
1081:     (¬ ∃ T, ∀ t, T ≤ t → cell t 0 = wordAt w0011 (t - T)) ∧
1082:     (¬ ∃ T, ∀ t, T ≤ t → cell t 0 = wordAt w0111 (t - T)) :=
1083:   ⟨absorption_excludes w0001 A0001 A0001_ok h1, absorption_excludes w0011 A0011 A0011_ok h2,
```
```lean
// lean/Ruliology/CellularAutomata/Rule30Ether.lean
1090: some column `q ≥ 1` eventually periodic. -/
1091: def Lock (w : List Bool) : Prop :=
1092:   ∀ (x : Nat → Bool) (n : Nat), (∀ p, n < p → x p = false) →
1093:     (∃ N Q, 0 < Q ∧ ∀ t, N ≤ t → wordAt w t = false →
1094:         drv (wordAt w) x (t + 4 * Q) 1 = drv (wordAt w) x t 1) ∨
1095:     (∃ q, 1 ≤ q ∧ EventuallyPeriodic (fun t => drv (wordAt w) x t q))
1096: 
```
```lean
// lean/Ruliology/CellularAutomata/Rule30Ether.lean
1145: first wall cell when `k = 0`, by `wall_facts`), by `trap_invariant`. -/
1146: theorem lock_of_absorption (w : List Bool) (A : List (Nat × Nat))
1147:     (hal : ∀ a ∈ A, aligned w a.1 a.2 = true) (hA : Absorption w A) : Lock w := by
1148:   intro x n hx
1149:   left
1150:   obtain ⟨⟨j0, s⟩, ha, t1, k, hk, hE, hW⟩ := hA x n hx 0
1151:   have hal' := hal (j0, s) ha
```
```lean
// lean/Ruliology/CellularAutomata/Rule30Ether.lean
1181: `lock_of_absorption` the hypotheses are weaker than those of `least_period_four_of_absorption`. -/
1182: theorem least_period_four_of_lock (h1 : Lock w0001) (h2 : Lock w0011) (h3 : Lock w0111) :
1183:     (¬ ∃ T, ∀ t, T ≤ t → cell t 0 = wordAt w0001 (t - T)) ∧
1184:     (¬ ∃ T, ∀ t, T ≤ t → cell t 0 = wordAt w0011 (t - T)) ∧
1185:     (¬ ∃ T, ∀ t, T ≤ t → cell t 0 = wordAt w0111 (t - T)) :=
1186:   ⟨lock_excludes _ h1, lock_excludes _ h2, lock_excludes _ h3⟩
1187: 
```

### Period 4 Skeleton (`Rule30PeriodFourSkeleton.lean`)
```lean
// lean/Ruliology/CellularAutomata/Rule30PeriodFourSkeleton.lean
496: equal to `P_w` at its fixed phases for all large times. -/
497: def C3 (w : List Bool) : Prop :=
498:   ∀ s : Int → Bool, (∃ M : Nat, ∀ p : Int, p < -(M : Int) → s p = false) →
499:     ¬ ∃ K, ∀ k, K ≤ k →
500:       fits (colPattern w) (k % 4) (Rule30DrivenLeft.L (fun k => wordAt (effWord w) k) s k (-1)) = true
501: 
502: /-- The common step: a `w`-periodic tail whose column `-1` eventually fits `P_w` contradicts
```
```lean
// lean/Ruliology/CellularAutomata/Rule30PeriodFourSkeleton.lean
503: `C3 w`. -/
504: theorem not_tail_of_C3 (w : List Bool) (hC : C3 w) (T : Nat)
505:     (hT : ∀ t, T ≤ t → cell t 0 = wordAt w (t - T))
506:     (hskel : ∃ T', T ≤ T' ∧ ∀ t, T' ≤ t → fits (colPattern w) ((t - T) % 4) (cell t (-1)) = true) :
507:     False := by
508:   obtain ⟨T', hT', hP⟩ := hskel
509:   have hdrv : (fun k => Rule30Prize.center (T + k) && Rule30Prize.center (T + k + 1)) =
```
```lean
// lean/Ruliology/CellularAutomata/Rule30PeriodFourSkeleton.lean
561: /-- **`C3` excludes `0001`.** -/
562: theorem not_eventually_0001_of_C3 (hC : C3 w0001) :
563:     ¬ ∃ T, ∀ t, T ≤ t → cell t 0 = wordAt w0001 (t - T) := by
564:   rintro ⟨T, hT⟩
565:   refine not_tail_of_C3 w0001 hC T hT ?_
566:   obtain ⟨T', hT', hs⟩ := skeleton_0001_explicit T (fun t ht => by rw [hT t ht, wordAt_0001])
567:   refine ⟨T', hT', fun t ht => ?_⟩
```
```lean
// lean/Ruliology/CellularAutomata/Rule30PeriodFourSkeleton.lean
577: /-- **`C3` excludes `0011`.** -/
578: theorem not_eventually_0011_of_C3 (hC : C3 w0011) :
579:     ¬ ∃ T, ∀ t, T ≤ t → cell t 0 = wordAt w0011 (t - T) := by
580:   rintro ⟨T, hT⟩
581:   refine not_tail_of_C3 w0011 hC T hT ?_
582:   obtain ⟨T', hT', hs⟩ := skeleton_0011_explicit T (fun t ht => by rw [hT t ht, wordAt_0011])
583:   refine ⟨T', hT', fun t ht => ?_⟩
```
```lean
// lean/Ruliology/CellularAutomata/Rule30PeriodFourSkeleton.lean
593: /-- **`C3` excludes `0111`.** -/
594: theorem not_eventually_0111_of_C3 (hC : C3 w0111) :
595:     ¬ ∃ T, ∀ t, T ≤ t → cell t 0 = wordAt w0111 (t - T) := by
596:   rintro ⟨T, hT⟩
597:   refine not_tail_of_C3 w0111 hC T hT ⟨T, Nat.le_refl T, fun t ht => ?_⟩
598:   obtain ⟨-, s1, s2, s3⟩ := column_m1_0111 T (fun t ht => by rw [hT t ht, wordAt_0111]) t ht
599:   rw [fits_0011 w0111 (Or.inr rfl)]
```
```lean
// lean/Ruliology/CellularAutomata/Rule30PeriodFourSkeleton.lean
608: not eventually equal to any of these words, with any transient. -/
609: theorem least_period_four_of_C3 (h1 : C3 w0001) (h2 : C3 w0011) (h3 : C3 w0111) :
610:     (¬ ∃ T, ∀ t, T ≤ t → cell t 0 = wordAt w0001 (t - T)) ∧
611:     (¬ ∃ T, ∀ t, T ≤ t → cell t 0 = wordAt w0011 (t - T)) ∧
612:     (¬ ∃ T, ∀ t, T ≤ t → cell t 0 = wordAt w0111 (t - T)) :=
613:   ⟨not_eventually_0001_of_C3 h1, not_eventually_0011_of_C3 h2, not_eventually_0111_of_C3 h3⟩
614: 
```
```lean
// lean/Ruliology/CellularAutomata/Rule30PeriodFourSkeleton.lean
737: already 2-periodic from `T` on. -/
738: theorem period_two_of_period_four_of_C3
739:     (h1 : C3 w0001) (h2 : C3 w0011) (h3 : C3 w0111)
740:     {T : Nat} (hper : ∀ t, T ≤ t → cell (t + 4) 0 = cell t 0) :
741:     ∀ t, T ≤ t → cell (t + 2) 0 = cell t 0 := by
742:   rcases periodic4_normalize (c := fun t => cell t 0) hper with hper2 | ⟨w, T', hw, _, _, htail⟩
743:   · exact hper2
```
```lean
// lean/Ruliology/CellularAutomata/Rule30PeriodFourSkeleton.lean
751: `C3 w0111` (**open**) hold, then the center column is not eventually periodic of period `4`. -/
752: theorem no_period_four_of_no_period_two_and_C3
753:     (hno2 : ¬ ∃ T, ∀ t, T ≤ t → cell (t + 2) 0 = cell t 0)
754:     (h1 : C3 w0001) (h2 : C3 w0011) (h3 : C3 w0111) :
755:     ¬ ∃ T, ∀ t, T ≤ t → cell (t + 4) 0 = cell t 0 := by
756:   rintro ⟨T, hper⟩
757:   exact hno2 ⟨T, period_two_of_period_four_of_C3 h1 h2 h3 hper⟩
```

### Problem 2 Bridge (`Rule30P2Bridge.lean`)
```lean
// lean/Ruliology/CellularAutomata/Rule30P2Bridge.lean
38: 
39: def sign (bit : Bool) : Int := if bit then -1 else 1
40: 
41: /-- `sumTo f n` is the sum of `f i` over `i < n`. -/
42: def sumTo (f : Nat → Int) : Nat → Int
43:   | 0 => 0
44:   | n + 1 => sumTo f n + f n
```
```lean
// lean/Ruliology/CellularAutomata/Rule30P2Bridge.lean
46: /-- `maxTo f n` is the maximum of `f u` over `u ≤ n`, both ends included. -/
47: def maxTo (f : Nat → Nat) : Nat → Nat
48:   | 0 => f 0
49:   | n + 1 => max (maxTo f n) (f (n + 1))
50: 
51: /-- `A(T)`: the number of ones among `c_0, ..., c_(T-1)`. -/
52: def ones (c : Nat → Bool) : Nat → Nat
```
```lean
// lean/Ruliology/CellularAutomata/Rule30P2Bridge.lean
56: /-- `z_t = 1 - 2 c_t`. -/
57: def z (c : Nat → Bool) (t : Nat) : Int := sign (c t)
58: 
59: /-- `S(T)`: the sum of `z_t` over `t < T`. -/
60: def S (c : Nat → Bool) (T : Nat) : Int := sumTo (z c) T
61: 
62: /-- The sum of `z_(N+r)` over `r < u`, with `N = 2^k`. -/
```
```lean
// lean/Ruliology/CellularAutomata/Rule30P2Bridge.lean
62: /-- The sum of `z_(N+r)` over `r < u`, with `N = 2^k`. -/
63: def shellPrefix (c : Nat → Bool) (k u : Nat) : Int :=
64:   sumTo (fun r => z c (2 ^ k + r)) u
65: 
66: /-- `M_k`: the maximum over `0 ≤ u ≤ N` of `|shellPrefix k u|`, with `N = 2^k`. -/
67: def shellMax (c : Nat → Bool) (k : Nat) : Nat :=
68:   maxTo (fun u => (shellPrefix c k u).natAbs) (2 ^ k)
```
```lean
// lean/Ruliology/CellularAutomata/Rule30P2Bridge.lean
70: /-- `b_(k,j,a)`: the sum of `z` on aligned block `a` of length `2^j` inside shell `k`. -/
71: def blockSum (c : Nat → Bool) (k j a : Nat) : Int :=
72:   sumTo (fun r => z c (2 ^ k + a * 2 ^ j + r)) (2 ^ j)
73: 
74: /-- `E_(k,j)`: the sum over the `2^(k-j)` aligned blocks of `b_(k,j,a)^2`. Used only for `j ≤ k`. -/
75: def blockEnergy (c : Nat → Bool) (k j : Nat) : Int :=
76:   sumTo (fun a => blockSum c k j a * blockSum c k j a) (2 ^ (k - j))
```
```lean
// lean/Ruliology/CellularAutomata/Rule30P2Bridge.lean
78: /-- `H_k`: the sum of `E_(k,j)` over `0 ≤ j ≤ k`. -/
79: def orderedEnergy (c : Nat → Bool) (k : Nat) : Int :=
80:   sumTo (fun j => blockEnergy c k j) (k + 1)
81: 
82: /-- P2, `A(T) - T/2 = o(T)`. For `ε = 1/(2m)` the bound `|A(T) - T/2| ≤ εT` is
83: `m |2A(T) - T| ≤ T`, and every real `ε > 0` dominates some `1/(2m)`. -/
84: def DensityHalf (c : Nat → Bool) : Prop :=
```
```lean
// lean/Ruliology/CellularAutomata/Rule30P2Bridge.lean
88: /-- `M_k = o(N)`, `N = 2^k`. -/
89: def ShellMaxLittleO (c : Nat → Bool) : Prop :=
90:   ∀ m : Nat, ∃ K : Nat, ∀ k : Nat, K ≤ k → m * shellMax c k ≤ 2 ^ k
91: 
92: /-- `F_k → 0` for `F_k = min over 0 ≤ j ≤ k of (V_(k,j) + 4^(j-k))`, `V_(k,j) = E_(k,j)/(N 2^j)`.
93: `m F_k ≤ 1` says some `j ≤ k` has `m (E_(k,j)/(2^k 2^j) + 4^j/4^k) ≤ 1`; multiplying by
94: `4^k 2^j` gives `m (E_(k,j) 2^k + 8^j) ≤ 4^k 2^j`. -/
```
```lean
// lean/Ruliology/CellularAutomata/Rule30P2Bridge.lean
94: `4^k 2^j` gives `m (E_(k,j) 2^k + 8^j) ≤ 4^k 2^j`. -/
95: def FlexibleEnergyToZero (c : Nat → Bool) : Prop :=
96:   ∀ m : Nat, ∃ K : Nat, ∀ k : Nat, K ≤ k → ∃ j : Nat, j ≤ k ∧
97:     (m : Int) * (blockEnergy c k j * 2 ^ k + 8 ^ j) ≤ 4 ^ k * 2 ^ j
98: 
99: /-- `H_k = o(N^2)`. -/
100: def OrderedEnergyLittleO (c : Nat → Bool) : Prop :=
```
_... (175 more matching snippets in `lean/Ruliology/CellularAutomata/Rule30P2Bridge.lean`)_

### Problem 3 Core Statements (`Rule30Problem3.lean`)
```lean
// lean/Ruliology/CellularAutomata/Rule30Problem3.lean
108: `C · (n + 1)` steps, whatever the constant `C`. -/
109: def Problem3 : Prop := ¬ ∃ (M : Machine) (C : Nat), Computes M center fun n => C * (n + 1)
110: 
111: /-- **Problem 3** in the words of the question, "at least `O(n)`": no machine computes `center n`
112: in time `o(n)`, that is within `T n` steps where, for every `k`, `k · T n ≤ n` from some `n` on. -/
113: def Problem3Verbal : Prop :=
114:   ¬ ∃ (M : Machine) (T : Nat → Nat), Computes M center T ∧ ∀ k, ∃ N, ∀ n, N ≤ n → k * T n ≤ n
```
```lean
// lean/Ruliology/CellularAutomata/Rule30Problem3.lean
117: is within `T n` steps where, for every `k`, `(T n)^k ≤ n` from some `n` on. -/
118: def Problem3Robust : Prop :=
119:   ¬ ∃ (M : Machine) (T : Nat → Nat), Computes M center T ∧ ∀ k, ∃ N, ∀ n, N ≤ n → T n ^ k ≤ n
120: 
121: /-- A machine that has halted stays halted. -/
122: theorem Machine.run_add {M : Machine} {n t : Nat} {b : Bool} (h : M.run n t = .inl b) (k : Nat) :
123:     M.run n (t + k) = .inl b := by
```

### Problem 3 Equivalents (`Rule30Equivalents/ProblemThree.lean`)
```lean
// equivalents/Rule30Equivalents/ProblemThree.lean
51: `n` in time `O(n)`. -/
52: def Problem3 : Prop :=
53:   ¬ ∃ (M : TM) (zero : M.Γ) (T : ℕ → ℕ),
54:     (fun n => (T n : ℝ)) =O[atTop] (fun n => (n : ℝ)) ∧ DecidesBinInTime M.toMachine zero c T
55: 
56: /-- **Problem 3**, verbally ("at least of the order of `n`"): no machine does it in time `o(n)`. -/
57: def Problem3Verbal : Prop :=
```
```lean
// equivalents/Rule30Equivalents/ProblemThree.lean
229: /-- **Problem 3 implies Problem 1**, in the verbal reading. -/
230: theorem problem1_of_problem3Verbal (h : Problem3Verbal) : Rule30Prize.Problem1 := fun hep =>
231:   not_isAutomatic_of_problem3Verbal h (isAutomatic_of_eventuallyPeriodic hep le_rfl)
232: 
233: /-- **Problem 3 implies Problem 1**, in the literal reading. -/
234: theorem problem1_of_problem3 (h : Problem3) : Rule30Prize.Problem1 :=
235:   problem1_of_problem3Verbal (problem3Verbal_of_problem3 h)
```
```lean
// equivalents/Rule30Equivalents/ProblemThree.lean
409: /-- **The kit's formal statement implies the one here.** -/
410: theorem problem3_of_kit (h : Rule30Problem3.Problem3) : Problem3 := by
411:   rintro ⟨M, zero, T, hT, hM⟩
412:   obtain ⟨C, hC⟩ := exists_succ_le_mul_of_isBigO hT
413:   exact h ⟨ofTM M zero, C, (computes_ofTM M zero hM).mono hC⟩
414: 
415: /-- **The kit's verbal statement implies the one here.** -/
```
```lean
// equivalents/Rule30Equivalents/ProblemThree.lean
428: /-- **The model-independent Problem 3 implies Problem 1.** -/
429: theorem problem1_of_problem3Robust (h : Rule30Problem3.Problem3Robust) : Rule30Prize.Problem1 :=
430:   fun hep => not_isAutomatic_of_problem3Robust h (isAutomatic_of_eventuallyPeriodic hep le_rfl)
431: 
432: end Rule30Equivalents.ProblemThree
```

### Four Left Sides / Universal Left Side (`Rule30FourLeftSides.lean`)
```lean
// lean/Ruliology/CellularAutomata/Rule30FourLeftSides.lean
34: 
35: theorem Sp_add_mul {v : Nat} (hv : rowAt 87867 v 16 = v) (j t q : Nat) : Sp v j (t + q * 16) = Sp v j t := by
36:   simp only [Sp]
37:   rw [rowAt_add_mul hv]
38: 
39: theorem Sp_mod {v : Nat} (hv : rowAt 87867 v 16 = v) (j t : Nat) : Sp v j t = Sp v j (t % 16) := by
40:   have h := Sp_add_mul hv j (t % 16) (t / 16)
```
```lean
// lean/Ruliology/CellularAutomata/Rule30FourLeftSides.lean
43: 
44: theorem Sp_rec (v j t : Nat) (hj : j + 2 < 87867) :
45:     Sp v (j + 2) (t + 1) = xor (Sp v j t) (Sp v (j + 1) t || Sp v (j + 2) t) := by
46:   simp only [Sp, rowAt]
47:   rw [stepK_bit_step hj]
48: 
49: /-- The OR of the first `n` rows of `v`'s cycle. -/
```
```lean
// lean/Ruliology/CellularAutomata/Rule30FourLeftSides.lean
53: 
54: theorem orRows_black {v n m : Nat} (h : (orRows v n).testBit m = true) : ∃ r, r < n ∧ Sp v m r = true := by
55:   induction n with
56:   | zero => simp [orRows] at h
57:   | succ n ih =>
58:     simp only [orRows, Nat.testBit_or, Bool.or_eq_true] at h
59:     rcases h with h | h
```
```lean
// lean/Ruliology/CellularAutomata/Rule30FourLeftSides.lean
63: 
64: theorem blacks_late {v m r : Nat} (hv : rowAt 87867 v 16 = v) (hc : Sp v m r = true) (T : Nat) :
65:     ∃ t, T ≤ t ∧ Sp v m t = true :=
66:   ⟨r + T * 16, by omega, by rw [Sp_add_mul hv]; exact hc⟩
67: 
68: /-- Every wheel in a window has a black at some phase, from one kernel evaluation. -/
69: theorem black_window {v lo n m : Nat} (hv : rowAt 87867 v 16 = v)
```
```lean
// lean/Ruliology/CellularAutomata/Rule30FourLeftSides.lean
78: 
79: theorem low_of_phase {v v' n : Nat} (hv : rowAt 87867 v 16 = v) (hv' : rowAt 87867 v' 16 = v')
80:     (h : ∀ r, r < 16 → rowAt 87867 v' r % 2 ^ n = rowAt 87867 v r % 2 ^ n) (j t : Nat) (hj : j < n) :
81:     Sp v' j t = Sp v j t := by
82:   have e := congrArg (fun y => y.testBit j) (h (t % 16) (Nat.mod_lt _ (by omega)))
83:   simp only [Nat.testBit_mod_two_pow, hj, decide_true, Bool.true_and] at e
84:   rw [Sp_mod hv', Sp_mod hv j t]
```
```lean
// lean/Ruliology/CellularAutomata/Rule30FourLeftSides.lean
86: 
87: theorem comp_of_phase {v v' w : Nat} (hv : rowAt 87867 v 16 = v) (hv' : rowAt 87867 v' 16 = v')
88:     (h : ∀ r, r < 16 → Sp v' w r = !Sp v w r) (t : Nat) : Sp v' w t = !Sp v w t := by
89:   rw [Sp_mod hv', Sp_mod hv w t]
90:   exact h _ (Nat.mod_lt _ (by omega))
91: 
92: theorem white_of_phase {v w : Nat} (hv : rowAt 87867 v 16 = v) (h : ∀ r, r < 16 → Sp v w r = false)
```
```lean
// lean/Ruliology/CellularAutomata/Rule30FourLeftSides.lean
103: /-- **Going up without a fork.** While each nearer wheel has blacks arbitrarily late, the alignment extends with the same shift. -/
104: theorem extend {a : Nat → Nat → Bool} {v s j0 J : Nat} (ha : Recurrence a) (h1 : 1 ≤ j0) (hJ : J ≤ 87866)
105:     (hal : Aligned a v s j0) (hj : j0 ≤ J)
106:     (hb : ∀ m, j0 ≤ m → m < J → ∀ T, ∃ t, T ≤ t ∧ Sp v m t = true) : Aligned a v s J := by
107:   have aux : ∀ n, j0 + n ≤ J → Aligned a v s (j0 + n) := by
108:     intro n
109:     induction n with
```
```lean
// lean/Ruliology/CellularAutomata/Rule30FourLeftSides.lean
132: is `v`'s complement on the child. -/
133: theorem branch {a : Nat → Nat → Bool} {v v' s w : Nat} (ha : Recurrence a) (h1 : 1 ≤ w) (hw : w + 1 ≤ 87866)
134:     (hal : Aligned a v s w) (hwhite : ∀ t, Sp v w t = false)
135:     (hlow : ∀ j t, j ≤ w → Sp v' j t = Sp v j t) (hcomp : ∀ t, Sp v' (w + 1) t = !Sp v (w + 1) t) :
136:     Aligned a v s (w + 1) ∨ Aligned a v' s (w + 1) := by
137:   obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
138:   obtain ⟨T1, hT1⟩ := hal k (by omega)
```
_... (26 more matching snippets in `lean/Ruliology/CellularAutomata/Rule30FourLeftSides.lean`)_

### Healing Bound (`Rule30HealingBound.lean`)
```lean
// lean/Ruliology/CellularAutomata/Rule30HealingBound.lean
29: /-- **The universal healing bound.** -/
30: theorem healing_bound {E G : Nat → Int → Bool} (hE : IsR30Z E) (hG : IsR30Z G) (h0 : ∀ x, x ≤ -1 → G 0 x = E 0 x) :
31:     ∀ t x, x + t ≤ K E t → G t x = E t x := by
32:   intro t
33:   induction t with
34:   | zero => intro x hx; exact h0 x (by simpa [K] using hx)
35:   | succ t ih =>
```
```lean
// lean/Ruliology/CellularAutomata/Rule30HealingBound.lean
56: /-- Hence the leftmost cell where `G` differs from `E` at time `t` lies at `x ≥ K t - t + 1`. -/
57: theorem front_ge {E G : Nat → Int → Bool} (hE : IsR30Z E) (hG : IsR30Z G) (h0 : ∀ x, x ≤ -1 → G 0 x = E 0 x)
58:     (t : Nat) (x : Int) (hne : G t x ≠ E t x) : K E t - t + 1 ≤ x := by
59:   by_cases h : x + (t : Int) ≤ K E t
60:   · exact absurd (healing_bound hE hG h0 t x h) hne
61:   · omega
62: 
```
```lean
// lean/Ruliology/CellularAutomata/Rule30HealingBound.lean
63: /-- The frontier never falls and climbs at most one diagonal per tick. -/
64: theorem K_succ_bounds (E : Nat → Int → Bool) (t : Nat) : K E t ≤ K E (t + 1) ∧ K E (t + 1) ≤ K E t + 1 := by
65:   show K E t ≤ (if E t (K E t - t) then K E t + 1 else K E t) ∧ (if E t (K E t - t) then K E t + 1 else K E t) ≤ K E t + 1
66:   cases E t (K E t - t) <;> simp <;> omega
67: 
68: /-! ### Cumulative Frontier Bounds, Recruitment Counting, and Arbitrary-Anchor Healing -/
69: 
```
```lean
// lean/Ruliology/CellularAutomata/Rule30HealingBound.lean
71: and duration `d : Nat`, `K E t ≤ K E (t + d)` and `K E (t + d) ≤ K E t + d`. -/
72: theorem K_add_bounds (E : Nat → Int → Bool) (t : Nat) :
73:     ∀ d : Nat, K E t ≤ K E (t + d) ∧ K E (t + d) ≤ K E t + (d : Int)
74:   | 0 => by simp
75:   | d + 1 => by
76:     have ih := K_add_bounds E t d
77:     have hs := K_succ_bounds E (t + d)
```
```lean
// lean/Ruliology/CellularAutomata/Rule30HealingBound.lean
82: `-1 ≤ K E t` and `K E t ≤ (t : Int) - 1`. -/
83: theorem K_bounds (E : Nat → Int → Bool) (t : Nat) :
84:     -1 ≤ K E t ∧ K E t ≤ (t : Int) - 1 := by
85:   have h := K_add_bounds E 0 t
86:   rw [Nat.zero_add] at h
87:   have h0 : K E 0 = -1 := rfl
88:   rw [h0] at h
```
```lean
// lean/Ruliology/CellularAutomata/Rule30HealingBound.lean
92: healing front `K E t - t` never moves right (`K E (t + 1) - (t + 1 : Int) ≤ K E t - (t : Int)`). -/
93: theorem front_pos_nonincreasing (E : Nat → Int → Bool) (t : Nat) :
94:     K E (t + 1) - ((t + 1 : Nat) : Int) ≤ K E t - (t : Int) := by
95:   have hs := (K_succ_bounds E t).2
96:   omega
97: 
98: /-- **Cumulative Frontier Recruitment Count (`recruitCount`):** number of ticks in `[0, t)` at which
```
```lean
// lean/Ruliology/CellularAutomata/Rule30HealingBound.lean
105: `K E t = -1 + (recruitCount E t : Int)`. -/
106: theorem K_eq_sub_one_add_recruitCount (E : Nat → Int → Bool) :
107:     ∀ t : Nat, K E t = -1 + (recruitCount E t : Int)
108:   | 0 => rfl
109:   | t + 1 => by
110:     have ih := K_eq_sub_one_add_recruitCount E t
111:     show (if E t (K E t - t) then K E t + 1 else K E t) =
```
```lean
// lean/Ruliology/CellularAutomata/Rule30HealingBound.lean
116: `E s (K E s - s)` is white for all `s < t`, then `K E t = -1`. -/
117: theorem K_eq_neg_one_of_all_white (E : Nat → Int → Bool) :
118:     ∀ t : Nat, (∀ s, s < t → E s (K E s - s) = false) → K E t = -1
119:   | 0, _ => rfl
120:   | t + 1, hw => by
121:     have ih := K_eq_neg_one_of_all_white E t (fun s hs => hw s (by omega))
122:     have hlast := hw t (by omega)
```
_... (6 more matching snippets in `lean/Ruliology/CellularAutomata/Rule30HealingBound.lean`)_

### Closing Law (`Rule30ClosingLaw.lean`)
```lean
// lean/Ruliology/CellularAutomata/Rule30ClosingLaw.lean
36: /-- For a quadratic gate, past the first difference the derivative behaves like `s` itself. -/
37: theorem difs_deriv {g : Bool → Bool → Bool} (hq : Quadratic g) (s : Nat → Bool) (k : Nat) :
38:     difs (k + 1) (fun t => deriv g (s t)) = difs (k + 1) s := by
39:   unfold Quadratic at hq
40:   cases h1 : deriv g true <;> cases h0 : deriv g false <;> rw [h1, h0] at hq
41:   · exact absurd rfl hq
42:   · have hc : (fun t => deriv g (s t)) = fun t => xor ((fun _ => true) t) (s t) := by
```
```lean
// lean/Ruliology/CellularAutomata/Rule30ClosingLaw.lean
51: /-- Past the `M`-th difference, `h`'s differences are exactly `s`'s, for a quadratic gate. -/
52: theorem difs_past_gate {g : Bool → Bool → Bool} {s b h : Nat → Bool} {v : Nat} (hq : Quadratic g)
53:     (hs : ∀ t, s (t + 2 ^ v) = s t) (hb : ∀ t, b (t + 2 ^ v) = !b t)
54:     (hh : ∀ t, h (t + 1) = xor (h t) (g (b t) (s t))) (k : Nat) :
55:     difs (k + 1 + 1 + 2 ^ v) h = difs (k + 1) s := by
56:   rw [difs_add, difs_two_pow, difs_succ' (k + 1), dif_shift_sum_gate hs hb hh, difs_deriv hq]
57: 
```
```lean
// lean/Ruliology/CellularAutomata/Rule30ClosingLaw.lean
58: /-- The `(M + 1)`-th difference of `h` is the derivative itself. -/
59: theorem difs_M_succ_gate {g : Bool → Bool → Bool} {s b h : Nat → Bool} {v : Nat}
60:     (hs : ∀ t, s (t + 2 ^ v) = s t) (hb : ∀ t, b (t + 2 ^ v) = !b t)
61:     (hh : ∀ t, h (t + 1) = xor (h t) (g (b t) (s t))) :
62:     difs (1 + 2 ^ v) h = fun t => deriv g (s t) := by
63:   rw [difs_add, difs_two_pow]
64:   show dif (fun t => xor (h (t + 2 ^ v)) (h t)) = _
```
```lean
// lean/Ruliology/CellularAutomata/Rule30ClosingLaw.lean
66: 
67: theorem two_le_two_pow {v : Nat} (hv : 1 ≤ v) : 2 ≤ 2 ^ v := by
68:   obtain ⟨k, rfl⟩ : ∃ k, v = k + 1 := ⟨v - 1, by omega⟩
69:   rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := k); omega
70: 
71: /-- If `h` keeps the period `2 * M`, then `s` has positive order: a doubling is the only way to reach order `0`. -/
72: theorem order_pos_of_period {g : Bool → Bool → Bool} {s b h : Nat → Bool} {v : Nat} (hq : Quadratic g)
```
```lean
// lean/Ruliology/CellularAutomata/Rule30ClosingLaw.lean
94: order, the order drops by exactly one: `order h (2 M) + 1 = order s M`. -/
95: theorem order_countdown_exact {g : Bool → Bool → Bool} {s b h : Nat → Bool} {v : Nat} (hq : Quadratic g)
96:     (hv : 1 ≤ v) (hs : ∀ t, s (t + 2 ^ v) = s t) (hb : ∀ t, b (t + 2 ^ v) = !b t)
97:     (hh : ∀ t, h (t + 1) = xor (h t) (g (b t) (s t)))
98:     (hper : ∀ t, h (t + 2 * 2 ^ v) = h t) (hlt : order s (2 ^ v) + 1 < 2 ^ v) :
99:     order h (2 * 2 ^ v) + 1 = order s (2 ^ v) := by
100:   have hM := two_le_two_pow hv
```
```lean
// lean/Ruliology/CellularAutomata/Rule30ClosingLaw.lean
132: /-- Column `i` keeps the prefix period of every later prefix. -/
133: theorem col_period (g : Nat → Bool → Bool → Bool) (x : Nat → Bool) {i k : Nat} (hik : i ≤ k) (t : Nat) :
134:     col g x i (t + 2 ^ prefixExp g x k) = col g x i t :=
135:   (prefix_period_iff g x k _).mpr (Nat.dvd_refl _) i hik t
136: 
137: theorem col_step' (g : Nat → Bool → Bool → Bool) (x : Nat → Bool) (k t : Nat) :
138:     col g x (k + 1 + 1) (t + 1) = xor (col g x (k + 1 + 1) t) (g (k + 1) (col g x (k + 1) t) (col g x k t)) := by
```
```lean
// lean/Ruliology/CellularAutomata/Rule30ClosingLaw.lean
143: column falls by exactly one per pair. -/
144: theorem closing_run (g : Nat → Bool → Bool → Bool) (x : Nat → Bool) (hq : ∀ j, Quadratic (g j)) {n m : Nat}
145:     (h1 : prefixExp g x (n + 1) = prefixExp g x n + 1)
146:     (hpair : ∀ i, i < m → prefixExp g x (n + 1 + 2 * i + 1) = prefixExp g x (n + 1 + 2 * i) + 1 ∧
147:       prefixExp g x (n + 1 + 2 * i + 1 + 1) = prefixExp g x (n + 1 + 2 * i + 1)) :
148:     ∀ i, i ≤ m → prefixExp g x (n + 1 + 2 * i) = prefixExp g x n + 1 + i ∧
149:       order (col g x (n + 1 + 2 * i)) (2 ^ prefixExp g x (n + 1 + 2 * i)) + i = 2 ^ prefixExp g x n - 1
```
```lean
// lean/Ruliology/CellularAutomata/Rule30ClosingLaw.lean
184: doubling, `m + 1 ≤ q0`, and the next column doubles iff `m + 1 = q0`. For quadratic gates, including Rule 30's OR. -/
185: theorem closing_law (g : Nat → Bool → Bool → Bool) (x : Nat → Bool) (hq : ∀ j, Quadratic (g j)) {n m : Nat}
186:     (h1 : prefixExp g x (n + 1) = prefixExp g x n + 1)
187:     (hpair : ∀ i, i < m → prefixExp g x (n + 1 + 2 * i + 1) = prefixExp g x (n + 1 + 2 * i) + 1 ∧
188:       prefixExp g x (n + 1 + 2 * i + 1 + 1) = prefixExp g x (n + 1 + 2 * i + 1))
189:     (hlast : prefixExp g x (n + 1 + 2 * m + 1) = prefixExp g x (n + 1 + 2 * m) + 1) :
190:     m + 1 ≤ 2 ^ prefixExp g x n ∧
```
_... (16 more matching snippets in `lean/Ruliology/CellularAutomata/Rule30ClosingLaw.lean`)_

### Symbol Location Index (Quick Grep)
- `def Q01Gap`: `Rule30GateTrap.lean:322`
- `def CQ01Empty`: `Rule30PeriodTwoSideways.lean:467`
- `def OrbitSeparator`: `Rule30SeparatorBridge.lean:247`
- `def BWH`: `Rule30WedgeBridge.lean:218`
- `def SmallRW`: `Rule30WedgeBridge.lean:221`
- `def Absorption`: `Rule30Ether.lean:1036`
- `def Lock`: `Rule30Ether.lean:1091`
- `def Q001`: `Rule30EtherThreeLeft.lean:76`
- `def C3w`: `Rule30EtherThreeLeft.lean:137`
- `def C3s001`: `Rule30EtherThreeSkeleton.lean:136`
- `def C3`: `Rule30PeriodFourSkeleton.lean:497`
- `def QP`: `Rule30ZeroBoundaryPeriodLanes.lean:55`

## 2. Post-Kit Submissions Map (`2026-11-05` to `2026-12-24`: 556 submissions)

Grouped by problem and topic so we never duplicate work submitted after the verifier's kit snapshot.

### P1: Left Sides / Slopes / Light Speed / Capacity (54)

| Date | ID | Status | Tags | Title | Summary |
|---|---|---|---|---|---|
| 2026-11-05 | `R30-20261105-0c74ef` | Lean Verified | Kit Contribution | The error edge of two rule 30 configurations never retreats, heals exactly at a black parent, and obeys six laws after a heal | Align the leftmost black cells of two rule 30 configurations and read their left diagonals as wheels |
| 2026-11-06 | `R30-20261106-09b377` | Lean Verified | Human Verified, Kit Contribution | KFrom Envelope Bounds, Perturbation Invariance, Zero-Recruitment Equivalence, and Boundary-Twin Sharpness in Rule30HealingBound | We extend `Rule30HealingBound` (Prize Problem 1) in core Lean 4.35.0 by proving `KFrom` envelope bounds, perturbation invariance of the recruitment frontier (`KFrom G a t = KFrom E |
| 2026-11-06 | `R30-20261106-9400ce` | Lean Verified | Human Verified, Kit Contribution | Canonical Seed Shift-Difference Modes and Bidirectional Divided-Difference Characterizations of EdgeObservable and Problem 1 in Rule30DividedDifference | We extend `Rule30DividedDifference` (Prize Problem 1) in core Lean 4.35.0 by defining the canonical seed shift-difference modes `seedDiffMode T P` and proving exact bidirectional d |
| 2026-11-07 | `R30-20261107-8dc51a` | Lean Verified | Human Verified, Kit Contribution | Two-Bit Column Arrival Table, Universal Lag-6 Column Flip, 20-to-28-Column Inward Exclusions for Intermediate Periods, and All-Period Unconditional 18-Column Inward Non-Periodicity | We prove 16 unconditional theorems in core Lean 4.35.0 completing the period-by-period left-cone exclusion table through `P = 30` and establishing 18-column unconditional inward no |
| 2026-11-07 | `R30-20261107-6663c6` | Lean Verified | Human Verified, Kit Contribution | Exact Eight-Step Block Balance of the Non-Anti-Periodic Multiplexer Diagonal D 34, Three-Bit Arrival Table through D 34, and All-Period Unconditional 27-Column Inward Non-Periodicity | We prove 15 unconditional theorems in core Lean 4.35.0 establishing the exact 8-step block balance law on the non-anti-periodic multiplexer diagonal `D 34`, extending the 3-bit col |
| 2026-11-08 | `R30-20261108-9933fc` | Lean Verified | Kit Contribution | The First Positive-Entropy Return of Rule 30 at Rightward Light Speed | For ordinary binary Rule 30 on the bi-infinite line, let Phi be the update viewed by an observer moving one cell right per time step |
| 2026-11-12 | `R30-20261112-6f501a` | Lean Verified | Human Verified, Kit Contribution | Canonical 64-State Phase Classification, Modulo-16 Shift Uniqueness, and Fork-Tree Identities for the Four Left Sides Through Wheel 87,866 | We extend `Rule30FourLeftSides` in core Lean 4.35.0 with canonical modulo-16 phase reduction, phase uniqueness on each of the four strips `A0, A1, B0, B1`, all-time fork-tree agree |
| 2026-11-12 | `R30-20261112-ca6d07` | Lean Verified | Human Verified, Kit Contribution | Canonical Modulo-16 Shift Uniqueness, Mutual Exclusion of the First-Fork Strips C and C', and Dyadic Anti-Periodicity on Rule30UniversalLeftSide | We extend `Rule30UniversalLeftSide` in core Lean 4.35.0 with canonical modulo-16 phase reduction and shift uniqueness on the universal left strip `C`, the explicit two-strip classi |
| 2026-11-12 | `R30-20261112-a1239b` | Lean Verified | Human Verified, Kit Contribution | 16-Bit Word Reconstruction, Simplified Settling Recurrence, Linear Front Bounds 1 + 16j, and Shift-Budget Laws on Rule30FourFrontsBase | We extend `Rule30FourFrontsBase` in core Lean 4.35.0 with 16-bit word extensionality, zero characterization, and `testBit` reconstruction, the simplified white- and black-wheel set |
| 2026-11-12 | `R30-20261112-346be8` | Lean Verified | Human Verified, Kit Contribution | Exact Per-Wheel Settling Front F wdA0 j, Sharpened 176,968 Horizon, and Early 783 and 77,920 White-Black Locks on Rule30SeedLeftSide | We extend `Rule30SeedLeftSide` in core Lean 4.35.0 with the exact per-wheel settling law `AlignedFrom D A0 0 (F wdA0) 87866`, the sharpened `176,968` uniform horizon across all `87 |
| 2026-11-12 | `R30-20261112-20d647` | Lean Verified | Human Verified, Kit Contribution | Right-Wedge Dichotomy and Dyadic Escape on Rule30CommonGauge, and TailEq Invariance and Theta Non-Finiteness on Rule30DelayedDefectPeriods | We combine extensions to `Rule30CommonGauge` and `Rule30DelayedDefectPeriods` in core Lean 4.35.0 into a single unified submission and pull request:  1 |
| 2026-11-12 | `R30-20261112-8cb8b7` | Lean Verified | Human Verified, Kit Contribution | Combined White-Padding, Mixture Maintenance, Strip Encoding, and Forbidden-Word Laws Across Four Rule30 Modules | We combine extensions to four modules (`Rule30ArbitraryWhitePadding`, `Rule30WhitePaddingMixtures`, `Rule30FiniteStrips`, and `Rule30ForbiddenSuffix`) in core Lean 4.35.0 into a si |
| 2026-11-12 | `R30-20261112-773383` | Lean Verified | Human Verified, Kit Contribution | Vacuum Characterization, White-Padding Fixed Points, and Vacuum Predecessor Retention Across Three Rule30 Modules | We combine extensions to `Rule30WhitePaddingVacuumCriterion`, `Rule30WhitePadding`, and `Rule30ZeroPredecessor` in core Lean 4.35.0 into a single unified submission and pull reques |
| 2026-11-12 | `R30-20261112-cd05ee` | Lean Verified | Human Verified, Kit Contribution | Finite-Configuration Black-Run Exclusions, Block Trace Lengths, and Two-Sided Dyadic Diagonal Periodicity Across Three Rule30 Modules | We combine extensions to `Rule30FiniteBlackRuns`, `Rule30FiniteBlackRunBlocks`, and `Rule30FiniteDiagonals` in core Lean 4.35.0 into a single unified submission and pull request:   |
| 2026-11-13 | `R30-20261113-b7c453` | Lean Verified | Human Verified, Kit Contribution | Joint Stripe-Meeting Equivalence on Rule30StripeMeeting, Split Padded-Word Exclusions on Rule30PaddedWords, and Two-Sided Parametric Strip Certificates on Rule30ParametricStripCertificates | We combine extensions to `Rule30StripeMeeting`, `Rule30PaddedWords`, and `Rule30ParametricStripCertificates` in core Lean 4.35.0 into a single unified submission and pull request:  |
| 2026-11-20 | `R30-20261120-7d87d3` | Lean Verified | Human Verified, Kit Contribution | An isolated dyadic pulse from the right edge of Rule 30 | For every cutoff D ≤ k, the first D+1 right-edge source diagonals of the singleton contribute 1 at time 2^(k+2)-1 and 0 on the next 2^(k+1)-1 ticks |
| 2026-11-22 | `R30-20261122-f1c87a` | Lean Verified | Human Verified, Kit Contribution | Sparse periodic Rule 30 columns require gaps 12, 10, 9 when the initial row has a leftmost black cell | At any site of any Rule 30 configuration with a leftmost black cell, suppose the column eventually repeats a pattern of isolated black pulses, each followed by at least nine white  |
| 2026-11-23 | `R30-20261123-e99565` | Lean Verified | Human Verified | Ranked soundness in every column: the kit's block grammars hold for every configuration of rule 30 with a leftmost black cell | The kit's ranked-word method (`Rule30RankedWords.no_word_ranked`) excludes an eventual word $w$ of the **single-seed centre column** when a strip envelope $E$, a rank that never ri |
| 2026-11-26 | `R30-20261126-7a7308` | Lean Verified | Human Verified | Rule 30's black spacetime set is not semilinear, hence not Presburger-definable, for the seed, every left-bounded configuration and the apex section | A subset of $\mathbb N^2$ is semilinear exactly when it is definable in Presburger arithmetic $(\mathbb N,0,1,+)$ with parameters (Ginsburg-Spanier; Mathlib `presburger.definable_i |
| 2026-11-27 | `R30-20261127-be8111` | Lean Verified | Human Verified | For every slope p/q with 0 <= p < q, leftward and rightward, two adjacent digital lines of rule 30 from a configuration with a leftmost black cell are never both eventually periodic | Fix naturals $0 \le p < q$ and put $\mathrm{sh}(t) = \lfloor pt/q \rfloor$ (`Rule30Submission.sh`) |
| 2026-12-01 | `R30-20261201-72d811` | Lean Verified | Human Verified, Kit Contribution | A logarithmic margin for white runs at the Rule 30 center | For Rule 30 from a single black cell, let the center be white throughout a nonempty window of $L$ dates starting at time $a$ |
| 2026-12-01 | `R30-20261201-b281cf` | Lean Verified | Human Verified, Kit Contribution | Five Rule 30 Rows Without Isolated Black Cells | Problem 1, partial result |
| 2026-12-02 | `R30-20261202-c1a696` | Lean Verified | Human Verified, Kit Contribution | A Same-Age Dyadic Split for the Rule 30 Center Column | For Rule 30 started from one black cell, let H be a power of two and 0 < r < H |
| 2026-12-02 | `R30-20261202-a83552` | Lean Verified | Human Verified, Kit Contribution | Sharp Rule 30 Center-Run Bounds and a Period-Eight Boundary | For Rule 30 rows with their leftmost black cell at −W, we give Lean-verified witnesses attaining the known parity-dependent caps on initial center runs |
| 2026-12-02 | `R30-20261202-1f1003` | Lean Verified | Human Verified, Kit Contribution | Exact Algebraic Degree 2n - 1, Universal 2n Decision-Tree Bounds, and Signed-Fourier Evasiveness of Rule 30 | We introduce `Rule30AlgebraicDegree` in core Lean 4.35.0, resolving the open maximal-degree question in `Rule30TopCoefficient` and establishing universal all-`n` adaptive decision- |
| 2026-12-04 | `R30-20261204-c8b5bc` | Lean Verified | Human Verified, Kit Contribution | Curtis-Hedlund-Lyndon Shift Characterization, Sharp Lightcone Radius, Rule 86 Chiral Duality, and Space-Time Shift Velocity Quantization for Rule 30 | We introduce `Rule30CurtisHedlundShift` in core Lean 4.35.0 (with zero external dependencies and zero kernel tables), proving the Curtis-Hedlund-Lyndon shift characterization on `I |
| 2026-12-06 | `R30-20261206-ee354d` | Lean Verified | Human Verified, Kit Contribution | Rule 30 forcing sets: eleven cells behind any left edge certify 87,867 white cells of the initial row | Say that a list $C$ of cells (time, position) of a rule 30 space-time picture *forces* $n$ white cells from position $a$ if every initial row whose evolution is white on $C$ is whi |
| 2026-12-06 | `R30-20261206-5ad6b4` | Lean Verified | - | Rule 30 at the velocity of light carries less than one bit per step | Rule 30, $F(x)_i = x_{i-1} \oplus (x_i \vee x_{i+1})$, is XOR in its left input, so a change always moves one cell to the right per step: the right edge of the light cone is the di |
| 2026-12-06 | `R30-20261206-c6013e` | Lean Verified | Human Verified, Kit Contribution | Sub-Luminal Worldline Realizability, Global Antithetic Involutions, and Prefix Tail-Freedom in Rule 30 | We formalize `Rule30SubluminalRealization` in core Lean 4.35.0 (standard axioms only, built over `Rule30Prize`, `Rule30Realization`, `Rule30P2Bridge`, `Rule30SubluminalBorders`, an |
| 2026-12-06 | `R30-20261206-b5fe6a` | Lean Verified | Human Verified, Kit Contribution | Reusing one settled black diagonal to bound periodic template runs in Rule 30 | For Rule 30 from one black cell, suppose a left-moving-frame row at age $t+n$ matches a tile of spatial period $p$ and temporal period $q$ on $[K,H]$ |
| 2026-12-06 | `R30-20261206-71f4c7` | Lean Verified | Human Verified, Kit Contribution | Aperiodicity at every eastern site of the Rule 30/90 hybrid and logarithmic period-window bounds for a driven Rule 30 west | Put Rule 30 at sites i ≤ 0 and Rule 90 at sites i ≥ 1 |
| 2026-12-07 | `R30-20261207-797f9f` | Lean Verified | Human Verified, Kit Contribution | One two-site gap carries sixteen roots at the Rule 30 center | For Rule 30 from a single black cell, take any $s\ge1025$ with $s\equiv1\pmod{16}$ |
| 2026-12-11 | `R30-20261211-eea696` | Lean Verified | Human Verified | Two-run markers bound the factor complexity of Rule 30 columns | For single-seed Rule 30, let $P_p(n)$ count the distinct length-$n$ words in the temporal trace of column $p$ |
| 2026-12-12 | `R30-20261212-374428` | Lean Verified | Human Verified, Kit Contribution | Rule 30 on Boolean functions: the shortest complete seeds | Castronuovo, Dennunzio and Margara (arXiv:2610.34096) run rule 30 on cells that hold Boolean functions of a seed's $k$ variables |
| 2026-12-15 | `R30-20261215-094222` | Lean Verified | Human Verified, Kit Contribution | Two-generator branching Normal x Normal <= <a,c> and 1/3, 5/12, 1/2, 7/12 finite-level covers in the Rule 30 automaton group G_30 | We prove that the two-generator subgroup `⟨a, c⟩` of the signed Rule 30 west-diagonal automaton group `G_30 = ⟨a, b, c⟩` has full left projection onto `G_30` (`ac_replication`), co |
| 2026-12-15 | `R30-20261215-bc433f` | Lean Verified | Human Verified, Kit Contribution | Logarithmic growth of the eastern discrepancy under a proposed center period of Rule 30 | Suppose the single-seed center column of Rule 30 satisfies $c(t,0)=c(t+p,0)$ for all $t\ge T$, with $p\ge 2$ |
| 2026-12-16 | `R30-20261216-1866d7` | Lean Verified | Human Verified, Kit Contribution | Exact periods for every cutoff of the Rule 30 binomial reconstruction | **Problem 1, partial result.** Truncate Tigran Nersissian's binomial reconstruction of the single-seed Rule 30 center after left diagonal $J$ |
| 2026-12-16 | `R30-20261216-912cb4` | Lean Verified | Human Verified, Kit Contribution | Which readings of adjacent cells evolve locally on a finite Rule 30 seed? | **Problem 1, partial result.** Fix any nonempty finite Rule 30 seed |
| 2026-12-17 | `R30-20261217-3a8529` | Lean Verified | Human Verified, Kit Contribution | Problem 1 reduces to two cases of the exit bit on a refined white phase | Problem 1 is equivalent to two cases of a statement about one bit per period (`Rule30Submission.problem1_iff_exitBoundCore`) |
| 2026-12-17 | `R30-20261217-050de2` | Lean Verified | Human Verified, Kit Contribution | One discrepancy decides the sparse order of a Rule 30 truncation | For Trevor Cappallo's actual terminal pair, if the two older diagonals agree across a dyadic jump $2^l$ from offset $m<2^l$, then the sparse order of diagonal $j+2$ is at most $m$  |
| 2026-12-17 | `R30-20261217-95c3d5` | Lean Verified | Human Verified, Kit Contribution | Record truncations of the binomial reconstruction of the Rule 30 center | The center is the parity of an explicit binomial sum over Boolean sources (`Rule30Submission.binomialParity`) |
| 2026-12-17 | `R30-20261217-9c4c81` | Lean Verified | Human Verified, Kit Contribution | The graded right-edge lift of Rule 30 and the parity of its top grade | In the nonnegative graded lift of Rule 30, the coefficients at the center reach exactly the grade bound $\mathrm{grade}(t)$ and vanish above it (`Rule30Submission.center_grade_exac |
| 2026-12-17 | `R30-20261217-bb0abd` | Lean Verified | Human Verified, Kit Contribution | The second possible eastern arrival at the Rule 30 center | For two Rule 30 histories agreeing on $[-d-1,d)$ at time 0, the leading and next eastern discrepancies satisfy exact recurrences (`Rule30Submission.two_arrival_recurrences`) |
| 2026-12-17 | `R30-20261217-416001` | Lean Verified | Human Verified, Kit Contribution | Late observations of Rule 30 right diagonals determine XOR mixtures | On right diagonals selected at successive period doublings, the differences between a common age $t$ and its dyadic shifts $t+2^e$ form a triangular observation system |
| 2026-12-17 | `R30-20261217-b25090` | Lean Verified | Human Verified, Kit Contribution | Exact Newton orders of AND masks of Rule 30 right record diagonals | On actual singleton right diagonals at strict period doublings, each AND mask of selected diagonals has exact Newton order equal to the sum of their half-periods: its $w$-th differ |
| 2026-12-17 | `R30-20261217-178ff0` | Lean Verified | Human Verified, Kit Contribution | An explicit onset for the record truncations of the Rule 30 center | Every strict left-period record $m$ has a center-reconstructing truncation $G_{m+1}$ with the explicit period $3H$ from age $m+1+H$, where $H=2^k$ is the dyadic bound coming from t |
| 2026-12-17 | `R30-20261217-02e6f1` | Lean Verified | Human Verified, Kit Contribution | Reading spatial phase in Rule 30 with the fewest binary observations | **Problem 1, partial result.** How many binary observations locate a site in a Rule 30 strip? For every nonempty finite seed and every $n\geq0$, the theorem `phase_readings` gives  |
| 2026-12-17 | `R30-20261217-87e713` | Lean Verified | Human Verified, Kit Contribution | Which Rule 30 pair readings survive sampling at any interval? | For any nonempty finite Rule 30 seed, let P be a nonconstant Boolean reading of adjacent cells |
| 2026-12-18 | `R30-20261218-bc03f7` | Lean Verified | Human Verified, Kit Contribution | Seven lags at every radius for Rule 30 pair readings | For each nonempty finite Rule 30 seed, let $Y_t(i)=C(X_t(i),X_t(i+1))$ for a Boolean table |
| 2026-12-19 | `R30-20261219-2e884e` | Lean Verified | Human Verified, Kit Contribution | Two simultaneous mirror comparisons recover all four in Rule 30 | For every Rule 30 history $X$, let $M_d(t)=X(t,-d)\oplus X(t,d)$ |
| 2026-12-20 | `R30-20261220-c531e0` | Lean Verified | Human Verified, Kit Contribution | A common grid of distinct interior pair histories in the Rule 30 singleton | Start Rule 30 from a single black cell |
| 2026-12-21 | `R30-20261221-9ddd2b` | Lean Verified | Human Verified, Kit Contribution | A centre word forces any row patch: vertical and horizontal universality coincide in Rule 30 | For each radius j and target patch, one centre word forces that patch in every Rule 30 history that reads it |
| 2026-12-22 | `R30-20261222-d98f53` | Lean Verified | Human Verified, Kit Contribution | Five starts detect a repeated fall in Rule 30 | Suppose the Rule 30 center from a single black cell has period $p>0$ from $T$ |
| 2026-12-23 | `R30-20261223-0d2da9` | Lean Verified | Human Verified, Kit Contribution | Ten exact waiting times at a Rule 30 black wall | Let $H(k)$ be the least $n$ such that, for every Rule 30 row, site and start time, $n$ consecutive black inputs at that site force $(01)^k$ immediately to its right after the last  |

### P1: Other Structural Results (30)

| Date | ID | Status | Tags | Title | Summary |
|---|---|---|---|---|---|
| 2026-11-05 | `R30-20261105-cf9582` | Lean Verified | Human Verified, Kit Contribution | Semiflow, All-White Driver Injection, Complete Left-Bounded Column Nonperiodicity, and Single-Free-Phase Aperiodicity in Rule30DrivenLeft | We extend `Rule30DrivenLeft` (Prize Problem 1) in core Lean 4.35.0 with four structural results on the driven left half `L c s`:  1 |
| 2026-11-05 | `R30-20261105-f1a386` | Lean Verified | Human Verified, Kit Contribution | Permanent Boundary Bit-Flip Invariance, Prefix Injectivity iter_low_iff, and Low-Bit Equivalence of fwN in Rule30RightWall | We extend `Rule30RightWall` (Prize Problem 1) in core Lean 4.35.0 by proving permanent boundary bit-flip invariance, prefix injectivity (`iter_low_iff`), global injectivity (`iter_ |
| 2026-11-06 | `R30-20261106-5b95a1` | Lean Verified | Human Verified, Kit Contribution | All-Column Window Locality, Top-Edge Bit-Flip Propagation, Space-Time Slice Bijection, and Single-Free-Phase Determination in Rule30DrivenLeft | We extend `Rule30DrivenLeft` (Prize Problem 1) in core Lean 4.35.0 with seven all-column (`forall d : Nat`) theorems establishing window locality, top-edge bit-flip propagation, sp |
| 2026-11-06 | `R30-20261106-9760e1` | Lean Verified | Human Verified, Kit Contribution | Inward Self-Twin Anti-Periodicity, Unconditional 2P Layer Return, and the 2^d * P Inward Periodicity Tower in Rule30RightWall | We extend `Rule30RightWall.WindowClosed` (Prize Problem 1) in core Lean 4.35.0 by proving inward self-twin anti-periodicity, unconditional `2 * P` layer return, and the `2 ^ d * P` |
| 2026-11-06 | `R30-20261106-a1b74d` | Lean Verified | Human Verified, Kit Contribution | All-Time Bitwise Light-Cone Bounds, Outward Top-Bit Shift, and Strict Orbit Time-Injectivity of IntegerForm in Rule30ZeroBoundary | We extend `Rule30ZeroBoundary.IntegerForm` (Prize Problem 1) in core Lean 4.35.0 by proving all-time bitwise light-cone bounds, outward top-bit shift (`m + t` and `m + 2 * s`), and |
| 2026-11-06 | `R30-20261106-480256` | Lean Verified | Human Verified, Kit Contribution | Unconditional Left-Cone Arrival Divergence, Left-Half Shift-Freedom, and Exact Shift Recovery of evol seed in Rule30TraceEdge | We extend `Rule30TraceEdge` (Prize Problem 1) in core Lean 4.35.0 by proving unconditional left-cone arrival-time divergence, left-half trace shift-freedom, and exact shift recover |
| 2026-11-06 | `R30-20261106-b78c39` | Lean Verified | Human Verified, Kit Contribution | Period-Multiple Phase Lifting, Universal Episode Dichotomy, and Bidirectional EternalTail Characterizations in Rule30EpisodeBridge | We extend `Rule30EpisodeBridge` (Prize Problem 1) in core Lean 4.35.0 by proving period-multiple lifting of `IsPhase`, additive composition of `shiftPhase`, the universal episode d |
| 2026-11-07 | `R30-20261107-33f9c4` | Lean Verified | Human Verified, Kit Contribution | Complete All-Period Unconditional 31-Column Inward Non-Periodicity Closure Across Small, Intermediate, and Large Periods | We prove 15 unconditional theorems in core Lean 4.35.0 upgrading all remaining periods `P in {1, 2, 5, 6, 22, 23, 28, 29, 30, 31, 32, 33, 34}` and `P >= 35` to 31-to-34-column inwa |
| 2026-11-11 | `R30-20261111-09adcf` | Lean Verified | Human Verified, Kit Contribution | Leading-Edge First and Second Differences, Vanishing Sub-Leading Third Differences, and Prefix-Preserving 2-Cube Face Escape from InX | We extend `Rule30ConeTip` in core Lean 4.35.0 with the leading-edge first and second difference identities at depth `t + 1`, the vanishing of all third differences involving the su |
| 2026-11-11 | `R30-20261111-522dd5` | Lean Verified | Human Verified, Kit Contribution | Multi-Period Travelling-Wave Return and Block-Shift Equivariance for Free Ternary Codes at Periods 12 and 15 | We extend `Rule30TernaryWaves` in core Lean 4.35.0 with multi-period phase invariance and co-moving return (`field_mul_period`, `orbit_field_mul_period`), multi-period physical tra |
| 2026-11-11 | `R30-20261111-15cfcd` | Lean Verified | Human Verified, Kit Contribution | Shifted-Window Run-End Density Bounds, One-Third Ceiling Under Source Vanishing, and Sliding-Window State Recovery | We extend `Rule30SourceObservables` in core Lean 4.35.0 with shifted-window run-end density bounds, the one-third black-cell ceiling under source vanishing, quantitative run-end so |
| 2026-11-12 | `R30-20261112-97d82f` | Lean Verified | Human Verified, Kit Contribution | Restricted Backward-Tube Laws on Rule30RestrictedBackwardTube, and Unconditional P >= 78 One-Black and Monochromatic Six-Tail Exclusions on Rule30SixTail | We combine extensions to `Rule30RestrictedBackwardTube` and `Rule30SixTail` in core Lean 4.35.0 into a single unified submission and pull request:  1 |
| 2026-11-17 | `R30-20261117-ff63e4` | Lean Verified | Human Verified, Kit Contribution | Universal Even-Time Zero-Density Laws for GE2 and SurvivesTo, Finite-Horizon Cutoff, and Exponential Seed Growth in Rule 30 | Building on `R30-20261117-ed1335` (#353), we establish three universal quantitative horizon laws for `GE2`, `Zc`, and `survivingSeeds` in `Rule30ZeroCoastBridge` in core Lean 4.35. |
| 2026-11-18 | `R30-20261118-1b184c` | Lean Verified | Human Verified, Kit Contribution | Exact Even-Time Zero Count (Zc) Increment and Macro-Cycle Termination Equivalences for iterVoidMacro | Building on `R30-20261117-9aa39b` (#355), we formalize in core Lean 4.35.0 the exact bridge between the variable-step `{6, 10}` Void return map (`voidMacroStep`, `iterVoidMacro`),  |
| 2026-11-19 | `R30-20261119-95d93e` | Lean Verified | Human Verified, Kit Contribution | Packed Sideways Walk Seed-Bit Recovery, High-Bit Synchronization Under 6-10 Reset Toggle, and SurvivingSeeds Bijection | Building on `R30-20261119-7acd62` (#363) and `Rule30ResetSwapCore` (#362), we formalize in core Lean 4.35.0 the bridge between the packed sideways reconstruction walk `Rule30ResetS |
| 2026-12-02 | `R30-20261202-65d4fb` | Lean Verified | Human Verified, Kit Contribution | Dyadic Rule 150 Steps and Rule 30 Defect Parity | Problem 1, partial result |
| 2026-12-03 | `R30-20261203-cce533` | Lean Verified | Human Verified, Kit Contribution | Signed Cluster Coefficients and Two's-Complement Predecessor Bijection for Rule 30 | For the moving-index Rule 30 bit update `move f i = f i xor (f (i-1) or f (i-2))` (zero-padded below index 0), we formalize an exact integer cluster-coefficient identity and a two' |
| 2026-12-03 | `R30-20261203-cf8462` | Lean Verified | Human Verified, Kit Contribution | Four-Bond Aperiodicity and Northeast Double-White Parity in Rule 30 | We formalize two structural results for Elementary Cellular Automaton Rule 30 in core Lean 4.35.0 (no Mathlib) |
| 2026-12-06 | `R30-20261206-ddd65d` | Lean Verified | Human Verified, Kit Contribution | Right-edge doubling parity criterion and third-doubling veto in Rule 30 | We prove an exact period-doubling parity criterion and a third-doubling veto for the Rule 30 right-edge recurrence `w (t + 1) = w t ^^ (u t \|\| v t)` and specialize both to single |
| 2026-12-11 | `R30-20261211-9e48c3` | Lean Verified | Human Verified, Kit Contribution | Overlapping windows cannot reduce the spatial information rate of Rule 30 | Can overlapping measurements compress Rule 30 and still predict their own future? Take any table on w consecutive cells and read it every s sites on a bi-infinite row |
| 2026-12-12 | `R30-20261212-88a866` | Lean Verified | Human Verified, Kit Contribution | When do parallel copies of Rule 30 have a common local root? | For all $q,k,n\ge 1$, there is a cellular automaton on $q$ parallel binary rows whose $k$-th iterate runs $n$ ticks of Rule 30 independently on each row **if and only if** $k\mid q |
| 2026-12-12 | `R30-20261212-90eb96` | Lean Verified | Human Verified, Kit Contribution | An aperiodic mirror comparison within four cells of the Rule 30 center | For the single black seed in Rule 30, put $D_j(t)=x_{-j}(t)\oplus x_j(t)$ |
| 2026-12-15 | `R30-20261215-7c3456` | Lean Verified | Human Verified, Kit Contribution | Repeat bounds at lags one to four for a Rule 30 column and its OR mask | Let a Rule 30 row have leftmost black cell $lo$ |
| 2026-12-17 | `R30-20261217-3c4c12` | Lean Verified | Human Verified, Kit Contribution | Coprime moduli cannot both truncate the Newton series of the Rule 30 center | For coprime moduli $m,n>1$ and arbitrary onsets $A,B$, the center tails $t\mapsto C(A+t)$ and $t\mapsto C(B+t)$ cannot both have finite Newton support, modulo $m$ and modulo $n$ re |
| 2026-12-17 | `R30-20261217-ff630c` | Lean Verified | Human Verified, Kit Contribution | No uniform local update predicts the Rule 30 pair projection on a tail | For every radius $r$ and onset $T$ there are a row $t\ge T$ and positions $a,b$ whose radius-$r$ windows of the pair field $\mathrm{pair}_t(x)=A(t,x)\wedge A(t,x+1)$ agree while th |
| 2026-12-17 | `R30-20261217-b684a5` | Lean Verified | Human Verified, Kit Contribution | Exact seed congruences for the GE2 gaps of Rule 30's zero-wall dynamics | For each of the four GE2 gaps $g$, a seed $X$ produces that gap exactly when $X\equiv\mathrm{rep}(g)\pmod{2^{\mathrm{horizon}(g)}}$ (`Rule30Submission.hasGap_iff`) |
| 2026-12-18 | `R30-20261218-a0ba6c` | Lean Verified | Human Verified, Kit Contribution | How far must a predictor of Rule 30 pair readings look? | For each nonempty finite Rule 30 seed, let $Y_t(i)=C(X_t(i),X_t(i+1))$ for a nonconstant Boolean table |
| 2026-12-18 | `R30-20261218-cf42c6` | Lean Verified | Human Verified, Kit Contribution | How many readings force the Rule 30 seed cone? | How many cell values force the Rule 30 diagram from a single black cell? The observer may choose any finite list of nonnegative times and integer positions |
| 2026-12-18 | `R30-20261218-a167f4` | Lean Verified | Human Verified, Kit Contribution | Counting finite Rule 30 root classes by the degree of a black-cell test | For the single black cell, let $D(L)$ be the least degree of a nonzero binary signal of age that can be 1 only when a fixed finite window starting $2L$ sites from the moving right  |
| 2026-12-20 | `R30-20261220-623600` | Lean Verified | Human Verified, Kit Contribution | Rowland equivalence via arbitrarily sparse all-ones residues | Let p = 2^k |

### P1: Period 2 / Gate Clocks / Alternating (84)

| Date | ID | Status | Tags | Title | Summary |
|---|---|---|---|---|---|
| 2026-11-05 | `R30-20261105-c15ef5` | Lean Verified | Human Verified, Kit Contribution | Locks at the wall of rule 30's rain-tailed rows: letters forced for ever, whatever lies below | Read rule 30 from its rightmost black cell, using the kit's edge map T, and consider codes with an alternating tail |
| 2026-11-05 | `R30-20261105-b2dca8` | Lean Verified | Human Verified, Kit Contribution | Column -9 Closed Form, Phase-2 Conjunction-XOR Reduction, and Column -10 Phase-2 Pure XOR Transport Under colPattern001s in Rule30EtherThreeSkeleton | We extend `Rule30EtherThreeSkeleton` (Prize Problem 1) in core Lean 4.35.0 by proving the exact closed form of column `-9`, its `no11` single-literal collapse, and the pure XOR tra |
| 2026-11-06 | `R30-20261106-8e3d0b` | Lean Verified | Human Verified, Kit Contribution | Order-Zero Non-Closure, Cumulative (10)^m Countdown Exponents, and the E + 2^E + 2 Closing-Horizon Jump in Rule30ClosingLaw | We extend `Rule30ClosingLaw` (Prize Problem 1) in core Lean 4.35.0 by proving order-zero non-closure, cumulative `(10)^m` countdown exponents, the complementary keep characterizati |
| 2026-11-06 | `R30-20261106-5c4a38` | Lean Verified | Human Verified, Kit Contribution | Depth-5 Left-Space Arrival Laws, Three-Column Inward Non-Periodicity, White-Gate Transmission, Bounded-Horizon {0, 1} Divergence, and the P1-P2-P3 Master Closure Map | We prove 18 theorems in core Lean 4.35.0 uniting depth-5 left-space diagonal laws (`D 0 . |
| 2026-11-07 | `R30-20261107-5a9f3e` | Lean Verified | Human Verified, Kit Contribution | Exact White-Diagonal Counting Through Depth 33 (whiteCount 7..27 = 2, whiteCount 28..33 = 3), Universal Column Complementation Laws, and 15-to-25-Column Inward Non-Periodicity for Periods 1, 3, 4, 5,  | We prove 16 unconditional theorems in core Lean 4.35.0 establishing the exact values of `Rule30LeftReset.whiteCount j` through depth `j = 33` and five universal left-column complem |
| 2026-11-07 | `R30-20261107-e083d1` | Lean Verified | Human Verified, Kit Contribution | Three-Bit Period-8 Oscillator Gates D 31 to D 34, Multiplexer Conservation on D 34, and 21-to-29-Column All-Period Inward Non-Periodicity | We prove 16 unconditional theorems in core Lean 4.35.0 extending the left-cone diagonal oscillator into the period-8 regime (`D 31 . |
| 2026-11-07 | `R30-20261107-254af0` | Lean Verified | Human Verified, Kit Contribution | Closed 3-Bit Period-8 Oscillator Recurrence, D 35 Gate, Block-8 Weights on D 32/33/35, Unconditional HalfDensity of D 34, Center-Diagonal Equivalence, and All-Period 28-Column Inward Non-Periodicity | We prove 16 unconditional theorems in core Lean 4.35.0 closing the autonomous 3-bit recurrence on `(D 8, D 10, D 29)`, proving the 3-bit gate law for `D 35` and exact 8-step block  |
| 2026-11-07 | `R30-20261107-caf8ff` | Lean Verified | Human Verified, Kit Contribution | Three-Bit Gate Laws and Block-8 Weights for D 36 and D 37, Arrival Table through D 36, 29-Column All-P!=8 Inward Non-Periodicity, and 31-to-34-Column Intermediate Period Exclusions | We prove 16 unconditional theorems in core Lean 4.35.0 extending the 3-bit period-8 oscillator gate cascade to `D 36` and `D 37`, proving their exact 8-step block weights (3 and 6) |
| 2026-11-07 | `R30-20261107-feaab1` | Lean Verified | Human Verified, Kit Contribution | Three-Bit Gate Cascade D 38..D 44, Period-4 Collapse D 45 = D 10 and HalfDensity of D 45, 38/39-Column Exclusions for P = 8 and P = 17, and All-Period 29-Column Inward Non-Periodicity | We prove 16 unconditional theorems in core Lean 4.35.0 extending the 3-bit period-8 oscillator gate cascade through `D 44`, proving the exact period-4 collapse `D 45 t = D 10 t` (` |
| 2026-11-08 | `R30-20261108-9fc145` | Lean Verified | Human Verified, Kit Contribution | All-Period Unconditional 353-Column and 384-to-392-Column Inward Non-Periodicity of Rule 30 via Autonomous 15-Cell Sliding-Window and Covering-Triple Cascades | We establish unconditional all-period 353-column inward non-periodicity for Rule 30 (Prize Problem 1) in core Lean 4.35.0, together with 384-column exclusion across all periods 1 < |
| 2026-11-08 | `R30-20261108-261a30` | Lean Verified | Human Verified, Kit Contribution | The Column-One Language Beside a Period-Three Center Weakens the Left Statements That Exclude Period Three | If the center column of rule 30 were eventually periodic with period three, it would repeat 001 or 011, and the kit reduces each case to an open statement about the left half alone |
| 2026-11-08 | `R30-20261108-4580fa` | Lean Verified | Kit Contribution | Universal L-Cycle Oscillator Closure, White-Diagonal Parity Dichotomy, All-Depth Cascade Inward Non-Periodicity, and Left-Half-Plane Aperiodicity Dichotomy | We prove 15 universal all-depth theorems in core Lean 4.35.0 across `Rule30LeftAntiPeriod`, `Rule30TraceEdge`, and `Rule30DrivenLeft`:  1 |
| 2026-11-09 | `R30-20261109-ec5566` | Lean Verified | Human Verified, Kit Contribution | No Uniform Density Floor for the Left Half of Rule 30 | Fix a periodic center pattern $c$ of rule 30 |
| 2026-11-10 | `R30-20261110-8eccec` | Lean Verified | Human Verified, Kit Contribution | A quantitative period-agreement bound for the driven left half of Rule 30 | For every positive period $P$, every positive initial left-edge distance $m$, every onset $T$, and every finite nonzero left-half seed with leftmost black cell at $-m$, impose a dr |
| 2026-11-10 | `R30-20261110-1f7087` | Lean Verified | Human Verified, Kit Contribution | The Cut Ether Is Off the Single Cell's Edge Cycle: Depth 8 with Phase 16, and No Flush Thirteen-Cell Ether Word on the Single Cell | In core Lean 4.35.0 we locate the kit's cut ether on the edge dynamics of rule 30 |
| 2026-11-10 | `R30-20261110-901d7a` | Lean Verified | Human Verified, Kit Contribution | Quantitative Clock Bounds on Three-Gap Droughts, Eight-Step Three-Gap Spacing, and Direct Eight-Depth Renormalization of Psi R | We prove in core Lean 4.35.0 on `Rule30DrivenPrefix` the exact stepwise period-5 law for 3-gap-free `Window` stretches, quantitative `free_bits_clock` upper bounds on 3-gap drought |
| 2026-11-10 | `R30-20261110-2c22dc` | Lean Verified | Human Verified, Kit Contribution | Two-Tick Transfer Matrix Commutation, All-Phase Fibonacci Coin Counts, Exact Scoin Bounds, and the Coin-Ladder Reduction for Period Two | We prove in core Lean 4.35.0 on `Rule30PeriodTwoLadder` the 2-tick transfer-matrix commutation law (`I_2 * F_2 = F_2 * I_2 = F_2`), starting-tick invariance and closed-form Fibonac |
| 2026-11-10 | `R30-20261110-2a4eef` | Lean Verified | Human Verified, Kit Contribution | A Sharp Black-Count Bound on Five Adjacent Columns of Every Rule 30 Trajectory | In core Lean 4.35.0 we prove that any five adjacent physical columns of any Rule 30 trajectory contain at most 3T + 2 black cells during any interval of T ticks |
| 2026-11-11 | `R30-20261111-63a2fc` | Lean Verified | Human Verified, Kit Contribution | Exact Free-Tail Characterization of Double-Step Collisions on InX, Full Coalescence of rowA and rowB from Tick 2, and Gate-Spacing Exclusion | We extend `Rule30UnrestrictedClosing` in core Lean 4.35.0 with the exact free-tail characterization of `2m`-tick collisions on `InX`, full-trajectory coalescence of `rowA` and `row |
| 2026-11-11 | `R30-20261111-d0b127` | Lean Verified | Human Verified, Kit Contribution | Parameter Invariance, Odd-Block Reflection Symmetry, Four-Column Anti-Synchronization, and Light-Cone Bounds for the Radius-Two Clock | We extend `Rule30RadiusTwoClock` in core Lean 4.35.0 with the universal `(p, q)`-invariance of the trajectory from `seed02`, odd-block reflection symmetry about `j = -1`, four-colu |
| 2026-11-11 | `R30-20261111-381a02` | Lean Verified | Human Verified, Kit Contribution | Affine Pullback of Inverse Linear Charts, Fixed-Point Classification of Induced Dynamics, and Non-Affinity of Spatial Depth Coordinates | We extend `Rule30LinearCharts` in core Lean 4.35.0 with the ternary affinity of the inverse chart `fb o Phi'` on `A`, the explicit shift-conjugate formula and exact two-point fixed |
| 2026-11-11 | `R30-20261111-2378f2` | Lean Verified | Human Verified, Kit Contribution | Finite-Horizon Driver Periodicity, Arbitrary-Depth Column-Pair Propagation, and Depth-Sharpened Window Bounds in the Driven Left Half | We extend `Rule30DrivenLeftWindows` in core Lean 4.35.0 by weakening the global driver periodicity hypothesis to finite-window periodicity and generalizing the period-window bound  |
| 2026-11-12 | `R30-20261112-286d9c` | Lean Verified | Human Verified, Kit Contribution | Right-Shifted Black-Diagonal Aperiodic Bands, Short-Long Band Gluing for Problem 1, and Odd-Multiple Anti-Period Exclusions | We extend `Rule30AperiodicBand` in core Lean 4.35.0 by proving the right-shifted black-diagonal band theorem `LongPeriodBand J J (min 0 ((J : Int) - (T_J : Int)))` (shifting the co |
| 2026-11-12 | `R30-20261112-ba869b` | Lean Verified | Human Verified, Kit Contribution | Difference-Operator Algebra, Left-Front Advance and Black-Center Masking Criteria, and Rooted-Front Uniqueness | We extend `Rule30RootedFront` in core Lean 4.35.0 with the exact Boolean algebra of the one-step difference operator `mis` and whole-line difference field `dif`, uniqueness of the  |
| 2026-11-12 | `R30-20261112-ce25c3` | Lean Verified | Human Verified, Kit Contribution | Early Wheel-400 Forced Fronts, Branch-Sharp Horizons at Wheel 87,866, and OnStrip Mutual Exclusion on Rule30FourFronts | We extend `Rule30FourFronts` in core Lean 4.35.0 with the early forced settling front through wheel `400` at strip tick `783`, the intermediate fork-wheel settling fronts `117,439` |
| 2026-11-12 | `R30-20261112-5809bd` | Lean Verified | Human Verified, Kit Contribution | Early Wheel-400 Forced Fronts, Branch-Sharp Horizons at Wheel 87,866, and OnStrip Mutual Exclusion on Rule30FourFronts | We extend `Rule30FourFronts` in core Lean 4.35.0 with the early forced settling front through wheel `400` at strip tick `783`, the intermediate fork-wheel settling fronts `117,439` |
| 2026-11-12 | `R30-20261112-d0ac23` | Lean Verified | Human Verified, Kit Contribution | Family-Wide u R Word-Reading Laws, All-Time Gate-Trap Containment of lock5, and Period Incompatibility on Rule30SidewaysLocks | We extend `Rule30SidewaysLocks` in core Lean 4.35.0 with family-wide exact word-reading and periodicity laws for `u R` across all three infinite prefix families (`lock5`, `lock7`,  |
| 2026-11-12 | `R30-20261112-a255a6` | Lean Verified | Human Verified, Kit Contribution | Sparse Preimage Equivalences, White-Pulse Stripe Symmetries, and Universal Trap-Entry Spacing Laws Across Three Rule30 Modules | We combine extensions to `Rule30SparsePreimage`, `Rule30WhitePulse`, and `Rule30GateTrap` in core Lean 4.35.0 into a single unified submission and pull request:  1 |
| 2026-11-12 | `R30-20261112-53dd1a` | Lean Verified | Human Verified, Kit Contribution | Double-Period Return of 1-Bit Prefix Extensions on Rule30ClockBirthDemodulation, and Modulo-2^n LowEq and Multi-Period Front Returns on Rule30ZeroBoundaryStripeFrontLift | We combine extensions to `Rule30ClockBirthDemodulation` and `Rule30ZeroBoundaryStripeFrontLift` in core Lean 4.35.0 into a single unified submission and pull request:  1 |
| 2026-11-13 | `R30-20261113-e00ea8` | Lean Verified | Human Verified, Kit Contribution | Period-31 Gate Transform Non-Spacing, NearSpaced Shift Laws, 4-Bit Controlled-Response Reductions, and Spatially 4-Periodic Counterexample Profiles Across Four Rule30 Modules | We combine extensions to four modules (`Rule30SpacingGapCounterexample`, `Rule30ExactReturn`, `Rule30ControlledResponse`, and `Rule30PeriodicProfileCounter`) in core Lean 4.35.0 in |
| 2026-11-13 | `R30-20261113-043ea0` | Lean Verified | Human Verified, Kit Contribution | Official evol XOR Rigidity, Ruler Depth Uniqueness, Rain-Pair Complementarity and Orbit Laws, and Future Truncated Mergers Across Four Rule30 Modules | We combine extensions to four modules (`Rule30XorRigidity`, `Rule30FrozenRuler`, `Rule30EdgeStaircases`, and `Rule30PrefixMerger`) in core Lean 4.35.0 into a single unified submiss |
| 2026-11-13 | `R30-20261113-7ac26c` | Lean Verified | Human Verified, Kit Contribution | 4-Bit Terminal Clock Return Equivalences on Rule30TerminalClock, Two-Block W(17) Exclusions on Rule30White17Runs, and Four-Category Grammar Corollaries on Rule30GrammarRuns | We combine extensions to `Rule30TerminalClock`, `Rule30White17Runs`, and `Rule30GrammarRuns` in core Lean 4.35.0 into a single unified submission and pull request:  1 |
| 2026-11-13 | `R30-20261113-01ff1f` | Lean Verified | Human Verified, Kit Contribution | Contextual Distinction and Problem 1 Period Reduction on Rule30Prize, Child Profile Uniqueness on Rule30TemporalProfiles, Least-Period Uniqueness on Rule30UniversalStart, and Four-Point Affine Gate Cr | We combine extensions to four modules (`Rule30Prize`, `Rule30TemporalProfiles`, `Rule30UniversalStart`, and `Rule30GateClocks`) in core Lean 4.35.0 into a single unified submission |
| 2026-11-15 | `R30-20261115-2d4add` | Lean Verified | Human Verified | Windows That Always Return: Recurrent Two- and Three-Column Patterns of Rule 30, and Why the White Pair Is Not Among Them | For every configuration $x$ of rule 30 with a leftmost black cell, every column $i$ and every time $T$, there is $t \ge T$ at which the window on columns $i, i+1, i+2$ lies in each |
| 2026-11-16 | `R30-20261116-e149ec` | Lean Verified | Human Verified, Kit Contribution | Hierarchical 42-Bit Zero-Coast Seed Classification, NoMass(17, 42), and Box-Termination Ladder in Rule 30 | We extend `Rule30ZeroCoastBridge` in core Lean 4.35.0 with a hierarchical 42-bit seed classification for the B35 reset-gate survival relation `SurvivesTo y H`, establishing concret |
| 2026-11-19 | `R30-20261119-5896c2` | Lean Verified | Human Verified, Kit Contribution | Mean first white return for periodic Rule 30 profiles | Fix a positive temporal clock Q and put N = 2^Q |
| 2026-11-19 | `R30-20261119-cefcc1` | Lean Verified | Human Verified | Exact Center ANF Degree 2n-1, Fixed-R Right-Fiber Bijections, De Bruijn Chiral Homology, Spatial Anti-Conservation, and 2-Adic Right-Boundary Invariance in Rule 30 | We present a 100% standalone, self-contained Lean 4 formalization of thirty-five unconditional theorems across five orthogonal structural domains of Elementary Cellular Automaton R |
| 2026-11-22 | `R30-20261122-094213` | Lean Verified | Human Verified, Kit Contribution | How soon can the readings beside the Rule 30 center repeat? | At every positive age $T$ of the singleton, observe one letter for a black center and distinguish the two right-neighbor colors at a white center |
| 2026-11-23 | `R30-20261123-6c3fa9` | Lean Verified | Human Verified, Kit Contribution | The golden half-circle word at every phase beside a Rule 30 clock | Suppose a Rule 30 row has a leftmost black cell at or left of the origin, and column zero eventually reads white at even ticks and black at odd ticks |
| 2026-11-24 | `R30-20261124-4eb126` | Lean Verified | Human Verified, Kit Contribution | One column shows when a right half of Rule 30 has entered the gate trap | Drive a right half of Rule 30 with the alternating column, black first, and read column 1 at the white ticks: its gate |
| 2026-11-24 | `R30-20261124-29afb4` | Lean Verified | Human Verified, Kit Contribution | Seven-white gaps in cyclic pulse trains of Rule 30 | For every finite cyclic list of white gaps $q_1,\ldots,q_k$, suppose each $q_i$ is 7 or at least 9, and at least one is 22 or longer |
| 2026-11-25 | `R30-20261125-301e35` | Lean Verified | Human Verified, Kit Contribution | Two blocks set in the order of an irrational rotation do not stand beside an alternating column, in a Rule 30 row with a leftmost black cell | Turn a circle by an irrational angle and ask at each step whether the point is in a fixed arc, starting on the orbit of an end of the arc |
| 2026-11-25 | `R30-20261125-257977` | Lean Verified | Human Verified, Kit Contribution | Three ticks per cell is the optimal Rule 30 trap-entry slope beside period three | Drive the right half of Rule 30 by a column repeating 001 or 011 |
| 2026-11-26 | `R30-20261126-8c236d` | Lean Verified | Human Verified, Kit Contribution | Rotation-Ordered Blocks Beside an Alternating Rule 30 Column When the Denominator Ratios Have Limsup Above Six | In Lean 4.35.0 with Mathlib we extend our entry R30-20261125-301e35 from the two end orbits of an arc to every phase, for a large class of angles |
| 2026-11-26 | `R30-20261126-60fd54` | Lean Verified | Human Verified, Kit Contribution | Period-3 Western Observables and Depth-12 Aperiodicity: Split 5-Word Exclusions Six Cells West, Uniform Sliding Population Bounds Two Cells West, and Infinite Support of Periodic Depth-12 Trajectories | We establish fifteen unconditional theorems in core Lean 4.35.0 extending `Rule30WestSixReading`, `Rule30WestTripleWeight`, and `Rule30PeriodThreeDepthTwelve` (Prize Problem 1, cen |
| 2026-11-27 | `R30-20261127-e97216` | Lean Verified | Human Verified, Kit Contribution | Rule 30 time differences have no elementary update rule | A partial result for Problem 1 |
| 2026-11-27 | `R30-20261127-6f6639` | Lean Verified | Human Verified, Kit Contribution | Minimal Tail Automata, Exact Lucas Eastern Realizability, and the 13-State Period-3 Recurrent Wake Necklace: 35-State Long-Run Shield DFA, 2*L_m - (-1)^m Alternating Wall Law, and Exact 8^m Wake Entro | We prove fifteen unconditional theorems in core Lean 4.35.0 resolving open automaton and infinite-family notes in `Rule30LongRunTails` and establishing exact entropic and closed-fo |
| 2026-11-27 | `R30-20261127-20bf8c` | Lean Verified | Human Verified, Kit Contribution | A whole language of seven- and nine-white gap clocks excluded from the Rule 30 centre, at every length | Let qs be a nonempty list of white gaps, each 7 or 9, whose cyclic sequence has no three consecutive 7s and no four consecutive gaps 7, 9, 7, 9 |
| 2026-11-27 | `R30-20261127-157e8c` | Lean Verified | Human Verified, Kit Contribution | Two falling phases in every six columns of single-seed Rule 30, at every modulus from three | A column of Rule 30 from a single black cell falls at tick t when it is black at t and white at t + 1 |
| 2026-11-28 | `R30-20261128-9305af` | Lean Verified | Human Verified, Kit Contribution | An isolated black cell within seven wheels after a first clock loss in Rule 30 | On a recurrent Rule 30 left-edge strip, let wheel a be permanently white, let the next wheel first lose the clock of period 2ᵉ, and let b be the next permanently white wheel |
| 2026-11-29 | `R30-20261129-366778` | Lean Verified | Human Verified, Kit Contribution | Forced falling parities at named sites west of an alternating Rule 30 centre | A column of Rule 30 from a single black cell falls at tick t when it is black at t and white at t + 1 |
| 2026-11-30 | `R30-20261130-2a093b` | Lean Verified | Human Verified, Kit Contribution | Reading Rule 30 center runs from one row and counting center words from an eastern white interval | At any age of the single-black-cell evolution, read the center and its western neighbors as the binary digits of $U$, least significant first |
| 2026-11-30 | `R30-20261130-ecf4e1` | Lean Verified | Human Verified, Kit Contribution | Pulse columns ordered by an irrational rotation from an arc endpoint, or under a Farey condition, cannot be a Rule 30 column itself, and two run classes have temporal complexity above n + K | Start Rule 30 from a row with a leftmost black cell and read one column, at any site, the prize centre included |
| 2026-12-01 | `R30-20261201-0f8d8a` | Lean Verified | Human Verified, Kit Contribution | Period-2 and Period-4 Rigidity of Odd OR Right-Edge Orbits, Seed-Free 3/5 Quadratic Bounds, and Sub-Affine Half-Degree Vanishing Inside Quadratic Gate Clocks | We extend `Rule30OddEdgePeriods` (`Rule30ClosingLaw` / `Rule30GateClocks`) in core Lean 4.35.0 with zero external certificates across three structural laws:  1 |
| 2026-12-01 | `R30-20261201-1abffe` | Lean Verified | Human Verified | A marked black interruption in a white Rule 30 window | Consider a Rule 30 site with $p\ge1$ white dates from $a$, a black date $b=a+p$, and $q\ge0$ following whites |
| 2026-12-01 | `R30-20261201-3d4388` | Lean Verified | Human Verified | Clock and reach bounds for white Rule 30 windows | Let the Rule 30 initial row have a leftmost black cell at $\ell$, and let a white window of length $L$ start at age $a$ at site $i$ |
| 2026-12-02 | `R30-20261202-212e64` | Lean Verified | Human Verified, Kit Contribution | Sideways Rule 30 Attractors: 3^L One-Step Contraction, Vacuum Identity Isolation, Period-2 Erasure, and Period-3/4 Return Laws | We introduce `Rule30SidewaysAttractors` in core Lean 4.35.0, analyzing the leftward sideways Rule 30 operator `sideNext A B t = xor (B (t + 1)) (B t \|\| A t)` through the duality  |
| 2026-12-02 | `R30-20261202-a16d2a` | Lean Verified | Human Verified, Kit Contribution | A Rule 30 centre period is bounded by its number of black phases, and an eastern white run in its tail falls short of it by a growing margin | Suppose the centre column of single-seed Rule 30 repeats with period P from some onset T |
| 2026-12-02 | `R30-20261202-907516` | Lean Verified | Human Verified, Kit Contribution | Multi-Strain Error Healing vs. Logic Collapse in Rule 30: Speed-2/9 Crystal Invasion, 9R-6 Extinction, and Second-Gate Trap | We introduce `Rule30MultiStrainHealing` in core Lean 4.35.0, characterizing when multi-strain error perturbations self-heal globally versus collapse permanently in Rule 30:  1 |
| 2026-12-04 | `R30-20261204-2d9ea1` | Lean Verified | Human Verified, Kit Contribution | Exact sharp capacity of the one-column Rule 30 eastern observation channel | We determine the exact exponential growth rate of the one-column eastern masked-observation language for Rule 30 across all finite center words |
| 2026-12-04 | `R30-20261204-4bf472` | Lean Verified | Human Verified, Kit Contribution | Cobham 2-Kernel Equivalence, Cartier-Frobenius Power Series Reciprocity, Arbitrary-Period Automaticity, and Infinite 2-Kernel Borders for Rule 30 | We introduce `Rule30TwoKernelCartier` in core Lean 4.35.0 (with zero external dependencies and zero kernel tables), formalizing Cartier operators, `F_2[[X]]` Frobenius reciprocity, |
| 2026-12-05 | `R30-20261205-83505b` | Lean Verified | Kit Contribution | Relational Distinction Horizons, Chiral Medium Refraction, and Strained Retrodictive Minimal-Path Jumps in Rule 30 | We formalize `Rule30DistinctionHorizons` in core Lean 4.35.0 (zero external dependencies, purely universally quantified theorems with zero finite `decide` checks), establishing fiv |
| 2026-12-07 | `R30-20261207-1cbb58` | Lean Verified | Human Verified, Kit Contribution | Mahler finite-difference degree dynamics and global tower-exponential doubling ceiling in Rule 30 | We develop an unconditional mod-2 finite-difference (Mahler degree) theory for Rule 30 right-edge rays `ray x edge d t = evol x t (edge + t - d)` and prove a global tower-exponenti |
| 2026-12-08 | `R30-20261208-44ac87` | Lean Verified | Human Verified, Kit Contribution | Quadratic left-additive CA controls, Rule-60 Frobenius defect, and polarization algebra | We establish comparative barrier theorems and exact algebraic identities building directly on `Rule30Realization`, `Rule30RightEdgeDoublingParity`, and `Rule30MahlerDegreeDynamics` |
| 2026-12-10 | `R30-20261210-89a856` | Lean Verified | Human Verified, Kit Contribution | Moving-cap factorization, bit-extension doubling parity, and wall-agnostic cancellation in Rule 30 | For any time-dependent column-0 wall and any finitely supported eastern right half of Rule 30, encoded as a natural number $n$, we prove that the driven evolution shifted right by  |
| 2026-12-10 | `R30-20261210-cc27f1` | Lean Verified | Human Verified, Kit Contribution | The Rule 30 west-diagonal automaton group G_30: branching, a binomial portrait law, a two-thirds level cover, and kernel accumulation | We study the Rule 30 west-diagonal automaton group $G_{30}$, built on the kit's Rule 30 realization (`Rule30Realization.evol`) |
| 2026-12-12 | `R30-20261212-89895b` | Lean Verified | Human Verified, Kit Contribution | A power lower bound for black cells near the right edge of Rule 30 | For the single black seed in Rule 30, choose any starting age $A\ge0$ and integer $k\ge0$ |
| 2026-12-15 | `R30-20261215-ffb4cc` | Lean Verified | Human Verified, Kit Contribution | Repeat bounds by the earlier start and no standard episturmian tails in Rule 30 columns | For every Rule 30 configuration with a leftmost black cell `lo` and every column `a`, a repeat of length $M$ of the pair (column `a`, its OR with column `a+1`) from time $i$ at tim |
| 2026-12-15 | `R30-20261215-7e038d` | Lean Verified | Human Verified, Kit Contribution | Which elementary rules can Rule 30 emulate at larger block sizes? | For every $N>1$, if two distinct length-$N$ codewords intertwine one tick of an elementary rule $G$ with $N$ ticks of Rule 30 on every bi-infinite binary row, then $G$ is Rule 240, |
| 2026-12-15 | `R30-20261215-80e576` | Lean Verified | Human Verified, Kit Contribution | Rowland's Conjecture 1 for rule 30 and the integer points of the right edge's odometer | Read from its right edge, a finite row of rule 30 is a natural number $x$, and one step is $\Phi(x) = x \oplus (2x \lor 4x)$ (the kit's `TFunction`) |
| 2026-12-17 | `R30-20261217-076bb5` | Lean Verified | Human Verified, Kit Contribution | Söderman's first departure from the alternating third, in the zero-wall dynamics | A formalization of Jimmy Söderman's theorem on leaving the alternating 2-adic seed $1/3$ |
| 2026-12-17 | `R30-20261217-34ff5e` | Lean Verified | Human Verified, Kit Contribution | Söderman's dyadic clock on the actual zero-wall orbit after a departure | A formalization of Jimmy Söderman's clock lemmas |
| 2026-12-17 | `R30-20261217-7983e1` | Lean Verified | Human Verified, Kit Contribution | A Fibonacci budget bounds the Newton support of Rule 30 right rays | For every configuration $x$ and right boundary $M$, every Newton support index of the depth-$k$ right ray lies below a Fibonacci budget $\mathrm{budget}(k)$ (`Rule30Submission.supp |
| 2026-12-17 | `R30-20261217-b5f27d` | Lean Verified | Human Verified, Kit Contribution | Pair-window collisions deep inside the Rule 30 light cone | For every radius $r$, onset $T$ and margin $D$ there are a row $t\ge T$ and positions $a$ and $b=a-8$ with equal radius-$r$ windows of the pair field and different next pair bits,  |
| 2026-12-17 | `R30-20261217-38a161` | Lean Verified | Human Verified, Kit Contribution | Exponential branching in the 18-column gate-trap relaxation of Rule 30 | In the alternating-center 18-column strip with free column 19, one access path from the empty driven half-line entry window reaches a window that supports two distinct 28-step retu |
| 2026-12-17 | `R30-20261217-28e511` | Lean Verified | Human Verified, Kit Contribution | When can the western neighbor of a Rule 30 clock make its last error? | Suppose the center of the single black seed eventually repeats with any period $p>0$ |
| 2026-12-18 | `R30-20261218-53ddd5` | Lean Verified | Human Verified, Kit Contribution | Western word budgets, uniform seed escape and a dyadic rank form of Problem 1 | Three partial results from the six modules of kit pull request #725 |
| 2026-12-18 | `R30-20261218-fabba7` | Lean Verified | Human Verified, Kit Contribution | Reading a hidden right prefix of Rule 30 by parity | For every nonempty finite seed of Rule 30, hide the first $m$ bits counting inward from the moving right tip |
| 2026-12-19 | `R30-20261219-db3601` | Lean Verified | Human Verified, Kit Contribution | Diagonal reversals, one-bit recovery and skippable readings in Rule 30 | Suppose the single-seed Rule 30 centre eventually repeats |
| 2026-12-20 | `R30-20261220-b4f38e` | Lean Verified | Human Verified, Kit Contribution | One missing diagonal reading can hide infinitely many initial differences in Rule 30 | For every binary sequence $y$ and every integer $r\ge0$, two full Rule 30 histories agree with $y(t)$ at $-t$ and differ at $1-t$ exactly when $t=1$ |
| 2026-12-21 | `R30-20261221-1baa01` | Lean Verified | Human Verified, Kit Contribution | Three cells beside the centre detect the exact transition into any Rule 30 period | For any initial row of Rule 30, three sites beside the centre (−2, −1 and +1) report the parity of two centre colours, one or two ticks apart (`read`) |
| 2026-12-21 | `R30-20261221-162bde` | Lean Verified | Human Verified, Kit Contribution | The shortest black prefix for forcing any centred patch in Rule 30 | For every radius j we determine the least number K of black centre readings after which every target on sites −j through j can be forced by a suitable choice of the next 2j+1 readi |
| 2026-12-22 | `R30-20261222-2b93fb` | Lean Verified | Human Verified, Kit Contribution | Which eastern continuations let a Rule 30 column settle? | Fix a bi-infinite Rule 30 row through a cut |
| 2026-12-24 | `R30-20261224-280c15` | Lean Verified | Human Verified | An exact two-column and ternary-observer characterisation of an eventual period-three Rule 30 centre | For the genuine Rule 30 singleton on the infinite white line, an eventual aligned centre clock of type 001 or 011 exists if and only if there is an aligned tail of the explicit ord |

### P1: Period 3 & 4 / Ether / Rings / Moving Walls (71)

| Date | ID | Status | Tags | Title | Summary |
|---|---|---|---|---|---|
| 2026-11-05 | `R30-20261105-ac2baa` | Lean Verified | Human Verified, Kit Contribution | Deep Left-Column Closed Forms (-1 through -7), Free-Phase Aperiodicity, and Cofinal 3-Tick Black Runs at Column -6 in Rule30PeriodFourSkeleton | We extend `Rule30PeriodFourSkeleton` (Prize Problem 1) in core Lean 4.35.0 with three theorem families on the remaining period-4 obstruction `C3 w0011`:  1 |
| 2026-11-05 | `R30-20261105-18062e` | Lean Verified | Human Verified, Kit Contribution | Free-Phase Aperiodicity for C3s001 and C3w w011, Closed-Form Left Columns (-1..-6), and Column -6 Phase-1 Return in Rule30EtherThreeSkeleton | We extend `Rule30EtherThreeSkeleton` (Prize Problem 1, least period 3) in core Lean 4.35.0 with two theorem families on the open period-3 left-half hypotheses `C3s001` and `C3w w01 |
| 2026-11-05 | `R30-20261105-8becc6` | Lean Verified | Human Verified | Complete Left-Column Cascade (-1..-6), All-Phase Spatial-Temporal Return Under w0001, and P <= 7 Exclusion in Rule30PeriodFourSkeleton | We extend `Rule30PeriodFourSkeleton` (Prize Problem 1) in core Lean 4.35.0 by completing the deep left-column theory (`-1` through `-6`) for the third period-4 necklace `w0001 = [f |
| 2026-11-05 | `R30-20261105-bd78e5` | Lean Verified | Human Verified, Kit Contribution | Complete Left-Column Cascade (-1..-6), All-Phase Spatial-Temporal Return Under w0001, and P <= 7 Exclusion in Rule30PeriodFourSkeleton | We extend `Rule30PeriodFourSkeleton` (Prize Problem 1) in core Lean 4.35.0 by completing the deep left-column theory (`-1` through `-6`) for the third period-4 necklace `w0001 = [f |
| 2026-11-05 | `R30-20261105-7fe916` | Lean Verified | Human Verified | Multi-Tick Error-Edge Trajectory Laws After Jumps of 2 through 7 in Rule30ErrorEdge | We extend `Rule30ErrorEdge` (Prize Problem 1) in core Lean 4.35.0 by proving six multi-tick trajectory laws for the error edge after jumps of 2 through 7:  1 |
| 2026-11-06 | `R30-20261106-0a13ed` | Lean Verified | Human Verified, Kit Contribution | Exhaustive Classification of 4-Anti-Periodic Columns into Two Necklaces (w00001111Col, w00101101Col) and Period-8 Coupled Discharge in Rule30Coupled | We extend `Rule30Coupled` (Prize Problem 1) in core Lean 4.35.0 by classifying all 16 4-anti-periodic columns (`forall t, omega (t + 4) = !omega t`) into two cyclic shift necklaces |
| 2026-11-06 | `R30-20261106-6f2266` | Lean Verified | Human Verified, Kit Contribution | Exact L-Step XOR Divided-Difference Law and Period/Anti-Period Dichotomy Under Periodic Nearer and Anti-Periodic Parent Diagonals in Rule30LeftCoincidence | We extend `Rule30LeftCoincidence` (Prize Problem 1) in core Lean 4.35.0 by proving the exact `L`-step XOR divided-difference law when the nearer child `b` (`D (j + 1)`) is `L`-peri |
| 2026-11-06 | `R30-20261106-cee9e7` | Lean Verified | Human Verified, Kit Contribution | Universal 01-to-011 Twin Partner Collapse, Permanent Even-Step Edge Divergence, and Even-Germ Invariance in Rule30CoupledGerms | We extend `Rule30CoupledGerms` (Prize Problem 1) in core Lean 4.35.0 by proving the universal `01 <-> 011` right-edge twin partner collapse (`twinPartner`), permanent even-step mov |
| 2026-11-07 | `R30-20261107-883213` | Lean Verified | Human Verified, Kit Contribution | Second All-Black Shield Diagonal D 9, 2-Anti-Periodicity and Density 1/2 of Diagonal D 10, Five-to-Nine-Column Inward Non-Periodicity, and Unified P1-P2-P3 Dyadic Closure | We prove 13 theorems in core Lean 4.35.0 across Prize Problems 1, 2, and 3 establishing the second all-black left-space shield diagonal `D 9`, the 2-anti-periodicity and asymptotic |
| 2026-11-07 | `R30-20261107-c2959b` | Lean Verified | Human Verified, Kit Contribution | Exact Complementation D 23 t = !D 3 t, Universal Left-Column Flips at Lags 9, 10, 17, 18, and 20, and 23-to-30-Column Inward Non-Periodicity for Periods 9, 10, 17, 18, 19, 20, 23, 24, 27, and 28 | We prove 16 unconditional theorems in core Lean 4.35.0 establishing exact complementation between the 1-anti-periodic diagonals `D 23` and `D 3`, five universal left-column complem |
| 2026-11-07 | `R30-20261107-5ce62e` | Lean Verified | Human Verified, Kit Contribution | All-Period Unconditional 39-Column Inward Non-Periodicity and 40-to-42-Column Three-Period Block Exclusions Through D 45 | We prove 16 unconditional theorems in core Lean 4.35.0 extending the 3-bit oscillator arrival table through `col_at_45` (`D 42 . |
| 2026-11-10 | `R30-20261110-5795f4` | Lean Verified | Human Verified, Kit Contribution | The Twelve-Column Closed-Form Hierarchy of Spacing Renormalization, the Depth-12 Three-Gap Detector, and the Exact Theta Renormalization Bridge | We prove in core Lean 4.35.0 the complete 12-column closed-form algebraic hierarchy of `Rule30SpacingRenormalization.pair G k r` (`k = 2..12`), the exact 3-gap detector law at dept |
| 2026-11-10 | `R30-20261110-2eb8e7` | Lean Verified | Kit Contribution | AbsorptionT t001 Is False: a Period-15 Trap for 001, after lhallee/rule30-open | In core Lean 4.35.0, with the kit's own definitions, we prove that the kit's AbsorptionT t001 is false |
| 2026-11-10 | `R30-20261110-5f4dd3` | Lean Verified | Human Verified, Kit Contribution | A Binary Radius-Two Left-Permutive Rule Whose Column Alternates Exactly from a Finite Seed | In core Lean 4.35.0 we exhibit binary, homogeneous, left-permutive cellular automata of radius two in which a column alternates exactly from a finite seed |
| 2026-11-10 | `R30-20261110-f49f6a` | Lean Verified | Human Verified, Kit Contribution | Two-Adic Projective Commutation of Backward Operators, Iterated B_shiftIter Clone-Ray Recovery, and Period-3m NOR-Wave Phase Synchronization | We prove in core Lean 4.35.0 on `Rule30ZeroBoundaryStripePrimitiveRoots` the 2-adic projective commutation laws for `bstep1`, `bstep0`, `B_shift`, and `B_shiftIter`, the exact `2*j |
| 2026-11-10 | `R30-20261110-b569eb` | Lean Verified | Human Verified, Kit Contribution | Exact Cycle-Length Trichotomy for the Zero-Wall Preimage Transducer, All-Length Two-Thirds Disagreement Mass Bounds, and the One-Third Run-Weight Dichotomy | We prove in core Lean 4.35.0 on `Rule30PeriodTwoMass` the exact cycle-length 1, 2, or 3 trichotomy and 5-cycle exclusion for the 40 composite maps `S40` of the zero-wall preimage t |
| 2026-11-10 | `R30-20261110-61f679` | Lean Verified | Human Verified, Kit Contribution | Free Ternary Codes of Rule 30 Travelling Waves: Three Freely Joining Tiles at Moving Period 12, and Three at Moving Period 15 | In core Lean 4.35.0 we extend the kit's travelling-wave codes of rule 30 from two tiles to three, and from moving period 12 to moving period 15 |
| 2026-11-11 | `R30-20261111-d8d92e` | Lean Verified | Human Verified, Kit Contribution | N-Independent 9-Bit Edge Evolution, Period-32 Coset Cycle, Unified 9-Bit Formula for c7cut, and Bit-12 Flush Pinning at Time 55 | We extend `Rule30EtherCutEdge` in core Lean 4.35.0 with the exact `N`-independent 9-bit edge evolution formula for `evol (c7cut N) t`, its period-32 coset cycle under `Tm 9`, the u |
| 2026-11-11 | `R30-20261111-d28688` | Lean Verified | Human Verified, Kit Contribution | Exact Period-4 Top-Band Cycles C13 and C20, Equivariant 7-Bit Band Projection, and Depth-2 Bit Negation of Coalescing Twins | We extend `Rule30LateTwins` in core Lean 4.35.0 with the `R`-invariance of `C13`, the exact minimal period-4 laws of both top-band cycles `C13` and `C20`, the equivariant 7-bit pro |
| 2026-11-12 | `R30-20261112-08e81b` | Lean Verified | Kit Contribution | Quantifier-Free Intact Background Half-Planes, Affine Mismatch Strips, and Multi-Period Displacement Laws for Moving Walls on Ring57 and Ring63 | We extend `Rule30MovingWall` in core Lean 4.35.0 with quantifier-free intact background half-planes, explicit affine mismatch strips, and multi-period displacement and relative-sep |
| 2026-11-12 | `R30-20261112-ca0178` | Lean Verified | Human Verified, Kit Contribution | Periodicity of etherZ, B3 Anchor Trichotomy, and Uniform 28-Alignment Pinning Zone on Rule30EtherEdgeZero | We extend `Rule30EtherEdgeZero` in core Lean 4.35.0 with spatial period-7 and temporal period-4 invariance of `etherZ`, the `+-12` proximity bound and 3-way modulo-7 trichotomy for |
| 2026-11-12 | `R30-20261112-4f960e` | Lean Verified | Human Verified, Kit Contribution | All-Time Left-Half Ether Invariants, Right Light-Cone Bounds, and Coupled Period-4 Witnesses on Rule30EtherWallWitness | We extend `Rule30EtherWallWitness` in core Lean 4.35.0 with spatial period-7 and temporal period-4 invariance of `etherL` and `L .. |
| 2026-11-12 | `R30-20261112-faa565` | Lean Verified | Human Verified, Kit Contribution | Universal Exact-Tick Breakdown at Lw k and Quasi-Linear Periodicity Laws for Lw and Rw on Rule30EtherEpisode | We extend `Rule30EtherEpisode` in core Lean 4.35.0 with the universal exact-tick breakdown of both the infinite witness `wit` and the finite witness `witCut k` at tick `t = Lw k` f |
| 2026-11-12 | `R30-20261112-6984e8` | Lean Verified | Human Verified, Kit Contribution | Bidirectional Word Rotation, Sharpened P >= 75 One-Black Exclusions, Backward Vacuum Certificates, and Three-Suffix Families Across Four Rule30 Modules | We combine extensions to four modules (`Rule30WordRotation`, `Rule30SixTailSharpened`, `Rule30BackwardVacuum`, and `Rule30SuffixFamilies`) in core Lean 4.35.0 into a single unified |
| 2026-11-13 | `R30-20261113-4707a9` | Lean Verified | Human Verified, Kit Contribution | Rightmost-Edge Uniqueness and 0^r 11 Exclusions on Rule30FiniteWhiteRuns, A3 Multi-Period Envelopes on Rule30WhitePad10111, and Bounded-Horizon Column Injectivity on Rule30ColumnSeparation | We combine extensions to `Rule30FiniteWhiteRuns`, `Rule30WhitePad10111`, and `Rule30ColumnSeparation` in core Lean 4.35.0 into a single unified submission and pull request:  1 |
| 2026-11-13 | `R30-20261113-fe269f` | Lean Verified | Human Verified, Kit Contribution | Word-Form 0^r 11 and 11 0^r Exclusions, All-Column Trace Merge, Depth-Two Non-Positive Rigidity, and Packed Reconstruction Semigroup Laws Across Four Rule30 Modules | We combine extensions to four modules (`Rule30WhiteRunEight`, `Rule30TraceMerge`, `Rule30TraceAmbiguity`, and `Rule30PackedReconstruction`) in core Lean 4.35.0 into a single unifie |
| 2026-11-13 | `R30-20261113-8ef4c4` | Lean Verified | Human Verified, Kit Contribution | Two-Sided Logarithmic Color-Count Bounds on Rule30CenterRuns, Front/REdge Uniqueness on Rule30EtherThreeErosion, and FinSupp Ether Departure on Rule30WhiteTailErosion | We combine extensions to `Rule30CenterRuns`, `Rule30EtherThreeErosion`, and `Rule30WhiteTailErosion` in core Lean 4.35.0 into a single unified submission and pull request:  1 |
| 2026-11-13 | `R30-20261113-f17236` | Lean Verified | Human Verified, Kit Contribution | Reset-Free Core Period-15 Cycles, Mod-3 Run-Coloring Uniqueness, Multi-Period Spatial Tails, Reads Concatenation Equivalence, and Bitmask Subset Characterizations Across Five Rule30 Modules | We combine extensions to five modules (`Rule30ResetFreeCore`, `Rule30ResetFreeRuns`, `Rule30ResetFreeBoundary`, `Rule30RankedWords`, and `Rule30LongWhiteSupport`) in core Lean 4.35 |
| 2026-11-13 | `R30-20261113-5a89e5` | Lean Verified | Human Verified, Kit Contribution | Three-Row Reset-Free Equivalence and pairAt Sharpness, Two-Gap Reset Mixtures, Envelope Const/Sub Equivalences, and Fast-Image Inclusions Across Four Rule30 Modules | We combine extensions to four modules (`Rule30ResetFreeThree`, `Rule30ResetMixtures`, `Rule30RunEnvelopes`, and `Rule30FastImage`) in core Lean 4.35.0 into a single unified submiss |
| 2026-11-13 | `R30-20261113-c2d352` | Lean Verified | Human Verified, Kit Contribution | Quadratic Wedge-Parity Target Invariance and Boundary Flip on Rule30WedgeParity, Top-Coefficient Gamma-Invariance and Rule 30/180 Separation on Rule30TopCoefficient, and Noncommutative Inversion Laws  | We combine extensions to `Rule30WedgeParity`, `Rule30TopCoefficient`, and `Rule30GroupCocycle` in core Lean 4.35.0 into a single unified submission and pull request:  1 |
| 2026-11-13 | `R30-20261113-8ba302` | Lean Verified | Human Verified, Kit Contribution | Unified Five-Tail Vacuum-Core Exclusions, Six-Tail Backward and Endpoint Tube Exclusions, and Heavy111 Strip-Certificate Laws Across Four Rule30Certificates Modules | We combine extensions to the four certificate modules (`Rule30Certificates/FiveTailTube`, `Rule30Certificates/SixTailBackward`, `Rule30Certificates/SixTailEndpoints`, and `Rule30Ce |
| 2026-11-23 | `R30-20261123-18585c` | Lean Verified | Human Verified | Two-run words 1^b 0^q in every column of rule 30 with a leftmost black cell: b = 4, q ≥ 7; b = 8, q ≥ 16; q = 16, b ≥ 5 | Let $x$ be a rule 30 configuration with a leftmost black cell, for example any nonzero finite configuration or the single seed |
| 2026-11-23 | `R30-20261123-9c655c` | Lean Verified | Human Verified | Two-run words 1^b 0^q in every column of rule 30 with a leftmost black cell: b = 6, q ≥ 14 and b = 7, q ≥ 12 | Let $x$ be a rule 30 configuration with a leftmost black cell, for example any nonzero finite configuration or the single seed |
| 2026-11-23 | `R30-20261123-2b846f` | Lean Verified | Human Verified | Two-run words 1^b 0^q in every column of rule 30 with a leftmost black cell: b = 3, every q ≥ 15 | Let $x$ be a rule 30 configuration with a leftmost black cell, for example any nonzero finite configuration or the single seed |
| 2026-11-25 | `R30-20261125-70fb8c` | Lean Verified | Human Verified, Kit Contribution | Horizontal word diversity and eventual periodicity in Rule 30 | This partial result for Prize Problem 1 concerns $H(w)$, the number of distinct words seen at sites $0,-1,\ldots,-w$ over all ages of the single-black-cell Rule 30 orbit |
| 2026-11-29 | `R30-20261129-27e27b` | Lean Verified | Human Verified, Kit Contribution | First-Difference Transport on the 0001-Driven Ether of Rule 30, and a 7/32 Approach Limit | Problem 1, partial result |
| 2026-11-29 | `R30-20261129-9dff17` | Lean Verified | Human Verified, Kit Contribution | Five columns suffice for all four temporal pairs in Rule 30 | In any five consecutive Rule 30 columns, one fixed column reads all four two-bit words arbitrarily late unless two adjacent columns among the western four eventually repeat togethe |
| 2026-11-30 | `R30-20261130-bdec7e` | Lean Verified | Human Verified, Kit Contribution | The words on the right diagonals of rule 30, exactly, through length nine | Read a configuration $x$ of rule 30 along a right diagonal, $d_p(t) = x_t(p + t)$, the direction in which the rule carries information at full speed |
| 2026-12-01 | `R30-20261201-a2371f` | Lean Verified | Human Verified, Kit Contribution | Black Runs of Length at Least 16 Before Short Tails, and Stratified Strip Certificates, for Rule 30 | Problem 1, partial result |
| 2026-12-02 | `R30-20261202-909055` | Lean Verified | Human Verified, Kit Contribution | Complete Non-Monotone Classification of First-Bit Forgetting Across All 01^(P-1) Drivers, Sharp Thresholds, and Shift-Iterated Prefix Forgetting | We extend `Rule30FirstBitForgetting` to the complete infinite family of period-`P` drivers `driverP P t := t % P != 0` (`01^(P - 1)`, `P >= 2`) in core Lean 4.35.0, establishing a  |
| 2026-12-02 | `R30-20261202-a746b2` | Lean Verified | Human Verified, Kit Contribution | Two named rows certify a centred window from any distant eastern white run in every Rule 30 history, and the eastern criterion localizes at any one site | onebluecloud proved (R30-20261130-2a093b) that in single-seed Rule 30 a white run of L ticks at column j ≥ 0 forces n + 1 centre words of length n when L > j + n for odd j, or L ≥  |
| 2026-12-03 | `R30-20261203-85e708` | Lean Verified | Human Verified, Kit Contribution | Cyclic Period-Repetition Soundness and Five Sharpened Stratified Padded-Word Exclusions for Rule 30 | For every $d \ge 1$ and nonempty word $w$, any column of a Rule 30 evolution that eventually repeats $w$ also eventually repeats the $d$-fold repetition $w^d$ (`Rule30Submission.ev |
| 2026-12-04 | `R30-20261204-2e0397` | Lean Verified | Human Verified, Kit Contribution | Morse-Hedlund Subword Complexity, Right-Special Branching, Cobham O(L) Automatic Bounds, and Westward Factor Products for Rule 30 | We introduce `Rule30MorseHedlund` in core Lean 4.35.0 (with zero external dependencies and zero kernel tables), proving the Morse-Hedlund theorem (`1938`), Cassaigne's right-specia |
| 2026-12-05 | `R30-20261205-010908` | Lean Verified | Kit Contribution | Sub-Luminal Rational-Slope Worldlines, Masked East-Slope Transfer, and the Velocity Trichotomy in Rule 30 | We formalize `Rule30SubluminalBorders` in core Lean 4.35.0 (zero external dependencies, purely universally quantified theorems with zero finite `decide` checks), classifying discre |
| 2026-12-06 | `R30-20261206-3bd85a` | Lean Verified | Human Verified | The first disagreement between the Rule 30 center and an odd ring | For every odd circumference w, start Rule 30 from one black cell on a ring and from one black cell on the infinite line |
| 2026-12-07 | `R30-20261207-a741f1` | Lean Verified | Human Verified, Kit Contribution | Heterogeneous Linear-Gap Shield Mixtures in Rule 30: Arbitrary-Block Light-Cone Sealing, Two-Black Ignition Entry, and Multi-Segment Period Transfer | We formalize `Rule30LinearShieldMixtures` in core Lean 4.35.0 (standard axioms only, built over `Rule30Prize`, `Rule30BlackRuns`, and `Rule30BlackRunBlocks`), establishing purely l |
| 2026-12-07 | `R30-20261207-ca0082` | Lean Verified | Kit Contribution | Rule 30 cannot be coarse-grained: no block projection of any size evolves by a rule of its own | Can rule 30 be described on a coarser scale by a simpler exact rule? Israeli and Goldenfeld (Phys |
| 2026-12-07 | `R30-20261207-14ee69` | Lean Verified | - | Rule 30 emulates the shift: a hypothesis of Hudcova and Mikolov fails at block size 48 | Does rule 30 contain, in some encoding, the behaviour of a simpler rule? Hudcová and Mikolov (Computational hierarchy of elementary cellular automata, ALIFE 2021, arXiv:2108.00415) |
| 2026-12-08 | `R30-20261208-5aedab` | Lean Verified | Human Verified, Kit Contribution | Factor complexity of column -1 next to an eventually constant wall in Rule 30 | We establish unbounded additive factor excess (factorCount (head c s) n - n -> infinity) and non-Sturmianity for column -1 (the head) of the driven left half Rule30DrivenLeft.L c s |
| 2026-12-08 | `R30-20261208-983ac1` | Lean Verified | Human Verified, Kit Contribution | How far one flipped cell must travel to explain the information in two Rule 30 columns | On a two-sided row of independent fair bits, observe two neighbouring Rule 30 columns from time zero through time L |
| 2026-12-09 | `R30-20261209-2b0d63` | Lean Verified | Human Verified, Kit Contribution | Quantitative Masked Jen: doubling windows and logarithmic defect bounds with explicit lag scopes in Rule 30 | We make the Masked Jen obstruction (`Rule30MaskedJen`, `Rule30FiniteMaskedJen`) quantitative: doubling windows and logarithmic lower bounds on defect counts, each in one of three l |
| 2026-12-09 | `R30-20261209-abc95d` | Lean Verified | Human Verified, Kit Contribution | Stratified semigroup ladders and lowered padded-word thresholds in Rule 30: six-bit core maximum 22 | We introduce two reusable stratified `(R_r, Z_r)` semigroup ladder soundness engines for padded words `0^q ++ u` (`q >= q0`): `bitmaskLadder_sound` for dense bitmasks and `mlLadder |
| 2026-12-11 | `R30-20261211-79dbb4` | Lean Verified | Human Verified, Kit Contribution | The rule 30 pattern is not automatic in any base that is not a power of two | The pattern that rule 30 grows from one black cell, read in light-cone coordinates (time $t$, depth $j$ from the right edge), is not $b$-automatic for any base $b \ge 2$ that is no |
| 2026-12-12 | `R30-20261212-414851` | Lean Verified | Human Verified, Kit Contribution | Rule 30 on Boolean functions: the seed abcd1e1 is not complete | Castronuovo, Dennunzio and Margara (arXiv:2610.34096) run rule 30 on cells that hold Boolean functions of a seed's variables |
| 2026-12-16 | `R30-20261216-00a647` | Lean Verified | Human Verified, Kit Contribution | Rule 30 in base −2 is tripling corrected at isolated white cells | We give a partial result for Problem 1 |
| 2026-12-16 | `R30-20261216-361e99` | Lean Verified | Human Verified, Kit Contribution | At most 14^⌈T/8⌉ centre words of rule 30 beside every fixed left half | For every configuration $y$ of rule 30 and every $T$, the configurations $x$ that agree with $y$ on the cells $p \le 0$ have at most $14^{\lceil T/8 \rceil}$ distinct centre words  |
| 2026-12-17 | `R30-20261217-f354e5` | Lean Verified | Human Verified, Kit Contribution | Exact All-N Far-East Boolean Influence (2N-1)2^-N and SFT/Collatz-Wielandt Center-Word Capacity (<= 0.44552 bits/tick) for Rule 30 | We prove two unconditional theorems on arbitrary bi-infinite Rule 30 spacetimes: an exact all-horizon closed-form Boolean influence law for the third-from-right input site, and an  |
| 2026-12-18 | `R30-20261218-c019a9` | Lean Verified | Human Verified, Kit Contribution | Three Reset-Free Rows Fix the Tail, and Two White Rays on Left Diagonals, in Rule 30 | We prove two results about arbitrary bi-infinite Rule 30 configurations, with no periodicity, finite-support or single-seed assumption |
| 2026-12-18 | `R30-20261218-557493` | Lean Verified | Human Verified, Kit Contribution | Exact Base -2 Sign Classification and Eventual Super-Tripling for Rule 30 | Reading a Rule 30 row from its right edge in base -2 turns one step into tripling corrected at horizontal 101 triples: X(t+1) = 3 X(t) - 2 B(t) (Rule30NegabinaryTripling) |
| 2026-12-18 | `R30-20261218-6db459` | Lean Verified | Human Verified, Kit Contribution | The Rule 90 growth exponent at the moving right edge of Rule 30 | This partial result for Problem 1 counts black cells at the moving right edge of the Rule 30 singleton |
| 2026-12-18 | `R30-20261218-0c6701` | Lean Verified | Human Verified, Kit Contribution | Linear factor growth for adjacent columns and mirror comparisons in Rule 30 | This partial result for Problem 1 gives at least $\lfloor 8n/7\rfloor$ distinct length-$n$ words of the Rule 30 singleton pair at sites $-1,0$, with starts from zero through $\lflo |
| 2026-12-18 | `R30-20261218-8d66be` | Lean Verified | Human Verified, Kit Contribution | Recovering nine Rule 30 columns from four mirror comparisons | Partial result for Problem 1 |
| 2026-12-19 | `R30-20261219-cf9b07` | Lean Verified | Human Verified, Kit Contribution | Exact Far-East Boolean Influences on the Rule 30 Center at Offsets Three and Four | For a row $x$ on $[-N, N]$, white outside, let $\mathrm{infCount}(k, N)$ count the $2^{2N+1}$ rows for which flipping the cell at $N - k$ changes the Rule 30 center cell at time $N |
| 2026-12-19 | `R30-20261219-ba6042` | Lean Verified | Human Verified, Kit Contribution | Recovering the past center of Rule 30 from part of the eastern row on arithmetic progressions | For single-seed Rule 30, fix any number $k$ of previous center readings to recover and any number $L$ of outermost cells to omit |
| 2026-12-19 | `R30-20261219-9a37fe` | Lean Verified | Human Verified, Kit Contribution | Sparse Rule 30 periods and the one phase where the west can change | Suppose a column of Rule 30 repeats with period p from time T, starting from any row with a leftmost black cell |
| 2026-12-19 | `R30-20261219-b57491` | Lean Verified | Human Verified, Kit Contribution | At most two sevenths of dates lose both short inverse resets on Rule 30 tails | For the singleton Rule 30 diagram, take a 2-adic age and read the right diagonals inwards |
| 2026-12-20 | `R30-20261220-e076aa` | Lean Verified | Human Verified, Kit Contribution | Center-split negabinary tripling, spatial-moment congruences, 20/11 defect domination, and 3-adic splicing for Rule 30 | We extend `Rule30NegabinaryTripling` and `Rule30NegabinarySignDomination` with four structural results on the base -2 tripling law for finite Rule 30 rows |
| 2026-12-20 | `R30-20261220-51a01a` | Lean Verified | Human Verified, Kit Contribution | Mahler degree rigidity, single-residue Rowland equivalence, window-algebra barrier, and odd-power 2-adic orbit closure for Rule 30 | We study the Mahler/Newton degree of periodic Boolean indicators and the 2-adic orbit closure of Rule 30's single-seed right-edge rows (Rowland's Conjecture 1) |
| 2026-12-20 | `R30-20261220-8a508d` | Lean Verified | Human Verified, Kit Contribution | Six dates are necessary and sufficient to recover two hidden Rule 30 cells from their endpoints | Take any two Rule 30 histories, with independent places and starting dates |
| 2026-12-22 | `R30-20261222-ce63a9` | Lean Verified | Human Verified, Kit Contribution | Quiet stretches and compulsory disturbances beside a repeating 0111 in Rule 30 | For the Rule 30 single seed, suppose the centre is white exactly at dates T+4k from a through 2a−87444, with a at least T and 176800 |
| 2026-12-23 | `R30-20261223-102a0b` | Lean Verified | Human Verified, Kit Contribution | Exact returns at a Rule 30 black wall | Drive a right-infinite Rule 30 row by a constant black input |

### P1: Q01 / Zero-Boundary / White-Wall / Carry (190)

| Date | ID | Status | Tags | Title | Summary |
|---|---|---|---|---|---|
| 2026-11-05 | `R30-20261105-1cfa4c` | Lean Verified | Human Verified, Kit Contribution | Phase-3 Complementary Coupled Ether Witness, Orbit Distinctness, and All-Phase Infinite Support in Rule30PeriodTwoCoupled | We extend `Rule30PeriodTwoCoupled` (Prize Problem 1) in core Lean 4.35.0 with two structural results on the coupled period-2 question `CQ01` and the 7x4 ether:  1 |
| 2026-11-05 | `R30-20261105-c13fb2` | Lean Verified | Human Verified, Kit Contribution | Complete Low-Period Exclusion (P <= 5) Under Problem 2 and C3 w0011 and Deep Left-Column Collapse Under w0111 in Rule30PeriodFourSkeleton | We extend `Rule30PeriodFourSkeleton` (Prize Problem 1) in core Lean 4.35.0 with complete low-period exclusions through `P <= 5` under `Problem2` and `C3 w0011`, together with cofin |
| 2026-11-05 | `R30-20261105-5e2517` | Lean Verified | Human Verified | Algebraic Inversion of Coupled, Universal Aperiodicity of Both Driven Neighbors, and Even-Period (2m >= 4) Reduction Under Problem 2 and CQ01 in Rule30Coupled | We extend `Rule30Coupled` (Prize Problem 1) in core Lean 4.35.0 with algebraic inversion of `Coupled`, universal aperiodicity of both driven neighbors `L omega s  |
| 2026-11-05 | `R30-20261105-3bda85` | Lean Verified | Human Verified, Kit Contribution | Algebraic Inversion of Coupled, Universal Aperiodicity of Both Driven Neighbors, and Even-Period (2m >= 4) Reduction Under Problem 2 and CQ01 in Rule30Coupled | We extend `Rule30Coupled` (Prize Problem 1) in core Lean 4.35.0 with algebraic inversion of `Coupled`, universal aperiodicity of both driven neighbors `L omega s  |
| 2026-11-05 | `R30-20261105-8b4261` | Lean Verified | Human Verified, Kit Contribution | Complete Classification of Balanced 4-Periodic Columns and Even-Period (2m >= 6) Coupled Reduction Under Problem 2, CQ01, and CQ w0011Col in Rule30Coupled | We extend `Rule30Coupled` (Prize Problem 1) in core Lean 4.35.0 by classifying all canonical half-balanced 4-periodic columns (`m = 2`) and reducing `Problem1` under `Problem2` (op |
| 2026-11-05 | `R30-20261105-d75e27` | Lean Verified | Human Verified, Kit Contribution | Eliminating CQ01 and Odd Multiples of 2 via Stride-2 HalfDensity: Reduction of Problem 1 to Multiples of 4 (4k >= 8) in Rule30Coupled | We extend `Rule30Coupled` (Prize Problem 1) in core Lean 4.35.0 by combining the coupled reduction framework with stride-2 `HalfDensity` (`HalfDensity (subseq center 2 r)`, open) t |
| 2026-11-05 | `R30-20261105-74fc52` | Lean Verified | Human Verified, Kit Contribution | Column -7 Three-White-Wall Collapse, Column -8 Two-Block Mixing, and Column -9 Inter-Block Derivative Under w0001 in Rule30PeriodFourSkeleton | We extend `Rule30PeriodFourSkeleton` (Prize Problem 1) in core Lean 4.35.0 by pushing the left-column closed-form cascade for `w0001 = [false, false, false, true]` beyond the colum |
| 2026-11-05 | `R30-20261105-033af4` | Lean Verified | Human Verified, Kit Contribution | Arbitrary-Horizon Dyadic Coupled Reduction (2^(K+1) * q) and Elimination of Both CQ01 and CQ w0011Col at K = 2 (8q >= 8) in Rule30Coupled | We extend `Rule30Coupled` (Prize Problem 1) in core Lean 4.35.0 by unifying the coupled reduction with finite-horizon dyadic `HalfDensity` progressions (`1 <= a <= K`, open) for ar |
| 2026-11-05 | `R30-20261105-4c5cb4` | Lean Verified | Human Verified, Kit Contribution | Columns -10 Through -12 Tautology Cancellations, Block-Boundary Duplication, and no11 Left-Column Transfer Under w0001 in Rule30PeriodFourSkeleton | We extend `Rule30PeriodFourSkeleton` (Prize Problem 1) in core Lean 4.35.0 by proving exact closed forms, Boolean tautology cancellations, block-boundary duplication, and the `no11 |
| 2026-11-05 | `R30-20261105-c74573` | Lean Verified | Human Verified, Kit Contribution | Column -6 Phase-2 Cancellation, Column -7 Closed Form, and Column -8 Stride-2 Derivative and Phase-2 White Wall Restoration Under colPattern001s in Rule30EtherThreeSkeleton | We extend `Rule30EtherThreeSkeleton` (Prize Problem 1) in core Lean 4.35.0 by pushing the left-column closed-form cascade for the period-3 pattern `colPattern001s` (`s001 = [false, |
| 2026-11-05 | `R30-20261105-ef2406` | Lean Verified | Human Verified, Kit Contribution | Columns -13 and -14 Closed Forms, Elimination of u(m+1), and the no11 Conjunction Detector Under w0001 in Rule30PeriodFourSkeleton | We extend `Rule30PeriodFourSkeleton` (Prize Problem 1) in core Lean 4.35.0 by proving exact closed forms for columns `-13` and `-14` under `colPattern w0001` (`w0001 = [false, fals |
| 2026-11-06 | `R30-20261106-45f6e9` | Lean Verified | Kit Contribution | An Immortal Frontier Is a Finite Row: Q01, Mortality and All-Length Repeat Budgets Are One Statement | The kit proves that mortality of the auxiliary frontier implies Q01, and that a repeat budget at every length is mortality, and it records the converse as not known |
| 2026-11-06 | `R30-20261106-bdd993` | Lean Verified | Kit Contribution | Two of Every Three First Checks Are Balanced: An Exact Pair Law on Free Words | The rows of width at most 2n that keep column -1 of the zero-boundary left half black at every even tick below 2n correspond exactly to the free words of length n |
| 2026-11-08 | `R30-20261108-0c4472` | Lean Verified | Human Verified, Kit Contribution | From Tick 46 On, Every Row of Rule 30 Beside a Wall Has a Twin | In the zero-boundary left half of rule 30, read as natural numbers with one tick F and two ticks G = F∘F, Q01 says that every natural reaches an even value under G |
| 2026-11-08 | `R30-20261108-752db6` | Lean Verified | Kit Contribution | The Separator Is Q01 for Free Bits Without Two Adjacent Whites, and BWH Is a Death-Time Bound | In the zero-boundary left half of rule 30, Q01 says that no finitely supported start keeps the cell beside the wall black at every even tick |
| 2026-11-08 | `R30-20261108-c1d531` | Lean Verified | Human Verified, Kit Contribution | Locks of Period Five and Seven Beside the Alternating Column Give CQ01 for Every Right Half That Enters | For period two of rule 30 the kit's coupled question CQ01 asks that, for every finite right half R driven by the alternating center column, the sideways row Psi R has infinitely ma |
| 2026-11-08 | `R30-20261108-508c6c` | Lean Verified | - | All Y below 2^52 die; peels to 524288; Q01 iff open@131072 exit | Every natural $Y < 2^{52}$ reaches even under $\mathrm{Nat.size}\,Y + 4$ $G$-steps |
| 2026-11-08 | `R30-20261108-c255c2` | Lean Unverified | - | SizeGrowth of G; width 53; Q01 iff open@131072 exit | On odd $Y$, $\mathrm{Nat.size}(F Y)=\mathrm{Nat.size}\,Y+1$ and $\mathrm{Nat.size}(G Y)=\mathrm{Nat.size}\,Y+2$ (hence odd$\to$odd ascent) |
| 2026-11-08 | `R30-20261108-a0fd36` | Lean Verified | Human Verified | SizeGrowth of G: size+2 per odd step; size+4 bound implies Q01 | On every odd $Y$, $\mathrm{Nat.size}(F Y)=\mathrm{Nat.size}\,Y+1$ and $\mathrm{Nat.size}(G Y)=\mathrm{Nat.size}\,Y+2$, so odd$\to$odd orbits ascend |
| 2026-11-09 | `R30-20261109-62afca` | Lean Verified | Human Verified, Kit Contribution | Period 2 of Rule 30: every right half forces the left trace into a nine-pair gap language | If the center column of rule 30 were eventually 2-periodic, the kit puts it in normal form (`Rule30PeriodTwo.normalize`: black at $T+2k$, white at $T+2k+1$) and reduces period 2 to |
| 2026-11-09 | `R30-20261109-2c50a4` | Lean Verified | Human Verified, Kit Contribution | Period 2 of Rule 30: the Mean Ladder Law, and ladder bounds that would exclude period 2 | Beside an eventual period-2 center, the left half-row of rule 30 is a finite seed, a natural number $X$ (bit $i$ = cell $-1-i$), driven by the alternating center `p01` and subject  |
| 2026-11-09 | `R30-20261109-4dce4d` | Lean Verified | Human Verified, Kit Contribution | A Sharp Mass Conjecture for Period 2 of Rule 30 | If the center column of rule 30 were eventually $1,0,1,0,\dots$, the left half-row read at a late white time of column $-1$ would be a finite seed $Y$ (bit $i$ = depth $i+1$) evolv |
| 2026-11-09 | `R30-20261109-897fd1` | Lean Verified | Human Verified, Kit Contribution | The Gate Trap Forbids Five Gap Words, and Q01Gap Weakens to Q01GapWords | For period 2 of rule 30, the kit drives a right half R with the alternating center and reads u R, column 1 at odd times |
| 2026-11-09 | `R30-20261109-89b242` | Lean Verified | Human Verified, Kit Contribution | At Eighteen Columns the Gate Trap Forbids 3535353, and Q01GapWords Weakens to Q01GapCore | For period 2 of rule 30 the kit drives a right half R with the alternating center and reads u R, column 1 at odd times |
| 2026-11-10 | `R30-20261110-037fe3` | Lean Verified | Human Verified, Kit Contribution | Universal Five-Layer Coverage of the Gate Trap, Universal Spacing Renormalization, and Exact Equivalence of the Five-Word and Two-Word Gate-Trap Conjectures | We prove in core Lean 4.35.0 the universal 5-layer coverage of the 829-window alternating-driven gate trap, universal 5-step black-cell and spacing-renormalization laws for all tra |
| 2026-11-10 | `R30-20261110-e8cb67` | Lean Verified | Human Verified, Kit Contribution | Every universally autonomous finite-window observable of Rule 30 is constant | A partial result related to Rule 30 Prize Problem 1 |
| 2026-11-10 | `R30-20261110-a6ada9` | Lean Verified | Human Verified, Kit Contribution | The Free-Middle Theorem: Late Survival Does Not Restrict Additive Ranks of Rule 30's Zero-Boundary Left Half | In core Lean 4.35.0 we prove a strengthened ranking barrier for the zero-boundary left half of rule 30 |
| 2026-11-10 | `R30-20261110-7a4a0d` | Lean Verified | Human Verified, Kit Contribution | A Planted Survivor: Rule 30's Survival Table with One Row Added, by a Tree Automorphism of the Rows | In core Lean 4.35.0 we construct a different map with an immortal finite row whose survival counts match arbitrarily large finite portions of rule 30's zero-boundary survival table |
| 2026-11-10 | `R30-20261110-be85cf` | Lean Verified | Human Verified, Kit Contribution | Sideways Retrodiction of Internal Zero-Wall Columns, Exact Initial Seed-Bit Pinning, and Universal Low-Bit Seed Weight Invariants | We prove in core Lean 4.35.0 on `Rule30PeriodTwoWidth13` the closed-form sideways retrodiction laws for the internal zero-wall columns `x X j t = (iter F t X).testBit j` (`j = 1..5 |
| 2026-11-10 | `R30-20261110-80b1ea` | Lean Verified | Human Verified, Kit Contribution | The First Check of the Zero-Boundary Left Half: Its Weight Is n mod 2, Its Degree Is n or n - 1, and the Other Clock Phase Is Always Odd | In Lean 4.35.0 we prove two ANF coefficient laws and the exact degree of the first check of the zero-boundary left half of rule 30 |
| 2026-11-10 | `R30-20261110-41fdb3` | Lean Verified | Human Verified, Kit Contribution | The Survivors of a Linear Hybrid: Every Immortal Row of the Alternating 90/150 Rule with a White Wall | In core Lean 4.35.0 we answer, for a linear relative of rule 30, the question the kit asks of rule 30 as Q01 |
| 2026-11-10 | `R30-20261110-bdaa65` | Lean Verified | Human Verified, Kit Contribution | Period-Indexed Black-Phase Escape, Unconditional Period-One Escape, and the Exact Equivalence of Period-Two Escape with Q01 | We prove in core Lean 4.35.0 on `Rule30BlackPhaseEscape` the period-indexed decomposition `UBE <-> forall p > 0, UBEAt p`, unconditional period-1 black-phase escape `UBEAt 1`, the  |
| 2026-11-10 | `R30-20261110-144e6e` | Lean Verified | Human Verified, Kit Contribution | If a Finite Row Survives, Its Free Word Is Not Sturmian-Like: Zero-Wall Diagonals, Bounded Lag and Rising Factor Complexity | In core Lean 4.35.0 we prove what a counterexample to the kit question Q01 would have to look like |
| 2026-11-10 | `R30-20261110-b07808` | Lean Verified | Human Verified, Kit Contribution | The Cone Tip of the Zero-Boundary Left Half: A Second Derivative of the Column Equal to t - 1 mod 2 on Every Row | In core Lean 4.35.0 we compute a second derivative of the column of the zero-boundary left half of rule 30, exactly and for every tick |
| 2026-11-10 | `R30-20261110-c20b0a` | Lean Verified | Human Verified, Kit Contribution | The Wall Deadlines of Rules 90 and 150: The Kit's Period-Two Question Answered Exactly for Two Linear Relatives of Rule 30 | In core Lean 4.35.0 we answer, for rules 90 and 150, the question the kit asks of rule 30 as Q01, with the exact deadline |
| 2026-11-10 | `R30-20261110-a81c69` | Lean Verified | Human Verified, Kit Contribution | The Column-1 Words of Period Two from Two Ticks On: The Kit's Width-5 and Width-6 Constraints with an Explicit Onset, for Every History | In core Lean 4.35.0 we give the kit's period-two column-1 constraints at strip widths 5 and 6 an explicit onset, and we drop the single seed |
| 2026-11-10 | `R30-20261110-d6f07f` | Lean Verified | Human Verified, Kit Contribution | No Ranking Through a Recognizable Statistic: The Kit's Ranking Barriers for Period Two Extended to Finite-Monoid Images, and Two Rows That Defeat Every Width-Bounded Rank | In core Lean 4.35.0 we strengthen two of the kit's barriers for proofs that the center column of rule 30 is not eventually 2-periodic |
| 2026-11-10 | `R30-20261110-497a64` | Lean Verified | Human Verified, Kit Contribution | Unrestricted Tail Closing Fails on the Constrained Class of the Zero-Boundary Left Half: Three Eventually Periodic Rows of Rule 30 | In core Lean 4.35.0 we show that an unrestricted closing property fails on the kit's constrained class of the zero-boundary left half of rule 30: the rows whose depth 1 is black at |
| 2026-11-11 | `R30-20261111-0121a4` | Lean Verified | Human Verified, Kit Contribution | Every Linear Chart of the Constrained Zero-Boundary Starts Is the Free-Bit Chart | In core Lean 4.35.0 we prove that the kit's free-bit chart is the only way, up to an affine map, to read the constrained starts of the zero-boundary left half of rule 30 as an affi |
| 2026-11-11 | `R30-20261111-674ebe` | Lean Verified | Human Verified, Kit Contribution | Exact Full Degree, Universal Odd Weight, Walsh Modulo-4 Residue, Non-Balance, and Clock-Phase Dichotomy for the First Zero-Boundary Check | We extend `Rule30FirstCheckDegree` in core Lean 4.35.0 with the exact full algebraic degree `n`, universal odd cube weight, Walsh residue modulo 4, universal non-balance of the opp |
| 2026-11-11 | `R30-20261111-74a3a6` | Lean Verified | Human Verified, Kit Contribution | Exact Width-48 Support, Modulo-15 Clock Invariant, and Eternal Pointwise Avoidance of t001 for the Period-15 001-Trap Witness | We extend `Rule30EtherThreeNotAbsorption` in core Lean 4.35.0 with the exact spatial width `48` of the witness right half `xw`, the exact modulo-15 clock invariant (`trap001fifteen |
| 2026-11-11 | `R30-20261111-644a9f` | Lean Verified | Human Verified, Kit Contribution | Multi-Step Fixed-Point Invariance, Eternal Survival of the Planted Truncated Stripe, and Exact Survival-Table Indistinguishability Below 2L-1 | We extend `Rule30PlantedSurvivor` in core Lean 4.35.0 with multi-step fixed-point invariance of the empty row and the planted finite row `trunc (2 * L - 1)` under `Tn L`, the direc |
| 2026-11-11 | `R30-20261111-afef48` | Lean Verified | Human Verified, Kit Contribution | Shifted Width-Bounded and Unbounded Wall-Automaton Ranking Barriers, and One-Step Coalescence of the Sharp Width-11 Rows 1493 and 1507 | We extend `Rule30RecognizableBarrier` in core Lean 4.35.0 with the involutivity of `FinMonoid.op`, the natural-number wall recognizable ranking barrier, the generalized slack-2 shi |
| 2026-11-11 | `R30-20261111-f641ef` | Lean Verified | Human Verified, Kit Contribution | Boundary Collapse Under Linear Lower Bounds and Elimination of Arbitrary Integer-Bounded Additive Rankings on the Late Population | We extend `Rule30FreeMiddle` in core Lean 4.35.0 with monotonicity of `ToInfty` and `Late` in the cutoff margin `u`, the direct boundary-collapse theorem for every linearly bounded |
| 2026-11-11 | `R30-20261111-f8023c` | Lean Verified | Human Verified, Kit Contribution | Constructive Two-Branch Age-8 Inverse Classification, Sharpened Age-25/26 Late Twins, and Backward True-Edge Inheritance for Theta | We extend both `Rule30AgeEightInverse` and `Rule30AgeTwentyFourInverse` in core Lean 4.35.0 with the constructive two-branch 1-step inverse classification and outer synchronization |
| 2026-11-12 | `R30-20261112-12dcc6` | Lean Verified | Human Verified, Kit Contribution | Space-Time Shift Transfer and Arbitrary-Column Width-5 and Width-6 Period-2 Onset Constraints | We extend `Rule30PeriodTwoOnset` in core Lean 4.35.0 with space-time shift transfer (`shiftH H d a := fun s j => H (d + s) (a + j)`) and arbitrary-column width-5 and width-6 period |
| 2026-11-12 | `R30-20261112-bf2edf` | Lean Verified | Human Verified, Kit Contribution | Error-Edge Uniqueness, Wheel-Zero Immortality, and Multi-Tick Jump-Heal and Jump-Stall Dynamics | We extend `Rule30ErrorEdge` in core Lean 4.35.0 with error-edge uniqueness, wheel-0 immortality, strict edge advancement after heals, and multi-tick jump-heal and jump-stall laws a |
| 2026-11-12 | `R30-20261112-571df5` | Lean Verified | Human Verified, Kit Contribution | Divisibility Antitonicity of QP P, All-Phase Cyclic Rotation Exclusions, and the fidx-lev Bijection on Rule30ZeroBoundaryPeriodLanes | We extend `Rule30ZeroBoundaryPeriodLanes` in core Lean 4.35.0 with the divisibility antitonicity laws `QP (P * d) -> QP P` and `P \| Q -> QP Q -> QP P` (with the explicit `QP P` hy |
| 2026-11-12 | `R30-20261112-919dca` | Lean Verified | Human Verified, Kit Contribution | All-Black 3-Cycle and Multi-Period Lifting on Rule30SpatialPeriodLifting, and Constant-Word Charge Equality and Monotone Obstruction on Rule30LocalConservation | We combine extensions to `Rule30SpatialPeriodLifting` and `Rule30LocalConservation` in core Lean 4.35.0 into a single unified submission and pull request:  1 |
| 2026-11-12 | `R30-20261112-b07a87` | Lean Verified | Human Verified, Kit Contribution | Constant-Ensemble Diagonal Annihilation and Vacuum Charge Equality on Rule30ProductParity, and Multi-Step Backward Chains on Rule30BackwardTube | We combine extensions to `Rule30ProductParity` and `Rule30BackwardTube` in core Lean 4.35.0 into a single unified submission and pull request:  1 |
| 2026-11-12 | `R30-20261112-fc823f` | Lean Verified | Human Verified, Kit Contribution | Uniform Five-Family Exclusions, Width-5 Vacuum Examples, Unified Single-Cell/High-Support Absorption, and Split 10101 Padding Across Four Rule30 Modules | We combine extensions to four modules (`Rule30UniformWhitePadding`, `Rule30VacuumExample`, `Rule30EtherSingleCell`, and `Rule30WhitePadding10101`) in core Lean 4.35.0 into a single |
| 2026-11-12 | `R30-20261112-c97d56` | Lean Verified | Human Verified, Kit Contribution | Iterated 2k-Step Sideways Propagation, All-Column Period-2 Reductions for Q01 and CQ01, and Finite-Configuration Masked Jen Laws Across Three Rule30 Modules | We combine extensions to `Rule30PeriodTwoSideways`, `Rule30FiniteConfigs`, and `Rule30FiniteMaskedJen` in core Lean 4.35.0 into a single unified submission and pull request:  1 |
| 2026-11-13 | `R30-20261113-0e1be0` | Lean Verified | Human Verified, Kit Contribution | Sharp p <= 1 Feedback Erasure, Orbit Clock-Onset Obstructions, Accumulator XOR-Linearity, and Period-16 Head-to-Full Clock Equivalences Across Four Rule30 Modules | We combine extensions to four modules (`Rule30FeedbackErasure`, `Rule30ClockMask`, `Rule30FiniteClockCertificate`, and `Rule30FiniteClockSixteen`) in core Lean 4.35.0 into a single |
| 2026-11-13 | `R30-20261113-859ce4` | Lean Verified | Human Verified, Kit Contribution | Reset-Free Strip Multi-Periodicity, Five-Column White Lower Bounds, Singleton Response-Age Equivalence, Paired-Column Leftward Propagation, and Rule 180 Right-Edge Light Cone Across Five Modules | We combine extensions to five modules (`Rule30ResetFreeStrip`, `Rule30FiveColumnBound`, `Rule30ResponseWidth`, `Rule30PairedColumnRuns`, and `Rule30Rule180LoneSeed`) in core Lean 4 |
| 2026-11-13 | `R30-20261113-364308` | Lean Verified | Human Verified, Kit Contribution | Dyadic Difference-Vanishing Equivalence on Rule30DifferenceOrder, Odd-Ring Period-Two Rigidity on Rule30RingOrbits, and Stream-Lift Semigroup Laws on Rule30SeparatorBridge | We combine extensions to `Rule30DifferenceOrder`, `Rule30RingOrbits`, and `Rule30SeparatorBridge` in core Lean 4.35.0 into a single unified submission and pull request:  1 |
| 2026-11-13 | `R30-20261113-fa33ec` | Lean Verified | Human Verified, Kit Contribution | Five-Column White Lower Bounds, Frontier Chart Odd-Step Scalar Law, Wall-Deadline Vacuum Invariance, Finite-Ancestry Uniqueness, Singleton Response-Age Equivalence, and Bad-Gap Non-Adjacency Across Si | We combine extensions to six modules (`Rule30FiveColumnBound`, `Rule30FrontierChart`, `Rule30WallDeadlines`, `Rule30ResponseAncestry`, `Rule30ResponseWidth`, and `Rule30BlackTimeGr |
| 2026-11-13 | `R30-20261113-abdbeb` | Lean Verified | Human Verified, Kit Contribution | Mixed Period-3 Language/Skeleton Bridges, Symmetric First-Check Balance Bounds, Unrestricted-Width BWH Death Bounds, and Exact Sparse-Row Block Weights Across Four Rule30 Modules | We combine extensions to four modules (`Rule30PeriodThreeLanguage`, `Rule30FirstChecks`, `Rule30SeparatorQ01`, and `Rule30PeriodTwoNoFloor`) in core Lean 4.35.0 into a single unifi |
| 2026-11-13 | `R30-20261113-4a2d24` | Lean Verified | Human Verified, Kit Contribution | Q01/GapWords Bridges and 18-Column Window Laws on Rule30GateTrapLift, Bounded Factor-Complexity Exclusion of Finite Support on Rule30ZeroWallDiagonals, and Unique Width-2/3 Immortal Rows on Rule30Hybr | We combine extensions to `Rule30GateTrapLift`, `Rule30ZeroWallDiagonals`, and `Rule30HybridWall` in core Lean 4.35.0 into a single unified submission and pull request:  1 |
| 2026-11-13 | `R30-20261113-084253` | Lean Verified | Human Verified, Kit Contribution | Three-Word Gate-Trap Collapse, Phase Anchoring, Recurrent Sixteen-Depth Pulse Skeleton, Five-Gap Forcing Laws, and Five-Branch Depth-32 Classification in Rule 30 | We extend `Rule30GateTrapLift` in core Lean 4.35.0 with the 3-word collapse of `Q01GapCore`, phase-anchoring equivalences, the recurrent 16-depth pulse skeleton with exact `11`-of- |
| 2026-11-14 | `R30-20261114-fef41b` | Lean Verified | Human Verified, Kit Contribution | Recurrent Depth-32 Weight Floor, Eleven-Branch Depth-48 Classification, and the TwoCoreThetaUnbounded Closing Equivalence in Rule 30 | We extend `Rule30GateTrapLift` in core Lean 4.35.0 with the recurrent depth-32 cumulative Hamming-weight floor (`18 <= weight(1..32)`), the 11-branch classification of the first 24 |
| 2026-11-14 | `R30-20261114-1ced53` | Lean Verified | Human Verified, Kit Contribution | Hierarchical 12-Bit, 18-Bit, and 24-Bit GE2 Seed Classifications, Strict Mass-Excess Ladder, and Two-Word Period-2 Closing Bridge in Rule 30 | We extend `Rule30PeriodTwoWidth13` in core Lean 4.35.0 with a hierarchical 3-stage seed classification of the width-13 left trace language `GE2` across 12-bit (`m = 6`), 18-bit (`m |
| 2026-11-15 | `R30-20261115-fdf6a3` | Lean Verified | Human Verified, Kit Contribution | Exhaustive Prefix-Box Coverage at M = 37, K = 102, Singleton Reset-Block Fibres, and Two-Block Boolean Extinction in Zero-Boundary Rule 30 | For right-infinite binary zero-boundary Rule 30 with evolution map $F(y) = (y \gg 1) \oplus (y \lor (y \ll 1))$ on $\mathbb{N}$ (the kit formulation `Rule30ZeroBoundary.Q01` and `R |
| 2026-11-16 | `R30-20261116-18db54` | Lean Verified | Human Verified, Kit Contribution | Closed-Form Sideways Retrodiction of Depths 4 to 9, GE2 Shift-Re-Anchoring, and Recurrent 24-Bit Kick Invariants in Rule 30 | We extend `Rule30PeriodTwoWidth13` in core Lean 4.35.0 with closed-form sideways retrodiction identities for depths `j = 4..9` under `GValid`, the `GE2` shift-re-anchoring theorem  |
| 2026-11-17 | `R30-20261117-ed1335` | Lean Verified | Human Verified, Kit Contribution | Universal Odd-to-Even Seed Extension, Reset-Gate Shift Invariance, and SurvivesTo-to-GE2 Horizon Embedding in Rule 30 | Building on `R30-20261116-a6dc6a` (#352), we establish four universal horizon laws in `Rule30ZeroCoastBridge` in core Lean 4.35.0:  1 |
| 2026-11-17 | `R30-20261117-9aa39b` | Lean Verified | Human Verified, Kit Contribution | Elementary Weight-Budget Konig Equivalences, Constructive ge2Seeds Generator, Inward Distinction Wavefront, and Variable-Step Void Return Map | Superseding `R30-20261117-f0e104` (#355), we formalize in core Lean 4.35.0 the elementary Konig equivalences, the constructive all-horizon `ge2Seeds m` generator, the unit-speed in |
| 2026-11-18 | `R30-20261118-c8b41f` | Lean Verified | Human Verified | Four Inverse Ticks Beside the White Wall: Every Predecessor of an Aged Finite Row Is Finite from Age 80 | In core Lean 4.35.0 we prove that, beside the fixed white wall of the zero-boundary left half of rule 30, every four-tick predecessor of an aged finite row is finite |
| 2026-11-18 | `R30-20261118-c9c382` | Lean Verified | Human Verified, Kit Contribution | First-Active-Bit Inward Rescue Wavefront, 8-Step Ground-State Synchronization, and Pure Ground-State Macro-Cycle Closure Equivalence | Building on `R30-20261118-1b184c` (#356), we formalize in core Lean 4.35.0 the first-active-bit inward rescue wavefront upon Void crash, 8-step ground-state synchronization in the  |
| 2026-11-18 | `R30-20261118-19e8d0` | Lean Verified | Kit Contribution | Closed-System P1-P2-P3 Trilogy: Active-Weight Non-Survival Equivalence, Exact 1/2 Trace-Complement Involution, and Irreducible Depth-k Lightcone Sensitivity | We formalize in core Lean 4.35.0 the unconditional closed-system trilogy corresponding to the three Rule 30 Prize themes (non-survival under bounded weight, exact 1/2 center-trace  |
| 2026-11-18 | `R30-20261118-acff16` | Lean Verified | Human Verified, Kit Contribution | Stepwise Void-Crash Equivalence with Active-Weight Increment and Telescoping Void-Schedule Lower Bounds | Building on `R30-20261118-19e8d0` (#359), we formalize in core Lean 4.35.0 the equivalence between uniform Void crash across `survivingSeeds H` and stepwise `+1` active-weight (`wt |
| 2026-11-19 | `R30-20261119-7acd62` | Lean Verified | Human Verified, Kit Contribution | ScanXor-AdjacentXor Inversion, ZeroNext Trailing-Zero Invariant, and Void / GE2Seeds Weight-Schedule Equivalences | Building on `R30-20261118-acff16` (#361), we formalize in core Lean 4.35.0 the two-sided inversion between `scanXor` and `adjacentXor`, the trailing-zero and reconstruction invaria |
| 2026-11-19 | `R30-20261119-ccc65f` | Lean Verified | Human Verified, Kit Contribution | Every Number of Inverse Ticks Beside the White Wall: One Argument for Every k, Conditional on Reset Capacity | In core Lean 4.35.0 we prove the kit's inverse-tick statement beside the fixed white wall for every number of ticks k, by one argument, conditional on one named hypothesis |
| 2026-11-19 | `R30-20261119-2de3a9` | Lean Verified | Human Verified, Kit Contribution | Global Trace-State Seed Injectivity, Unreachability of Isolated-Top-Bit States, and Inward Lowest-Bit Shift | Building on `R30-20261119-95d93e` (#365) and `Rule30WallRecordAncestry` (#364), we formalize in core Lean 4.35.0 the integer-seed counterparts of finite wall-record ancestry, isola |
| 2026-11-19 | `R30-20261119-6a993d` | Lean Verified | Human Verified, Kit Contribution | Top-Bit Conservation Across Meeting Orbits, Sharp Integer-Seed White-Past Cutoff, and Two-Predecessor Fiber Bound | Building on `R30-20261119-2de3a9` (#367) and `Rule30WallRecordAncestry` (#364), we formalize in core Lean 4.35.0 the conservation of top set bits across meeting trajectories, the s |
| 2026-11-20 | `R30-20261120-5c1b7a` | Lean Verified | Human Verified, Kit Contribution | Settling-Age Lower Bound for AllHistories, Unique Ancestor Seed Decomposition, and SurvivingSeeds Convergence to Settled States | Building on `R30-20261119-6a993d` (#369) and `Rule30EveryKInverse` (#368), we formalize in core Lean 4.35.0 the settling-age lower bound `2 * k <= age` for `AllHistories k age`, th |
| 2026-11-20 | `R30-20261120-2a993b` | Lean Verified | Human Verified, Kit Contribution | Universal 16-Phase Collapse of Reset Capacity K1 Through Width 53,208 and Unconditional Inverse Ticks Through k = 25 | Bridging `Rule30EveryKStatement` / `Rule30EveryKInverse` (#368) with Rowland's left-side universality theorem in `Rule30UniversalLeftSide`, we collapse the `2^(w-1)`-state reset-ca |
| 2026-11-20 | `R30-20261120-515c76` | Lean Verified | Human Verified, Kit Contribution | Rule 30 Inverse-Cascade Period Invariance, Sharp Wall Ancestry & W=33 Survival Bounds, and Two-Sided XOR Mirror Equivalence for Problem 1 | We prove nine unconditional theorems across six modules (`Rule30EveryKStatement`, `Rule30EveryKCascade`, `Rule30WallRecordAncestry`, `Rule30ResetSwap`, `Rule30SeparatorQ01`, and `R |
| 2026-11-20 | `R30-20261120-eb2bcc` | Lean Verified | Human Verified, Kit Contribution | Deep Closed Runs on Every Recurrent Edge Strip Give Reset Capacity, and So Every Number of Inverse Ticks | In core Lean 4.35.0 we prove that the kit's reset-capacity hypothesis `CAP` follows from a property of infinite left-edge strips (`Rule30Submission.cap_of_unbounded_resets`) |
| 2026-11-20 | `R30-20261120-8dc0b3` | Lean Verified | Human Verified, Kit Contribution | The Relaxed Doubling Lemma Gives Arbitrarily Deep Closed Runs and Every Number of Inverse Ticks | In core Lean 4.35.0 we prove that `LInfinity`, the hypothesis of our entry R30-20261120-eb2bcc, follows from a statement about two stretches of a strip at a time (`Rule30Submission |
| 2026-11-20 | `R30-20261120-38ce9e` | Lean Verified | Human Verified | Two single-run words excluded from the center column of Rule 30 by cyclic-component rank certificates | The single-seed center column of rule 30 is not eventually the repeating word $1^5 0^8$, nor the repeating word $1^3 0^{17}$, whatever the transient and the phase (`Rule30Submissio |
| 2026-11-21 | `R30-20261121-09376a` | Lean Verified | Human Verified | Period 2: certified empty-right depth 10000 and two-sided right-width-8 obstructions | For every Boolean left row L that is white at all depths k >= 10000, gluing L to an initially empty positive half-line with a black centre gives a disagreement with the alternating |
| 2026-11-22 | `R30-20261122-66c410` | Lean Verified | Human Verified | Finite trace horizon barrier and an eight-bit obstruction to universal gate-trap entry | For zero-boundary Rule 30, let a row L be white beyond depth W and let a finite row M first differ from its wall trace at time t0 |
| 2026-11-22 | `R30-20261122-82686b` | Lean Verified | Human Verified | Period-three rigidity for tails that disappear, and an obstruction to dyadic trace repairs | For every zero-boundary Rule 30 row $L$ with an eventual spatial period $p$ not divisible by three, and every $N\geq0$, finiteness of $F^{N+1}L$ implies finiteness of $FL$ (`Rule30 |
| 2026-11-23 | `R30-20261123-71bab6` | Lean Verified | Human Verified, Kit Contribution | When four runs of four 5-gaps can occur in the trapped Rule 30 gate | For every Rule 30 right half driven by an alternating column, sample the adjacent gate at odd ticks, one sample every two ticks |
| 2026-11-23 | `R30-20261123-98c017` | Lean Verified | Human Verified, Kit Contribution | Rule 30 Single-Interval Doubling Reduction, Post-Loss Cascade, Local NFA Barrier, and Off-Diagonal Source-Energy Equivalence | We prove eight unconditional theorems across `Rule30RelaxedWindows`, `Rule30EveryKLine`, and `Rule30SourceEnergy`:  1 |
| 2026-11-23 | `R30-20261123-9608ac` | Lean Verified | Human Verified, Kit Contribution | Which right prefixes force entry into the width-30 seven-phase lock? | Every infinite completion of a finite right prefix enters the width-30 seven-phase lock under a black-first alternating centre if and only if a finite binary certificate passes (`R |
| 2026-11-23 | `R30-20261123-16f287` | Lean Verified | Human Verified, Kit Contribution | Rule 30 Bit-Sliced Doubling-Lane Checker, Unconditional Single-Interval Capture Through Period 32 (e <= 4), and e >= 5 Threshold Equivalences for DL and DLMinusOne | We introduce `Rule30DoublingLanes`, a bit-sliced certificate checker for single-interval reset capture on recurrent strips (`check`, `ChunksOK`, `catch_of_checks`, `catch_of_chunks |
| 2026-11-23 | `R30-20261123-cade33` | Lean Verified | Human Verified | Two block grammars in every column of rule 30: seven run categories, and all blocks with r ≥ 5, q ≥ 16 | Two block grammars, each for **every column of every configuration with a leftmost black cell** (so every nonzero finite configuration and the single-seed centre column) |
| 2026-11-23 | `R30-20261123-f214f2` | Lean Verified | Human Verified, Kit Contribution | Leaving the period-three ether of Rule 30: an exact time, and a trap closed to it | Let column 0 of a Rule 30 evolution read the kit's period-three ether, for either word of least period three, and let columns 1 to N carry the aligned ether at tick t and not at ti |
| 2026-11-23 | `R30-20261123-78e431` | Lean Verified | Human Verified, Kit Contribution | Two cells determine the next black pulse beside an alternating Rule 30 column | Suppose a Rule 30 column alternates, starting black |
| 2026-11-24 | `R30-20261124-61c7cb` | Lean Verified | Human Verified, Kit Contribution | Arbitrarily large counterexamples to the sharp period-two mass conjectures | For every threshold $M$, the fixed-white-wall system of `Rule30PeriodTwoMass` has a finite seed with a valid G trace of length $H\ge M$ and weight $A$ satisfying $H=7A+9$ (`Rule30S |
| 2026-11-24 | `R30-20261124-8815ca` | Lean Verified | Human Verified, Kit Contribution | Sharp White-to-White Gap Bounds (a + 5, a + 21, a + 23, and Odd Gaps >= 2e + 5) and Universal 0^9 / 1^8 Run-Capture Thresholds for First Clock Losses in Rule 30 | We establish sharp unconditional spatial and temporal bounds for arbitrary first clock losses FirstLoss d a e across white-to-white stretches NextWhite d a b on recurrent Rule 30 s |
| 2026-11-24 | `R30-20261124-629dac` | Lean Verified | Human Verified, Kit Contribution | Beside a column of period three every finite right half of Rule 30 enters the least gate trap in linear time | Drive a right half of Rule 30 by a column that repeats 001 or 011, up to rotation the two words of least period three, and read column 1 once a period: its gate |
| 2026-11-24 | `R30-20261124-6af182` | Lean Verified | Human Verified, Kit Contribution | If the Rule 30 centre eventually alternates, Lowry's source net is aperiodic on each phase | Suppose the centre of Rule 30, grown from one black cell, eventually alternates black and white; whether it can is open |
| 2026-11-24 | `R30-20261124-aa6a32` | Lean Verified | Human Verified, Kit Contribution | Every right half of Rule 30 beside an alternating column enters one closed set by white sample 35, and no earlier deadline holds | Drive a right half of Rule 30, of any support, by a column that alternates, black first, and sample it at the white ticks, numbered from 0 |
| 2026-11-24 | `R30-20261124-681a26` | Lean Verified | Human Verified, Kit Contribution | Sharp Run Avoidance Thresholds (k >= 7 for 010, k >= 8 for 101, k >= 13 for GateForbidden14), Periodic Gate Classifications, and Conditional C3g001Sharp Bounds for Rule 30 | We establish sharp period-3 gate avoidance thresholds, period classifications, and conditional column-1 / free-bit bounds for Rule 30 under the w001 center word |
| 2026-11-25 | `R30-20261125-fa5c14` | Lean Verified | Human Verified, Kit Contribution | Disjoint pairs at one width in the Rule 30 singleton | Observe the center and the next $s-1$ sites to its west in the single-seed orbit |
| 2026-11-25 | `R30-20261125-f6ca26` | Lean Verified | Human Verified, Kit Contribution | Sharpened 21/2 Six-Cell Strip Periodic Left-Word Barrier, Width-8 Singleton Surjectivity, and Linear 4n Left-Word Poverty of Rules 90, 150, and 210 | Extending Rule30LeftRichness, we formalize a 2,555-state six-cell right-strip powerset cover and a 256-lane 16-bit SIMD block certificate that sharpen the 12-step periodic OR-word  |
| 2026-11-25 | `R30-20261125-0c0abf` | Lean Verified | Human Verified, Kit Contribution | Which Rule 30 strip histories extend to the east? | For every pair of prescribed temporal columns, three local tests are necessary and sufficient to extend the updates through one eastern cell (`two_columns`) |
| 2026-11-26 | `R30-20261126-3c2c76` | Lean Verified | Human Verified, Kit Contribution | Rule 30's topological entropy is the growth rate of the words of two adjacent columns, and is below 1.232039 bits a tick | Let N(n) be the number of words of length n that two adjacent columns of Rule 30 can read, over all rows on the integers |
| 2026-11-26 | `R30-20261126-c9cb6a` | Lean Verified | Human Verified, Kit Contribution | Coupled Right-Half Integer Operators, Four-Diagonal Frontier Asymmetry, and Bitwise Integer Equivalences for the Open CQ01 and CQ01Empty Questions in Rule30PeriodTwoSideways | We extend `Rule30PeriodTwoSideways` (Prize Problem 1, coupled period-2 finite-configuration reduction) in core Lean 4.35.0 by introducing right-half integer bitwise operators dual  |
| 2026-11-26 | `R30-20261126-523aad` | Lean Verified | Human Verified, Kit Contribution | Inverse Ticks without the White Wall: Hughes's Ages on the Line, Both Sharp, and Every k from Reset Capacity | In core Lean 4.35.0 we prove the kit's inverse-tick theorems on the whole line, without the white wall, and show that both of Hughes's ages are sharp there |
| 2026-11-26 | `R30-20261126-2e7cd2` | Lean Verified | Human Verified, Kit Contribution | Hughes's Inverse Ticks beside Every Wall: Ages 8 and 24, or 9 and 25 Next to the Wall, All Sharp | In core Lean 4.35.0 we prove Hughes's two inverse-tick theorems for rule 30's left half driven by a wall column with arbitrary values (the kit's `Rule30DrivenLeft.L`), and find the |
| 2026-11-26 | `R30-20261126-e8fd62` | Lean Verified | Human Verified, Kit Contribution | Modulo-4 Bitwise Equivalences for the Open CQ01 and CQ01Empty Questions, Exact mod-8 Gate-Trap Pulse Valuation, and 1-Bit Gate-Trap Pulse Forecasting | We extend `Rule30PeriodTwoSideways` and `Rule30GatePulseReturn` (Prize Problem 1) in core Lean 4.35.0 by establishing algebraic normal forms, modulo-4 equivalences for the open `CQ |
| 2026-11-26 | `R30-20261126-65dcb1` | Lean Verified | Human Verified | A second-check loss in every seven widths for Rule 30's white-wall half-line | Problem 1, partial result |
| 2026-11-26 | `R30-20261126-e2e0e2` | Lean Verified | Human Verified | Explicit settling ages and early immortal-row thresholds for Rule 30's white-wall half-line | Problem 1, partial result |
| 2026-11-26 | `R30-20261126-e00dea` | Lean Verified | Human Verified, Kit Contribution | Width-19 Period-2 Sideways Lock (lock2), 24-Cell Unconditional CQ01 Prefix Families, Permanent Gate-Trap Avoidance, and the Conditional Q01Gap-to-CQ01 Dichotomy Bridge | We extend `Rule30SidewaysLocks` (Prize Problem 1) in core Lean 4.35.0 by discovering and verifying a width-19, period-2 sideways lock (`lock2`), establishing unconditional `CQ01` ( |
| 2026-11-26 | `R30-20261126-7b1cac` | Lean Verified | Human Verified | Every band of Rule 30's white-wall half-line settles by age 152·2^⌊w/23⌋, and reset capacity is monotone in the width | Problem 1, partial result |
| 2026-11-26 | `R30-20261126-6e439f` | Lean Verified | Human Verified, Kit Contribution | All-Width Period-5 Realizability and Barrier B1 Across the Gate-Trap Ladder (AcceptLift and AcceptLiftCore), Bounded-Seed MassDivergesLiftCore Equivalence, and Conditional Q01GapLift-to-CQ01 Upgrade | We extend `Rule30GateTrapLadder`, `Rule30GateTrapLadderCore`, and `Rule30GapBarrier` (Prize Problem 1) in core Lean 4.35.0 with structural shift/locality laws, a bounded-seed reduc |
| 2026-11-26 | `R30-20261126-87c555` | Lean Verified | Human Verified, Kit Contribution | Inverse ticks beside every wall: one depth-two age decides both starts for every k, and ages for every k force unique recurrent parents | For this Problem 1 partial result, prescribe any wall column for Rule 30's left half and let each inverse layer choose its own wall bit |
| 2026-11-27 | `R30-20261127-984f6d` | Lean Verified | Human Verified, Kit Contribution | Closed-System Entropic Borders and Exact Forbidden-Word Completeness: 75-State Observer DFA, Two-Sided Entropy Pinch, Zero-Boundary Survival Decay, and Universal Width-6 Spatial Diversity Bounds | We establish fifteen unconditional theorems in core Lean 4.35.0 characterizing the exact entropic border and forbidden-word completeness of the period-2 closed driven systems in `R |
| 2026-11-27 | `R30-20261127-4129d8` | Lean Verified | Human Verified, Kit Contribution | Two sharp prefix lengths beside an alternating Rule 30 column | With an alternating black-even boundary, set $u(q)=x_1(2q+1)$ |
| 2026-11-27 | `R30-20261127-9b429e` | Lean Verified | Human Verified, Kit Contribution | A reset criterion for Rule 30 centre clocks with a seven-and-nine gap certificate | A nonempty list of white gaps, each seven or at least nine, excludes an eventual clock in the centre column of single-seed Rule 30 if the list carries Galindo's width-12 invariant  |
| 2026-11-27 | `R30-20261127-24c411` | Lean Verified | Human Verified | Exact first failure for a base-four family beside Rule 30's white wall | Problem 1, partial result |
| 2026-11-27 | `R30-20261127-a4d3f8` | Lean Verified | Human Verified | Every-width ceilings after two and four extra checks beside Rule 30's white wall | Problem 1, partial result |
| 2026-11-27 | `R30-20261127-9ed040` | Lean Verified | Human Verified | Second-check losses for Rule 30's white-wall half-line: in every 7, 562 and 1,042 widths, and both outcomes at every width from 8 | Problem 1, partial result |
| 2026-11-27 | `R30-20261127-5d944b` | Lean Verified | Human Verified, Kit Contribution | Period-3 Black-Phase Escape Equivalences, All-Period ThetaP Forced-Row Bijections, and Exact Left Survival Laws: UBEAt 3 <-> Q001 /\ C3w0(011), 2^((P-1)n) and 2^n / 8^n Prefix Counts, and Bounded-Widt | We prove fifteen theorems in core Lean 4.35.0 unifying black-phase escape, all-period isolated-black `QP P` reductions, and period-3 left-half forced-row theory across `Rule30Black |
| 2026-11-28 | `R30-20261128-f03004` | Lean Verified | Human Verified, Kit Contribution | Horizontal word diversity of the Rule 30 singleton: w + ⌊6w/59⌋ + 1 at every width, 117/100 on proportional bands, and fresh initial ages | For the single black cell of Rule 30, let $H(w)$ count the distinct words $x_t(0)\,x_t(-1)\cdots x_t(-w)$ over all ages $t \ge 0$ |
| 2026-11-28 | `R30-20261128-138390` | Lean Verified | Human Verified, Kit Contribution | Sharp Three-Tick Driven Inverse Cutoffs (31, 32), Unconditional TargetAt 3 32 via ExactAt -> TargetAt, and Residue-Refined Third-Tick Edge Coverage Through Distance 3 | We prove fifteen theorems in core Lean 4.35.0 establishing the sharp three-tick driven inverse-edge cutoff pair `(31, 32)`, its unconditional zero-boundary `TargetAt 3 32` and recu |
| 2026-11-28 | `R30-20261128-8c0abe` | Lean Verified | Human Verified, Kit Contribution | Falls on both parities in every 27 columns of single-seed Rule 30 | A column of Rule 30 from a single black cell falls at tick t when it is black at t and white at t + 1 |
| 2026-11-28 | `R30-20261128-c0e466` | Lean Verified | Human Verified | Quadratic vocabulary of deep recurrent western words in the Rule 30 singleton, via Nivat's theorem | Start Rule 30 from a single black cell at site $0$ and age $0$ |
| 2026-11-28 | `R30-20261128-63a926` | Lean Verified | Human Verified, Kit Contribution | Exact Synchronization Delays and Nonlocal Absorption Ranks in Periodically Driven Rule 30 | Prescribe the center column of Rule 30 to repeat $0001$, black exactly at times $t \equiv 3 \pmod 4$ |
| 2026-11-29 | `R30-20261129-440400` | Lean Verified | Human Verified, Kit Contribution | One added cell beyond a seven-spaced Rule 30 cut: a sharp wall deadline and the optimal mass intercepts | Beside a white wall, keep n ≥ 1 spikes of the seven-spaced reference row and add one black cell anywhere from the first omitted spike, c = 1 + 7n, on |
| 2026-11-29 | `R30-20261129-abc559` | Lean Verified | Human Verified, Kit Contribution | Exact Bit-Parallel Strip Equality, Sharp Threshold 20 and Single-Gap Dichotomy 15, 88-State Minimal {7, 9} Reset DFA, and Clean Trace Recurrence | We prove twenty headline theorems in core Lean 4.35.0 unifying and sharpening four Rule 30 gap-clock modules (`Rule30FastImage`, `Rule30MixedGapClocks`, `Rule30SevenNineReset`, `Ru |
| 2026-11-29 | `R30-20261129-529665` | Lean Verified | Human Verified, Kit Contribution | Two columns falling on both parities in every 27 of single-seed Rule 30 | A column of Rule 30 from a single black cell falls at tick t when it is black at t and white at t + 1 |
| 2026-11-30 | `R30-20261130-e667e1` | Lean Verified | Human Verified, Kit Contribution | Rule 30 on the checkerboard, run backwards: unique pasts and a lock at four cells per step | Let $c$ be the checkerboard, $c_i = i \bmod 2$, a fixed point of rule 30, and let $y$ be the image of a configuration $x$ of the line |
| 2026-11-30 | `R30-20261130-86e642` | Lean Verified | Human Verified, Kit Contribution | Rule 30 columns with only long black runs, or only isolated black cells: two classes without periods, reduced to the left half | Two classes of columns of rule 30, with no period assumed |
| 2026-11-30 | `R30-20261130-a7d3f2` | Lean Verified | Human Verified, Kit Contribution | Exact White-Wall Cuts in the Zero-Boundary Left Half of Rule 30, with a Phase-Free Depth-8 Translation | Problem 1, partial result |
| 2026-11-30 | `R30-20261130-7f0486` | Lean Verified | Human Verified, Kit Contribution | Width-16 Alternating-Center Eastern Condensation, Forbidden GE3 Triples and Quadruples, the Absorbing {3, 5} Sink SCC#1 (Absorbing Empty Right Half at s = 156), and Weakened NoSeedGE3 / NoSeedSCC1 Red | We certify the width-16 alternating-center eastern strip of Rule 30 (Prize Problem 1, period 2) in core Lean 4.35.0 via a 3-level quotient tower (`W = 12 -> W = 14 -> W = 16`, 15,5 |
| 2026-11-30 | `R30-20261130-eb524c` | Lean Verified | Human Verified, Kit Contribution | Bit-Parallel SIMD Sideways Theta Mortality Past Width 52 (W_L <= 160 for {3, 5} and W_L <= 76 for GE5), the 2,104-State Width-18 {3, 5} Sink (Forbidding 3535353), and the 56-State Width-19 2* Ether Si | We introduce a general 64-lane bit-parallel SIMD sideways mortality engine for the zero-boundary left half (`Rule30ZeroBoundary.zrow`) in core Lean 4.35.0, pushing certified bounde |
| 2026-11-30 | `R30-20261130-603b8d` | Lean Verified | Human Verified, Kit Contribution | Q01 with sixteen inner suffixes, and an explicit exponential cover of late Rule 30 rows beside a white wall | For a nonzero finite Rule 30 row beside a white wall, the kit's Q01 says that the wall cell is eventually white at an even tick, and it would exclude an eventually alternating cent |
| 2026-11-30 | `R30-20261130-c564d4` | Lean Verified | Human Verified, Kit Contribution | One disjoint pair per seven positions in Galindo's terminal census would give Rule 30's centre positive entropy, at every word length | Galindo's terminal census counts disjoint pairs of ages of the single-black-cell orbit that agree on a western segment of width s, part at the next cell, and, at each transport dep |
| 2026-12-01 | `R30-20261201-e9c200` | Lean Verified | Human Verified, Kit Contribution | Rule 30 columns of long runs and short blocks: three families without periods, reduced to the left half | Three families of columns of rule 30, with no period assumed, all made of long runs and short blocks |
| 2026-12-01 | `R30-20261201-06800d` | Lean Verified | Human Verified, Kit Contribution | The 6-State Minimal Image DFA, Quarter-Band Garden-of-Eden, Exact Dyadic Recurrence, and Universal (01)^(2t) Stripe Synchronization of Integer-Form Rule 30 | We establish an exact, certificate-free closed-system theory for the finite zero-boundary Rule 30 integer operator `Rule30ZeroBoundary.IntegerForm.F : Nat -> Nat` and its iterates  |
| 2026-12-01 | `R30-20261201-207426` | Lean Verified | Human Verified, Kit Contribution | Rule 30 columns with black runs of at least nine, or of seven before a single white cell: the nine-black law for a larger class | A class of columns of rule 30 with no period assumed, extending the nine-black class of submission R30-20261130-86e642 (the kit's `Rule30NineBlackWall`) |
| 2026-12-01 | `R30-20261201-95d04e` | Lean Verified | Human Verified, Kit Contribution | Integer Local Conservation for Every Positive Iterate of Rule 30 | Problem 1, partial result |
| 2026-12-01 | `R30-20261201-5d160c` | Lean Verified | Human Verified, Kit Contribution | Single-Column White-Wall Cut Criterion, Sharp Gap Thresholds (3, 6, 7, 11) at Depths (4, 8, 12, 20), Golden Cut Renormalization, and Single-Zero Impulse Defect Recurrence | We extend `Rule30ZeroBoundaryWallCuts` in core Lean 4.35.0 with zero external certificates by proving a universal single-column criterion for `WallCut`, determining all four unifor |
| 2026-12-01 | `R30-20261201-f1e18b` | Lean Verified | Human Verified, Kit Contribution | Bitwise Support Alignment, Nonlinear 11-Commutator, 5-State Minimal Image DFA, and Quarter-Speed Self-Healing Soliton in Rule30WallCutThresholds | We extend `Rule30WallCutThresholds` in core Lean 4.35.0 with zero external certificates by proving the exact algebraic, automaton-theoretic, and self-healing structure of the impul |
| 2026-12-01 | `R30-20261201-388642` | Lean Verified | Human Verified, Kit Contribution | Non-Closing Stationary Solitons, Complete 8-Gate Affine Deadlines, and Linear Wall Deadline for Nonlinear Quadratic Rule 210 in Rule30WallDeadlines | We extend `Rule30WallDeadlines` (`zr h` for left-permutive elementary rules `left xor h (centre, right)`) in core Lean 4.35.0 with zero external certificates across all remaining a |
| 2026-12-01 | `R30-20261201-85dfc4` | Lean Verified | Human Verified, Kit Contribution | Rule 30 Inverse Scans, Reset Words, and Periodic Preimages | Problem 1, partial result |
| 2026-12-02 | `R30-20261202-c001c5` | Lean Verified | - | Linear-Complexity Query and Streaming Bounds for Rule 30 and Closed Odd G-Collision Space | We introduce `Rule30LinearComplexity` in core Lean 4.35.0, proving adaptive decision-tree query lower bounds, coarse-to-fine streaming state laws, and closed odd `G`-collision char |
| 2026-12-02 | `R30-20261202-71730f` | Lean Verified | Human Verified, Kit Contribution | Decision-Tree Query Bounds, Streaming State Locality, and Closed Odd G-Collision Space for Rule 30 | Superseding `R30-20261202-c001c5` (addressing all review feedback), we introduce `Rule30LinearComplexity` in core Lean 4.35.0 containing strictly universal theorems across all `n,  |
| 2026-12-02 | `R30-20261202-9d12d9` | Lean Verified | Human Verified, Kit Contribution | Checkerboard Frontier Dynamics in Rule 30: Exact 3-Step Lock Converse, Right-Edge Unit Velocity, and Orbit Injectivity | We introduce `Rule30CheckerboardDynamics` in core Lean 4.35.0, establishing the sharp converse to `Rule30CheckerboardLock` alongside exact right-edge velocity and orbit injectivity |
| 2026-12-03 | `R30-20261203-aff406` | Lean Verified | Human Verified, Kit Contribution | Reset-Word Padding and Linear-Shield Crystal Bridges for Rule 30 | For every column of every Rule 30 configuration with a leftmost black cell, we prove three uniform linear-threshold periodic-word exclusions in core Lean 4.35.0 (no Mathlib) |
| 2026-12-03 | `R30-20261203-f82eb8` | Lean Verified | Human Verified, Kit Contribution | Effective Cyclic-Strip Barrier for the Rule 30 Single-Seed Left Edge | We prove a uniform quantitative barrier showing that no Rule 30 spacetime history periodic in both space and time can match the single-seed left-edge row on an explicit finite inte |
| 2026-12-03 | `R30-20261203-5f5879` | Lean Verified | Human Verified, Kit Contribution | Rule 30 waves faster than light: the staircase, exactly 2^(k+d) of them, and gliders only at rightward light speed | Say a configuration of rule 30 recurs with step $k$ and shift $d$ if $F^k x = \sigma^d x$: after $k$ steps it is back, moved $d$ cells to the left, a pattern travelling at velocity |
| 2026-12-04 | `R30-20261204-929a06` | Lean Verified | Human Verified, Kit Contribution | Mahler-Lucas Right-Diagonal Algebra, Right-Edge Vacuum-Ether Equivalence, and Quadratic Left-Permutive Classification for Rule 30 | We establish three foundational algebraic results on the eastern half-line of Rule 30 and quadratic left-permutive elementary cellular automata |
| 2026-12-04 | `R30-20261204-2aa087` | Lean Verified | Human Verified, Kit Contribution | Chiral Vacuum-Operator Duality, Driven-West Return Barrier, and Invertible 1-Step Transducer for Rule 30 | We establish four coupled operator laws separating the driven western and eastern half-lines of Rule 30 |
| 2026-12-04 | `R30-20261204-2dbb56` | Lean Verified | Human Verified, Kit Contribution | All-width truncated west-ether fronts and finite-lifetime exclusions for Rule 30 | We formalize an all-width finite-west truncation front theorem for Rule 30 and apply it to prove unconditional finite-lifetime exclusions across periodic center-clock and eastern O |
| 2026-12-04 | `R30-20261204-371a10` | Lean Verified | Human Verified, Kit Contribution | Irreducible cellular-automaton barriers for Q01 and linear F_2[x] Galois deadlines | We establish unconditional complexity bounds for the zero-boundary left half (`zrow`) of Rule 30 and prove three sharp barriers separating local, 2-adic, and linear proof methods f |
| 2026-12-04 | `R30-20261204-b4d3c2` | Lean Verified | Human Verified, Kit Contribution | Sub-9 black-shield and col+1=1 white-diode infinite mixture grammars for Rule 30 | We prove unconditional eventual-periodicity exclusions for three infinite multi-parameter periodic block grammars at every column of every Rule 30 configuration with a leftmost bla |
| 2026-12-04 | `R30-20261204-fe1ac4` | Lean Verified | Human Verified, Kit Contribution | Moore-Myhill Pre-Injectivity, Closed-Ring 4-State Monodromy, Universal Ring Gardens of Eden, and Wiener-Khinchin Autocorrelation Bounds for Rule 30 | We introduce `Rule30MooreMyhillRings` in core Lean 4.35.0 (with zero external dependencies and zero kernel tables), contrasting open-lattice Moore-Myhill pre-injectivity and `4`-to |
| 2026-12-05 | `R30-20261205-dd4776` | Lean Verified | Human Verified, Kit Contribution | Zero-wall western Lucas moments and island-parity laws for Rule 30 | We formalize the mod-2 Pascal-Lucas moment algebra for the zero-boundary integer Rule 30 update S b n = (n >>> 1) ^^^ (n \|\|\| (2 * n + b.toNat)) |
| 2026-12-05 | `R30-20261205-2d9631` | Lean Verified | Human Verified, Kit Contribution | Multi-width layered rank-and-phase strip certificates for Rule 30, excluding 00111111 and the infinite family 0^4 1^q (q >= 8) | We introduce a multi-width layered rank-and-phase strip certificate architecture for excluding eventually periodic columns in Rule 30 |
| 2026-12-05 | `R30-20261205-194251` | Lean Verified | Human Verified, Kit Contribution | Multi-Step Left-Permutive Decomposition, Single-Phase Strobed Borders, and Masked Two-Step Channels in Rule 30 | We formalize `Rule30StrobedBorders` in core Lean 4.35.0 (zero external dependencies, purely universally quantified theorems with zero finite `decide` checks), establishing five bor |
| 2026-12-06 | `R30-20261206-2ac0d4` | Lean Verified | Human Verified | Zero-Coast Exact Antidiagonal Fronts, Minimal Realizer Mass, and Macro-Cycle Lockstep in Rule 30 | For zero-boundary Rule 30 evolution $F(y) = (y \gg 1) \oplus (y \lor (y \ll 1))$ on $\mathbb{N}$, we prove five structural theorem families extending the zero-coast physical transi |
| 2026-12-06 | `R30-20261206-4f55b0` | Lean Verified | Human Verified, Kit Contribution | Two-Stage Preimage Pruning, White-Run Block Certificates, and Unconditional Bounded-Span Period Exclusion in Rule 30 | We formalize `Rule30WhiteRunBlocks` in core Lean 4.35.0 (standard axioms only, built directly over `Rule30Prize`, `Rule30BlackRuns`, and `Rule30BlackRunBlocks`), establishing the w |
| 2026-12-06 | `R30-20261206-77c9bf` | Lean Verified | Human Verified, Kit Contribution | Certificate-Driven Border Laws in Rule 30: Length-7 Minimality, Two-Black Infinite Shields, White-Majority Shields, and Bounded-Span Period Transfer | We formalize `Rule30BorderCertificates` in core Lean 4.35.0 (standard axioms only, built over `Rule30Prize`, `Rule30BlackRuns`, and `Rule30BlackRunBlocks`), introducing decidable b |
| 2026-12-06 | `R30-20261206-7053ef` | Lean Verified | Human Verified | Width-5 second-moment (L^2) joint capacity bound (51/19) for Rule 30 eastern observations | We extend the second-moment (`L^2`) joint capacity bounds of `Rule30JointCapacity` (`width_three`: `29/10`, `width_four`: `14/5 = 2.80`) to exact observer width `K = 5` for Rule 30 |
| 2026-12-09 | `R30-20261209-22cf91` | Lean Verified | Human Verified, Kit Contribution | Second-moment (L^2) joint capacity bounds for Rule 30 eastern observations | We establish explicit second-moment ($L^2$) joint capacity bounds for the eastern OR-observation language of Rule 30, summed over all $2^n$ center words of length $n$ |
| 2026-12-09 | `R30-20261209-78ca16` | Lean Verified | Human Verified, Kit Contribution | Width-independent weighted-cover bounds for the second moment of Rule 30 eastern observations | We prove a width-independent weighted-cover theorem for the second moment of the eastern OR-observations of Rule 30 |
| 2026-12-09 | `R30-20261209-507cf3` | Lean Unverified | - | Finite-speed carry transport and uniform finite-edge growth in Rule 30 | For every finite carry word and every time n, its activity obeys activity(w) <= (2n+1) activity(tick^n(w)) |
| 2026-12-09 | `R30-20261209-7bbdeb` | Lean Verified | Human Verified, Kit Contribution | Non-Nested F2-Mask Jen Theorems and Sharp Chiral Horizontal Bond Aperiodicity Thresholds in Rule 30 | We formalize `Rule30BondAndMaskAperiodicity` in core Lean 4.35.0 (standard axioms only, built purely over `Rule30Prize`), establishing five unconditional all-period, all-transient  |
| 2026-12-09 | `R30-20261209-0c8973` | Lean Verified | Human Verified, Kit Contribution | Finitary Multi-Window Synchronization and Quantitative Doubling-Defect Bounds for Rule 30 Masks and Chiral Bonds | We formalize `Rule30QuantitativeBondAndMaskDefects` in core Lean 4.35.0 (standard axioms only, importing only `Rule30Prize`), upgrading qualitative nonperiodicity results for horiz |
| 2026-12-10 | `R30-20261210-4a308e` | Lean Verified | Human Verified, Kit Contribution | Open eastern half-space capture and plateau-dichotomy certificate engines for Rule 30 | We introduce two general finite-state certificate engines for open eastern Rule 30 half-spaces driven by a periodic column-0 word, requiring neither an initial mask nor a finite-su |
| 2026-12-10 | `R30-20261210-baa240` | Lean Verified | Human Verified, Kit Contribution | No finite automaton describes two columns of rule 30 | For two or more adjacent columns of rule 30, over all initial rows, the set of finite column histories is not a regular language: no finite automaton accepts exactly the words that |
| 2026-12-15 | `R30-20261215-f1cc53` | Lean Verified | Human Verified, Kit Contribution | All-phase periodic mixtures and width-6 pumped clocks for 0^q 10 1^b 011 in Rule 30 | For every column of every Rule 30 configuration with a leftmost black cell, and for the single-seed center column, we prove that no nonempty periodic mixture of blocks `0^q 10 1^b  |
| 2026-12-15 | `R30-20261215-4db9f7` | Lean Verified | Human Verified, Kit Contribution | Ordered group products of Rule 30 rows: exact width growth and no conserved finite-width sequence | Let $G$ be any group, commutative or not |
| 2026-12-15 | `R30-20261215-493797` | Lean Verified | Human Verified, Kit Contribution | How far is the left edge of Rule 30? A window tells its position | For the singleton let $s$ be the later start of two equal length-$n$ words in (center, center OR east) |
| 2026-12-15 | `R30-20261215-04e5cf` | Lean Verified | Human Verified, Kit Contribution | The exact least period of a westward predecessor tail in Rule 30 | Rule 30 is left-permutive, so a row is recovered westward from the next row and two boundary cells |
| 2026-12-16 | `R30-20261216-f97995` | Lean Verified | Human Verified, Kit Contribution | Which elementary rules can a local observation of Rule 30 follow? | **Problem 1, partial result.** Which elementary cellular automata can be read out of Rule 30 by an arbitrary nonconstant local binary table? We allow windows of any width, positive |
| 2026-12-17 | `R30-20261217-bb9fbb` | Lean Verified | Human Verified, Kit Contribution | Black pairs along right-edge append chains of Rule 30 | For every append chain $(n, y, z)$ of Trevor Cappallo's right-edge construction, every age $t$ and every width $w$, the matched enlarged interior prefix of the black-pair field of  |
| 2026-12-17 | `R30-20261217-eab5b1` | Lean Verified | Human Verified, Kit Contribution | Decimating the exact Newton support of Rule 30 right diagonals by phase | For any finite right boundary $M$ with $x_p=0$ for $p>M$, any depth $d$ and any dyadic phase $r\in\{0,1\}^k$, the decimated right diagonal $t\mapsto R_d(2^k t+r)$ equals the evalua |
| 2026-12-17 | `R30-20261217-c14ca8` | Lean Verified | Human Verified, Kit Contribution | Universal Multi-Step Inverse-Tree Synchronization and Subadditivity for Rule 30 | For every depth $k \ge 0$, we construct universal synchronizing words for the $k$-generation 3-state minimal quotient of Rule 30's westward inverse stack with asymptotic length rat |
| 2026-12-17 | `R30-20261217-092d8e` | Lean Verified | Human Verified, Kit Contribution | Wildcard-NFA Multi-Width Layered Strip-Ladder Certificate Engine for Rule 30 | We formalize a general multi-width layered strip-ladder certificate engine driven by partial binary-slot nondeterministic finite automata (`NFA`) over sparse binary-search-tree lay |
| 2026-12-17 | `R30-20261217-5966c7` | Lean Verified | Human Verified, Kit Contribution | Six 101 maps expose a changed Rule 30 cell and nine determine the row | We give a partial result for Problem 1 |
| 2026-12-17 | `R30-20261217-89a0f5` | Lean Verified | Human Verified, Kit Contribution | Lowry’s marks for arbitrary western words in Rule 30 | This partial result for Problem 1 reads the single seed’s west outwards from site −1 |
| 2026-12-17 | `R30-20261217-c76aff` | Lean Verified | Human Verified, Kit Contribution | How many Rule 30 rows can give the same local observations? | Partial result for Problem 1 |
| 2026-12-18 | `R30-20261218-8ea6aa` | Lean Verified | Human Verified, Kit Contribution | At odd widths the blank block and any other block generate all of Rule 30’s block alphabet | For every odd $N$, let $B_N(a,b,c)$ be the middle $N$ cells after $N$ Rule 30 steps on three adjacent $N$-bit words |
| 2026-12-18 | `R30-20261218-12f8e1` | Lean Verified | Human Verified, Kit Contribution | A blank block and one other word generate every Rule 30 block at every width | Let $B_N(a,b,c)$ be the middle $N$ bits after $N$ steps of Rule 30 on three adjacent $N$-bit words |
| 2026-12-18 | `R30-20261218-0d5d17` | Lean Verified | Human Verified, Kit Contribution | One certificate for infinitely many period-2 gap words, and the swap traces it still allows | Two modules of kit pull request #727 on period 2 |
| 2026-12-18 | `R30-20261218-529c67` | Lean Verified | Human Verified, Kit Contribution | What a local pair predictor would force on Rule 30 prefix periods | For the singleton Rule 30 orbit let $2^{E(n)}$ be the least period of the first $n$ sites from the right tip |
| 2026-12-18 | `R30-20261218-3658d6` | Lean Verified | Human Verified, Kit Contribution | One center experiment identifies an entire Rule 30 right half | Partial result for Rule 30 Prize Problem 1 |
| 2026-12-19 | `R30-20261219-e06e2c` | Lean Verified | Human Verified, Kit Contribution | Second-left-edge Möbius derivative, all-horizon right-tip pair-flip kernels, and ZBL antidiagonal Gray-code laws for Rule 30 | We prove three unconditional structural theorems for Rule 30 across arbitrary configurations, the single-seed pattern, and the zero-boundary left half-line, with no periodicity ass |
| 2026-12-19 | `R30-20261219-90c2ba` | Lean Verified | Human Verified, Kit Contribution | Can Rule 30 Carry a Bit? Gliders, Domain Walls and Affine Factors | A single change to a periodic row can spread while an interface between two periodic rows travels intact |
| 2026-12-19 | `R30-20261219-6306b7` | Lean Verified | Human Verified, Kit Contribution | An exact three-cell reduction from the Rule 30 period-four pattern 0001 to the alternating wall problem | For any stream $e$, let $a$ have successive blocks $1,0,e_j,0$ and let $f_j=e_{j+1}$ |
| 2026-12-19 | `R30-20261219-562984` | Lean Verified | Human Verified, Kit Contribution | When can two snapshots of a disturbed 0001 background share a binary block code? | Change any finite nonempty set of bits in the repeating Rule 30 row $0001$ |
| 2026-12-19 | `R30-20261219-f628b7` | Lean Verified | Human Verified, Kit Contribution | Only power-of-two block widths can return on the 0001 background of Rule 30 | Can a pair of distinct length-N words containing the repeating 0001 background among their free concatenations be closed on the same grid under any positive number of Rule 30 steps |
| 2026-12-24 | `R30-20261224-81d8aa` | Lean Verified | Human Verified, Kit Contribution | All-Width, All-Lag Classification of Quadratic Local Boolean Factors of Rule 30 | We classify minimal-span Boolean sliding-block observations $\pi$ of Rule 30 on arbitrary bi-infinite rows |
| 2026-12-24 | `R30-20261224-50be59` | Lean Verified | Human Verified, Kit Contribution | How far the settled western edge reaches into a white run in Rule 30 | For Rule 30 with a leftmost black cell, count diagonals from that moving edge |
| 2026-12-24 | `R30-20261224-57f791` | Lean Verified | Human Verified | How a settled western clock limits black runs and periodic windows in Rule 30 | In Rule 30, read each row from its moving leftmost black cell, and write g(a) = ⌊log₂ a⌋ − ⌊log₂⌊log₂ a⌋⌋ |

### P1: Words / Factor Complexity / Logic / Algebra (21)

| Date | ID | Status | Tags | Title | Summary |
|---|---|---|---|---|---|
| 2026-11-11 | `R30-20261111-a0c3f4` | Lean Verified | Human Verified, Kit Contribution | Exact Predecessor Fiber Bijection for Finite Rule 30 Words and Fixed-Point Necessity for Autonomous Local Observables | We extend `Rule30LocalFactor` in core Lean 4.35.0 with the exact two-sided bijection between `Word (n + 2)` and `Word n x Word 2` (`lift` and `(step, rightTwo)`), the 4-predecessor |
| 2026-11-12 | `R30-20261112-3aa660` | Lean Verified | Human Verified, Kit Contribution | Multi-Period Return Divisibility, Integer Block-Shift Equivariance, and Spatial Periodicity Equivalence for Period-12 Travelling Waves | We extend `Rule30MovingWaves` in core Lean 4.35.0 with the exact modulo-12 divisibility characterization of co-moving return times, multi-period spacetime light-cone symbol readout |
| 2026-11-12 | `R30-20261112-df8184` | Lean Verified | Human Verified, Kit Contribution | All-Column Left-Bounded 1 0^q Exclusions on Rule30WhiteEnd, and Unconditional q >= 9 Exclusion of 0^q 1 on Rule30WhiteEndNine | We combine extensions to `Rule30WhiteEnd` and `Rule30WhiteEndNine` in core Lean 4.35.0 into a single unified submission and pull request:  1 |
| 2026-11-16 | `R30-20261116-a6dc6a` | Lean Verified | Human Verified, Kit Contribution | Universal Trace-to-Seed Bijection, Canonical Surviving Seed Family, and the {6, 10} Horizon Seed-Count Law in Rule 30 | Motivated by reviewer feedback on `R30-20261116-e149ec`, we prove the universal horizon seed-characterization and counting law for `Rule30ZeroCoastBridge.SurvivesTo` across all hor |
| 2026-11-22 | `R30-20261122-a963b5` | Lean Verified | Human Verified, Kit Contribution | A sharp seven-tick relay for Rule 30 black runs and period exclusions at every finite-left site | For every Rule 30 configuration, a run of n ≥ 9 black ticks ending in white at a site sends at least n−7 consecutive black ticks to the site two places to its right, ending in whit |
| 2026-11-24 | `R30-20261124-cacfbd` | Lean Verified | Human Verified | Two-run words 1^b 0^q in every column of rule 30: all pairs (b, q) except an explicit list of 81 | Let $x$ be a rule 30 configuration with a leftmost black cell, for example any nonzero finite configuration or the single seed |
| 2026-11-25 | `R30-20261125-8d0638` | Lean Verified | Human Verified | Every eventual period of the rule 30 centre column has transient + period ≥ 131055 | If the centre column of the single-seed rule 30 evolution is eventually periodic with period $P>0$ from time $T$, i.e |
| 2026-11-25 | `R30-20261125-3041db` | Lean Verified | Human Verified | Shift-register complexity of the rule 30 centre column: every eventual F2-linear recurrence has transient + order ≥ 65537, and no Boolean feedback of order ≤ 33 generates it from any T ≤ 82603 | The kit proves that Problem 1 is equivalent to "the centre column $c$ satisfies no eventual $\mathbb F_2$-linear recurrence" and to "no feedback shift register generates $c$" |
| 2026-11-26 | `R30-20261126-86f74a` | Lean Verified | Human Verified, Kit Contribution | Run Transitions in Every Column of Rule 30: Sharp Two-Run Cutoffs, Chosen Letter by Letter beside Kurtuluş's Windows | In core Lean 4.35.0 we extend Katip Kurtuluş's run-transition theorem for rule 30, the kit's `Rule30RunTransitions`, from the centre column of the single seed to every column of ev |
| 2026-11-26 | `R30-20261126-ed5c28` | Lean Verified | Human Verified, Kit Contribution | Fair right halves and finite wall histories in Rule 30 | In Lean 4.35.0 with Mathlib we give the exact law of the right half of a fair Rule 30 row driven through a finite boundary history |
| 2026-11-30 | `R30-20261130-5a1e53` | Lean Verified | Human Verified, Kit Contribution | How long can a Rule 30 center period with few white phases be? | Suppose the Rule 30 center column from a single black cell has period $P>0$ after any transient, and let $k$ be the number of white phases in one period |
| 2026-12-01 | `R30-20261201-453f4b` | Lean Verified | Human Verified, Kit Contribution | A deadline for distinct temporal words in the center or its right neighbor in Rule 30 | Starting from one black cell, fix any starting age T and word length n |
| 2026-12-03 | `R30-20261203-6ec89c` | Lean Verified | Human Verified, Kit Contribution | Cantor Compactness, Hedlund One-Sided Shift Rigidity, and Automorphisms of Rule 30 Constrained Starts | We introduce `Rule30TopologicalConjugacy` in core Lean 4.35.0 (with zero external dependencies and zero kernel-decided tables), closing the product-topology compactness equivalence |
| 2026-12-04 | `R30-20261204-00b982` | Lean Verified | Human Verified, Kit Contribution | Linear Feedback Shift Registers over F_2, Massey's Discrepancy Jump Bound, Berlekamp-Massey Minimality, and Linear Complexity for Rule 30 | We introduce `Rule30BerlekampMassey` in core Lean 4.35.0 (with zero external dependencies and zero kernel-decided tables), formalizing Linear Feedback Shift Registers (LFSRs) over  |
| 2026-12-16 | `R30-20261216-466f3e` | Lean Verified | Human Verified, Kit Contribution | Counting short rows in the finite cycles of Rule 30 | **Problem 1, partial structural result.** Rowland's Conjecture 1 concerns the black run at the right edge of Rule 30 |
| 2026-12-16 | `R30-20261216-e7088b` | Lean Verified | Human Verified, Kit Contribution | How period doublings exclude shifted rows of Rule 30 | **Problem 1, partial structural result.** Read the Rule 30 singleton row $r(t)$ from its right edge and form $x+2^n r(t)$ |
| 2026-12-16 | `R30-20261216-c2ffc2` | Lean Verified | Human Verified, Kit Contribution | A 16-of-32 bound for black-tailed predecessors and separated Rule 30 rows | **Problem 1, partial structural result.** Write $r(t)$ for the singleton Rule 30 row read from its right edge |
| 2026-12-17 | `R30-20261217-e6958d` | Lean Verified | Human Verified, Kit Contribution | Forced whites in Rule 30 after contact with the right-edge cut | **Problem 1, partial structural result.** Take the first $n$ bits of a Rule 30 row in the right-edge frame |
| 2026-12-18 | `R30-20261218-ff0136` | Lean Verified | Human Verified, Kit Contribution | How long must a Rule 30 seed be to generate every Boolean function? | Partial work for Rule 30 Prize Problem 1 on simultaneous readings of finite seeds |
| 2026-12-18 | `R30-20261218-0615ce` | Lean Verified | Human Verified, Kit Contribution | Single-exponential bounds on Rule 30 periods from changes and black dates | This partial result for Problem 1 bounds any positive period $P$ of the Rule 30 singleton center from any onset |
| 2026-12-18 | `R30-20261218-3d694a` | Lean Verified | Human Verified, Kit Contribution | Which 2-adic powers of Rule 30 are finite-state? | A 2-adic time shift of Rule 30 in the frame of the right tip has a finite-state implementation exactly when the time is an ordinary integer of either sign |

### P2: Entropy / Density / Capacity / Balance (26)

| Date | ID | Status | Tags | Title | Summary |
|---|---|---|---|---|---|
| 2026-11-05 | `R30-20261105-de353b` | Lean Verified | Human Verified, Kit Contribution | Complete Five-Form Energy Progression Closures and Simultaneous Problem 1 and Problem 2 Reductions in Rule30P2Bridge | We extend `Rule30P2Bridge` (Prize Problem 2) in core Lean 4.35.0 with twelve theorems completing the five-form energy progression bridge and establishing simultaneous `Problem1 and |
| 2026-11-05 | `R30-20261105-96c8b5` | Lean Verified | Human Verified, Kit Contribution | Subsequence Period Inheritance and Eliminating the Problem 2 Hypothesis from Even-Stride Progression Bridges in Rule30LeftAntiPeriod | We extend `Rule30LeftAntiPeriod` (Prize Problems 1 and 2) in core Lean 4.35.0 by proving subsequence period inheritance and eliminating the `Problem2` hypothesis from the even-stri |
| 2026-11-05 | `R30-20261105-d85aa5` | Lean Verified | Human Verified, Kit Contribution | Single-Progression Odd-Period Exclusions and Unconditional Even-Stride Energy Bridges to Problem 1 in Rule30P2Bridge | We extend `Rule30P2Bridge` (Prize Problems 1 and 2) in core Lean 4.35.0 by proving single-progression odd-period exclusions and eliminating the center-column hypothesis from all fi |
| 2026-11-05 | `R30-20261105-1e47e8` | Lean Verified | Human Verified, Kit Contribution | Stride-Division Period Reduction, 2-Adic Valuation Shell Exclusions, and Dyadic Power-of-Two Progression Bridges to Problem 1 in Rule30LeftAntiPeriod | We extend `Rule30LeftAntiPeriod` (Prize Problems 1 and 2) in core Lean 4.35.0 by proving the stride-division period reduction and showing that `HalfDensity` along dyadic power-of-t |
| 2026-11-05 | `R30-20261105-a9c984` | Lean Verified | Human Verified, Kit Contribution | Odd-Multiple Shell Exclusions and Dyadic Power-of-Two Progression Bridges to Problem 1 and Problem 2 Across All Five Energy Forms in Rule30P2Bridge | We extend `Rule30P2Bridge` (Prize Problems 1 and 2) in core Lean 4.35.0 by lifting the stride-division period reduction and dyadic power-of-two (`2^a`) progression bridges across a |
| 2026-11-05 | `R30-20261105-10645b` | Lean Verified | Human Verified, Kit Contribution | Finite-Horizon Dyadic Divisibility (2^(K+1) \| L) and Exponential Period Lower Bounds (L >= 2^(K+1)) in Rule30LeftAntiPeriod | We extend `Rule30LeftAntiPeriod` (Prize Problems 1 and 2) in core Lean 4.35.0 by proving finite-horizon dyadic divisibility (`2 ^ (K + 1) \| L`) and exponential period lower bounds |
| 2026-11-05 | `R30-20261105-f155cc` | Lean Verified | Human Verified, Kit Contribution | Finite-Horizon Dyadic Divisibility (2^(K+1) \| L) and Exponential Period Exclusions (L < 2^(K+1)) Across All Five Problem 2 Energy Forms in Rule30P2Bridge | We extend `Rule30P2Bridge` (Prize Problems 1 and 2) in core Lean 4.35.0 by proving finite-horizon dyadic divisibility (`2 ^ (K + 1) \| L`) and exponential period exclusions (`1 <=  |
| 2026-11-05 | `R30-20261105-d0a19b` | Lean Verified | Human Verified, Kit Contribution | Exact Equivalence Between (2M)-Periodicity with Stride-M Subsequence HalfDensity and M-Anti-Periodicity in Rule30LeftAntiPeriod | We extend `Rule30LeftAntiPeriod` (Prize Problems 1 and 2) in core Lean 4.35.0 by proving the converse and exact bidirectional equivalence between eventual `M`-anti-periodicity (`f  |
| 2026-11-06 | `R30-20261106-1f5267` | Lean Verified | Human Verified, Kit Contribution | Exact Equivalence Between Eventual M-Anti-Periodicity and (2M)-Periodicity with Stride-M Balance Across All Five Problem 2 Energy Forms in Rule30P2Bridge | We extend `Rule30P2Bridge` (Prize Problems 1 and 2) in core Lean 4.35.0 by lifting the exact equivalence between eventual `M`-anti-periodicity (`f (t + M) = !f t`) and eventual `(2 |
| 2026-11-06 | `R30-20261106-db8dbc` | Lean Verified | Human Verified, Kit Contribution | Stride-Division Anti-Period Reduction, Divisor-Stride HalfDensity, and the Dyadic Anti-Periodicity Tower in Rule30LeftAntiPeriod | We extend `Rule30LeftAntiPeriod` (Prize Problems 1 and 2) in core Lean 4.35.0 by proving stride-division anti-period reduction (`d * q -> q`), divisor-stride `HalfDensity` inherita |
| 2026-11-07 | `R30-20261107-03acbe` | Lean Verified | Human Verified, Kit Contribution | Depth-7 Left-Space Arrival Laws, Four-to-Seven-Column Inward Non-Periodicity, Exact 2-Anti-Periodicity and Density 1/2 of Diagonal D 8, and Canonical-Window Border Protection | We prove 12 theorems in core Lean 4.35.0 across Prize Problems 1, 2, and 3 uniting depth-7 left-space arrival profiles (`D 0 . |
| 2026-11-07 | `R30-20261107-1ddc41` | Lean Verified | Human Verified, Kit Contribution | The (D 8, D 10) Gray-Code Oscillator, Exact Boolean Gate Laws for Diagonals D 11 Through D 15, Unconditional Density 1/2 of D 14 and D 15, and 14-Column Inward Period-6 Exclusion | We prove 14 unconditional theorems in core Lean 4.35.0 establishing the closed 2-bit Gray-code oscillator formed by left diagonals `D 8` and `D 10`, the exact Boolean gate formulas |
| 2026-11-07 | `R30-20261107-f15c70` | Lean Verified | Human Verified, Kit Contribution | Boolean Gate Cascade Through Diagonal D 27, 1-Anti-Periodicity of D 23, Third All-White Reset Diagonal D 28, First 4-Anti-Periodic Diagonals D 29 and D 31, Third All-Black Shield D 30, and 30-Column I | We prove 19 unconditional theorems in core Lean 4.35.0 extending the `(D 8, D 10)` Gray-code oscillator cascade from `D 16` through `D 31`:  1 |
| 2026-11-09 | `R30-20261109-a7e128` | Lean Verified | Kit Contribution | Universal Post-White 16-State Gate Dichotomy, the 29,578-Step Seventh White Diagonal D 87866, First Odd-Parity Period-32 Doubling at D 87867, and Black-Shield Inward Non-Periodicity Through Column 87, | We prove in core Lean 4.35.0 the universal post-white 16-state gate dichotomy, the 29,578-step 16-state cascade to the seventh white diagonal `D 87866`, the first odd-parity doubli |
| 2026-11-09 | `R30-20261109-2184ee` | Lean Verified | Human Verified, Kit Contribution | Impossibility of 16-State Representation for 16-Anti-Periodic Diagonals, the 93,171-Step -- Cascade to the Seventh White Diagonal D 165748, and the Eighth White Diagonal Period-32 Doubling Dichotomy ( | We prove in core Lean 4.35.0 the general impossibility of representing any 16-anti-periodic diagonal inside the 16-state oscillator system, the 5-bit period-32 oscillator `osc5Stat |
| 2026-11-09 | `R30-20261109-3e7d57` | Lean Verified | Human Verified, Kit Contribution | The 171,049-Step ++ Cascade to the Seventh White Diagonal D 229337, Odd-Parity Period-32 Doubling at D 229338, Seventh Black Shield D 229339, and Complete Positive-D 53208 Classification | We prove in core Lean 4.35.0 the 171,049-step 16-state cascade in the `++` sub-branch (`D 53208` positive and `D 58287 = gate16_D58287_pos`, `D 58288 = true`) to the seventh white  |
| 2026-11-09 | `R30-20261109-943f77` | Lean Verified | Human Verified, Kit Contribution | Exact Left-Diagonal Retrodiction, Irreversibility of Period Doubling, the 218,679-Step -+ Cascade to D 291256, and Unconditional Four-Way Seventh White Diagonal and 87,868-Column Classification | We prove in core Lean 4.35.0 the exact left-diagonal retrodiction and period-doubling irreversibility laws, the 218,679-step `-+` cascade to the seventh white diagonal `D 291256` w |
| 2026-11-10 | `R30-20261110-7ce9b9` | Lean Verified | Human Verified, Kit Contribution | Injectivity of the Doubling-Depth Sequence d, Higher-Dyadic Invariance, Dyadic Non-Periodicity, and Unique Cube Coordinates | We prove in core Lean 4.35.0 on `Rule30ConeCube` the doubling-depth bounds `1 <= d j <= 2^(j+1)`, higher-dyadic shift invariance of `f (d j)` and `Y j`, injectivity of the doubling |
| 2026-11-12 | `R30-20261112-8b6538` | Lean Verified | Kit Contribution | Main-Diagonal D t t Identity, Exact Temporal-to-Spatial Two-Block Laws, and Spatial-Contrast Equivalence for Problem2 | We extend `Rule30TwoBlockCounts` in core Lean 4.35.0 with the main-diagonal identities connecting `center t` and its spatial neighbours `cell t (-1), cell t 1` to the left-diagonal |
| 2026-12-03 | `R30-20261203-a9d89e` | Lean Verified | Human Verified, Kit Contribution | Entropic Borders of Rule 30: Uniform 4^T Lightcone Preimages, Westward Cone Rigidity, 2^blackCount Eastern Firewall Conservation, Problem 2 Duality, and Cyclic Garden-of-Eden Collapse | We introduce `Rule30EntropicBorders` in core Lean 4.35.0 (with zero external dependencies and zero kernel-decided tables), proving exact preimage and conservation identities across |
| 2026-12-04 | `R30-20261204-a50b83` | Lean Verified | Human Verified, Kit Contribution | Hypercube Poincare Inequality, Bonami-Beckner-O'Donnell Noise Stability, Eastern OR-Collapse, and Sensitivity Bounds for Rule 30 Lightcones | We introduce `Rule30ConeNoiseStability` in core Lean 4.35.0 (with zero external dependencies and zero kernel tables), proving the multi-coordinate hypercube Poincare inequality, O' |
| 2026-12-04 | `R30-20261204-fccfb3` | Lean Verified | Kit Contribution | Alternating Diode Subcubes, Universal Sub-Maximal Cone Certificates, and Non-Monotone Minimum Sensitivity in Rule 30 | We introduce `Rule30ConeCertificates` in core Lean 4.35.0 (with zero external dependencies), proving unconditional subcube certificate bounds, alternating diode monochromatic subcu |
| 2026-12-06 | `R30-20261206-78a8e2` | Lean Verified | Kit Contribution | Null-Ray Stokes Shield Telescoping, Antithetic Western-Border Involutions, and the Anti-Center Singleton Twin for Problem 2 | We formalize `Rule30NullStokesAndTwins` in core Lean 4.35.0 (zero external dependencies, purely universally quantified theorems built directly over `Rule30Prize`, `Rule30Realizatio |
| 2026-12-06 | `R30-20261206-0b1bf0` | Lean Verified | Human Verified, Kit Contribution | Two-Dimensional Gauss-Green Shield Circulation, Cylindrical Seam Cancellation, and Block-Wall Correlations in Rule 30 | We formalize `Rule30SpacetimeCirculation` in core Lean 4.35.0 (standard axioms only, built directly over `Rule30Prize`, `Rule30Realization`, and `Rule30P2Bridge`), proving five uni |
| 2026-12-08 | `R30-20261208-d68be4` | Lean Verified | Human Verified, Kit Contribution | Additive Null Green's Functions, Western-Cone Defect Equivalences, and Tauberian Moment-Ray Laws for Rule 30 Problem 2 | We formalize `Rule30AntitheticGreenAndTauberian` in core Lean 4.35.0 (standard axioms only, built purely over `Rule30Prize`), establishing five structural Green's-function, Hardy-L |
| 2026-12-08 | `R30-20261208-f08497` | Lean Verified | Human Verified, Kit Contribution | Moving Dilations, All-Degree Polynomial and Iterated Cesaro Moments, and Multiplicative Spin-OR Factorizations for Rule 30 Problem 2 | We formalize `Rule30DilationAndHigherMoments` in core Lean 4.35.0 (standard axioms only, built purely over `Rule30Prize`), establishing five moving-dilation, all-degree polynomial  |

### P2: Left Diagonals / Rays / White-Diagonal Parity (4)

| Date | ID | Status | Tags | Title | Summary |
|---|---|---|---|---|---|
| 2026-11-08 | `R30-20261108-3dbd8a` | Lean Verified | Human Verified, Kit Contribution | The 52,806-Step 16-State Oscillator Cascade (D 400 to D 53207), the Fifth White Diagonal D 53207, Period-16 Preservation at D 53208, and the Fifth Black Shield Diagonal D 53209 | We formalize and execute in the Lean 4 kernel the 52,806-step 16-state oscillator cascade of Rule 30 from `D 400` through `D 53207`, establishing uniform eventual 16-periodicity ac |
| 2026-11-09 | `R30-20261109-4a5680` | Lean Verified | Human Verified, Kit Contribution | Universal L-to-2L Product-Oscillator Extension Functor, All-Parity Post-White Black Shield, and Asymmetric Left-Right Wavefront Radiation vs. Decay | We prove 12 universal theorems in core Lean 4.35.0 across `Rule30LeftAntiPeriod` and `Rule30LightCone` establishing the general `L -> 2L` product-oscillator extension functor, the  |
| 2026-12-06 | `R30-20261206-0307c3` | Lean Verified | Human Verified | Exact parity patterns of white-pair crossings on rays to the Rule 30 center | On a ray ending at tick n in the physical center of the one-black-cell Rule 30 evolution, count the adjacent white pairs crossed from a locally determined western sampling point th |
| 2026-12-22 | `R30-20261222-2ca285` | Lean Verified | Human Verified, Kit Contribution | Testing Rule 30 center balance with spin products of order four and higher | For the singleton Rule 30 orbit, let $s_t=1-2c_t$ be the center spin |

### P2: Other Density & Frequency Results (6)

| Date | ID | Status | Tags | Title | Summary |
|---|---|---|---|---|---|
| 2026-11-06 | `R30-20261106-a3a8bd` | Lean Verified | Human Verified, Kit Contribution | Multi-Step whiteCount Growth Bounds, Relative Period Scaling, and Permanent D 1 / D 2 Separation in Rule30LeftReset | We extend `Rule30LeftReset` (Prize Problem 2) in core Lean 4.35.0 by proving multi-step relative growth bounds on `whiteCount`, relative period scaling across `2 * d` left diagonal |
| 2026-11-10 | `R30-20261110-f8556a` | Lean Verified | Human Verified, Kit Contribution | Exact Threshold Boundary Inversion, Two-Variable Monotonicity of Q, and One-Lipschitz Monotonicity of the Period Bound B | We prove in core Lean 4.35.0 on `Rule30RecordCharge` the exact threshold boundary inversion laws for the record-counting function `Q nu d`, two-variable monotonicity and 1-Lipschit |
| 2026-12-03 | `R30-20261203-e4e3e8` | Lean Verified | Human Verified, Kit Contribution | Dirichlet Series, Dynamical Zeta Orbit Laws, Mersenne Ring Shifts, and 2-Adic Euler-Fermat Periodicity for Rule 30 | We introduce `Rule30DirichletZeta` in core Lean 4.35.0 (with zero external dependencies and zero kernel-decided tables), uniting formal Dirichlet series, Artin-Mazur dynamical zeta |
| 2026-12-04 | `R30-20261204-3c2454` | Lean Verified | Human Verified, Kit Contribution | Walsh-Hadamard Spectral Borders, Parseval-PoincarÃ© Conservation, Sharp 2^t Cone Nonlinearity, and Character Uniformity for Rule 30 | We introduce `Rule30WalshFourier` in core Lean 4.35.0 (with zero external dependencies), establishing the Walsh-Hadamard spectral algebra of Rule 30 lightcones, Parseval-PoincarÃ©  |
| 2026-12-21 | `R30-20261221-36579a` | Lean Verified | Human Verified, Kit Contribution | Bias Contraction, Markov Non-Preservation, Half-Line Equilibration, and Doob L^2 Bounds for Rule 30 | We prove three families of unconditional probabilistic partial results for Rule 30 on biased i.i.d |
| 2026-12-23 | `R30-20261223-42a553` | Lean Verified | Human Verified, Kit Contribution | Markov Measures of Every Order under the Iterates of Rule 30 | Take a shift-invariant measure of full support on the two-sided 0-1 sequences that is Markov of order $m$, and apply $k$ steps of Rule 30 |

### P2: Runs / Gaps / Recurrence / Lower Counts (20)

| Date | ID | Status | Tags | Title | Summary |
|---|---|---|---|---|---|
| 2026-11-06 | `R30-20261106-2b2509` | Lean Verified | Human Verified, Kit Contribution | Unconditional 2-Block and Spatial-Temporal Conservation Identities, Problem 2 Equivalences, and the 10^8-Step Rule 30 Trajectory | We present a standalone machine-checked Lean 4 formalization of unconditional 2-block and spatial-temporal conservation laws, bidirectional Problem 2 equivalences, and a 100-millio |
| 2026-11-06 | `R30-20261106-2b31c4` | Lean Verified | Human Verified, Kit Contribution | Sub-Linear Center Transition Existence, Falling-Edge Extraction, and Column-(-1) Black-Cell Forcing in Rule30SettledBarrierEffective | We extend `Rule30SettledBarrierEffective` (Prize Problem 2) in core Lean 4.35.0 by proving sub-linear window existence of adjacent center transitions (`center (a + k + 1) != center |
| 2026-11-08 | `R30-20261108-b1819c` | Lean Verified | Kit Contribution | Post-D 400 Sixteen-State Oscillator Cascade, Fourth All-Black Shield D 401, Even-Parity White-Diagonal Law, and Zero-Gap All-Period 384-Column Inward Non-Periodicity | We extend the autonomous left-diagonal oscillator hierarchy past the fourth white diagonal D 399 = false into the 16-state regime governed by osc4State t = (osc3State t, D 400 t) a |
| 2026-11-10 | `R30-20261110-21dc25` | Lean Verified | Human Verified, Kit Contribution | Run-end source observables: a temporal density bound and eight-time recovery | Let $c,r,s,u$ be binary column streams satisfying the Rule 30 updates of $r$ and $s$ |
| 2026-11-10 | `R30-20261110-d209de` | Lean Verified | Human Verified, Kit Contribution | Trivial Source-Energy Bounds, the Direct Source-Energy van der Corput Inequality, and Equivalence of Source-Energy and Total-Energy Small-O Conditions for Problem 2 | We prove in core Lean 4.35.0 on `Rule30SourceEnergy` the sharp trivial upper bound `Esrc n <= 2^n * n^2`, the direct source-energy van der Corput dyadic discrepancy inequality, and |
| 2026-11-10 | `R30-20261110-2ad8f0` | Lean Verified | Human Verified, Kit Contribution | Shifted Cylinder Law for White-Center White-Right Times, Disjoint Cylinder Decomposition, and Block Counting Laws on I_H | We prove in core Lean 4.35.0 on `Rule30CenterCylinders` the shifted cylinder characterization for white-center, white-right times (`x t 0 = false /\ x t 1 = false`), the disjoint d |
| 2026-11-12 | `R30-20261112-e26559` | Lean Verified | Human Verified, Kit Contribution | Bitwise Complement Duality, Second-Coordinate Marginals, and Incoming-Black Problem 2 Equivalences for Two-Block Transition Counts | We extend `Rule30TwoBlockCounts` in core Lean 4.35.0 with bitwise complement duality across all four temporal 2-block counts, zero-coordinate and second-coordinate marginal decompo |
| 2026-11-18 | `R30-20261118-e6618f` | Lean Verified | Human Verified, Kit Contribution | Unconditional 2-Block & 3-Block Conservation Laws, Cross-Cone Left-Shielding, 4-to-8 Palindrome Reconstruction, and the 8x10^8-Step Rule 30 Trajectory | We present a 100% standalone, machine-checked Lean 4 formalization of unconditional 2-block and 3-block conservation laws, cross-cone left-shielding identities, the 4-to-8 Palindro |
| 2026-11-22 | `R30-20261122-32dbbe` | Lean Verified | Human Verified, Kit Contribution | A four-observation bound for white gaps in Rule 30 | Group consecutive center-observation times in disjoint blocks of four |
| 2026-11-23 | `R30-20261123-b2be99` | Lean Verified | Human Verified, Kit Contribution | An exact polygon for the black-cell and run-end counts at one site of Rule 30 | Watch one site of any Rule 30 history for T ticks |
| 2026-11-26 | `R30-20261126-19e94d` | Lean Verified | Human Verified | In every column of every rule 30 configuration with a leftmost black cell, white runs are at most linear, both colours recur in every window [a, 2a+d+2], and both colour counts grow at least like log2 | Let $x:\mathbb Z\to\{0,1\}$ be any rule 30 configuration with a leftmost black cell $lo$ (this includes every nonzero finite configuration and the single seed), let $i$ be any colu |
| 2026-11-26 | `R30-20261126-88998c` | Lean Verified | Human Verified | Every column of every rule 30 configuration with a leftmost black cell has at least log_{8/5} N - O(log(D+2)) black cells before time N | Let $x:\mathbb Z\to\{0,1\}$ be a rule 30 configuration with a leftmost black cell $lo$ ($x(lo)=1$, $x(p)=0$ for $p<lo$) |
| 2026-11-30 | `R30-20261130-1571d3` | Lean Verified | Human Verified, Kit Contribution | Bonds approaching the upper corner of Rule 30's density pentagon together must be spaced by a multiple of 31, and a bounded deficit fixes the whole left half to one 155-column film | At a site j of any full-line Rule 30 history, count in the first n ticks the black cells C(n) at j and the run ends A(n), a black at j beside a white at j + 1 |
| 2026-11-30 | `R30-20261130-54b633` | Lean Verified | Human Verified, Kit Contribution | Bounded count errors throughout the interior of Rule 30's density pentagon, from any prescribed right half | This entry concerns controlled histories, in which the left half of the initial row is chosen; it makes no claim about the single seed |
| 2026-12-02 | `R30-20261202-fc86a2` | Lean Verified | Human Verified, Kit Contribution | The Sharp Three-Fifths Bulk Density Bound for Rule 30 | For every full-line Rule 30 evolution and every stationary rectangle of width K and height N, let B count its black cells |
| 2026-12-03 | `R30-20261203-56f3f2` | Lean Verified | Human Verified, Kit Contribution | De Bruijn Eulerian Shift-Balance, Universal Cut-Set Flows, Remainder-Free Run Spectra, and Spatial Preimage Uniformity for Rule 30 | We introduce `Rule30DeBruijnFlow` in core Lean 4.35.0 (with zero external dependencies and zero kernel-decided tables), establishing universal order-`k` de Bruijn flow conservation |
| 2026-12-06 | `R30-20261206-a648df` | Lean Verified | Human Verified | Which western white gaps reach the Rule 30 center? | For the infinite Rule 30 automaton started from one black cell, trace a white gap through its erosion |
| 2026-12-22 | `R30-20261222-0adf31` | Lean Verified | Human Verified, Kit Contribution | Which Rule 30 columns could satisfy a quadratic equation? | For the Rule 30 singleton, fix a site $i$ and starting age $S$ |
| 2026-12-24 | `R30-20261224-00ce85` | Lean Verified | Human Verified | Accelerated Period Transfer and Logarithmic Margins for Rule 30 Center Runs | We prove unconditional logarithmic improvements at the three-fifths black-run erosion slope and in the western band window for Rule 30 without finite graph certificates |
| 2026-12-24 | `R30-20261224-709648` | Lean Verified | Human Verified | Uniform Entropy Contraction Strictly Below Lambda Across All Positive Time Gaps for Rule 30 | Let $X$ be the non-synchronizing subshift of Rule 30 (bi-infinite binary rows avoiding $0\,1^{3k+1}\,0$) and let $\lambda \approx 1.69562077$ be the unique positive real root of $\ |

### P3: Apex / Automaton / Language Complexity (22)

| Date | ID | Status | Tags | Title | Summary |
|---|---|---|---|---|---|
| 2026-11-15 | `R30-20261115-043275` | Lean Verified | Human Verified | A One-Tape Turing Machine for the Rule 30 Center Column in Quadratic Time | In the kit's reference model for Problem 3 (`Rule30Problem3.Machine`: a deterministic one-tape Turing machine reading the binary digits of $n$), there are a machine $M$ and a const |
| 2026-11-24 | `R30-20261124-ebc2b3` | Lean Verified | Human Verified | State lower bounds for every finite automaton computing the rule 30 centre bit from the base-2 or base-3 digits of n | Problem 3 asks whether computing the centre bit $c(n)$ needs about $n$ steps |
| 2026-11-25 | `R30-20261125-742d30` | Lean Verified | Human Verified | Every weighted automaton (linear representation over F2 or Q) computing the rule 30 centre bit from the binary digits of n has dimension ≥ 511 | A linear representation of dimension $d$ over a field $K$ (a weighted automaton) is $u, v\in K^d$ and $M_0, M_1\in K^{d\times d}$ |
| 2026-11-26 | `R30-20261126-544d72` | Lean Verified | Human Verified | No finite automaton reading the initial row computes the rule 30 light-cone apex, and S states fail on rows of length 12S + 19 (core Lean) | For an odd-length initial row $w$ of length $2t+1$, let $\mathrm{apex}(w)$ be the single cell left after $t$ steps of rule 30 on the shrinking light-cone triangle |
| 2026-11-26 | `R30-20261126-4cf921` | Lean Verified | Human Verified | The rule 30 apex language is not regular (either reading direction); hence no one-tape TM decides it in time o(n log n) and no offline TM in space o(log log n) | For an odd-length initial row $w$ of length $2t+1$, let $\mathrm{apex}(w)$ be the single cell left after $t$ steps of rule 30 (new[p] = old[p-1] xor (old[p] or old[p+1])) on the sh |
| 2026-11-26 | `R30-20261126-e43eb8` | Lean Verified | Human Verified | The rule 30 apex language is not context-free | For an odd-length initial row $w$ of length $2t+1$, let $\mathrm{apex}(w)$ be the single cell left after $t$ steps of rule 30 on the shrinking light-cone triangle, and let `apexLan |
| 2026-11-26 | `R30-20261126-94c796` | Lean Verified | Human Verified | Any context-free grammar agreeing with the rule 30 apex language up to length M has pumping constant p with log2 M < 2p + 4, and the pumping/cone method cannot do better than black runs allow | Let apexLang be the set of odd-length initial rows $w$ whose rule 30 light-cone apex (the single cell left after $(\|w\|-1)/2$ steps) is black |
| 2026-11-28 | `R30-20261128-a7bb4f` | Lean Verified | Human Verified | A quadratic lower bound on automaton states for Rule 30's light-cone apex, with the initial row as input | Problem 3, partial result, in the row-as-input model of catalog R30-20261126-544d72: the input is an odd-length initial row `w` of length `2t + 1`, read left to right by a determin |
| 2026-12-01 | `R30-20261201-8b4ba1` | Lean Verified | Human Verified, Kit Contribution | Context-free families of Rule 30 singleton rows are finite | Let $w_t = R_0(t)R_1(t)\cdots R_{2t}(t)$ be row $t$ of rule 30 from one black cell, read from its right edge ($R_j(t)$ is the cell at $t-j$, the kit's `R j t`) |
| 2026-12-01 | `R30-20261201-d2b3b0` | Lean Verified | Human Verified, Kit Contribution | Full-Cone Bitwise RAM Encoding, Periodic Discrepancy Collapse, LSB-First 2-Automatic Turing Compiler, and Thue-Morse Separation | We connect `Rule30Prize`, `Rule30Problem3`, and `Rule30Problem3Bounds` in core Lean 4.35.0 through four unconditional results without problem-wrapping restatements:  1 |
| 2026-12-04 | `R30-20261204-433248` | Lean Verified | Human Verified, Kit Contribution | Chiral Lightcone Closing Borders, Exact 2^(-t) Eastern Influence, Straight-Line Boolean Circuits, and Logarithmic Depth Bounds for Rule 30 | We introduce `Rule30ChiralConeCircuits` in core Lean 4.35.0 (with zero external dependencies), proving the exact chiral closing-border law on Rule 30 lightcones, exact `2 ^ (2 * t  |
| 2026-12-04 | `R30-20261204-a7d733` | Lean Verified | Human Verified, Kit Contribution | Virgin-Blank Phase Horizons, Quadratic Reversal Runtime Bounds, and Square-Root Head-Reversal Lower Bounds for Rule 30 | We introduce `Rule30VirginBlankHorizons` in core Lean 4.35.0 (with zero external dependencies), proving virgin-blank phase horizons under arbitrary tape overwrites, unconditional q |
| 2026-12-05 | `R30-20261205-550c8b` | Lean Verified | Human Verified, Kit Contribution | Read-Only Blank Penetration Horizons, Quadratic Mutation-Runtime Bounds, and Square-Root Mutation Lower Bounds for Problem 3 | We formalize `Rule30MutationHorizons` in core Lean 4.35.0 (zero external dependencies, purely universally quantified theorems with zero finite `decide` checks), extending `Rule30Re |
| 2026-12-07 | `R30-20261207-178ed3` | Lean Verified | Kit Contribution | Crossing-Sequence, Chiral Move, Tape-Mutation, and Head-Turn Complexity Equivalences for Rule 30 Problem 3 | We formalize `Rule30CrossingAndChiralEquivalences` in core Lean 4.35.0 (standard axioms only, built purely over `Rule30Problem3`), establishing five foundational one-tape Turing ma |
| 2026-12-08 | `R30-20261208-eb1931` | Lean Verified | Human Verified | Unconditional Dyadic Step, Head-Excursion, Myhill-Nerode Prefix-State, and Two-Way Hennie Fooling-Set Lower Bounds for Rule 30 Problem 3 | We formalize `Rule30DyadicFoolingAndUniformBounds` in core Lean 4.35.0 (standard axioms only, built purely over `Rule30Window` and `Rule30Problem3`), establishing five unconditiona |
| 2026-12-09 | `R30-20261209-3a3dbe` | Lean Verified | Human Verified, Kit Contribution | In-Place Binary-to-Radix-b Short-Division Compilers and All-Base Automaticity Exclusions under Rule 30 Problem 3 | We formalize `Rule30UniversalRadixAutomaticity` in core Lean 4.35.0 (standard axioms only, importing only `Rule30Problem3`), constructing an in-place 3-symbol binary-to-radix-`b` E |
| 2026-12-17 | `R30-20261217-6bdc22` | Lean Verified | Human Verified | Reading a Rule 30 row from right to left: exact Myhill-Nerode classes of the light-cone apex and a quadratic state bound | For an odd row $w$, let $\mathrm{apex}(w)$ be the cell left after $(\|w\|-1)/2$ steps of rule 30 on the shrinking light-cone triangle (`apex_cell` ties it to the kit's `cell`) |
| 2026-12-18 | `R30-20261218-b6659a` | Lean Verified | Human Verified | Beyond the quadratic barrier: left-to-right automata computing the rule 30 light-cone apex need more than c N^2 states for every c | In the row-as-input model of R30-20261126-544d72, a DFA reads an odd initial row from left to right and outputs its rule 30 light-cone apex |
| 2026-12-20 | `R30-20261220-56d87b` | Lean Verified | Human Verified, Kit Contribution | Rule 30 light-cone apex: anti-diagonal transducer, period-2 wall rank bound, and zero-diagonal solitons | We prove three unconditional structural results on the Rule 30 light-cone apex `evol x N 0` (`Rule30Realization.evol`), building directly on the kit's eastern closing-border and OR |
| 2026-12-21 | `R30-20261221-3883ec` | Lean Verified | Human Verified, Kit Contribution | All-width left-permutive Boolean factors of Rule 30: width-3 classification, descent, and complete lag-1 classification | We prove classification and descent theorems for minimal-span left-permutive Boolean sliding-block observations $(\pi_Q(x))_i = x_i \oplus Q(x_{i+1}, \dots, x_{i+w-1})$ on bi-infin |
| 2026-12-23 | `R30-20261223-cbcee6` | Lean Verified | Human Verified, Kit Contribution | All-Width, All-Lag Classification of Permutive Boolean Local Factors of Rule 30 | We establish an all-width ($w \ge 2$), all-lag ($k \ge 1$) classification of minimal-span permutive (left-, right-, or bi-permutive) Boolean sliding-block local factors of Rule 30  |
| 2026-12-24 | `R30-20261224-6b34ca` | Lean Verified | Human Verified, Kit Contribution | Christol's Theorem in Core Lean and Conditional Transcendence of the Rule 30 Center | The kit's `equivalents/Rule30Equivalents/Christol.lean` library proves Christol's equivalence in both directions for every prime $p$ (with center consequences alongside `equivalent |

### P3: Other Computational Bounds (8)

| Date | ID | Status | Tags | Title | Summary |
|---|---|---|---|---|---|
| 2026-11-05 | `R30-20261105-6329b2` | Lean Verified | Human Verified | Two-Step Light-Cone Locality on Cells <= 1, Unconditional 2-Step Exclusion, and 3-Step Lower Bound in Rule30Problem3 | We extend `Rule30Problem3` (Prize Problem 3) in core Lean 4.35.0 with twelve theorems establishing 2-step light-cone locality on cells `i <= 1` and unconditional 2-step exclusion f |
| 2026-11-06 | `R30-20261106-719e59` | Lean Verified | Human Verified, Kit Contribution | Constructive Leftmost-Leaf Surjectivity and Exact 2^b Possibility-Space Bijection Across the Space-Time Block Grid in Rule30LightCone | We extend `Rule30LightCone` (Prize Problem 3, the Williams / Cook-Mertz space-time block tree) in core Lean 4.35.0 by proving constructive leftmost-leaf surjectivity and exact `2 ^ |
| 2026-11-07 | `R30-20261107-4808ae` | Lean Verified | Human Verified, Kit Contribution | Three-Bit Gate and Multiplexer Cascade D 46..D 52, Block-8 Balance of D 48/50/51, Four-Anti-Periodicity of D 52, and Unconditional HalfDensity on D 48, D 50, D 51, and D 52 | We prove 16 unconditional theorems in core Lean 4.35.0 extending the 3-bit period-8 oscillator cascade through `D 52`, identifying three new non-anti-periodic 2-to-1 multiplexers ( |
| 2026-11-08 | `R30-20261108-0cdfed` | Lean Verified | Kit Contribution | Eight-State Cascade Closure Criterion, Exact 370-Step Horizon to the Fourth White Diagonal D 399, and Four-Bit Period-16 Bit-Addition at D 400 | We prove 16 unconditional non-wrapper theorems in core Lean 4.35.0 establishing the general closure criterion for when the Rule 30 left-diagonal cascade stays inside the 8-state pe |
| 2026-12-21 | `R30-20261221-946c93` | Lean Verified | Human Verified, Kit Contribution | All-width exclusion of right-permutive and bipermutive Boolean factors of Rule 30 | We prove the all-width ($w \ge 2$), all-lag ($k \ge 1$) exclusion of right-permutive and bipermutive Boolean sliding-block factors of Rule 30 (`Rule30Realization.evol`), without co |
| 2026-12-23 | `R30-20261223-235349` | Lean Verified | Human Verified, Kit Contribution | Uniform Cylinder Balance, Global Surjectivity, and Periodic-Fiber Periodicity of Rule 30 Local Factors | We prove three structural rigidity properties for every nonconstant unit-stride Boolean sliding-block observation $P : \{0, 1\}^w \to \{0, 1\}$ ($w \ge 1$) of Rule 30 satisfying th |
| 2026-12-23 | `R30-20261223-4b2867` | Lean Verified | Human Verified, Kit Contribution | Alternating Pullback and Deck-Map Rigidity for Right-Closing Factors of Rule 30 | We prove finite-window alternating backward rigidity and deck-map rigidity theorems for right-closing unit-stride Boolean sliding-block observations $P : \{0, 1\}^w \to \{0, 1\}$ o |
| 2026-12-23 | `R30-20261223-7cf466` | Lean Verified | Human Verified, Kit Contribution | Canonical Factor Span Width, One-Step Fiber Non-Constancy, and Reversed-Order Failure for Rule 30 | We establish three structural properties of canonical Rule 30 factor composites $H \circ F^m$ and one-step preimage fibers on bi-infinite binary configurations $\{0, 1\}^{\mathbb{Z |

### P3: Query / Decision-Tree / Sensitivity (4)

| Date | ID | Status | Tags | Title | Summary |
|---|---|---|---|---|---|
| 2026-11-05 | `R30-20261105-8db6a9` | Lean Verified | Human Verified, Kit Contribution | White-Cone Propagation, Lower-Triangular Right-Block Independence, and Right-Parent Pivot Sensitivity in Rule30LightCone | We extend `Rule30LightCone` (Prize Problem 3, the Williams / Cook-Mertz space-time block tree) in core Lean 4.35.0 with universal laws for white light-cone propagation and the lowe |
| 2026-11-05 | `R30-20261105-f9214a` | Lean Verified | Human Verified, Kit Contribution | Multi-Level Rightmost Leaf-Block Sensitivity, Uniqueness Across White Cones, and Center-Cone Boundary Flips in Rule30LightCone | We extend `Rule30LightCone` (Prize Problem 3, the Williams / Cook-Mertz space-time block tree) in core Lean 4.35.0 to arbitrary tree height `m` on the rightmost leaf block `block b |
| 2026-11-05 | `R30-20261105-9e138d` | Lean Verified | Human Verified, Kit Contribution | Arbitrary-Block-Index Leftmost and Rightmost Ancestor Leaf Sensitivity, Injectivity, and Uniqueness Across the Space-Time Grid in Rule30LightCone | We generalize the multi-level space-time block-tree sensitivity and injectivity theorems in `Rule30LightCone` (Prize Problem 3) in core Lean 4.35.0 from the origin block `k = 0` to |
| 2026-12-01 | `R30-20261201-a18199` | Lean Verified | Human Verified, Kit Contribution | Eight possible date classes for eastern boundary influence in Rule 30 | For each $n\ge50$, retain the single-black seed at all sites $j<n$ and allow arbitrary changes to the initial cells at $j\ge n$ |

### P3: Turing Machine / Crossing / Dyadic Bounds (16)

| Date | ID | Status | Tags | Title | Summary |
|---|---|---|---|---|---|
| 2026-11-05 | `R30-20261105-c6874e` | Lean Verified | Human Verified | General Function Complexity Hierarchy: Polylogarithmic, Sublinear, and Half-Linear Machine Constructions and Aperiodicity Transfers for Arbitrary Boolean Sequences in Rule30Problem3Bounds | We generalize the Turing-machine complexity-to-aperiodicity bridges in `Rule30Problem3Bounds` (Prize Problem 3) in core Lean 4.35.0 from the specific sequence `center` to arbitrary |
| 2026-11-05 | `R30-20261105-4b74be` | Lean Verified | Human Verified | General Function Complexity Hierarchy: Polylogarithmic, Sublinear, and Half-Linear Machine Constructions and Aperiodicity Transfers for Arbitrary Boolean Sequences in Rule30Problem3Bounds | We generalize the Turing-machine complexity-to-aperiodicity bridges in `Rule30Problem3Bounds` (Prize Problem 3) in core Lean 4.35.0 from the specific sequence `center` to arbitrary |
| 2026-11-06 | `R30-20261106-8fafce` | Lean Verified | Human Verified, Kit Contribution | Canonical-Window Step and RightSpan Lower Bounds from Period-2^k Exclusion, 2^k-Anti-Periodicity, and Problem 1 in Rule30Problem3Bounds | We extend `Rule30Problem3Bounds` (Prize Problem 3) in core Lean 4.35.0 by proving canonical-window (`[2 ^ (k - 1), 2 ^ (k - 1) + 2 ^ k)`) step-count and `RightSpan` lower bounds fr |
| 2026-11-11 | `R30-20261111-150836` | Lean Verified | Kit Contribution | Closed Causal-Box Autonomy, Strict Causal-State Injectivity Before Halting, and Round-Trip Write-Read Lower Bounds for Problem 3 | We extend `Rule30Problem3` in core Lean 4.35.0 with two-sided causal-speed bounds, closed causal-box autonomy and write invariance, eternal loop trapping and strict causal-state in |
| 2026-12-03 | `R30-20261203-44e12d` | Lean Verified | Human Verified, Kit Contribution | One-Tape Turing Combinators, Problem 3 Reductions to Black-Count Parity, and Dyadic Shell Bounds | We introduce `Rule30TuringReductions` in core Lean 4.35.0 (with zero external dependencies, zero restated imports, and zero kernel-decided tables), constructing three explicit one- |
| 2026-12-03 | `R30-20261203-9875c8` | Lean Verified | Human Verified, Kit Contribution | One-Tape Crossing Sequences for Rule 30: Cut-Crossing Conservation, Hennie Cut-and-Paste Splicing, Fooling-Set Lower Bounds, and Every-Cut Residue Activity | We introduce `Rule30CrossingSequences` in core Lean 4.35.0 (with zero external dependencies and zero kernel-decided tables), developing Hennie (1965) crossing-sequence theory for d |
| 2026-12-04 | `R30-20261204-c23111` | Lean Verified | Human Verified, Kit Contribution | Confined-Window Space-Time Bounds, Stationary Dwell Caps, Never-Left Logarithmic Compression, and Left-Move Necessity for Rule 30 | We introduce `Rule30SpaceAndLoops` in core Lean 4.35.0 (with zero external dependencies and zero kernel tables), proving confined-window space-time halting bounds, stationary dwell |
| 2026-12-04 | `R30-20261204-2fb2cf` | Lean Verified | Human Verified, Kit Contribution | Tape-Mutation Complexity, One-Tape Reversal-Space-Time Bounds, Bennett Reversibility, and Logarithmic Read-Only Collapse for Rule 30 | We introduce `Rule30ReversalsAndMutations` in core Lean 4.35.0 (with zero external dependencies), formalizing tape-mutation complexity, one-tape reversal-space-time bounds, Bennett |
| 2026-12-05 | `R30-20261205-73f857` | Lean Verified | Human Verified, Kit Contribution | Distinct Dirty-Cell Horizons, Exponential Workspace-State Bounds, and Logarithmic Workspace Lower Bounds for Problem 3 | We formalize `Rule30DirtyCellHorizons` in core Lean 4.35.0 (zero external dependencies, purely universally quantified theorems with zero finite `decide` checks), bounding halting o |
| 2026-12-06 | `R30-20261206-23d75c` | Lean Verified | Human Verified, Kit Contribution | Chiral Head-Move Decomposition, Linear Virgin-Blank Horizons, and Super-Linear Move Lower Bounds for Problem 3 | We formalize `Rule30ChiralMoveBounds` in core Lean 4.35.0 (standard axioms only, built over `Rule30Prize`, `Rule30Problem3`, `Rule30Problem3Bounds`, and `Rule30ReversalsAndMutation |
| 2026-12-06 | `R30-20261206-8c0c5d` | Lean Verified | Human Verified, Kit Contribution | Exact Complexity Equivalences for Rule 30 Problem 3: Non-Stationary Moves, Dyadic Bit-Length Windows, Cesaro Envelopes, and Write-Span Products | We formalize `Rule30Problem3Equivalences` in core Lean 4.35.0 (standard axioms only, built over `Rule30Prize`, `Rule30Problem3`, and `Rule30Problem3Bounds`), establishing five univ |
| 2026-12-08 | `R30-20261208-727d74` | Lean Verified | Human Verified, Kit Contribution | One-Tape Hartmanis-Stearns Linear Speedup, Unit-Slope Collapse, and Quantifier Equivalences for Rule 30 Problem 3 | We formalize `Rule30LinearSpeedup` in core Lean 4.35.0 (standard axioms only, built purely over `Rule30Prize` and `Rule30Problem3`), proving one-tape Hartmanis-Stearns block-compre |
| 2026-12-14 | `R30-20261214-d7f756` | Lean Verified | - | All-Scale Uniform Step Characterizations, Sharp Prefix-Lookup Machines, and Multi-Cut Crossing Bounds under Rule 30 Problem 3 | For every dyadic scale $k \ge 1$ and Boolean sequence $f : \mathbb{N} \to \mathrm{Bool}$, if every residue class $r < 2^k$ takes both values among $\{c \cdot 2^k + r \mid c \ge 1\} |
| 2026-12-16 | `R30-20261216-b19f7b` | Lean Verified | Human Verified, Kit Contribution | Eastward Column and Bond Complexity Propagation, Western Column Reduction, and Constant-Time Light-Cone Diagonals under Rule 30 Problem 3 | We formalize 2D spacetime complexity transfers across vertical columns, spatial bonds, and light-cone diagonals of single-seed Rule 30 on `Rule30Problem3.Machine` (Lean 4.35.0, sta |
| 2026-12-18 | `R30-20261218-6bec10` | Lean Verified | Human Verified, Kit Contribution | Affine-Stride Resampling, Sub-Luminal Worldline Complexity Propagation, Western Spine Collapse, and Velocity Complexity Trichotomy in Rule 30 | We formalize one-tape Turing-machine complexity transfers across affine time strides and rational-slope Rule 30 worldlines on `Rule30Problem3.Machine` (Lean 4.35.0, standard axioms |
| 2026-12-22 | `R30-20261222-113a4a` | Lean Verified | Human Verified, Kit Contribution | Reading the center from two separated columns in Rule 30 | For every Rule 30 orbit, integer base $b\ge2$ and fixed sites $i<j$, if the time traces at $i,j$ are both $b$-automatic, every fixed trace at $x\le j$ is $b$-automatic (`Rule30Subm |

## 3. Notable Disproofs & Non-Human-Verified Submissions

- `R30-20261022-920c1b` (P1, 2026-10-22, ['Human Verified', 'Kit Contribution']): **Rule 210 beside the period-2 clock: the one-sided question is false and the left half is linear**
- `R30-20261103-1c93e6` (P2, 2026-11-03, ['Human Verified', 'Kit Contribution']): **Exact Bounded whiteCount Witnesses and Sub-Linear Window Existence of Both Center Colors in Rule30SettledBarrierEffective**
- `R30-20261103-462dc9` (P2, 2026-11-03, ['Human Verified', 'Kit Contribution']): **Single-Pair Parity Obstruction for White Center Runs and Constant-Diagonal Barriers in Rule30SettledBarrier**
- `R30-20261106-2b31c4` (P2, 2026-11-06, ['Human Verified', 'Kit Contribution']): **Sub-Linear Center Transition Existence, Falling-Edge Extraction, and Column-(-1) Black-Cell Forcing in Rule30SettledBarrierEffective**
- `R30-20261110-2eb8e7` (P1, 2026-11-10, ['Kit Contribution']): **AbsorptionT t001 Is False: a Period-15 Trap for 001, after lhallee/rule30-open**
- `R30-20261110-d6f07f` (P1, 2026-11-10, ['Human Verified', 'Kit Contribution']): **No Ranking Through a Recognizable Statistic: The Kit's Ranking Barriers for Period Two Extended to Finite-Monoid Images, and Two Rows That Defeat Every Width-Bounded Rank**
- `R30-20261110-497a64` (P1, 2026-11-10, ['Human Verified', 'Kit Contribution']): **Unrestricted Tail Closing Fails on the Constrained Class of the Zero-Boundary Left Half: Three Eventually Periodic Rows of Rule 30**
- `R30-20261111-afef48` (P1, 2026-11-11, ['Human Verified', 'Kit Contribution']): **Shifted Width-Bounded and Unbounded Wall-Automaton Ranking Barriers, and One-Step Coalescence of the Sharp Width-11 Rows 1493 and 1507**
- `R30-20261113-e00ea8` (P1, 2026-11-13, ['Human Verified', 'Kit Contribution']): **Period-31 Gate Transform Non-Spacing, NearSpaced Shift Laws, 4-Bit Controlled-Response Reductions, and Spatially 4-Periodic Counterexample Profiles Across Four Rule30 Modules**
- `R30-20261123-98c017` (P1, 2026-11-23, ['Human Verified', 'Kit Contribution']): **Rule 30 Single-Interval Doubling Reduction, Post-Loss Cascade, Local NFA Barrier, and Off-Diagonal Source-Energy Equivalence**
- `R30-20261124-61c7cb` (P1, 2026-11-24, ['Human Verified', 'Kit Contribution']): **Arbitrarily large counterexamples to the sharp period-two mass conjectures**
- `R30-20261125-f6ca26` (P1, 2026-11-25, ['Human Verified', 'Kit Contribution']): **Sharpened 21/2 Six-Cell Strip Periodic Left-Word Barrier, Width-8 Singleton Surjectivity, and Linear 4n Left-Word Poverty of Rules 90, 150, and 210**
- `R30-20261126-6e439f` (P1, 2026-11-26, ['Human Verified', 'Kit Contribution']): **All-Width Period-5 Realizability and Barrier B1 Across the Gate-Trap Ladder (AcceptLift and AcceptLiftCore), Bounded-Seed MassDivergesLiftCore Equivalence, and Conditional Q01GapLift-to-CQ01 Upgrade**
- `R30-20261203-f82eb8` (P1, 2026-12-03, ['Human Verified', 'Kit Contribution']): **Effective Cyclic-Strip Barrier for the Rule 30 Single-Seed Left Edge**
- `R30-20261204-2aa087` (P1, 2026-12-04, ['Human Verified', 'Kit Contribution']): **Chiral Vacuum-Operator Duality, Driven-West Return Barrier, and Invertible 1-Step Transducer for Rule 30**
- `R30-20261204-371a10` (P1, 2026-12-04, ['Human Verified', 'Kit Contribution']): **Irreducible cellular-automaton barriers for Q01 and linear F_2[x] Galois deadlines**
- `R30-20261220-51a01a` (P1, 2026-12-20, ['Human Verified', 'Kit Contribution']): **Mahler degree rigidity, single-residue Rowland equivalence, window-algebra barrier, and odd-power 2-adic orbit closure for Rule 30**
- `R30-20261122-66c410` (P1, 2026-11-22, ['Human Verified']): **Finite trace horizon barrier and an eight-bit obstruction to universal gate-trap entry**
- `R30-20261218-b6659a` (P3, 2026-12-18, ['Human Verified']): **Beyond the quadratic barrier: left-to-right automata computing the rule 30 light-cone apex need more than c N^2 states for every c**
- `R30-20261207-14ee69` (P1, 2026-12-07, []): **Rule 30 emulates the shift: a hypothesis of Hudcova and Mikolov fails at block size 48**

## 4. High-Impact Open Gaps Checklist

1. **Problem 1 — Period 2 (`Q01` / `CQ01` / `CQ01Empty` / `Q01Gap` / `BWH` / `OrbitSeparator`)**: `Q01` is proved only up to finite widths (~52–53 in kit/subs); `Q01Gap` and `CQ01Empty` remain open in general. Recent work pushed white-wall settling ages, second-check losses, and carry transport bounds, while the general non-mortality / non-existence theorem for all widths remains open.
2. **Problem 1 — Period 3 (`001` and `011`)**: `AbsorptionT t001` was **disproved** (`R30-20261110-2eb8e7`, period-15 trap), closing the trap route for `001`! `Q001`, `C3s001`, and `C3w 011` remain open, and `R30-20261224-280c15` gave a two-column / ternary-observer characterization of eventual period 3.
3. **Problem 1 — Period 4 (`Absorption` / `Lock` / `C3`) & General Periods**: `Lock` and `Absorption` remain open for period 4. General `QP P` (for `0^(P-1)1`) remains open for all `P >= 2`. Notice `Rule30Equivalents` also has 161 `problem1_iff_*` forms — check if any algebraic/analytic/dynamical/automata-theoretic unconditional weaker consequence or bridge is untouched.
4. **Problem 2 — Equal Frequency (`1/2`)**: Only 83 of 720 submissions touch Problem 2. Recent December 2026 submissions proved logarithmic lower bounds on both colors (`log_{8/5} N`), accelerated period transfer & logarithmic margins for center runs, and uniform entropy contraction strictly below `lambda`. Quantitative **upper/lower balance bounds**, **discrepancy / autocorrelation / block-frequency** theorems, **sub-linear error bounds on white/black gap ratios**, or **new unconditional consequences of Rule 30 asymmetry** (beyond rules 90/150/210) remain high-value targets.
5. **Problem 3 — Computational Effort (`O(n)`)**: Only 61 of 720 submissions touch Problem 3! Recent breakthroughs (`R30-20261217-6bdc22`, `R30-20261218-b6659a`) broke the quadratic barrier for left-to-right automata computing the light-cone apex (`> c N^2` states). **Unconditional lower bounds** on multi-pass/streaming/branching-program/circuit/communication/two-way-automaton/Turing-machine resources for the **center column** `n -> center(n)` (beyond `k+1` steps for `k <= 10`) or **tighter superquadratic / exponential apex state bounds** or **exact transfer to `Rule30Problem3` models** remain wide open and underexplored compared to Problem 1.
