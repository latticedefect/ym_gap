import YMGap.LevelsBelow

/-!
# One chain of blockings from `bar` to the flip, per family: all the comparison the terminal uses (2026-11-27)

Tom, 2026-11-26/27: "build level form instead of the pin twist", "Hold, keep going", "Attack the comparison".

## What the door actually uses

`TrajectoryDoor.periodRateAt_of_trajectory` takes `VitaliDoor.BaseRateAt g bar`: one decay for the own-period
defect at **every** coupling in `[0, bar]`. Its proof reads that base at one coupling only, `bar` itself
(`hb _ hbar le_rfl …`), on the family's own sides. `LevelsBelow` paid for the whole interval: a comparison at every
coupling above the flip, and a drop. The terminal needs much less.

## What is here

* **`BaseRateOne g B`**: one decay `K e^{−r n}` for the own-period defect at the single coupling `B`, every side
  `n ≥ N`. `baseRateOne_of_baseRateAt`: the interval form gives it.
* **`periodRateAt_of_trajectoryOne`**: `TrajectoryDoor.periodRateAt_of_trajectory` with the base at `bar` alone (its
  proof, read at the one coupling it uses).
* **`ChainToFlip g B q Cv a b₁`** (open): a finite chain of couplings `B = β₀, β₁, …, β_j ≥ 0`, with `β_j ≤ b₁` in the
  flip's range, such that blocking by `q` compares each `β_k` on side `n` with `β_{k+1}` on a coarse side `n' ≥ n/q`, up
  to the vacuum correction. No function `R`, no monotonicity, no range: `j` couplings and `j` comparisons.
* **`baseRateOne_step`**, **`baseRateOne_of_chain`**: down the chain from the flip, a decay at `β_{k+1}` gives one at
  `β_k`; so the chain gives `BaseRateOne g B`.
* **`chain_of_levelsOn`**: the comparison and the drop of `LevelsBelow` on `(b₁, B]` give a chain: the orbit of `B`
  under the blocked coupling, stopped at its first coupling in the flip's range (`Nat.find`).
* **`FamilyChains`** (open): their comparison above the reference, and for every family a chain from its `bar` to the
  flip. **`jointExistenceWithGapConnected_of_chains`**: the terminal at every simple connected group.
  **`familyChains_of_levelsOn`**: `LevelsBelow.FamilyLevelsOn` (and so `FamilyLevels`, `FamilyLevelsSign`,
  `FamilyStiffSign`) asks more.

## What the comparison now asks

For each family, one finite renormalisation-group trajectory below their reference: from `bar` (above `6.5·10⁵`) to a
coupling below `log(19/17)/2`, each blocking by `q` carrying at least the finer defect up to `Cv φ^{−a n'}`. The
couplings of the chain are free: they need not be monotone, and nothing is asked between them. The number of steps
is finite for each family, so no rate against the running enters, and the base's constants may be astronomically bad
(`r` of order `q^{−j}`) and positive.

## What it does not

The chain is not constructed. Its steps are the open comparison of the Wilson theory with its own blocking, as in
`CompressionDoor.CompressionCorrAt`; with an exact effective action each step would be an equality, with the Wilson
action at the next coupling it is the renormalisation group's content. The time half of a blocking is exact on their
transfer operator (`SliceDoubling.defect_double_le`: `D(2N) ≤ 4 D(N)²`); the spatial half with the change of coupling
is what is open.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.LevelChain

open MeasureTheory Filter
open YM YM.Lattice YangMills.CompressionDoor YangMills.ConnectedStart YangMills.VitaliDoor YangMills.TrajectoryDoor
open YangMills.LevelsBelow

variable {g : GaugeGroup}

/-! ## 1. The base at one coupling, and the door that uses only it -/

/-- **The base at one coupling**: one decay for the own-period defect at `B`, every side `n ≥ N`. -/
def BaseRateOne (g : GaugeGroup) (B : ℝ) : Prop :=
  ∃ K r : ℝ, 0 < K ∧ 0 < r ∧ ∃ N : ℕ, ∀ n : Side, N ≤ n.val → P g B n ≤ K * Real.exp (-(r * n.val))

theorem baseRateOne_of_baseRateAt {B β : ℝ} (h : BaseRateAt g B) (hβ : 0 ≤ β) (hβB : β ≤ B) :
    BaseRateOne g β := by
  obtain ⟨K, r, hK, hr, N, hb⟩ := h
  exact ⟨K, r, hK, hr, N, fun n hn => hb β hβ hβB n hn⟩

/-- **`TrajectoryDoor.periodRateAt_of_trajectory`, with the base at `bar` alone.** -/
theorem periodRateAt_of_trajectoryOne {Cv a : ℝ} (hCv : 0 ≤ Cv) (ha : 0 < a) (hT : TrajectoryCompressionAt g Cv a)
    (hbase : ∀ C : YM.Family g.core, C.Makes → BaseRateOne g C.path.levels.clock.bar) :
    PeriodRateConnected.PeriodRateAt g := by
  intro C hm hpen o S F
  obtain ⟨K, r, hK, hr, N₀, hb⟩ := hbase C hm
  set s := a * Real.log Real.goldenRatio with hs
  have hs0 : 0 < s := mul_pos ha (Real.log_pos Real.one_lt_goldenRatio)
  set ρ := Real.exp (-s) with hρ
  have hρ1 : ρ < 1 := by
    have := Real.exp_lt_exp.mpr (show -s < 0 by linarith)
    rwa [Real.exp_zero] at this
  set r' := min r s with hr'
  have hr'0 : 0 < r' := lt_min hr hs0
  set K' := K + Cv / (1 - ρ) with hK'
  have hK'0 : 0 < K' := by
    have : 0 ≤ Cv / (1 - ρ) := div_nonneg hCv (by linarith)
    linarith
  obtain ⟨P₁, hdef⟩ := defect_le_bar hT C hm hpen
  obtain ⟨P₀, hP₀⟩ := exists_nat_gt (max (max (2 * Real.log K' / r') (N₀ : ℝ)) (P₁ : ℝ))
  refine ⟨r' / 2, by positivity, ?_⟩
  filter_upwards [YangMills.eventually_period_ge C o P₀] with x hper
  set Pp : ℝ := (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) with hPp
  have hper' : (P₀ : ℝ) ≤ Pp := by rw [hPp]; exact_mod_cast hper
  have hP₁ : P₁ ≤ (C.S.period x.2).val := by
    have h1 : (P₁ : ℝ) < P₀ := lt_of_le_of_lt (le_max_right _ _) hP₀
    have h2 : (P₁ : ℝ) ≤ Pp := by linarith
    rw [hPp] at h2
    exact_mod_cast h2
  have hN₀ : N₀ ≤ (C.S.period x.2).val := by
    have h1 : (N₀ : ℝ) < P₀ := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hP₀
    have h2 : (N₀ : ℝ) ≤ Pp := by linarith
    rw [hPp] at h2
    exact_mod_cast h2
  have hP1 : periodDefect C x = P g (C.beta x.1 x.2) (C.side x.1 x.2) := rfl
  have hP2 := hdef x.1 x.2 hP₁
  have hP3 := hb (C.S.period x.2) hN₀
  have hP4 := corr_sum_side_le C.S hCv ha x.1 x.2
  rw [← hs] at hP4
  rw [← hρ] at hP4
  have hA : Real.exp (-(r * Pp)) ≤ Real.exp (-(r' * Pp)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left r s) (by positivity)))
  have hB : Real.exp (-(s * Pp)) ≤ Real.exp (-(r' * Pp)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right r s) (by positivity)))
  have hE : K' * Real.exp (-(r' * Pp)) ≤ Real.exp (-(r' / 2 * Pp)) := by
    have hlogK : Real.log K' ≤ r' / 2 * Pp := by
      have h1 := (div_lt_iff₀ hr'0).mp
        (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hP₀)
      have := mul_le_mul_of_nonneg_right hper' hr'0.le
      linarith
    calc K' * Real.exp (-(r' * Pp)) = Real.exp (Real.log K' + -(r' * Pp)) := by
          rw [Real.exp_add, Real.exp_log hK'0]
      _ ≤ Real.exp (-(r' / 2 * Pp)) := Real.exp_le_exp.mpr (by linarith)
  have h1ρ : 0 < 1 - ρ := by linarith
  rw [hP1]
  calc P g (C.beta x.1 x.2) (C.side x.1 x.2)
      ≤ P g C.path.levels.clock.bar (C.S.period x.2) +
          ∑ m ∈ Finset.range x.1, corr Cv a (C.S.side m x.2) := hP2
    _ ≤ K * Real.exp (-(r * Pp)) + Cv * Real.exp (-(s * Pp)) / (1 - ρ) := add_le_add hP3 hP4
    _ ≤ K * Real.exp (-(r' * Pp)) + Cv * Real.exp (-(r' * Pp)) / (1 - ρ) := by
        gcongr
    _ = K' * Real.exp (-(r' * Pp)) := by rw [hK']; field_simp
    _ ≤ Real.exp (-(r' / 2 * Pp)) := hE

/-! ## 2. A chain of blockings to the flip -/

/-- **One comparison** between two couplings: blocking by `q` compares `β` on side `n` with `β'` on a coarse side
`n' ≥ n/q`, up to the vacuum correction. -/
def CompareStep (g : GaugeGroup) (q : ℕ) (β β' Cv a : ℝ) : Prop :=
  ∀ n : Side, q ≤ n.val → ∃ n' : Side, (n.val : ℝ) ≤ q * n'.val ∧ P g β n ≤ P g β' n' + corr Cv a n'

/-- **A chain of blockings from `B` to the flip's range** (open). -/
def ChainToFlip (g : GaugeGroup) (B : ℝ) (q : ℕ) (Cv a b₁ : ℝ) : Prop :=
  ∃ (j : ℕ) (β : ℕ → ℝ), β 0 = B ∧ β j ≤ b₁ ∧ (∀ k, k ≤ j → 0 ≤ β k) ∧
    ∀ k, k < j → CompareStep g q (β k) (β (k + 1)) Cv a

/-- **One step up the chain**: a decay at `β'` and a comparison from `β` give a decay at `β`. -/
theorem baseRateOne_step {q : ℕ} (hq : 1 ≤ q) {β β' Cv a : ℝ} (hCv : 0 ≤ Cv) (ha : 0 < a)
    (hS : CompareStep g q β β' Cv a) (h' : BaseRateOne g β') : BaseRateOne g β := by
  obtain ⟨K, r, hK, hr, N, hb⟩ := h'
  have hs : 0 < a * Real.log Real.goldenRatio := mul_pos ha (Real.log_pos Real.one_lt_goldenRatio)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set s := a * Real.log Real.goldenRatio with hsdef
  set m := min r s with hm
  have hm0 : 0 < m := lt_min hr hs
  set r' := m / q with hr'
  refine ⟨K + Cv, r', by linarith, div_pos hm0 hq0, max (q * N) q, fun n hn => ?_⟩
  have hnq : q ≤ n.val := le_of_max_le_right hn
  have hnN : q * N ≤ n.val := le_of_max_le_left hn
  obtain ⟨n', hnn', hP⟩ := hS n hnq
  have hN' : N ≤ n'.val := by
    have h1 : ((q * N : ℕ) : ℝ) ≤ (q : ℝ) * n'.val := by
      have := (show ((q * N : ℕ) : ℝ) ≤ (n.val : ℝ) by exact_mod_cast hnN)
      linarith
    push_cast at h1
    exact_mod_cast le_of_mul_le_mul_left h1 hq0
  have hbase := hb n' hN'
  have hn' : r' * n.val ≤ m * n'.val := by
    rw [hr', div_mul_eq_mul_div, div_le_iff₀ hq0]
    have := mul_le_mul_of_nonneg_left hnn' hm0.le
    linarith
  have e1 : Real.exp (-(r * n'.val)) ≤ Real.exp (-(r' * n.val)) := by
    apply Real.exp_le_exp.mpr
    have : m * n'.val ≤ r * n'.val := mul_le_mul_of_nonneg_right (min_le_left r s) (Nat.cast_nonneg _)
    linarith
  have e2 : Real.exp (-(s * n'.val)) ≤ Real.exp (-(r' * n.val)) := by
    apply Real.exp_le_exp.mpr
    have : m * n'.val ≤ s * n'.val := mul_le_mul_of_nonneg_right (min_le_right r s) (Nat.cast_nonneg _)
    linarith
  rw [corr_eq_exp] at hP
  calc P g β n ≤ P g β' n' + Cv * Real.exp (-(s * n'.val)) := hP
    _ ≤ K * Real.exp (-(r * n'.val)) + Cv * Real.exp (-(s * n'.val)) := by linarith
    _ ≤ K * Real.exp (-(r' * n.val)) + Cv * Real.exp (-(r' * n.val)) :=
        add_le_add (mul_le_mul_of_nonneg_left e1 hK.le) (mul_le_mul_of_nonneg_left e2 hCv)
    _ = (K + Cv) * Real.exp (-(r' * n.val)) := by ring

/-- **The chain gives the base at its top coupling.** -/
theorem baseRateOne_of_chain {q : ℕ} (hq : 1 ≤ q) {B Cv a b₁ : ℝ} (hb0 : 0 ≤ b₁) (hb₁ : 18 * Real.tanh b₁ < 1)
    (hCv : 0 ≤ Cv) (ha : 0 < a) (h : ChainToFlip g B q Cv a b₁) : BaseRateOne g B := by
  obtain ⟨j, β, h0, hj, hnn, hS⟩ := h
  have hflip := baseRateAt_flip_range (g := g) hb0 hb₁
  have key : ∀ i : ℕ, i ≤ j → BaseRateOne g (β (j - i)) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      exact baseRateOne_of_baseRateAt hflip (hnn j le_rfl) hj
    | succ i ih =>
      intro hi
      have hk : j - (i + 1) < j := by omega
      have e : j - (i + 1) + 1 = j - i := by omega
      have hstep := hS (j - (i + 1)) hk
      rw [e] at hstep
      exact baseRateOne_step hq hCv ha hstep (ih (by omega))
  have h1 := key j le_rfl
  rwa [Nat.sub_self, h0] at h1

/-! ## 3. The earlier forms give a chain -/

/-- **The comparison and the drop on `(b₁, B]` give a chain**: the orbit of `B` under the blocked coupling, stopped
at its first coupling in the flip's range. -/
theorem chain_of_levelsOn {q : ℕ} {R : ℝ → ℝ} {b₁ B σ Cv a : ℝ} (hσ : 0 < σ) (hB0 : 0 ≤ B)
    (hC : LevelCompareOn g q R b₁ B Cv a) (hD : CouplingDropOn R b₁ B σ) : ChainToFlip g B q Cv a b₁ := by
  classical
  set β : ℕ → ℝ := fun k => R^[k] B with hβdef
  have hsucc : ∀ k, β (k + 1) = R (β k) := fun k => by
    simp only [hβdef]
    rw [Function.iterate_succ_apply']
  have claim : ∀ k : ℕ, (∀ i, i < k → b₁ < β i) → β k ≤ max (B - k * σ) b₁ ∧ β k ≤ B ∧ 0 ≤ β k := by
    intro k
    induction k with
    | zero =>
      intro _
      have e : β 0 = B := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [e, Nat.cast_zero, zero_mul, sub_zero]
        exact le_max_left _ _
      · rw [e]
      · rw [e]
        exact hB0
    | succ k ih =>
      intro hlt
      obtain ⟨ih1, ih2, _⟩ := ih (fun i hi => hlt i (Nat.lt_succ_of_lt hi))
      have hk : b₁ < β k := hlt k (Nat.lt_succ_self k)
      have hd := hD (β k) hk ih2
      have hR0 := (hC (β k) hk ih2).1
      rw [hsucc]
      have hmaxB : max (β k - σ) b₁ ≤ B := max_le (by linarith) (hk.le.trans ih2)
      refine ⟨hd.trans ?_, hd.trans hmaxB, hR0⟩
      rcases le_max_iff.mp ih1 with h1 | h1
      · refine max_le_max ?_ le_rfl
        push_cast
        linarith
      · exact absurd h1 (not_le.mpr hk)
  have hex : ∃ k, β k ≤ b₁ := by
    by_contra hno
    simp only [not_exists, not_le] at hno
    obtain ⟨k, hk⟩ := exists_nat_ge ((B - b₁) / σ)
    have hk' : B - k * σ ≤ b₁ := by
      rw [div_le_iff₀ hσ] at hk
      linarith
    have := (claim k (fun i _ => hno i)).1
    have : β k ≤ b₁ := this.trans (max_le hk' le_rfl)
    exact absurd this (not_le.mpr (hno k))
  set j := Nat.find hex with hj
  have hjspec : β j ≤ b₁ := Nat.find_spec hex
  have hmin : ∀ i, i < j → b₁ < β i := fun i hi => not_le.mp (Nat.find_min hex hi)
  refine ⟨j, β, rfl, hjspec, fun k hk => (claim k (fun i hi => hmin i (by omega))).2.2, fun k hk => ?_⟩
  have hbk : b₁ < β k := hmin k hk
  have hkB : β k ≤ B := (claim k (fun i hi => hmin i (by omega))).2.1
  intro n hn
  rw [hsucc]
  exact (hC (β k) hbk hkB).2 n hn

/-! ## 4. The door -/

/-- **One chain per family** (open): their comparison above the reference, and for every family of the group a chain
of blockings from its `bar` to the flip's range. -/
def FamilyChains : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g →
    ∃ (Cv a : ℝ), 0 ≤ Cv ∧ 0 < a ∧ TrajectoryCompressionAt g Cv a ∧
      ∀ C : YM.Family g.core, C.Makes → ∃ (q : ℕ) (Cl al b₁ : ℝ), 1 ≤ q ∧ 0 ≤ Cl ∧ 0 < al ∧ 0 ≤ b₁ ∧
        18 * Real.tanh b₁ < 1 ∧ ChainToFlip g C.path.levels.clock.bar q Cl al b₁

/-- **The terminal at every simple connected group from one chain of blockings per family.** -/
theorem jointExistenceWithGapConnected_of_chains (h : FamilyChains) : JointExistenceWithGapConnected := by
  refine PeriodRateConnected.jointExistenceWithGapConnected_of_periodRate fun g hg hc => ?_
  obtain ⟨Cv, a, hCv, ha, hT, hch⟩ := h g hg hc
  refine periodRateAt_of_trajectoryOne hCv ha hT fun C hm => ?_
  obtain ⟨q, Cl, al, b₁, hq, hCl, hal, hb0, hb₁, hchain⟩ := hch C hm
  exact baseRateOne_of_chain hq hb0 hb₁ hCl hal hchain

/-- **`LevelsBelow.FamilyLevelsOn` asks more**: its comparison and drop give a chain for every family. -/
theorem familyChains_of_levelsOn (h : FamilyLevelsOn) : FamilyChains := by
  intro g hg hc
  obtain ⟨Cv, a, b₁, R, hCv, ha, hT, hb0, hb₁, hB⟩ := h g hg hc
  refine ⟨Cv, a, hCv, ha, hT, fun C _ => ?_⟩
  obtain ⟨q, σ, Cl, al, hq, hσ, hCl, hal, hC, hD⟩ := hB C.path.levels.clock.bar
  exact ⟨q, Cl, al, b₁, hq, hCl, hal, hb0, hb₁,
    chain_of_levelsOn hσ C.path.levels.clock.bar_pos.le hC hD⟩

end YangMills.LevelChain
