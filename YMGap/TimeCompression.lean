import YMGap.GoldenClosure
import YMGap.LevelCount

/-!
# Compression in time creates the golden closure; the constant is the space (2026-11-24)

Tom, 2026-11-24: "now compress it" (after `GoldenClosure`).

`GoldenClosure` asks the defect to obey `w(m) ≤ w(n)^φ` for `m ≥ φ n`. This file compresses it: in the time direction
the closure is a theorem, for every finite transfer spectrum, because a longer period is a power of the transfer
(`T^m` against `T^n`). What is left is the space: at the torus's own period the spatial side grows with the period,
the number of excited levels grows with the volume, and that growth enters the closure as a constant.

## What is here

1. **Compression in time is the closure, exactly.** `sum_rpow_le`: `Σ xᵢ^p ≤ (Σ xᵢ)^p` for `xᵢ ≥ 0`, `p ≥ 1`.
   **`excited_closure`**: for every spectrum, the excited weight `ex(n) = Σ_{i ≠ top} (λᵢ/λ_top)ⁿ`
   (`LevelCount.excited`) has `ex(m) ≤ ex(n)^{m/n}` for `n ≤ m`. **`excited_golden`**: so `ex(m) ≤ ex(n)^φ` for
   `m ≥ φ n` once `ex(n) ≤ 1`: the golden closure, with no hypothesis on the spectrum. **`excited_decay`**: one period
   `n₀` with `ex(n₀) = q < 1` gives `ex(m) ≤ q^{m/n₀}`, and **`p_decay`**: the time defect `p(m) ≤ 2 q^{m/n₀}`
   (`LevelCount.p_le_two_excited`): a mass `log(1/q)/n₀` on that spatial torus, created by compression in time.
2. **The closure with a constant.** `closure_tendsto_const`: `w(m) ≤ C w(n)^φ` with seeds `C^φ w ≤ q < 1` gives
   `w → 0` (rescale by `C^φ`, since `φ(φ − 1) = 1`). **`GoldenClosureCAt g β`** (open): the defect's closure with a
   constant `C` and a seed below `C^{−φ}`. **`defect_tendsto_of_goldenClosureC`**: `P(β, n) → 0`.
   **`goldenClosureCAt_of_goldenClosureAt`**: `GoldenClosureAt` is the case `C = 1`, so this asks less.
3. **Doors.** `periodDefectAt_of_barLimit` (S5 at a group from `TrajectoryCompressionAt` and the defect's limit at each
   family's `bar`); **`periodDefectConnected_of_trajectoryClosureC`**; **`jointExistenceWithGapConnected_of_closureC_foldCorr`**.

## Where the constant comes from

At a fixed spatial torus the closure has constant `1` (section 1). At the torus's own period the side grows from `n` to
`m ≥ φ n`; if the excited weight grows at most like the volume, `ex_m(T) ≤ (m/n)^d ex_n(T)`, then with section 1,
`ex_m(m) ≤ (m/n)^d ex_n(n)^{m/n} = ex_n(n)^φ · (t^d ex_n(n)^{t − φ})`, `t = m/n ≥ φ`, which is at most `C ex_n(n)^φ`
with `C = sup_{t ≥ φ} t^d q₀^{t−φ}` once `ex_n(n) ≤ q₀ < 1` (not formalised here). So the constant is the growth of
the count of levels with the volume (`LevelCount`'s count, on the spatial side), and the seed has to fall below
`C^{−φ}` past the deconfinement plateau (`GoldenClosure.not_closure_of_plateau`). The perfect cycle is the time
compression; the defect is the space.

## What it does not

`GoldenClosureCAt` at `bar` is open; the volume growth of the excited weight on their tori is not proved.

Standard axioms (checked 2026-11-24).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TimeCompression

open Filter Finset
open scoped Topology goldenRatio
open YM YM.Lattice YangMills.CompressionDoor YangMills.ConnectedStart YangMills.VitaliDoor YangMills.TrajectoryDoor
open YangMills.TraceConcentration YangMills.GoldenClosure

/-! ## 1. Compression in time is the closure, exactly -/

/-- `Σ xᵢ^p ≤ (Σ xᵢ)^p` for nonnegative `xᵢ` and `p ≥ 1`. -/
theorem sum_rpow_le {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) {p : ℝ} (hp : 1 ≤ p) :
    ∑ i ∈ s, x i ^ p ≤ (∑ i ∈ s, x i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow (by linarith : p ≠ 0)]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    calc x a ^ p + ∑ i ∈ s, x i ^ p ≤ x a ^ p + (∑ i ∈ s, x i) ^ p := by linarith
      _ ≤ (x a + ∑ i ∈ s, x i) ^ p :=
        Real.add_rpow_le_rpow_add (hx a) (sum_nonneg fun i _ => hx i) hp

lemma pow_eq_rpow_div {r : ℝ} (hr : 0 ≤ r) {n m : ℕ} (hn : 0 < n) : (r ^ n) ^ ((m : ℝ) / n) = r ^ m := by
  rw [← Real.rpow_natCast r n, ← Real.rpow_mul hr, mul_div_cancel₀ _ (by exact_mod_cast hn.ne'),
    Real.rpow_natCast]

section spectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Spectrum ι)

omit [DecidableEq ι] in
lemma ratio_nonneg (i : ι) : 0 ≤ S.lam i / S.lam S.top := div_nonneg (S.nonneg i) S.top_pos.le

lemma excited_nonneg (n : ℕ) : 0 ≤ LevelCount.excited S n :=
  sum_nonneg fun i _ => pow_nonneg (ratio_nonneg S i) n

/-- **Compression in time**: the excited weight at period `m ≥ n` is at most its value at `n` to the power `m/n`. -/
theorem excited_closure {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m) :
    LevelCount.excited S m ≤ LevelCount.excited S n ^ ((m : ℝ) / n) := by
  have hp : (1 : ℝ) ≤ (m : ℝ) / n := by
    rw [le_div_iff₀ (by exact_mod_cast hn)]; simpa using (show (n : ℝ) ≤ m by exact_mod_cast hnm)
  unfold LevelCount.excited
  calc ∑ i ∈ univ.erase S.top, (S.lam i / S.lam S.top) ^ m
      = ∑ i ∈ univ.erase S.top, ((S.lam i / S.lam S.top) ^ n) ^ ((m : ℝ) / n) :=
        sum_congr rfl fun i _ => (pow_eq_rpow_div (ratio_nonneg S i) hn).symm
    _ ≤ (∑ i ∈ univ.erase S.top, (S.lam i / S.lam S.top) ^ n) ^ ((m : ℝ) / n) :=
        sum_rpow_le _ _ (fun i => pow_nonneg (ratio_nonneg S i) n) hp

/-- **The golden closure in time**, for every spectrum: `ex(m) ≤ ex(n)^φ` for `m ≥ φ n`, once `ex(n) ≤ 1`. -/
theorem excited_golden {n m : ℕ} (hn : 0 < n) (hm : φ * n ≤ m) (h1 : LevelCount.excited S n ≤ 1) :
    LevelCount.excited S m ≤ LevelCount.excited S n ^ (φ : ℝ) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hnm : n ≤ m := by
    have : (n : ℝ) ≤ m := le_trans (by nlinarith [Real.one_lt_goldenRatio]) hm
    exact_mod_cast this
  refine (excited_closure S hn hnm).trans ?_
  have ht : φ ≤ (m : ℝ) / n := by rw [le_div_iff₀ hnr]; linarith
  rcases (excited_nonneg S n).eq_or_lt with h0 | h0
  · rw [← h0, Real.zero_rpow (by linarith [Real.goldenRatio_pos]),
      Real.zero_rpow (by linarith [Real.goldenRatio_pos])]
  · exact Real.rpow_le_rpow_of_exponent_ge h0 h1 ht

/-- **One period with excited weight `q < 1` gives exponential decay in the period**: `ex(m) ≤ q^{m/n₀}`. -/
theorem excited_decay {n₀ m : ℕ} (hn : 0 < n₀) (hm : n₀ ≤ m) {q : ℝ} (hq : LevelCount.excited S n₀ ≤ q) :
    LevelCount.excited S m ≤ q ^ ((m : ℝ) / n₀) :=
  (excited_closure S hn hm).trans (Real.rpow_le_rpow (excited_nonneg S n₀) hq (by positivity))

/-- **The time defect decays in the period**: `p(m) ≤ 2 q^{m/n₀}`, a mass `log(1/q)/n₀` on that spatial torus. -/
theorem p_decay {n₀ m : ℕ} (hn : 0 < n₀) (hm : n₀ ≤ m) {q : ℝ} (hq : LevelCount.excited S n₀ ≤ q) :
    S.p m ≤ 2 * q ^ ((m : ℝ) / n₀) :=
  (LevelCount.p_le_two_excited S m).trans (by linarith [excited_decay S hn hm hq])

end spectrum

/-! ## 2. The closure with a constant -/

lemma phi_mul_phi_sub_one : φ * (φ - 1) = 1 := by
  have := Real.goldenRatio_sq
  nlinarith

/-- **A constant in the closure is absorbed by the seed**: `w(m) ≤ C w(n)^φ` and `C^φ w ≤ q < 1` on `[n₀, 2n₀]` give
`w → 0`. -/
theorem closure_tendsto_const {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) {n₀ : ℕ} {C q : ℝ} (hC : 0 < C) (hq0 : 0 ≤ q)
    (hq1 : q < 1) (hseed : ∀ n, n₀ ≤ n → n ≤ 2 * n₀ → C ^ (φ : ℝ) * w n ≤ q)
    (hcl : ∀ n m : ℕ, n₀ ≤ n → φ * n ≤ m → w m ≤ C * w n ^ (φ : ℝ)) : Tendsto w atTop (𝓝 0) := by
  set K := C ^ (φ : ℝ) with hK
  have hK0 : 0 < K := Real.rpow_pos_of_pos hC _
  have hu0 : ∀ n, 0 ≤ K * w n := fun n => mul_nonneg hK0.le (hw n)
  have hKC : K * C = K ^ (φ : ℝ) := by
    rw [hK, ← Real.rpow_mul hC.le, ← Real.rpow_add_one hC.ne']
    congr 1
    nlinarith [Real.goldenRatio_sq]
  have hu := closure_tendsto (w := fun n => K * w n) hu0 hq0 hq1 hseed fun n m hn hm => by
    calc K * w m ≤ K * (C * w n ^ (φ : ℝ)) := mul_le_mul_of_nonneg_left (hcl n m hn hm) hK0.le
      _ = (K * C) * w n ^ (φ : ℝ) := by ring
      _ = (K * w n) ^ (φ : ℝ) := by rw [hKC, Real.mul_rpow hK0.le (hw n)]
  have := hu.const_mul K⁻¹
  simp only [mul_zero, ← mul_assoc, inv_mul_cancel₀ hK0.ne', one_mul] at this
  exact this

variable {g : GaugeGroup}

/-- **The golden closure of the defect with a constant** (open): beyond some side `n₀`, every side `m ≥ φ n` has
`1 − e^{−P(m)} ≤ C (1 − e^{−P(n)})^φ`, and the seed on `[n₀, 2n₀]` is below `C^{−φ}`. -/
def GoldenClosureCAt (g : GaugeGroup) (β : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∃ q : ℝ, q < 1 ∧
    (∀ n : Side, n₀ ≤ (n : ℕ) → (n : ℕ) ≤ 2 * n₀ → C ^ (φ : ℝ) * (1 - Real.exp (-P g β n)) ≤ q) ∧
    ∀ n m : Side, n₀ ≤ (n : ℕ) → φ * (n : ℕ) ≤ (m : ℕ) →
      1 - Real.exp (-P g β m) ≤ C * (1 - Real.exp (-P g β n)) ^ (φ : ℝ)

/-- **The closure with a constant gives S5 at that coupling.** -/
theorem defect_tendsto_of_goldenClosureC {β : ℝ} (hβ : 0 ≤ β) (h : GoldenClosureCAt g β) :
    Tendsto (fun n : Side => P g β n) atTop (𝓝 0) := by
  obtain ⟨C, hC, n₀, hn₀, q, hq1, hseed, hcl⟩ := h
  have hq0 : 0 ≤ q := le_trans (mul_nonneg (Real.rpow_pos_of_pos hC _).le (wd_nonneg (g := g) hβ n₀))
    (by
      have := hseed ⟨n₀, by omega⟩ le_rfl (by simp; omega)
      unfold wd; rw [dif_pos (by omega : 0 < n₀)]; exact this)
  have hseed' : ∀ n, n₀ ≤ n → n ≤ 2 * n₀ → C ^ (φ : ℝ) * wd g β n ≤ q := by
    intro n h1 h2
    have hn0 : 0 < n := by omega
    unfold wd; rw [dif_pos hn0]
    exact hseed ⟨n, hn0⟩ h1 h2
  have hcl' : ∀ n m : ℕ, n₀ ≤ n → φ * n ≤ m → wd g β m ≤ C * wd g β n ^ (φ : ℝ) := by
    intro n m hn hm
    have hn0 : 0 < n := by omega
    have hm0 : 0 < m := by
      have : (0 : ℝ) < m := lt_of_lt_of_le (mul_pos Real.goldenRatio_pos (by exact_mod_cast hn0)) hm
      exact_mod_cast this
    unfold wd
    rw [dif_pos hn0, dif_pos hm0]
    exact hcl ⟨n, hn0⟩ ⟨m, hm0⟩ hn hm
  have hw := closure_tendsto_const (wd_nonneg hβ) hC hq0 hq1 hseed' hcl'
  have hw' : Tendsto (fun n : Side => 1 - Real.exp (-P g β n)) atTop (𝓝 0) := by
    have := hw.comp tendsto_pnat_coe
    refine this.congr fun n => ?_
    simp only [Function.comp, wd, dif_pos n.pos]
    rfl
  have he : Tendsto (fun n : Side => Real.exp (-P g β n)) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub hw'
    simpa using this
  have hl := he.log one_ne_zero
  rw [Real.log_one] at hl
  have := hl.neg
  rw [neg_zero] at this
  refine this.congr fun n => ?_
  simp [Real.log_exp]

/-- **`GoldenClosureAt` is the closure with constant `1`.** -/
theorem goldenClosureCAt_of_goldenClosureAt {β : ℝ} (h : GoldenClosureAt g β) :
    GoldenClosureCAt g β := by
  obtain ⟨n₀, hn₀, hcl⟩ := h
  set s := Finset.Icc n₀ (2 * n₀)
  have hs : s.Nonempty := ⟨n₀, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  refine ⟨1, one_pos, n₀, hn₀, s.sup' hs (wd g β),
    (Finset.sup'_lt_iff hs).mpr fun n _ => wd_lt_one β n, fun n h1 h2 => ?_, fun n m hn hm => ?_⟩
  · rw [Real.one_rpow, one_mul]
    have := Finset.le_sup' (wd g β) (Finset.mem_Icc.mpr ⟨h1, h2⟩)
    unfold wd at this; rw [dif_pos n.pos] at this
    exact this
  · rw [one_mul]; exact hcl n m hn hm

/-! ## 3. Doors -/

/-- **S5 at one group from the trajectory and the defect's limit at each family's reference coupling.** -/
theorem periodDefectAt_of_barLimit {Cv a : ℝ} (hCv : 0 ≤ Cv) (ha : 0 < a)
    (hT : TrajectoryCompressionAt g Cv a)
    (hL : ∀ C : YM.Family g.core, C.Makes →
      Tendsto (fun n : Side => P g C.path.levels.clock.bar n) atTop (𝓝 0)) :
    DoorWiring.PeriodDefectAt g := by
  intro C hm hpen o S F ε hε
  have hlim := hL C hm
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (half_pos hε)))
  obtain ⟨P₁, hdef⟩ := defect_le_bar hT C hm hpen
  obtain ⟨T, hTc⟩ := corr_bound_small hCv ha (half_pos hε)
  filter_upwards [YangMills.eventually_period_ge C o (max (max P₁ n₀.val) T)] with x hx
  have hP₁ : P₁ ≤ (C.S.period x.2).val := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hn : n₀ ≤ C.S.period x.2 := by
    have : n₀.val ≤ (C.S.period x.2).val := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
    exact this
  have hTx : (T : ℝ) ≤ ((C.S.period x.2).val : ℝ) := by
    have : T ≤ (C.S.period x.2).val := le_trans (le_max_right _ _) hx
    exact_mod_cast this
  have h1 := hdef x.1 x.2 hP₁
  have h2 := hn₀ _ hn
  have h3 := (corr_sum_side_le C.S hCv ha x.1 x.2).trans (hTc _ hTx).le
  show P g (C.beta x.1 x.2) (C.side x.1 x.2) < ε
  linarith

/-- **The trajectory and the closure with a constant at every simple connected group** (open). -/
def FamilyTrajectoryClosureC : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g →
    ∃ Cv a : ℝ, 0 ≤ Cv ∧ 0 < a ∧ TrajectoryCompressionAt g Cv a ∧
      ∀ C : YM.Family g.core, C.Makes → GoldenClosureCAt g C.path.levels.clock.bar

/-- **S5 for connected groups from the closure with a constant.** -/
theorem periodDefectConnected_of_trajectoryClosureC (h : FamilyTrajectoryClosureC) :
    DoorWiring.FamilyPeriodDefectConnected := by
  intro g hg hc
  obtain ⟨Cv, a, hCv, ha, hT, hG⟩ := h g hg hc
  exact periodDefectAt_of_barLimit hCv ha hT fun C hm =>
    defect_tendsto_of_goldenClosureC C.path.levels.clock.bar_pos.le (hG C hm)

/-- `FamilyTrajectoryClosure` is the case `C = 1`. -/
theorem familyTrajectoryClosureC_of_closure (h : FamilyTrajectoryClosure) : FamilyTrajectoryClosureC := by
  intro g hg hc
  obtain ⟨Cv, a, hCv, ha, hT, hG⟩ := h g hg hc
  exact ⟨Cv, a, hCv, ha, hT, fun C hm =>
    goldenClosureCAt_of_goldenClosureAt (hG C hm)⟩

/-- **The connected terminal from the closure with a constant and the lossy fold.** -/
theorem jointExistenceWithGapConnected_of_closureC_foldCorr (h : FamilyTrajectoryClosureC)
    (hF : FoldBlock.FamilyFoldCorrStar) : JointExistenceWithGapConnected :=
  DoorWiring.jointExistenceWithGapConnected_of_defect_gap (periodDefectConnected_of_trajectoryClosureC h)
    fun g hg hc => FoldBlock.sliceGapAt_of_foldCorr (hF g hg hc).1 (FoldBlock.ratioBaseAt_iff_starBase.mpr (hF g hg hc).2)

end YangMills.TimeCompression
