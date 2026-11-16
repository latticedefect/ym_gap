import YMGap.LorentzGap

/-!
# The rigidity of the light cone, at zero momentum (2026-11-16)

`YMGap/LorentzGap.lean` proves that under the Wightman axioms `W0` an energy gap is a mass gap: a momentum of the
forward cone with invariant mass below `Δ` is carried by a boost to energy below `Δ`, the light cone included
(`belowGap_forwardCone_cover`), and the energy–momentum measure is covariant. This file proves the same from a
smaller region. The boost can be chosen so that the momentum lands near the time axis as well: a massive momentum
goes to rest, a light-like one goes as close to the origin as one likes.

## What is here

* `nearZero Δ ε`: the nonzero momenta with energy below `Δ` and spatial length below `ε`
  (`‖p‖² − (time p)² < ε²`; `mem_nearZero_iff` states it with `‖spatial p‖`).
* **`nearZero_cover`**: a nonzero momentum of the forward cone with `p² < Δ²` lies in `nearZero Δ ε` or is carried
  there by a boost, for every `ε > 0`. With `m` the invariant mass and `η = min(ε, Δ − m)/2`, the boost with
  `e^θ = (m + η)/(t + r)` gives energy at most `m + η/2` and spatial length at most `η`.
* **`WightmanTheory.hasMassGap_of_zero_momentum_gap`**: under `W0`, if the energy–momentum projection of
  `nearZero Δ ε` is zero for some `ε > 0`, the theory has the mass gap `Δ`.
* `WightmanTheory.hasMassGap_iff_zero_momentum_gap`: the two are equivalent.

So the mass gap is a statement about the states of small total momentum only: no spectrum below `Δ` in an
arbitrarily thin tube around the energy axis. A massless excitation, on the light cone, would put spectrum in
every such tube.

## What is not here

The hypothesis is not proved for the submission's theory; it is a weaker form of the energy gap, which is
equivalent to the open statement of `YMGap/Challenge.lean` along the route of `YMGap/EuclideanGap.lean`. This file
shortens what has to be shown, it does not show it.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory Set
open scoped InnerProductSpace

/-- Nonzero momenta of energy below `Δ` and spatial length below `ε`. -/
def nearZero (Δ ε : ℝ) : Set Spacetime := {p | p ≠ 0 ∧ time p < Δ ∧ ‖p‖ ^ 2 - time p ^ 2 < ε ^ 2}

lemma isOpen_nearZero (Δ ε : ℝ) : IsOpen (nearZero Δ ε) := by
  show IsOpen ({p : Spacetime | p ≠ 0} ∩ ({p | time p < Δ} ∩ {p | ‖p‖ ^ 2 - time p ^ 2 < ε ^ 2}))
  exact isOpen_ne.inter ((isOpen_lt continuous_time continuous_const).inter
    (isOpen_lt ((continuous_norm.pow 2).sub (continuous_time.pow 2)) continuous_const))

lemma measurableSet_nearZero (Δ ε : ℝ) : MeasurableSet (nearZero Δ ε) := (isOpen_nearZero Δ ε).measurableSet

lemma nearZero_subset_energyBelow (Δ ε : ℝ) : nearZero Δ ε ⊆ energyBelow Δ := fun _ hp => ⟨hp.1, hp.2.1⟩

/-- The window in terms of the spatial part. -/
lemma mem_nearZero_iff {Δ ε : ℝ} (hε : 0 < ε) (p : Spacetime) :
    p ∈ nearZero Δ ε ↔ p ≠ 0 ∧ time p < Δ ∧ ‖spatial p‖ < ε := by
  have h : ‖p‖ ^ 2 - time p ^ 2 = ‖spatial p‖ ^ 2 := by rw [norm_sq_eq_time_spatial]; ring
  show (p ≠ 0 ∧ time p < Δ ∧ ‖p‖ ^ 2 - time p ^ 2 < ε ^ 2) ↔ _
  rw [h, pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero]

/-- **A momentum of mass below `Δ` is boosted into the window.** -/
theorem nearZero_cover {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) {p : Spacetime} (hp : p ∈ belowGap Δ)
    (hc : p ∈ forwardCone) :
    p ∈ nearZero Δ ε ∨
      ∃ (n : Spacetime) (_ : IsSpatialUnit n) (θ : ℝ), lorentzBoost n θ p ∈ nearZero Δ ε := by
  obtain ⟨hp0, hlt⟩ := hp
  obtain ⟨ht, hm⟩ := (mem_forwardCone_iff p).mp hc
  rw [minkowskiSquare_eq] at hlt hm
  have hw2 := norm_sub_time_sq p
  by_cases hw : p - time p • timeUnit = 0
  · -- the momentum points along time
    left
    rw [hw, norm_zero] at hw2
    refine ⟨hp0, ?_, ?_⟩
    · have hsq : time p ^ 2 < Δ ^ 2 := by nlinarith
      exact (abs_lt_of_sq_lt_sq' hsq hΔ.le).2
    · nlinarith [pow_pos hε 2]
  · right
    set w : Spacetime := p - time p • timeUnit with hwdef
    set r : ℝ := ‖w‖ with hrdef
    have hr : 0 < r := norm_pos_iff.mpr hw
    have hn : IsSpatialUnit (r⁻¹ • w) := by
      refine ⟨?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ hr.ne'
      · rw [time_smul, hwdef, time_sub, time_smul, time_timeUnit]
        ring
    have ha : ⟪r⁻¹ • w, p⟫_ℝ = r := by
      have h1 : ⟪w, p⟫_ℝ = r ^ 2 := by
        rw [hw2, hwdef, inner_sub_left, real_inner_smul_left, inner_timeUnit_left,
          real_inner_self_eq_norm_sq]
        ring
      rw [real_inner_smul_left, h1]
      field_simp
    have hrt : r ≤ time p := by
      have h1 : r ^ 2 ≤ time p ^ 2 := by rw [hw2]; linarith
      exact (abs_le_of_sq_le_sq' h1 ht).2
    have hsum : 0 < time p + r := by linarith
    -- the invariant mass
    have hM0 : 0 ≤ time p ^ 2 - r ^ 2 := by rw [hw2]; linarith
    have hMlt : time p ^ 2 - r ^ 2 < Δ ^ 2 := by rw [hw2]; linarith
    obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = Real.sqrt (time p ^ 2 - r ^ 2) := ⟨_, rfl⟩
    have hm0 : 0 ≤ m := by rw [hmdef]; exact Real.sqrt_nonneg _
    have hmsq : m ^ 2 = time p ^ 2 - r ^ 2 := by rw [hmdef]; exact Real.sq_sqrt hM0
    have hmΔ : m < Δ := lt_of_pow_lt_pow_left₀ 2 hΔ.le (by rw [hmsq]; exact hMlt)
    obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min ε (Δ - m) / 2 := ⟨_, rfl⟩
    have hη : 0 < η := by rw [hηdef]; exact half_pos (lt_min hε (sub_pos.mpr hmΔ))
    have hηε : η < ε := by
      have := min_le_left ε (Δ - m)
      rw [hηdef]; linarith
    have hηΔ : 2 * η ≤ Δ - m := by
      have := min_le_right ε (Δ - m)
      rw [hηdef]; linarith
    have ha0 : 0 < m + η := by linarith
    obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = (time p ^ 2 - r ^ 2) / (m + η) := ⟨_, rfl⟩
    have hqa : q * (m + η) = m ^ 2 := by rw [hqdef, hmsq]; field_simp
    have hq0 : 0 ≤ q := by rw [hqdef]; exact div_nonneg hM0 ha0.le
    have hqm : q ≤ m := by nlinarith
    have hqlow : m - η ≤ q := by nlinarith
    have hu : 0 < (m + η) / (time p + r) := div_pos ha0 hsum
    have htime : time (lorentzBoost (r⁻¹ • w) (Real.log ((m + η) / (time p + r))) p) = (m + η + q) / 2 := by
      rw [time_lorentzBoost hn, ha, Real.cosh_log hu, Real.sinh_log hu, inv_div, hqdef]
      field_simp
      ring
    refine ⟨r⁻¹ • w, hn, Real.log ((m + η) / (time p + r)), ?_, ?_, ?_⟩
    · -- the boosted momentum is nonzero
      intro h0
      have h1 := lorentzBoost_neg_apply hn (Real.log ((m + η) / (time p + r))) p
      rw [h0, map_zero] at h1
      exact hp0 h1.symm
    · rw [htime]
      linarith
    · -- the spatial length: ‖p'‖² − t'² = t'² − m² = ((m + η − q)/2)²
      have hms := minkowskiSquare_lorentzBoost hn (Real.log ((m + η) / (time p + r))) p
      rw [minkowskiSquare_eq, minkowskiSquare_eq, htime] at hms
      have hd0 : 0 ≤ (m + η - q) / 2 := by linarith
      have hd1 : (m + η - q) / 2 ≤ η := by linarith
      have hsq : ((m + η - q) / 2) ^ 2 < ε ^ 2 := by nlinarith
      have hid : ‖lorentzBoost (r⁻¹ • w) (Real.log ((m + η) / (time p + r))) p‖ ^ 2 - ((m + η + q) / 2) ^ 2
          = ((m + η - q) / 2) ^ 2 := by nlinarith
      rw [htime, hid]
      exact hsq

namespace WightmanTheory

variable {H : HilbertSpace} {Labels : FieldLabels} (theory : WightmanTheory H Labels)

/-- **Under `W0`, a gap at zero momentum is a mass gap.** If the energy–momentum projection of the nonzero momenta
with energy below `Δ` and spatial length below `ε` is zero, for some `ε > 0`, the theory has the mass gap `Δ`. -/
theorem hasMassGap_of_zero_momentum_gap (w0 : theory.W0) {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (hE : theory.energyMomentum.projection (nearZero Δ ε) = 0) : theory.HasMassGap Δ := by
  refine ⟨hΔ, ?_⟩
  have hE' : ∀ ψ : H.carrier, theory.energyMomentum.diagonal ψ (nearZero Δ ε) = 0 :=
    fun ψ => theory.energyMomentum.diagonal_eq_zero (measurableSet_nearZero Δ ε) hE ψ
  have hcone : MeasurableSet (belowGap Δ ∩ forwardCone) :=
    (measurableSet_belowGap Δ).inter isClosed_forwardCone.measurableSet
  have hin : theory.energyMomentum.projection (belowGap Δ ∩ forwardCone) = 0 := by
    refine theory.energyMomentum.projection_eq_zero_of_diagonal hcone fun ψ => ?_
    refine measure_null_of_locally_null _ fun p hp => ?_
    rcases nearZero_cover hΔ hε hp.1 hp.2 with h | ⟨n, hn, θ, h⟩
    · exact ⟨nearZero Δ ε, mem_nhdsWithin_of_mem_nhds ((isOpen_nearZero Δ ε).mem_nhds h), hE' ψ⟩
    · exact ⟨lorentzBoost n θ ⁻¹' nearZero Δ ε,
        mem_nhdsWithin_of_mem_nhds
          (((isOpen_nearZero Δ ε).preimage (lorentzBoost n θ).continuous).mem_nhds h),
        theory.diagonal_boost_preimage w0 hn θ (measurableSet_nearZero Δ ε) hE' ψ⟩
  refine theory.energyMomentum.projection_eq_zero_of_subset_union (measurableSet_belowGap Δ)
    measurableSet_forwardCone_compl hcone (fun p hp => ?_) w0.positiveEnergy hin
  by_cases hc : p ∈ forwardCone
  · exact Or.inr ⟨hp, hc⟩
  · exact Or.inl hc

/-- Under `W0` the mass gap and the gap at zero momentum are equivalent, for every `ε > 0`. -/
theorem hasMassGap_iff_zero_momentum_gap (w0 : theory.W0) {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) :
    theory.HasMassGap Δ ↔ theory.energyMomentum.projection (nearZero Δ ε) = 0 :=
  ⟨fun h => theory.energyMomentum.projection_eq_zero_of_subset (measurableSet_nearZero Δ ε)
      (measurableSet_energyBelow Δ) (nearZero_subset_energyBelow Δ ε)
      ((theory.hasMassGap_iff_energy_gap w0 hΔ).mp h),
    theory.hasMassGap_of_zero_momentum_gap w0 hΔ hε⟩

end WightmanTheory

end YangMills
