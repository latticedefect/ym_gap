import YMGap.HeatMeasure
import YMGap.HeatGainEx

/-!
# The actual heat-kernel family: the gain of the bond-moving step, proved for `c ≤ 1/1000` (2026-11-24)

Tom, 2026-11-23: "please in order". The first open item of the `SO(3) × ℤ/2` line, closed: the one-step gain of the
heat-kernel Migdal–Kadanoff map, for the actual SU(2) heat kernel, below `c_s = 1/1000`.

## What is here

* **The tail** (`heatMeasure_tail`): `ρ_c(π/2, π) ≤ 3072 π⁴ e^{−π²/c}/c³`, from `w_{c/4} = e^{c/16} K(c/16) e^{−4θ²/c}
  H_{c/4}/sin θ` (`HeatJacobi.heatClass_eq_img`) and `H_{c/4} ≤ 8π²(π − θ)/(c/4)` (`HeatTiltBound.imgSum_le_near_pi`).
* **The tilt** `w_c⁴/w_{c/4}` is continuous on `(0, π)` (`tilt_continuousOn`), at most `tiltConst · 1024π¹¹/c⁴` and at
  least `tiltConst · 9/10` on `(0, π/2]` (`HeatTiltBound`), integrable (`tilt_integrable`), with a positive bond-moved
  mean (`tilt_bm_pos`).
* **`tiltEx c`**: the actual tilt as a `HeatGainEx.HeatLogTiltEx c (1/5)`: the heat measure (`HeatMeasure`), the slope
  `1/5` on `(0, π/2]` (`HeatTiltAway.imageSlope_away`), the bounds, the tail.
* **`err_small`**: its error is at most half the gain for `c ≤ 1/1000` (`e^{−π²/c} ≤ 20!(c/9)²⁰`).
* **`heatFamily`**: the family on `(0, 1/1000]`. **`jointExistenceWithGapAt₂_of_heatKernel`**: the terminal at
  `SO(3) × ℤ/2` from the actual heat-kernel flow; what remains is the model's side of the line: `ModelBound` (for this
  flow), the weights `w`, the count, and the mixing length.

Standard axioms (checked 2026-11-24).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.HeatFamily

open Real MeasureTheory Set
open YangMills.HeatSlope YangMills.HeatJacobi YangMills.HeatImages YangMills.HeatTiltAway YangMills.HeatTiltBound
  YangMills.HeatMeasure YangMills.HeatGainEx

/-! ## 1. The tail -/

lemma jacK_le {t : ℝ} (ht : 0 < t) (htπ : t ≤ π) : jacK t ≤ π / (4 * t ^ 2) := by
  have hπ := Real.pi_pos
  unfold jacK
  have h0 : 0 ≤ t / π := by positivity
  have h1 : t / π ≤ 1 := by rw [div_le_one hπ]; exact htπ
  have hr : t / π ≤ (t / π) ^ (1 / 2 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_ge (by positivity : 0 < t / π) h1 (show (1 / 2 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have hp : 0 < (t / π) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have : 4 * t ^ 2 = 4 * t * (t / π) * π := by field_simp
  rw [this]
  have h4 : 0 ≤ 4 * t := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hr h4]

/-- `τ(c) = 3072 π⁴ e^{−π²/c}/c³`. -/
def tauH (c : ℝ) : ℝ := 3072 * π ^ 4 * Real.exp (-(π ^ 2 / c)) / c ^ 3

lemma dens_le_tail {c θ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hθ : θ ∈ Ioo (π / 2) π) :
    dens c θ ≤ 6144 * π ^ 3 * Real.exp (-(π ^ 2 / c)) / c ^ 3 := by
  have hπ := Real.pi_pos
  have h3 := Real.pi_gt_three
  have hc4 : 0 < c / 4 := by positivity
  have hθ' : θ ∈ Ioo 0 π := ⟨by linarith [hθ.1], hθ.2⟩
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ'.1 hθ'.2
  have hs1 : Real.sin θ ≤ 1 := Real.sin_le_one θ
  unfold dens
  rw [heatClass_eq_img hc4]
  have e1 : c / 4 / 4 = c / 16 := by ring
  rw [e1]
  have hH := imgSum_le_near_pi hc4 (by linarith) (by linarith [hθ.1]) hθ.2.le
  have hH0 := imgSum_pos hc4 (by linarith) hθ'
  have hH1 : imgSum (c / 4) θ ≤ 16 * π ^ 3 / c := by
    refine hH.trans ?_
    rw [div_le_div_iff₀ hc4 hc]
    have hφ : π - θ ≤ π / 2 := by linarith [hθ.1]
    nlinarith [mul_le_mul_of_nonneg_left hφ (by positivity : (0 : ℝ) ≤ 8 * π ^ 2 * c)]
  have hK := jacK_le (by positivity : 0 < c / 16) (by linarith)
  have hK0 := jacK_pos (by positivity : 0 < c / 16)
  have hK1 : jacK (c / 16) ≤ 64 * π / c ^ 2 := by
    refine hK.trans (le_of_eq ?_)
    field_simp; ring
  have hE1 : Real.exp (c / 16) ≤ 3 := by
    have : Real.exp (c / 16) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
    have h2 := Real.exp_one_lt_d9
    linarith
  have hE2 : Real.exp (-(θ ^ 2 / (c / 4))) ≤ Real.exp (-(π ^ 2 / c)) := by
    apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff, div_le_div_iff₀ hc hc4]
    have hsq : (π / 2) ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ (by positivity) hθ.1.le 2
    nlinarith [mul_le_mul_of_nonneg_right hsq hc.le]
  have e2 : 2 / π * Real.sin θ ^ 2 * (Real.exp (c / 16) * jacK (c / 16) * Real.exp (-(θ ^ 2 / (c / 4)))
      * imgSum (c / 4) θ / Real.sin θ)
      = 2 / π * Real.sin θ * (Real.exp (c / 16) * jacK (c / 16) * Real.exp (-(θ ^ 2 / (c / 4)))
        * imgSum (c / 4) θ) := by field_simp
  rw [e2]
  have hpos1 := Real.exp_pos (c / 16)
  have hpos2 := Real.exp_pos (-(θ ^ 2 / (c / 4)))
  calc 2 / π * Real.sin θ * (Real.exp (c / 16) * jacK (c / 16) * Real.exp (-(θ ^ 2 / (c / 4))) * imgSum (c / 4) θ)
      ≤ 2 / π * 1 * (3 * (64 * π / c ^ 2) * Real.exp (-(π ^ 2 / c)) * (16 * π ^ 3 / c)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hs1 (by positivity)) _ (by positivity) (by positivity)
        apply mul_le_mul _ hH1 hH0.le (by positivity)
        apply mul_le_mul _ hE2 hpos2.le (by positivity)
        exact mul_le_mul hE1 hK1 hK0.le (by norm_num)
    _ = 6144 * π ^ 3 * Real.exp (-(π ^ 2 / c)) / c ^ 3 := by field_simp; ring

/-- **The tail**: `ρ_c(π/2, π) ≤ τ(c)`. -/
theorem heatMeasure_tail {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    heatMeasure c (Ioo (π / 2) π) ≤ ENNReal.ofReal (tauH c) := by
  have hπ := Real.pi_pos
  unfold heatMeasure
  rw [withDensity_apply _ measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
  set D := 6144 * π ^ 3 * Real.exp (-(π ^ 2 / c)) / c ^ 3 with hD
  have hle : ∀ θ ∈ Ioo (π / 2) π ∩ Ioo 0 π,
      ENNReal.ofReal (2 / π * Real.sin θ ^ 2 * heatClass (c / 4) θ) ≤ ENNReal.ofReal D := by
    intro θ hθ
    exact ENNReal.ofReal_le_ofReal (dens_le_tail hc hc1 hθ.1)
  calc ∫⁻ θ in Ioo (π / 2) π ∩ Ioo 0 π, ENNReal.ofReal (2 / π * Real.sin θ ^ 2 * heatClass (c / 4) θ)
      ≤ ∫⁻ _ in Ioo (π / 2) π ∩ Ioo 0 π, ENNReal.ofReal D :=
        setLIntegral_mono measurable_const hle
    _ = ENNReal.ofReal D * volume (Ioo (π / 2) π ∩ Ioo 0 π) := by
        rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    _ ≤ ENNReal.ofReal D * volume (Ioo (π / 2) π) := by
        gcongr; exact inter_subset_left
    _ = ENNReal.ofReal D * ENNReal.ofReal (π - π / 2) := by rw [Real.volume_Ioo]
    _ = ENNReal.ofReal (tauH c) := by
        rw [← ENNReal.ofReal_mul (by rw [hD]; positivity)]
        congr 1
        rw [hD]; unfold tauH; ring

/-! ## 2. The tilt: continuity, bounds, integrability, a positive mean -/

theorem tilt_continuousOn {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) : ContinuousOn (tilt c) (Ioo 0 π) := by
  unfold tilt
  exact ((heatClass_continuousOn hc).pow 4).div (heatClass_continuousOn (by positivity))
    (fun θ hθ => (heat_pos c hc hc1 θ hθ).2.ne')

lemma tilt_pos {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : 0 < tilt c θ := by
  unfold tilt
  have := heat_pos c hc hc1 θ hθ
  exact div_pos (pow_pos this.1 4) this.2

lemma tilt_eq {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    tilt c θ = tiltConst c * rhat c θ :=
  tilt_eq_rhat hc hθ (imgSum_pos (by positivity) (by linarith) hθ).ne'

lemma tilt_le {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    tilt c θ ≤ tiltConst c * (1024 * π ^ 11 / c ^ 4) := by
  rw [tilt_eq hc hc1 hθ]
  exact mul_le_mul_of_nonneg_left (rhat_le hc hc1 hθ) (tiltConst_pos hc).le

lemma tilt_ge {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {θ : ℝ} (hθ : θ ∈ Ioc 0 (π / 2)) :
    tiltConst c * (9 / 10) ≤ tilt c θ := by
  have hπ := Real.pi_pos
  have hθ' : θ ∈ Ioo 0 π := ⟨hθ.1, by linarith [hθ.2]⟩
  rw [tilt_eq hc hc1 hθ']
  exact mul_le_mul_of_nonneg_left (rhat_bounds_away hc hc1 hθ.1 hθ.2).1 (tiltConst_pos hc).le

lemma tilt_aesm {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) : AEStronglyMeasurable (tilt c) (heatMeasure c) :=
  ((tilt_continuousOn hc hc1).aestronglyMeasurable measurableSet_Ioo).mono_ac
    (withDensity_absolutelyContinuous _ _)

theorem tilt_integrable {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) : Integrable (tilt c) (heatMeasure c) := by
  haveI := heatMeasure_prob hc hc1
  refine Integrable.of_bound (tilt_aesm hc hc1) (tiltConst c * (1024 * π ^ 11 / c ^ 4)) ?_
  filter_upwards [heatMeasure_supp c] with θ hθ
  rw [Real.norm_eq_abs, abs_of_pos (tilt_pos hc hc1 hθ)]
  exact tilt_le hc hc1 hθ

theorem tiltcos_integrable {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    Integrable (fun θ => tilt c θ * Real.cos θ) (heatMeasure c) := by
  haveI := heatMeasure_prob hc hc1
  refine Integrable.of_bound ((tilt_aesm hc hc1).mul Real.continuous_cos.aestronglyMeasurable)
    (tiltConst c * (1024 * π ^ 11 / c ^ 4)) ?_
  filter_upwards [heatMeasure_supp c] with θ hθ
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (tilt_pos hc hc1 hθ)]
  calc tilt c θ * |Real.cos θ| ≤ tilt c θ * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (tilt_pos hc hc1 hθ).le
    _ ≤ _ := by rw [mul_one]; exact tilt_le hc hc1 hθ

/-- **The bond-moved mean is positive** once the tail is small against the bounds. -/
theorem tilt_bm_pos {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hsmall : (1024 * π ^ 11 / c ^ 4 + 9 / 10) * tauH c < 9 / 10 * Real.exp (-(3 * c / 16))) :
    0 < ∫ θ, tilt c θ * Real.cos θ ∂heatMeasure c := by
  haveI := heatMeasure_prob hc hc1
  have hπ := Real.pi_pos
  set S₂ := Ioo (π / 2) π with hS₂
  have hS₂m : MeasurableSet S₂ := measurableSet_Ioo
  set A := tiltConst c with hA
  have hA0 : 0 < A := tiltConst_pos hc
  set Mh := 1024 * π ^ 11 / c ^ 4 with hMh
  -- `tilt cos ≥ A (9/10) cos − A (Mh + 9/10) 1_{S₂}`
  have hpt : ∀ᵐ θ ∂heatMeasure c,
      A * (9 / 10) * Real.cos θ - S₂.indicator (fun _ => A * (Mh + 9 / 10)) θ ≤ tilt c θ * Real.cos θ := by
    filter_upwards [heatMeasure_supp c] with θ hθ
    by_cases h : θ ∈ S₂
    · rw [Set.indicator_of_mem h]
      have hcos : Real.cos θ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt h.1 (by linarith [h.2])
      have h1 := tilt_le hc hc1 hθ
      have h2 := Real.neg_one_le_cos θ
      have hp := tilt_pos hc hc1 hθ
      nlinarith
    · rw [Set.indicator_of_notMem h]
      have hθ2 : θ ≤ π / 2 := by
        by_contra hh; exact h ⟨lt_of_not_ge hh, hθ.2⟩
      have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ2⟩
      have h1 := tilt_ge hc hc1 ⟨hθ.1, hθ2⟩
      nlinarith
  have hcosI : Integrable (fun θ => Real.cos θ) (heatMeasure c) :=
    Integrable.of_bound Real.continuous_cos.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one x)
  have hlowI : Integrable (fun θ => A * (9 / 10) * Real.cos θ - S₂.indicator (fun _ => A * (Mh + 9 / 10)) θ)
      (heatMeasure c) := (hcosI.const_mul _).sub ((integrable_const _).indicator hS₂m)
  have hi := integral_mono_ae hlowI (tiltcos_integrable hc hc1) hpt
  rw [integral_sub (hcosI.const_mul _) ((integrable_const _).indicator hS₂m), MeasureTheory.integral_const_mul,
    integral_indicator_const _ hS₂m, heatMeasure_cos hc hc1] at hi
  have htail : (heatMeasure c).real S₂ ≤ tauH c :=
    ENNReal.toReal_le_of_le_ofReal (by unfold tauH; positivity) (heatMeasure_tail hc hc1)
  have hM0 : 0 ≤ A * (Mh + 9 / 10) := by rw [hMh]; positivity
  have h3 : (heatMeasure c).real S₂ • (A * (Mh + 9 / 10)) ≤ tauH c * (A * (Mh + 9 / 10)) := by
    rw [smul_eq_mul]; exact mul_le_mul_of_nonneg_right htail hM0
  have h4 : A * ((Mh + 9 / 10) * tauH c) < A * (9 / 10 * Real.exp (-(3 * c / 16))) :=
    mul_lt_mul_of_pos_left hsmall hA0
  nlinarith

/-! ## 3. The numbers, for `c ≤ 1/1000` -/

lemma X_le {c : ℝ} (hc : 0 < c) : Real.exp (-(π ^ 2 / c)) ≤ (Nat.factorial 20 : ℝ) * (c / 9) ^ 20 := by
  have h3 := Real.pi_gt_three
  have hT := T_bound (T := 9 / c) (by positivity) 20
  have h1 : Real.exp (-(π ^ 2 / c)) ≤ Real.exp (-(9 / c)) :=
    Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right (by nlinarith) hc.le))
  have hpos : 0 < (9 / c) ^ 20 := by positivity
  have h2 : Real.exp (-(9 / c)) ≤ (Nat.factorial 20 : ℝ) / (9 / c) ^ 20 := by
    rw [le_div_iff₀ hpos]; linarith [hT]
  have e : (Nat.factorial 20 : ℝ) / (9 / c) ^ 20 = (Nat.factorial 20 : ℝ) * (c / 9) ^ 20 := by
    rw [div_pow, div_pow]; field_simp
  linarith

/-- The constant of `M̂ τ ≤ K c¹³`. -/
def Kc : ℝ := 1024 * 3072 * 4 ^ 15 * (Nat.factorial 20 : ℝ) / 9 ^ 20

lemma Mtau_le {c : ℝ} (hc : 0 < c) : 1024 * π ^ 11 / c ^ 4 * tauH c ≤ Kc * c ^ 13 := by
  have hπ := Real.pi_pos
  have hπ4 : π ≤ 4 := by have := Real.pi_lt_d2; linarith
  have hπ15 : π ^ 15 ≤ 4 ^ 15 := pow_le_pow_left₀ hπ.le hπ4 15
  have hX := X_le hc
  have hX0 := Real.exp_pos (-(π ^ 2 / c))
  unfold tauH Kc
  have e : 1024 * π ^ 11 / c ^ 4 * (3072 * π ^ 4 * Real.exp (-(π ^ 2 / c)) / c ^ 3)
      = 1024 * 3072 * π ^ 15 * Real.exp (-(π ^ 2 / c)) / c ^ 7 := by field_simp
  rw [e, div_le_iff₀ (by positivity)]
  have e2 : 1024 * 3072 * 4 ^ 15 * (Nat.factorial 20 : ℝ) / 9 ^ 20 * c ^ 13 * c ^ 7
      = 1024 * 3072 * 4 ^ 15 * ((Nat.factorial 20 : ℝ) * (c / 9) ^ 20) := by field_simp
  rw [e2]
  have h0 : (0 : ℝ) ≤ 1024 * 3072 := by norm_num
  calc 1024 * 3072 * π ^ 15 * Real.exp (-(π ^ 2 / c))
      ≤ 1024 * 3072 * 4 ^ 15 * Real.exp (-(π ^ 2 / c)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hπ15 h0) hX0.le
    _ ≤ 1024 * 3072 * 4 ^ 15 * ((Nat.factorial 20 : ℝ) * (c / 9) ^ 20) :=
        mul_le_mul_of_nonneg_left hX (by positivity)

lemma tau_le_Mtau {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) : tauH c ≤ 1024 * π ^ 11 / c ^ 4 * tauH c := by
  have hπ := Real.pi_pos
  have h3 := Real.pi_gt_three
  have ht : 0 ≤ tauH c := by unfold tauH; positivity
  have h1 : 1 ≤ 1024 * π ^ 11 / c ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    have : c ^ 4 ≤ 1 := pow_le_one₀ hc.le hc1
    have : (1 : ℝ) ≤ π ^ 11 := one_le_pow₀ (by linarith)
    nlinarith
  nlinarith

lemma Kc_small : Kc * (1 / 1000) ^ 11 ≤ 1 / 10 ^ 10 := by
  unfold Kc
  norm_num [Nat.factorial]

lemma Mtau_small {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1 / 1000) :
    1024 * π ^ 11 / c ^ 4 * tauH c ≤ c ^ 2 / 10 ^ 10 := by
  refine (Mtau_le hc).trans ?_
  have hK0 : 0 ≤ Kc := by unfold Kc; positivity
  have h11 : c ^ 11 ≤ (1 / 1000) ^ 11 := pow_le_pow_left₀ hc.le hc1 11
  have e : c ^ 13 = c ^ 11 * c ^ 2 := by ring
  rw [e]
  calc Kc * (c ^ 11 * c ^ 2) ≤ Kc * ((1 / 1000) ^ 11 * c ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h11 (sq_nonneg c)) hK0
    _ = (Kc * (1 / 1000) ^ 11) * c ^ 2 := by ring
    _ ≤ (1 / 10 ^ 10) * c ^ 2 := mul_le_mul_of_nonneg_right Kc_small (sq_nonneg c)
    _ = c ^ 2 / 10 ^ 10 := by ring

lemma tau_le_half {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1 / 1000) : tauH c ≤ 1 / 2 := by
  have h1 := tau_le_Mtau hc (by linarith)
  have h2 := Mtau_small hc hc1
  have h3 : c ^ 2 ≤ 1 := by nlinarith
  have : c ^ 2 / 10 ^ 10 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  linarith

lemma small_bm {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1 / 1000) :
    (1024 * π ^ 11 / c ^ 4 + 9 / 10) * tauH c < 9 / 10 * Real.exp (-(3 * c / 16)) := by
  have h1 := tau_le_Mtau hc (by linarith)
  have h2 := Mtau_small hc hc1
  have h3 : c ^ 2 ≤ 1 := by nlinarith
  have hE : 1 - 3 * c / 16 ≤ Real.exp (-(3 * c / 16)) := by
    have := Real.add_one_le_exp (-(3 * c / 16)); linarith
  have : (1024 * π ^ 11 / c ^ 4 + 9 / 10) * tauH c
      = 1024 * π ^ 11 / c ^ 4 * tauH c + 9 / 10 * tauH c := by ring
  rw [this]
  have h4 : c ^ 2 / 10 ^ 10 ≤ 1 / 10 ^ 10 := by
    apply div_le_div_of_nonneg_right h3 (by norm_num)
  nlinarith

/-! ## 4. The actual tilt with an exceptional set, and the family -/

lemma rises_tilt {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1 / 1000) :
    ∀ x ∈ Ioc 0 (π / 2), ∀ y ∈ Ioc 0 (π / 2), y ≤ x →
      1 / 5 * ((1 - Real.cos x) - (1 - Real.cos y)) ≤ Real.log (tilt c x) - Real.log (tilt c y) := by
  intro x hx y hy hyx
  have hπ := Real.pi_pos
  have hc' : c ≤ 1 := by linarith
  have hc4 : 0 < c / 4 := by positivity
  have hx' : x ∈ Ioo 0 π := ⟨hx.1, by linarith [hx.2]⟩
  have hy' : y ∈ Ioo 0 π := ⟨hy.1, by linarith [hy.2]⟩
  rw [log_tilt_eq hc hx' (imgSum_pos hc hc' hx') (imgSum_pos hc4 (by linarith) hx'),
    log_tilt_eq hc hy' (imgSum_pos hc hc' hy') (imgSum_pos hc4 (by linarith) hy')]
  have h := imageSlope_away (cs := c) hc' hc le_rfl hy.1 hyx hx.2
  unfold Psi at h
  have hs := sNear_lt_thousandth hc hc'
  have hΔ := h_mono hy.1.le (by linarith [hx.2]) hyx
  have : 1 / 5 * ((1 - Real.cos x) - (1 - Real.cos y))
      ≤ (1 - 800 * sNear c) * ((1 - Real.cos x) - (1 - Real.cos y)) :=
    mul_le_mul_of_nonneg_right (by linarith) hΔ
  linarith

/-- **The actual tilt as a tilt with an exceptional set**, at `c ∈ (0, 1/1000]`. -/
def tiltEx (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1 / 1000) : HeatLogTiltEx c (1 / 5) where
  ρ := heatMeasure c
  prob := heatMeasure_prob hc (by linarith)
  supp := heatMeasure_supp c
  r := tilt c
  r_pos := fun θ hθ => tilt_pos hc (by linarith) hθ
  rises := rises_tilt hc hc1
  M := tiltConst c * (1024 * π ^ 11 / c ^ 4)
  r_le := fun θ hθ => tilt_le hc (by linarith) hθ
  r₀ := tiltConst c * (9 / 10)
  r₀_pos := by have := tiltConst_pos hc; positivity
  r_ge := fun θ hθ => tilt_ge hc (by linarith) hθ
  τ := tauH c
  τ_nonneg := by unfold tauH; have := Real.pi_pos; positivity
  τ_le := tau_le_half hc hc1
  tail := heatMeasure_tail hc (by linarith)
  r_int := tilt_integrable hc (by linarith)
  rcos_int := tiltcos_integrable hc (by linarith)
  cos_mean := heatMeasure_cos hc (by linarith)
  cos2_mean := heatMeasure_cos2 hc (by linarith)
  bm_pos := tilt_bm_pos hc (by linarith) (small_bm hc hc1)

/-- **Its error is at most half the gain** for `c ≤ 1/1000`. -/
theorem err_small {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1 / 1000) :
    (tiltEx c hc hc1).err ≤ 3 * (1 / 5) / (256 * Zb c (1 / 5)) * c ^ 2 * Real.exp (-(c / 2)) := by
  have hπ := Real.pi_pos
  have hA := tiltConst_pos hc
  have hτ0 : 0 ≤ tauH c := by unfold tauH; positivity
  have hτ1 := tau_le_half hc hc1
  have hMt := Mtau_small hc hc1
  show 2 * (tiltConst c * (1024 * π ^ 11 / c ^ 4)) * Real.exp (4 * (1 / 5)) * tauH c
      / (tiltConst c * (9 / 10) * (1 - tauH c)) ≤ _
  -- the left side is at most `(40/3) M̂ τ`
  have he : Real.exp (4 * (1 / 5 : ℝ)) ≤ 3 := by
    have : Real.exp (4 * (1 / 5 : ℝ)) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
    have := Real.exp_one_lt_d9; linarith
  have hL : 2 * (tiltConst c * (1024 * π ^ 11 / c ^ 4)) * Real.exp (4 * (1 / 5)) * tauH c
      / (tiltConst c * (9 / 10) * (1 - tauH c)) ≤ 40 / 3 * (1024 * π ^ 11 / c ^ 4 * tauH c) := by
    rw [div_le_iff₀ (mul_pos (mul_pos hA (by norm_num)) (by linarith))]
    have hM0 : 0 ≤ 1024 * π ^ 11 / c ^ 4 * tauH c := by positivity
    have : 2 * (tiltConst c * (1024 * π ^ 11 / c ^ 4)) * Real.exp (4 * (1 / 5)) * tauH c
        = 2 * tiltConst c * Real.exp (4 * (1 / 5)) * (1024 * π ^ 11 / c ^ 4 * tauH c) := by ring
    rw [this]
    have h1 : 2 * tiltConst c * Real.exp (4 * (1 / 5)) ≤ 2 * tiltConst c * 3 :=
      mul_le_mul_of_nonneg_left he (by positivity)
    have h2 : 1 / 2 ≤ 1 - tauH c := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h1 hM0, mul_le_mul_of_nonneg_left h2 (mul_nonneg hA.le hM0)]
  -- the right side is at least `c² · 3/5120`
  have hZb : Zb c (1 / 5) ≤ 2 := by
    unfold Zb
    have : Real.exp (2 * (1 / 5 : ℝ)) ≤ 3 := by
      have : Real.exp (2 * (1 / 5 : ℝ)) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
      have := Real.exp_one_lt_d9; linarith
    have hc' : c ≤ 1 := by linarith
    nlinarith
  have hZ0 := Zb_pos hc.le (by norm_num : (0 : ℝ) ≤ 1 / 5)
  have hE : 1 / 2 ≤ Real.exp (-(c / 2)) := by
    have := Real.add_one_le_exp (-(c / 2)); linarith
  have hR : c ^ 2 * (3 / 5120) ≤ 3 * (1 / 5) / (256 * Zb c (1 / 5)) * c ^ 2 * Real.exp (-(c / 2)) := by
    have h1 : 3 / 2560 ≤ 3 * (1 / 5) / (256 * Zb c (1 / 5)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
    calc c ^ 2 * (3 / 5120) = 3 / 2560 * c ^ 2 * (1 / 2) := by ring
      _ ≤ 3 * (1 / 5) / (256 * Zb c (1 / 5)) * c ^ 2 * Real.exp (-(c / 2)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right h1 hc2) hE (by norm_num) (by positivity)
  have hmid : 40 / 3 * (1024 * π ^ 11 / c ^ 4 * tauH c) ≤ c ^ 2 * (3 / 5120) := by
    have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
    nlinarith
  linarith

/-- **The actual heat-kernel family on `(0, 1/1000]`.** -/
def heatFamily : HeatLogTiltExBelow (1 / 1000) (1 / 5) := fun c hc hcs => ⟨tiltEx c hc hcs, err_small hc hcs⟩

open YangMills.HeatDescent YangMills.TorusTwoD YangMills.MixingExponent YangMills.TwoComponent in
/-- **The terminal at `SO(3) × ℤ/2` from the actual heat-kernel flow.** The flow's gain is proved
(`heatFamily`, `HeatGainEx.RcapEx_gain`: `κ = kappaEx (1/1000) (1/5) > 0`); what remains is the model's side: the
weights `w`, the count, their defect against the model, and the mixing length. -/
theorem jointExistenceWithGapAt₂_of_heatKernel {c d C₁ : ℝ} {w : ℝ → Weights}
    (hw : ∀ β, 0 ≤ β → 0 < cOf (w β) ∧ HeatShaped (w β))
    (hcd : ∀ β, 0 ≤ β → (1 + kappaEx (1 / 1000) (1 / 5) * (1 / 1000)) / (kappaEx (1 / 1000) (1 / 5) * cOf (w β))
      ≤ c * β + d) (hC₁ : 0 ≤ C₁)
    (hB : HierarchicalDoor.ModelBound (heatFlow (RcapEx heatFamily)) w c d C₁)
    (hL : MixingLengthAt gauge₂ (HierarchicalDoor.mixScale c d (Real.exp (-((1 / 1000 : ℝ) / 4 * 3))))) :
    ConnectedStart.JointExistenceWithGapAt gauge₂ :=
  jointExistenceWithGapAt₂_of_logTiltsEx heatFamily (by norm_num) (by norm_num) hw hcd hC₁ hB hL

end YangMills.HeatFamily
