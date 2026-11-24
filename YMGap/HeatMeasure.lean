import YMGap.HeatTiltBound

/-!
# The heat measure: normalisation and the two moments, from character orthogonality (2026-11-24)

Tom, 2026-11-23: "please in order". The first open item of the `SO(3) × ℤ/2` line, step six: the classical facts of
`HeatSlope.heatMeasure c = (2/π) sin²θ w_{c/4}(θ) dθ` on `(0, π)`.

## What is here

* **Orthogonality** (`orth`): `∫_0^π sin(jθ) sin(kθ) dθ = (π/2) δ_{jk}` for `j, k ≥ 1`; the three moment integrals
  `∫_0^π sin θ sin((n+1)θ) f(θ) dθ` for `f = 1, cos θ, cos²θ` (`mom0`, `mom1`, `mom2`).
* **The character series**: `|sin((n+1)θ)| ≤ (n+1)|sin θ|` (`abs_sin_nat_mul_le`), so `heatClass t` is continuous on
  `(0, π)` (`heatClass_continuousOn`) and `sin θ · w_t(θ) = Σ (n+1) e^{−(t/4)n(n+2)} sin((n+1)θ)` there
  (`sin_mul_heatClass`).
* **Term by term** (`integral_series`): the series against `sin θ f(θ)` integrates term by term.
* **The measure** (`integral_heatMeasure`): `∫ g dρ_c = ∫_0^π (2/π) sin²θ w_{c/4}(θ) g(θ) dθ`. **`heatMeasure_prob`**,
  **`heatMeasure_cos`**, **`heatMeasure_cos2`**: `ρ_c` is a probability measure with `⟨cos θ⟩ = e^{−3c/16}` and
  `⟨cos² θ⟩ = (1 + 3e^{−c/2})/4`, for `c ∈ (0, 1]`.

Standard axioms (checked 2026-11-24).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.HeatMeasure

open Real MeasureTheory Set intervalIntegral
open YangMills.HeatSlope YangMills.HeatJacobi YangMills.HeatImages

/-! ## 1. Orthogonality -/

lemma integral_cos_int (m : ℤ) : ∫ θ in (0:ℝ)..π, Real.cos (m * θ) = if m = 0 then π else 0 := by
  split_ifs with h
  · subst h; simp
  · have hm : (m : ℝ) ≠ 0 := by exact_mod_cast h
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hm, integral_cos]
    simp [Real.sin_int_mul_pi]

lemma sin_mul_sin' (a b : ℝ) : Real.sin a * Real.sin b = (Real.cos (a - b) - Real.cos (a + b)) / 2 := by
  rw [Real.cos_sub, Real.cos_add]; ring

/-- **Orthogonality**: `∫_0^π sin(jθ) sin(kθ) dθ = (π/2) δ_{jk}` for `j, k ≥ 1`. -/
lemma orth (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    ∫ θ in (0:ℝ)..π, Real.sin (j * θ) * Real.sin (k * θ) = if j = k then π / 2 else 0 := by
  have e : (fun θ : ℝ => Real.sin (j * θ) * Real.sin (k * θ))
      = fun θ => (Real.cos (((j : ℤ) - k : ℤ) * θ) - Real.cos (((j : ℤ) + k : ℤ) * θ)) / 2 := by
    funext θ; rw [sin_mul_sin']; push_cast; ring_nf
  rw [e, intervalIntegral.integral_div, intervalIntegral.integral_sub
    (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    integral_cos_int, integral_cos_int]
  have hjk : ((j : ℤ) + k : ℤ) ≠ 0 := by omega
  rw [if_neg hjk]
  by_cases h : j = k
  · subst h; simp
  · have h' : ((j : ℤ) - k : ℤ) ≠ 0 := by omega
    rw [if_neg h', if_neg h]; simp

lemma mom0 (n : ℕ) :
    ∫ θ in (0:ℝ)..π, Real.sin (((n : ℝ) + 1) * θ) * Real.sin θ = if n = 0 then π / 2 else 0 := by
  have h := orth (n + 1) 1 (by omega) le_rfl
  push_cast at h
  simp only [one_mul] at h
  rw [h]

lemma mom1 (n : ℕ) :
    ∫ θ in (0:ℝ)..π, Real.sin (((n : ℝ) + 1) * θ) * Real.sin θ * Real.cos θ = if n = 1 then π / 4 else 0 := by
  have e : (fun θ : ℝ => Real.sin (((n : ℝ) + 1) * θ) * Real.sin θ * Real.cos θ)
      = fun θ => Real.sin (((n + 1 : ℕ) : ℝ) * θ) * Real.sin (((2 : ℕ) : ℝ) * θ) / 2 := by
    funext θ; push_cast; rw [Real.sin_two_mul]; ring
  rw [e, intervalIntegral.integral_div, orth (n + 1) 2 (by omega) (by norm_num)]
  by_cases hn : n = 1
  · subst hn; simp; ring
  · have : n + 1 ≠ 2 := by omega
    simp [this, hn]

lemma mom2 (n : ℕ) :
    ∫ θ in (0:ℝ)..π, Real.sin (((n : ℝ) + 1) * θ) * Real.sin θ * Real.cos θ ^ 2
      = (if n = 0 then π / 8 else 0) + (if n = 2 then π / 8 else 0) := by
  have e : (fun θ : ℝ => Real.sin (((n : ℝ) + 1) * θ) * Real.sin θ * Real.cos θ ^ 2)
      = fun θ => Real.sin (((n + 1 : ℕ) : ℝ) * θ) * Real.sin (((1 : ℕ) : ℝ) * θ) / 4
          + Real.sin (((n + 1 : ℕ) : ℝ) * θ) * Real.sin (((3 : ℕ) : ℝ) * θ) / 4 := by
    funext θ
    push_cast
    have h3 : Real.sin (3 * θ) = 3 * Real.sin θ - 4 * Real.sin θ ^ 3 := Real.sin_three_mul θ
    have hc : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by rw [← Real.sin_sq_add_cos_sq θ]; ring
    rw [h3, hc, one_mul]
    ring
  rw [e, intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    orth (n + 1) 1 (by omega) le_rfl, orth (n + 1) 3 (by omega) (by norm_num)]
  by_cases h0 : n = 0
  · subst h0; norm_num; ring
  · by_cases h2 : n = 2
    · subst h2; norm_num; ring
    · have a : n + 1 ≠ 1 := by omega
      have b : n + 1 ≠ 3 := by omega
      simp [b, h0, h2]

/-! ## 2. The character series -/

lemma abs_sin_nat_mul_le (n : ℕ) (θ : ℝ) : |Real.sin (n * θ)| ≤ n * |Real.sin θ| := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, Real.sin_add]
    calc |Real.sin (k * θ) * Real.cos θ + Real.cos (k * θ) * Real.sin θ|
        ≤ |Real.sin (k * θ) * Real.cos θ| + |Real.cos (k * θ) * Real.sin θ| := abs_add_le _ _
      _ = |Real.sin (k * θ)| * |Real.cos θ| + |Real.cos (k * θ)| * |Real.sin θ| := by rw [abs_mul, abs_mul]
      _ ≤ (k * |Real.sin θ|) * 1 + 1 * |Real.sin θ| := by
          gcongr
          · exact Real.abs_cos_le_one θ
          · exact Real.abs_cos_le_one _
      _ = ((k : ℝ) + 1) * |Real.sin θ| := by ring

/-- The character coefficient `(n+1) e^{−(t/4)n(n+2)}`. -/
def chCoef (t : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1) * Real.exp (-(t / 4 * ((n : ℝ) * ((n : ℝ) + 2))))

lemma chCoef_nonneg (t : ℝ) (n : ℕ) : 0 ≤ chCoef t n := by unfold chCoef; positivity

lemma chCoef_sq_summable {t : ℝ} (ht : 0 < t) : Summable fun n : ℕ => ((n : ℝ) + 1) * chCoef t n := by
  set r := Real.exp (-(t / 4)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by rw [hr, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hn : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1
  have s2 := summable_pow_mul_geometric_of_norm_lt_one 2 hn
  have s1 := summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have s0 := summable_geometric_of_lt_one hr0 hr1
  have hb : Summable fun n : ℕ => ((n : ℝ) ^ 2 * r ^ n) + 2 * ((n : ℝ) ^ 1 * r ^ n) + r ^ n :=
    (s2.add (s1.mul_left 2)).add s0
  refine Summable.of_nonneg_of_le (fun n => by have := chCoef_nonneg t n; positivity) (fun n => ?_) hb
  unfold chCoef
  have hrn : Real.exp (-(t / 4 * ((n : ℝ) * ((n : ℝ) + 2)))) ≤ r ^ n := by
    rw [hr, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : (n : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 2) := by nlinarith
    nlinarith
  have : ((n : ℝ) + 1) * (((n : ℝ) + 1) * Real.exp (-(t / 4 * ((n : ℝ) * ((n : ℝ) + 2)))))
      ≤ ((n : ℝ) + 1) ^ 2 * r ^ n := by
    have h0 : 0 ≤ ((n : ℝ) + 1) ^ 2 := by positivity
    calc ((n : ℝ) + 1) * (((n : ℝ) + 1) * Real.exp (-(t / 4 * ((n : ℝ) * ((n : ℝ) + 2)))))
        = ((n : ℝ) + 1) ^ 2 * Real.exp (-(t / 4 * ((n : ℝ) * ((n : ℝ) + 2)))) := by ring
      _ ≤ ((n : ℝ) + 1) ^ 2 * r ^ n := mul_le_mul_of_nonneg_left hrn h0
  refine this.trans (le_of_eq ?_)
  simp only [pow_one]
  ring

lemma chCoef_summable {t : ℝ} (ht : 0 < t) : Summable (chCoef t) :=
  Summable.of_nonneg_of_le (chCoef_nonneg t) (fun n => by
    have := chCoef_nonneg t n
    have h : chCoef t n ≤ ((n : ℝ) + 1) * chCoef t n := by
      have : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
      nlinarith
    exact h) (chCoef_sq_summable ht)

/-- **The heat kernel is continuous on `(0, π)`.** -/
theorem heatClass_continuousOn {t : ℝ} (ht : 0 < t) : ContinuousOn (heatClass t) (Ioo 0 π) := by
  unfold heatClass
  apply continuousOn_tsum (u := fun n : ℕ => ((n : ℝ) + 1) * chCoef t n)
  · intro n
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro θ hθ
    exact (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  · exact chCoef_sq_summable ht
  · intro n θ hθ
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hb := abs_sin_nat_mul_le (n + 1) θ
    push_cast at hb
    rw [abs_of_pos hs] at hb
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) * Real.exp (-(t / 4 * ((n : ℝ) * ((n : ℝ) + 2)))))]
    have h1 : |Real.sin (((n : ℝ) + 1) * θ)| / Real.sin θ ≤ (n : ℝ) + 1 := by
      rw [div_le_iff₀ hs]; linarith
    unfold chCoef
    calc ((n : ℝ) + 1) * Real.exp (-(t / 4 * ((n : ℝ) * ((n : ℝ) + 2)))) * (|Real.sin (((n : ℝ) + 1) * θ)| / Real.sin θ)
        ≤ ((n : ℝ) + 1) * Real.exp (-(t / 4 * ((n : ℝ) * ((n : ℝ) + 2)))) * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((n : ℝ) + 1) * (((n : ℝ) + 1) * Real.exp (-(t / 4 * ((n : ℝ) * ((n : ℝ) + 2))))) := by ring

/-- **`sin θ · w_t(θ)` is the sine series** on `sin θ ≠ 0`. -/
lemma sin_mul_heatClass (t θ : ℝ) (hs : Real.sin θ ≠ 0) :
    Real.sin θ * heatClass t θ = ∑' n : ℕ, chCoef t n * Real.sin (((n : ℝ) + 1) * θ) := by
  unfold heatClass
  rw [← tsum_mul_left]
  congr 1
  funext n
  unfold chCoef
  field_simp

/-! ## 3. Term by term -/

/-- **The sine series integrates term by term** against `sin θ g(θ)`, `|g| ≤ 1`. -/
theorem integral_series {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (ha : Summable a) {g : ℝ → ℝ} (hg : Continuous g)
    (hg1 : ∀ θ, |g θ| ≤ 1) :
    ∫ θ in (0:ℝ)..π, (∑' n, a n * Real.sin (((n : ℝ) + 1) * θ)) * Real.sin θ * g θ
      = ∑' n, a n * ∫ θ in (0:ℝ)..π, Real.sin (((n : ℝ) + 1) * θ) * Real.sin θ * g θ := by
  have hπ := Real.pi_pos
  have e : (fun θ => (∑' n, a n * Real.sin (((n : ℝ) + 1) * θ)) * Real.sin θ * g θ)
      = fun θ => ∑' n, a n * (Real.sin (((n : ℝ) + 1) * θ) * Real.sin θ * g θ) := by
    funext θ
    rw [mul_assoc, ← tsum_mul_right]
    congr 1; funext n; ring
  rw [e, intervalIntegral.integral_of_le hπ.le]
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable
      (fun θ => a n * (Real.sin (((n : ℝ) + 1) * θ) * Real.sin θ * g θ)) (volume.restrict (Ioc 0 π)) :=
    fun n => (continuous_const.mul ((by fun_prop : Continuous fun θ : ℝ => Real.sin (((n : ℝ) + 1) * θ)).mul
      Real.continuous_sin |>.mul hg)).aestronglyMeasurable
  have hbound : ∀ n : ℕ, ∫⁻ θ, ‖a n * (Real.sin (((n : ℝ) + 1) * θ) * Real.sin θ * g θ)‖ₑ
      ∂(volume.restrict (Ioc 0 π)) ≤ ENNReal.ofReal (a n) * ENNReal.ofReal π := by
    intro n
    calc ∫⁻ θ, ‖a n * (Real.sin (((n : ℝ) + 1) * θ) * Real.sin θ * g θ)‖ₑ ∂(volume.restrict (Ioc 0 π))
        ≤ ∫⁻ _, ENNReal.ofReal (a n) ∂(volume.restrict (Ioc 0 π)) := by
          apply lintegral_mono
          intro θ
          dsimp only
          rw [Real.enorm_eq_ofReal_abs]
          apply ENNReal.ofReal_le_ofReal
          rw [abs_mul, abs_of_nonneg (ha0 n), abs_mul, abs_mul]
          have h1 := Real.abs_sin_le_one (((n : ℝ) + 1) * θ)
          have h2 := Real.abs_sin_le_one θ
          have h3 := hg1 θ
          have : |Real.sin (((n : ℝ) + 1) * θ)| * |Real.sin θ| * |g θ| ≤ 1 := by
            have p1 : |Real.sin (((n : ℝ) + 1) * θ)| * |Real.sin θ| ≤ 1 :=
              mul_le_one₀ h1 (abs_nonneg _) h2
            exact mul_le_one₀ p1 (abs_nonneg _) h3
          nlinarith [ha0 n]
      _ = ENNReal.ofReal (a n) * ENNReal.ofReal π := by
          rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc, sub_zero]
  have hsum : ∑' n : ℕ, ∫⁻ θ, ‖a n * (Real.sin (((n : ℝ) + 1) * θ) * Real.sin θ * g θ)‖ₑ
      ∂(volume.restrict (Ioc 0 π)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbound)
    rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg ha0 ha]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [integral_tsum hmeas hsum]
  congr 1
  funext n
  rw [MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le hπ.le]

/-! ## 4. The measure -/

/-- The density of `ρ_c`: `(2/π) sin²θ w_{c/4}(θ)`. -/
def dens (c θ : ℝ) : ℝ := 2 / π * Real.sin θ ^ 2 * heatClass (c / 4) θ

lemma dens_continuousOn {c : ℝ} (hc : 0 < c) : ContinuousOn (dens c) (Ioo 0 π) :=
  (continuousOn_const.mul (Real.continuous_sin.pow 2).continuousOn).mul (heatClass_continuousOn (by positivity))

lemma dens_nonneg {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : 0 ≤ dens c θ := by
  unfold dens
  have := (YangMills.HeatImages.heat_pos c hc hc1 θ hθ).2
  have := Real.pi_pos
  positivity

lemma dens_eq_series (c : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    dens c θ = 2 / π * ((∑' n, chCoef (c / 4) n * Real.sin (((n : ℝ) + 1) * θ)) * Real.sin θ) := by
  unfold dens
  rw [← sin_mul_heatClass _ _ (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne']
  ring

/-- **Integrals against `ρ_c`** are integrals of `dens c · g` over `(0, π)`. -/
theorem integral_heatMeasure {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (g : ℝ → ℝ) :
    ∫ θ, g θ ∂heatMeasure c = ∫ θ in Ioo 0 π, dens c θ * g θ := by
  have hm : AEMeasurable (fun θ => (dens c θ).toNNReal) (volume.restrict (Ioo 0 π)) :=
    continuous_real_toNNReal.measurable.comp_aemeasurable ((dens_continuousOn hc).aemeasurable measurableSet_Ioo)
  have e : heatMeasure c = (volume.restrict (Ioo 0 π)).withDensity (fun θ => ((dens c θ).toNNReal : ENNReal)) := rfl
  rw [e, integral_withDensity_eq_integral_smul₀ hm]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (dens_nonneg hc hc1 hθ)]

/-- **The moments as series.** -/
theorem integral_dens_mul {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ} (hg : Continuous g) (hg1 : ∀ θ, |g θ| ≤ 1) :
    ∫ θ in Ioo 0 π, dens c θ * g θ
      = 2 / π * ∑' n, chCoef (c / 4) n * ∫ θ in (0:ℝ)..π, Real.sin (((n : ℝ) + 1) * θ) * Real.sin θ * g θ := by
  have hπ := Real.pi_pos
  rw [setIntegral_congr_fun measurableSet_Ioo (fun θ hθ => by
      show dens c θ * g θ = 2 / π * ((∑' n, chCoef (c / 4) n * Real.sin (((n : ℝ) + 1) * θ)) * Real.sin θ * g θ)
      rw [dens_eq_series c hθ]; ring)]
  rw [MeasureTheory.integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hπ.le,
    integral_series (chCoef_nonneg _) (chCoef_summable (by positivity)) hg hg1]

lemma chCoef_zero (t : ℝ) : chCoef t 0 = 1 := by unfold chCoef; simp

/-- **`ρ_c` has total mass `1`** (for `c ∈ (0, 1]`). -/
theorem heatMeasure_integral_one {c : ℝ} (hc : 0 < c) (_hc1 : c ≤ 1) :
    ∫ θ in Ioo 0 π, dens c θ = 1 := by
  have hπ := Real.pi_pos
  have h := integral_dens_mul hc (g := fun _ => 1) continuous_const (fun _ => by simp)
  simp only [mul_one] at h
  rw [h]
  have e : (fun n : ℕ => chCoef (c / 4) n * ∫ θ in (0:ℝ)..π, Real.sin (((n : ℝ) + 1) * θ) * Real.sin θ)
      = fun n => if n = 0 then π / 2 else 0 := by
    funext n
    rw [mom0]
    by_cases hn : n = 0
    · subst hn; simp [chCoef_zero]
    · simp [hn]
  rw [e, tsum_ite_eq]
  field_simp

theorem heatMeasure_prob {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) : IsProbabilityMeasure (heatMeasure c) := by
  constructor
  have hπ := Real.pi_pos
  have hdI : Integrable (dens c) (volume.restrict (Ioo 0 π)) := by
    have h := integral_dens_mul hc (g := fun _ => 1) continuous_const (fun _ => by simp)
    by_contra hni
    have h0 : ∫ θ in Ioo 0 π, dens c θ = 0 := integral_undef hni
    have h1 := heatMeasure_integral_one hc hc1
    linarith
  have e : heatMeasure c univ = ∫⁻ θ in Ioo 0 π, ENNReal.ofReal (dens c θ) := by
    unfold heatMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rfl
  rw [e, ← ofReal_integral_eq_lintegral_ofReal hdI
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun θ hθ => dens_nonneg hc hc1 hθ)),
    heatMeasure_integral_one hc hc1, ENNReal.ofReal_one]

/-- **`⟨cos θ⟩_{ρ_c} = e^{−3c/16}`.** -/
theorem heatMeasure_cos {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ∫ θ, Real.cos θ ∂heatMeasure c = Real.exp (-(3 * c / 16)) := by
  have hπ := Real.pi_pos
  rw [integral_heatMeasure hc hc1, integral_dens_mul hc Real.continuous_cos Real.abs_cos_le_one]
  have e : (fun n : ℕ => chCoef (c / 4) n * ∫ θ in (0:ℝ)..π, Real.sin (((n : ℝ) + 1) * θ) * Real.sin θ * Real.cos θ)
      = fun n => if n = 1 then chCoef (c / 4) 1 * (π / 4) else 0 := by
    funext n
    rw [mom1]
    by_cases hn : n = 1
    · subst hn; simp
    · simp [hn]
  rw [e, tsum_ite_eq]
  unfold chCoef
  push_cast
  have : -(c / 4 / 4 * ((1 : ℝ) * (1 + 2))) = -(3 * c / 16) := by ring
  rw [this]
  field_simp
  ring

/-- **`⟨cos² θ⟩_{ρ_c} = (1 + 3e^{−c/2})/4`.** -/
theorem heatMeasure_cos2 {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ∫ θ, Real.cos θ ^ 2 ∂heatMeasure c = (1 + 3 * Real.exp (-(c / 2))) / 4 := by
  have hπ := Real.pi_pos
  have hg1 : ∀ θ, |Real.cos θ ^ 2| ≤ 1 := fun θ => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ)
  rw [integral_heatMeasure hc hc1, integral_dens_mul hc (g := fun θ => Real.cos θ ^ 2) (by fun_prop) hg1]
  have e : (fun n : ℕ => chCoef (c / 4) n
        * ∫ θ in (0:ℝ)..π, Real.sin (((n : ℝ) + 1) * θ) * Real.sin θ * Real.cos θ ^ 2)
      = fun n => (if n = 0 then chCoef (c / 4) 0 * (π / 8) else 0)
          + (if n = 2 then chCoef (c / 4) 2 * (π / 8) else 0) := by
    funext n
    rw [mom2, mul_add]
    by_cases h0 : n = 0
    · subst h0; simp
    · by_cases h2 : n = 2
      · subst h2; simp
      · simp [h0, h2]
  have s0 : Summable fun n : ℕ => if n = 0 then chCoef (c / 4) 0 * (π / 8) else 0 :=
    (hasSum_ite_eq 0 _).summable
  have s2 : Summable fun n : ℕ => if n = 2 then chCoef (c / 4) 2 * (π / 8) else 0 :=
    (hasSum_ite_eq 2 _).summable
  rw [e, s0.tsum_add s2, tsum_ite_eq, tsum_ite_eq, chCoef_zero]
  unfold chCoef
  push_cast
  have : -(c / 4 / 4 * ((2 : ℝ) * (2 + 2))) = -(c / 2) := by ring
  rw [this]
  field_simp
  ring

end YangMills.HeatMeasure
