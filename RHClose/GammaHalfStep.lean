import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# RHClose.GammaHalfStep — the half-step Beta integral, uniformly on a right half-plane

Stage (A) of the analytic half of de Bruijn's Lemma 3 (the uniform initial strip for the budget
transforms; `RHClose/BUDGET-INITIAL-STRIP.md`). The budget transform expands into Bessel-type
integrals at half-integer shifts `ν − k/2`, so the relative size of consecutive half-steps must be
controlled **uniformly in `Im ν`** on a right half-plane — the uniformity caveat of the audit
(an estimate along the real axis, or in a fixed sector, does not suffice).

With `B(ν) = B(ν, ½) = Γ(ν)Γ(½)/Γ(ν+½)`:

* `Bh_mul` — the exact product `B(ν) · B(ν+½) · ν = π`;
* `Bh_sub_eq`, `ibp`, `norm_Bh_sub_le` — `B(ν) − B(ν+½) = ∫₀¹ x^{ν−1} φ(x) dx` with
  `φ(x) = √(1−x)/(1+√x)`, integrated by parts once:
  `|B(ν) − B(ν+½)| · |ν| ≤ (√π + 1)/(2√(Re ν))`;
* `ratio_close`, `ratio_le` — the bootstrap through the product identity:
  `|B(ν+½)/B(ν) − 1| ≤ 2/Re ν` for `Re ν ≥ 1`, with no dependence on `Im ν`;
* `sq_cone`, `re_sq_ge`, `norm_sq_le` — `B(ν)² = π/z` with `Re z ≥ −|z|/2`, `|z| ≥ (2/3) Re ν`;
* `re_pos`, `norm_le_two_re` — **the sector**: for `Re ν ≥ 6`, `Re B(ν) > 0` (connectedness of the
  half-plane; `B` is positive on the real axis and its real part never vanishes) and
  `|B(ν)| ≤ 2 Re B(ν)`.

No square root of `ν` is taken: downstream, the half-step ratio of the Bessel-type integrals is
compared with itself (`R_k = ρ^k (1 + O(1/Re ν))`), and only the sector and the size of
`ρ ∝ B(ν − ½)` are needed.

Corpus (the rebuild rule): the sweep recorded in `RHClose/BUDGET-INITIAL-STRIP.md` (SpherePacking +
Mathlib, `ClassicalRH`, `RiemannHypothesis`, `PrimeNumberTheoremAnd`; terms `Gamma`, `Gamma ratio`,
`Stirling`, `asymptotic`, `Bessel`) found no complex Gamma-ratio estimate; repeated here for
`betaIntegral`, `Gautschi`, `Wendel`, `Gamma_add_half` (hits: Mathlib `Gamma/Beta.lean`,
`RiemannHypothesis/DigammaQuarter.lean` — the duplication formula at `¼`, no ratio bound).
Stands on Mathlib `Analysis/SpecialFunctions/Gamma/Beta.lean` (`betaIntegral`,
`betaIntegral_convergent`, `Gamma_mul_Gamma_eq_betaIntegral`), `Gamma/Deriv.lean`
(`differentiableAt_Gamma`), `Gamma/Basic.lean` (`Gamma_ne_zero_of_re_pos`, `Real.Gamma_one_half_eq`),
`Analysis/Complex/Convex.lean` (`convex_halfSpace_re_ge`), `Topology/Connected/Basic.lean`
(`IsPreconnected.subset_left_of_subset_union`).
-/

namespace RHClose.GammaHalfStep

open Complex Set intervalIntegral
open scoped Interval

noncomputable section

/-- The half-step Beta integral `B(ν, ½)`. -/
abbrev Bh (ν : ℂ) : ℂ := betaIntegral ν (1 / 2)

theorem Gamma_half_sq : Complex.Gamma (1 / 2) ^ 2 = (Real.pi : ℂ) := by
  have h : Complex.Gamma (1 / 2) = ((Real.Gamma (1 / 2) : ℝ) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  rw [h, Real.Gamma_one_half_eq, ← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]

/-- **The half-step product.** `B(ν, ½) · B(ν + ½, ½) · ν = π`. -/
theorem Bh_mul (ν : ℂ) (hν : 0 < ν.re) : Bh ν * Bh (ν + 1 / 2) * ν = Real.pi := by
  have hhalf : (0 : ℝ) < (1 / 2 : ℂ).re := by norm_num
  have hν' : 0 < (ν + 1 / 2).re := by simp; linarith
  have h1 := Gamma_mul_Gamma_eq_betaIntegral hν hhalf
  have h2 := Gamma_mul_Gamma_eq_betaIntegral hν' hhalf
  have hsum : ν + 1 / 2 + 1 / 2 = ν + 1 := by ring
  rw [hsum, Complex.Gamma_add_one ν (fun h => by rw [h] at hν; simp at hν)] at h2
  have hG : Complex.Gamma ν ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hν
  have hG' : Complex.Gamma (ν + 1 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hν'
  have key : Complex.Gamma ν * Complex.Gamma (ν + 1 / 2) * Complex.Gamma (1 / 2) ^ 2 =
      Complex.Gamma ν * Complex.Gamma (ν + 1 / 2) * (Bh ν * Bh (ν + 1 / 2) * ν) := by
    calc Complex.Gamma ν * Complex.Gamma (ν + 1 / 2) * Complex.Gamma (1 / 2) ^ 2
        = (Complex.Gamma ν * Complex.Gamma (1 / 2)) * (Complex.Gamma (ν + 1 / 2) *
            Complex.Gamma (1 / 2)) := by ring
      _ = (Complex.Gamma (ν + 1 / 2) * Bh ν) * (ν * Complex.Gamma ν * Bh (ν + 1 / 2)) := by
            rw [h1, h2]
      _ = _ := by ring
  have hne : Complex.Gamma ν * Complex.Gamma (ν + 1 / 2) ≠ 0 := mul_ne_zero hG hG'
  have := mul_left_cancel₀ hne key
  rw [← this, Gamma_half_sq]

/-- The profile `φ(x) = √(1−x)/(1+√x)` of the half-step difference. -/
def phi (x : ℝ) : ℝ := Real.sqrt (1 - x) / (1 + Real.sqrt x)

theorem integrand_eq {ν : ℂ} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (x : ℂ) ^ (ν - 1) * (1 - (x : ℂ)) ^ ((1 / 2 : ℂ) - 1) -
        (x : ℂ) ^ (ν + 1 / 2 - 1) * (1 - (x : ℂ)) ^ ((1 / 2 : ℂ) - 1) =
      (x : ℂ) ^ (ν - 1) * (phi x : ℂ) := by
  obtain ⟨hx0, hx1⟩ := hx
  have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hsplit : (x : ℂ) ^ (ν + 1 / 2 - 1) = (x : ℂ) ^ (ν - 1) * (x : ℂ) ^ (1 / 2 : ℂ) := by
    rw [← cpow_add _ _ hxne]; ring_nf
  have hsq : (x : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt x : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx0.le]; push_cast; ring_nf
  have h1x : (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) := by push_cast; ring
  have hpow : (1 - (x : ℂ)) ^ ((1 / 2 : ℂ) - 1) = ((Real.sqrt (1 - x))⁻¹ : ℝ) := by
    rw [h1x, show (1 / 2 : ℂ) - 1 = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by linarith), Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith)]
  rw [hsplit, hsq, hpow]
  have hs1 : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr (by linarith)
  have hsx : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hreal : (Real.sqrt (1 - x))⁻¹ - Real.sqrt x * (Real.sqrt (1 - x))⁻¹ = phi x := by
    unfold phi
    have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
    have hsq1 : Real.sqrt (1 - x) ^ 2 = 1 - x := Real.sq_sqrt (by linarith)
    field_simp
    nlinarith [hsqx, hsq1]
  have : ((x : ℂ) ^ (ν - 1)) * (((Real.sqrt (1 - x))⁻¹ : ℝ) : ℂ) -
      (x : ℂ) ^ (ν - 1) * (Real.sqrt x : ℂ) * (((Real.sqrt (1 - x))⁻¹ : ℝ) : ℂ) =
      (x : ℂ) ^ (ν - 1) * ((((Real.sqrt (1 - x))⁻¹ - Real.sqrt x * (Real.sqrt (1 - x))⁻¹) : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, hreal]

/-- **The half-step difference as one integral.** -/
theorem Bh_sub_eq {ν : ℂ} (hν : 0 < ν.re) :
    Bh ν - Bh (ν + 1 / 2) = ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (ν - 1) * (phi x : ℂ) := by
  have hhalf : (0 : ℝ) < (1 / 2 : ℂ).re := by norm_num
  have hν' : 0 < (ν + 1 / 2).re := by simp; linarith
  unfold Bh betaIntegral
  rw [← intervalIntegral.integral_sub (betaIntegral_convergent hν hhalf)
    (betaIntegral_convergent hν' hhalf)]
  apply intervalIntegral.integral_congr_ae
  rw [MeasureTheory.ae_iff]
  apply MeasureTheory.measure_mono_null (t := {1})
  · intro x hx
    simp only [Set.mem_setOf_eq, Classical.not_imp] at hx
    obtain ⟨hmem, hne⟩ := hx
    rw [Set.uIoc_of_le zero_le_one] at hmem
    by_contra h1
    exact hne (integrand_eq ⟨hmem.1, lt_of_le_of_ne hmem.2 h1⟩)
  · exact MeasureTheory.measure_singleton 1

/-! ## The real half-step Beta integral and its size -/

/-- `∫₀¹ x^{b−1}(1−x)^{−1/2} dx`, the real half-step Beta integral. -/
def Rr (b : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, x ^ (b - 1) * (1 - x) ^ (-(1 / 2) : ℝ)

theorem Bh_ofReal {b : ℝ} (hb : 0 < b) : Bh (b : ℂ) = (Rr b : ℂ) := by
  unfold Bh betaIntegral Rr
  rw [← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le zero_le_one] at hx
  have hx0 : 0 ≤ x := hx.1
  have hx1 : 0 ≤ 1 - x := by linarith [hx.2]
  simp only
  rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
    show (b : ℂ) - 1 = ((b - 1 : ℝ) : ℂ) by push_cast; ring,
    show (1 / 2 : ℂ) - 1 = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow hx0, ← Complex.ofReal_cpow hx1]
  push_cast
  ring

theorem Rr_integrable {b : ℝ} (hb : 0 < b) :
    IntervalIntegrable (fun x : ℝ => x ^ (b - 1) * (1 - x) ^ (-(1 / 2) : ℝ)) MeasureTheory.volume 0 1 := by
  have hc := betaIntegral_convergent (u := (b : ℂ)) (v := 1 / 2) (by simpa using hb) (by norm_num)
  have hre : IntervalIntegrable (fun x : ℝ =>
      ((x : ℂ) ^ ((b : ℂ) - 1) * (1 - (x : ℂ)) ^ ((1 / 2 : ℂ) - 1)).re) MeasureTheory.volume 0 1 := by
    rw [intervalIntegrable_iff] at hc ⊢
    exact hc.re
  refine hre.congr (fun x hx => ?_)
  rw [Set.uIoc_of_le zero_le_one] at hx
  have hx0 : 0 ≤ x := hx.1.le
  have hx1 : 0 ≤ 1 - x := by linarith [hx.2]
  show ((x : ℂ) ^ ((b : ℂ) - 1) * (1 - (x : ℂ)) ^ ((1 / 2 : ℂ) - 1)).re = _
  rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
    show (b : ℂ) - 1 = ((b - 1 : ℝ) : ℂ) by push_cast; ring,
    show (1 / 2 : ℂ) - 1 = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow hx0, ← Complex.ofReal_cpow hx1, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem Rr_nonneg (b : ℝ) : 0 ≤ Rr b := by
  unfold Rr
  apply intervalIntegral.integral_nonneg zero_le_one
  intro x hx
  exact mul_nonneg (Real.rpow_nonneg hx.1 _) (Real.rpow_nonneg (by linarith [hx.2]) _)

/-- `∫₀¹ x^a (1−x)^{−1/2} ≤ √(π/(a+½))`, from the half-step product at real points and monotonicity. -/
theorem Rr_succ_le {a : ℝ} (ha : 1 / 2 ≤ a) : Rr (a + 1) ≤ Real.sqrt (Real.pi / (a + 1 / 2)) := by
  have hprod := Bh_mul ((a + 1 / 2 : ℝ) : ℂ) (by simp; linarith)
  have e1 : (((a + 1 / 2 : ℝ) : ℂ) + 1 / 2) = ((a + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [e1, Bh_ofReal (by linarith), Bh_ofReal (by linarith)] at hprod
  have hprodR : Rr (a + 1 / 2) * Rr (a + 1) * (a + 1 / 2) = Real.pi := by exact_mod_cast hprod
  have hmono : Rr (a + 1) ≤ Rr (a + 1 / 2) := by
    unfold Rr
    apply intervalIntegral.integral_mono_on zero_le_one (Rr_integrable (by linarith))
      (Rr_integrable (by linarith))
    intro x hx
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith [hx.2]) _)
    exact Real.rpow_le_rpow_of_exponent_ge' hx.1 hx.2 (by linarith) (by linarith)
  have hnn := Rr_nonneg (a + 1)
  have hsq : Rr (a + 1) ^ 2 ≤ Real.pi / (a + 1 / 2) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hmono hnn, hprodR]
  calc Rr (a + 1) = Real.sqrt (Rr (a + 1) ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt (Real.pi / (a + 1 / 2)) := Real.sqrt_le_sqrt hsq

/-! ## Integration by parts for the difference -/

def phi' (x : ℝ) : ℝ :=
  ((-(1 / (2 * Real.sqrt (1 - x)))) * (1 + Real.sqrt x) - Real.sqrt (1 - x) * (1 / (2 * Real.sqrt x))) /
    (1 + Real.sqrt x) ^ 2

theorem phi_continuous : Continuous phi := by
  unfold phi
  exact (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).div
    (continuous_const.add Real.continuous_sqrt) (fun x => by positivity)

theorem hasDerivAt_phi {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt phi (phi' x) x := by
  have h1 : HasDerivAt (fun y => Real.sqrt (1 - y)) (-(1 / (2 * Real.sqrt (1 - x)))) x := by
    have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := (hasDerivAt_id' x).const_sub 1
    have := (Real.hasDerivAt_sqrt (by linarith [hx.2] : (1 - x) ≠ 0)).comp x hsub
    exact this.congr_deriv (by ring)
  have h2 : HasDerivAt (fun y => 1 + Real.sqrt y) (1 / (2 * Real.sqrt x)) x := by
    have := (Real.hasDerivAt_sqrt hx.1.ne').const_add 1
    simpa using this
  have hden : 1 + Real.sqrt x ≠ 0 := by positivity
  exact h1.div h2 hden

theorem abs_phi'_le {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    |phi' x| ≤ 1 / (2 * Real.sqrt (1 - x)) + 1 / (2 * Real.sqrt x) := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
  have ht : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr (by linarith [hx.2])
  have ht1 : Real.sqrt (1 - x) ≤ 1 :=
    (Real.sqrt_le_sqrt (by linarith [hx.1] : 1 - x ≤ 1)).trans_eq Real.sqrt_one
  have hden : 1 + Real.sqrt x ≠ 0 := by positivity
  have hphi : phi' x = -(1 / (2 * Real.sqrt (1 - x) * (1 + Real.sqrt x)) +
      Real.sqrt (1 - x) / (2 * Real.sqrt x * (1 + Real.sqrt x) ^ 2)) := by
    unfold phi'
    field_simp
    ring
  set s := Real.sqrt x
  set t := Real.sqrt (1 - x)
  rw [hphi, abs_neg, abs_of_nonneg (by positivity)]
  have e1 : 1 / (2 * t * (1 + s)) ≤ 1 / (2 * t) := by
    apply one_div_le_one_div_of_le (by positivity); nlinarith
  have e2 : t / (2 * s * (1 + s) ^ 2) ≤ 1 / (2 * s) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg s, mul_pos hs hs]
  linarith


/-- The majorant of `‖x^ν φ'(x)‖`. -/
def Gmaj (σ x : ℝ) : ℝ := x ^ σ * (1 - x) ^ (-(1 / 2) : ℝ) / 2 + x ^ (σ - 1 / 2) / 2

theorem Gmaj_integrable {ν : ℂ} (hν : 1 ≤ ν.re) :
    IntervalIntegrable (Gmaj ν.re) MeasureTheory.volume 0 1 := by
  have ha := (Rr_integrable (b := ν.re + 1) (by linarith)).div_const 2
  have hb := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
    (r := ν.re - 1 / 2) (by linarith)).div_const 2
  refine (ha.add hb).congr (fun x _ => ?_)
  simp only [Gmaj]
  ring_nf

theorem norm_le_Gmaj {ν : ℂ} : ∀ x ∈ Ioo (0 : ℝ) 1, ‖(x : ℂ) ^ ν * (phi' x : ℂ)‖ ≤ Gmaj ν.re x := by
  intro x hx
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1, Complex.norm_real, Real.norm_eq_abs]
  have hb := abs_phi'_le hx
  have hxs : 0 ≤ x ^ ν.re := Real.rpow_nonneg hx.1.le _
  have e1 : x ^ ν.re * (1 / (2 * Real.sqrt (1 - x))) = x ^ ν.re * (1 - x) ^ (-(1 / 2) : ℝ) / 2 := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg (by linarith [hx.2])]; ring
  have e2 : x ^ ν.re * (1 / (2 * Real.sqrt x)) = x ^ (ν.re - 1 / 2) / 2 := by
    rw [Real.sqrt_eq_rpow, Real.rpow_sub hx.1]; field_simp
  calc x ^ ν.re * |phi' x| ≤ x ^ ν.re * (1 / (2 * Real.sqrt (1 - x)) + 1 / (2 * Real.sqrt x)) :=
        mul_le_mul_of_nonneg_left hb hxs
    _ = Gmaj ν.re x := by rw [mul_add, e1, e2]; rfl

/-- **Integration by parts.** `ν · ∫₀¹ x^{ν−1} φ = −∫₀¹ x^ν φ'`. -/
theorem ibp {ν : ℂ} (hν : 1 ≤ ν.re) :
    ν * (∫ x in (0 : ℝ)..1, (x : ℂ) ^ (ν - 1) * (phi x : ℂ)) =
      -∫ x in (0 : ℝ)..1, (x : ℂ) ^ ν * (phi' x : ℂ) := by
  have hν0 : ν ≠ 0 := fun h => by rw [h] at hν; norm_num at hν
  have hσ : 0 < ν.re := by linarith
  set F : ℝ → ℂ := fun x => (x : ℂ) ^ ν * (phi x : ℂ) with hFdef
  set F' : ℝ → ℂ := fun x => ν * ((x : ℂ) ^ (ν - 1) * (phi x : ℂ)) + (x : ℂ) ^ ν * (phi' x : ℂ)
    with hF'def
  have hcont : ContinuousOn F (Icc 0 1) := by
    intro x _
    exact ((continuousAt_ofReal_cpow_const x ν (Or.inl hσ)).mul
      (Complex.continuous_ofReal.comp phi_continuous).continuousAt).continuousWithinAt
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (F' x) x := by
    intro x hx
    have hc : HasDerivAt (fun y : ℝ => (y : ℂ) ^ ν) (ν * (x : ℂ) ^ (ν - 1)) x :=
      (Complex.hasStrictDerivAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr hx.1)).hasDerivAt.comp_ofReal
    have hp : HasDerivAt (fun y : ℝ => (phi y : ℂ)) (phi' x : ℂ) x := (hasDerivAt_phi hx).ofReal_comp
    exact (hc.mul hp).congr_deriv (by simp only [hF'def]; ring)
  -- integrability of the two parts
  have hmeas1 : MeasureTheory.AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (ν - 1) * (phi x : ℂ))
      (MeasureTheory.volume.restrict (Ι (0 : ℝ) 1)) := by
    apply Measurable.aestronglyMeasurable
    exact (Complex.continuous_ofReal.measurable.pow_const _).mul
      (Complex.continuous_ofReal.comp phi_continuous).measurable
  have hint1 : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (ν - 1) * (phi x : ℂ))
      MeasureTheory.volume 0 1 := by
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hmeas1 ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall ?_)
    intro x hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    show ‖(x : ℂ) ^ (ν - 1) * (phi x : ℂ)‖ ≤ 1
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1, Complex.norm_real, Real.norm_eq_abs]
    have h1 : x ^ (ν - 1).re ≤ 1 := Real.rpow_le_one hx.1.le hx.2 (by simp; linarith)
    have h2 : |phi x| ≤ 1 := by
      unfold phi
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
      have : Real.sqrt (1 - x) ≤ 1 :=
        (Real.sqrt_le_sqrt (by linarith [hx.1] : 1 - x ≤ 1)).trans_eq Real.sqrt_one
      linarith [Real.sqrt_nonneg x]
    calc x ^ (ν - 1).re * |phi x| ≤ 1 * 1 :=
          mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = 1 := by ring
  have hGint := Gmaj_integrable hν
  have hbound2 := norm_le_Gmaj (ν := ν)
  have hmeas2 : MeasureTheory.AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ ν * (phi' x : ℂ))
      (MeasureTheory.volume.restrict (Ι (0 : ℝ) 1)) := by
    apply Measurable.aestronglyMeasurable
    refine (Complex.continuous_ofReal.measurable.pow_const _).mul (Complex.measurable_ofReal.comp ?_)
    unfold phi'
    fun_prop
  have hint2 : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ ν * (phi' x : ℂ)) MeasureTheory.volume 0 1 := by
    refine hGint.mono_fun' hmeas2 ?_
    rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    rw [MeasureTheory.ae_iff]
    apply MeasureTheory.measure_mono_null (t := {1})
    · intro x hx
      simp only [Set.mem_setOf_eq, Classical.not_imp] at hx
      obtain ⟨hmem, hne⟩ := hx
      rw [Set.uIoc_of_le zero_le_one] at hmem
      by_contra h1
      exact hne (hbound2 x ⟨hmem.1, lt_of_le_of_ne hmem.2 h1⟩)
    · exact MeasureTheory.measure_singleton 1
  have hint : IntervalIntegrable F' MeasureTheory.volume 0 1 := (hint1.const_mul ν).add hint2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint
  have hF1 : F 1 = 0 := by simp [hFdef, phi]
  have hF0 : F 0 = 0 := by simp [hFdef, Complex.zero_cpow hν0]
  rw [hF1, hF0, sub_zero, hF'def, intervalIntegral.integral_add (hint1.const_mul ν) hint2,
    intervalIntegral.integral_const_mul] at hftc
  linear_combination hftc

/-- **The half-step difference is small.** -/
theorem norm_Bh_sub_le {ν : ℂ} (hν : 1 ≤ ν.re) :
    ‖Bh ν - Bh (ν + 1 / 2)‖ * ‖ν‖ ≤ (Real.sqrt Real.pi + 1) / (2 * Real.sqrt ν.re) := by
  have hσ : 0 < ν.re := by linarith
  have heq : (Bh ν - Bh (ν + 1 / 2)) * ν = -∫ x in (0 : ℝ)..1, (x : ℂ) ^ ν * (phi' x : ℂ) := by
    rw [Bh_sub_eq hσ, mul_comm, ibp hν]
  rw [← norm_mul, heq, norm_neg]
  have hbd : ‖∫ x in (0 : ℝ)..1, (x : ℂ) ^ ν * (phi' x : ℂ)‖ ≤ ∫ x in (0 : ℝ)..1, Gmaj ν.re x := by
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _ (Gmaj_integrable hν)
    rw [MeasureTheory.ae_iff]
    apply MeasureTheory.measure_mono_null (t := {1})
    · intro x hx
      simp only [Set.mem_setOf_eq, Classical.not_imp] at hx
      obtain ⟨hmem, hne⟩ := hx
      by_contra h1
      exact hne (norm_le_Gmaj x ⟨hmem.1, lt_of_le_of_ne hmem.2 h1⟩)
    · exact MeasureTheory.measure_singleton 1
  have hGval : ∫ x in (0 : ℝ)..1, Gmaj ν.re x = Rr (ν.re + 1) / 2 + 1 / (ν.re + 1 / 2) / 2 := by
    have ha := Rr_integrable (b := ν.re + 1) (by linarith)
    have hb := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := ν.re - 1 / 2)
      (by linarith)
    unfold Gmaj
    rw [intervalIntegral.integral_add (ha.div_const 2 |>.congr fun x _ => by ring_nf) (hb.div_const 2),
      intervalIntegral.integral_div, intervalIntegral.integral_div,
      integral_rpow (Or.inl (by linarith))]
    unfold Rr
    congr 2
    · apply intervalIntegral.integral_congr; intro x _; ring_nf
    · rw [Real.one_rpow, Real.zero_rpow (by linarith)]; ring_nf
  have hR := Rr_succ_le (a := ν.re) (by linarith)
  have hsq : Real.sqrt (Real.pi / (ν.re + 1 / 2)) ≤ Real.sqrt Real.pi / Real.sqrt ν.re := by
    rw [← Real.sqrt_div' _ hσ.le]
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_left Real.pi_pos.le hσ (by linarith)
  have hinv : 1 / (ν.re + 1 / 2) ≤ 1 / Real.sqrt ν.re := by
    apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr hσ)
    nlinarith [Real.sq_sqrt hσ.le, Real.sqrt_nonneg ν.re, sq_nonneg (Real.sqrt ν.re - 1)]
  have hspos : 0 < Real.sqrt ν.re := Real.sqrt_pos.mpr hσ
  calc ‖∫ x in (0 : ℝ)..1, (x : ℂ) ^ ν * (phi' x : ℂ)‖
      ≤ Rr (ν.re + 1) / 2 + 1 / (ν.re + 1 / 2) / 2 := hbd.trans hGval.le
    _ ≤ Real.sqrt Real.pi / Real.sqrt ν.re / 2 + 1 / Real.sqrt ν.re / 2 := by
        gcongr
        exact hR.trans hsq
    _ = (Real.sqrt Real.pi + 1) / (2 * Real.sqrt ν.re) := by field_simp

/-! ## The bootstrap and the Gamma half-step -/

/-- The constant `K₀ = (√π + 1)/2` of the difference bound. -/
def K0 : ℝ := (Real.sqrt Real.pi + 1) / 2

theorem K0_pos : 0 < K0 := by unfold K0; positivity

/-- **The ratio of consecutive half-steps is close to `1`.** With `r = B(ν+½,½)/B(ν,½)` and
`K = K₀/(√π Re ν)`: `|r − 1|² ≤ K² |r|`, hence `|r − 1| ≤ K + K²`. -/
theorem ratio_close {ν : ℂ} (hν : 1 ≤ ν.re) :
    ‖Bh (ν + 1 / 2) / Bh ν - 1‖ ≤
      K0 / (Real.sqrt Real.pi * ν.re) + (K0 / (Real.sqrt Real.pi * ν.re)) ^ 2 := by
  have hσ : 0 < ν.re := by linarith
  have hprod := Bh_mul ν hσ
  have hB : Bh ν ≠ 0 := by
    intro h; rw [h] at hprod; simp at hprod
    exact Real.pi_ne_zero (by exact_mod_cast hprod.symm)
  have hB' : Bh (ν + 1 / 2) ≠ 0 := by
    intro h; rw [h] at hprod; simp at hprod
    exact Real.pi_ne_zero (by exact_mod_cast hprod.symm)
  set r := Bh (ν + 1 / 2) / Bh ν with hrdef
  set K := K0 / (Real.sqrt Real.pi * ν.re) with hKdef
  have hK : 0 < K := div_pos K0_pos (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) hσ)
  have hdiff := norm_Bh_sub_le hν
  have hr1 : r - 1 = -((Bh ν - Bh (ν + 1 / 2)) / Bh ν) := by
    rw [hrdef]; field_simp; ring
  have hBsq : ‖Bh ν‖ ^ 2 * ‖r‖ * ‖ν‖ = Real.pi := by
    have : Bh ν ^ 2 * r * ν = (Real.pi : ℂ) := by rw [hrdef, ← hprod]; field_simp
    have h := congrArg norm this
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos] at h
    exact h
  have hnν : ν.re ≤ ‖ν‖ := Complex.re_le_norm ν
  have hνpos : 0 < ‖ν‖ := by linarith
  have hBpos : 0 < ‖Bh ν‖ := norm_pos_iff.mpr hB
  have hsq : ‖r - 1‖ ^ 2 ≤ K ^ 2 * ‖r‖ := by
    have hD : ‖Bh ν - Bh (ν + 1 / 2)‖ ^ 2 * ‖ν‖ ^ 2 ≤ K0 ^ 2 / ν.re := by
      have h2 := pow_le_pow_left₀ (by positivity) hdiff 2
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hσ.le] at h2
      calc _ ≤ _ := h2
        _ = K0 ^ 2 / ν.re := by unfold K0; ring
    have hD2 : ‖Bh ν - Bh (ν + 1 / 2)‖ ^ 2 ≤ K0 ^ 2 / (ν.re ^ 2 * ‖ν‖) := by
      have h3 : ‖Bh ν - Bh (ν + 1 / 2)‖ ^ 2 ≤ K0 ^ 2 / ν.re / ‖ν‖ ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; exact hD
      refine h3.trans ?_
      rw [div_div]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hnν (le_of_lt (mul_pos hσ hνpos))]
    have hrB : ‖r‖ * ‖Bh ν‖ ^ 2 = Real.pi / ‖ν‖ := by
      rw [eq_div_iff hνpos.ne']; linarith
    rw [hr1, norm_neg, norm_div, div_pow, div_le_iff₀ (by positivity), mul_assoc, hrB]
    refine hD2.trans (le_of_eq ?_)
    rw [hKdef, div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
    field_simp
  set e := ‖r - 1‖ with hedef
  have hrle : ‖r‖ ≤ 1 + e := by
    calc ‖r‖ = ‖(r - 1) + 1‖ := by ring_nf
      _ ≤ ‖r - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ = 1 + e := by rw [norm_one, hedef]; ring
  have he2 : e ^ 2 ≤ K ^ 2 * (1 + e) :=
    hsq.trans (mul_le_mul_of_nonneg_left hrle (by positivity))
  have he0 : 0 ≤ e := norm_nonneg _
  by_contra hgt
  push_neg at hgt
  have he_pos : 0 < e := by nlinarith
  have h1 : (K + K ^ 2) * e < e * e := mul_lt_mul_of_pos_right hgt he_pos
  have h2 : K * K < K * e := mul_lt_mul_of_pos_left (by nlinarith) hK
  nlinarith

theorem Bh_ne_zero {ν : ℂ} (hν : 0 < ν.re) : Bh ν ≠ 0 := by
  have hprod := Bh_mul ν hν
  intro h; rw [h] at hprod; simp at hprod
  exact Real.pi_ne_zero (by exact_mod_cast hprod.symm)

theorem K0_le : K0 ≤ Real.sqrt Real.pi := by
  unfold K0
  have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ Real.pi by linarith [Real.two_le_pi])
  rw [Real.sqrt_one] at h
  linarith

/-- **The half-step ratio, uniform form.** `|B(ν+½,½)/B(ν,½) − 1| ≤ 2/Re ν` for `Re ν ≥ 1`. -/
theorem ratio_le {ν : ℂ} (hν : 1 ≤ ν.re) : ‖Bh (ν + 1 / 2) / Bh ν - 1‖ ≤ 2 / ν.re := by
  have hσ : 0 < ν.re := by linarith
  have hsp : 0 < Real.sqrt Real.pi * ν.re := mul_pos (Real.sqrt_pos.mpr Real.pi_pos) hσ
  have hK : K0 / (Real.sqrt Real.pi * ν.re) ≤ 1 / ν.re := by
    rw [div_le_div_iff₀ hsp hσ]
    nlinarith [K0_le]
  have hK0 : 0 ≤ K0 / (Real.sqrt Real.pi * ν.re) := (div_pos K0_pos hsp).le
  have h2 : (K0 / (Real.sqrt Real.pi * ν.re)) ^ 2 ≤ 1 / ν.re := by
    calc _ ≤ (1 / ν.re) ^ 2 := pow_le_pow_left₀ hK0 hK 2
      _ ≤ 1 / ν.re := by
        rw [div_pow, one_pow]
        apply div_le_div_of_nonneg_left zero_le_one hσ
        nlinarith
  calc _ ≤ _ := ratio_close hν
    _ ≤ 1 / ν.re + 1 / ν.re := add_le_add hK h2
    _ = 2 / ν.re := by ring

/-- The square of the half-step integral is `π/z` with `z` in the half-plane cone
`Re z ≥ −|z|/2`, and `|z| ≥ (2/3) Re ν`. -/
theorem sq_cone {ν : ℂ} (hν : 6 ≤ ν.re) :
    ∃ z : ℂ, Bh ν ^ 2 * z = Real.pi ∧ -‖z‖ / 2 ≤ z.re ∧ 2 * ν.re / 3 ≤ ‖z‖ := by
  have hσ : 0 < ν.re := by linarith
  have hB := Bh_ne_zero hσ
  set r := Bh (ν + 1 / 2) / Bh ν with hrdef
  have hε : ‖r - 1‖ ≤ 1 / 3 := by
    refine (ratio_le (by linarith)).trans ?_
    rw [div_le_div_iff₀ hσ (by norm_num)]; linarith
  have hnν : ν.re ≤ ‖ν‖ := Complex.re_le_norm ν
  have hε0 : 0 ≤ ‖r - 1‖ := norm_nonneg _
  refine ⟨r * ν, ?_, ?_, ?_⟩
  · rw [hrdef, ← Bh_mul ν hσ]; field_simp
  · have hre : ν.re - ‖r - 1‖ * ‖ν‖ ≤ (r * ν).re := by
      have hz1 : r * ν = ν + (r - 1) * ν := by ring
      rw [hz1, Complex.add_re]
      have h := Complex.abs_re_le_norm ((r - 1) * ν)
      rw [norm_mul] at h
      linarith [neg_abs_le ((r - 1) * ν).re]
    have hnorm : ‖ν‖ ≤ ‖r * ν‖ + ‖r - 1‖ * ‖ν‖ := by
      calc ‖ν‖ = ‖r * ν - (r - 1) * ν‖ := by congr 1; ring
        _ ≤ ‖r * ν‖ + ‖(r - 1) * ν‖ := norm_sub_le _ _
        _ = ‖r * ν‖ + ‖r - 1‖ * ‖ν‖ := by rw [norm_mul (r - 1) ν]
    nlinarith [mul_le_mul_of_nonneg_right hε (norm_nonneg ν)]
  · have hnorm : ‖ν‖ ≤ ‖r * ν‖ + ‖r - 1‖ * ‖ν‖ := by
      calc ‖ν‖ = ‖r * ν - (r - 1) * ν‖ := by congr 1; ring
        _ ≤ ‖r * ν‖ + ‖(r - 1) * ν‖ := norm_sub_le _ _
        _ = ‖r * ν‖ + ‖r - 1‖ * ‖ν‖ := by rw [norm_mul (r - 1) ν]
    nlinarith [mul_le_mul_of_nonneg_right hε (norm_nonneg ν)]

theorem re_sq_ge {ν : ℂ} (hν : 6 ≤ ν.re) : -(‖Bh ν‖ ^ 2) / 2 ≤ (Bh ν ^ 2).re := by
  obtain ⟨z, hwz, hzre, -⟩ := sq_cone hν
  have hz0 : z ≠ 0 := by
    intro h; rw [h, mul_zero] at hwz; exact Real.pi_ne_zero (by exact_mod_cast hwz.symm)
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hp : Bh ν ^ 2 = (Real.pi : ℂ) / z := by rw [eq_div_iff hz0]; exact hwz
  have hnorm : ‖Bh ν‖ ^ 2 = Real.pi / ‖z‖ := by
    rw [← norm_pow, hp, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hre : (Bh ν ^ 2).re = Real.pi / ‖z‖ ^ 2 * z.re := by
    rw [hp, Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_eq_norm_sq]
    ring
  rw [hnorm, hre]
  have h : -(Real.pi / ‖z‖) / 2 = Real.pi / ‖z‖ ^ 2 * (-‖z‖ / 2) := by field_simp
  rw [h]
  exact mul_le_mul_of_nonneg_left hzre (by positivity)

theorem norm_sq_le {ν : ℂ} (hν : 6 ≤ ν.re) : ‖Bh ν‖ ^ 2 ≤ 3 * Real.pi / (2 * ν.re) := by
  obtain ⟨z, hwz, -, hz⟩ := sq_cone hν
  have hσ : 0 < ν.re := by linarith
  have hzpos : 0 < ‖z‖ := by linarith
  have hz0 : z ≠ 0 := norm_pos_iff.mp hzpos
  have hp : Bh ν ^ 2 = (Real.pi : ℂ) / z := by rw [eq_div_iff hz0]; exact hwz
  have hnorm : ‖Bh ν‖ ^ 2 = Real.pi / ‖z‖ := by
    rw [← norm_pow, hp, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hnorm, div_le_div_iff₀ hzpos (by positivity)]
  nlinarith [Real.pi_pos]

theorem sq_re_im (w : ℂ) : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by
  rw [pow_two, Complex.mul_re]; ring

theorem norm_sq_re_im (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

theorem re_ne_zero {ν : ℂ} (hν : 6 ≤ ν.re) : (Bh ν).re ≠ 0 := by
  intro h0
  have h := re_sq_ge hν
  have hB := Bh_ne_zero (by linarith : 0 < ν.re)
  rw [sq_re_im, norm_sq_re_im, h0] at h
  have him : (Bh ν).im = 0 := by nlinarith
  exact hB (Complex.ext_iff.mpr ⟨by simp [h0], by simp [him]⟩)

theorem Bh_eq_Gamma {ν : ℂ} (hν : 0 < ν.re) :
    Bh ν = Complex.Gamma ν * Complex.Gamma (1 / 2) / Complex.Gamma (ν + 1 / 2) := by
  have hhalf : (0 : ℝ) < (1 / 2 : ℂ).re := by norm_num
  have h := Gamma_mul_Gamma_eq_betaIntegral hν hhalf
  have hG : Complex.Gamma (ν + 1 / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  rw [eq_div_iff hG, h]; ring

theorem differentiableAt_Gamma_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Complex.Gamma s :=
  Complex.differentiableAt_Gamma s (fun m h => by
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])

theorem continuousOn_Bh : ContinuousOn Bh {ν : ℂ | 0 < ν.re} := by
  refine ContinuousOn.congr (f := fun ν => Complex.Gamma ν * Complex.Gamma (1 / 2) /
    Complex.Gamma (ν + 1 / 2)) ?_ (fun ν hν => Bh_eq_Gamma hν)
  intro ν hν
  have hν : 0 < ν.re := hν
  have h' : 0 < (ν + 1 / 2).re := by simp; linarith
  have hd : DifferentiableAt ℂ (fun ν => Complex.Gamma ν * Complex.Gamma (1 / 2) /
      Complex.Gamma (ν + 1 / 2)) ν := by
    apply DifferentiableAt.div
    · exact (differentiableAt_Gamma_of_re_pos hν).mul_const _
    · exact (differentiableAt_Gamma_of_re_pos h').comp ν (differentiableAt_id.add_const _)
    · exact Complex.Gamma_ne_zero_of_re_pos h'
  exact hd.continuousAt.continuousWithinAt

/-- **The half-step integral stays in the right half-plane** for `Re ν ≥ 6` (connectedness:
its real part never vanishes there and is positive on the real axis). -/
theorem re_pos {ν : ℂ} (hν : 6 ≤ ν.re) : 0 < (Bh ν).re := by
  set S : Set ℂ := {μ : ℂ | (6 : ℝ) ≤ μ.re} with hSdef
  have hS : IsPreconnected S := (convex_halfSpace_re_ge (r := 6)).isPreconnected
  have hcont : ContinuousOn Bh S :=
    continuousOn_Bh.mono (fun μ hμ => by
      simp only [hSdef, Set.mem_setOf_eq] at hμ ⊢; linarith)
  have himg : IsPreconnected (Bh '' S) := hS.image Bh hcont
  have hsub : Bh '' S ⊆ {w : ℂ | 0 < w.re} ∪ {w : ℂ | w.re < 0} := by
    rintro _ ⟨μ, hμ, rfl⟩
    rcases lt_or_gt_of_ne (re_ne_zero hμ) with h | h
    · exact Or.inr h
    · exact Or.inl h
  have h6 : 0 < (Bh ((6 : ℝ) : ℂ)).re := by
    have hb := Bh_ofReal (b := 6) (by norm_num)
    have hne := Bh_ne_zero (ν := ((6 : ℝ) : ℂ)) (by simp)
    rw [hb] at hne ⊢
    simp only [Complex.ofReal_re]
    have h0 := Rr_nonneg 6
    rcases h0.lt_or_eq with h | h
    · exact h
    · exact absurd (by rw [← h]; simp) hne
  have hdisj : Disjoint {w : ℂ | 0 < w.re} {w : ℂ | w.re < 0} := by
    rw [Set.disjoint_left]; intro w h1 h2
    simp only [Set.mem_setOf_eq] at h1 h2; linarith
  have key := IsPreconnected.subset_left_of_subset_union
    (isOpen_lt continuous_const Complex.continuous_re)
    (isOpen_lt Complex.continuous_re continuous_const) hdisj hsub
    ⟨Bh ((6 : ℝ) : ℂ), ⟨(6 : ℝ), by simp [hSdef], rfl⟩, h6⟩ himg
  exact key ⟨ν, hν, rfl⟩

/-- **The sector.** `|B(ν,½)| ≤ 2 Re B(ν,½)` for `Re ν ≥ 6`. -/
theorem norm_le_two_re {ν : ℂ} (hν : 6 ≤ ν.re) : ‖Bh ν‖ ≤ 2 * (Bh ν).re := by
  have h := re_sq_ge hν
  have hpos := re_pos hν
  rw [sq_re_im, norm_sq_re_im] at h
  have h4 : ‖Bh ν‖ ^ 2 ≤ (2 * (Bh ν).re) ^ 2 := by rw [norm_sq_re_im]; nlinarith
  nlinarith [norm_nonneg (Bh ν)]

end

end RHClose.GammaHalfStep
