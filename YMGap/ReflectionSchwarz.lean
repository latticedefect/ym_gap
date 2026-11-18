import YMGap.HalfEnergy

/-!
# The Schwarz inequality of reflection positivity, fibre by fibre (2026-11-18)

Tom, 2026-11-18: "Yes, build it" (the Tomboulis–Yaffe doubling on the joined lattice, the closing left open). The
doubling of a Wilson loop across a reflection plane (Tomboulis–Yaffe 1985; Kanazawa 2009, (34)–(39)) is the Schwarz
inequality of reflection positivity, with the links of the loop that lie in the plane kept as coefficients: for a
loop with one leg in the plane, `W = Σ_j c_j A_j` with `c_j` the matrix entries of the leg (shared links) and `A_j`
the entries of the rest (positive links). This file proves that inequality.

## What is here

* `integral_mul_conj_reflected₂`: reflected products of two functions integrate to the pairing of their half
  integrals (the two-function form of `integral_mul_conj_reflected`).
* `integral_mul_sq_le`: the Cauchy–Schwarz inequality for integrals, squared, by the discriminant.
* `WilsonReflection.halfInt`, `WilsonReflection.integral_pos_neg`: given a reflection splitting,
  `E[f(pos) · conj h(neg)] = Z⁻¹ ∫ Φ_f · conj Φ_h`, with `Φ_f(x₀)` the half integral over the fibre.
* **`WilsonReflection.schwarz_sum`**: for coefficients `c_j` of the shared part with `Σ_j |c_j|² ≤ K`,
  `|E[(Σ_j c_j A_j)(pos) · conj B(neg)]|² ≤ K · Σ_j Re E[A_j(pos) conj A_j(neg)] · Re E[B(pos) conj B(neg)]`.
* On the public lattice of side `2 L` (time reflection, `HalfEnergy.wilsonReflection`): `HalfLocal`, `SharedLocal`
  (an observable reads only the shared and positive links, or only the shared ones), `abs_halfEnergy_le`,
  **`schwarz_sum_wilsonLaw`**, and **`schwarz_sum_one`** (the case `B = 1`, the form the doubling uses).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory
open scoped BigOperators ComplexConjugate

/-! ## Two measure-theoretic facts -/

section Abstract

variable {X₀ X₁ : Type*} [MeasurableSpace X₀] [MeasurableSpace X₁]

/-- **Reflected products of two functions** integrate to the pairing of their half integrals. -/
theorem integral_mul_conj_reflected₂ (ν₀ : Measure X₀) (ν₁ : Measure X₁) [SFinite ν₀] [SFinite ν₁]
    (f h : X₀ × X₁ → ℂ)
    (hf : Integrable (fun z : X₀ × X₁ × X₁ => f (z.1, z.2.1) * conj (h (z.1, z.2.2)))
      (ν₀.prod (ν₁.prod ν₁))) :
    ∫ z : X₀ × X₁ × X₁, f (z.1, z.2.1) * conj (h (z.1, z.2.2)) ∂(ν₀.prod (ν₁.prod ν₁))
      = ∫ x₀, (∫ x₁, f (x₀, x₁) ∂ν₁) * conj (∫ x₁, h (x₀, x₁) ∂ν₁) ∂ν₀ := by
  rw [integral_prod _ hf]
  refine integral_congr_ae (ae_of_all _ fun x₀ => ?_)
  simp only
  rw [integral_prod_mul (fun x => f (x₀, x)) (fun x => conj (h (x₀, x))), integral_conj]

/-- **The Cauchy–Schwarz inequality for integrals**, squared, for bounded measurable real functions on a finite
measure (by the discriminant of `t ↦ ∫ (u − t v)²`). -/
theorem integral_mul_sq_le {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (u v : X → ℝ) (hu : Measurable u) (hv : Measurable v) (C : ℝ) (huC : ∀ x, |u x| ≤ C)
    (hvC : ∀ x, |v x| ≤ C) :
    (∫ x, u x * v x ∂ν) ^ 2 ≤ (∫ x, u x ^ 2 ∂ν) * ∫ x, v x ^ 2 ∂ν := by
  have hb : ∀ x, |u x * v x| ≤ C * C ∧ |u x ^ 2| ≤ C * C ∧ |v x ^ 2| ≤ C * C := fun x => by
    have h0 : 0 ≤ C := (abs_nonneg _).trans (huC x)
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_mul]; exact mul_le_mul (huC x) (hvC x) (abs_nonneg _) h0
    · rw [pow_two, abs_mul]; exact mul_le_mul (huC x) (huC x) (abs_nonneg _) h0
    · rw [pow_two, abs_mul]; exact mul_le_mul (hvC x) (hvC x) (abs_nonneg _) h0
  have hint : ∀ w : X → ℝ, Measurable w → (∀ x, |w x| ≤ C * C) → Integrable w ν := fun w hw hwC =>
    Integrable.of_bound hw.aestronglyMeasurable (C * C) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hwC x)
  have iuv : Integrable (fun x => u x * v x) ν := hint _ (hu.mul hv) fun x => (hb x).1
  have iu2 : Integrable (fun x => u x ^ 2) ν := hint _ (hu.pow_const 2) fun x => (hb x).2.1
  have iv2 : Integrable (fun x => v x ^ 2) ν := hint _ (hv.pow_const 2) fun x => (hb x).2.2
  have key : ∀ t : ℝ, 0 ≤ (∫ x, v x ^ 2 ∂ν) * (t * t) + (-2 * ∫ x, u x * v x ∂ν) * t
      + ∫ x, u x ^ 2 ∂ν := by
    intro t
    have hpt : ∀ x, (u x - t * v x) ^ 2 = u x ^ 2 + (-2 * t) * (u x * v x) + (t * t) * v x ^ 2 := fun x => by
      ring
    have j1 : Integrable (fun x => u x ^ 2 + -2 * t * (u x * v x)) ν := iu2.add (iuv.const_mul _)
    have j2 : Integrable (fun x => t * t * v x ^ 2) ν := iv2.const_mul _
    have j3 : Integrable (fun x => -2 * t * (u x * v x)) ν := iuv.const_mul _
    have h1 : ∫ x, (u x - t * v x) ^ 2 ∂ν
        = (∫ x, u x ^ 2 ∂ν) + (-2 * t) * (∫ x, u x * v x ∂ν) + (t * t) * ∫ x, v x ^ 2 ∂ν := by
      simp_rw [hpt]
      rw [integral_add j1 j2, integral_add iu2 j3, integral_const_mul, integral_const_mul]
    have h2 : 0 ≤ ∫ x, (u x - t * v x) ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg _
    linarith
  have hd := discrim_le_zero key
  unfold discrim at hd
  nlinarith [hd]

end Abstract

/-! ## The Schwarz inequality, given a reflection splitting -/

/-- The partition function of the Wilson weight against the product measure. -/
def wilsonZ {g : GaugeGroup} (l : ℕ+) (β : ℝ) (haar : Measure g.image) : ℝ :=
  ∫ V : Configuration g l, Real.exp (-β * wilsonEnergy V) ∂(Measure.pi fun _ : Site l × Axis => haar)

namespace WilsonReflection

variable {g : GaugeGroup} {l : ℕ+} {haar : Measure g.image} (R : WilsonReflection g l haar)

/-- The half integral of `f` against the half weight, on the fibre over a shared configuration. -/
def halfInt (β : ℝ) (f : R.Shared × R.Half → ℂ) (x₀ : R.Shared) : ℂ :=
  ∫ x₁, f (x₀, x₁) * ((Real.exp (-β * R.halfEnergy (x₀, x₁)) : ℝ) : ℂ) ∂(R.νHalf)

/-- **Reflected expectations as pairings of half integrals**: `E[f(pos) · conj h(neg)] = Z⁻¹ ∫ Φ_f conj Φ_h`. -/
theorem integral_pos_neg [IsProbabilityMeasure haar] (β : ℝ) (f h : R.Shared × R.Half → ℂ)
    (hf : Measurable f) (hh : Measurable h) (Cf Ch : ℝ) (hfC : ∀ z, ‖f z‖ ≤ Cf) (hhC : ∀ z, ‖h z‖ ≤ Ch) :
    ∫ U : Configuration g l, f (R.pos U) * conj (h (R.neg U)) ∂wilsonLaw g l β haar
      = (((wilsonZ l β haar)⁻¹ : ℝ) : ℂ)
        * ∫ x₀, R.halfInt β f x₀ * conj (R.halfInt β h x₀) ∂(R.νShared) := by
  set μ : Measure (Configuration g l) := Measure.pi fun _ : Site l × Axis => haar with hμ
  set ν : Measure (R.Shared × R.Half × R.Half) := R.νShared.prod (R.νHalf.prod R.νHalf) with hν
  have hsplit : Measurable R.split := R.measurePreserving.measurable
  have hwint := integrable_wilsonWeight (l := l) β haar
  set Z : ℝ := wilsonZ l β haar with hZdef
  have hZ : 0 < Z := integral_exp_pos hwint
  have hE : Measurable fun x : R.Shared × R.Half =>
      (((Real.exp (-β * R.halfEnergy x)) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul R.measurable_halfEnergy))
  set wf : R.Shared × R.Half → ℂ := fun x => f x * ((Real.exp (-β * R.halfEnergy x) : ℝ) : ℂ) with hwf
  set wh : R.Shared × R.Half → ℂ := fun x => h x * ((Real.exp (-β * R.halfEnergy x) : ℝ) : ℂ) with hwh
  have hwfm : Measurable wf := hf.mul hE
  have hwhm : Measurable wh := hh.mul hE
  set k : R.Shared × R.Half × R.Half → ℂ := fun z => wf (z.1, z.2.1) * conj (wh (z.1, z.2.2)) with hk
  have hkm : Measurable k := by
    have h1 : Measurable fun z : R.Shared × R.Half × R.Half => (z.1, z.2.1) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have h2 : Measurable fun z : R.Shared × R.Half × R.Half => (z.1, z.2.2) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    exact (hwfm.comp h1).mul (Complex.continuous_conj.measurable.comp (hwhm.comp h2))
  have hpoint : ∀ U : Configuration g l,
      ((Real.exp (-β * wilsonEnergy U) / Z : ℝ) : ℂ) * (f (R.pos U) * conj (h (R.neg U)))
        = ((Z⁻¹ : ℝ) : ℂ) * k (R.split U) := by
    intro U
    have he : Real.exp (-β * wilsonEnergy U)
        = Real.exp (-β * R.halfEnergy (R.pos U)) * Real.exp (-β * R.halfEnergy (R.neg U)) := by
      rw [← Real.exp_add, R.energy_eq U]
      congr 1
      unfold pos neg
      ring
    simp only [hk, hwf, hwh, map_mul, Complex.conj_ofReal]
    rw [he]
    push_cast
    unfold pos neg
    ring
  have hkint : Integrable k ν := by
    rw [hν, ← R.measurePreserving.map_eq]
    refine (integrable_map_measure hkm.aestronglyMeasurable hsplit.aemeasurable).mpr ?_
    refine Integrable.of_bound (hkm.comp hsplit).aestronglyMeasurable
      (Cf * Ch * Real.exp (|β| * (2 * (Fintype.card (Site l × Directions) : ℝ)))) (ae_of_all _ fun U => ?_)
    have h0 : 0 ≤ Cf := (norm_nonneg _).trans (hfC (R.pos U))
    have hkU : k (R.split U) = (f (R.pos U) * conj (h (R.neg U)))
        * ((Real.exp (-β * wilsonEnergy U) : ℝ) : ℂ) := by
      have := hpoint U
      have hZc : ((Z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hZ.ne'
      have h2 : k (R.split U) = ((Z : ℝ) : ℂ) * (((Z⁻¹ : ℝ) : ℂ) * k (R.split U)) := by
        push_cast
        field_simp
      rw [h2, ← this]
      push_cast
      field_simp
    show ‖k (R.split U)‖ ≤ _
    rw [hkU, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (mul_le_mul (hfC _) (hhC _) (norm_nonneg _) h0) (exp_wilsonWeight_le β U)
      (Real.exp_pos _).le (mul_nonneg h0 ((norm_nonneg _).trans (hhC (R.neg U))))
  have hdens : Measurable fun U : Configuration g l =>
      ENNReal.ofReal (Real.exp (-β * wilsonEnergy U) / Z) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_wilsonEnergy)).measurable.div_const
      Z).ennreal_ofReal
  have hstep : ∫ U : Configuration g l, f (R.pos U) * conj (h (R.neg U)) ∂wilsonLaw g l β haar
      = ((Z⁻¹ : ℝ) : ℂ) * ∫ z, k z ∂ν := by
    show ∫ U : Configuration g l, f (R.pos U) * conj (h (R.neg U))
        ∂(μ.withDensity fun U => ENNReal.ofReal (Real.exp (-β * wilsonEnergy U) / Z)) = _
    rw [integral_withDensity_eq_integral_toReal_smul hdens (ae_of_all _ fun U => ENNReal.ofReal_lt_top)]
    have hfun : (fun U : Configuration g l =>
          (ENNReal.ofReal (Real.exp (-β * wilsonEnergy U) / Z)).toReal
            • (f (R.pos U) * conj (h (R.neg U))))
        = fun U => ((Z⁻¹ : ℝ) : ℂ) * k (R.split U) := by
      funext U
      rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ.le), Complex.real_smul]
      exact hpoint U
    rw [hfun, integral_const_mul, hν, ← R.measurePreserving.map_eq,
      integral_map hsplit.aemeasurable hkm.aestronglyMeasurable]
  rw [hstep, integral_mul_conj_reflected₂ R.νShared R.νHalf wf wh hkint]
  rfl

/-- The half integral is measurable. -/
lemma measurable_halfInt (β : ℝ) {f : R.Shared × R.Half → ℂ} (hf : Measurable f) :
    Measurable (R.halfInt β f) := by
  have hE : Measurable fun x : R.Shared × R.Half =>
      (((Real.exp (-β * R.halfEnergy x)) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul R.measurable_halfEnergy))
  exact ((hf.mul hE).stronglyMeasurable.integral_prod_right' (ν := R.νHalf)).measurable

/-- The half integral is bounded, when the half energy is. -/
lemma norm_halfInt_le [IsFiniteMeasure R.νHalf] (β M : ℝ) (hM : ∀ x, |R.halfEnergy x| ≤ M)
    {f : R.Shared × R.Half → ℂ} {C : ℝ} (hfC : ∀ z, ‖f z‖ ≤ C) (x₀ : R.Shared) :
    ‖R.halfInt β f x₀‖ ≤ C * Real.exp (|β| * M) * R.νHalf.real Set.univ := by
  refine norm_integral_le_of_norm_le_const (ae_of_all _ fun x₁ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h0 : 0 ≤ C := (norm_nonneg _).trans (hfC (x₀, x₁))
  refine mul_le_mul (hfC _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le h0
  calc -β * R.halfEnergy (x₀, x₁) ≤ |-β * R.halfEnergy (x₀, x₁)| := le_abs_self _
    _ = |β| * |R.halfEnergy (x₀, x₁)| := by rw [abs_mul, abs_neg]
    _ ≤ |β| * M := mul_le_mul_of_nonneg_left (hM _) (abs_nonneg β)

/-- The weighted integrand is bounded, when the half energy is. -/
lemma norm_weighted_le (β M : ℝ) (hM : ∀ x, |R.halfEnergy x| ≤ M) {f : R.Shared × R.Half → ℂ} {C : ℝ}
    (hfC : ∀ z, ‖f z‖ ≤ C) (z : R.Shared × R.Half) :
    ‖f z * ((Real.exp (-β * R.halfEnergy z) : ℝ) : ℂ)‖ ≤ C * Real.exp (|β| * M) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h0 : 0 ≤ C := (norm_nonneg _).trans (hfC z)
  refine mul_le_mul (hfC _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le h0
  calc -β * R.halfEnergy z ≤ |-β * R.halfEnergy z| := le_abs_self _
    _ = |β| * |R.halfEnergy z| := by rw [abs_mul, abs_neg]
    _ ≤ |β| * M := mul_le_mul_of_nonneg_left (hM _) (abs_nonneg β)

/-- The half integral of a sum with shared coefficients is the sum of the half integrals. -/
lemma halfInt_sum [IsFiniteMeasure R.νHalf] (β M : ℝ) (hM : ∀ x, |R.halfEnergy x| ≤ M) {ι : Type*}
    [Fintype ι] (c : ι → R.Shared → ℂ) (A : ι → R.Shared × R.Half → ℂ) (hA : ∀ j, Measurable (A j))
    (C : ℝ) (hAC : ∀ j z, ‖A j z‖ ≤ C) (x₀ : R.Shared) :
    R.halfInt β (fun z => ∑ j, c j z.1 * A j z) x₀ = ∑ j, c j x₀ * R.halfInt β (A j) x₀ := by
  have hE : Measurable fun x : R.Shared × R.Half =>
      (((Real.exp (-β * R.halfEnergy x)) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul R.measurable_halfEnergy))
  have hint : ∀ j, Integrable (fun x₁ => A j (x₀, x₁) * ((Real.exp (-β * R.halfEnergy (x₀, x₁)) : ℝ) : ℂ))
      (R.νHalf) := fun j =>
    Integrable.of_bound ((((hA j).mul hE).comp measurable_prodMk_left).aestronglyMeasurable)
      (C * Real.exp (|β| * M)) (ae_of_all _ fun x₁ => R.norm_weighted_le β M hM (hAC j) (x₀, x₁))
  unfold halfInt
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun j _ => (hint j).const_mul (c j x₀))]
  simp_rw [integral_const_mul]

/-- The reflected expectation of `A` with itself is `Z⁻¹ ∫ |Φ_A|²`. -/
lemma re_integral_pos_neg_self [IsProbabilityMeasure haar] (β : ℝ) (A : R.Shared × R.Half → ℂ)
    (hA : Measurable A) (C : ℝ) (hAC : ∀ z, ‖A z‖ ≤ C) :
    (∫ U : Configuration g l, A (R.pos U) * conj (A (R.neg U)) ∂wilsonLaw g l β haar).re
      = (wilsonZ l β haar)⁻¹ * ∫ x₀, ‖R.halfInt β A x₀‖ ^ 2 ∂(R.νShared) := by
  rw [R.integral_pos_neg β A A hA hA C C hAC hAC]
  simp_rw [Complex.mul_conj', ← Complex.ofReal_pow]
  rw [integral_complex_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **The Schwarz inequality of reflection positivity, with shared coefficients.** If the half energy is bounded,
the coefficients `c_j` depend on the shared links only with `Σ_j |c_j|² ≤ K`, and `A_j`, `B` are bounded measurable
observables of the shared and positive links, then
`|E[(Σ_j c_j A_j)(pos) · conj B(neg)]|² ≤ K · Σ_j Re E[A_j(pos) conj A_j(neg)] · Re E[B(pos) conj B(neg)]`. -/
theorem schwarz_sum [IsProbabilityMeasure haar] [IsFiniteMeasure R.νShared] [IsFiniteMeasure R.νHalf]
    (β M : ℝ) (hM : ∀ x, |R.halfEnergy x| ≤ M) {ι : Type*} [Fintype ι]
    (c : ι → R.Shared → ℂ) (A : ι → R.Shared × R.Half → ℂ) (B : R.Shared × R.Half → ℂ)
    (hc : ∀ j, Measurable (c j)) (hA : ∀ j, Measurable (A j)) (hB : Measurable B)
    (K C : ℝ) (hK : ∀ x₀, ∑ j, ‖c j x₀‖ ^ 2 ≤ K) (hAC : ∀ j z, ‖A j z‖ ≤ C) (hBC : ∀ z, ‖B z‖ ≤ C) :
    ‖∫ U : Configuration g l, (∑ j, c j (R.pos U).1 * A j (R.pos U)) * conj (B (R.neg U))
        ∂wilsonLaw g l β haar‖ ^ 2
      ≤ K * (∑ j, (∫ U : Configuration g l, A j (R.pos U) * conj (A j (R.neg U)) ∂wilsonLaw g l β haar).re)
          * (∫ U : Configuration g l, B (R.pos U) * conj (B (R.neg U)) ∂wilsonLaw g l β haar).re := by
  classical
  set Z := wilsonZ l β haar with hZdef
  have hZ : 0 < Z := integral_exp_pos (integrable_wilsonWeight (l := l) β haar)
  have hcb : ∀ j x₀, ‖c j x₀‖ ≤ |K| + 1 := fun j x₀ => by
    have h1 : ‖c j x₀‖ ^ 2 ≤ K :=
      (Finset.single_le_sum (f := fun j => ‖c j x₀‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
        (hK x₀)
    nlinarith [sq_nonneg (‖c j x₀‖ - 1), le_abs_self K]
  set f : R.Shared × R.Half → ℂ := fun z => ∑ j, c j z.1 * A j z with hfdef
  have hfm : Measurable f := Finset.measurable_sum _ fun j _ => ((hc j).comp measurable_fst).mul (hA j)
  have hC0 : ∀ z, 0 ≤ C := fun z => (norm_nonneg _).trans (hBC z)
  set Cf : ℝ := Fintype.card ι * ((|K| + 1) * |C|) with hCf
  have hfC : ∀ z, ‖f z‖ ≤ Cf := fun z => by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j, ‖c j z.1 * A j z‖ ≤ ∑ _j : ι, (|K| + 1) * |C| := Finset.sum_le_sum fun j _ => by
          rw [norm_mul]
          exact mul_le_mul (hcb j z.1) ((hAC j z).trans (le_abs_self C)) (norm_nonneg _)
            ((norm_nonneg _).trans (hcb j z.1))
      _ = Cf := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- the three expectations as integrals over the shared part
  rw [show (fun U : Configuration g l => (∑ j, c j (R.pos U).1 * A j (R.pos U)) * conj (B (R.neg U)))
      = fun U => f (R.pos U) * conj (B (R.neg U)) from rfl,
    R.integral_pos_neg β f B hfm hB Cf C hfC hBC]
  simp_rw [fun j => R.re_integral_pos_neg_self β (A j) (hA j) C (hAC j)]
  rw [R.re_integral_pos_neg_self β B hB C hBC]
  -- names for the half integrals
  set Φ : ι → R.Shared → ℂ := fun j => R.halfInt β (A j) with hΦ
  set Ψ : R.Shared → ℂ := R.halfInt β B with hΨ
  have hsum : ∀ x₀, R.halfInt β f x₀ = ∑ j, c j x₀ * Φ j x₀ := fun x₀ =>
    R.halfInt_sum β M hM c A hA C hAC x₀
  -- bounds and measurability on the shared part
  set D : ℝ := (Cf + |C| + 1) * Real.exp (|β| * M) * (R.νHalf).real Set.univ + 1 with hD
  have hED : 0 ≤ Real.exp (|β| * M) * (R.νHalf).real Set.univ :=
    mul_nonneg (Real.exp_pos _).le measureReal_nonneg
  have hCf0 : 0 ≤ Cf := by rw [hCf]; positivity
  have hbound : ∀ (φ : R.Shared × R.Half → ℂ) (C₀ : ℝ), (∀ z, ‖φ z‖ ≤ C₀) → C₀ ≤ Cf + |C| + 1 →
      ∀ x₀, |‖R.halfInt β φ x₀‖| ≤ D := fun φ C₀ hφ hC₀ x₀ => by
    rw [abs_norm]
    refine (R.norm_halfInt_le β M hM hφ x₀).trans ?_
    rw [hD, mul_assoc, mul_assoc]
    have := mul_le_mul_of_nonneg_right hC₀ hED
    linarith
  have hΦb : ∀ j x₀, |‖Φ j x₀‖| ≤ D := fun j => hbound (A j) C (hAC j)
    (by linarith [le_abs_self C, hCf0])
  have hΨb : ∀ x₀, |‖Ψ x₀‖| ≤ D := hbound B C hBC (by linarith [le_abs_self C, hCf0])
  have hfb : ∀ x₀, |‖R.halfInt β f x₀‖| ≤ D := hbound f Cf hfC (by linarith [abs_nonneg C])
  have hΦm : ∀ j, Measurable fun x₀ => ‖Φ j x₀‖ := fun j => (R.measurable_halfInt β (hA j)).norm
  have hΨm : Measurable fun x₀ => ‖Ψ x₀‖ := (R.measurable_halfInt β hB).norm
  have hfm' : Measurable fun x₀ => ‖R.halfInt β f x₀‖ := (R.measurable_halfInt β hfm).norm
  have hint2 : ∀ (w : R.Shared → ℝ), Measurable w → (∀ x₀, |w x₀| ≤ D) →
      Integrable (fun x₀ => w x₀ ^ 2) (R.νShared) := fun w hw hwD =>
    Integrable.of_bound (hw.pow_const 2).aestronglyMeasurable (D * D) (ae_of_all _ fun x₀ => by
      rw [Real.norm_eq_abs, pow_two, abs_mul]
      exact mul_le_mul (hwD x₀) (hwD x₀) (abs_nonneg _) ((abs_nonneg _).trans (hwD x₀)))
  -- the chain of inequalities
  set I : ℂ := ∫ x₀, R.halfInt β f x₀ * conj (Ψ x₀) ∂(R.νShared) with hI
  have hnI : ‖I‖ ≤ ∫ x₀, ‖R.halfInt β f x₀‖ * ‖Ψ x₀‖ ∂(R.νShared) := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (ae_of_all _ fun x₀ => ?_)
    simp only [norm_mul, RCLike.norm_conj]
  have hCS := integral_mul_sq_le (R.νShared) _ _ hfm' hΨm D hfb hΨb
  have hpt : ∀ x₀, ‖R.halfInt β f x₀‖ ^ 2 ≤ K * ∑ j, ‖Φ j x₀‖ ^ 2 := fun x₀ => by
    rw [hsum]
    have h1 : ‖∑ j, c j x₀ * Φ j x₀‖ ≤ ∑ j, ‖c j x₀‖ * ‖Φ j x₀‖ :=
      (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => norm_mul _ _))
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖c j x₀‖) (fun j => ‖Φ j x₀‖)
    have h3 : ‖∑ j, c j x₀ * Φ j x₀‖ ^ 2 ≤ (∑ j, ‖c j x₀‖ * ‖Φ j x₀‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h4 : 0 ≤ ∑ j, ‖Φ j x₀‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc ‖∑ j, c j x₀ * Φ j x₀‖ ^ 2 ≤ (∑ j, ‖c j x₀‖ ^ 2) * ∑ j, ‖Φ j x₀‖ ^ 2 := h3.trans h2
      _ ≤ K * ∑ j, ‖Φ j x₀‖ ^ 2 := mul_le_mul_of_nonneg_right (hK x₀) h4
  have hu2 : ∫ x₀, ‖R.halfInt β f x₀‖ ^ 2 ∂(R.νShared) ≤ K * ∑ j, ∫ x₀, ‖Φ j x₀‖ ^ 2 ∂(R.νShared) := by
    rw [← integral_finsetSum _ (fun j _ => hint2 _ (hΦm j) (hΦb j)), ← integral_const_mul]
    exact integral_mono (hint2 _ hfm' hfb)
      ((integrable_finsetSum _ (fun j _ => hint2 _ (hΦm j) (hΦb j))).const_mul K) hpt
  have hv2 : 0 ≤ ∫ x₀, ‖Ψ x₀‖ ^ 2 ∂(R.νShared) := integral_nonneg fun _ => sq_nonneg _
  have huv : 0 ≤ ∫ x₀, ‖R.halfInt β f x₀‖ * ‖Ψ x₀‖ ∂(R.νShared) :=
    integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hI2 : ‖I‖ ^ 2 ≤ (K * ∑ j, ∫ x₀, ‖Φ j x₀‖ ^ 2 ∂(R.νShared)) * ∫ x₀, ‖Ψ x₀‖ ^ 2 ∂(R.νShared) :=
    calc ‖I‖ ^ 2 ≤ (∫ x₀, ‖R.halfInt β f x₀‖ * ‖Ψ x₀‖ ∂(R.νShared)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnI 2
      _ ≤ _ := hCS
      _ ≤ _ := mul_le_mul_of_nonneg_right hu2 hv2
  -- assemble with the factors `Z⁻¹`
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hZ), mul_pow]
  have hZ2 : 0 ≤ Z⁻¹ ^ 2 := sq_nonneg _
  calc Z⁻¹ ^ 2 * ‖I‖ ^ 2
      ≤ Z⁻¹ ^ 2 * ((K * ∑ j, ∫ x₀, ‖Φ j x₀‖ ^ 2 ∂(R.νShared)) * ∫ x₀, ‖Ψ x₀‖ ^ 2 ∂(R.νShared)) :=
        mul_le_mul_of_nonneg_left hI2 hZ2
    _ = K * (∑ j, Z⁻¹ * ∫ x₀, ‖Φ j x₀‖ ^ 2 ∂(R.νShared)) * (Z⁻¹ * ∫ x₀, ‖Ψ x₀‖ ^ 2 ∂(R.νShared)) := by
        rw [← Finset.mul_sum]
        ring

end WilsonReflection

/-! ## On the public lattice, with the time reflection -/

variable {g : GaugeGroup} {l : ℕ+} {L : ℕ}

/-- An observable that reads only the shared and positive links. -/
def HalfLocal (L : ℕ) (F : Configuration g l → ℂ) : Prop :=
  ∀ U V : Configuration g l, (∀ e, IsFixedLink L e ∨ IsPosLink L e → U e = V e) → F U = F V

/-- A coefficient that reads only the shared links. -/
def SharedLocal (L : ℕ) (c : Configuration g l → ℂ) : Prop :=
  ∀ U V : Configuration g l, (∀ e, IsFixedLink L e → U e = V e) → c U = c V

/-- The reflection fixes the configuration on the shared links. -/
lemma reflectConfig_of_fixed (hL : l.val = 2 * L) (U : Configuration g l) {e : Site l × Axis}
    (h : IsFixedLink L e) : reflectConfig U e = U e := by
  rw [reflectConfig_apply, if_neg h.1, reflectLink_of_fixed hL h]

/-- The half energy is bounded by twice the number of plaquettes. -/
lemma abs_halfEnergy_le (z : (FixedIdx l L → g.image) × (PosIdx l L → g.image)) :
    |halfEnergy (g := g) (L := L) z| ≤ 2 * (Fintype.card (Site l × Directions) : ℝ) := by
  have hp : ∀ p, 0 ≤ plaqTerm (glueHalf z) p ∧ plaqTerm (glueHalf z) p ≤ 2 := fun p => by
    rw [plaqTerm_eq_wilsonLoop]
    have := abs_le.mp (abs_re_wilsonLoop_le_one (glueHalf z) (square p.1 p.2.val.1 p.2.val.2))
    constructor <;> linarith [this.1, this.2]
  unfold halfEnergy
  rw [abs_of_nonneg (Finset.sum_nonneg fun p _ => by split_ifs <;> linarith [hp p])]
  calc _ ≤ ∑ _p : Site l × Directions, (2 : ℝ) :=
        Finset.sum_le_sum fun p _ => by split_ifs <;> linarith [hp p]
    _ = 2 * (Fintype.card (Site l × Directions) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- The glued restriction of a configuration agrees with it on the shared and positive links. -/
lemma glueHalf_restrict (U : Configuration g l) (e : Site l × Axis) (he : IsFixedLink L e ∨ IsPosLink L e) :
    glueHalf (L := L) (fun f => U f.1, fun p => U p.1) e = U e := by
  rcases he with h | h
  · rw [glueHalf_fixed _ h]
  · rw [glueHalf_pos _ h]

/-- The glued restriction of the reflected half agrees with the reflected configuration there. -/
lemma glueHalf_restrict_reflect (hL : l.val = 2 * L) (U : Configuration g l) (e : Site l × Axis)
    (he : IsFixedLink L e ∨ IsPosLink L e) :
    glueHalf (L := L) (fun f => U f.1, fun p => reflectConfig U p.1) e = reflectConfig U e := by
  rcases he with h | h
  · rw [glueHalf_fixed _ h, reflectConfig_of_fixed hL U h]
  · rw [glueHalf_pos _ h]

/-- **Reflection positivity in the form used here**: `Re E[A · conj (A ∘ θ)] ≥ 0` for a bounded measurable
observable of the shared and positive links. -/
theorem re_reflected_nonneg (hL : l.val = 2 * L) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsInvInvariant] (β : ℝ) (A : Configuration g l → ℂ) (hAl : HalfLocal L A) (hAm : Measurable A)
    (C : ℝ) (hAC : ∀ U, ‖A U‖ ≤ C) :
    0 ≤ (∫ U, A U * conj (A (reflectConfig U)) ∂wilsonLaw g l β haar).re := by
  obtain ⟨r, hr, h⟩ := reflection_positive_wilsonLaw hL haar β (fun z => A (glueHalf (L := L) z))
    (hAm.comp measurable_glueHalf) C (fun z => hAC _)
  have e : ∀ U : Configuration g l, A U * conj (A (reflectConfig U))
      = A (glueHalf (L := L) (fun f => U f.1, fun p => U p.1))
        * conj (A (glueHalf (L := L) (fun f => U f.1, fun p => reflectConfig U p.1))) := fun U => by
    rw [hAl U _ fun e he => (glueHalf_restrict U e he).symm,
      hAl (reflectConfig U) _ fun e he => (glueHalf_restrict_reflect hL U e he).symm]
  simp_rw [e]
  rw [h, Complex.ofReal_re]
  exact hr

/-- **The Schwarz inequality of reflection positivity on the public lattice**, with coefficients on the shared
links: for `Σ_j |c_j|² ≤ K`,
`|E[(Σ_j c_j A_j) · conj (B ∘ θ)]|² ≤ K · Σ_j Re E[A_j · conj (A_j ∘ θ)] · Re E[B · conj (B ∘ θ)]`. -/
theorem schwarz_sum_wilsonLaw (hL : l.val = 2 * L) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsInvInvariant] (β : ℝ) {ι : Type*} [Fintype ι]
    (c : ι → Configuration g l → ℂ) (A : ι → Configuration g l → ℂ) (B : Configuration g l → ℂ)
    (hcl : ∀ j, SharedLocal L (c j)) (hAl : ∀ j, HalfLocal L (A j)) (hBl : HalfLocal L B)
    (hcm : ∀ j, Measurable (c j)) (hAm : ∀ j, Measurable (A j)) (hBm : Measurable B)
    (K C : ℝ) (hK : ∀ U, ∑ j, ‖c j U‖ ^ 2 ≤ K) (hAC : ∀ j U, ‖A j U‖ ≤ C) (hBC : ∀ U, ‖B U‖ ≤ C) :
    ‖∫ U, (∑ j, c j U * A j U) * conj (B (reflectConfig U)) ∂wilsonLaw g l β haar‖ ^ 2
      ≤ K * (∑ j, (∫ U, A j U * conj (A j (reflectConfig U)) ∂wilsonLaw g l β haar).re)
          * (∫ U, B U * conj (B (reflectConfig U)) ∂wilsonLaw g l β haar).re := by
  haveI : IsFiniteMeasure (wilsonReflection hL haar).νShared :=
    inferInstanceAs (IsFiniteMeasure (Measure.pi fun _ : FixedIdx l L => haar))
  haveI : IsFiniteMeasure (wilsonReflection hL haar).νHalf :=
    inferInstanceAs (IsFiniteMeasure (Measure.pi fun _ : PosIdx l L => haar))
  let one : PosIdx l L → g.image := fun _ => 1
  have h := (wilsonReflection hL haar).schwarz_sum β (2 * (Fintype.card (Site l × Directions) : ℝ))
    abs_halfEnergy_le (fun j x₀ => c j (glueHalf (L := L) (x₀, one))) (fun j z => A j (glueHalf (L := L) z))
    (fun z => B (glueHalf (L := L) z))
    (fun j => (hcm j).comp (measurable_glueHalf.comp (measurable_id.prodMk measurable_const)))
    (fun j => (hAm j).comp measurable_glueHalf) (hBm.comp measurable_glueHalf) K C
    (fun x₀ => hK _) (fun j z => hAC j _) (fun z => hBC _)
  have hsh : ∀ (U : Configuration g l) (e : Site l × Axis), IsFixedLink L e →
      glueHalf (L := L) ((fun f : FixedIdx l L => U f.1), one) e = U e := fun U e he => by
    rw [glueHalf_fixed _ he]
  have e1 : ∀ U : Configuration g l, (∑ j, c j U * A j U) * conj (B (reflectConfig U))
      = (∑ j, c j (glueHalf (L := L) ((fun f : FixedIdx l L => U f.1), one))
          * A j (glueHalf (L := L) (fun f => U f.1, fun p => U p.1)))
        * conj (B (glueHalf (L := L) (fun f => U f.1, fun p => reflectConfig U p.1))) := fun U => by
    rw [hBl (reflectConfig U) _ fun e he => (glueHalf_restrict_reflect hL U e he).symm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcl j U _ fun e he => (hsh U e he).symm, hAl j U _ fun e he => (glueHalf_restrict U e he).symm]
  have e2 : ∀ (F : Configuration g l → ℂ), HalfLocal L F → ∀ U : Configuration g l,
      F U * conj (F (reflectConfig U))
        = F (glueHalf (L := L) (fun f => U f.1, fun p => U p.1))
          * conj (F (glueHalf (L := L) (fun f => U f.1, fun p => reflectConfig U p.1))) := fun F hF U => by
    rw [hF U _ fun e he => (glueHalf_restrict U e he).symm,
      hF (reflectConfig U) _ fun e he => (glueHalf_restrict_reflect hL U e he).symm]
  simp_rw [e1, e2 B hBl, fun j => e2 (A j) (hAl j)]
  exact h

/-- **The case `B = 1`**: `|E[Σ_j c_j A_j]|² ≤ K · Σ_j Re E[A_j · conj (A_j ∘ θ)]`. -/
theorem schwarz_sum_one (hL : l.val = 2 * L) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsInvInvariant] (β : ℝ) {ι : Type*} [Fintype ι]
    (c : ι → Configuration g l → ℂ) (A : ι → Configuration g l → ℂ)
    (hcl : ∀ j, SharedLocal L (c j)) (hAl : ∀ j, HalfLocal L (A j))
    (hcm : ∀ j, Measurable (c j)) (hAm : ∀ j, Measurable (A j))
    (K C : ℝ) (hK : ∀ U, ∑ j, ‖c j U‖ ^ 2 ≤ K) (hAC : ∀ j U, ‖A j U‖ ≤ C) :
    ‖∫ U, ∑ j, c j U * A j U ∂wilsonLaw g l β haar‖ ^ 2
      ≤ K * ∑ j, (∫ U, A j U * conj (A j (reflectConfig U)) ∂wilsonLaw g l β haar).re := by
  haveI := isProbabilityMeasure_wilsonLaw (l := l) β haar
  have h := schwarz_sum_wilsonLaw hL haar β c A (fun _ => 1) hcl hAl (fun _ _ _ => rfl) hcm hAm
    measurable_const K (max C 1) hK (fun j U => (hAC j U).trans (le_max_left _ _))
    (fun U => by simp)
  simp only [map_one, mul_one, integral_const, probReal_univ, one_smul, Complex.one_re] at h
  exact h

end YangMills
