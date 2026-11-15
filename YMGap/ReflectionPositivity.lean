import YMGap.WilsonLaw

/-!
# Reflection positivity of the submission's lattice law: the reduction (2026-11-14)

Reflection positivity is the Euclidean form of "there is a Hilbert space with positive norm and a transfer operator".
For the Wilson action it is a theorem of Osterwalder and Seiler. The submission uses it internally; it is not in the
public specification. This file proves it for `YangMills.wilsonLaw` from one explicit structural input, and leaves
that input as the next thing to build.

## The argument

Reflect in a hyperplane of sites. The links in the hyperplane are shared; the remaining links fall into a positive
half and a negative half, and the reflection carries one half onto the other. Given the shared links, the two halves
are independent under the product measure, and the Wilson energy is a sum of a term in (shared, positive) and the
same term in (shared, negative). So for an observable `F` of the positive half and its reflection `θF`,

  `⟨F · θF⟩ = (1/Z) ∫ d(shared) |∫ d(positive) F · e^{−β · half energy}|² ≥ 0`.

## What is here

* `integral_mul_conj_reflected`: the measure-theoretic core. On `X₀ × X₁ × X₁` with measure `ν₀ ⊗ ν₁ ⊗ ν₁`,
  `∫ f(x₀, x₁) · conj f(x₀, x₂) = ∫ ‖∫ f(x₀, ·)‖² dν₀`.
* `WilsonReflection g l haar`: a splitting of the configurations into shared, positive and negative parts that
  carries the product measure to `ν₀ ⊗ ν₁ ⊗ ν₁` and writes `wilsonEnergy` as half energy plus reflected half energy.
* `WilsonReflection.reflection_positive`: given such a splitting, for every real `β` and every bounded measurable
  observable `φ` of the positive half, `∫ φ(positive) · conj φ(negative) d(wilsonLaw)` is a nonnegative real.

## What is not here

A `WilsonReflection` is not constructed. Building it for a lattice of even side (the time reflection `t ↦ −t`, the
classification of links and plaquettes, invariance of `haar` under inversion) is the remaining work, and is
combinatorial. Until then `reflection_positive` is conditional.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory Set
open scoped ENNReal BigOperators ComplexConjugate

/-! ## The measure-theoretic core -/

section Abstract

variable {X₀ X₁ : Type*} [MeasurableSpace X₀] [MeasurableSpace X₁]

/-- **Reflected products integrate to a square.** With the two halves independent given the shared part and
identically distributed, the integral of `f(x₀, x₁) · conj f(x₀, x₂)` is the integral over the shared part of the
squared modulus of the half-integral. -/
theorem integral_mul_conj_reflected (ν₀ : Measure X₀) (ν₁ : Measure X₁) [SFinite ν₀] [SFinite ν₁]
    (f : X₀ × X₁ → ℂ)
    (hf : Integrable (fun z : X₀ × X₁ × X₁ => f (z.1, z.2.1) * conj (f (z.1, z.2.2)))
      (ν₀.prod (ν₁.prod ν₁))) :
    ∫ z : X₀ × X₁ × X₁, f (z.1, z.2.1) * conj (f (z.1, z.2.2)) ∂(ν₀.prod (ν₁.prod ν₁))
      = ((∫ x₀, ‖∫ x₁, f (x₀, x₁) ∂ν₁‖ ^ 2 ∂ν₀ : ℝ) : ℂ) := by
  rw [integral_prod _ hf]
  have hinner : ∀ x₀ : X₀,
      ∫ p : X₁ × X₁, f (x₀, p.1) * conj (f (x₀, p.2)) ∂(ν₁.prod ν₁)
        = ((‖∫ x₁, f (x₀, x₁) ∂ν₁‖ ^ 2 : ℝ) : ℂ) := by
    intro x₀
    rw [integral_prod_mul (fun x => f (x₀, x)) (fun x => conj (f (x₀, x))), integral_conj,
      Complex.mul_conj']
    push_cast
    rfl
  simp_rw [hinner]
  rw [integral_complex_ofReal]

end Abstract

/-! ## The structural input for the Wilson law -/

variable {g : GaugeGroup} {l : ℕ+}

/-- A **reflection splitting** of the lattice configurations: shared links, and two halves exchanged by the
reflection, such that the product measure becomes `νShared ⊗ νHalf ⊗ νHalf` and the Wilson energy is the half
energy of (shared, positive) plus the half energy of (shared, negative). -/
structure WilsonReflection (g : GaugeGroup) (l : ℕ+) (haar : Measure g.image) where
  Shared : Type
  Half : Type
  [measurableShared : MeasurableSpace Shared]
  [measurableHalf : MeasurableSpace Half]
  νShared : Measure Shared
  νHalf : Measure Half
  [sfiniteShared : SFinite νShared]
  [sfiniteHalf : SFinite νHalf]
  split : Configuration g l → Shared × Half × Half
  measurePreserving : MeasurePreserving split (Measure.pi fun _ : Site l × Axis => haar)
    (νShared.prod (νHalf.prod νHalf))
  halfEnergy : Shared × Half → ℝ
  measurable_halfEnergy : Measurable halfEnergy
  energy_eq : ∀ U : Configuration g l,
    wilsonEnergy U = halfEnergy ((split U).1, (split U).2.1) + halfEnergy ((split U).1, (split U).2.2)

attribute [instance] WilsonReflection.measurableShared WilsonReflection.measurableHalf
  WilsonReflection.sfiniteShared WilsonReflection.sfiniteHalf

namespace WilsonReflection

variable {haar : Measure g.image} (R : WilsonReflection g l haar)

/-- The shared and positive parts of a configuration. -/
def pos (U : Configuration g l) : R.Shared × R.Half := ((R.split U).1, (R.split U).2.1)

/-- The shared and negative parts of a configuration. -/
def neg (U : Configuration g l) : R.Shared × R.Half := ((R.split U).1, (R.split U).2.2)

/-- **Reflection positivity of the Wilson law, given a reflection splitting.** For every real `β` and every
bounded measurable observable `φ` of the positive half, the expectation of `φ(positive) · conj φ(negative)` is a
nonnegative real number. -/
theorem reflection_positive [IsProbabilityMeasure haar] (β : ℝ) (φ : R.Shared × R.Half → ℂ)
    (hφ : Measurable φ) (C : ℝ) (hC : ∀ z, ‖φ z‖ ≤ C) :
    ∃ r : ℝ, 0 ≤ r ∧
      ∫ U : Configuration g l, φ (R.pos U) * conj (φ (R.neg U)) ∂wilsonLaw g l β haar = (r : ℂ) := by
  set μ : Measure (Configuration g l) := Measure.pi fun _ : Site l × Axis => haar with hμ
  set ν : Measure (R.Shared × R.Half × R.Half) := R.νShared.prod (R.νHalf.prod R.νHalf) with hν
  have hsplit : Measurable R.split := R.measurePreserving.measurable
  -- the partition function
  have hwint := integrable_wilsonWeight (l := l) β haar
  set Z : ℝ := ∫ V : Configuration g l, Real.exp (-β * wilsonEnergy V) ∂μ with hZdef
  have hZ : 0 < Z := integral_exp_pos hwint
  -- the half-weighted observable and its reflected product
  set w : R.Shared × R.Half → ℂ := fun x => φ x * (Real.exp (-β * R.halfEnergy x) : ℂ) with hw
  have hwm : Measurable w :=
    hφ.mul (Complex.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_const.mul R.measurable_halfEnergy)))
  set k : R.Shared × R.Half × R.Half → ℂ := fun z => w (z.1, z.2.1) * conj (w (z.1, z.2.2)) with hk
  have hkm : Measurable k := by
    have h1 : Measurable fun z : R.Shared × R.Half × R.Half => (z.1, z.2.1) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have h2 : Measurable fun z : R.Shared × R.Half × R.Half => (z.1, z.2.2) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    exact (hwm.comp h1).mul (Complex.continuous_conj.measurable.comp (hwm.comp h2))
  -- pointwise: the weighted integrand is `Z⁻¹ · k ∘ split`
  have hpoint : ∀ U : Configuration g l,
      ((Real.exp (-β * wilsonEnergy U) / Z : ℝ) : ℂ) * (φ (R.pos U) * conj (φ (R.neg U)))
        = ((Z⁻¹ : ℝ) : ℂ) * k (R.split U) := by
    intro U
    have he : Real.exp (-β * wilsonEnergy U)
        = Real.exp (-β * R.halfEnergy (R.pos U)) * Real.exp (-β * R.halfEnergy (R.neg U)) := by
      rw [← Real.exp_add, R.energy_eq U]
      congr 1
      unfold pos neg
      ring
    simp only [hk, hw, map_mul, Complex.conj_ofReal]
    rw [he]
    push_cast
    unfold pos neg
    ring
  -- integrability of `k` against the split measure
  have hkint : Integrable k ν := by
    rw [hν, ← R.measurePreserving.map_eq]
    refine (integrable_map_measure hkm.aestronglyMeasurable hsplit.aemeasurable).mpr ?_
    refine Integrable.of_bound (hkm.comp hsplit).aestronglyMeasurable
      (C * C * Real.exp (|β| * (2 * (Fintype.card (Site l × Directions) : ℝ)))) (ae_of_all _ fun U => ?_)
    have h0 : 0 ≤ C := (norm_nonneg _).trans (hC (R.pos U))
    have hkU : k (R.split U) = (φ (R.pos U) * conj (φ (R.neg U)))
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
    exact mul_le_mul (mul_le_mul (hC _) (hC _) (norm_nonneg _) h0) (exp_wilsonWeight_le β U)
      (Real.exp_pos _).le (mul_nonneg h0 h0)
  -- assemble
  have hdens : Measurable fun U : Configuration g l =>
      ENNReal.ofReal (Real.exp (-β * wilsonEnergy U) / Z) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_wilsonEnergy)).measurable.div_const
      Z).ennreal_ofReal
  have hstep : ∫ U : Configuration g l, φ (R.pos U) * conj (φ (R.neg U)) ∂wilsonLaw g l β haar
      = ((Z⁻¹ : ℝ) : ℂ) * ∫ z, k z ∂ν := by
    show ∫ U : Configuration g l, φ (R.pos U) * conj (φ (R.neg U))
        ∂(μ.withDensity fun U => ENNReal.ofReal (Real.exp (-β * wilsonEnergy U) / Z)) = _
    rw [integral_withDensity_eq_integral_toReal_smul hdens (ae_of_all _ fun U => ENNReal.ofReal_lt_top)]
    have hfun : (fun U : Configuration g l =>
          (ENNReal.ofReal (Real.exp (-β * wilsonEnergy U) / Z)).toReal
            • (φ (R.pos U) * conj (φ (R.neg U))))
        = fun U => ((Z⁻¹ : ℝ) : ℂ) * k (R.split U) := by
      funext U
      rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ.le), Complex.real_smul]
      exact hpoint U
    rw [hfun, integral_const_mul, hν, ← R.measurePreserving.map_eq,
      integral_map hsplit.aemeasurable hkm.aestronglyMeasurable]
  have hcore := integral_mul_conj_reflected R.νShared R.νHalf w hkint
  refine ⟨Z⁻¹ * ∫ x₀, ‖∫ x₁, w (x₀, x₁) ∂(R.νHalf)‖ ^ 2 ∂(R.νShared),
    mul_nonneg (inv_nonneg.mpr hZ.le) (integral_nonneg fun _ => sq_nonneg _), ?_⟩
  rw [hstep]
  show ((Z⁻¹ : ℝ) : ℂ) * ∫ z, w (z.1, z.2.1) * conj (w (z.1, z.2.2)) ∂ν = _
  rw [hcore]
  push_cast
  ring

end WilsonReflection

end YangMills
