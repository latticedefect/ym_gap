import YMGap.WilsonLoop

/-!
# The submission's lattice measure, and Wilson loop expectations (2026-11-14)

`YangMills.wilsonLaw g l β haar` (`PublicWilson.lean`) is the normalised Wilson weight `exp (−β · wilsonEnergy)` against
the product of `haar` over the links. This file proves the first facts about it as a measure, for a probability
`haar`, and about the expectation of a Wilson loop.

## What is here

* `continuous_holonomy`, `continuous_wilsonLoop`, `continuous_wilsonEnergy`: continuity in the configuration.
* `isProbabilityMeasure_wilsonLaw`: the law is a probability measure, at every real `β`.
* `wilsonLaw_zero`: at `β = 0` it is the product measure.
* `integrable_wilsonLoop`, `norm_integral_wilsonLoop_le_one`: the expectation of a Wilson loop exists and has norm
  at most one, at every `β`, every lattice size and every list of steps.

## What is not here

No decay of the expectation with the size of the loop: no perimeter bound, no area law. Those are statements about
`β` (the area law is a theorem at small `β`, by Osterwalder–Seiler and by Cao–Nissim–Sheffield, and is open at the
couplings the continuum limit uses). No gauge invariance of the law itself.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory Set
open scoped ENNReal BigOperators

variable {g : GaugeGroup} {l : ℕ+}

/-! ## The configuration space is a second-countable Borel space -/

/-- The gauge group, a subgroup of a unitary matrix group, is second countable. -/
instance instSecondCountableTopologyImage (g : GaugeGroup) : SecondCountableTopology g.image := by
  haveI : SecondCountableTopology (Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin (g.n + 1) → Fin (g.n + 1) → ℂ))
  haveI : SecondCountableTopology (UnitaryRepresentation g.n) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  exact TopologicalSpace.Subtype.secondCountableTopology _

/-! ## Continuity in the configuration -/

lemma continuous_transport (s : Step l) : Continuous fun U : Configuration g l => s.transport U := by
  unfold Step.transport
  by_cases h : s.forward
  · simp only [h, if_true]
    exact continuous_apply _
  · simp only [h]
    exact (continuous_apply _).inv

lemma continuous_holonomy : ∀ γ : List (Step l), Continuous fun U : Configuration g l => holonomy U γ
  | [] => by
      simp only [holonomy]
      exact continuous_const
  | s :: γ => by
      simp only [holonomy]
      exact (continuous_transport s).mul (continuous_holonomy γ)

lemma continuous_wilsonLoop (γ : List (Step l)) : Continuous fun U : Configuration g l => wilsonLoop U γ := by
  unfold wilsonLoop
  have h1 : Continuous fun U : Configuration g l => (holonomy U γ).val.val :=
    continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_holonomy γ))
  exact h1.matrix_trace.div_const _

lemma continuous_wilsonEnergy : Continuous (wilsonEnergy : Configuration g l → ℝ) := by
  have h : (wilsonEnergy : Configuration g l → ℝ)
      = fun U => ∑ p : Site l × Directions, (1 - (wilsonLoop U (square p.1 p.2.val.1 p.2.val.2)).re) :=
    funext wilsonEnergy_eq_sum_wilsonLoop
  rw [h]
  exact continuous_finsetSum _ fun p _ =>
    continuous_const.sub (Complex.continuous_re.comp (continuous_wilsonLoop _))

/-! ## The law is a probability measure -/

/-- The Wilson weight is bounded above. -/
lemma exp_wilsonWeight_le (β : ℝ) (U : Configuration g l) :
    Real.exp (-β * wilsonEnergy U) ≤ Real.exp (|β| * (2 * (Fintype.card (Site l × Directions) : ℝ))) := by
  apply Real.exp_le_exp.mpr
  have h0 := wilsonEnergy_nonneg U
  have h1 := wilsonEnergy_le U
  calc -β * wilsonEnergy U ≤ |β| * wilsonEnergy U :=
        mul_le_mul_of_nonneg_right (neg_le_abs β) h0
    _ ≤ |β| * (2 * (Fintype.card (Site l × Directions) : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg β)

lemma integrable_wilsonWeight (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] :
    Integrable (fun U : Configuration g l => Real.exp (-β * wilsonEnergy U))
      (Measure.pi fun _ : Site l × Axis => haar) := by
  have hc : Continuous fun U : Configuration g l => Real.exp (-β * wilsonEnergy U) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_wilsonEnergy)
  refine Integrable.of_bound hc.aestronglyMeasurable
    (Real.exp (|β| * (2 * (Fintype.card (Site l × Directions) : ℝ)))) (ae_of_all _ fun U => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact exp_wilsonWeight_le β U

/-- **The submission's lattice law is a probability measure**, at every real `β`, for a probability `haar`. -/
theorem isProbabilityMeasure_wilsonLaw (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] :
    IsProbabilityMeasure (wilsonLaw g l β haar) := by
  set μ : Measure (Configuration g l) := Measure.pi fun _ : Site l × Axis => haar with hμ
  have hint := integrable_wilsonWeight (l := l) β haar
  have hZ : 0 < ∫ V : Configuration g l, Real.exp (-β * wilsonEnergy V) ∂μ := integral_exp_pos hint
  refine ⟨?_⟩
  show (μ.withDensity fun U => ENNReal.ofReal
    (Real.exp (-β * wilsonEnergy U) / ∫ V, Real.exp (-β * wilsonEnergy V) ∂μ)) univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hint.div_const _)
      (ae_of_all _ fun U => div_nonneg (Real.exp_pos _).le hZ.le),
    integral_div, div_self hZ.ne', ENNReal.ofReal_one]

/-- At `β = 0` the law is the product measure. -/
theorem wilsonLaw_zero (haar : Measure g.image) [IsProbabilityMeasure haar] :
    wilsonLaw g l 0 haar = Measure.pi fun _ : Site l × Axis => haar := by
  unfold wilsonLaw
  simp

/-! ## Wilson loop expectations -/

lemma integrable_wilsonLoop (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    (γ : List (Step l)) : Integrable (fun U : Configuration g l => wilsonLoop U γ) (wilsonLaw g l β haar) := by
  haveI := isProbabilityMeasure_wilsonLaw (l := l) β haar
  exact Integrable.of_bound (continuous_wilsonLoop γ).aestronglyMeasurable 1
    (ae_of_all _ fun U => norm_wilsonLoop_le_one U γ)

/-- **A Wilson loop expectation has norm at most one**, at every `β`, every lattice size and every list of
steps. -/
theorem norm_integral_wilsonLoop_le_one (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    (γ : List (Step l)) : ‖∫ U : Configuration g l, wilsonLoop U γ ∂wilsonLaw g l β haar‖ ≤ 1 := by
  haveI := isProbabilityMeasure_wilsonLaw (l := l) β haar
  have h := norm_integral_le_of_norm_le_const (μ := wilsonLaw g l β haar)
    (ae_of_all _ fun U : Configuration g l => norm_wilsonLoop_le_one U γ)
  simpa using h

end YangMills
