import YMGap.HalfEnergy

/-!
# Translations of the submission's lattice (2026-11-14)

The lattice is a torus, so configurations can be translated by any lattice vector. This file proves that the Wilson
energy and the lattice law are invariant, and how translations pass through the time reflection.

## What is here

* `shiftConfig a U`: the configuration translated by the lattice vector `a`.
* `wilsonEnergy_shiftConfig`: the Wilson energy is translation invariant.
* `measurePreserving_shiftConfig`: so is the product measure.
* `integral_wilsonLaw_eq`: an expectation under `wilsonLaw` as an integral against the product measure.
* `integral_wilsonLaw_comp`: expectations are invariant under any map that preserves the product measure and the
  energy; `integral_wilsonLaw_shiftConfig`: in particular under translations.
* `reflectConfig_shiftConfig`: reflecting a translated configuration is translating the reflected one by the
  reflected vector. For a time translation the reflected vector is its negative.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal

variable {g : GaugeGroup} {l : ℕ+}

/-! ## Translations -/

/-- The configuration translated by the lattice vector `a`. -/
def shiftConfig (a : Site l) (U : Configuration g l) : Configuration g l := fun e => U (e.1 + a, e.2)

lemma shiftConfig_apply (a : Site l) (U : Configuration g l) (x : Site l) (i : Axis) :
    shiftConfig a U (x, i) = U (x + a, i) := rfl

lemma shiftConfig_shiftConfig (a b : Site l) (U : Configuration g l) :
    shiftConfig a (shiftConfig b U) = shiftConfig (a + b) U := by
  funext e
  simp [shiftConfig, add_assoc]

lemma shiftConfig_zero (U : Configuration g l) : shiftConfig (0 : Site l) U = U := by
  funext e
  simp [shiftConfig]

lemma measurable_shiftConfig (a : Site l) : Measurable (shiftConfig (g := g) a) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

lemma plaquette_shiftConfig (a : Site l) (U : Configuration g l) (x : Site l) (i j : Axis) :
    plaquette (shiftConfig a U) x i j = plaquette U (x + a) i j := by
  unfold plaquette
  simp only [shiftConfig_apply, add_right_comm x _ a]

/-- **The Wilson energy is translation invariant.** -/
theorem wilsonEnergy_shiftConfig (a : Site l) (U : Configuration g l) :
    wilsonEnergy (shiftConfig a U) = wilsonEnergy U := by
  unfold wilsonEnergy
  simp_rw [plaquette_shiftConfig]
  exact Equiv.sum_comp ((Equiv.addRight a).prodCongr (Equiv.refl Directions))
    (fun q : Site l × Directions =>
      1 - ((plaquette U q.1 q.2.val.1 q.2.val.2).val.val.trace).re / ((g.n + 1 : ℕ) : ℝ))

/-- **The product measure is translation invariant.** -/
lemma measurePreserving_shiftConfig (a : Site l) (haar : Measure g.image) [SigmaFinite haar] :
    MeasurePreserving (shiftConfig (g := g) a)
      (Measure.pi fun _ : Site l × Axis => haar) (Measure.pi fun _ : Site l × Axis => haar) :=
  MeasurePreserving.symm _ (measurePreserving_piCongrLeft (fun _ : Site l × Axis => haar)
    ((Equiv.addRight a).prodCongr (Equiv.refl Axis)))

/-! ## Expectations under the Wilson law -/

/-- An expectation under the Wilson law is an integral of the normalised weight against the product measure. -/
lemma integral_wilsonLaw_eq (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    (H : Configuration g l → ℂ) :
    ∫ U : Configuration g l, H U ∂wilsonLaw g l β haar
      = ∫ U : Configuration g l,
          ((Real.exp (-β * wilsonEnergy U)
            / ∫ V : Configuration g l, Real.exp (-β * wilsonEnergy V)
                ∂(Measure.pi fun _ : Site l × Axis => haar) : ℝ) : ℂ) * H U
          ∂(Measure.pi fun _ : Site l × Axis => haar) := by
  set μ : Measure (Configuration g l) := Measure.pi fun _ : Site l × Axis => haar with hμ
  set Z : ℝ := ∫ V : Configuration g l, Real.exp (-β * wilsonEnergy V) ∂μ with hZdef
  have hZ : 0 < Z := integral_exp_pos (integrable_wilsonWeight (l := l) β haar)
  have hdens : Measurable fun U : Configuration g l =>
      ENNReal.ofReal (Real.exp (-β * wilsonEnergy U) / Z) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_wilsonEnergy)).measurable.div_const
      Z).ennreal_ofReal
  show ∫ U : Configuration g l, H U
      ∂(μ.withDensity fun U => ENNReal.ofReal (Real.exp (-β * wilsonEnergy U) / Z)) = _
  rw [integral_withDensity_eq_integral_toReal_smul hdens (ae_of_all _ fun U => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  show (ENNReal.ofReal (Real.exp (-β * wilsonEnergy U) / Z)).toReal • H U = _
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ.le), Complex.real_smul]

/-- **Expectations are invariant under a map that preserves the product measure and the energy.** -/
theorem integral_wilsonLaw_comp (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    (T : Configuration g l → Configuration g l)
    (hT : MeasurePreserving T (Measure.pi fun _ : Site l × Axis => haar)
      (Measure.pi fun _ : Site l × Axis => haar))
    (hE : ∀ U, wilsonEnergy (T U) = wilsonEnergy U)
    (H : Configuration g l → ℂ) (hH : Measurable H) :
    ∫ U : Configuration g l, H (T U) ∂wilsonLaw g l β haar
      = ∫ U : Configuration g l, H U ∂wilsonLaw g l β haar := by
  rw [integral_wilsonLaw_eq, integral_wilsonLaw_eq]
  set μ : Measure (Configuration g l) := Measure.pi fun _ : Site l × Axis => haar with hμ
  set Z : ℝ := ∫ V : Configuration g l, Real.exp (-β * wilsonEnergy V) ∂μ with hZdef
  have hk : Measurable fun V : Configuration g l =>
      ((Real.exp (-β * wilsonEnergy V) / Z : ℝ) : ℂ) * H V :=
    (Complex.measurable_ofReal.comp
      ((Real.continuous_exp.comp (continuous_const.mul continuous_wilsonEnergy)).measurable.div_const
        Z)).mul hH
  have hmap := integral_map (μ := μ) hT.measurable.aemeasurable hk.aestronglyMeasurable
  rw [hT.map_eq] at hmap
  rw [hmap]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  show ((Real.exp (-β * wilsonEnergy U) / Z : ℝ) : ℂ) * H (T U)
    = ((Real.exp (-β * wilsonEnergy (T U)) / Z : ℝ) : ℂ) * H (T U)
  rw [hE U]

/-- **Expectations are translation invariant.** -/
theorem integral_wilsonLaw_shiftConfig (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    (a : Site l) (H : Configuration g l → ℂ) (hH : Measurable H) :
    ∫ U : Configuration g l, H (shiftConfig a U) ∂wilsonLaw g l β haar
      = ∫ U : Configuration g l, H U ∂wilsonLaw g l β haar :=
  integral_wilsonLaw_comp β haar (shiftConfig a) (measurePreserving_shiftConfig a haar)
    (wilsonEnergy_shiftConfig a) H hH

/-! ## Translations and the time reflection -/

lemma reflectSite_add (x y : Site l) : reflectSite (x + y) = reflectSite x + reflectSite y := by
  funext k
  by_cases hk : k = timeAxis
  · subst hk
    simp [reflectSite]
    ring
  · simp [reflectSite, hk]

lemma reflectSite_nsmul_timeStep (n : ℕ) :
    reflectSite (n • timeStep l) = -(n • timeStep l) := by
  funext k
  by_cases hk : k = timeAxis
  · subst hk
    simp [reflectSite]
  · simp [reflectSite, hk, timeStep]

lemma measurable_reflectConfig : Measurable (reflectConfig (g := g) (l := l)) := by
  refine measurable_pi_iff.mpr fun e => ?_
  by_cases h : e.2 = timeAxis
  · have hf : (fun U : Configuration g l => reflectConfig U e)
        = fun U => (U (reflectSite e.1 - timeStep l, timeAxis))⁻¹ := by
      funext U
      simp [reflectConfig, h]
    rw [hf]
    exact (measurable_pi_apply _).inv
  · have hf : (fun U : Configuration g l => reflectConfig U e) = fun U => U (reflectSite e.1, e.2) := by
      funext U
      simp [reflectConfig, h]
    rw [hf]
    exact measurable_pi_apply _

/-- **Reflecting a translated configuration is translating the reflected one by the reflected vector.** -/
theorem reflectConfig_shiftConfig (a : Site l) (U : Configuration g l) :
    reflectConfig (shiftConfig a U) = shiftConfig (reflectSite a) (reflectConfig U) := by
  funext e
  obtain ⟨x, i⟩ := e
  by_cases hi : i = timeAxis
  · subst hi
    show reflectConfig (shiftConfig a U) (x, timeAxis) = reflectConfig U (x + reflectSite a, timeAxis)
    rw [reflectConfig_time, reflectConfig_time, reflectSite_add, reflectSite_involutive a,
      shiftConfig_apply, sub_add_eq_add_sub]
  · show reflectConfig (shiftConfig a U) (x, i) = reflectConfig U (x + reflectSite a, i)
    rw [reflectConfig_spatial _ _ hi, reflectConfig_spatial _ _ hi, reflectSite_add,
      reflectSite_involutive a, shiftConfig_apply]

end YangMills
