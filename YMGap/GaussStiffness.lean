import YMGap.GbsWick

/-!
# The stiffness of a Gaussian cell: β times the contact less the covariance of the current (2026-11-26)

Tom, 2026-11-26: "so just copy the bits from them we need we needed the weak coupling", "okay now how do they wire up
to our stuff", "Yes, write it".

## Where this comes from

`StiffnessIteration.cellStiff` is the stiffness of a pinned cell under a twist of its plaquettes: `β` times the mean of
the second derivative of the energy in the twist, less `β²` times the variance of the first derivative (the current),
under the pinned Wilson law `e^{−β E}`. At weak coupling the law of the free links near the identity is, to leading
order, a Gaussian in the Lie-algebra coordinates, with precision `β T₀` (`T₀` the Hessian of the Wilson energy at the
identity). In that approximation the second derivative of the energy in the twist is a constant, the contact `κ`, and
the first derivative is a linear form, the current `⟪j, x⟫`. This file computes that stiffness exactly, with the
Gaussian algebra of Bałaban's block-spin transformations vendored from `4D_Wilson_Loop_RG` (`GbsWick`, CC0).

## What is here

* `gaussZ`, `gaussMean`: the Gaussian partition function `∫ e^{−½⟪x, T x⟫}` and the normalised mean.
  **`gaussZ_pos`**.
* **`mean_current`**: the current has mean zero (Wick's recursion on one leg, `gaussMoment_eq_sum`).
* **`mean_current_sq`**: its second moment is `⟪j, C j⟫`, `T C = 1` (Wick's recursion on two legs).
* `currentVar`, **`currentVar_eq`**: the variance of the current is `⟪j, C j⟫`.
* `gaussCellStiff β κ T j = β κ − β² Var(⟪j, x⟫)`, the shape of `cellStiff`; **`gaussCellStiff_eq`**:
  `β κ − β² ⟪j, C j⟫`.
* **`gaussCellStiff_scaled`**: at precision `β T₀`, covariance `β⁻¹ C₀`, the stiffness is `β (κ − ⟪j, C₀ j⟫)`: the
  coupling times the contact less the covariance of the current at unit coupling.

## What it does not

* **The small-field approximation**, the link to `cellStiff` itself: that the pinned Wilson law on the group is this
  Gaussian up to controlled errors (and the large fields suppressed). That is Bałaban's small-field and large-field
  control; their `CoreLean` has parts of it (`SmallFieldDecay`, `SFShellDecay`, …), partly conditional in their own
  programme. Not here.
* **The drop per scale.** The Gaussian stiffness `β (κ − ⟪j, C₀ j⟫)` is scale free for a scale-free twist, as a free
  field does not run (a reading, not a theorem here). The drop that `StiffnessIteration.StiffIterationAt` asks for is
  the non-abelian part: the commutator vertices of `CommutatorForm` and `ModeGain`, whose moments are `GbsWick`'s
  higher Wick sums, and the block step from side `R` to side `bR` (`GbsEffectiveForm`, `GbsConvolution`,
  `GbsCoefficients`). Not here.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.GaussStiffness

open MeasureTheory Real GaussianBlockSpin
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Gaussian partition function `Z_T = ∫ e^{−½⟪x, T x⟫} dx`. -/
def gaussZ (T : E →ₗ[ℝ] E) : ℝ := ∫ x, gaussWeight T x

/-- The Gaussian mean of `f`: `(∫ f e^{−½⟪x, T x⟫}) / Z_T`. -/
def gaussMean (T : E →ₗ[ℝ] E) (f : E → ℝ) : ℝ := (∫ x, f x * gaussWeight T x) / gaussZ T

/-- The variance of the current `⟪j, x⟫` under the Gaussian of precision `T`. -/
def currentVar (T : E →ₗ[ℝ] E) (j : E) : ℝ :=
  gaussMean T (fun x => ⟪j, x⟫ ^ 2) - gaussMean T (fun x => ⟪j, x⟫) ^ 2

/-- **The stiffness of a Gaussian cell**, in the shape of `StiffnessIteration.cellStiff`: `β` times the contact `κ`
less `β²` times the variance of the current. -/
def gaussCellStiff (β κ : ℝ) (T : E →ₗ[ℝ] E) (j : E) : ℝ := β * κ - β ^ 2 * currentVar T j

theorem gaussZ_pos {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (hpos : ∀ x, x ≠ 0 → 0 < ⟪x, T x⟫) :
    0 < gaussZ T := by
  unfold gaussZ
  have hi := integrable_gaussWeight hT hpos
  unfold gaussWeight at hi ⊢
  exact integral_exp_pos hi

lemma gaussMoment_empty (T : E →ₗ[ℝ] E) {ι : Type*} (v : ι → E) :
    gaussMoment T (∅ : Finset ι) v = gaussZ T := by
  simp [gaussMoment, linProd, gaussZ]

/-- **The current has mean zero.** -/
theorem mean_current {T C : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (hpos : ∀ x, x ≠ 0 → 0 < ⟪x, T x⟫)
    (hTC : ∀ w, T (C w) = w) (j : E) : gaussMean T (fun x => ⟪j, x⟫) = 0 := by
  have h := gaussMoment_eq_sum hT hpos hTC ({0} : Finset (Fin 1)) ![j] (Finset.mem_singleton_self 0)
  rw [Finset.erase_singleton, Finset.sum_empty] at h
  have e : (∫ x, ⟪j, x⟫ * gaussWeight T x) = gaussMoment T ({0} : Finset (Fin 1)) ![j] := by
    simp [gaussMoment, linProd]
  unfold gaussMean
  rw [e, h, zero_div]

/-- **The second moment of the current is `⟪j, C j⟫`.** -/
theorem mean_current_sq {T C : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (hpos : ∀ x, x ≠ 0 → 0 < ⟪x, T x⟫)
    (hTC : ∀ w, T (C w) = w) (j : E) : gaussMean T (fun x => ⟪j, x⟫ ^ 2) = ⟪j, C j⟫ := by
  have h := gaussMoment_eq_sum hT hpos hTC (Finset.univ : Finset (Fin 2)) ![j, j] (Finset.mem_univ 0)
  have hs : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have h0 : ({1} : Finset (Fin 2)).erase 1 = ∅ := by decide
  rw [hs, Finset.sum_singleton, h0, gaussMoment_empty] at h
  have hu : (∫ x, ⟪j, x⟫ ^ 2 * gaussWeight T x) = gaussMoment T (Finset.univ : Finset (Fin 2)) ![j, j] := by
    simp [gaussMoment, linProd, Fin.prod_univ_two, sq]
  have hv : (⟪(![j, j] : Fin 2 → E) 1, C ((![j, j] : Fin 2 → E) 0)⟫) = ⟪j, C j⟫ := rfl
  unfold gaussMean
  rw [hu, h, hv, mul_div_assoc, div_self (gaussZ_pos hT hpos).ne', mul_one]

/-- **The variance of the current is `⟪j, C j⟫`.** -/
theorem currentVar_eq {T C : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (hpos : ∀ x, x ≠ 0 → 0 < ⟪x, T x⟫)
    (hTC : ∀ w, T (C w) = w) (j : E) : currentVar T j = ⟪j, C j⟫ := by
  unfold currentVar
  rw [mean_current_sq hT hpos hTC, mean_current hT hpos hTC]
  ring

/-- **The stiffness of a Gaussian cell is `β κ − β² ⟪j, C j⟫`.** -/
theorem gaussCellStiff_eq {T C : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (hpos : ∀ x, x ≠ 0 → 0 < ⟪x, T x⟫)
    (hTC : ∀ w, T (C w) = w) (β κ : ℝ) (j : E) :
    gaussCellStiff β κ T j = β * κ - β ^ 2 * ⟪j, C j⟫ := by
  unfold gaussCellStiff
  rw [currentVar_eq hT hpos hTC]

/-- **At coupling `β`**: with precision `β T₀` and covariance `β⁻¹ C₀` (`T₀ C₀ = 1`), the stiffness of the Gaussian
cell is `β (κ − ⟪j, C₀ j⟫)`. -/
theorem gaussCellStiff_scaled {T₀ C₀ : E →ₗ[ℝ] E} (hT : T₀.IsSymmetric) (hpos : ∀ x, x ≠ 0 → 0 < ⟪x, T₀ x⟫)
    (hTC : ∀ w, T₀ (C₀ w) = w) {β : ℝ} (hβ : 0 < β) (κ : ℝ) (j : E) :
    gaussCellStiff β κ (β • T₀) j = β * (κ - ⟪j, C₀ j⟫) := by
  have hT' : (β • T₀).IsSymmetric := isSymmetric_smul_of hT β
  have hpos' : ∀ x, x ≠ 0 → 0 < ⟪x, (β • T₀) x⟫ := by
    intro x hx
    rw [LinearMap.smul_apply, inner_smul_right]
    exact mul_pos hβ (hpos x hx)
  have hTC' : ∀ w, (β • T₀) ((β⁻¹ • C₀) w) = w := by
    intro w
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hTC, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul]
  rw [gaussCellStiff_eq hT' hpos' hTC', LinearMap.smul_apply, inner_smul_right]
  field_simp

end YangMills.GaussStiffness
