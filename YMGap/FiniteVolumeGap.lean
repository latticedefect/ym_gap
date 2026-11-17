import Mathlib
import YMGap.EigenRatio
import YMGap.PositiveEigenfunction

/-!
# The spectral gap of the submission's transfer kernel in finite volume, with no hypothesis (2026-11-17)

`YMGap/EigenRatio.lean` bounds the second eigenvalue of the kernel `heat` against the first, given a positive
continuous eigenfunction. `YMGap/PositiveEigenfunction.lean` proves that a positive kernel with a Doeblin floor has
one. This file puts the two together for the slice.

## What is here

* `doeblin_heat`: for `β ≥ 0` the real kernel `heatR` satisfies the Doeblin hypothesis with `d = e^{−βV/2}` and
  `c = e^{−2β·#links}`.
* **`exists_positive_eigenfunction`**: for `β ≥ 0` the transfer operator has a positive continuous eigenfunction
  with a positive eigenvalue.
* `heat_form_le_top`: the eigenvalue of a positive eigenfunction is the top of the form:
  `Re ∬ f heat f ≤ λ ∫ f²` for every continuous `f`.
* **`finite_volume_gap`**: for `β ≥ 0`, in every volume, there are a positive continuous `Ω` and `λ > 0` with
  `transfer Ω = λ Ω`, such that the form at `Ω` is `λ ∫ Ω²`, the form is at most `λ ∫ f²` on every continuous `f`,
  and at most `(1 − e^{−2β·#links}) λ ∫ f²` on every continuous `f` orthogonal to the half weight.
* **`second_eigenvalue_le`**: the same in min–max form.

## What is not here

A bound uniform in the volume. The constant `1 − e^{−2β·#links}` tends to 1 as the number of links grows, so the
mass `−log(1 − e^{−2β·#links})` tends to 0. This is the gap of a finite system, not the mass gap of the theory.
(The infinite-volume gap at strong coupling is `YMGap/SpectralGap.lean`, a different statement by a different
route.)
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.FiniteVolumeGap

open MeasureTheory YM YM.Lattice YM.Slice Function
open YangMills.LatticeLetter YangMills.PlaquetteLetter YangMills.LetterFlip
open YangMills.SliceTensor YangMills.SliceGaussLaw YangMills.KineticSlice YangMills.FirstEigenvalue
open YangMills.EigenRatio

variable (G : Gauge) {n : Side} (a : Axis)

/-- The real kernel as a continuous map on pairs of slices. -/
def kernelC (β : ℝ) : C(Leaf G a n × Leaf G a n, ℝ) :=
  ⟨fun p => heatR G a β p.1 p.2, continuous_heatR G a β⟩

/-- The half weight as a continuous map. -/
def halfC (β : ℝ) : C(Leaf G a n, ℝ) := ⟨fun X => evenPart a β X, continuous_evenPart G a β⟩

/-- **The submission's kernel has a Doeblin floor.** -/
theorem doeblin_heat {β : ℝ} (hβ : 0 ≤ β) :
    PositiveEigenfunction.Doeblin (kernelC G (n := n) a β) (halfC G (n := n) a β)
      (Real.exp (-(2 * β * Fintype.card (Tile a n)))) where
  d_pos X := evenPart_pos G a β X
  c_pos := Real.exp_pos _
  c_le := by
    rw [Real.exp_le_one_iff]
    have h : (0 : ℝ) ≤ Fintype.card (Tile a n) := Nat.cast_nonneg _
    nlinarith
  lower X Y := by
    have h := remR_nonneg G a hβ X Y
    unfold remR at h
    exact sub_nonneg.mp h
  upper X Y := heatR_le G a hβ X Y

/-- **The transfer operator has a positive continuous eigenfunction**, for every `β ≥ 0` and every volume. -/
theorem exists_positive_eigenfunction {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (Ω : Leaf G a n → ℝ) (lam : ℝ), Continuous Ω ∧ (∀ X, 0 < Ω X) ∧ 0 < lam ∧
      ∀ X, transfer a β (fun Y => (Ω Y : ℂ)) X = ((lam * Ω X : ℝ) : ℂ) := by
  obtain ⟨Ω, lam, hlam, hpos, heq⟩ :=
    PositiveEigenfunction.exists_pos_eigenfunction (trans n G a) (doeblin_heat G a hβ)
  refine ⟨Ω, lam, Ω.continuous, hpos, hlam, fun X => ?_⟩
  rw [transfer_ofReal]
  exact congrArg (fun r : ℝ => (r : ℂ)) (heq X)

lemma heatR_nonneg (β : ℝ) (X Y : Leaf G a n) : 0 ≤ heatR G a β X Y := by
  unfold heatR
  exact mul_nonneg (mul_nonneg (evenPart_pos G a β X).le (kinR_nonneg G a β X Y))
    (evenPart_pos G a β Y).le

/-- **The eigenvalue of a positive eigenfunction is the top of the form.** -/
theorem heat_form_le_top (β : ℝ) {Ω : Leaf G a n → ℝ} (hΩc : Continuous Ω) (hΩpos : ∀ X, 0 < Ω X)
    {lam : ℝ} (hΩ : ∀ X, transfer a β (fun Y => (Ω Y : ℂ)) X = ((lam * Ω X : ℝ) : ℂ))
    (f : Leaf G a n → ℝ) (hf : Continuous f) :
    (∫ X, ∫ Y, (f X : ℂ) * heat a β X Y * (f Y : ℂ) ∂(trans n G a) ∂(trans n G a)).re ≤
      lam * ∫ X, f X ^ 2 ∂(trans n G a) := by
  have hrow : ∀ X : Leaf G a n, ∫ Y, heatR G a β X Y * Ω Y ∂(trans n G a) = lam * Ω X := by
    intro X
    have h := hΩ X
    rw [transfer_ofReal] at h
    exact Complex.ofReal_injective h
  have hcol : ∀ Y : Leaf G a n, ∫ X, heatR G a β X Y * Ω X ∂(trans n G a) = lam * Ω Y := by
    intro Y
    have e : (fun X : Leaf G a n => heatR G a β X Y * Ω X) = fun X => heatR G a β Y X * Ω X := by
      funext X
      rw [← heatR_symm G a β X Y]
    rw [e]
    exact hrow Y
  rw [re_form_eq G a β hf]
  exact schur_form_le (trans n G a) (r := fun p => heatR G a β p.1 p.2) (continuous_heatR G a β)
    (fun p => heatR_nonneg G a β p.1 p.2) hΩc hΩpos (fun X => (hrow X).le) (fun Y => (hcol Y).le) hf

/-- **The spectral gap of the transfer kernel in finite volume.** For `β ≥ 0` there are a positive continuous
function `Ω` and a number `λ > 0` such that `Ω` is an eigenfunction of the transfer operator with eigenvalue `λ`,
the form of the kernel is at most `λ ∫ f²` on every continuous `f` (so `λ` is the first eigenvalue), and it is at
most `(1 − e^{−2β·#links}) λ ∫ f²` on every continuous `f` orthogonal to the half weight `e^{−βV/2}`. -/
theorem finite_volume_gap {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (Ω : Leaf G a n → ℝ) (lam : ℝ), Continuous Ω ∧ (∀ X, 0 < Ω X) ∧ 0 < lam ∧
      (∀ X, transfer a β (fun Y => (Ω Y : ℂ)) X = ((lam * Ω X : ℝ) : ℂ)) ∧
      (∫ X, ∫ Y, (Ω X : ℂ) * heat a β X Y * (Ω Y : ℂ) ∂(trans n G a) ∂(trans n G a)).re =
        lam * ∫ X, Ω X ^ 2 ∂(trans n G a) ∧
      (∀ f : Leaf G a n → ℝ, Continuous f →
        (∫ X, ∫ Y, (f X : ℂ) * heat a β X Y * (f Y : ℂ) ∂(trans n G a) ∂(trans n G a)).re ≤
          lam * ∫ X, f X ^ 2 ∂(trans n G a)) ∧
      (∀ f : Leaf G a n → ℝ, Continuous f → ∫ X, evenPart a β X * f X ∂(trans n G a) = 0 →
        (∫ X, ∫ Y, (f X : ℂ) * heat a β X Y * (f Y : ℂ) ∂(trans n G a) ∂(trans n G a)).re ≤
          (1 - Real.exp (-(2 * β * Fintype.card (Tile a n)))) * lam *
            ∫ X, f X ^ 2 ∂(trans n G a)) := by
  obtain ⟨Ω, lam, hΩc, hΩpos, hlam, hΩ⟩ := exists_positive_eigenfunction G (n := n) a hβ
  exact ⟨Ω, lam, hΩc, hΩpos, hlam, hΩ, eigenfunction_rayleigh G a β hΩc hΩ,
    fun f hf => heat_form_le_top G a β hΩc hΩpos hΩ f hf,
    fun f hf h0 => heat_form_le_of_eigenfunction G a hβ hΩc hΩpos hΩ f hf h0⟩

/-- **The second eigenvalue against the first, in min–max form, with no hypothesis.** For `β ≥ 0` there is `λ > 0`,
attained by the form at a positive continuous function, such that any two continuous functions have a combination,
with coefficients not both zero, on which the form is at most `(1 − e^{−2β·#links}) λ` times the square norm. -/
theorem second_eigenvalue_le {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (Ω : Leaf G a n → ℝ) (lam : ℝ), Continuous Ω ∧ (∀ X, 0 < Ω X) ∧ 0 < lam ∧
      (∫ X, ∫ Y, (Ω X : ℂ) * heat a β X Y * (Ω Y : ℂ) ∂(trans n G a) ∂(trans n G a)).re =
        lam * ∫ X, Ω X ^ 2 ∂(trans n G a) ∧
      ∀ f₁ f₂ : Leaf G a n → ℝ, Continuous f₁ → Continuous f₂ →
        ∃ c₁ c₂ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧
          (∫ X, ∫ Y, ((c₁ * f₁ X + c₂ * f₂ X : ℝ) : ℂ) * heat a β X Y *
              ((c₁ * f₁ Y + c₂ * f₂ Y : ℝ) : ℂ) ∂(trans n G a) ∂(trans n G a)).re ≤
            (1 - Real.exp (-(2 * β * Fintype.card (Tile a n)))) * lam *
              ∫ X, (c₁ * f₁ X + c₂ * f₂ X) ^ 2 ∂(trans n G a) := by
  obtain ⟨Ω, lam, hΩc, hΩpos, hlam, hΩ⟩ := exists_positive_eigenfunction G (n := n) a hβ
  exact ⟨Ω, lam, hΩc, hΩpos, hlam, eigenfunction_rayleigh G a β hΩc hΩ,
    fun f₁ f₂ h₁ h₂ => heat_second_le_of_eigenfunction G a hβ hΩc hΩpos hΩ f₁ f₂ h₁ h₂⟩

end YangMills.FiniteVolumeGap
