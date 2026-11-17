import Mathlib
import YMGap.LetterCoupling

/-!
# The one-link kinetic step contracts mean-zero functions (Doeblin) (2026-11-16)

The first of the three steps left open by `YMGap/TensorContraction.lean` towards
`YangMills.LetterFlip.KineticContraction`: the estimate on a single link.

The one-link Wilson weight `w = linkWeight β` satisfies `e^{−2β} ≤ w ≤ 1` for `β ≥ 0` (`LatticeLetter.exp_le_linkWeight`).
So the one-link kinetic step `(k f)(x) = ∫ w(x⁻¹ y) f(y) dy` has a density bounded below by `e^{−2β}` against Haar
measure, and on functions of mean zero only the rest of the kernel, of total mass `linkZ − e^{−2β}`, acts.

## What is here

* `sq_le_mul_of_quadratic_nonneg`: a real quadratic `C − 2tB + t²A ≥ 0` with `A ≥ 0` has `B² ≤ A C`.
* `weighted_cs`: Cauchy–Schwarz against a nonnegative continuous weight on the link:
  `(∫ m f)² ≤ (∫ m) (∫ m f²)`.
* `linkStep β f x = ∫ y, linkWeight β (x⁻¹ y) f y`: the one-link kinetic step (not normalised).
  `integral_linkWeight_left`, `integral_linkWeight_right`: its kernel has mass `linkZ` in each variable.
* `kernel_sq_le`: Schur's test for a continuous nonnegative kernel on the link with equal masses `A` in both variables:
  `∫ (∫ m(x, y) f(y) dy)² dx ≤ A² ∫ f²`.
* `linkStep_const` (the step multiplies constants by `linkZ`), `linkStep_sq_le_all` (norm at most `linkZ` on every
  continuous function), `linkStep_symm` (symmetric): the three hypotheses of `TensorContraction.form_list_prod_le`
  on a single link, in integral form.
* **`linkStep_sq_le`**: for `β ≥ 0` and continuous `f` of mean zero,
  `∫ (linkStep β f)² ≤ (linkZ β − e^{−2β})² ∫ f²`.
* **`linkStep_contraction`**: the same relative to the vacuum's weight: with `ℓ = 1 − e^{−2β}/linkZ β`,
  `∫ (linkStep β f)² ≤ (linkZ β · ℓ)² ∫ f²`, and `0 ≤ ℓ < 1`.

## What is not here

The slice. The kinetic kernel of a slice is the product over its links of this step, with the temporal links
integrated. The coordinate operators on functions of a slice and the hypotheses of the tensorisation are in
`YMGap/SliceTensor.lean`; the identification with `PlaquetteLetter.kin`, and with it the proof of
`LetterFlip.KineticContraction`, is in `YMGap/KineticSlice.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.KineticDoeblin

open MeasureTheory YM
open YangMills.LatticeLetter YangMills.LetterCoupling

/-- A real quadratic `C − 2tB + t²A` that is nonnegative for every `t`, with `A ≥ 0`, has `B² ≤ A C`. -/
lemma sq_le_mul_of_quadratic_nonneg {A B C : ℝ} (hA : 0 ≤ A)
    (h : ∀ t : ℝ, 0 ≤ C - 2 * t * B + t ^ 2 * A) : B ^ 2 ≤ A * C := by
  rcases hA.eq_or_lt with hA0 | hApos
  · have hB : B = 0 := by
      by_contra hB
      have h1 := h ((C + 1) / (2 * B))
      rw [← hA0] at h1
      have e : C - 2 * ((C + 1) / (2 * B)) * B + ((C + 1) / (2 * B)) ^ 2 * 0 = -1 := by
        field_simp
        ring
      linarith
    rw [hB, ← hA0]
    simp
  · have h1 := h (B / A)
    have e : C - 2 * (B / A) * B + (B / A) ^ 2 * A = C - B ^ 2 / A := by
      field_simp
      ring
    rw [e] at h1
    have h2 : B ^ 2 / A ≤ C := by linarith
    rw [div_le_iff₀ hApos] at h2
    linarith

variable (G : Gauge)

/-- **Cauchy–Schwarz against a nonnegative weight on the link.** -/
lemma weighted_cs {m f : G.El → ℝ} (hm : Continuous m) (hf : Continuous f) (hm0 : ∀ y, 0 ≤ m y) :
    (∫ y, m y * f y ∂G.probHaar) ^ 2 ≤
      (∫ y, m y ∂G.probHaar) * ∫ y, m y * f y ^ 2 ∂G.probHaar := by
  have im := integrable_of_continuous G hm
  have imf := integrable_of_continuous G (hm.mul hf)
  have imf2 := integrable_of_continuous G (hm.mul (hf.pow 2))
  refine sq_le_mul_of_quadratic_nonneg (integral_nonneg hm0) fun t => ?_
  have e : ∫ y, m y * (f y - t) ^ 2 ∂G.probHaar =
      (∫ y, m y * f y ^ 2 ∂G.probHaar) - 2 * t * (∫ y, m y * f y ∂G.probHaar)
        + t ^ 2 * ∫ y, m y ∂G.probHaar := by
    have h1 : Integrable (fun y => m y * f y ^ 2) G.probHaar := imf2
    have h2 : Integrable (fun y => 2 * t * (m y * f y)) G.probHaar := imf.const_mul (2 * t)
    have h3 : Integrable (fun y => t ^ 2 * m y) G.probHaar := im.const_mul (t ^ 2)
    have e1 : (fun y => m y * (f y - t) ^ 2) =
        (fun y => m y * f y ^ 2) - (fun y => 2 * t * (m y * f y)) + fun y => t ^ 2 * m y := by
      funext y
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    rw [e1, integral_add' (h1.sub h2) h3, integral_sub' h1 h2, integral_const_mul, integral_const_mul]
  rw [← e]
  exact integral_nonneg fun y => mul_nonneg (hm0 y) (sq_nonneg _)

/-- **The one-link kinetic step** (not normalised): `(k f)(x) = ∫ w(x⁻¹ y) f(y) dy`. -/
def linkStep (β : ℝ) (f : G.El → ℝ) (x : G.El) : ℝ :=
  ∫ y, linkWeight G β (x⁻¹ * y) * f y ∂G.probHaar

lemma continuous_left (β : ℝ) (x : G.El) : Continuous fun y : G.El => linkWeight G β (x⁻¹ * y) :=
  (continuous_linkWeight G β).comp (by fun_prop)

lemma continuous_pair (β : ℝ) : Continuous fun p : G.El × G.El => linkWeight G β (p.1⁻¹ * p.2) :=
  (continuous_linkWeight G β).comp (by fun_prop)

lemma continuous_right (β : ℝ) (y : G.El) : Continuous fun x : G.El => linkWeight G β (x⁻¹ * y) := by
  have h : Continuous fun x : G.El => x⁻¹ * y := continuous_inv.mul continuous_const
  exact Continuous.comp (g := linkWeight G β) (f := fun x : G.El => x⁻¹ * y) (continuous_linkWeight G β) h

/-- The kernel has mass `linkZ` in the second variable. -/
lemma integral_linkWeight_left (β : ℝ) (x : G.El) :
    ∫ y, linkWeight G β (x⁻¹ * y) ∂G.probHaar = linkZ G β :=
  integral_mul_left_eq_self (μ := G.probHaar) (fun y => linkWeight G β y) x⁻¹

/-- The kernel has mass `linkZ` in the first variable. -/
lemma integral_linkWeight_right (β : ℝ) (y : G.El) :
    ∫ x, linkWeight G β (x⁻¹ * y) ∂G.probHaar = linkZ G β := by
  have s1 := integral_inv_eq_self (fun x => linkWeight G β (x * y)) G.probHaar
  have s2 := integral_mul_right_eq_self (μ := G.probHaar) (fun x => linkWeight G β x) y
  exact s1.trans s2

/-- **Schur's test on the link.** A continuous nonnegative kernel with the same mass `A` in each variable has norm at
most `A` on square-integrable functions. -/
lemma kernel_sq_le {m : G.El × G.El → ℝ} (hm : Continuous m) (hm0 : ∀ p, 0 ≤ m p) {A : ℝ}
    (hA1 : ∀ x, ∫ y, m (x, y) ∂G.probHaar = A) (hA2 : ∀ y, ∫ x, m (x, y) ∂G.probHaar = A)
    {f : G.El → ℝ} (hf : Continuous f) :
    ∫ x, (∫ y, m (x, y) * f y ∂G.probHaar) ^ 2 ∂G.probHaar ≤ A ^ 2 * ∫ y, f y ^ 2 ∂G.probHaar := by
  have hmx : ∀ x : G.El, Continuous fun y : G.El => m (x, y) := fun x =>
    Continuous.comp (g := m) (f := fun y : G.El => (x, y)) hm (by fun_prop)
  have hpt : ∀ x, (∫ y, m (x, y) * f y ∂G.probHaar) ^ 2 ≤ A * ∫ y, m (x, y) * f y ^ 2 ∂G.probHaar := by
    intro x
    rw [← hA1 x]
    exact weighted_cs G (hmx x) hf (fun y => hm0 _)
  have hFb0 : Continuous fun p : G.El × G.El => f p.2 := hf.comp continuous_snd
  have hFb : Continuous fun p : G.El × G.El => f p.2 ^ 2 := hFb0.pow 2
  have hFc : Continuous fun p : G.El × G.El => m p * f p.2 ^ 2 := hm.mul hFb
  have hFi := integrable_two G hFc
  have hinner : Integrable (fun x => ∫ y, m (x, y) * f y ^ 2 ∂G.probHaar) G.probHaar :=
    hFi.integral_prod_left
  have hin : ∀ y : G.El, ∫ x, m (x, y) * f y ^ 2 ∂G.probHaar = A * f y ^ 2 := by
    intro y
    rw [integral_mul_const, hA2]
  calc ∫ x, (∫ y, m (x, y) * f y ∂G.probHaar) ^ 2 ∂G.probHaar
      ≤ ∫ x, A * ∫ y, m (x, y) * f y ^ 2 ∂G.probHaar ∂G.probHaar :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _) (hinner.const_mul _)
          (Filter.Eventually.of_forall hpt)
    _ = A * ∫ y, ∫ x, m (x, y) * f y ^ 2 ∂G.probHaar ∂G.probHaar := by
        rw [integral_const_mul, integral_integral_swap hFi]
    _ = A ^ 2 * ∫ y, f y ^ 2 ∂G.probHaar := by
        simp_rw [hin]
        rw [integral_const_mul]
        ring

/-- The step multiplies a constant by `linkZ`: the constants are its vacuum. -/
theorem linkStep_const (β c : ℝ) (x : G.El) : linkStep G β (fun _ => c) x = linkZ G β * c := by
  unfold linkStep
  rw [integral_mul_const, integral_linkWeight_left]

/-- **The step has norm at most `linkZ`** on every continuous function. -/
theorem linkStep_sq_le_all (β : ℝ) {f : G.El → ℝ} (hf : Continuous f) :
    ∫ x, linkStep G β f x ^ 2 ∂G.probHaar ≤ linkZ G β ^ 2 * ∫ y, f y ^ 2 ∂G.probHaar :=
  kernel_sq_le G (m := fun p => linkWeight G β (p.1⁻¹ * p.2)) (continuous_pair G β)
    (fun _ => (linkWeight_pos G β _).le) (fun x => integral_linkWeight_left G β x)
    (fun y => integral_linkWeight_right G β y) hf

lemma linkWeight_swap (β : ℝ) (x y : G.El) : linkWeight G β (y⁻¹ * x) = linkWeight G β (x⁻¹ * y) := by
  rw [← linkWeight_inv G β (x⁻¹ * y), mul_inv_rev, inv_inv]

/-- **The step is symmetric.** -/
theorem linkStep_symm (β : ℝ) {f g : G.El → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ x, g x * linkStep G β f x ∂G.probHaar = ∫ y, linkStep G β g y * f y ∂G.probHaar := by
  have hc1 : Continuous fun p : G.El × G.El => g p.1 := hg.comp continuous_fst
  have hc2 : Continuous fun p : G.El × G.El => f p.2 := hf.comp continuous_snd
  have hc : Continuous fun p : G.El × G.El => g p.1 * (linkWeight G β (p.1⁻¹ * p.2) * f p.2) :=
    hc1.mul ((continuous_pair G β).mul hc2)
  have hi := integrable_two G hc
  have e1 : (fun x => g x * linkStep G β f x) =
      fun x => ∫ y, g x * (linkWeight G β (x⁻¹ * y) * f y) ∂G.probHaar := by
    funext x
    exact (integral_const_mul _ _).symm
  have e2 : (fun y => linkStep G β g y * f y) =
      fun y => ∫ x, g x * (linkWeight G β (x⁻¹ * y) * f y) ∂G.probHaar := by
    funext y
    unfold linkStep
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show linkWeight G β (y⁻¹ * x) * g x * f y = g x * (linkWeight G β (x⁻¹ * y) * f y)
    rw [linkWeight_swap]
    ring
  rw [e1, e2]
  exact integral_integral_swap hi

/-- **Doeblin on one link.** For `β ≥ 0` and a continuous function of mean zero, the one-link kinetic step has
square norm at most `(linkZ − e^{−2β})²` times that of the function: the kernel has the floor `e^{−2β}`, and on
functions of mean zero only the part above the floor acts. -/
theorem linkStep_sq_le {β : ℝ} (hβ : 0 ≤ β) {f : G.El → ℝ} (hf : Continuous f)
    (h0 : ∫ y, f y ∂G.probHaar = 0) :
    ∫ x, linkStep G β f x ^ 2 ∂G.probHaar ≤
      (linkZ G β - Real.exp (-(2 * β))) ^ 2 * ∫ y, f y ^ 2 ∂G.probHaar := by
  -- on mean-zero functions only the part of the kernel above its floor acts
  have hstep : ∀ x, linkStep G β f x =
      ∫ y, (linkWeight G β (x⁻¹ * y) - Real.exp (-(2 * β))) * f y ∂G.probHaar := by
    intro x
    have i1 : Integrable (fun y => linkWeight G β (x⁻¹ * y) * f y) G.probHaar :=
      integrable_of_continuous G ((continuous_left G β x).mul hf)
    have i2 : Integrable (fun y => Real.exp (-(2 * β)) * f y) G.probHaar :=
      (integrable_of_continuous G hf).const_mul (Real.exp (-(2 * β)))
    have e : (fun y => (linkWeight G β (x⁻¹ * y) - Real.exp (-(2 * β))) * f y) =
        fun y => linkWeight G β (x⁻¹ * y) * f y - Real.exp (-(2 * β)) * f y := by
      funext y
      ring
    rw [e, integral_sub i1 i2, integral_const_mul, h0, mul_zero, sub_zero]
    rfl
  have hA1 : ∀ x : G.El, ∫ y, (linkWeight G β (x⁻¹ * y) - Real.exp (-(2 * β))) ∂G.probHaar =
      linkZ G β - Real.exp (-(2 * β)) := by
    intro x
    rw [integral_sub (integrable_of_continuous G (continuous_left G β x)) (integrable_const _),
      integral_linkWeight_left, integral_const]
    simp
  have hA2 : ∀ y : G.El, ∫ x, (linkWeight G β (x⁻¹ * y) - Real.exp (-(2 * β))) ∂G.probHaar =
      linkZ G β - Real.exp (-(2 * β)) := by
    intro y
    rw [integral_sub (integrable_of_continuous G (continuous_right G β y)) (integrable_const _),
      integral_linkWeight_right, integral_const]
    simp
  have hFa : Continuous fun p : G.El × G.El => linkWeight G β (p.1⁻¹ * p.2) - Real.exp (-(2 * β)) :=
    (continuous_pair G β).sub continuous_const
  have key := kernel_sq_le G (m := fun p => linkWeight G β (p.1⁻¹ * p.2) - Real.exp (-(2 * β))) hFa
    (fun p => sub_nonneg.mpr (exp_le_linkWeight G hβ _)) hA1 hA2 hf
  simp_rw [hstep]
  exact key

/-- **The one-link contraction relative to the vacuum.** With `ℓ = 1 − e^{−2β}/linkZ`, the step contracts mean-zero
functions by `linkZ · ℓ` in norm, and `0 ≤ ℓ < 1`. -/
theorem linkStep_contraction {β : ℝ} (hβ : 0 ≤ β) {f : G.El → ℝ} (hf : Continuous f)
    (h0 : ∫ y, f y ∂G.probHaar = 0) :
    ∫ x, linkStep G β f x ^ 2 ∂G.probHaar ≤
        (linkZ G β * (1 - Real.exp (-(2 * β)) / linkZ G β)) ^ 2 * ∫ y, f y ^ 2 ∂G.probHaar
      ∧ 0 ≤ 1 - Real.exp (-(2 * β)) / linkZ G β ∧ 1 - Real.exp (-(2 * β)) / linkZ G β < 1 := by
  have hZ := linkZ_pos G hβ
  have hle := exp_le_linkZ G hβ
  have e : linkZ G β * (1 - Real.exp (-(2 * β)) / linkZ G β) = linkZ G β - Real.exp (-(2 * β)) := by
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [e]
    exact linkStep_sq_le G hβ hf h0
  · rw [sub_nonneg, div_le_one hZ]
    exact hle
  · have : 0 < Real.exp (-(2 * β)) / linkZ G β := div_pos (Real.exp_pos _) hZ
    linarith

end YangMills.KineticDoeblin
