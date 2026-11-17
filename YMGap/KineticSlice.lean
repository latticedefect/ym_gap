import Mathlib
import YMGap.LetterFlip
import YMGap.SliceTensor
import YMGap.SliceGaussLaw

/-!
# The kinetic contraction, proved (2026-11-16)

The third step towards the letter bound on the submission's kernel: `LetterFlip.KineticContraction` holds with the
Doeblin constant `1 − e^{−2β}/linkZ β`, at every `β ≥ 0` and in every volume.

The kinetic kernel is `kin(X, Y) = ∫ du ∏_links w(connect X Y u)`. A temporal link is a gauge transformation of the
earlier slice (`PlaquetteLetter.linkWeight_connect`), so for each temporal gauge field `u` the integral over `Y` is
the product of the one-link steps over all the links of the slice, evaluated at the gauge-transformed slice. A gauge
transformation preserves the measure on slices (`SliceGaussLaw.measurePreserving_repaint`), so by Cauchy–Schwarz
the form of `kin` on a function `h` is at most `‖h‖` times the norm of the product of the steps on `h`, and that is
bounded by `YMGap/SliceTensor.lean`.

## What is here

* `kinR`, `kin_eq_ofReal`: the kinetic kernel is real.
* `linkWeight_mul_inv`, `exp_transition_repaint`: the kinetic weight is the product of the one-link weights at the
  gauge-transformed earlier slice.
* `integral_kinR_mul`: `∫ kin(X, Y) h(Y) dY = ∫ du (P h)(repaint X u⁻¹)`, with `P` the product of the steps.
* **`kineticContraction`**: `KineticContraction G a β (1 − e^{−2β}/linkZ β)` for `β ≥ 0`.
* **`heat_form_le`**: the letter bound for the submission's kernel `heat`, with no hypothesis left: for continuous
  `f` whose dressed function `e^{−βV/2} f` has mean zero,
  `Re ∬ f heat f ≤ linkZ^{#links} (1 − e^{−2β}/linkZ) ∫ (e^{−βV/2} f)²`.

## What is not here

A mass gap. The bound is on the second eigenvalue of the full step in units of the kinetic vacuum `linkZ^{#links}`;
the first eigenvalue of the full step is not bounded below here, so the ratio is not controlled. The constant is the
Doeblin one, which tends to 1 as `β → ∞`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.KineticSlice

open MeasureTheory YM YM.Lattice YM.Slice Function
open YangMills.LatticeLetter YangMills.PlaquetteLetter YangMills.LetterFlip YangMills.SliceTensor
open YangMills.SliceGaussLaw

variable (G : Gauge) {n : Side} (a : Axis)

/-- The kinetic kernel as a real number. -/
def kinR (β : ℝ) (X Y : Leaf G a n) : ℝ := ∫ u, Real.exp (-β * transition a X Y u) ∂(threads n G a)

lemma kin_eq_ofReal (β : ℝ) (X Y : Leaf G a n) : kin G a β X Y = ((kinR G a β X Y : ℝ) : ℂ) := by
  unfold kin kinR
  exact integral_ofReal

/-- The one-link weight of `g y⁻¹` is that of `g⁻¹ y`. -/
lemma linkWeight_mul_inv (β : ℝ) (g y : G.El) : linkWeight G β (g * y⁻¹) = linkWeight G β (g⁻¹ * y) := by
  rw [← linkWeight_inv G β (g * y⁻¹), ← linkWeight_conj G β g (g⁻¹ * y)]
  congr 1
  group

/-- **The kinetic weight is the product of the one-link weights at the gauge-transformed earlier slice.** -/
lemma exp_transition_repaint (β : ℝ) (X Y : Leaf G a n) (u : Thread G a n) :
    Real.exp (-β * transition a X Y u) = ∏ p, linkWeight G β ((repaint a X u⁻¹ p)⁻¹ * Y p) := by
  rw [exp_transition]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [linkWeight_connect, linkWeight_mul_inv]

lemma continuous_transition :
    Continuous fun p : (Leaf G a n × Leaf G a n) × Thread G a n => transition a p.1.1 p.1.2 p.2 := by
  unfold transition connect
  fun_prop

lemma continuous_repaint_inv :
    Continuous fun p : Leaf G a n × Thread G a n => repaint a p.1 p.2⁻¹ :=
  Continuous.comp (g := fun q : Leaf G a n × Thread G a n => repaint a q.1 q.2)
    (f := fun p : Leaf G a n × Thread G a n => (p.1, p.2⁻¹)) (repaint_cont a) (by fun_prop)

/-- **The kinetic kernel applied to a function is the gauge average of the product of the one-link steps.** -/
theorem integral_kinR_mul (β : ℝ) (h : Fn G (Tile a n)) (X : Leaf G a n) :
    ∫ Y, kinR G a β X Y * h Y ∂(trans n G a) =
      ∫ u, prodOp G β h (repaint a X u⁻¹) ∂(threads n G a) := by
  have hc : Continuous fun p : Leaf G a n × Thread G a n =>
      Real.exp (-β * transition a X p.1 p.2) * h p.1 := by
    have h1 : Continuous fun p : Leaf G a n × Thread G a n => transition a X p.1 p.2 :=
      Continuous.comp (g := fun q : (Leaf G a n × Leaf G a n) × Thread G a n =>
          transition a q.1.1 q.1.2 q.2)
        (f := fun p : Leaf G a n × Thread G a n => ((X, p.1), p.2)) (continuous_transition G a)
        (by fun_prop)
    exact (Real.continuous_exp.comp (continuous_const.mul h1)).mul
      ((Fn.continuous G h).comp continuous_fst)
  have hi : Integrable (Function.uncurry fun (Y : Leaf G a n) (u : Thread G a n) =>
      Real.exp (-β * transition a X Y u) * h Y) ((trans n G a).prod (threads n G a)) :=
    integrable_compact _ hc
  have e1 : ∫ Y, kinR G a β X Y * h Y ∂(trans n G a) =
      ∫ Y, ∫ u, Real.exp (-β * transition a X Y u) * h Y ∂(threads n G a) ∂(trans n G a) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun Y => ?_)
    show kinR G a β X Y * h Y = ∫ u, Real.exp (-β * transition a X Y u) * h Y ∂(threads n G a)
    rw [integral_mul_const]
    rfl
  rw [e1, integral_integral_swap hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  show ∫ Y, Real.exp (-β * transition a X Y u) * h Y ∂(trans n G a) =
    prodOp G β h (repaint a X u⁻¹)
  rw [prodOp_apply]
  simp_rw [exp_transition_repaint]
  rfl

/-- **The kinetic contraction, with the Doeblin constant.** For `β ≥ 0` and in every volume, the form of the kinetic
kernel on continuous functions of mean zero is at most `1 − e^{−2β}/linkZ β` times the vacuum's weight times the
square norm. -/
theorem kineticContraction {β : ℝ} (hβ : 0 ≤ β) :
    KineticContraction G (n := n) a β (1 - Real.exp (-(2 * β)) / linkZ G β) := by
  intro h hh h0
  -- the function as an element of the `L²` space of the slice
  set hF : Fn G (Tile a n) := Fn.mk G h hh with hFdef
  set P : Fn G (Tile a n) := prodOp G β hF with hPdef
  have hP : ‖P‖ ≤ linkZ G β ^ Fintype.card (Tile a n) * (1 - Real.exp (-(2 * β)) / linkZ G β) * ‖hF‖ :=
    norm_prodOp_le G hβ hF h0
  -- the form is real
  have e : ∀ X Y : Leaf G a n, (h X : ℂ) * kin G a β X Y * (h Y : ℂ) =
      ((h X * (kinR G a β X Y * h Y) : ℝ) : ℂ) := by
    intro X Y
    rw [kin_eq_ofReal]
    push_cast
    ring
  have eform : (∫ X, ∫ Y, (h X : ℂ) * kin G a β X Y * (h Y : ℂ) ∂(trans n G a) ∂(trans n G a)).re =
      ∫ X, ∫ Y, h X * (kinR G a β X Y * h Y) ∂(trans n G a) ∂(trans n G a) := by
    have e3 : ∀ X : Leaf G a n, ∫ Y, (h X : ℂ) * kin G a β X Y * (h Y : ℂ) ∂(trans n G a) =
        ((∫ Y, h X * (kinR G a β X Y * h Y) ∂(trans n G a) : ℝ) : ℂ) := by
      intro X
      simp_rw [e]
      exact integral_ofReal
    simp_rw [e3]
    have e4 : ∫ X, ((∫ Y, h X * (kinR G a β X Y * h Y) ∂(trans n G a) : ℝ) : ℂ) ∂(trans n G a) =
        ((∫ X, ∫ Y, h X * (kinR G a β X Y * h Y) ∂(trans n G a) ∂(trans n G a) : ℝ) : ℂ) :=
      integral_ofReal
    rw [e4]
    exact Complex.ofReal_re _
  -- the form as an integral over the temporal gauge field
  have hcF : Continuous fun p : Leaf G a n × Thread G a n => h p.1 * P (repaint a p.1 p.2⁻¹) :=
    (hh.comp continuous_fst).mul ((Fn.continuous G P).comp (continuous_repaint_inv G a))
  have hiF : Integrable (Function.uncurry fun (X : Leaf G a n) (u : Thread G a n) =>
      h X * P (repaint a X u⁻¹)) ((trans n G a).prod (threads n G a)) :=
    integrable_compact _ hcF
  have e2 : ∫ X, ∫ Y, h X * (kinR G a β X Y * h Y) ∂(trans n G a) ∂(trans n G a) =
      ∫ u, ∫ X, h X * P (repaint a X u⁻¹) ∂(trans n G a) ∂(threads n G a) := by
    rw [← integral_integral_swap hiF]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
    show ∫ Y, h X * (kinR G a β X Y * h Y) ∂(trans n G a) =
      ∫ u, h X * P (repaint a X u⁻¹) ∂(threads n G a)
    rw [integral_const_mul, integral_const_mul]
    congr 1
    exact integral_kinR_mul G a β hF X
  -- Cauchy–Schwarz for each temporal gauge field, and gauge invariance of the measure
  have hpt : ∀ u : Thread G a n, ∫ X, h X * P (repaint a X u⁻¹) ∂(trans n G a) ≤ ‖hF‖ * ‖P‖ := by
    intro u
    have hcr : Continuous fun X : Leaf G a n => P (repaint a X u⁻¹) :=
      (Fn.continuous G P).comp (Continuous.comp
        (g := fun q : Leaf G a n × Thread G a n => repaint a q.1 q.2)
        (f := fun X : Leaf G a n => (X, u⁻¹)) (repaint_cont a) (by fun_prop))
    set r : Fn G (Tile a n) := Fn.mk G (fun X => P (repaint a X u⁻¹)) hcr with hrdef
    have h1 : ∫ X, h X * P (repaint a X u⁻¹) ∂(trans n G a) = inner ℝ hF r := rfl
    have h2 : ‖r‖ = ‖P‖ := by
      have hsq : ‖r‖ ^ 2 = ‖P‖ ^ 2 := by
        rw [norm_sq_eq, norm_sq_eq]
        have mp := measurePreserving_repaint (G := G) a u⁻¹
        have hP2 : Continuous fun X : Leaf G a n => P X ^ 2 := (Fn.continuous G P).pow 2
        calc ∫ X, r X ^ 2 ∂(law G (Tile a n))
            = ∫ X, (fun Z => P Z ^ 2) (repaint a X u⁻¹) ∂(trans n G a) := rfl
          _ = ∫ Z, P Z ^ 2 ∂(Measure.map (fun X : Leaf G a n => repaint a X u⁻¹) (trans n G a)) :=
              (integral_map mp.aemeasurable (by rw [mp.map_eq]; exact hP2.aestronglyMeasurable)).symm
          _ = ∫ Z, P Z ^ 2 ∂(law G (Tile a n)) := by rw [mp.map_eq]; rfl
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    rw [h1, ← h2]
    exact real_inner_le_norm hF r
  have hnorm : ‖hF‖ ^ 2 = ∫ X, h X ^ 2 ∂(trans n G a) := norm_sq_eq G hF
  rw [eform, e2]
  have hmono : ∫ u, ∫ X, h X * P (repaint a X u⁻¹) ∂(trans n G a) ∂(threads n G a) ≤
      ∫ _u : Thread G a n, ‖hF‖ * ‖P‖ ∂(threads n G a) :=
    integral_mono hiF.integral_prod_right (integrable_const _) hpt
  rw [integral_const] at hmono
  simp only [probReal_univ, one_smul] at hmono
  have hfin : ‖hF‖ * ‖P‖ ≤ ‖hF‖ *
      (linkZ G β ^ Fintype.card (Tile a n) * (1 - Real.exp (-(2 * β)) / linkZ G β) * ‖hF‖) :=
    mul_le_mul_of_nonneg_left hP (norm_nonneg _)
  rw [← hnorm]
  nlinarith [hmono, hfin]

/-- **The letter bound for the submission's kernel, with no hypothesis left.** For `β ≥ 0`, in every volume, and for
every continuous `f` whose dressed function `e^{−βV/2} f` has mean zero, the form of the transfer kernel `heat` on `f`
is at most `1 − e^{−2β}/linkZ β` times the kinetic vacuum's weight times the square norm of the dressed function. -/
theorem heat_form_le {β : ℝ} (hβ : 0 ≤ β) (f : Leaf G a n → ℝ) (hf : Continuous f)
    (h0 : ∫ X, evenPart a β X * f X ∂(trans n G a) = 0) :
    (∫ X, ∫ Y, (f X : ℂ) * heat a β X Y * (f Y : ℂ) ∂(trans n G a) ∂(trans n G a)).re ≤
      linkZ G β ^ Fintype.card (Tile a n) * (1 - Real.exp (-(2 * β)) / linkZ G β) *
        ∫ X, (evenPart a β X * f X) ^ 2 ∂(trans n G a) :=
  heat_form_le_of_kineticContraction G a (kineticContraction G a hβ) f hf h0

end YangMills.KineticSlice
