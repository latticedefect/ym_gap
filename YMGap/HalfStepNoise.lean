import YMGap.HalfStep
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# The noise kernel around the half-step (2026-11-16)

Tom: "All, 1a first" (item 2c of the list of 2026-11-16).

The submission's block step (`YM/RG/Block.lean`) is an exact probability kernel: a prediction of the coarse links
from the fine field, and noise around it, `noise β Q V = ∏_b Z⁻¹ e^{−β·c·price(V_b Q_b⁻¹)}`, a density against the
Haar product on the coarse links (`StepData.noise`, `noise_mass`, `IsKernel`). This file builds the same kind of
kernel with the half-step of `YMGap/HalfStep.lean` as the prediction, for any group with a right-invariant
probability measure and any weight.

## What is here

* `noiseZ μ w = ∫ w dμ`; `noise μ w Q V = ∏_b Z⁻¹ w(V_b Q_b⁻¹)` over a finite set `E` of coarse links.
  `noise_nonneg`; **`integral_noise`**: its integral against the product of `μ` over `E` is `1`, for every
  prediction (right invariance); **`noise_conj`**: for a class function `w` it is unchanged when the prediction and
  the coarse field are transformed by the same `a_b (·) c_b⁻¹` on every link; `measurable_noise`.
* `measurable_transport`: the transport along a path is a measurable function of the fine field (the product
  σ-algebra on `Q4 → Fin 4 → G`).
* **The half-step kernel.** For coarse links `E` with representatives `rep : E → Q4 × Fin 4`:
  `prediction rep M U b`, the half-step's coarse link; `halfStepDensity μ w rep M U V = noise (prediction U) V`.
  **`halfStepDensity_total`**: a probability density in `V` for every fine field `U`; `halfStepDensity_nonneg`;
  `measurable_halfStepDensity` (jointly in `U` and `V`); **`halfStepDensity_gauge`**: a gauge transformation `g` of
  the fine field and the transformation of the coarse links by `g` at the coarse sites `lin M y` leave the density
  unchanged. Those are the properties of the submission's `IsKernel` (without its uniform bound, which needs a
  bounded weight).

With `w = e^{−β·c·price}` on the submission's gauge group this is their noise with the half-step's prediction in
place of their framed straight transport.

## What is not here

* Frames. The submission averages its prediction over frame choices (`likelihood`); the half-step's prediction is a
  transport and needs none for gauge covariance (`halfStep_gauge`).
* That the coarse law is the Haar product when the fine law is: `YMGap/HalfStepHaar.lean`.
* Any comparison with the submission's kernel beyond `straight_not_determined_two` (`HalfStep.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.HalfBlock

open MeasureTheory

section noise

variable {G : Type*} [Group G] [MeasurableSpace G]
variable (μ : Measure G) (w : G → ℝ)

/-- The normalisation of the noise, `∫ w dμ`. -/
def noiseZ : ℝ := ∫ v, w v ∂μ

/-- **The noise around a prediction** `Q` on a finite set `E` of coarse links: `∏_b Z⁻¹ w(V_b Q_b⁻¹)`. -/
def noise {E : Type*} [Fintype E] (Q V : E → G) : ℝ := ∏ b, (noiseZ μ w)⁻¹ * w (V b * (Q b)⁻¹)

variable {E : Type*} [Fintype E]

theorem noise_nonneg (hw : ∀ g, 0 ≤ w g) (Q V : E → G) : 0 ≤ noise μ w Q V :=
  Finset.prod_nonneg fun _ _ => mul_nonneg (inv_nonneg.mpr (integral_nonneg hw)) (hw _)

/-- **The noise is a probability density** against the product of `μ` over the coarse links, for every
prediction. -/
theorem integral_noise [MeasurableMul G] [IsProbabilityMeasure μ] [μ.IsMulRightInvariant] (hZ : noiseZ μ w ≠ 0) (Q : E → G) :
    ∫ V, noise μ w Q V ∂(Measure.pi fun _ : E => μ) = 1 := by
  have he : ∀ q : G, ∫ u, (noiseZ μ w)⁻¹ * w (u * q⁻¹) ∂μ = 1 := fun q => by
    rw [integral_const_mul, integral_mul_right_eq_self w q⁻¹, ← noiseZ, inv_mul_cancel₀ hZ]
  unfold noise
  rw [integral_fintype_prod_eq_prod (fun b u => (noiseZ μ w)⁻¹ * w (u * (Q b)⁻¹))]
  simp [he]

/-- **For a class function, the noise is unchanged by the same transformation of prediction and field.** -/
theorem noise_conj (hw : ∀ a g : G, w (a * g * a⁻¹) = w g) (Q V a c : E → G) :
    noise μ w (fun b => a b * Q b * (c b)⁻¹) (fun b => a b * V b * (c b)⁻¹) = noise μ w Q V := by
  unfold noise
  refine Finset.prod_congr rfl fun b _ => ?_
  congr 1
  rw [show a b * V b * (c b)⁻¹ * (a b * Q b * (c b)⁻¹)⁻¹ = a b * (V b * (Q b)⁻¹) * (a b)⁻¹ by group, hw]

theorem measurable_noise [MeasurableMul₂ G] [MeasurableInv G] (hwm : Measurable w) :
    Measurable fun p : (E → G) × (E → G) => noise μ w p.1 p.2 := by
  unfold noise
  refine Finset.measurable_prod _ fun b _ => ?_
  exact measurable_const.mul
    (hwm.comp (((measurable_pi_apply b).comp measurable_snd).mul ((measurable_pi_apply b).comp measurable_fst).inv))

end noise

/-! ### The transport is measurable -/

section meas

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] in
lemma measurable_link (x : Q4) (ν : Fin 4) : Measurable fun U : Config G => U x ν :=
  (measurable_pi_apply ν).comp (measurable_pi_apply x)

omit [MeasurableMul₂ G] in
lemma measurable_stepVar (x : Q4) (s : Step) : Measurable fun U : Config G => stepVar U x s := by
  obtain ⟨ν, b⟩ := s
  cases b
  · simp only [stepVar, Bool.false_eq_true, if_false]
    exact (measurable_link _ _).inv
  · simp only [stepVar, if_true]
    exact measurable_link _ _

/-- **The transport along a path is a measurable function of the fine field.** -/
lemma measurable_transport (x : Q4) (p : List Step) : Measurable fun U : Config G => transport U x p := by
  induction p generalizing x with
  | nil => exact measurable_const
  | cons s p ih => exact (measurable_stepVar x s).mul (ih _)

lemma measurable_halfStep (M : Fin 4 → Q4) (y : Q4) (ν : Fin 4) :
    Measurable fun U : Config G => halfStep M U y ν :=
  measurable_transport _ _

end meas

/-! ### The half-step kernel -/

section kernel

variable {G : Type*} [Group G] [MeasurableSpace G]
variable (μ : Measure G) (w : G → ℝ)
variable {E : Type*} [Fintype E] (rep : E → Q4 × Fin 4)

/-- **The half-step's prediction** for the coarse links `E`. -/
def prediction (M : Fin 4 → Q4) (U : Config G) : E → G := fun b => halfStep M U (rep b).1 (rep b).2

/-- **The half-step kernel**: the noise around the half-step's prediction, a density against the Haar product on
the coarse links. -/
def halfStepDensity (M : Fin 4 → Q4) (U : Config G) (V : E → G) : ℝ := noise μ w (prediction rep M U) V

theorem halfStepDensity_nonneg (hw : ∀ g, 0 ≤ w g) (M : Fin 4 → Q4) (U : Config G) (V : E → G) :
    0 ≤ halfStepDensity μ w rep M U V :=
  noise_nonneg μ w hw _ _

/-- **For every fine field, the half-step kernel is a probability density on the coarse links.** -/
theorem halfStepDensity_total [MeasurableMul G] [IsProbabilityMeasure μ] [μ.IsMulRightInvariant] (hZ : noiseZ μ w ≠ 0)
    (M : Fin 4 → Q4) (U : Config G) :
    ∫ V, halfStepDensity μ w rep M U V ∂(Measure.pi fun _ : E => μ) = 1 :=
  integral_noise μ w hZ _

theorem measurable_halfStepDensity [MeasurableMul₂ G] [MeasurableInv G] (hwm : Measurable w)
    (M : Fin 4 → Q4) : Measurable fun p : Config G × (E → G) => halfStepDensity μ w rep M p.1 p.2 := by
  have hpred : Measurable fun U : Config G => prediction rep M U :=
    measurable_pi_lambda _ fun b => measurable_halfStep M (rep b).1 (rep b).2
  exact (measurable_noise μ w hwm).comp ((hpred.comp measurable_fst).prodMk measurable_snd)

/-- The gauge transformation of the coarse links `E` by `g` at the coarse sites `lin M y`. -/
def coarseGauge (M : Fin 4 → Q4) (g : Q4 → G) (V : E → G) : E → G :=
  fun b => g (lin M (rep b).1) * V b * (g (lin M ((rep b).1 + e (rep b).2)))⁻¹

/-- **The half-step kernel is gauge covariant**: transforming the fine field by `g` and the coarse links by `g` at
the coarse sites leaves the density unchanged. -/
theorem halfStepDensity_gauge (hw : ∀ a g : G, w (a * g * a⁻¹) = w g) (M : Fin 4 → Q4) (g : Q4 → G)
    (U : Config G) (V : E → G) :
    halfStepDensity μ w rep M (gauge g U) (coarseGauge rep M g V) = halfStepDensity μ w rep M U V := by
  unfold halfStepDensity prediction coarseGauge
  rw [halfStep_gauge]
  exact noise_conj μ w hw _ _ (fun b => g (lin M (rep b).1)) (fun b => g (lin M ((rep b).1 + e (rep b).2)))

end kernel

end YangMills.HalfBlock
