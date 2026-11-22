import YMGap.StiffnessIteration
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The cell stiffness is minus the second derivative of the log partition function (scratch, 2026-11-21)

S1 of redoing their renormalisation group on pinned, twisted cells. It joins the two units of stiffness in the
record: the infinitesimal `StiffnessIteration.cellStiff` (what `StiffAt` bounds) and the finite second difference
`PinnedStiffness.stiffness = 2 log Z(1) − log Z(τ) − log Z(τ⁻¹)`.

## What is proved

* **Abstract** (section 1, Mathlib only): for a finite nonzero measure `μ` and an energy `S0` in one parameter with
  derivatives `S1`, `S2`, all bounded and measurable (`C2Family`), the partition function `Z(t) = ∫ e^{−S0(t)} dμ`
  is twice differentiable under the integral (`hasDerivAt_pZ`, `hasDerivAt_pZ1`, by
  `hasDerivAt_integral_of_dominated_loc_of_deriv_le`), and **`C2Family.neg_deriv2_logZ`**:
  `−(log Z)''(t) = E[S2] − (E[S1²] − E[S1]²)` under the Gibbs law `e^{−S0(t)}/Z(t)`; with a coupling,
  **`C2Family.neg_deriv2_logZ_beta`**: `−(log Z)'' = β E[E2] − β² (E[E1²] − E[E1]²)` for `S = β E`.
* **Second differences** (section 2): `second_diff_tendsto` (L'Hôpital once), and
  `C2Family.tendsto_second_diff_beta`: `(2 log Z(0) − log Z(h) − log Z(−h))/h² → −(log Z)''(0)`.
* **The cell** (section 3), for `C` in the Lie algebra, with `Z(t)` the partition function of the corner twist
  `exp(t u C)` (`CommutatorBound.axE`, the energy whose first and second derivatives at `0` are `MixedWard.Lg`,
  `MixedWard.Bg`): **`cellStiff_eq_neg_deriv2`**, `cellStiff C β ν u u = −(log Z)''(0)`, for every finite nonzero
  `ν`; `cellStiff_eq_neg_deriv2_twist`, the same with the twisted energy `cornerEnergy (axisCorners C (u p) t)`
  written out. With the speeds at the base corner (`baseSp w`, as `unitTwist` is), `Z(t)` is
  `PinnedStiffness.cellZ` of the twist `τ_t = exp(t w C)` (`integral_baseSp`), **`stiffness_base`**:
  `stiffness(τ_h) = 2 log Z(0) − log Z(h) − log Z(−h)`, and **`tendsto_stiffness_base`**:
  `stiffness(τ_h)/h² → cellStiff` as `h → 0`. For the pinned cell of `StiffAt`: `cellStiff_cell_eq_neg_deriv2`,
  `tendsto_stiffness_cell`, and `stiffAt_iff_neg_deriv2` (`StiffAt` is a bound on `−(log cellZ)''(0)`).

## What is not here

* The off-diagonal `cellStiff C β ν u v` (a mixed second derivative in two parameters); only `u = v`, which is what
  `StiffAt` uses.
* Nothing about the iteration (`StiffIterationAt`) or the decorrelation: this is the bookkeeping of units only.
-/

namespace YangMills

namespace CellStiffDeriv

open MeasureTheory Filter Topology

noncomputable section

/-! ### 1. The abstract statement: a measure, and an energy that is `C²` in one parameter -/

section abstract

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **An energy `S0` in one parameter with its first two derivatives `S1`, `S2`**, all three bounded by `B` and
measurable at every value of the parameter. -/
structure C2Family (S0 S1 S2 : ℝ → Ω → ℝ) (B : ℝ) : Prop where
  d0 : ∀ x t, HasDerivAt (fun s => S0 s x) (S1 t x) t
  d1 : ∀ x t, HasDerivAt (fun s => S1 s x) (S2 t x) t
  b0 : ∀ t x, |S0 t x| ≤ B
  b1 : ∀ t x, |S1 t x| ≤ B
  b2 : ∀ t x, |S2 t x| ≤ B
  m0 : ∀ t, Measurable (S0 t)
  m1 : ∀ t, Measurable (S1 t)
  m2 : ∀ t, Measurable (S2 t)

variable (μ : Measure Ω)

/-- The partition function `Z(t) = ∫ e^{−S(t)}`. -/
def pZ (S0 : ℝ → Ω → ℝ) (t : ℝ) : ℝ := ∫ x, Real.exp (-S0 t x) ∂μ

/-- Its first derivative, `∫ −S' e^{−S}`. -/
def pZ1 (S0 S1 : ℝ → Ω → ℝ) (t : ℝ) : ℝ := ∫ x, -S1 t x * Real.exp (-S0 t x) ∂μ

/-- Its second derivative, `∫ (−S'' + S'²) e^{−S}`. -/
def pZ2 (S0 S1 S2 : ℝ → Ω → ℝ) (t : ℝ) : ℝ :=
  ∫ x, (-S2 t x + S1 t x * S1 t x) * Real.exp (-S0 t x) ∂μ

/-- The mean under the Gibbs law `e^{−S(t)}/Z(t)`. -/
def gibbs (S0 : ℝ → Ω → ℝ) (t : ℝ) (f : Ω → ℝ) : ℝ :=
  (∫ x, f x * Real.exp (-S0 t x) ∂μ) / ∫ x, Real.exp (-S0 t x) ∂μ

/-- The mean under the Gibbs law `e^{−β E(t)}/Z(t)`, written as `StiffnessIteration.gibbsMean` writes it. -/
def gibbsAt (β : ℝ) (E0 : ℝ → Ω → ℝ) (t : ℝ) (f : Ω → ℝ) : ℝ :=
  (∫ x, f x * Real.exp (-β * E0 t x) ∂μ) / ∫ x, Real.exp (-β * E0 t x) ∂μ

variable {μ} {S0 S1 S2 : ℝ → Ω → ℝ} {B : ℝ}

lemma C2Family.exp_le (hS : C2Family S0 S1 S2 B) (t : ℝ) (x : Ω) :
    Real.exp (-S0 t x) ≤ Real.exp B :=
  Real.exp_le_exp.mpr ((neg_le_abs _).trans (hS.b0 t x))

lemma C2Family.hasDerivAt_w0 (hS : C2Family S0 S1 S2 B) (x : Ω) (t : ℝ) :
    HasDerivAt (fun s => Real.exp (-S0 s x)) (-S1 t x * Real.exp (-S0 t x)) t :=
  ((hS.d0 x t).neg.exp).congr_deriv (by simp only [Pi.neg_apply]; ring)

lemma C2Family.hasDerivAt_w1 (hS : C2Family S0 S1 S2 B) (x : Ω) (t : ℝ) :
    HasDerivAt (fun s => -S1 s x * Real.exp (-S0 s x))
      ((-S2 t x + S1 t x * S1 t x) * Real.exp (-S0 t x)) t :=
  ((hS.d1 x t).neg.mul (hS.hasDerivAt_w0 x t)).congr_deriv (by simp only [Pi.neg_apply]; ring)

lemma C2Family.meas_w0 (hS : C2Family S0 S1 S2 B) (t : ℝ) :
    Measurable fun x => Real.exp (-S0 t x) :=
  Real.measurable_exp.comp (hS.m0 t).neg

lemma C2Family.meas_w1 (hS : C2Family S0 S1 S2 B) (t : ℝ) :
    Measurable fun x => -S1 t x * Real.exp (-S0 t x) :=
  (hS.m1 t).neg.mul (hS.meas_w0 t)

lemma C2Family.meas_w2 (hS : C2Family S0 S1 S2 B) (t : ℝ) :
    Measurable fun x => (-S2 t x + S1 t x * S1 t x) * Real.exp (-S0 t x) :=
  ((hS.m2 t).neg.add ((hS.m1 t).mul (hS.m1 t))).mul (hS.meas_w0 t)

lemma C2Family.abs_w0 (hS : C2Family S0 S1 S2 B) (t : ℝ) (x : Ω) :
    ‖Real.exp (-S0 t x)‖ ≤ Real.exp B := by
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact hS.exp_le t x

lemma C2Family.abs_w1 (hS : C2Family S0 S1 S2 B) (t : ℝ) (x : Ω) :
    ‖-S1 t x * Real.exp (-S0 t x)‖ ≤ B * Real.exp B := by
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (hS.b1 t x) (hS.exp_le t x) (Real.exp_pos _).le ((abs_nonneg _).trans (hS.b1 t x))

lemma C2Family.abs_w2 (hS : C2Family S0 S1 S2 B) (t : ℝ) (x : Ω) :
    ‖(-S2 t x + S1 t x * S1 t x) * Real.exp (-S0 t x)‖ ≤ (B + B * B) * Real.exp B := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hB : 0 ≤ B := (abs_nonneg _).trans (hS.b1 t x)
  have h1 : |-S2 t x + S1 t x * S1 t x| ≤ B + B * B := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_neg]
      exact hS.b2 t x
    · rw [abs_mul]
      exact mul_le_mul (hS.b1 t x) (hS.b1 t x) (abs_nonneg _) hB
  exact mul_le_mul h1 (hS.exp_le t x) (Real.exp_pos _).le (by positivity)

/-- The energy scaled by a coupling is again such a family. -/
lemma C2Family.const_mul (hS : C2Family S0 S1 S2 B) (β : ℝ) :
    C2Family (fun t x => β * S0 t x) (fun t x => β * S1 t x) (fun t x => β * S2 t x) (|β| * B) where
  d0 := fun x t => (hS.d0 x t).const_mul β
  d1 := fun x t => (hS.d1 x t).const_mul β
  b0 := fun t x => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hS.b0 t x) (abs_nonneg β)
  b1 := fun t x => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hS.b1 t x) (abs_nonneg β)
  b2 := fun t x => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hS.b2 t x) (abs_nonneg β)
  m0 := fun t => (hS.m0 t).const_mul β
  m1 := fun t => (hS.m1 t).const_mul β
  m2 := fun t => (hS.m2 t).const_mul β

lemma gibbs_const_mul {ν : Measure Ω} (S0 : ℝ → Ω → ℝ) (t c : ℝ) (f : Ω → ℝ) :
    gibbs ν S0 t (fun x => c * f x) = c * gibbs ν S0 t f := by
  show (∫ x, c * f x * Real.exp (-S0 t x) ∂ν) / (∫ x, Real.exp (-S0 t x) ∂ν)
    = c * ((∫ x, f x * Real.exp (-S0 t x) ∂ν) / ∫ x, Real.exp (-S0 t x) ∂ν)
  simp only [mul_assoc, integral_const_mul, mul_div_assoc]

variable [IsFiniteMeasure μ]

lemma C2Family.integrable_mul (hS : C2Family S0 S1 S2 B) (t : ℝ) {f : Ω → ℝ} (hf : Measurable f)
    {c : ℝ} (hc : ∀ x, |f x| ≤ c) : Integrable (fun x => f x * Real.exp (-S0 t x)) μ :=
  Integrable.of_bound (hf.mul (hS.meas_w0 t)).aestronglyMeasurable (c * Real.exp B)
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (hc x) (hS.exp_le t x) (Real.exp_pos _).le ((abs_nonneg _).trans (hc x)))

lemma C2Family.integrable_w0 (hS : C2Family S0 S1 S2 B) (t : ℝ) :
    Integrable (fun x => Real.exp (-S0 t x)) μ :=
  Integrable.of_bound (hS.meas_w0 t).aestronglyMeasurable _ (ae_of_all _ (hS.abs_w0 t))

lemma C2Family.integrable_w1 (hS : C2Family S0 S1 S2 B) (t : ℝ) :
    Integrable (fun x => -S1 t x * Real.exp (-S0 t x)) μ :=
  Integrable.of_bound (hS.meas_w1 t).aestronglyMeasurable _ (ae_of_all _ (hS.abs_w1 t))

/-- **The first derivative of the partition function**, under the integral. -/
theorem C2Family.hasDerivAt_pZ (hS : C2Family S0 S1 S2 B) (t : ℝ) :
    HasDerivAt (pZ μ S0) (pZ1 μ S0 S1 t) t :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := fun s x => Real.exp (-S0 s x))
    (F' := fun s x => -S1 s x * Real.exp (-S0 s x)) (x₀ := t) (s := Set.univ)
    (bound := fun _ => B * Real.exp B) Filter.univ_mem
    (Filter.Eventually.of_forall fun s => (hS.meas_w0 s).aestronglyMeasurable)
    (hS.integrable_w0 t) (hS.meas_w1 t).aestronglyMeasurable
    (ae_of_all _ fun x s _ => hS.abs_w1 s x) (integrable_const _)
    (ae_of_all _ fun x s _ => hS.hasDerivAt_w0 x s)).2

/-- **The second derivative of the partition function**, under the integral. -/
theorem C2Family.hasDerivAt_pZ1 (hS : C2Family S0 S1 S2 B) (t : ℝ) :
    HasDerivAt (pZ1 μ S0 S1) (pZ2 μ S0 S1 S2 t) t :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun s x => -S1 s x * Real.exp (-S0 s x))
    (F' := fun s x => (-S2 s x + S1 s x * S1 s x) * Real.exp (-S0 s x)) (x₀ := t) (s := Set.univ)
    (bound := fun _ => (B + B * B) * Real.exp B) Filter.univ_mem
    (Filter.Eventually.of_forall fun s => (hS.meas_w1 s).aestronglyMeasurable)
    (hS.integrable_w1 t) (hS.meas_w2 t).aestronglyMeasurable
    (ae_of_all _ fun x s _ => hS.abs_w2 s x) (integrable_const _)
    (ae_of_all _ fun x s _ => hS.hasDerivAt_w1 x s)).2

variable [NeZero μ]

lemma C2Family.pZ_pos (hS : C2Family S0 S1 S2 B) (t : ℝ) : 0 < pZ μ S0 t :=
  integral_exp_pos (hS.integrable_w0 t)

/-- The derivative of `log Z` is `Z'/Z`, at every value of the parameter. -/
theorem C2Family.deriv_logZ (hS : C2Family S0 S1 S2 B) :
    deriv (fun t => Real.log (pZ μ S0 t)) = fun t => pZ1 μ S0 S1 t / pZ μ S0 t :=
  funext fun t => ((hS.hasDerivAt_pZ t).log (hS.pZ_pos t).ne').deriv

/-- **The second derivative of `log Z`**: `(Z'' Z − Z'²)/Z²`. -/
theorem C2Family.hasDerivAt_deriv_logZ (hS : C2Family S0 S1 S2 B) (t : ℝ) :
    HasDerivAt (deriv fun t => Real.log (pZ μ S0 t))
      ((pZ2 μ S0 S1 S2 t * pZ μ S0 t - pZ1 μ S0 S1 t * pZ1 μ S0 S1 t) / pZ μ S0 t ^ 2) t := by
  rw [hS.deriv_logZ]
  exact (hS.hasDerivAt_pZ1 t).div (hS.hasDerivAt_pZ t) (hS.pZ_pos t).ne'

/-- **The abstract statement.** Minus the second derivative of `log ∫ e^{−S(t)} dμ` is the Gibbs mean of `S''`
minus the Gibbs variance of `S'`: `−(log Z)'' = E[S''] − (E[S'²] − E[S']²)`. -/
theorem C2Family.neg_deriv2_logZ (hS : C2Family S0 S1 S2 B) (t : ℝ) :
    -deriv (deriv fun s => Real.log (∫ x, Real.exp (-S0 s x) ∂μ)) t
      = gibbs μ S0 t (S2 t)
        - (gibbs μ S0 t (fun x => S1 t x * S1 t x) - gibbs μ S0 t (S1 t) * gibbs μ S0 t (S1 t)) := by
  have e : (fun s => Real.log (∫ x, Real.exp (-S0 s x) ∂μ)) = fun s => Real.log (pZ μ S0 s) := rfl
  rw [e, (hS.hasDerivAt_deriv_logZ t).deriv]
  have hZ := hS.pZ_pos (μ := μ) t
  have i2 := hS.integrable_mul (μ := μ) t (hS.m2 t) (hS.b2 t)
  have i11 := hS.integrable_mul (μ := μ) t (f := fun x => S1 t x * S1 t x) ((hS.m1 t).mul (hS.m1 t))
    (c := B * B) (fun x => by
    rw [abs_mul]
    exact mul_le_mul (hS.b1 t x) (hS.b1 t x) (abs_nonneg _) ((abs_nonneg _).trans (hS.b1 t x)))
  have h1 : pZ1 μ S0 S1 t = -∫ x, S1 t x * Real.exp (-S0 t x) ∂μ := by
    unfold pZ1
    simp only [neg_mul, integral_neg]
  have h2 : pZ2 μ S0 S1 S2 t = -(∫ x, S2 t x * Real.exp (-S0 t x) ∂μ)
      + ∫ x, (S1 t x * S1 t x) * Real.exp (-S0 t x) ∂μ := by
    have ef : (fun x => (-S2 t x + S1 t x * S1 t x) * Real.exp (-S0 t x))
        = fun x => -(S2 t x * Real.exp (-S0 t x)) + (S1 t x * S1 t x) * Real.exp (-S0 t x) := by
      funext x
      ring
    unfold pZ2
    rw [ef, integral_add (f := fun x => -(S2 t x * Real.exp (-S0 t x))) i2.neg i11, integral_neg]
  have hZe : ∫ x, Real.exp (-S0 t x) ∂μ = pZ μ S0 t := rfl
  unfold gibbs
  rw [h1, h2, hZe]
  generalize pZ μ S0 t = Z at hZ ⊢
  field_simp
  ring

/-- **The same with a coupling**: for `S = β E`,
`−(log Z)'' = β E[E''] − β² (E[E'²] − E[E']²)`, the shape of `StiffnessIteration.cellStiff`. -/
theorem C2Family.neg_deriv2_logZ_beta (hS : C2Family S0 S1 S2 B) (β t : ℝ) :
    -deriv (deriv fun s => Real.log (∫ x, Real.exp (-β * S0 s x) ∂μ)) t
      = β * gibbsAt μ β S0 t (S2 t)
        - β ^ 2 * (gibbsAt μ β S0 t (fun x => S1 t x * S1 t x)
          - gibbsAt μ β S0 t (S1 t) * gibbsAt μ β S0 t (S1 t)) := by
  have h := (hS.const_mul β).neg_deriv2_logZ (μ := μ) t
  have hg : ∀ f, gibbsAt μ β S0 t f = gibbs μ (fun t x => β * S0 t x) t f := fun f => by
    simp only [gibbsAt, gibbs, neg_mul]
  have h11 : gibbs μ (fun t x => β * S0 t x) t (fun x => β * S1 t x * (β * S1 t x))
      = β ^ 2 * gibbs μ (fun t x => β * S0 t x) t (fun x => S1 t x * S1 t x) := by
    rw [← gibbs_const_mul]
    congr 1
    funext x
    ring
  simp only [neg_mul] at h ⊢
  rw [h]
  simp only [hg]
  rw [h11, gibbs_const_mul _ _ β (S2 t), gibbs_const_mul _ _ β (S1 t)]
  ring

end abstract

/-! ### 2. The second difference over `h²` tends to minus the second derivative -/

/-- For `L` differentiable everywhere with derivative `L'`, and `L'` differentiable at `0` with derivative `c`,
the symmetric second difference `(2 L(0) − L(h) − L(−h))/h²` tends to `−c` as `h → 0`, `h ≠ 0`
(L'Hôpital once, then the two slopes of `L'` at `0`). -/
theorem second_diff_tendsto {L L' : ℝ → ℝ} {c : ℝ} (hL : ∀ t, HasDerivAt L (L' t) t)
    (hL' : HasDerivAt L' c 0) :
    Tendsto (fun h => (2 * L 0 - L h - L (-h)) / h ^ 2) (𝓝[≠] 0) (𝓝 (-c)) := by
  have hneg : ∀ {F : ℝ → ℝ} {F' x : ℝ}, HasDerivAt F F' (-x) → HasDerivAt (fun h => F (-h)) (-F') x :=
    fun {F F' x} hF => (hF.comp x (hasDerivAt_neg' x)).congr_deriv (by ring)
  have hf : ∀ h, HasDerivAt (fun h => 2 * L 0 - L h - L (-h)) (-L' h + L' (-h)) h := fun h =>
    (((hasDerivAt_const h (2 * L 0)).sub (hL h)).sub (hneg (hL (-h)))).congr_deriv (by ring)
  have hg : ∀ h : ℝ, HasDerivAt (fun h : ℝ => h ^ 2) (2 * h) h := fun h =>
    (hasDerivAt_pow 2 h).congr_deriv (by ring)
  have hA := hasDerivAt_iff_tendsto_slope.mp hL'
  have hB := hasDerivAt_iff_tendsto_slope.mp
    (hneg (show HasDerivAt L' c (-0) by rw [neg_zero]; exact hL'))
  have hdiv : Tendsto (fun h => (-L' h + L' (-h)) / (2 * h)) (𝓝[≠] 0) (𝓝 (-c)) := by
    have h := (hB.sub hA).div_const 2
    rw [show (-c - c) / 2 = -c by ring] at h
    refine h.congr' (eventually_nhdsWithin_of_forall fun h hh => ?_)
    have hh' : h ≠ 0 := hh
    simp only [slope_def_field, neg_zero, sub_zero]
    field_simp
    ring
  refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun h => -L' h + L' (-h)) (g' := fun h => 2 * h)
    (eventually_nhdsWithin_of_forall fun h _ => hf h) (eventually_nhdsWithin_of_forall fun h _ => hg h)
    (eventually_nhdsWithin_of_forall fun h hh => mul_ne_zero two_ne_zero hh) ?_ ?_ hdiv
  · have h := (hf 0).continuousAt.tendsto
    rw [neg_zero, show 2 * L 0 - L 0 - L 0 = 0 by ring] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  · have h := (hg 0).continuousAt.tendsto
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h

section abstract2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [NeZero μ]
  {S0 S1 S2 : ℝ → Ω → ℝ} {B : ℝ}

/-- **The finite second difference of `log Z`, over `h²`, tends to minus its second derivative**, for `S = β E`. -/
theorem C2Family.tendsto_second_diff_beta (hS : C2Family S0 S1 S2 B) (β : ℝ) :
    Tendsto (fun h => (2 * Real.log (∫ x, Real.exp (-β * S0 0 x) ∂μ)
        - Real.log (∫ x, Real.exp (-β * S0 h x) ∂μ) - Real.log (∫ x, Real.exp (-β * S0 (-h) x) ∂μ)) / h ^ 2)
      (𝓝[≠] 0) (𝓝 (-deriv (deriv fun s => Real.log (∫ x, Real.exp (-β * S0 s x) ∂μ)) 0)) := by
  have hS' := hS.const_mul β
  have e : (fun s => Real.log (∫ x, Real.exp (-β * S0 s x) ∂μ))
      = fun s => Real.log (pZ μ (fun t x => β * S0 t x) s) := by
    funext s
    simp only [pZ, neg_mul]
  have hL : ∀ t, HasDerivAt (fun s => Real.log (∫ x, Real.exp (-β * S0 s x) ∂μ))
      (deriv (fun s => Real.log (∫ x, Real.exp (-β * S0 s x) ∂μ)) t) t := fun t => by
    rw [e]
    exact ((hS'.hasDerivAt_pZ t).log (hS'.pZ_pos t).ne').differentiableAt.hasDerivAt
  have hL' : HasDerivAt (deriv fun s => Real.log (∫ x, Real.exp (-β * S0 s x) ∂μ))
      (deriv (deriv fun s => Real.log (∫ x, Real.exp (-β * S0 s x) ∂μ)) 0) 0 := by
    rw [e]
    exact (hS'.hasDerivAt_deriv_logZ 0).differentiableAt.hasDerivAt
  have key := second_diff_tendsto (L := fun s => Real.log (∫ x, Real.exp (-β * S0 s x) ∂μ)) hL hL'
  exact key

end abstract2

end

/-! ### 3. The pinned, twisted cell -/

section cell

open scoped Matrix.Norms.L2Operator Classical
open TwistCalculus CornerTwist PinnedStiffness CommutatorForm FourthWard CommutatorBound MixedWard
  StiffnessIteration

noncomputable section

variable {g : GaugeGroup} {l : ℕ+} (C : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)

/-- The energy of the corner twist `exp(t u C)` (`CommutatorBound.axE`) with its first two derivatives in `t`. -/
lemma axis_C2 (hC : C ∈ g.lieAlgebra) (u : Sp l) :
    C2Family (fun t (W : Configuration g l) => axE C u 0 t W) (fun t W => axE C u 1 t W)
      (fun t W => axE C u 2 t W) (genBound (gensC C u)) where
  d0 := fun W t => (axis_family C hC u).deriv 0 W t
  d1 := fun W t => (axis_family C hC u).deriv 1 W t
  b0 := fun t W => (axis_family C hC u).bound 0 (by norm_num) t W
  b1 := fun t W => (axis_family C hC u).bound 1 (by norm_num) t W
  b2 := fun t W => (axis_family C hC u).bound 2 (by norm_num) t W
  m0 := fun t => (continuous_axE C u 0 t).measurable
  m1 := fun t => (continuous_axE C u 1 t).measurable
  m2 := fun t => (continuous_axE C u 2 t).measurable

/-- **The cell stiffness is minus the second derivative of the log partition function in the twist**, for every
finite nonzero measure, every axis `C` of the Lie algebra and every set of speeds `u`: with `Z(t)` the partition
function of the corner twist `exp(t u C)`,

  `cellStiff C β ν u u = −(log Z)''(0)`. -/
theorem cellStiff_eq_neg_deriv2 (hC : C ∈ g.lieAlgebra) (β : ℝ) (ν : Measure (Configuration g l))
    [IsFiniteMeasure ν] [NeZero ν] (u : Sp l) :
    cellStiff C β ν u u
      = -deriv (deriv fun t => Real.log (∫ W, Real.exp (-β * axE C u 0 t W) ∂ν)) 0 := by
  rw [(axis_C2 C hC u).neg_deriv2_logZ_beta (μ := ν) β 0]
  simp only [cellStiff, gibbsMean, gibbsAt, axE_zero, axE_one_Lg, axE_two_Bg]

/-- The same, with the energy of the twisted configuration written out: `E_t` is the energy with the corner twist
`exp(t u_i C)` at the corner `i` of every plaquette (`CornerTwist.cornerEnergy`, `TwistCalculus.axisCorners`). -/
theorem cellStiff_eq_neg_deriv2_twist (hC : C ∈ g.lieAlgebra) (β : ℝ) (ν : Measure (Configuration g l))
    [IsFiniteMeasure ν] [NeZero ν] (u : Sp l) :
    cellStiff C β ν u u
      = -deriv (deriv fun t => Real.log
          (∫ W, Real.exp (-β * cornerEnergy (fun p => axisCorners C hC (u p) t) W) ∂ν)) 0 := by
  rw [cellStiff_eq_neg_deriv2 C hC β ν u]
  simp only [axE_eq C hC]

/-! #### Speeds at the base corner: the twists of `PinnedStiffness` -/

lemma axisCorners_baseSp (hC : C ∈ g.lieAlgebra) (w : Site l × Directions → ℝ) (t : ℝ)
    (p : Site l × Directions) :
    axisCorners C hC (baseSp w p) t = Corners.base (expAt C hC (t * w p)) := by
  simp [axisCorners, baseSp, Corners.base, expAt_zero]

lemma axE_baseSp (hC : C ∈ g.lieAlgebra) (w : Site l × Directions → ℝ) (t : ℝ) (W : Configuration g l) :
    axE C (baseSp w) 0 t W = twistEnergy (fun p => expAt C hC (t * w p)) W := by
  rw [axE_eq C hC]
  simp only [axisCorners_baseSp C hC]
  exact cornerEnergy_base _ W

lemma integral_baseSp (hC : C ∈ g.lieAlgebra) (β : ℝ) (ν : Measure (Configuration g l))
    (w : Site l × Directions → ℝ) (t : ℝ) :
    ∫ W, Real.exp (-β * axE C (baseSp w) 0 t W) ∂ν = cellZ β ν (fun p => expAt C hC (t * w p)) := by
  unfold cellZ
  simp only [axE_baseSp C hC]

/-- **With the speeds at the base corner, the partition function is `PinnedStiffness.cellZ` of the twist
`τ_t = exp(t w C)`**, and the cell stiffness is minus the second derivative of its logarithm. -/
theorem cellStiff_base_eq_neg_deriv2 (hC : C ∈ g.lieAlgebra) (β : ℝ) (ν : Measure (Configuration g l))
    [IsFiniteMeasure ν] [NeZero ν] (w : Site l × Directions → ℝ) :
    cellStiff C β ν (baseSp w) (baseSp w)
      = -deriv (deriv fun t => Real.log (cellZ β ν (fun p => expAt C hC (t * w p)))) 0 := by
  rw [cellStiff_eq_neg_deriv2 C hC β ν (baseSp w)]
  simp only [integral_baseSp C hC]

/-- **The finite stiffness of `PinnedStiffness` at the twist `exp(h w C)` is the second difference of `log Z`**:
`stiffness(τ_h) = 2 log Z(0) − log Z(h) − log Z(−h)`. -/
theorem stiffness_base (hC : C ∈ g.lieAlgebra) (β : ℝ) (ν : Measure (Configuration g l))
    (w : Site l × Directions → ℝ) (h : ℝ) :
    stiffness β ν (fun p => expAt C hC (h * w p))
      = 2 * Real.log (∫ W, Real.exp (-β * axE C (baseSp w) 0 0 W) ∂ν)
        - Real.log (∫ W, Real.exp (-β * axE C (baseSp w) 0 h W) ∂ν)
        - Real.log (∫ W, Real.exp (-β * axE C (baseSp w) 0 (-h) W) ∂ν) := by
  rw [integral_baseSp C hC, integral_baseSp C hC, integral_baseSp C hC]
  have e0 : (fun p : Site l × Directions => expAt C hC (0 * w p)) = fun _ => 1 := by
    funext p
    rw [zero_mul, expAt_zero]
  have e1 : (fun p : Site l × Directions => expAt C hC (-h * w p))
      = fun p => (expAt C hC (h * w p))⁻¹ := by
    funext p
    rw [neg_mul, expAt_neg]
  rw [e0, e1]
  rfl

/-- **The two units of stiffness agree**: the finite stiffness of `PinnedStiffness` at the twist `exp(h w C)`,
over `h²`, tends to the cell stiffness as `h → 0`. -/
theorem tendsto_stiffness_base (hC : C ∈ g.lieAlgebra) (β : ℝ) (ν : Measure (Configuration g l))
    [IsFiniteMeasure ν] [NeZero ν] (w : Site l × Directions → ℝ) :
    Tendsto (fun h => stiffness β ν (fun p => expAt C hC (h * w p)) / h ^ 2) (𝓝[≠] 0)
      (𝓝 (cellStiff C β ν (baseSp w) (baseSp w))) := by
  rw [cellStiff_eq_neg_deriv2 C hC β ν (baseSp w)]
  simp only [stiffness_base C hC]
  exact (axis_C2 C hC (baseSp w)).tendsto_second_diff_beta (μ := ν) β

/-! #### The pinned cell of `StiffAt` -/

/-- **The cell of `StiffAt`**: for the pinned cell of side `m` at `x₀` with boundary `V` and the unit twist of speed
`A(i, j)/m²`, the cell stiffness is minus the second derivative of the log of the pinned partition function with
the twist `exp(t A(i, j)/m² · C)` at the base corner of every plaquette of the box. -/
theorem cellStiff_cell_eq_neg_deriv2 (hC : C ∈ g.lieAlgebra) (β : ℝ) (m : ℕ) (x₀ : Site l)
    (V : Configuration g l) (A : Directions → ℝ) :
    cellStiff C β (pinnedLaw (cellLinks m x₀) g.core.probHaar V) (unitTwist m x₀ A) (unitTwist m x₀ A)
      = -deriv (deriv fun t => Real.log (cellZ β (pinnedLaw (cellLinks m x₀) g.core.probHaar V)
          (fun p => expAt C hC (t * (if inBox m x₀ p.1 then A p.2 / (m : ℝ) ^ 2 else 0))))) 0 := by
  haveI : @IsProbabilityMeasure g.image (inferInstance : MeasurableSpace g.image) g.core.probHaar :=
    inferInstanceAs (IsProbabilityMeasure g.core.probHaar)
  exact cellStiff_base_eq_neg_deriv2 C hC β _ _

/-- **And the finite stiffness of the pinned cell at the twist `exp(h A/m² · C)`, over `h²`, tends to its cell
stiffness.** -/
theorem tendsto_stiffness_cell (hC : C ∈ g.lieAlgebra) (β : ℝ) (m : ℕ) (x₀ : Site l)
    (V : Configuration g l) (A : Directions → ℝ) :
    Tendsto (fun h => stiffness β (pinnedLaw (cellLinks m x₀) g.core.probHaar V)
        (fun p => expAt C hC (h * (if inBox m x₀ p.1 then A p.2 / (m : ℝ) ^ 2 else 0))) / h ^ 2) (𝓝[≠] 0)
      (𝓝 (cellStiff C β (pinnedLaw (cellLinks m x₀) g.core.probHaar V) (unitTwist m x₀ A)
        (unitTwist m x₀ A))) := by
  haveI : @IsProbabilityMeasure g.image (inferInstance : MeasurableSpace g.image) g.core.probHaar :=
    inferInstanceAs (IsProbabilityMeasure g.core.probHaar)
  exact tendsto_stiffness_base C hC β _ _

omit C in
/-- **`StiffAt` is a bound on minus the second derivative of the log of the pinned, twisted partition function.** -/
theorem stiffAt_iff_neg_deriv2 (g : GaugeGroup) (β : ℝ) (m : ℕ) (h : ℝ) :
    StiffAt g β m h ↔ ∀ (l : ℕ+) (x₀ : Site l) (V : Configuration g l)
      (C : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (hC : C ∈ g.lieAlgebra), ‖C‖ ≤ 1 →
      ∀ A : Directions → ℝ, ∑ d, A d ^ 2 ≤ 1 →
        -deriv (deriv fun t => Real.log (cellZ β (pinnedLaw (cellLinks m x₀) g.core.probHaar V)
          (fun p => expAt C hC (t * (if inBox m x₀ p.1 then A p.2 / (m : ℝ) ^ 2 else 0))))) 0 ≤ h := by
  constructor
  · intro H l x₀ V C hC hC1 A hA
    rw [← cellStiff_cell_eq_neg_deriv2 C hC β m x₀ V A]
    exact H l x₀ V C hC hC1 A hA
  · intro H l x₀ V C hC hC1 A hA
    rw [cellStiff_cell_eq_neg_deriv2 C hC β m x₀ V A]
    exact H l x₀ V C hC hC1 A hA

end

end cell

end CellStiffDeriv

end YangMills

#print axioms YangMills.CellStiffDeriv.C2Family.neg_deriv2_logZ
#print axioms YangMills.CellStiffDeriv.cellStiff_eq_neg_deriv2
#print axioms YangMills.CellStiffDeriv.cellStiff_cell_eq_neg_deriv2
#print axioms YangMills.CellStiffDeriv.tendsto_stiffness_cell
#print axioms YangMills.CellStiffDeriv.stiffAt_iff_neg_deriv2
