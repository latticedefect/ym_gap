import YMGap.PlaquetteWeightClustering

/-!
# The spatial expansion summed: any set of plaquettes at a small coupling, any link law (2026-11-21)

## Where this comes from

Tom, 2026-11-21: "expand the plaquett by plaquette make sure this isn't already done though"; then "Yes, sum it".
It was already done up to the summing. `SpatialFirstOrder`, `SpatialCluster`, `SpatialClosedSet` (2026-11-17) expand the
weight `e^{−sV/2}` of the spatial plaquettes around the kinetic step: first order, then all orders exactly through the
connected cluster of a word (`SpatialCluster.tilt_cluster`), and their headers leave open "how fast the dependence on a
far plaquette decays when every coupling is switched on … A volume-uniform statement at a fixed small coupling is not
proved". The summed expansion with a volume-uniform rate exists for all six orientations at one small coupling
(`TimeClustering`), and for any plaquette activity and **any probability on a link** (`PlaquetteActivity`,
`PlaquetteWeightClustering.PlaqActivity.time_clustering`).

That last generality is the sum asked for. In the one-step law of their kernel (`SpatialFirstOrder.tilt`,
`weight2_ratio`: the next slice `Y` given the slice `X` and the temporal gauge field), in the variables
`U = X'⁻¹ Y` (`X'` the repainted slice), the links are independent with the one-link kinetic law `w_β · Haar / linkZ`,
tilted by the product over the spatial plaquettes of `e^{−(s/2)·price}` of the holonomy of `X' · U`. So the kinetic
step is the law of a link, and the potential is a plaquette activity on a background.

## What is here

* `shift B U`: the configuration `e ↦ B e * U e` (the background `B` times the field).
* `partialActivity s B P`: the plaquette activity with the plaquettes of `P` switched on at the coupling `s/2` on the
  background `B` (their factor of `e^{−sV/2}`, divided by its minimum), the others off. Values in `[1, e^{|s|}]`.
* **`partial_clustering`**: for every probability `ν` on a link, every background, every set `P` of plaquettes and
  every lattice size, the law with density proportional to the product of those activities against the product of
  `ν` clusters: for `A` reading a set `X` of links at distance at least `m` from the hyperplane and `F` reading links
  on it, `‖⟨A F⟩ − ⟨A⟩⟨F⟩‖ ≤ 2 ‖A‖ ‖F‖ (63 (e^{2|s|} − 1))ᵐ (1 + 1/21)^{6|X|}`.
* `rate_lt_one`: the rate is below one for `|s| < log(64/63)/2` (about `0.0078`).

## What it gives

The dependence of a word on a far plaquette decays exponentially in the distance, at a fixed small spatial coupling,
uniformly in the volume, in the background and in which plaquettes are on, **with no condition on the temporal
coupling**: the temporal coupling is inside `ν`.

## What it is not

* It is the existing theorem specialised, not a new estimate.
* **Not written:** the identification with `SpatialFirstOrder.tilt` on their slice (the change of variables
  `U = X'⁻¹ Y`, the one-link kinetic law as a probability on `g.image`, a slice as the plaquettes of `P`). The distance
  here is the coordinate distance of `TimeClustering.timeDist`; with `P` the plaquettes that do not contain a chosen
  axis, the law is a product over the slices across that axis and the distance lies inside each slice when the
  axis is not the one of `timeDist`.
* **It is a statement on one step's law in space, not on the step in time.** For the gap one needs how this law
  depends on the earlier slice (the mixing of the chain), and the passage from the step divided by its mass to their
  symmetric kernel, the first eigenvector (`FirstFlip`, "What is not here").
* **It does not reach the family.** The rate needs `|s| < 0.0078`; at their family the spatial coupling equals the
  temporal one, above `6.5·10⁵`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.SpatialSum

open MeasureTheory
open scoped BigOperators

variable {g : GaugeGroup} {l : ℕ+}

/-- The field on a background: `(B · U) e = B e * U e`. -/
def shift (B U : Configuration g l) : Configuration g l := fun e => B e * U e

lemma continuous_shift (B : Configuration g l) : Continuous (shift B) :=
  continuous_pi fun e => continuous_const.mul (continuous_apply e)

/-- **The plaquettes of `P` switched on at the coupling `s/2`, on the background `B`**: the activity
`e^{2·max(s/2, 0) − (s/2)·plaqTerm}` of the plaquette of `B · U` for `p ∈ P`, and `1` for the others. -/
def partialActivity (s : ℝ) (B : Configuration g l) (P : Site l × Directions → Prop) [DecidablePred P] :
    PlaqActivity g l where
  val U p := if P p then boost (s / 2) (shift B U) p else 1
  bound := Real.exp |s|
  one_le U p := by
    by_cases h : P p
    · rw [if_pos h]
      exact one_le_boost _ _ _
    · rw [if_neg h]
  le_bound U p := by
    by_cases h : P p
    · rw [if_pos h]
      have := boost_le (s / 2) (shift B U) p
      rwa [show 2 * |s / 2| = |s| by rw [abs_div, abs_two]; ring] at this
    · rw [if_neg h]
      exact Real.one_le_exp (abs_nonneg s)
  measurable p := by
    by_cases h : P p
    · simp only [if_pos h]
      exact (measurable_boost (s / 2) p).comp (continuous_shift B).measurable
    · simp only [if_neg h]
      exact measurable_const
  congr := by
    intro U V p hUV
    by_cases h : P p
    · rw [if_pos h, if_pos h]
      exact boost_congr (s / 2) p fun e he => by
        show B e * U e = B e * V e
        rw [hUV e he]
    · rw [if_neg h, if_neg h]

/-- **The spatial expansion summed.** For every probability `ν` on a link, every background `B`, every set `P` of
plaquettes switched on at the coupling `s/2` and every lattice size: an observable `A` of a set `X` of links at
distance at least `m` from the hyperplane and an observable `F` of the links on the hyperplane satisfy
`‖⟨A F⟩ − ⟨A⟩⟨F⟩‖ ≤ 2 ‖A‖ ‖F‖ (63 (e^{2|s|} − 1))ᵐ (1 + 1/21)^{6|X|}`. -/
theorem partial_clustering (ν : Measure g.image) [IsProbabilityMeasure ν] (s : ℝ) (B : Configuration g l)
    (P : Site l × Directions → Prop) [DecidablePred P]
    (X : Finset (Site l × Axis)) (m : ℕ) (hX : ∀ e ∈ X, m ≤ timeDist e)
    (A F : Configuration g l → ℂ) (hA : Measurable A) (hF : Measurable F) (cA cF : ℝ)
    (hAb : ∀ U, ‖A U‖ ≤ cA) (hFb : ∀ U, ‖F U‖ ≤ cF)
    (hAdep : ∀ U V : Configuration g l, (∀ e ∈ X, U e = V e) → A U = A V)
    (hFdep : ∀ U V : Configuration g l, (∀ e : Site l × Axis, timeVal e.1 = 0 → U e = V e) → F U = F V) :
    ‖∫ U : Configuration g l, A U * F U ∂(partialActivity s B P).law ν
        - (∫ U : Configuration g l, A U ∂(partialActivity s B P).law ν)
          * ∫ U : Configuration g l, F U ∂(partialActivity s B P).law ν‖
      ≤ 2 * cA * cF * (63 * (Real.exp (2 * |s|) - 1)) ^ m * (1 + 1 / 21 : ℝ) ^ (6 * X.card) := by
  have h := (partialActivity s B P).time_clustering ν X m hX A F hA hF cA cF hAb hFb hAdep hFdep
  have e : (partialActivity s B P).bound ^ 2 = Real.exp (2 * |s|) := by
    show Real.exp |s| ^ 2 = Real.exp (2 * |s|)
    rw [← Real.exp_nat_mul]
    norm_num
  rwa [e] at h

/-- The rate is below one for `|s| < log(64/63)/2`. -/
lemma rate_lt_one {s : ℝ} (h : |s| < Real.log (64 / 63) / 2) : 63 * (Real.exp (2 * |s|) - 1) < 1 := by
  have h1 : Real.exp (2 * |s|) < Real.exp (Real.log (64 / 63)) := Real.exp_lt_exp.mpr (by linarith)
  rw [Real.exp_log (by norm_num)] at h1
  linarith

end YangMills.SpatialSum
