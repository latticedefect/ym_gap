import YMGap.Replica

/-!
# Plaquette activities for the strong-coupling expansion (2026-11-14)

The Wilson weight is a product over plaquettes, `exp(−β · wilsonEnergy) = Π_p exp(−β E_p)`, and `0 ≤ E_p ≤ 2`.
Dividing each factor by its minimum gives a factor `boost β U p ∈ [1, e^{2|β|}]`, so that `boost − 1 ≥ 0` is a small
activity at small `|β|` for either sign of `β`. Positivity of the activity is what lets the expansion be controlled
without any estimate on ratios of partition functions.

## What is here

* `plaqLinks p`: the four links of a plaquette; `plaqTerm_congr_links`.
* `plaqTerm_nonneg`, `plaqTerm_le_two`.
* `boost β U p = exp(2 β⁺ − β E_p)`, with `1 ≤ boost ≤ e^{2|β|}`.
* `dw β p z`, the weight of a plaquette in two copies, with `1 ≤ dw ≤ e^{4|β|}`.
* `clusterWeight β Q z = Π_{p ∈ Q} dw β p z` and its integral `clusterNorm β haar Q`;
  `clusterNorm_erase_le`: removing a plaquette does not increase it.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory
open scoped BigOperators

variable {g : GaugeGroup} {l : ℕ+}

/-! ## The links of a plaquette -/

/-- The four links of a plaquette. -/
def plaqLinks (p : Site l × Directions) : Finset (Site l × Axis) :=
  {(p.1, p.2.val.1), (p.1 + Pi.single p.2.val.1 1, p.2.val.2),
    (p.1 + Pi.single p.2.val.2 1, p.2.val.1), (p.1, p.2.val.2)}

lemma plaqTerm_congr_links {U V : Configuration g l} (p : Site l × Directions)
    (h : ∀ e ∈ plaqLinks p, U e = V e) : plaqTerm U p = plaqTerm V p :=
  plaqTerm_congr p (h _ (by simp [plaqLinks])) (h _ (by simp [plaqLinks])) (h _ (by simp [plaqLinks]))
    (h _ (by simp [plaqLinks]))

lemma plaqTerm_nonneg (U : Configuration g l) (p : Site l × Directions) : 0 ≤ plaqTerm U p := by
  rw [plaqTerm_eq_wilsonLoop]
  have := abs_le.mp (abs_re_wilsonLoop_le_one U (square p.1 p.2.val.1 p.2.val.2))
  linarith [this.2]

lemma plaqTerm_le_two (U : Configuration g l) (p : Site l × Directions) : plaqTerm U p ≤ 2 := by
  rw [plaqTerm_eq_wilsonLoop]
  have := abs_le.mp (abs_re_wilsonLoop_le_one U (square p.1 p.2.val.1 p.2.val.2))
  linarith [this.1]

/-! ## The boosted weight of a plaquette -/

/-- The weight of a plaquette divided by its minimum: `exp(2 β⁺ − β E_p)`. -/
def boost (β : ℝ) (U : Configuration g l) (p : Site l × Directions) : ℝ :=
  Real.exp (2 * max β 0 - β * plaqTerm U p)

lemma boost_exponent_nonneg (β : ℝ) (U : Configuration g l) (p : Site l × Directions) :
    0 ≤ 2 * max β 0 - β * plaqTerm U p := by
  have h0 := plaqTerm_nonneg U p
  have h2 := plaqTerm_le_two U p
  rcases le_total 0 β with hβ | hβ
  · rw [max_eq_left hβ]
    nlinarith
  · rw [max_eq_right hβ]
    nlinarith

lemma boost_exponent_le (β : ℝ) (U : Configuration g l) (p : Site l × Directions) :
    2 * max β 0 - β * plaqTerm U p ≤ 2 * |β| := by
  have h0 := plaqTerm_nonneg U p
  have h2 := plaqTerm_le_two U p
  rcases le_total 0 β with hβ | hβ
  · rw [max_eq_left hβ, abs_of_nonneg hβ]
    nlinarith
  · rw [max_eq_right hβ, abs_of_nonpos hβ]
    nlinarith

lemma one_le_boost (β : ℝ) (U : Configuration g l) (p : Site l × Directions) : 1 ≤ boost β U p :=
  Real.one_le_exp (boost_exponent_nonneg β U p)

lemma boost_pos (β : ℝ) (U : Configuration g l) (p : Site l × Directions) : 0 < boost β U p :=
  Real.exp_pos _

lemma boost_le (β : ℝ) (U : Configuration g l) (p : Site l × Directions) :
    boost β U p ≤ Real.exp (2 * |β|) :=
  Real.exp_le_exp.mpr (boost_exponent_le β U p)

lemma continuous_boost (β : ℝ) (p : Site l × Directions) :
    Continuous fun U : Configuration g l => boost β U p :=
  Real.continuous_exp.comp (continuous_const.sub (continuous_const.mul (continuous_plaqTerm p)))

lemma measurable_boost (β : ℝ) (p : Site l × Directions) :
    Measurable fun U : Configuration g l => boost β U p :=
  (continuous_boost β p).measurable

lemma boost_congr (β : ℝ) {U V : Configuration g l} (p : Site l × Directions)
    (h : ∀ e ∈ plaqLinks p, U e = V e) : boost β U p = boost β V p := by
  unfold boost
  rw [plaqTerm_congr_links p h]

/-! ## Two copies -/

/-- The weight of a plaquette in two copies. -/
def dw (β : ℝ) (p : Site l × Directions) (z : Doubled g l) : ℝ := boost β z.1 p * boost β z.2 p

lemma one_le_dw (β : ℝ) (p : Site l × Directions) (z : Doubled g l) : 1 ≤ dw β p z :=
  one_le_mul_of_one_le_of_one_le (one_le_boost β z.1 p) (one_le_boost β z.2 p)

lemma dw_pos (β : ℝ) (p : Site l × Directions) (z : Doubled g l) : 0 < dw β p z :=
  mul_pos (boost_pos β z.1 p) (boost_pos β z.2 p)

lemma dw_le (β : ℝ) (p : Site l × Directions) (z : Doubled g l) : dw β p z ≤ Real.exp (4 * |β|) := by
  have h : Real.exp (4 * |β|) = Real.exp (2 * |β|) * Real.exp (2 * |β|) := by
    rw [← Real.exp_add]
    ring_nf
  rw [h]
  exact mul_le_mul (boost_le β z.1 p) (boost_le β z.2 p) (boost_pos β z.2 p).le (Real.exp_pos _).le

lemma measurable_dw (β : ℝ) (p : Site l × Directions) : Measurable (dw (g := g) β p) :=
  ((measurable_boost β p).comp measurable_fst).mul ((measurable_boost β p).comp measurable_snd)

lemma dw_swap (β : ℝ) (p : Site l × Directions) (z : Doubled g l) : dw β p z.swap = dw β p z :=
  mul_comm _ _

lemma dw_congr (β : ℝ) (p : Site l × Directions) {z w : Doubled g l}
    (h : ∀ e ∈ plaqLinks p, z.1 e = w.1 e ∧ z.2 e = w.2 e) : dw β p z = dw β p w := by
  unfold dw
  rw [boost_congr β p fun e he => (h e he).1, boost_congr β p fun e he => (h e he).2]

/-- The weight of a set of plaquettes in two copies. -/
def clusterWeight (β : ℝ) (Q : Finset (Site l × Directions)) (z : Doubled g l) : ℝ :=
  ∏ p ∈ Q, dw β p z

lemma one_le_clusterWeight (β : ℝ) (Q : Finset (Site l × Directions)) (z : Doubled g l) :
    1 ≤ clusterWeight β Q z := by
  have h := Finset.prod_le_prod (s := Q) (f := fun _ => (1 : ℝ)) (g := fun p => dw β p z)
    (fun _ _ => zero_le_one) (fun p _ => one_le_dw β p z)
  simpa [clusterWeight] using h

lemma clusterWeight_pos (β : ℝ) (Q : Finset (Site l × Directions)) (z : Doubled g l) :
    0 < clusterWeight β Q z :=
  Finset.prod_pos fun p _ => dw_pos β p z

lemma clusterWeight_le (β : ℝ) (Q : Finset (Site l × Directions)) (z : Doubled g l) :
    clusterWeight β Q z ≤ Real.exp (4 * |β|) ^ Q.card := by
  unfold clusterWeight
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod (fun p _ => (dw_pos β p z).le) fun p _ => dw_le β p z

lemma measurable_clusterWeight (β : ℝ) (Q : Finset (Site l × Directions)) :
    Measurable (clusterWeight (g := g) β Q) :=
  Finset.measurable_prod _ fun p _ => measurable_dw β p

lemma clusterWeight_erase (β : ℝ) {Q : Finset (Site l × Directions)} {p : Site l × Directions}
    (hp : p ∈ Q) (z : Doubled g l) :
    clusterWeight β Q z = clusterWeight β (Q.erase p) z * dw β p z :=
  (Finset.prod_erase_mul Q (fun p => dw β p z) hp).symm

lemma integrable_clusterWeight (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ)
    (Q : Finset (Site l × Directions)) :
    Integrable (clusterWeight (g := g) β Q) (doubledPrior g l haar) :=
  Integrable.of_bound (measurable_clusterWeight β Q).aestronglyMeasurable
    (Real.exp (4 * |β|) ^ Q.card) (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (clusterWeight_pos β Q z).le]
      exact clusterWeight_le β Q z)

/-- The integral of the weight of `Q` over two copies. -/
def clusterNorm (β : ℝ) (haar : Measure g.image) (Q : Finset (Site l × Directions)) : ℝ :=
  ∫ z, clusterWeight β Q z ∂doubledPrior g l haar

lemma one_le_clusterNorm (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ)
    (Q : Finset (Site l × Directions)) : 1 ≤ clusterNorm (l := l) β haar Q := by
  unfold clusterNorm
  have h := integral_mono (μ := doubledPrior g l haar) (integrable_const (1 : ℝ))
    (integrable_clusterWeight haar β Q) fun z => one_le_clusterWeight β Q z
  simpa using h

lemma clusterNorm_pos (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ)
    (Q : Finset (Site l × Directions)) : 0 < clusterNorm (l := l) β haar Q :=
  zero_lt_one.trans_le (one_le_clusterNorm haar β Q)

/-- Removing a plaquette does not increase the integral of the weight. -/
lemma clusterNorm_erase_le (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ)
    {Q : Finset (Site l × Directions)} {p : Site l × Directions} (hp : p ∈ Q) :
    clusterNorm β haar (Q.erase p) ≤ clusterNorm β haar Q := by
  unfold clusterNorm
  refine integral_mono (integrable_clusterWeight haar β _) (integrable_clusterWeight haar β Q) fun z => ?_
  show clusterWeight β (Q.erase p) z ≤ clusterWeight β Q z
  rw [clusterWeight_erase β hp z]
  exact le_mul_of_one_le_right (clusterWeight_pos β _ z).le (one_le_dw β p z)

end YangMills
