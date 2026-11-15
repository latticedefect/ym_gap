import YMGap.ClusterBound

/-!
# The cluster induction for any plaquette activity (2026-11-15)

`ClusterBound.lean` proves the estimate behind exponential clustering for the Wilson weight. Nothing in the
induction uses the Wilson weight except four facts about the weight of a plaquette. This file states those facts
as a structure and proves the estimate for it.

## A plaquette activity

`PlaqActivity g l`: for every plaquette `p` a measurable function `val · p` of the configuration that reads only
the four links of `p` and takes values in `[1, bound]`. The Wilson weight divided by its minimum is one
(`boost β`, with `bound = e^{2|β|}`); so is any positive bounded weight of the plaquette holonomy divided by its
infimum (`PlaquetteWeightClustering.lean`).

## What is here

* `PlaqActivity`, `dw` (the weight of a plaquette in two copies, in `[1, bound²]`), `weight` (of a set of
  plaquettes), `total` (its integral over two copies), `weighted`.
* `PlaqActivity.integral_cluster_eq_zero`: the integral vanishes when nothing connects `X` to the rest.
* **`PlaqActivity.cluster_bound_weighted`**, **`PlaqActivity.cluster_bound`**: the cluster estimate, with
  `bound² − 1` in place of `e^{4|β|} − 1`.

The proofs are those of `Activity.lean` and `ClusterBound.lean` with the Wilson weight replaced by the activity.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory
open scoped BigOperators

variable {g : GaugeGroup} {l : ℕ+}

/-- **A plaquette activity**: for every plaquette a measurable function of the configuration that reads only the
four links of the plaquette, with values in `[1, bound]`. -/
structure PlaqActivity (g : GaugeGroup) (l : ℕ+) where
  /-- The activity of the plaquette `p` in the configuration `U`. -/
  val : Configuration g l → Site l × Directions → ℝ
  /-- An upper bound for the activity. -/
  bound : ℝ
  one_le : ∀ U p, 1 ≤ val U p
  le_bound : ∀ U p, val U p ≤ bound
  measurable : ∀ p, Measurable fun U => val U p
  congr : ∀ {U V : Configuration g l} (p : Site l × Directions),
    (∀ e ∈ plaqLinks p, U e = V e) → val U p = val V p

namespace PlaqActivity

variable (B : PlaqActivity g l)

lemma val_pos (U : Configuration g l) (p : Site l × Directions) : 0 < B.val U p :=
  zero_lt_one.trans_le (B.one_le U p)

lemma one_le_bound : 1 ≤ B.bound :=
  (B.one_le (fun _ => 1) (0, ⟨(0, 1), by decide⟩)).trans (B.le_bound _ _)

lemma one_le_bound_sq : 1 ≤ B.bound ^ 2 := one_le_pow₀ B.one_le_bound

/-! ## Two copies -/

/-- The weight of a plaquette in two copies. -/
def dw (p : Site l × Directions) (z : Doubled g l) : ℝ := B.val z.1 p * B.val z.2 p

lemma one_le_dw (p : Site l × Directions) (z : Doubled g l) : 1 ≤ B.dw p z :=
  one_le_mul_of_one_le_of_one_le (B.one_le z.1 p) (B.one_le z.2 p)

lemma dw_pos (p : Site l × Directions) (z : Doubled g l) : 0 < B.dw p z :=
  mul_pos (B.val_pos z.1 p) (B.val_pos z.2 p)

lemma dw_le (p : Site l × Directions) (z : Doubled g l) : B.dw p z ≤ B.bound ^ 2 := by
  rw [pow_two]
  exact mul_le_mul (B.le_bound z.1 p) (B.le_bound z.2 p) (B.val_pos z.2 p).le
    (zero_le_one.trans B.one_le_bound)

lemma measurable_dw (p : Site l × Directions) : Measurable (B.dw p) :=
  ((B.measurable p).comp measurable_fst).mul ((B.measurable p).comp measurable_snd)

lemma dw_swap (p : Site l × Directions) (z : Doubled g l) : B.dw p z.swap = B.dw p z :=
  mul_comm _ _

lemma dw_congr (p : Site l × Directions) {z w : Doubled g l}
    (h : ∀ e ∈ plaqLinks p, z.1 e = w.1 e ∧ z.2 e = w.2 e) : B.dw p z = B.dw p w := by
  unfold dw
  rw [B.congr p fun e he => (h e he).1, B.congr p fun e he => (h e he).2]

/-- The weight of a set of plaquettes in two copies. -/
def weight (Q : Finset (Site l × Directions)) (z : Doubled g l) : ℝ :=
  ∏ p ∈ Q, B.dw p z

lemma one_le_weight (Q : Finset (Site l × Directions)) (z : Doubled g l) :
    1 ≤ B.weight Q z := by
  have h := Finset.prod_le_prod (s := Q) (f := fun _ => (1 : ℝ)) (g := fun p => B.dw p z)
    (fun _ _ => zero_le_one) (fun p _ => B.one_le_dw p z)
  simpa [weight] using h

lemma weight_pos (Q : Finset (Site l × Directions)) (z : Doubled g l) :
    0 < B.weight Q z :=
  Finset.prod_pos fun p _ => B.dw_pos p z

lemma weight_le (Q : Finset (Site l × Directions)) (z : Doubled g l) :
    B.weight Q z ≤ (B.bound ^ 2) ^ Q.card := by
  unfold weight
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod (fun p _ => (B.dw_pos p z).le) fun p _ => B.dw_le p z

lemma measurable_weight (Q : Finset (Site l × Directions)) :
    Measurable (B.weight Q) :=
  Finset.measurable_prod _ fun p _ => B.measurable_dw p

lemma weight_erase {Q : Finset (Site l × Directions)} {p : Site l × Directions}
    (hp : p ∈ Q) (z : Doubled g l) :
    B.weight Q z = B.weight (Q.erase p) z * B.dw p z :=
  (Finset.prod_erase_mul Q (fun p => B.dw p z) hp).symm

lemma integrable_weight (haar : Measure g.image) [IsProbabilityMeasure haar]
    (Q : Finset (Site l × Directions)) :
    Integrable (B.weight Q) (doubledPrior g l haar) :=
  Integrable.of_bound (B.measurable_weight Q).aestronglyMeasurable
    ((B.bound ^ 2) ^ Q.card) (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (B.weight_pos Q z).le]
      exact B.weight_le Q z)

/-- The integral of the weight of `Q` over two copies. -/
def total (haar : Measure g.image) (Q : Finset (Site l × Directions)) : ℝ :=
  ∫ z, B.weight Q z ∂doubledPrior g l haar

lemma one_le_total (haar : Measure g.image) [IsProbabilityMeasure haar]
    (Q : Finset (Site l × Directions)) : 1 ≤ B.total haar Q := by
  unfold total
  have h := integral_mono (μ := doubledPrior g l haar) (integrable_const (1 : ℝ))
    (B.integrable_weight haar Q) fun z => B.one_le_weight Q z
  simpa using h

lemma total_pos (haar : Measure g.image) [IsProbabilityMeasure haar]
    (Q : Finset (Site l × Directions)) : 0 < B.total haar Q :=
  zero_lt_one.trans_le (B.one_le_total haar Q)

/-- Removing a plaquette does not increase the integral of the weight. -/
lemma total_erase_le (haar : Measure g.image) [IsProbabilityMeasure haar]
    {Q : Finset (Site l × Directions)} {p : Site l × Directions} (hp : p ∈ Q) :
    B.total haar (Q.erase p) ≤ B.total haar Q := by
  unfold total
  refine integral_mono (B.integrable_weight haar _) (B.integrable_weight haar Q) fun z => ?_
  show B.weight (Q.erase p) z ≤ B.weight Q z
  rw [B.weight_erase hp z]
  exact le_mul_of_one_le_right (B.weight_pos _ z).le (B.one_le_dw p z)


/-! ## The cluster induction -/

section

variable (haar : Measure g.image) [IsProbabilityMeasure haar]

lemma measurable_cluster {𝒜 ℬ : Doubled g l → ℂ} (h𝒜 : Measurable 𝒜) (hℬ : Measurable ℬ)
    (Q : Finset (Site l × Directions)) :
    Measurable fun z => 𝒜 z * ℬ z * (B.weight Q z : ℂ) :=
  (h𝒜.mul hℬ).mul (Complex.measurable_ofReal.comp (B.measurable_weight Q))

lemma norm_cluster_le {𝒜 ℬ : Doubled g l → ℂ} {ρ : Doubled g l → ℝ} {α : ℝ} (h𝒜b : ∀ z, ‖𝒜 z‖ ≤ α)
    (hℬρ : ∀ z, ‖ℬ z‖ ≤ ρ z) (hα : 0 ≤ α) (Q : Finset (Site l × Directions)) (z : Doubled g l) :
    ‖𝒜 z * ℬ z * (B.weight Q z : ℂ)‖ ≤ α * (ρ z * B.weight Q z) := by
  have hw : 0 ≤ B.weight Q z := (B.weight_pos Q z).le
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw, mul_assoc]
  exact mul_le_mul (h𝒜b z) (mul_le_mul_of_nonneg_right (hℬρ z) hw)
    (mul_nonneg (norm_nonneg _) hw) hα

/-- The integral of a weight `ρ` against the weight of the plaquettes of `Q`, over two copies. -/
def weighted (haar : Measure g.image) (ρ : Doubled g l → ℝ)
    (Q : Finset (Site l × Directions)) : ℝ :=
  ∫ z, ρ z * B.weight Q z ∂doubledPrior g l haar

lemma integrable_weighted {ρ : Doubled g l → ℝ} (hρm : Measurable ρ) {b : ℝ} (hρ0 : ∀ z, 0 ≤ ρ z)
    (hρb : ∀ z, ρ z ≤ b) (Q : Finset (Site l × Directions)) :
    Integrable (fun z => ρ z * B.weight Q z) (doubledPrior g l haar) :=
  Integrable.of_bound (hρm.mul (B.measurable_weight Q)).aestronglyMeasurable
    (b * (B.bound ^ 2) ^ Q.card) (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (mul_nonneg (hρ0 z) (B.weight_pos Q z).le)]
      exact mul_le_mul (hρb z) (B.weight_le Q z) (B.weight_pos Q z).le
        ((hρ0 z).trans (hρb z)))

omit [IsProbabilityMeasure haar] in
lemma weighted_nonneg {ρ : Doubled g l → ℝ} (hρ0 : ∀ z, 0 ≤ ρ z)
    (Q : Finset (Site l × Directions)) : 0 ≤ B.weighted haar ρ Q :=
  integral_nonneg fun z => mul_nonneg (hρ0 z) (B.weight_pos Q z).le

/-- Removing a plaquette does not increase the weighted integral. -/
lemma weighted_erase_le {ρ : Doubled g l → ℝ} (hρm : Measurable ρ) {b : ℝ} (hρ0 : ∀ z, 0 ≤ ρ z)
    (hρb : ∀ z, ρ z ≤ b) {Q : Finset (Site l × Directions)} {p : Site l × Directions} (hp : p ∈ Q) :
    B.weighted haar ρ (Q.erase p) ≤ B.weighted haar ρ Q := by
  unfold weighted
  refine integral_mono (B.integrable_weighted haar hρm hρ0 hρb _) (B.integrable_weighted haar hρm hρ0 hρb Q)
    fun z => ?_
  show ρ z * B.weight (Q.erase p) z ≤ ρ z * B.weight Q z
  rw [B.weight_erase hp z]
  exact mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (B.weight_pos _ z).le (B.one_le_dw p z)) (hρ0 z)

lemma integrable_cluster {𝒜 ℬ : Doubled g l → ℂ} (h𝒜m : Measurable 𝒜) (hℬm : Measurable ℬ)
    {ρ : Doubled g l → ℝ} (hρm : Measurable ρ) {b : ℝ} (hρ0 : ∀ z, 0 ≤ ρ z) (hρb : ∀ z, ρ z ≤ b)
    {α : ℝ} (h𝒜b : ∀ z, ‖𝒜 z‖ ≤ α) (hℬρ : ∀ z, ‖ℬ z‖ ≤ ρ z) (hα : 0 ≤ α)
    (Q : Finset (Site l × Directions)) :
    Integrable (fun z => 𝒜 z * ℬ z * (B.weight Q z : ℂ)) (doubledPrior g l haar) :=
  Integrable.mono' ((B.integrable_weighted haar hρm hρ0 hρb Q).const_mul α)
    (B.measurable_cluster h𝒜m hℬm Q).aestronglyMeasurable
    (ae_of_all _ (B.norm_cluster_le h𝒜b hℬρ hα Q))

/-- The bound without decay. -/
lemma norm_integral_cluster_le {𝒜 ℬ : Doubled g l → ℂ} {ρ : Doubled g l → ℝ} (hρm : Measurable ρ)
    {b : ℝ} (hρ0 : ∀ z, 0 ≤ ρ z) (hρb : ∀ z, ρ z ≤ b) {α : ℝ} (h𝒜b : ∀ z, ‖𝒜 z‖ ≤ α)
    (hℬρ : ∀ z, ‖ℬ z‖ ≤ ρ z) (hα : 0 ≤ α) (Q : Finset (Site l × Directions)) :
    ‖∫ z, 𝒜 z * ℬ z * (B.weight Q z : ℂ) ∂doubledPrior g l haar‖
      ≤ α * B.weighted haar ρ Q := by
  unfold weighted
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le ((B.integrable_weighted haar hρm hρ0 hρb Q).const_mul α)
    (ae_of_all _ (B.norm_cluster_le h𝒜b hℬρ hα Q))

/-- **Nothing connects `X` to the rest: the integral vanishes.** If `𝒜` reads only `X` and is odd under exchange of
the copies, `ℬ` reads only links outside `X`, and no plaquette of `Q` has a link in `X`, the partial swap on `X`
changes the sign of the integrand and preserves the measure. -/
lemma integral_cluster_eq_zero {X : Finset (Site l × Axis)} {Y : Set (Site l × Axis)}
    {𝒜 ℬ : Doubled g l → ℂ} (h𝒜m : Measurable 𝒜) (hℬm : Measurable ℬ)
    (h𝒜dep : DependsOn₂ (↑X) 𝒜) (h𝒜anti : ∀ z : Doubled g l, 𝒜 z.swap = -𝒜 z)
    (hℬdep : DependsOn₂ Y ℬ) (hXY : ∀ e ∈ X, e ∉ Y)
    (Q : Finset (Site l × Directions)) (hQ : ∀ q ∈ Q, ∀ e ∈ plaqLinks q, e ∉ X) :
    ∫ z, 𝒜 z * ℬ z * (B.weight Q z : ℂ) ∂doubledPrior g l haar = 0 := by
  set H : Doubled g l → ℂ := fun z => 𝒜 z * ℬ z * (B.weight Q z : ℂ) with hH
  have hHm : Measurable H := B.measurable_cluster h𝒜m hℬm Q
  have hsw := measurePreserving_swapOn (l := l) haar X
  have hmap := integral_map (μ := doubledPrior g l haar) hsw.measurable.aemeasurable
    hHm.aestronglyMeasurable
  rw [hsw.map_eq] at hmap
  have hneg : ∀ z, H (swapOn X z) = -H z := by
    intro z
    have h1 : 𝒜 (swapOn X z) = -𝒜 z := by
      rw [apply_swapOn_of_dependsOn h𝒜dep z, h𝒜anti]
    have h2 : ℬ (swapOn X z) = ℬ z := apply_swapOn_of_disjoint hℬdep hXY z
    have h3 : B.weight Q (swapOn X z) = B.weight Q z := by
      unfold weight
      refine Finset.prod_congr rfl fun q hq => ?_
      refine B.dw_congr q fun e he => ?_
      have hne : e ∉ X := hQ q hq e he
      simp [swapOn, hne]
    show 𝒜 (swapOn X z) * ℬ (swapOn X z) * (B.weight Q (swapOn X z) : ℂ)
      = -(𝒜 z * ℬ z * (B.weight Q z : ℂ))
    rw [h1, h2, h3]
    ring
  have hself : ∫ z, H z ∂doubledPrior g l haar = -∫ z, H z ∂doubledPrior g l haar := by
    conv_lhs => rw [hmap]
    simp_rw [hneg]
    rw [integral_neg]
  linear_combination (1 / 2 : ℂ) * hself

/-- **The cluster estimate, with a weight.** `ℬ` is dominated by a bounded nonnegative weight `ρ`, and the bound is
in terms of the integral of `ρ` against the weight of `Q`. With a constant `ρ` this is `cluster_bound`; with `ρ` the
weight of further plaquettes it compares two sets of plaquettes. -/
theorem cluster_bound_weighted
    (d : Site l × Axis → ℕ)
    (hd : ∀ p : Site l × Directions, ∀ e ∈ plaqLinks p, ∀ e' ∈ plaqLinks p, d e ≤ d e' + 1)
    (κ : ℕ)
    (hκ : ∀ p : Site l × Directions,
      (Finset.univ.filter fun q : Site l × Directions => ∃ e ∈ plaqLinks q, e ∈ plaqLinks p).card ≤ κ)
    (θ lam : ℝ) (hθ : 1 ≤ θ) (hlam : 0 ≤ lam)
    (hrec : lam + ((B.bound ^ 2) - 1) * θ ^ κ ≤ lam * θ)
    (ℬ : Doubled g l → ℂ) (hℬm : Measurable ℬ) (ρ : Doubled g l → ℝ) (hρm : Measurable ρ) (b : ℝ)
    (hρb : ∀ z, ρ z ≤ b) (hℬρ : ∀ z, ‖ℬ z‖ ≤ ρ z)
    (hℬdep : DependsOn₂ {e | d e = 0} ℬ)
    (Q : Finset (Site l × Directions)) :
    ∀ (X : Finset (Site l × Axis)) (m : ℕ) (𝒜 : Doubled g l → ℂ) (α : ℝ),
      Measurable 𝒜 → (∀ z, ‖𝒜 z‖ ≤ α) → DependsOn₂ (↑X) 𝒜 → (∀ z : Doubled g l, 𝒜 z.swap = -𝒜 z) →
      (∀ e ∈ X, m ≤ d e) →
      ‖∫ z, 𝒜 z * ℬ z * (B.weight Q z : ℂ) ∂doubledPrior g l haar‖
        ≤ α * B.weighted haar ρ Q * lam ^ m * θ ^ (touch Q X).card := by
  have hρ0 : ∀ z, 0 ≤ ρ z := fun z => (norm_nonneg _).trans (hℬρ z)
  induction' hn : Q.card using Nat.strong_induction_on with n ih generalizing Q
  intro X m 𝒜 α h𝒜m h𝒜b h𝒜dep h𝒜anti hXm
  have z₀ : Doubled g l := (fun _ => 1, fun _ => 1)
  have hα : 0 ≤ α := (norm_nonneg _).trans (h𝒜b z₀)
  have hN : 0 ≤ B.weighted haar ρ Q := B.weighted_nonneg haar hρ0 Q
  have hθ0 : 0 ≤ θ := zero_le_one.trans hθ
  rcases Nat.eq_zero_or_pos m with hm | hm
  · -- no decay claimed
    subst hm
    have hθu : 1 ≤ θ ^ (touch Q X).card := one_le_pow₀ hθ
    calc ‖∫ z, 𝒜 z * ℬ z * (B.weight Q z : ℂ) ∂doubledPrior g l haar‖
        ≤ α * B.weighted haar ρ Q := B.norm_integral_cluster_le haar hρm hρ0 hρb h𝒜b hℬρ hα Q
      _ ≤ α * B.weighted haar ρ Q * lam ^ 0 * θ ^ (touch Q X).card := by
          rw [pow_zero, mul_one]
          exact le_mul_of_one_le_right (mul_nonneg hα hN) hθu
  rcases (touch Q X).eq_empty_or_nonempty with hu | ⟨p, hp⟩
  · -- no plaquette of `Q` on `X`: the integral vanishes
    have hzero := B.integral_cluster_eq_zero haar h𝒜m hℬm h𝒜dep h𝒜anti hℬdep
      (fun e he (h0 : d e = 0) => by
        have := hXm e he
        omega) Q
      (fun q hq e he heX => by
        have hmem : q ∈ touch Q X := Finset.mem_filter.mpr ⟨hq, e, he, heX⟩
        rw [hu] at hmem
        simp at hmem)
    rw [hzero, norm_zero]
    positivity
  · -- remove a plaquette `p` of `Q` that touches `X`
    obtain ⟨hpQ, e₀, he₀p, he₀X⟩ := Finset.mem_filter.mp hp
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hcard : (Q.erase p).card < n := by
      rw [← hn]
      exact Finset.card_erase_lt_of_mem hpQ
    have hδ0 : 0 ≤ (B.bound ^ 2) - 1 := sub_nonneg.mpr B.one_le_bound_sq
    -- the observable carrying the activity of `p`
    set 𝒜' : Doubled g l → ℂ := fun z => 𝒜 z * ((B.dw p z - 1 : ℝ) : ℂ) with h𝒜'
    have h𝒜'm : Measurable 𝒜' :=
      h𝒜m.mul (Complex.measurable_ofReal.comp ((B.measurable_dw p).sub_const 1))
    have h𝒜'b : ∀ z, ‖𝒜' z‖ ≤ α * ((B.bound ^ 2) - 1) := fun z => by
      have h1 : 0 ≤ B.dw p z - 1 := sub_nonneg.mpr (B.one_le_dw p z)
      show ‖𝒜 z * ((B.dw p z - 1 : ℝ) : ℂ)‖ ≤ α * ((B.bound ^ 2) - 1)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1]
      exact mul_le_mul (h𝒜b z) (sub_le_sub_right (B.dw_le p z) 1) h1 hα
    have h𝒜'dep : DependsOn₂ (↑(X ∪ plaqLinks p)) 𝒜' := fun z w h => by
      have h1 : 𝒜 z = 𝒜 w := h𝒜dep z w fun e he => h e (by simp [Finset.mem_coe.mp he])
      have h2 : B.dw p z = B.dw p w := B.dw_congr p fun e he => h e (by simp [he])
      show 𝒜 z * ((B.dw p z - 1 : ℝ) : ℂ) = 𝒜 w * ((B.dw p w - 1 : ℝ) : ℂ)
      rw [h1, h2]
    have h𝒜'anti : ∀ z : Doubled g l, 𝒜' z.swap = -𝒜' z := fun z => by
      show 𝒜 z.swap * ((B.dw p z.swap - 1 : ℝ) : ℂ) = -(𝒜 z * ((B.dw p z - 1 : ℝ) : ℂ))
      rw [h𝒜anti, B.dw_swap]
      ring
    have hXm' : ∀ e ∈ X ∪ plaqLinks p, m' ≤ d e := fun e he => by
      rcases Finset.mem_union.mp he with h | h
      · have := hXm e h
        omega
      · have h1 := hXm e₀ he₀X
        have h2 := hd p e₀ he₀p e h
        omega
    -- the weight of `p` is `1 + (dw − 1)`
    have hsplit : ∫ z, 𝒜 z * ℬ z * (B.weight Q z : ℂ) ∂doubledPrior g l haar
        = ∫ z, 𝒜 z * ℬ z * (B.weight (Q.erase p) z : ℂ) ∂doubledPrior g l haar
          + ∫ z, 𝒜' z * ℬ z * (B.weight (Q.erase p) z : ℂ) ∂doubledPrior g l haar := by
      rw [← integral_add (B.integrable_cluster haar h𝒜m hℬm hρm hρ0 hρb h𝒜b hℬρ hα (Q.erase p))
        (B.integrable_cluster haar h𝒜'm hℬm hρm hρ0 hρb h𝒜'b hℬρ (mul_nonneg hα hδ0) (Q.erase p))]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show 𝒜 z * ℬ z * (B.weight Q z : ℂ)
        = 𝒜 z * ℬ z * (B.weight (Q.erase p) z : ℂ)
          + 𝒜 z * ((B.dw p z - 1 : ℝ) : ℂ) * ℬ z * (B.weight (Q.erase p) z : ℂ)
      rw [B.weight_erase hpQ z]
      push_cast
      ring
    have ih1 := ih (Q.erase p).card hcard (Q.erase p) rfl X (m' + 1) 𝒜 α h𝒜m h𝒜b h𝒜dep h𝒜anti hXm
    have ih2 := ih (Q.erase p).card hcard (Q.erase p) rfl (X ∪ plaqLinks p) m' 𝒜'
      (α * ((B.bound ^ 2) - 1)) h𝒜'm h𝒜'b h𝒜'dep h𝒜'anti hXm'
    -- the counts of plaquettes
    have hc1 : (touch (Q.erase p) X).card + 1 = (touch Q X).card := by
      rw [touch_erase, Finset.card_erase_of_mem hp]
      have : 0 < (touch Q X).card := Finset.card_pos.mpr ⟨p, hp⟩
      omega
    have hc2 : (touch (Q.erase p) (X ∪ plaqLinks p)).card ≤ (touch (Q.erase p) X).card + κ := by
      have hsub : touch (Q.erase p) (X ∪ plaqLinks p) ⊆ touch (Q.erase p) X
          ∪ (Finset.univ.filter fun q : Site l × Directions =>
              ∃ e ∈ plaqLinks q, e ∈ plaqLinks p) := by
        intro q hq
        obtain ⟨hqQ, e, he, heX⟩ := Finset.mem_filter.mp hq
        rcases Finset.mem_union.mp heX with h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqQ, e, he, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, h⟩)
      exact (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (hκ p) _))
    rw [hsplit, ← hc1]
    calc ‖∫ z, 𝒜 z * ℬ z * (B.weight (Q.erase p) z : ℂ) ∂doubledPrior g l haar
          + ∫ z, 𝒜' z * ℬ z * (B.weight (Q.erase p) z : ℂ) ∂doubledPrior g l haar‖
        ≤ ‖∫ z, 𝒜 z * ℬ z * (B.weight (Q.erase p) z : ℂ) ∂doubledPrior g l haar‖
          + ‖∫ z, 𝒜' z * ℬ z * (B.weight (Q.erase p) z : ℂ) ∂doubledPrior g l haar‖ :=
          norm_add_le _ _
      _ ≤ α * B.weighted haar ρ (Q.erase p) * lam ^ (m' + 1) * θ ^ (touch (Q.erase p) X).card
          + α * ((B.bound ^ 2) - 1) * B.weighted haar ρ (Q.erase p) * lam ^ m'
            * θ ^ (touch (Q.erase p) (X ∪ plaqLinks p)).card := add_le_add ih1 ih2
      _ ≤ α * B.weighted haar ρ Q * lam ^ (m' + 1) * θ ^ ((touch (Q.erase p) X).card + 1) :=
          cluster_arith hα (B.weighted_nonneg haar hρ0 _)
            (B.weighted_erase_le haar hρm hρ0 hρb hpQ) hlam hθ hδ0 hrec hc2

/-- **The cluster estimate.** -/
theorem cluster_bound
    (d : Site l × Axis → ℕ)
    (hd : ∀ p : Site l × Directions, ∀ e ∈ plaqLinks p, ∀ e' ∈ plaqLinks p, d e ≤ d e' + 1)
    (κ : ℕ)
    (hκ : ∀ p : Site l × Directions,
      (Finset.univ.filter fun q : Site l × Directions => ∃ e ∈ plaqLinks q, e ∈ plaqLinks p).card ≤ κ)
    (θ lam : ℝ) (hθ : 1 ≤ θ) (hlam : 0 ≤ lam)
    (hrec : lam + ((B.bound ^ 2) - 1) * θ ^ κ ≤ lam * θ)
    (ℬ : Doubled g l → ℂ) (hℬm : Measurable ℬ) (b : ℝ) (hℬb : ∀ z, ‖ℬ z‖ ≤ b)
    (hℬdep : DependsOn₂ {e | d e = 0} ℬ)
    (Q : Finset (Site l × Directions)) :
    ∀ (X : Finset (Site l × Axis)) (m : ℕ) (𝒜 : Doubled g l → ℂ) (α : ℝ),
      Measurable 𝒜 → (∀ z, ‖𝒜 z‖ ≤ α) → DependsOn₂ (↑X) 𝒜 → (∀ z : Doubled g l, 𝒜 z.swap = -𝒜 z) →
      (∀ e ∈ X, m ≤ d e) →
      ‖∫ z, 𝒜 z * ℬ z * (B.weight Q z : ℂ) ∂doubledPrior g l haar‖
        ≤ α * b * B.total haar Q * lam ^ m * θ ^ (touch Q X).card := by
  intro X m 𝒜 α h𝒜m h𝒜b h𝒜dep h𝒜anti hXm
  have h := B.cluster_bound_weighted haar d hd κ hκ θ lam hθ hlam hrec ℬ hℬm (fun _ => b)
    measurable_const b (fun _ => le_refl b) hℬb hℬdep Q X m 𝒜 α h𝒜m h𝒜b h𝒜dep h𝒜anti hXm
  have hW : B.weighted haar (fun _ : Doubled g l => b) Q = b * B.total haar Q := by
    unfold weighted total
    rw [integral_const_mul]
  rw [hW] at h
  calc ‖∫ z, 𝒜 z * ℬ z * (B.weight Q z : ℂ) ∂doubledPrior g l haar‖
      ≤ α * (b * B.total haar Q) * lam ^ m * θ ^ (touch Q X).card := h
    _ = α * b * B.total haar Q * lam ^ m * θ ^ (touch Q X).card := by ring


end

end PlaqActivity

end YangMills
