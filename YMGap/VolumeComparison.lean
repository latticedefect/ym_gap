import YMGap.Clustering

/-!
# A local expectation does not feel distant plaquettes (2026-11-14)

For a set `Q` of plaquettes of the lattice, let `⟨A⟩_Q` be the expectation with only the plaquettes of `Q` in the
action. This file compares two such expectations, `Q ⊆ Q'`, for an observable far from the plaquettes of `Q' \ Q`.
With `Q'` all plaquettes this is the dependence of the submission's lattice law on its distant part.

## What is here

* `boostOn β Q U`, `partOn`, `gibbsMean β haar Q A`: the weight of `Q`, its integral, and the expectation `⟨A⟩_Q`.
* `gibbsMean_univ`: with all plaquettes, `⟨A⟩_Q` is the expectation under `wilsonLaw`.
* `gibbsMean_sub_le`: **`‖⟨A⟩_{Q'} − ⟨A⟩_Q‖ ≤ 2 ‖A‖ λᵐ θ^{#plaquettes of Q on X}`** when `A` reads a finite set `X` of
  links at distance at least `m`, in a potential that vanishes on the links of the plaquettes of `Q' \ Q` and changes
  by at most one across a plaquette.

The proof is the cluster estimate with a weight: in two copies,
`⟨A⟩_{Q'} − ⟨A⟩_Q = ∫∫ (A(U) − A(U')) · weight_{Q' \ Q}(U) · weight_Q(U) weight_Q(U') / (Z_{Q'} Z_Q)`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory
open scoped BigOperators

variable {g : GaugeGroup} {l : ℕ+}

/-- The boosted weight of the plaquettes of `Q`. -/
def boostOn (β : ℝ) (Q : Finset (Site l × Directions)) (U : Configuration g l) : ℝ :=
  ∏ p ∈ Q, boost β U p

lemma boostOn_pos (β : ℝ) (Q : Finset (Site l × Directions)) (U : Configuration g l) :
    0 < boostOn β Q U :=
  Finset.prod_pos fun p _ => boost_pos β U p

lemma one_le_boostOn (β : ℝ) (Q : Finset (Site l × Directions)) (U : Configuration g l) :
    1 ≤ boostOn β Q U := by
  have h := Finset.prod_le_prod (s := Q) (f := fun _ => (1 : ℝ)) (g := fun p => boost β U p)
    (fun _ _ => zero_le_one) (fun p _ => one_le_boost β U p)
  simpa [boostOn] using h

lemma boostOn_le (β : ℝ) (Q : Finset (Site l × Directions)) (U : Configuration g l) :
    boostOn β Q U ≤ Real.exp (2 * |β|) ^ Q.card := by
  unfold boostOn
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod (fun p _ => (boost_pos β U p).le) fun p _ => boost_le β U p

lemma measurable_boostOn (β : ℝ) (Q : Finset (Site l × Directions)) :
    Measurable (boostOn (g := g) β Q) :=
  Finset.measurable_prod _ fun p _ => measurable_boost β p

lemma boostOn_sdiff_mul (β : ℝ) {Q Q' : Finset (Site l × Directions)} (h : Q ⊆ Q')
    (U : Configuration g l) : boostOn β (Q' \ Q) U * boostOn β Q U = boostOn β Q' U :=
  Finset.prod_sdiff h

lemma boostOn_congr (β : ℝ) (Q : Finset (Site l × Directions)) {U V : Configuration g l}
    (h : ∀ p ∈ Q, ∀ e ∈ plaqLinks p, U e = V e) : boostOn β Q U = boostOn β Q V :=
  Finset.prod_congr rfl fun p hp => boost_congr β p (h p hp)

lemma clusterWeight_eq_boostOn (β : ℝ) (Q : Finset (Site l × Directions)) (z : Doubled g l) :
    clusterWeight β Q z = boostOn β Q z.1 * boostOn β Q z.2 :=
  Finset.prod_mul_distrib

section

variable (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ)

local notation "μ₀" => (Measure.pi fun _ : Site l × Axis => haar)

lemma integrable_boostOn (Q : Finset (Site l × Directions)) :
    Integrable (boostOn (g := g) β Q) μ₀ :=
  Integrable.of_bound (measurable_boostOn β Q).aestronglyMeasurable
    (Real.exp (2 * |β|) ^ Q.card) (ae_of_all _ fun U => by
      rw [Real.norm_of_nonneg (boostOn_pos β Q U).le]
      exact boostOn_le β Q U)

/-- The integral of the weight of `Q`. -/
def partOn (β : ℝ) (haar : Measure g.image) (Q : Finset (Site l × Directions)) : ℝ :=
  ∫ U : Configuration g l, boostOn β Q U ∂(Measure.pi fun _ : Site l × Axis => haar)

lemma partOn_pos (Q : Finset (Site l × Directions)) : 0 < partOn β haar Q := by
  have h := integral_mono (μ := μ₀) (integrable_const (1 : ℝ)) (integrable_boostOn haar β Q)
    fun U : Configuration g l => one_le_boostOn β Q U
  have h1 : (1 : ℝ) ≤ partOn β haar Q := by simpa [partOn] using h
  exact zero_lt_one.trans_le h1

lemma integrable_boostOn_mul (Q : Finset (Site l × Directions)) {H : Configuration g l → ℂ}
    (hH : Measurable H) {c : ℝ} (hc : ∀ U, ‖H U‖ ≤ c) :
    Integrable (fun U : Configuration g l => (boostOn β Q U : ℂ) * H U) μ₀ :=
  Integrable.of_bound
    ((Complex.measurable_ofReal.comp (measurable_boostOn β Q)).mul hH).aestronglyMeasurable
    (Real.exp (2 * |β|) ^ Q.card * c) (ae_of_all _ fun U => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (boostOn_pos β Q U).le]
      exact mul_le_mul (boostOn_le β Q U) (hc U) (norm_nonneg _) (by positivity))

/-- The expectation with only the plaquettes of `Q` in the action. -/
def gibbsMean (β : ℝ) (haar : Measure g.image) (Q : Finset (Site l × Directions))
    (A : Configuration g l → ℂ) : ℂ :=
  (∫ U : Configuration g l, (boostOn β Q U : ℂ) * A U ∂(Measure.pi fun _ : Site l × Axis => haar))
    / (partOn β haar Q : ℂ)

/-- With all plaquettes, it is the expectation under `wilsonLaw`. -/
lemma gibbsMean_univ (A : Configuration g l → ℂ) :
    gibbsMean β haar Finset.univ A = ∫ U : Configuration g l, A U ∂wilsonLaw g l β haar :=
  (integral_wilsonLaw_eq_boost haar β A).symm

/-- **A local expectation does not feel distant plaquettes.** Let `Q ⊆ Q'`, and let `d` be a potential on the links
that changes by at most one across a plaquette and vanishes on the links of the plaquettes of `Q' \ Q`. If `A` reads
only a finite set `X` of links with `d ≥ m`, then

  `‖⟨A⟩_{Q'} − ⟨A⟩_Q‖ ≤ 2 · cA · λᵐ · θ^{#plaquettes of Q with a link in X}`. -/
theorem gibbsMean_sub_le
    (d : Site l × Axis → ℕ)
    (hd : ∀ p : Site l × Directions, ∀ e ∈ plaqLinks p, ∀ e' ∈ plaqLinks p, d e ≤ d e' + 1)
    (κ : ℕ)
    (hκ : ∀ p : Site l × Directions,
      (Finset.univ.filter fun q : Site l × Directions => ∃ e ∈ plaqLinks q, e ∈ plaqLinks p).card ≤ κ)
    (θ lam : ℝ) (hθ : 1 ≤ θ) (hlam : 0 ≤ lam)
    (hrec : lam + (Real.exp (4 * |β|) - 1) * θ ^ κ ≤ lam * θ)
    (Q Q' : Finset (Site l × Directions)) (hQ : Q ⊆ Q')
    (hout : ∀ p ∈ Q' \ Q, ∀ e ∈ plaqLinks p, d e = 0)
    (X : Finset (Site l × Axis)) (m : ℕ) (hX : ∀ e ∈ X, m ≤ d e)
    (A : Configuration g l → ℂ) (hA : Measurable A) (cA : ℝ) (hAb : ∀ U, ‖A U‖ ≤ cA)
    (hAdep : ∀ U V : Configuration g l, (∀ e ∈ X, U e = V e) → A U = A V) :
    ‖gibbsMean β haar Q' A - gibbsMean β haar Q A‖ ≤ 2 * cA * lam ^ m * θ ^ (touch Q X).card := by
  have hcA : 0 ≤ cA := (norm_nonneg _).trans (hAb fun _ => 1)
  have hZ : 0 < partOn β haar Q := partOn_pos haar β Q
  have hZ' : 0 < partOn β haar Q' := partOn_pos haar β Q'
  -- the cluster estimate with the weight of `Q' \ Q` in the first copy
  have key := cluster_bound_weighted haar β d hd κ hκ θ lam hθ hlam hrec
    (fun z : Doubled g l => ((boostOn β (Q' \ Q) z.1 : ℝ) : ℂ))
    (Complex.measurable_ofReal.comp ((measurable_boostOn β (Q' \ Q)).comp measurable_fst))
    (fun z : Doubled g l => boostOn β (Q' \ Q) z.1)
    ((measurable_boostOn β (Q' \ Q)).comp measurable_fst)
    (Real.exp (2 * |β|) ^ (Q' \ Q).card) (fun z => boostOn_le β (Q' \ Q) z.1)
    (fun z => by rw [Complex.norm_real, Real.norm_of_nonneg (boostOn_pos β (Q' \ Q) z.1).le])
    (fun z w h => by
      show ((boostOn β (Q' \ Q) z.1 : ℝ) : ℂ) = ((boostOn β (Q' \ Q) w.1 : ℝ) : ℂ)
      rw [boostOn_congr β (Q' \ Q) fun p hp e he => (h e (hout p hp e he)).1])
    Q X m (fun z : Doubled g l => A z.1 - A z.2) (2 * cA)
    ((hA.comp measurable_fst).sub (hA.comp measurable_snd))
    (fun z => (norm_sub_le _ _).trans (by linarith [hAb z.1, hAb z.2]))
    (fun z w h => by
      show A z.1 - A z.2 = A w.1 - A w.2
      rw [hAdep z.1 w.1 fun e he => (h e (Finset.mem_coe.mpr he)).1,
        hAdep z.2 w.2 fun e he => (h e (Finset.mem_coe.mpr he)).2])
    (fun z => by
      show A z.swap.1 - A z.swap.2 = -(A z.1 - A z.2)
      simp)
    hX
  -- the weighted integral is `Z_{Q'} · Z_Q`
  have hW : weightedNorm β haar (fun z : Doubled g l => boostOn β (Q' \ Q) z.1) Q
      = partOn β haar Q' * partOn β haar Q := by
    unfold weightedNorm partOn doubledPrior
    have hpt : ∀ z : Doubled g l, boostOn β (Q' \ Q) z.1 * clusterWeight β Q z
        = boostOn β Q' z.1 * boostOn β Q z.2 := by
      intro z
      rw [clusterWeight_eq_boostOn, ← boostOn_sdiff_mul β hQ z.1]
      ring
    simp_rw [hpt]
    exact integral_prod_mul _ _
  -- the doubled integral is `n_{Q'}(A) · Z_Q − Z_{Q'} · n_Q(A)`
  have i1 : Integrable (fun U : Configuration g l => (boostOn β Q' U : ℂ) * A U) μ₀ :=
    integrable_boostOn_mul haar β Q' hA hAb
  have i2 : Integrable (fun U : Configuration g l => (boostOn β Q U : ℂ)) μ₀ :=
    (integrable_boostOn haar β Q).ofReal
  have i3 : Integrable (fun U : Configuration g l => (boostOn β Q' U : ℂ)) μ₀ :=
    (integrable_boostOn haar β Q').ofReal
  have i4 : Integrable (fun U : Configuration g l => (boostOn β Q U : ℂ) * A U) μ₀ :=
    integrable_boostOn_mul haar β Q hA hAb
  have h1 : Integrable (fun z : Doubled g l =>
      ((boostOn β Q' z.1 : ℂ) * A z.1) * (boostOn β Q z.2 : ℂ)) (Measure.prod μ₀ μ₀) :=
    i1.mul_prod i2
  have h2 : Integrable (fun z : Doubled g l =>
      (boostOn β Q' z.1 : ℂ) * ((boostOn β Q z.2 : ℂ) * A z.2)) (Measure.prod μ₀ μ₀) :=
    i3.mul_prod i4
  have hI : ∫ z : Doubled g l, (A z.1 - A z.2) * ((boostOn β (Q' \ Q) z.1 : ℝ) : ℂ)
        * (clusterWeight β Q z : ℂ) ∂doubledPrior g l haar
      = (∫ U : Configuration g l, (boostOn β Q' U : ℂ) * A U ∂μ₀) * (partOn β haar Q : ℂ)
        - (partOn β haar Q' : ℂ) * ∫ U : Configuration g l, (boostOn β Q U : ℂ) * A U ∂μ₀ := by
    have hpt : ∀ z : Doubled g l, (A z.1 - A z.2) * ((boostOn β (Q' \ Q) z.1 : ℝ) : ℂ)
          * (clusterWeight β Q z : ℂ)
        = ((boostOn β Q' z.1 : ℂ) * A z.1) * (boostOn β Q z.2 : ℂ)
          - (boostOn β Q' z.1 : ℂ) * ((boostOn β Q z.2 : ℂ) * A z.2) := by
      intro z
      rw [clusterWeight_eq_boostOn, ← boostOn_sdiff_mul β hQ z.1]
      push_cast
      ring
    have e2 : ∫ U : Configuration g l, (boostOn β Q U : ℂ) ∂μ₀ = (partOn β haar Q : ℂ) := by
      unfold partOn
      exact integral_complex_ofReal
    have e3 : ∫ U : Configuration g l, (boostOn β Q' U : ℂ) ∂μ₀ = (partOn β haar Q' : ℂ) := by
      unfold partOn
      exact integral_complex_ofReal
    unfold doubledPrior
    simp_rw [hpt]
    rw [integral_sub h1 h2,
      integral_prod_mul (fun U : Configuration g l => (boostOn β Q' U : ℂ) * A U)
        (fun U : Configuration g l => (boostOn β Q U : ℂ)),
      integral_prod_mul (fun U : Configuration g l => (boostOn β Q' U : ℂ))
        (fun U : Configuration g l => (boostOn β Q U : ℂ) * A U), e2, e3]
  rw [hI, hW] at key
  -- divide by `Z_{Q'} · Z_Q`
  unfold gibbsMean
  set n' : ℂ := ∫ U : Configuration g l, (boostOn β Q' U : ℂ) * A U ∂μ₀ with hn'
  set n : ℂ := ∫ U : Configuration g l, (boostOn β Q U : ℂ) * A U ∂μ₀ with hn
  have hZc : (partOn β haar Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ.ne'
  have hZc' : (partOn β haar Q' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ'.ne'
  have hdiff : n' / (partOn β haar Q' : ℂ) - n / (partOn β haar Q : ℂ)
      = (n' * (partOn β haar Q : ℂ) - (partOn β haar Q' : ℂ) * n)
        / ((partOn β haar Q' * partOn β haar Q : ℝ) : ℂ) := by
    push_cast
    field_simp
  have hden : (0 : ℝ) < partOn β haar Q' * partOn β haar Q := mul_pos hZ' hZ
  rw [hdiff, norm_div, Complex.norm_real, Real.norm_of_nonneg hden.le, div_le_iff₀ hden]
  calc ‖n' * (partOn β haar Q : ℂ) - (partOn β haar Q' : ℂ) * n‖
      ≤ 2 * cA * (partOn β haar Q' * partOn β haar Q) * lam ^ m * θ ^ (touch Q X).card := key
    _ = 2 * cA * lam ^ m * θ ^ (touch Q X).card * (partOn β haar Q' * partOn β haar Q) := by ring

end

end YangMills
