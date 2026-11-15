import YMGap.ClusterBound
import YMGap.Translation

/-!
# Exponential clustering of the submission's lattice law at strong coupling (2026-11-14)

The covariance of two observables under `wilsonLaw` is an integral over two copies,

  `⟨A B⟩ − ⟨A⟩⟨B⟩ = ½ ∫∫ (A(U) − A(U')) (B(U) − B(U')) · weight(U) weight(U') / Z²`,

and the cluster estimate of `ClusterBound.lean` bounds that integral. The result is a bound on the covariance that
decays exponentially in the distance between the observables and does not depend on the size of the lattice.

## What is here

* `boostProd`, `boostNorm`: the product of the boosted plaquette weights and its integral.
* `integral_wilsonLaw_eq_boost`: an expectation under `wilsonLaw` as a ratio of boosted integrals.
* `replica_integral`: the doubled integral of `(A − A')(B − B')` in terms of those.
* `covariance_bound`: **the clustering theorem**, for a potential `d` on the links that changes by at most one across
  a plaquette. If `A` reads a finite set `X` of links at distance at least `m`, and `B` reads links at distance zero,
  then `‖⟨A B⟩ − ⟨A⟩⟨B⟩‖ ≤ 2 · ‖A‖ · ‖B‖ · λᵐ · θ^{#plaquettes on X}`, whenever `λ + (e^{4|β|} − 1) θ^κ ≤ λ θ`.

The potential, the constant `κ` and the count of plaquettes on `X` are made concrete in `PlaquetteCount.lean` and
`TimeClustering.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory
open scoped BigOperators

variable {g : GaugeGroup} {l : ℕ+}

/-! ## The boosted weight of a configuration -/

/-- The product of the boosted weights of all plaquettes. -/
def boostProd (β : ℝ) (U : Configuration g l) : ℝ := ∏ p : Site l × Directions, boost β U p

lemma boostProd_pos (β : ℝ) (U : Configuration g l) : 0 < boostProd β U :=
  Finset.prod_pos fun p _ => boost_pos β U p

lemma one_le_boostProd (β : ℝ) (U : Configuration g l) : 1 ≤ boostProd β U := by
  have h := Finset.prod_le_prod (s := (Finset.univ : Finset (Site l × Directions)))
    (f := fun _ => (1 : ℝ)) (g := fun p => boost β U p) (fun _ _ => zero_le_one)
    (fun p _ => one_le_boost β U p)
  simpa [boostProd] using h

lemma boostProd_le (β : ℝ) (U : Configuration g l) :
    boostProd β U ≤ Real.exp (2 * |β|) ^ Fintype.card (Site l × Directions) := by
  unfold boostProd
  rw [← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun p _ => (boost_pos β U p).le) fun p _ => boost_le β U p

lemma measurable_boostProd (β : ℝ) : Measurable (boostProd (g := g) (l := l) β) :=
  Finset.measurable_prod _ fun p _ => measurable_boost β p

/-- The boosted weight is the Wilson weight times a constant. -/
lemma boostProd_eq (β : ℝ) (U : Configuration g l) :
    boostProd β U
      = Real.exp (2 * max β 0 * (Fintype.card (Site l × Directions) : ℝ))
        * Real.exp (-β * wilsonEnergy U) := by
  unfold boostProd boost
  rw [← Real.exp_sum, ← Real.exp_add, wilsonEnergy_eq_sum_plaqTerm, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, ← Finset.mul_sum, nsmul_eq_mul]
  congr 1
  ring

section

variable (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ)

local notation "μ₀" => (Measure.pi fun _ : Site l × Axis => haar)

lemma integrable_boostProd : Integrable (boostProd (g := g) (l := l) β) μ₀ :=
  Integrable.of_bound (measurable_boostProd β).aestronglyMeasurable
    (Real.exp (2 * |β|) ^ Fintype.card (Site l × Directions)) (ae_of_all _ fun U => by
      rw [Real.norm_of_nonneg (boostProd_pos β U).le]
      exact boostProd_le β U)

/-- The integral of the boosted weight. -/
def boostNorm (β : ℝ) (haar : Measure g.image) : ℝ :=
  ∫ U : Configuration g l, boostProd β U ∂(Measure.pi fun _ : Site l × Axis => haar)

lemma boostNorm_pos : 0 < boostNorm (l := l) β haar := by
  have h := integral_mono (μ := μ₀) (integrable_const (1 : ℝ)) (integrable_boostProd haar β)
    fun U : Configuration g l => one_le_boostProd β U
  have h1 : (1 : ℝ) ≤ boostNorm (l := l) β haar := by simpa [boostNorm] using h
  exact zero_lt_one.trans_le h1

lemma integrable_boost_mul {H : Configuration g l → ℂ} (hH : Measurable H) {c : ℝ}
    (hc : ∀ U, ‖H U‖ ≤ c) :
    Integrable (fun U : Configuration g l => (boostProd β U : ℂ) * H U) μ₀ :=
  Integrable.of_bound
    ((Complex.measurable_ofReal.comp (measurable_boostProd β)).mul hH).aestronglyMeasurable
    (Real.exp (2 * |β|) ^ Fintype.card (Site l × Directions) * c) (ae_of_all _ fun U => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (boostProd_pos β U).le]
      exact mul_le_mul (boostProd_le β U) (hc U) (norm_nonneg _) (by positivity))

/-- **An expectation under `wilsonLaw` as a ratio of boosted integrals.** -/
theorem integral_wilsonLaw_eq_boost (H : Configuration g l → ℂ) :
    ∫ U : Configuration g l, H U ∂wilsonLaw g l β haar
      = (∫ U : Configuration g l, (boostProd β U : ℂ) * H U ∂μ₀) / (boostNorm (l := l) β haar : ℂ) := by
  rw [integral_wilsonLaw_eq]
  have hZ : boostNorm (l := l) β haar
      = Real.exp (2 * max β 0 * (Fintype.card (Site l × Directions) : ℝ))
        * ∫ V : Configuration g l, Real.exp (-β * wilsonEnergy V) ∂μ₀ := by
    unfold boostNorm
    simp_rw [boostProd_eq]
    rw [integral_const_mul]
  have hpt : ∀ U : Configuration g l,
      Real.exp (-β * wilsonEnergy U) / ∫ V : Configuration g l, Real.exp (-β * wilsonEnergy V) ∂μ₀
        = boostProd β U / boostNorm (l := l) β haar := by
    intro U
    rw [hZ, boostProd_eq, mul_div_mul_left _ _ (Real.exp_ne_zero _)]
  simp_rw [hpt]
  rw [div_eq_inv_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  show ((boostProd β U / boostNorm (l := l) β haar : ℝ) : ℂ) * H U
    = (boostNorm (l := l) β haar : ℂ)⁻¹ * ((boostProd β U : ℂ) * H U)
  push_cast
  ring

/-! ## Two copies -/

lemma clusterWeight_univ (z : Doubled g l) :
    clusterWeight β Finset.univ z = boostProd β z.1 * boostProd β z.2 :=
  Finset.prod_mul_distrib

lemma clusterNorm_univ :
    clusterNorm (l := l) β haar Finset.univ = boostNorm (l := l) β haar * boostNorm (l := l) β haar := by
  unfold clusterNorm boostNorm doubledPrior
  simp_rw [clusterWeight_univ]
  exact integral_prod_mul _ _

/-- **The doubled integral of `(A − A')(B − B')`.** -/
theorem replica_integral {A B : Configuration g l → ℂ} (hA : Measurable A) (hB : Measurable B)
    {cA cB : ℝ} (hAb : ∀ U, ‖A U‖ ≤ cA) (hBb : ∀ U, ‖B U‖ ≤ cB) :
    ∫ z : Doubled g l, (A z.1 - A z.2) * (B z.1 - B z.2) * (clusterWeight β Finset.univ z : ℂ)
        ∂doubledPrior g l haar
      = 2 * ((∫ U : Configuration g l, (boostProd β U : ℂ) * (A U * B U) ∂μ₀)
              * (boostNorm (l := l) β haar : ℂ)
            - (∫ U : Configuration g l, (boostProd β U : ℂ) * A U ∂μ₀)
              * ∫ U : Configuration g l, (boostProd β U : ℂ) * B U ∂μ₀) := by
  have hcA : 0 ≤ cA := (norm_nonneg _).trans (hAb fun _ => 1)
  have iAB : Integrable (fun U : Configuration g l => (boostProd β U : ℂ) * (A U * B U)) μ₀ :=
    integrable_boost_mul haar β (hA.mul hB) (c := cA * cB) fun U => by
      rw [norm_mul]
      exact mul_le_mul (hAb U) (hBb U) (norm_nonneg _) hcA
  have iA : Integrable (fun U : Configuration g l => (boostProd β U : ℂ) * A U) μ₀ :=
    integrable_boost_mul haar β hA hAb
  have iB : Integrable (fun U : Configuration g l => (boostProd β U : ℂ) * B U) μ₀ :=
    integrable_boost_mul haar β hB hBb
  have i1 : Integrable (fun U : Configuration g l => (boostProd β U : ℂ)) μ₀ :=
    (integrable_boostProd haar β).ofReal
  have h1 : Integrable (fun z : Doubled g l =>
      ((boostProd β z.1 : ℂ) * (A z.1 * B z.1)) * (boostProd β z.2 : ℂ)) (Measure.prod μ₀ μ₀) :=
    iAB.mul_prod i1
  have h2 : Integrable (fun z : Doubled g l =>
      ((boostProd β z.1 : ℂ) * A z.1) * ((boostProd β z.2 : ℂ) * B z.2)) (Measure.prod μ₀ μ₀) :=
    iA.mul_prod iB
  have h3 : Integrable (fun z : Doubled g l =>
      ((boostProd β z.1 : ℂ) * B z.1) * ((boostProd β z.2 : ℂ) * A z.2)) (Measure.prod μ₀ μ₀) :=
    iB.mul_prod iA
  have h4 : Integrable (fun z : Doubled g l =>
      (boostProd β z.1 : ℂ) * ((boostProd β z.2 : ℂ) * (A z.2 * B z.2))) (Measure.prod μ₀ μ₀) :=
    i1.mul_prod iAB
  have h12 : Integrable (fun z : Doubled g l =>
      ((boostProd β z.1 : ℂ) * (A z.1 * B z.1)) * (boostProd β z.2 : ℂ)
        - ((boostProd β z.1 : ℂ) * A z.1) * ((boostProd β z.2 : ℂ) * B z.2)) (Measure.prod μ₀ μ₀) :=
    h1.sub h2
  have h123 : Integrable (fun z : Doubled g l =>
      ((boostProd β z.1 : ℂ) * (A z.1 * B z.1)) * (boostProd β z.2 : ℂ)
        - ((boostProd β z.1 : ℂ) * A z.1) * ((boostProd β z.2 : ℂ) * B z.2)
        - ((boostProd β z.1 : ℂ) * B z.1) * ((boostProd β z.2 : ℂ) * A z.2)) (Measure.prod μ₀ μ₀) :=
    h12.sub h3
  have hpt : ∀ z : Doubled g l,
      (A z.1 - A z.2) * (B z.1 - B z.2) * (clusterWeight β Finset.univ z : ℂ)
        = ((boostProd β z.1 : ℂ) * (A z.1 * B z.1)) * (boostProd β z.2 : ℂ)
          - ((boostProd β z.1 : ℂ) * A z.1) * ((boostProd β z.2 : ℂ) * B z.2)
          - ((boostProd β z.1 : ℂ) * B z.1) * ((boostProd β z.2 : ℂ) * A z.2)
          + (boostProd β z.1 : ℂ) * ((boostProd β z.2 : ℂ) * (A z.2 * B z.2)) := by
    intro z
    rw [clusterWeight_univ]
    push_cast
    ring
  have h1' : ∫ U : Configuration g l, (boostProd β U : ℂ) ∂μ₀ = (boostNorm (l := l) β haar : ℂ) := by
    unfold boostNorm
    exact integral_complex_ofReal
  unfold doubledPrior
  simp_rw [hpt]
  rw [integral_add h123 h4, integral_sub h12 h3, integral_sub h1 h2,
    integral_prod_mul (fun U : Configuration g l => (boostProd β U : ℂ) * (A U * B U))
      (fun U : Configuration g l => (boostProd β U : ℂ)),
    integral_prod_mul (fun U : Configuration g l => (boostProd β U : ℂ) * A U)
      (fun U : Configuration g l => (boostProd β U : ℂ) * B U),
    integral_prod_mul (fun U : Configuration g l => (boostProd β U : ℂ) * B U)
      (fun U : Configuration g l => (boostProd β U : ℂ) * A U),
    integral_prod_mul (fun U : Configuration g l => (boostProd β U : ℂ))
      (fun U : Configuration g l => (boostProd β U : ℂ) * (A U * B U)), h1']
  ring

/-! ## The clustering theorem -/

/-- **Exponential clustering.** Let `d` be a potential on the links that changes by at most one across a plaquette,
let `κ` bound the number of plaquettes meeting a plaquette, and let `λ + (e^{4|β|} − 1) θ^κ ≤ λ θ`. If `A` reads only
a finite set `X` of links with `d ≥ m`, and `B` reads only links with `d = 0`, then

  `‖⟨A B⟩ − ⟨A⟩⟨B⟩‖ ≤ 2 · cA · cB · λᵐ · θ^{#plaquettes with a link in X}`

under `wilsonLaw g l β haar`. Nothing depends on the size `l` of the lattice. -/
theorem covariance_bound
    (d : Site l × Axis → ℕ)
    (hd : ∀ p : Site l × Directions, ∀ e ∈ plaqLinks p, ∀ e' ∈ plaqLinks p, d e ≤ d e' + 1)
    (κ : ℕ)
    (hκ : ∀ p : Site l × Directions,
      (Finset.univ.filter fun q : Site l × Directions => ∃ e ∈ plaqLinks q, e ∈ plaqLinks p).card ≤ κ)
    (θ lam : ℝ) (hθ : 1 ≤ θ) (hlam : 0 ≤ lam)
    (hrec : lam + (Real.exp (4 * |β|) - 1) * θ ^ κ ≤ lam * θ)
    (X : Finset (Site l × Axis)) (m : ℕ) (hX : ∀ e ∈ X, m ≤ d e)
    (A B : Configuration g l → ℂ) (hA : Measurable A) (hB : Measurable B) (cA cB : ℝ)
    (hAb : ∀ U, ‖A U‖ ≤ cA) (hBb : ∀ U, ‖B U‖ ≤ cB)
    (hAdep : ∀ U V : Configuration g l, (∀ e ∈ X, U e = V e) → A U = A V)
    (hBdep : ∀ U V : Configuration g l, (∀ e, d e = 0 → U e = V e) → B U = B V) :
    ‖∫ U : Configuration g l, A U * B U ∂wilsonLaw g l β haar
        - (∫ U : Configuration g l, A U ∂wilsonLaw g l β haar)
          * ∫ U : Configuration g l, B U ∂wilsonLaw g l β haar‖
      ≤ 2 * cA * cB * lam ^ m * θ ^ (touch Finset.univ X).card := by
  have hZpos : 0 < boostNorm (l := l) β haar := boostNorm_pos haar β
  have key := cluster_bound haar β d hd κ hκ θ lam hθ hlam hrec
    (fun z : Doubled g l => B z.1 - B z.2) ((hB.comp measurable_fst).sub (hB.comp measurable_snd))
    (2 * cB) (fun z => (norm_sub_le _ _).trans (by linarith [hBb z.1, hBb z.2]))
    (fun z w h => by
      show B z.1 - B z.2 = B w.1 - B w.2
      rw [hBdep z.1 w.1 fun e he => (h e he).1, hBdep z.2 w.2 fun e he => (h e he).2])
    Finset.univ X m (fun z : Doubled g l => A z.1 - A z.2) (2 * cA)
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
  rw [replica_integral haar β hA hB hAb hBb, clusterNorm_univ] at key
  have eAB := integral_wilsonLaw_eq_boost haar β fun U : Configuration g l => A U * B U
  have eA := integral_wilsonLaw_eq_boost haar β A
  have eB := integral_wilsonLaw_eq_boost haar β B
  rw [eAB, eA, eB]
  set Z : ℝ := boostNorm (l := l) β haar with hZ
  set nAB : ℂ := ∫ U : Configuration g l, (boostProd β U : ℂ) * (A U * B U) ∂μ₀ with hnAB
  set nA : ℂ := ∫ U : Configuration g l, (boostProd β U : ℂ) * A U ∂μ₀ with hnA
  set nB : ℂ := ∫ U : Configuration g l, (boostProd β U : ℂ) * B U ∂μ₀ with hnB
  have hZc : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZpos.ne'
  have hcov : nAB / (Z : ℂ) - nA / (Z : ℂ) * (nB / (Z : ℂ))
      = (2 * (nAB * (Z : ℂ) - nA * nB)) / ((2 * (Z * Z) : ℝ) : ℂ) := by
    push_cast
    field_simp
  have hden : (0 : ℝ) < 2 * (Z * Z) := by positivity
  rw [hcov, norm_div, Complex.norm_real, Real.norm_of_nonneg hden.le, div_le_iff₀ hden]
  calc ‖2 * (nAB * (Z : ℂ) - nA * nB)‖
      ≤ 2 * cA * (2 * cB) * (Z * Z) * lam ^ m * θ ^ (touch Finset.univ X).card := key
    _ = 2 * cA * cB * lam ^ m * θ ^ (touch Finset.univ X).card * (2 * (Z * Z)) := by ring

end

end YangMills
