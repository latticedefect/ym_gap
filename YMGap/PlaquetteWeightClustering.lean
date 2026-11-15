import YMGap.PlaquetteActivity
import YMGap.TimeClustering

/-!
# Exponential clustering for any plaquette weight (2026-11-15)

`Clustering.lean` and `TimeClustering.lean` prove exponential clustering in time for the Wilson weight at strong
coupling, with weight per lattice step `63 (e^{4|β|} − 1)`. This file proves the same for any plaquette activity
(`PlaquetteActivity.lean`) and for any positive bounded weight of the plaquette holonomy, and recovers the Wilson
case.

## What is here

* `PlaqActivity.product`, `partition`, `law`: the measure with density proportional to the product of the
  activities of all plaquettes, against the product of `haar` over the links.
* `PlaqActivity.integral_law`, `replica_integral`, **`PlaqActivity.covariance_bound`**: the clustering theorem for
  a potential on the links, with `bound² − 1` in place of `e^{4|β|} − 1`.
* **`PlaqActivity.time_clustering`**: in the time direction, with the plaquette counts 6 and 21:
  `‖⟨A B⟩ − ⟨A⟩⟨B⟩‖ ≤ 2 ‖A‖ ‖B‖ (63 (bound² − 1))ᵐ (1 + 1/21)^{6|X|}`.
* `PlaquetteWeight g`: a measurable weight `w` of the plaquette holonomy with `0 < lower ≤ w ≤ upper`;
  `plaquetteLaw g l W haar`, the measure with density proportional to `Π_p w(holonomy of p)`.
* **`PlaquetteWeight.time_clustering`**: for `plaquetteLaw`, with weight per step
  `63 ((upper / lower)² − 1)`. It decays when `upper / lower < √(64/63)`.
* `wilsonActivity β`, `wilsonLaw_eq_law`, **`time_clustering_of_activity`**: the Wilson weight is the activity
  `boost β` with bound `e^{2|β|}`, its law is `wilsonLaw`, and the general theorem gives the bound of
  `time_clustering` with `63 (e^{4|β|} − 1)`.

The proofs of the first three items are those of `Clustering.lean` and `TimeClustering.lean` with the Wilson
weight replaced by the activity.

## What is not here

Reflection positivity and the transfer operator for a general plaquette weight. The files after
`TimeClustering.lean` (the Hankel inequalities, the infinite-volume limit, `limit_channel_operator`) are still
stated for the Wilson weight only. No statement about a blocking map: this file says what a plaquette weight has
to satisfy, not that blocking the Wilson weight produces one that does.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory
open scoped BigOperators

variable {g : GaugeGroup} {l : ℕ+}

namespace PlaqActivity

variable (K : PlaqActivity g l)

/-! ## The product of the activities and its law -/

/-- The product of the activities of all plaquettes. -/
def product (U : Configuration g l) : ℝ := ∏ p : Site l × Directions, K.val U p

lemma product_pos (U : Configuration g l) : 0 < K.product U :=
  Finset.prod_pos fun p _ => K.val_pos U p

lemma one_le_product (U : Configuration g l) : 1 ≤ K.product U := by
  have h := Finset.prod_le_prod (s := (Finset.univ : Finset (Site l × Directions)))
    (f := fun _ => (1 : ℝ)) (g := fun p => K.val U p) (fun _ _ => zero_le_one)
    (fun p _ => K.one_le U p)
  simpa [product] using h

lemma product_le (U : Configuration g l) :
    K.product U ≤ K.bound ^ Fintype.card (Site l × Directions) := by
  unfold product
  rw [← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun p _ => (K.val_pos U p).le) fun p _ => K.le_bound U p

lemma measurable_product : Measurable (K.product) :=
  Finset.measurable_prod _ fun p _ => K.measurable p


section

variable (haar : Measure g.image) [IsProbabilityMeasure haar]

local notation "μ₀" => (Measure.pi fun _ : Site l × Axis => haar)

lemma integrable_product : Integrable (K.product) μ₀ :=
  Integrable.of_bound (K.measurable_product).aestronglyMeasurable
    (K.bound ^ Fintype.card (Site l × Directions)) (ae_of_all _ fun U => by
      rw [Real.norm_of_nonneg (K.product_pos U).le]
      exact K.product_le U)

/-- The integral of the product of the activities: the partition function. -/
def partition (haar : Measure g.image) : ℝ :=
  ∫ U : Configuration g l, K.product U ∂(Measure.pi fun _ : Site l × Axis => haar)

lemma partition_pos : 0 < K.partition haar := by
  have h := integral_mono (μ := μ₀) (integrable_const (1 : ℝ)) (K.integrable_product haar)
    fun U : Configuration g l => K.one_le_product U
  have h1 : (1 : ℝ) ≤ K.partition haar := by simpa [partition] using h
  exact zero_lt_one.trans_le h1

lemma integrable_product_mul {H : Configuration g l → ℂ} (hH : Measurable H) {c : ℝ}
    (hc : ∀ U, ‖H U‖ ≤ c) :
    Integrable (fun U : Configuration g l => (K.product U : ℂ) * H U) μ₀ :=
  Integrable.of_bound
    ((Complex.measurable_ofReal.comp (K.measurable_product)).mul hH).aestronglyMeasurable
    (K.bound ^ Fintype.card (Site l × Directions) * c) (ae_of_all _ fun U => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (K.product_pos U).le]
      exact mul_le_mul (K.product_le U) (hc U) (norm_nonneg _)
        (pow_nonneg (zero_le_one.trans K.one_le_bound) _))


/-- **The law of a plaquette activity**: density proportional to the product of the activities of all plaquettes,
against the product of `haar` over the links. -/
def law (haar : Measure g.image) : Measure (Configuration g l) :=
  (Measure.pi fun _ : Site l × Axis => haar).withDensity fun U =>
    ENNReal.ofReal (K.product U / K.partition haar)

/-- **An expectation under the law as a ratio of integrals against the product measure.** -/
theorem integral_law (H : Configuration g l → ℂ) :
    ∫ U : Configuration g l, H U ∂K.law haar
      = (∫ U : Configuration g l, (K.product U : ℂ) * H U ∂μ₀) / (K.partition haar : ℂ) := by
  have hZ := K.partition_pos haar
  have hdens : Measurable fun U : Configuration g l =>
      ENNReal.ofReal (K.product U / K.partition haar) :=
    (K.measurable_product.div_const _).ennreal_ofReal
  unfold law
  rw [integral_withDensity_eq_integral_toReal_smul hdens (ae_of_all _ fun U => ENNReal.ofReal_lt_top),
    div_eq_inv_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  show (ENNReal.ofReal (K.product U / K.partition haar)).toReal • H U
    = (K.partition haar : ℂ)⁻¹ * ((K.product U : ℂ) * H U)
  rw [ENNReal.toReal_ofReal (div_nonneg (K.product_pos U).le hZ.le), Complex.real_smul]
  push_cast
  ring

/-! ## Two copies -/

lemma weight_univ (z : Doubled g l) :
    K.weight Finset.univ z = K.product z.1 * K.product z.2 :=
  Finset.prod_mul_distrib

lemma total_univ :
    K.total haar Finset.univ = K.partition haar * K.partition haar := by
  unfold total partition doubledPrior
  simp_rw [K.weight_univ]
  exact integral_prod_mul _ _

/-- **The doubled integral of `(A − A')(B − B')`.** -/
theorem replica_integral {A B : Configuration g l → ℂ} (hA : Measurable A) (hB : Measurable B)
    {cA cB : ℝ} (hAb : ∀ U, ‖A U‖ ≤ cA) (hBb : ∀ U, ‖B U‖ ≤ cB) :
    ∫ z : Doubled g l, (A z.1 - A z.2) * (B z.1 - B z.2) * (K.weight Finset.univ z : ℂ)
        ∂doubledPrior g l haar
      = 2 * ((∫ U : Configuration g l, (K.product U : ℂ) * (A U * B U) ∂μ₀)
              * (K.partition haar : ℂ)
            - (∫ U : Configuration g l, (K.product U : ℂ) * A U ∂μ₀)
              * ∫ U : Configuration g l, (K.product U : ℂ) * B U ∂μ₀) := by
  have hcA : 0 ≤ cA := (norm_nonneg _).trans (hAb fun _ => 1)
  have iAB : Integrable (fun U : Configuration g l => (K.product U : ℂ) * (A U * B U)) μ₀ :=
    K.integrable_product_mul haar (hA.mul hB) (c := cA * cB) fun U => by
      rw [norm_mul]
      exact mul_le_mul (hAb U) (hBb U) (norm_nonneg _) hcA
  have iA : Integrable (fun U : Configuration g l => (K.product U : ℂ) * A U) μ₀ :=
    K.integrable_product_mul haar hA hAb
  have iB : Integrable (fun U : Configuration g l => (K.product U : ℂ) * B U) μ₀ :=
    K.integrable_product_mul haar hB hBb
  have i1 : Integrable (fun U : Configuration g l => (K.product U : ℂ)) μ₀ :=
    (K.integrable_product haar).ofReal
  have h1 : Integrable (fun z : Doubled g l =>
      ((K.product z.1 : ℂ) * (A z.1 * B z.1)) * (K.product z.2 : ℂ)) (Measure.prod μ₀ μ₀) :=
    iAB.mul_prod i1
  have h2 : Integrable (fun z : Doubled g l =>
      ((K.product z.1 : ℂ) * A z.1) * ((K.product z.2 : ℂ) * B z.2)) (Measure.prod μ₀ μ₀) :=
    iA.mul_prod iB
  have h3 : Integrable (fun z : Doubled g l =>
      ((K.product z.1 : ℂ) * B z.1) * ((K.product z.2 : ℂ) * A z.2)) (Measure.prod μ₀ μ₀) :=
    iB.mul_prod iA
  have h4 : Integrable (fun z : Doubled g l =>
      (K.product z.1 : ℂ) * ((K.product z.2 : ℂ) * (A z.2 * B z.2))) (Measure.prod μ₀ μ₀) :=
    i1.mul_prod iAB
  have h12 : Integrable (fun z : Doubled g l =>
      ((K.product z.1 : ℂ) * (A z.1 * B z.1)) * (K.product z.2 : ℂ)
        - ((K.product z.1 : ℂ) * A z.1) * ((K.product z.2 : ℂ) * B z.2)) (Measure.prod μ₀ μ₀) :=
    h1.sub h2
  have h123 : Integrable (fun z : Doubled g l =>
      ((K.product z.1 : ℂ) * (A z.1 * B z.1)) * (K.product z.2 : ℂ)
        - ((K.product z.1 : ℂ) * A z.1) * ((K.product z.2 : ℂ) * B z.2)
        - ((K.product z.1 : ℂ) * B z.1) * ((K.product z.2 : ℂ) * A z.2)) (Measure.prod μ₀ μ₀) :=
    h12.sub h3
  have hpt : ∀ z : Doubled g l,
      (A z.1 - A z.2) * (B z.1 - B z.2) * (K.weight Finset.univ z : ℂ)
        = ((K.product z.1 : ℂ) * (A z.1 * B z.1)) * (K.product z.2 : ℂ)
          - ((K.product z.1 : ℂ) * A z.1) * ((K.product z.2 : ℂ) * B z.2)
          - ((K.product z.1 : ℂ) * B z.1) * ((K.product z.2 : ℂ) * A z.2)
          + (K.product z.1 : ℂ) * ((K.product z.2 : ℂ) * (A z.2 * B z.2)) := by
    intro z
    rw [K.weight_univ]
    push_cast
    ring
  have h1' : ∫ U : Configuration g l, (K.product U : ℂ) ∂μ₀ = (K.partition haar : ℂ) := by
    unfold partition
    exact integral_complex_ofReal
  unfold doubledPrior
  simp_rw [hpt]
  rw [integral_add h123 h4, integral_sub h12 h3, integral_sub h1 h2,
    integral_prod_mul (fun U : Configuration g l => (K.product U : ℂ) * (A U * B U))
      (fun U : Configuration g l => (K.product U : ℂ)),
    integral_prod_mul (fun U : Configuration g l => (K.product U : ℂ) * A U)
      (fun U : Configuration g l => (K.product U : ℂ) * B U),
    integral_prod_mul (fun U : Configuration g l => (K.product U : ℂ) * B U)
      (fun U : Configuration g l => (K.product U : ℂ) * A U),
    integral_prod_mul (fun U : Configuration g l => (K.product U : ℂ))
      (fun U : Configuration g l => (K.product U : ℂ) * (A U * B U)), h1']
  ring

/-! ## The clustering theorem -/

/-- **Exponential clustering.** Let `d` be a potential on the links that changes by at most one across a plaquette,
let `κ` bound the number of plaquettes meeting a plaquette, and let `λ + (bound² − 1) θ^κ ≤ λ θ`. If `A` reads only
a finite set `X` of links with `d ≥ m`, and `B` reads only links with `d = 0`, then

  `‖⟨A B⟩ − ⟨A⟩⟨B⟩‖ ≤ 2 · cA · cB · λᵐ · θ^{#plaquettes with a link in X}`

under `K.law haar`. Nothing depends on the size `l` of the lattice. -/
theorem covariance_bound
    (d : Site l × Axis → ℕ)
    (hd : ∀ p : Site l × Directions, ∀ e ∈ plaqLinks p, ∀ e' ∈ plaqLinks p, d e ≤ d e' + 1)
    (κ : ℕ)
    (hκ : ∀ p : Site l × Directions,
      (Finset.univ.filter fun q : Site l × Directions => ∃ e ∈ plaqLinks q, e ∈ plaqLinks p).card ≤ κ)
    (θ lam : ℝ) (hθ : 1 ≤ θ) (hlam : 0 ≤ lam)
    (hrec : lam + ((K.bound ^ 2) - 1) * θ ^ κ ≤ lam * θ)
    (X : Finset (Site l × Axis)) (m : ℕ) (hX : ∀ e ∈ X, m ≤ d e)
    (A B : Configuration g l → ℂ) (hA : Measurable A) (hB : Measurable B) (cA cB : ℝ)
    (hAb : ∀ U, ‖A U‖ ≤ cA) (hBb : ∀ U, ‖B U‖ ≤ cB)
    (hAdep : ∀ U V : Configuration g l, (∀ e ∈ X, U e = V e) → A U = A V)
    (hBdep : ∀ U V : Configuration g l, (∀ e, d e = 0 → U e = V e) → B U = B V) :
    ‖∫ U : Configuration g l, A U * B U ∂K.law haar
        - (∫ U : Configuration g l, A U ∂K.law haar)
          * ∫ U : Configuration g l, B U ∂K.law haar‖
      ≤ 2 * cA * cB * lam ^ m * θ ^ (touch Finset.univ X).card := by
  have hZpos : 0 < K.partition haar := K.partition_pos haar
  have key := K.cluster_bound haar d hd κ hκ θ lam hθ hlam hrec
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
  rw [K.replica_integral haar hA hB hAb hBb, K.total_univ haar] at key
  have eAB := K.integral_law haar fun U : Configuration g l => A U * B U
  have eA := K.integral_law haar A
  have eB := K.integral_law haar B
  rw [eAB, eA, eB]
  set Z : ℝ := K.partition haar with hZ
  set nAB : ℂ := ∫ U : Configuration g l, (K.product U : ℂ) * (A U * B U) ∂μ₀ with hnAB
  set nA : ℂ := ∫ U : Configuration g l, (K.product U : ℂ) * A U ∂μ₀ with hnA
  set nB : ℂ := ∫ U : Configuration g l, (K.product U : ℂ) * B U ∂μ₀ with hnB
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


/-! ## Clustering in time -/

/-- **Exponential clustering in the time direction for a plaquette activity, uniformly in the volume.** If `A` reads only
a finite set `X` of links at time distance at least `m` from the hyperplane `t = 0`, and `B` reads only links based
at time zero, then under `K.law haar`

  `‖⟨A B⟩ − ⟨A⟩⟨B⟩‖ ≤ 2 · cA · cB · (63 (bound² − 1))ᵐ · (1 + 1/21)^{6 |X|}`. -/
theorem time_clustering (X : Finset (Site l × Axis)) (m : ℕ) (hX : ∀ e ∈ X, m ≤ timeDist e)
    (A B : Configuration g l → ℂ) (hA : Measurable A) (hB : Measurable B) (cA cB : ℝ)
    (hAb : ∀ U, ‖A U‖ ≤ cA) (hBb : ∀ U, ‖B U‖ ≤ cB)
    (hAdep : ∀ U V : Configuration g l, (∀ e ∈ X, U e = V e) → A U = A V)
    (hBdep : ∀ U V : Configuration g l, (∀ e : Site l × Axis, timeVal e.1 = 0 → U e = V e) → B U = B V) :
    ‖∫ U : Configuration g l, A U * B U ∂K.law haar
        - (∫ U : Configuration g l, A U ∂K.law haar)
          * ∫ U : Configuration g l, B U ∂K.law haar‖
      ≤ 2 * cA * cB * (63 * ((K.bound ^ 2) - 1)) ^ m * (1 + 1 / 21 : ℝ) ^ (6 * X.card) := by
  have hδ : 0 ≤ (K.bound ^ 2) - 1 := sub_nonneg.mpr K.one_le_bound_sq
  have hθ : (1 : ℝ) ≤ 1 + 1 / 21 := by norm_num
  have hcA : 0 ≤ cA := (norm_nonneg _).trans (hAb fun _ => 1)
  have hcB : 0 ≤ cB := (norm_nonneg _).trans (hBb fun _ => 1)
  have h := K.covariance_bound haar timeDist timeDist_plaq 21 card_meeting_le (1 + 1 / 21)
    (63 * ((K.bound ^ 2) - 1)) hθ (by positivity)
    (rec_arith _ _ hδ one_add_pow_le_three) X m hX A B hA hB cA cB hAb hBb hAdep
    (fun U V hUV => hBdep U V fun e he => hUV e (timeDist_eq_zero he))
  refine h.trans ?_
  have hpow : (1 + 1 / 21 : ℝ) ^ (touch Finset.univ X).card ≤ (1 + 1 / 21 : ℝ) ^ (6 * X.card) :=
    pow_le_pow_right₀ hθ (card_touch_univ_le X)
  exact mul_le_mul_of_nonneg_left hpow (by positivity)


end

end PlaqActivity

/-! ## A weight of the plaquette holonomy -/

/-- **A plaquette weight**: a measurable function `w` of the plaquette holonomy with `0 < lower ≤ w ≤ upper`. An
effective single-plaquette action `S` gives the weight `w = e^{−S}`. -/
structure PlaquetteWeight (g : GaugeGroup) where
  /-- The weight of a plaquette as a function of its holonomy. -/
  w : g.image → ℝ
  lower : ℝ
  upper : ℝ
  lower_pos : 0 < lower
  lower_le : ∀ V, lower ≤ w V
  le_upper : ∀ V, w V ≤ upper
  measurable : Measurable w

lemma continuous_plaquette (p : Site l × Directions) :
    Continuous fun U : Configuration g l => plaquette U p.1 p.2.val.1 p.2.val.2 := by
  unfold plaquette
  exact (continuous_apply _).mul
    ((continuous_apply _).mul ((continuous_apply _).inv.mul (continuous_apply _).inv))

lemma plaquette_congr_links {U V : Configuration g l} (p : Site l × Directions)
    (h : ∀ e ∈ plaqLinks p, U e = V e) :
    plaquette U p.1 p.2.val.1 p.2.val.2 = plaquette V p.1 p.2.val.1 p.2.val.2 := by
  have h1 : U (p.1, p.2.val.1) = V (p.1, p.2.val.1) := h _ (by simp [plaqLinks])
  have h2 : U (p.1 + Pi.single p.2.val.1 1, p.2.val.2) = V (p.1 + Pi.single p.2.val.1 1, p.2.val.2) :=
    h _ (by simp [plaqLinks])
  have h3 : U (p.1 + Pi.single p.2.val.2 1, p.2.val.1) = V (p.1 + Pi.single p.2.val.2 1, p.2.val.1) :=
    h _ (by simp [plaqLinks])
  have h4 : U (p.1, p.2.val.2) = V (p.1, p.2.val.2) := h _ (by simp [plaqLinks])
  unfold plaquette
  rw [h1, h2, h3, h4]

namespace PlaquetteWeight

variable (W : PlaquetteWeight g)

/-- The activity of a plaquette weight: the weight divided by its lower bound, with bound `upper / lower`. -/
def activity (l : ℕ+) : PlaqActivity g l where
  val U p := W.w (plaquette U p.1 p.2.val.1 p.2.val.2) / W.lower
  bound := W.upper / W.lower
  one_le U p := (one_le_div W.lower_pos).mpr (W.lower_le _)
  le_bound U p := div_le_div_of_nonneg_right (W.le_upper _) W.lower_pos.le
  measurable p := (W.measurable.comp (continuous_plaquette p).measurable).div_const _
  congr p h := by
    show W.w (plaquette _ p.1 p.2.val.1 p.2.val.2) / W.lower = W.w (plaquette _ p.1 p.2.val.1 p.2.val.2) / W.lower
    rw [plaquette_congr_links p h]

/-- The product of the weights of all plaquettes. -/
def total (l : ℕ+) (U : Configuration g l) : ℝ :=
  ∏ p : Site l × Directions, W.w (plaquette U p.1 p.2.val.1 p.2.val.2)

end PlaquetteWeight

/-- **The lattice law of a plaquette weight**: density proportional to the product over the plaquettes of the
weight of the plaquette holonomy, against the product of `haar` over the links. For the Wilson weight this is the
submission's `wilsonLaw`. -/
def plaquetteLaw (g : GaugeGroup) (l : ℕ+) (W : PlaquetteWeight g) (haar : Measure g.image) :
    Measure (Configuration g l) :=
  (Measure.pi fun _ : Site l × Axis => haar).withDensity fun U =>
    ENNReal.ofReal (W.total l U / ∫ V, W.total l V ∂(Measure.pi fun _ : Site l × Axis => haar))

namespace PlaquetteWeight

variable (W : PlaquetteWeight g)

lemma activity_product (U : Configuration g l) :
    (W.activity l).product U = W.total l U / W.lower ^ Fintype.card (Site l × Directions) := by
  show ∏ p : Site l × Directions, W.w (plaquette U p.1 p.2.val.1 p.2.val.2) / W.lower = _
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  rfl

lemma activity_partition (haar : Measure g.image) :
    (W.activity l).partition haar
      = (∫ V, W.total l V ∂(Measure.pi fun _ : Site l × Axis => haar))
        / W.lower ^ Fintype.card (Site l × Directions) := by
  unfold PlaqActivity.partition
  simp_rw [activity_product]
  rw [integral_div]

/-- The law of a plaquette weight is the law of its activity. -/
theorem plaquetteLaw_eq_law (haar : Measure g.image) :
    plaquetteLaw g l W haar = (W.activity l).law haar := by
  unfold plaquetteLaw PlaqActivity.law
  congr 1
  funext U
  rw [W.activity_product, W.activity_partition,
    div_div_div_cancel_right₀ (pow_ne_zero _ W.lower_pos.ne')]

/-- **Exponential clustering in time for any plaquette weight, uniformly in the volume.** If `A` reads only a
finite set `X` of links at time distance at least `m` from the hyperplane `t = 0`, and `B` reads only links based
at time zero, then under `plaquetteLaw g l W haar`

  `‖⟨A B⟩ − ⟨A⟩⟨B⟩‖ ≤ 2 · cA · cB · (63 ((upper/lower)² − 1))ᵐ · (1 + 1/21)^{6 |X|}`.

The weight per lattice step is below one when `upper / lower < √(64/63) ≈ 1.0079`. -/
theorem time_clustering (haar : Measure g.image) [IsProbabilityMeasure haar]
    (X : Finset (Site l × Axis)) (m : ℕ) (hX : ∀ e ∈ X, m ≤ timeDist e)
    (A B : Configuration g l → ℂ) (hA : Measurable A) (hB : Measurable B) (cA cB : ℝ)
    (hAb : ∀ U, ‖A U‖ ≤ cA) (hBb : ∀ U, ‖B U‖ ≤ cB)
    (hAdep : ∀ U V : Configuration g l, (∀ e ∈ X, U e = V e) → A U = A V)
    (hBdep : ∀ U V : Configuration g l, (∀ e : Site l × Axis, timeVal e.1 = 0 → U e = V e) → B U = B V) :
    ‖∫ U : Configuration g l, A U * B U ∂plaquetteLaw g l W haar
        - (∫ U : Configuration g l, A U ∂plaquetteLaw g l W haar)
          * ∫ U : Configuration g l, B U ∂plaquetteLaw g l W haar‖
      ≤ 2 * cA * cB * (63 * ((W.upper / W.lower) ^ 2 - 1)) ^ m * (1 + 1 / 21 : ℝ) ^ (6 * X.card) := by
  rw [W.plaquetteLaw_eq_law haar]
  exact (W.activity l).time_clustering haar X m hX A B hA hB cA cB hAb hBb hAdep hBdep

end PlaquetteWeight

/-! ## The Wilson weight as an instance -/

/-- The Wilson weight divided by its minimum, as a plaquette activity with bound `e^{2|β|}`. -/
def wilsonActivity (β : ℝ) : PlaqActivity g l where
  val := boost β
  bound := Real.exp (2 * |β|)
  one_le := one_le_boost β
  le_bound := boost_le β
  measurable := measurable_boost β
  congr p h := boost_congr β p h

/-- The submission's lattice law is the law of the Wilson activity. -/
theorem wilsonLaw_eq_law (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ) :
    wilsonLaw g l β haar = (wilsonActivity β).law haar := by
  have hZ : boostNorm (l := l) β haar
      = Real.exp (2 * max β 0 * (Fintype.card (Site l × Directions) : ℝ))
        * ∫ V : Configuration g l, Real.exp (-β * wilsonEnergy V)
            ∂(Measure.pi fun _ : Site l × Axis => haar) := by
    unfold boostNorm
    simp_rw [boostProd_eq]
    rw [integral_const_mul]
  show (Measure.pi fun _ : Site l × Axis => haar).withDensity (fun U : Configuration g l =>
      ENNReal.ofReal (Real.exp (-β * wilsonEnergy U)
        / ∫ V : Configuration g l, Real.exp (-β * wilsonEnergy V)
            ∂(Measure.pi fun _ : Site l × Axis => haar)))
    = (Measure.pi fun _ : Site l × Axis => haar).withDensity (fun U : Configuration g l =>
      ENNReal.ofReal (boostProd β U / boostNorm (l := l) β haar))
  congr 1
  funext U
  rw [hZ, boostProd_eq, mul_div_mul_left _ _ (Real.exp_ne_zero _)]

/-- **The general theorem at the Wilson weight is `time_clustering`**: the same bound, with
`63 (e^{4|β|} − 1)`, obtained from `PlaqActivity.time_clustering`. -/
theorem time_clustering_of_activity (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ)
    (X : Finset (Site l × Axis)) (m : ℕ) (hX : ∀ e ∈ X, m ≤ timeDist e)
    (A B : Configuration g l → ℂ) (hA : Measurable A) (hB : Measurable B) (cA cB : ℝ)
    (hAb : ∀ U, ‖A U‖ ≤ cA) (hBb : ∀ U, ‖B U‖ ≤ cB)
    (hAdep : ∀ U V : Configuration g l, (∀ e ∈ X, U e = V e) → A U = A V)
    (hBdep : ∀ U V : Configuration g l, (∀ e : Site l × Axis, timeVal e.1 = 0 → U e = V e) → B U = B V) :
    ‖∫ U : Configuration g l, A U * B U ∂wilsonLaw g l β haar
        - (∫ U : Configuration g l, A U ∂wilsonLaw g l β haar)
          * ∫ U : Configuration g l, B U ∂wilsonLaw g l β haar‖
      ≤ 2 * cA * cB * (63 * (Real.exp (4 * |β|) - 1)) ^ m * (1 + 1 / 21 : ℝ) ^ (6 * X.card) := by
  rw [wilsonLaw_eq_law haar β]
  have h := (wilsonActivity (g := g) (l := l) β).time_clustering haar X m hX A B hA hB cA cB hAb hBb
    hAdep hBdep
  have e : (wilsonActivity (g := g) (l := l) β).bound ^ 2 = Real.exp (4 * |β|) := by
    show Real.exp (2 * |β|) ^ 2 = Real.exp (4 * |β|)
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rwa [e] at h

end YangMills
