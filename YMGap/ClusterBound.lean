import YMGap.Activity

/-!
# The cluster induction (2026-11-14)

The estimate behind exponential clustering at strong coupling, for the doubled lattice.

Let `𝒜` be a function of two copies that reads only the links of a finite set `X` and is odd under exchange of the
copies, and let `ℬ` read only links at distance zero in a potential `d` that changes by at most one across a
plaquette. If every link of `X` is at distance at least `m`, then

  `‖∫ 𝒜 · ℬ · (weight of the plaquettes in Q)‖ ≤ α · b · (integral of the weight) · λᵐ · θ^{#plaquettes of Q on X}`.

The proof removes one plaquette of `Q` that touches `X` at a time. Its weight is `1 + (dw − 1)` with
`0 ≤ dw − 1 ≤ δ = e^{4|β|} − 1`. The term `1` leaves `X` alone and has one plaquette fewer on `X`. The term `dw − 1`
gains a factor `δ`, enlarges `X` by the four links of the plaquette and brings it at most one step closer. When no
plaquette of `Q` touches `X` the integral vanishes, by the partial swap on `X`. The induction closes when
`λ + δ · θ^κ ≤ λ · θ`, where `κ` bounds the number of plaquettes that meet a given plaquette. Nothing depends on the
size of the lattice.

## What is here

* `touch Q X`: the plaquettes of `Q` with a link in `X`.
* `norm_integral_cluster_le`: the bound without decay.
* `integral_cluster_eq_zero`: the integral vanishes when nothing connects `X` to the rest.
* `cluster_arith`: the arithmetic of the induction step.
* `cluster_bound_weighted`: the estimate, with `ℬ` dominated by a weight.
* `cluster_bound`: the case of a bounded `ℬ`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory
open scoped BigOperators

variable {g : GaugeGroup} {l : ℕ+}

/-- The plaquettes of `Q` with a link in `X`. -/
def touch (Q : Finset (Site l × Directions)) (X : Finset (Site l × Axis)) :
    Finset (Site l × Directions) :=
  Q.filter fun q => ∃ e ∈ plaqLinks q, e ∈ X

lemma touch_erase (Q : Finset (Site l × Directions)) (X : Finset (Site l × Axis))
    (p : Site l × Directions) : touch (Q.erase p) X = (touch Q X).erase p := by
  ext q
  simp only [touch, Finset.mem_filter, Finset.mem_erase]
  tauto

/-- The arithmetic of the induction step. -/
lemma cluster_arith {α δ N' N lam θ : ℝ} {m u u₂ κ : ℕ} (hα : 0 ≤ α) (hN'0 : 0 ≤ N')
    (hN' : N' ≤ N) (hlam : 0 ≤ lam) (hθ : 1 ≤ θ) (hδ : 0 ≤ δ) (hrec : lam + δ * θ ^ κ ≤ lam * θ)
    (hu₂ : u₂ ≤ u + κ) :
    α * N' * lam ^ (m + 1) * θ ^ u + α * δ * N' * lam ^ m * θ ^ u₂
      ≤ α * N * lam ^ (m + 1) * θ ^ (u + 1) := by
  have hθ0 : 0 ≤ θ := zero_le_one.trans hθ
  have hpow : θ ^ u₂ ≤ θ ^ (u + κ) := pow_le_pow_right₀ hθ hu₂
  have hK : 0 ≤ α * N' * lam ^ m * θ ^ u := by positivity
  have hc : 0 ≤ α * δ * N' * lam ^ m := by positivity
  calc α * N' * lam ^ (m + 1) * θ ^ u + α * δ * N' * lam ^ m * θ ^ u₂
      ≤ α * N' * lam ^ (m + 1) * θ ^ u + α * δ * N' * lam ^ m * θ ^ (u + κ) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hpow hc) _
    _ = α * N' * lam ^ m * θ ^ u * (lam + δ * θ ^ κ) := by ring
    _ ≤ α * N' * lam ^ m * θ ^ u * (lam * θ) := mul_le_mul_of_nonneg_left hrec hK
    _ = N' * (α * (lam ^ (m + 1) * θ ^ (u + 1))) := by ring
    _ ≤ N * (α * (lam ^ (m + 1) * θ ^ (u + 1))) :=
        mul_le_mul_of_nonneg_right hN' (by positivity)
    _ = α * N * lam ^ (m + 1) * θ ^ (u + 1) := by ring

section

variable (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ)

lemma measurable_cluster {𝒜 ℬ : Doubled g l → ℂ} (h𝒜 : Measurable 𝒜) (hℬ : Measurable ℬ)
    (Q : Finset (Site l × Directions)) :
    Measurable fun z => 𝒜 z * ℬ z * (clusterWeight β Q z : ℂ) :=
  (h𝒜.mul hℬ).mul (Complex.measurable_ofReal.comp (measurable_clusterWeight β Q))

lemma norm_cluster_le {𝒜 ℬ : Doubled g l → ℂ} {ρ : Doubled g l → ℝ} {α : ℝ} (h𝒜b : ∀ z, ‖𝒜 z‖ ≤ α)
    (hℬρ : ∀ z, ‖ℬ z‖ ≤ ρ z) (hα : 0 ≤ α) (Q : Finset (Site l × Directions)) (z : Doubled g l) :
    ‖𝒜 z * ℬ z * (clusterWeight β Q z : ℂ)‖ ≤ α * (ρ z * clusterWeight β Q z) := by
  have hw : 0 ≤ clusterWeight β Q z := (clusterWeight_pos β Q z).le
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw, mul_assoc]
  exact mul_le_mul (h𝒜b z) (mul_le_mul_of_nonneg_right (hℬρ z) hw)
    (mul_nonneg (norm_nonneg _) hw) hα

/-- The integral of a weight `ρ` against the weight of the plaquettes of `Q`, over two copies. -/
def weightedNorm (β : ℝ) (haar : Measure g.image) (ρ : Doubled g l → ℝ)
    (Q : Finset (Site l × Directions)) : ℝ :=
  ∫ z, ρ z * clusterWeight β Q z ∂doubledPrior g l haar

lemma integrable_weight {ρ : Doubled g l → ℝ} (hρm : Measurable ρ) {b : ℝ} (hρ0 : ∀ z, 0 ≤ ρ z)
    (hρb : ∀ z, ρ z ≤ b) (Q : Finset (Site l × Directions)) :
    Integrable (fun z => ρ z * clusterWeight β Q z) (doubledPrior g l haar) :=
  Integrable.of_bound (hρm.mul (measurable_clusterWeight β Q)).aestronglyMeasurable
    (b * Real.exp (4 * |β|) ^ Q.card) (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (mul_nonneg (hρ0 z) (clusterWeight_pos β Q z).le)]
      exact mul_le_mul (hρb z) (clusterWeight_le β Q z) (clusterWeight_pos β Q z).le
        ((hρ0 z).trans (hρb z)))

omit [IsProbabilityMeasure haar] in
lemma weightedNorm_nonneg {ρ : Doubled g l → ℝ} (hρ0 : ∀ z, 0 ≤ ρ z)
    (Q : Finset (Site l × Directions)) : 0 ≤ weightedNorm β haar ρ Q :=
  integral_nonneg fun z => mul_nonneg (hρ0 z) (clusterWeight_pos β Q z).le

/-- Removing a plaquette does not increase the weighted integral. -/
lemma weightedNorm_erase_le {ρ : Doubled g l → ℝ} (hρm : Measurable ρ) {b : ℝ} (hρ0 : ∀ z, 0 ≤ ρ z)
    (hρb : ∀ z, ρ z ≤ b) {Q : Finset (Site l × Directions)} {p : Site l × Directions} (hp : p ∈ Q) :
    weightedNorm β haar ρ (Q.erase p) ≤ weightedNorm β haar ρ Q := by
  unfold weightedNorm
  refine integral_mono (integrable_weight haar β hρm hρ0 hρb _) (integrable_weight haar β hρm hρ0 hρb Q)
    fun z => ?_
  show ρ z * clusterWeight β (Q.erase p) z ≤ ρ z * clusterWeight β Q z
  rw [clusterWeight_erase β hp z]
  exact mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (clusterWeight_pos β _ z).le (one_le_dw β p z)) (hρ0 z)

lemma integrable_cluster {𝒜 ℬ : Doubled g l → ℂ} (h𝒜m : Measurable 𝒜) (hℬm : Measurable ℬ)
    {ρ : Doubled g l → ℝ} (hρm : Measurable ρ) {b : ℝ} (hρ0 : ∀ z, 0 ≤ ρ z) (hρb : ∀ z, ρ z ≤ b)
    {α : ℝ} (h𝒜b : ∀ z, ‖𝒜 z‖ ≤ α) (hℬρ : ∀ z, ‖ℬ z‖ ≤ ρ z) (hα : 0 ≤ α)
    (Q : Finset (Site l × Directions)) :
    Integrable (fun z => 𝒜 z * ℬ z * (clusterWeight β Q z : ℂ)) (doubledPrior g l haar) :=
  Integrable.mono' ((integrable_weight haar β hρm hρ0 hρb Q).const_mul α)
    (measurable_cluster β h𝒜m hℬm Q).aestronglyMeasurable
    (ae_of_all _ (norm_cluster_le β h𝒜b hℬρ hα Q))

/-- The bound without decay. -/
lemma norm_integral_cluster_le {𝒜 ℬ : Doubled g l → ℂ} {ρ : Doubled g l → ℝ} (hρm : Measurable ρ)
    {b : ℝ} (hρ0 : ∀ z, 0 ≤ ρ z) (hρb : ∀ z, ρ z ≤ b) {α : ℝ} (h𝒜b : ∀ z, ‖𝒜 z‖ ≤ α)
    (hℬρ : ∀ z, ‖ℬ z‖ ≤ ρ z) (hα : 0 ≤ α) (Q : Finset (Site l × Directions)) :
    ‖∫ z, 𝒜 z * ℬ z * (clusterWeight β Q z : ℂ) ∂doubledPrior g l haar‖
      ≤ α * weightedNorm β haar ρ Q := by
  unfold weightedNorm
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le ((integrable_weight haar β hρm hρ0 hρb Q).const_mul α)
    (ae_of_all _ (norm_cluster_le β h𝒜b hℬρ hα Q))

/-- **Nothing connects `X` to the rest: the integral vanishes.** If `𝒜` reads only `X` and is odd under exchange of
the copies, `ℬ` reads only links outside `X`, and no plaquette of `Q` has a link in `X`, the partial swap on `X`
changes the sign of the integrand and preserves the measure. -/
lemma integral_cluster_eq_zero {X : Finset (Site l × Axis)} {Y : Set (Site l × Axis)}
    {𝒜 ℬ : Doubled g l → ℂ} (h𝒜m : Measurable 𝒜) (hℬm : Measurable ℬ)
    (h𝒜dep : DependsOn₂ (↑X) 𝒜) (h𝒜anti : ∀ z : Doubled g l, 𝒜 z.swap = -𝒜 z)
    (hℬdep : DependsOn₂ Y ℬ) (hXY : ∀ e ∈ X, e ∉ Y)
    (Q : Finset (Site l × Directions)) (hQ : ∀ q ∈ Q, ∀ e ∈ plaqLinks q, e ∉ X) :
    ∫ z, 𝒜 z * ℬ z * (clusterWeight β Q z : ℂ) ∂doubledPrior g l haar = 0 := by
  set H : Doubled g l → ℂ := fun z => 𝒜 z * ℬ z * (clusterWeight β Q z : ℂ) with hH
  have hHm : Measurable H := measurable_cluster β h𝒜m hℬm Q
  have hsw := measurePreserving_swapOn (l := l) haar X
  have hmap := integral_map (μ := doubledPrior g l haar) hsw.measurable.aemeasurable
    hHm.aestronglyMeasurable
  rw [hsw.map_eq] at hmap
  have hneg : ∀ z, H (swapOn X z) = -H z := by
    intro z
    have h1 : 𝒜 (swapOn X z) = -𝒜 z := by
      rw [apply_swapOn_of_dependsOn h𝒜dep z, h𝒜anti]
    have h2 : ℬ (swapOn X z) = ℬ z := apply_swapOn_of_disjoint hℬdep hXY z
    have h3 : clusterWeight β Q (swapOn X z) = clusterWeight β Q z := by
      unfold clusterWeight
      refine Finset.prod_congr rfl fun q hq => ?_
      refine dw_congr β q fun e he => ?_
      have hne : e ∉ X := hQ q hq e he
      simp [swapOn, hne]
    show 𝒜 (swapOn X z) * ℬ (swapOn X z) * (clusterWeight β Q (swapOn X z) : ℂ)
      = -(𝒜 z * ℬ z * (clusterWeight β Q z : ℂ))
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
    (hrec : lam + (Real.exp (4 * |β|) - 1) * θ ^ κ ≤ lam * θ)
    (ℬ : Doubled g l → ℂ) (hℬm : Measurable ℬ) (ρ : Doubled g l → ℝ) (hρm : Measurable ρ) (b : ℝ)
    (hρb : ∀ z, ρ z ≤ b) (hℬρ : ∀ z, ‖ℬ z‖ ≤ ρ z)
    (hℬdep : DependsOn₂ {e | d e = 0} ℬ)
    (Q : Finset (Site l × Directions)) :
    ∀ (X : Finset (Site l × Axis)) (m : ℕ) (𝒜 : Doubled g l → ℂ) (α : ℝ),
      Measurable 𝒜 → (∀ z, ‖𝒜 z‖ ≤ α) → DependsOn₂ (↑X) 𝒜 → (∀ z : Doubled g l, 𝒜 z.swap = -𝒜 z) →
      (∀ e ∈ X, m ≤ d e) →
      ‖∫ z, 𝒜 z * ℬ z * (clusterWeight β Q z : ℂ) ∂doubledPrior g l haar‖
        ≤ α * weightedNorm β haar ρ Q * lam ^ m * θ ^ (touch Q X).card := by
  have hρ0 : ∀ z, 0 ≤ ρ z := fun z => (norm_nonneg _).trans (hℬρ z)
  induction' hn : Q.card using Nat.strong_induction_on with n ih generalizing Q
  intro X m 𝒜 α h𝒜m h𝒜b h𝒜dep h𝒜anti hXm
  have z₀ : Doubled g l := (fun _ => 1, fun _ => 1)
  have hα : 0 ≤ α := (norm_nonneg _).trans (h𝒜b z₀)
  have hN : 0 ≤ weightedNorm β haar ρ Q := weightedNorm_nonneg haar β hρ0 Q
  have hθ0 : 0 ≤ θ := zero_le_one.trans hθ
  rcases Nat.eq_zero_or_pos m with hm | hm
  · -- no decay claimed
    subst hm
    have hθu : 1 ≤ θ ^ (touch Q X).card := one_le_pow₀ hθ
    calc ‖∫ z, 𝒜 z * ℬ z * (clusterWeight β Q z : ℂ) ∂doubledPrior g l haar‖
        ≤ α * weightedNorm β haar ρ Q := norm_integral_cluster_le haar β hρm hρ0 hρb h𝒜b hℬρ hα Q
      _ ≤ α * weightedNorm β haar ρ Q * lam ^ 0 * θ ^ (touch Q X).card := by
          rw [pow_zero, mul_one]
          exact le_mul_of_one_le_right (mul_nonneg hα hN) hθu
  rcases (touch Q X).eq_empty_or_nonempty with hu | ⟨p, hp⟩
  · -- no plaquette of `Q` on `X`: the integral vanishes
    have hzero := integral_cluster_eq_zero haar β h𝒜m hℬm h𝒜dep h𝒜anti hℬdep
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
    have hδ0 : 0 ≤ Real.exp (4 * |β|) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
    -- the observable carrying the activity of `p`
    set 𝒜' : Doubled g l → ℂ := fun z => 𝒜 z * ((dw β p z - 1 : ℝ) : ℂ) with h𝒜'
    have h𝒜'm : Measurable 𝒜' :=
      h𝒜m.mul (Complex.measurable_ofReal.comp ((measurable_dw β p).sub_const 1))
    have h𝒜'b : ∀ z, ‖𝒜' z‖ ≤ α * (Real.exp (4 * |β|) - 1) := fun z => by
      have h1 : 0 ≤ dw β p z - 1 := sub_nonneg.mpr (one_le_dw β p z)
      show ‖𝒜 z * ((dw β p z - 1 : ℝ) : ℂ)‖ ≤ α * (Real.exp (4 * |β|) - 1)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1]
      exact mul_le_mul (h𝒜b z) (sub_le_sub_right (dw_le β p z) 1) h1 hα
    have h𝒜'dep : DependsOn₂ (↑(X ∪ plaqLinks p)) 𝒜' := fun z w h => by
      have h1 : 𝒜 z = 𝒜 w := h𝒜dep z w fun e he => h e (by simp [Finset.mem_coe.mp he])
      have h2 : dw β p z = dw β p w := dw_congr β p fun e he => h e (by simp [he])
      show 𝒜 z * ((dw β p z - 1 : ℝ) : ℂ) = 𝒜 w * ((dw β p w - 1 : ℝ) : ℂ)
      rw [h1, h2]
    have h𝒜'anti : ∀ z : Doubled g l, 𝒜' z.swap = -𝒜' z := fun z => by
      show 𝒜 z.swap * ((dw β p z.swap - 1 : ℝ) : ℂ) = -(𝒜 z * ((dw β p z - 1 : ℝ) : ℂ))
      rw [h𝒜anti, dw_swap]
      ring
    have hXm' : ∀ e ∈ X ∪ plaqLinks p, m' ≤ d e := fun e he => by
      rcases Finset.mem_union.mp he with h | h
      · have := hXm e h
        omega
      · have h1 := hXm e₀ he₀X
        have h2 := hd p e₀ he₀p e h
        omega
    -- the weight of `p` is `1 + (dw − 1)`
    have hsplit : ∫ z, 𝒜 z * ℬ z * (clusterWeight β Q z : ℂ) ∂doubledPrior g l haar
        = ∫ z, 𝒜 z * ℬ z * (clusterWeight β (Q.erase p) z : ℂ) ∂doubledPrior g l haar
          + ∫ z, 𝒜' z * ℬ z * (clusterWeight β (Q.erase p) z : ℂ) ∂doubledPrior g l haar := by
      rw [← integral_add (integrable_cluster haar β h𝒜m hℬm hρm hρ0 hρb h𝒜b hℬρ hα (Q.erase p))
        (integrable_cluster haar β h𝒜'm hℬm hρm hρ0 hρb h𝒜'b hℬρ (mul_nonneg hα hδ0) (Q.erase p))]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show 𝒜 z * ℬ z * (clusterWeight β Q z : ℂ)
        = 𝒜 z * ℬ z * (clusterWeight β (Q.erase p) z : ℂ)
          + 𝒜 z * ((dw β p z - 1 : ℝ) : ℂ) * ℬ z * (clusterWeight β (Q.erase p) z : ℂ)
      rw [clusterWeight_erase β hpQ z]
      push_cast
      ring
    have ih1 := ih (Q.erase p).card hcard (Q.erase p) rfl X (m' + 1) 𝒜 α h𝒜m h𝒜b h𝒜dep h𝒜anti hXm
    have ih2 := ih (Q.erase p).card hcard (Q.erase p) rfl (X ∪ plaqLinks p) m' 𝒜'
      (α * (Real.exp (4 * |β|) - 1)) h𝒜'm h𝒜'b h𝒜'dep h𝒜'anti hXm'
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
    calc ‖∫ z, 𝒜 z * ℬ z * (clusterWeight β (Q.erase p) z : ℂ) ∂doubledPrior g l haar
          + ∫ z, 𝒜' z * ℬ z * (clusterWeight β (Q.erase p) z : ℂ) ∂doubledPrior g l haar‖
        ≤ ‖∫ z, 𝒜 z * ℬ z * (clusterWeight β (Q.erase p) z : ℂ) ∂doubledPrior g l haar‖
          + ‖∫ z, 𝒜' z * ℬ z * (clusterWeight β (Q.erase p) z : ℂ) ∂doubledPrior g l haar‖ :=
          norm_add_le _ _
      _ ≤ α * weightedNorm β haar ρ (Q.erase p) * lam ^ (m' + 1) * θ ^ (touch (Q.erase p) X).card
          + α * (Real.exp (4 * |β|) - 1) * weightedNorm β haar ρ (Q.erase p) * lam ^ m'
            * θ ^ (touch (Q.erase p) (X ∪ plaqLinks p)).card := add_le_add ih1 ih2
      _ ≤ α * weightedNorm β haar ρ Q * lam ^ (m' + 1) * θ ^ ((touch (Q.erase p) X).card + 1) :=
          cluster_arith hα (weightedNorm_nonneg haar β hρ0 _)
            (weightedNorm_erase_le haar β hρm hρ0 hρb hpQ) hlam hθ hδ0 hrec hc2

/-- **The cluster estimate.** -/
theorem cluster_bound
    (d : Site l × Axis → ℕ)
    (hd : ∀ p : Site l × Directions, ∀ e ∈ plaqLinks p, ∀ e' ∈ plaqLinks p, d e ≤ d e' + 1)
    (κ : ℕ)
    (hκ : ∀ p : Site l × Directions,
      (Finset.univ.filter fun q : Site l × Directions => ∃ e ∈ plaqLinks q, e ∈ plaqLinks p).card ≤ κ)
    (θ lam : ℝ) (hθ : 1 ≤ θ) (hlam : 0 ≤ lam)
    (hrec : lam + (Real.exp (4 * |β|) - 1) * θ ^ κ ≤ lam * θ)
    (ℬ : Doubled g l → ℂ) (hℬm : Measurable ℬ) (b : ℝ) (hℬb : ∀ z, ‖ℬ z‖ ≤ b)
    (hℬdep : DependsOn₂ {e | d e = 0} ℬ)
    (Q : Finset (Site l × Directions)) :
    ∀ (X : Finset (Site l × Axis)) (m : ℕ) (𝒜 : Doubled g l → ℂ) (α : ℝ),
      Measurable 𝒜 → (∀ z, ‖𝒜 z‖ ≤ α) → DependsOn₂ (↑X) 𝒜 → (∀ z : Doubled g l, 𝒜 z.swap = -𝒜 z) →
      (∀ e ∈ X, m ≤ d e) →
      ‖∫ z, 𝒜 z * ℬ z * (clusterWeight β Q z : ℂ) ∂doubledPrior g l haar‖
        ≤ α * b * clusterNorm β haar Q * lam ^ m * θ ^ (touch Q X).card := by
  intro X m 𝒜 α h𝒜m h𝒜b h𝒜dep h𝒜anti hXm
  have h := cluster_bound_weighted haar β d hd κ hκ θ lam hθ hlam hrec ℬ hℬm (fun _ => b)
    measurable_const b (fun _ => le_refl b) hℬb hℬdep Q X m 𝒜 α h𝒜m h𝒜b h𝒜dep h𝒜anti hXm
  have hW : weightedNorm β haar (fun _ : Doubled g l => b) Q = b * clusterNorm β haar Q := by
    unfold weightedNorm clusterNorm
    rw [integral_const_mul]
  rw [hW] at h
  calc ‖∫ z, 𝒜 z * ℬ z * (clusterWeight β Q z : ℂ) ∂doubledPrior g l haar‖
      ≤ α * (b * clusterNorm β haar Q) * lam ^ m * θ ^ (touch Q X).card := h
    _ = α * b * clusterNorm β haar Q * lam ^ m * θ ^ (touch Q X).card := by ring

end

end YangMills
