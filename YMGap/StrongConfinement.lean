import YMGap.Translation
import YMGap.TwistedTrace
import YMGap.PinnedStiffness
import YMGap.WilsonLaw

/-!
# Confinement at strong coupling, part 1: the analytic reduction (2026-11-22)

Tom, 2026-11-22: "prove the gap and confinement", then "Strong-coupling confinement". The gap at strong coupling is
route R6 (`LimitGap`, `SpectralGap`, `Clustering`, `TimeClustering`); this file is the first half of the area law there,
the classical argument of Osterwalder and Seiler.

**The argument.** For `β > 0` each plaquette weight splits as `e^{−β(1 − rtr u)} = (1 − ε) + ε h(u)` with
`ε = 1 − e^{−2β}` and `0 ≤ h ≤ 1` (`weight_split`). The Boltzmann weight is then a sum over the sets `S` of open
plaquettes (`boltzmann_expand`). Two facts make that sum small for a Wilson loop:

* **deletion** (`sum_superset_le`): the total weight of the sets containing a given set `A` is at most
  `(ε/(1 − ε))^{|A|} = (e^{2β} − 1)^{|A|}` times the whole partition function, **uniformly in the volume**: removing
  `A` from such a set maps it injectively to a set, at the cost of `(ε/(1 − ε))` per removed plaquette, because the
  conditional weight `∫ Π h` only grows when plaquettes are removed;
* **centre symmetry** (`integral_vanish`): if some integer field `k` on the links has coboundary divisible by `q` on
  every open plaquette and moves the loop (`ω^{⟨k, γ⟩} ≠ 1`), then the centre twist `U ↦ z^k U`, which preserves the
  Haar measure, leaves the open plaquettes and multiplies the loop by `ω^{⟨k, γ⟩}`; so the term vanishes.

**The reduction** (**`wilson_le_witness`**): for any finite family `𝒲` of plaquette sets such that every set of open
plaquettes either contains a member of `𝒲` or admits such a separating field (`SpanWitness`),
`|⟨W(γ)⟩| ≤ Σ_{A ∈ 𝒲} (e^{2β} − 1)^{|A|}`, on every torus, at every `β > 0`, for every gauge group with a scalar centre
element of finite order. Standard axioms.

**What is left (part 2, not here).** The combinatorics for a rectangle `R × T`: a witness family of the connected
plaquette sets that touch the loop and carry a chain mod `q` with boundary the loop (the separating field from linear
algebra over `ZMod q` when no such chain exists), their area at least `R · min(T, n − T)` (by strip cochains), and their
number of each size at most `c^{size + perimeter}` (a lattice-animal count). Together these give the area law
`|⟨W(R × T)⟩| ≤ C^{R+T} (c (e^{2β} − 1))^{RT}` at small `β`. None of this reaches the family's couplings.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.StrongConfinement

open MeasureTheory PinnedStiffness
open scoped BigOperators

variable {g : GaugeGroup} {l : ℕ+}

/-! ## 1. One plaquette: the split of the weight -/

/-- The probability that a plaquette is open: `ε = 1 − e^{−2β}`. -/
def eps (β : ℝ) : ℝ := 1 - Real.exp (-(2 * β))

/-- The open weight of a plaquette, `h(u) = (e^{−β(1 − rtr u)} − e^{−2β}) / ε`, in `[0, 1]`. -/
def hw (β : ℝ) (u : g.image) : ℝ := (Real.exp (-β * (1 - rtr u)) - Real.exp (-(2 * β))) / eps β

theorem eps_pos {β : ℝ} (hβ : 0 < β) : 0 < eps β := by
  unfold eps
  have : Real.exp (-(2 * β)) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  linarith

theorem eps_lt_one (β : ℝ) : eps β < 1 := by
  unfold eps
  have := Real.exp_pos (-(2 * β))
  linarith

theorem one_sub_eps (β : ℝ) : 1 - eps β = Real.exp (-(2 * β)) := by unfold eps; ring

/-- **The split of the plaquette weight**: `e^{−β(1 − rtr u)} = (1 − ε) + ε h(u)`. -/
theorem weight_split {β : ℝ} (hβ : 0 < β) (u : g.image) :
    Real.exp (-β * (1 - rtr u)) = (1 - eps β) + eps β * hw β (g := g) u := by
  have he := eps_pos hβ
  unfold hw
  rw [mul_div_cancel₀ _ he.ne', one_sub_eps]
  ring

theorem hw_nonneg {β : ℝ} (hβ : 0 < β) (u : g.image) : 0 ≤ hw β u := by
  unfold hw
  refine div_nonneg ?_ (eps_pos hβ).le
  have h1 := abs_le.mp (abs_rtr_le_one u)
  have : -(2 * β) ≤ -β * (1 - rtr u) := by nlinarith
  linarith [Real.exp_le_exp.mpr this]

theorem hw_le_one {β : ℝ} (hβ : 0 < β) (u : g.image) : hw β u ≤ 1 := by
  unfold hw
  rw [div_le_one (eps_pos hβ)]
  have h1 := abs_le.mp (abs_rtr_le_one u)
  have : -β * (1 - rtr u) ≤ 0 := by nlinarith
  have := Real.exp_le_one_iff.mpr this
  unfold eps
  linarith

theorem continuous_hw (β : ℝ) : Continuous (hw β (g := g)) := by
  unfold hw
  exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_rtr))).sub
    continuous_const).div_const _

/-! ## 2. The expansion over the open plaquettes -/

/-- The plaquette holonomy at `p`. -/
abbrev plaq (U : Configuration g l) (p : Site l × Directions) : g.image := plaquette U p.1 p.2.val.1 p.2.val.2

/-- The weight of a set `S` of open plaquettes: `(1 − ε)^{#closed} ε^{#open}`. -/
def openWeight (β : ℝ) (S : Finset (Site l × Directions)) : ℝ :=
  (1 - eps β) ^ (Finset.univ \ S).card * eps β ^ S.card

theorem openWeight_nonneg {β : ℝ} (hβ : 0 < β) (S : Finset (Site l × Directions)) : 0 ≤ openWeight (l := l) β S := by
  unfold openWeight
  have := eps_lt_one β
  have := eps_pos hβ
  positivity

/-- **The Boltzmann weight as a sum over the open plaquettes**:
`e^{−βE(U)} = Σ_S (1 − ε)^{#closed} ε^{#open} Π_{p ∈ S} h(U_p)`. -/
theorem boltzmann_expand {β : ℝ} (hβ : 0 < β) (U : Configuration g l) :
    Real.exp (-β * wilsonEnergy U)
      = ∑ S ∈ (Finset.univ : Finset (Site l × Directions)).powerset,
          openWeight (l := l) β S * ∏ p ∈ S, hw β (plaq U p) := by
  have hE : -β * wilsonEnergy U = ∑ p : Site l × Directions, -β * (1 - rtr (plaq U p)) := by
    unfold wilsonEnergy
    rw [Finset.mul_sum]
    rfl
  rw [hE, Real.exp_sum]
  simp_rw [weight_split hβ]
  rw [show (∏ p : Site l × Directions, ((1 - eps β) + eps β * hw β (plaq U p)))
      = ∏ p ∈ (Finset.univ : Finset (Site l × Directions)), (eps β * hw β (plaq U p) + (1 - eps β)) by
    refine Finset.prod_congr rfl fun p _ => ?_; ring]
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold openWeight
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
  ring

/-! ## 3. Deletion: the sets containing `A` weigh at most `(ε/(1 − ε))^{|A|}` -/

section Deletion

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- **Deletion.** For an antitone nonnegative weight `Zf` of the open sets and `0 ≤ ε < 1`, the total of the sets
containing `A` is at most `(ε/(1 − ε))^{|A|}` times the total of all sets. -/
theorem sum_superset_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) (Zf : Finset P → ℝ) (hZ0 : ∀ S, 0 ≤ Zf S)
    (hmono : ∀ S T, S ⊆ T → Zf T ≤ Zf S) (A : Finset P) :
    ∑ S ∈ (Finset.univ : Finset P).powerset.filter (fun S => A ⊆ S),
        (1 - ε) ^ (Finset.univ \ S).card * ε ^ S.card * Zf S
      ≤ (ε / (1 - ε)) ^ A.card
        * ∑ S ∈ (Finset.univ : Finset P).powerset, (1 - ε) ^ (Finset.univ \ S).card * ε ^ S.card * Zf S := by
  have hε1 : 0 < 1 - ε := by linarith
  set t : Finset P → ℝ := fun S => (1 - ε) ^ (Finset.univ \ S).card * ε ^ S.card * Zf S with ht
  have ht0 : ∀ S, 0 ≤ t S := fun S => by
    simp only [ht]; exact mul_nonneg (mul_nonneg (pow_nonneg hε1.le _) (pow_nonneg h0 _)) (hZ0 S)
  -- reindex the sets containing `A` by what they add to `A`
  have hre : ∑ S ∈ (Finset.univ : Finset P).powerset.filter (fun S => A ⊆ S), t S
      = ∑ S' ∈ (Finset.univ \ A).powerset, t (A ∪ S') := by
    refine Finset.sum_nbij' (fun S => S \ A) (fun S' => A ∪ S') ?_ ?_ ?_ ?_ ?_
    · intro S _
      simp only [Finset.mem_powerset]
      exact Finset.sdiff_subset_sdiff (Finset.subset_univ S) le_rfl
    · intro S' _
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.subset_univ _, Finset.subset_union_left⟩
    · intro S hS
      have hS' : A ⊆ S := by
        simp only [Finset.mem_filter, Finset.mem_powerset] at hS
        exact hS.2
      exact Finset.union_sdiff_of_subset hS'
    · intro S' hS'
      have hsub : S' ⊆ Finset.univ \ A := by
        simp only [Finset.mem_powerset] at hS'
        exact hS'
      have hd : Disjoint A S' := by
        rw [Finset.disjoint_left]
        intro x hxA hxS
        have := hsub hxS
        simp at this
        exact this hxA
      exact Finset.union_sdiff_cancel_left hd
    · intro S hS
      have hS' : A ⊆ S := (Finset.mem_filter.mp hS).2
      rw [Finset.union_sdiff_of_subset hS']
  rw [hre]
  -- each term loses `(ε/(1 − ε))` per plaquette of `A`
  have hterm : ∀ S' ∈ (Finset.univ \ A).powerset, t (A ∪ S') ≤ (ε / (1 - ε)) ^ A.card * t S' := by
    intro S' hS'
    rw [Finset.mem_powerset] at hS'
    have hd : Disjoint A S' := by
      rw [Finset.disjoint_left]
      intro x hxA hxS
      have := hS' hxS
      simp at this
      exact this hxA
    have hcard : (A ∪ S').card = A.card + S'.card := Finset.card_union_of_disjoint hd
    have hle : (A ∪ S').card ≤ Fintype.card P := Finset.card_le_univ _
    have hc1 : (Finset.univ \ (A ∪ S')).card = Fintype.card P - (A ∪ S').card := Finset.card_univ_sdiff _
    have hc2 : (Finset.univ \ S').card = Fintype.card P - S'.card := Finset.card_univ_sdiff _
    have hc : (Finset.univ \ S').card = (Finset.univ \ (A ∪ S')).card + A.card := by omega
    simp only [ht]
    rw [hc, pow_add, hcard, pow_add, div_pow]
    have hZ := hmono S' (A ∪ S') Finset.subset_union_right
    have hpA : 0 < (1 - ε) ^ A.card := pow_pos hε1 _
    have e : ε ^ A.card / (1 - ε) ^ A.card
        * ((1 - ε) ^ (Finset.univ \ (A ∪ S')).card * (1 - ε) ^ A.card * ε ^ S'.card * Zf S')
        = (1 - ε) ^ (Finset.univ \ (A ∪ S')).card * (ε ^ A.card * ε ^ S'.card) * Zf S' := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hZ
      (mul_nonneg (pow_nonneg hε1.le _) (mul_nonneg (pow_nonneg h0 _) (pow_nonneg h0 _)))
  calc ∑ S' ∈ (Finset.univ \ A).powerset, t (A ∪ S')
      ≤ ∑ S' ∈ (Finset.univ \ A).powerset, (ε / (1 - ε)) ^ A.card * t S' := Finset.sum_le_sum hterm
    _ = (ε / (1 - ε)) ^ A.card * ∑ S' ∈ (Finset.univ \ A).powerset, t S' := by rw [Finset.mul_sum]
    _ ≤ (ε / (1 - ε)) ^ A.card * ∑ S ∈ (Finset.univ : Finset P).powerset, t S := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (div_nonneg h0 hε1.le) _)
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.powerset_mono.mpr (Finset.subset_univ _)) (fun S _ _ => ht0 S)

end Deletion

/-! ## 4. Centre symmetry: a separating field kills the term -/

/-- **A separating centre field kills the term.** If an integer field `k` on the links has coboundary divisible by `q`
on every plaquette of `S` and `ω^{⟨k, γ⟩} ≠ 1`, then `∫ W(γ) Π_{p ∈ S} h(U_p) = 0` for every weight `h`. -/
theorem integral_vanish (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    {z : g.image} {ω : ℂ} (hz : IsScalar z ω) {q : ℕ} (hzq : z ^ q = 1) (k : Site l × Axis → ℤ)
    (S : Finset (Site l × Directions)) (h : g.image → ℝ) (hh : Continuous h)
    (hS : ∀ p ∈ S, (q : ℤ) ∣ plaqCoboundary k p) (γ : List (Step l)) (hγ : ω ^ linkPairing k γ ≠ 1) :
    ∫ U, wilsonLoop U γ * ∏ p ∈ S, (h (plaq U p) : ℂ) ∂(Measure.pi fun _ : Site l × Axis => haar) = 0 := by
  set μ : Measure (Configuration g l) := Measure.pi fun _ : Site l × Axis => haar
  set F : Configuration g l → ℂ := fun U => wilsonLoop U γ * ∏ p ∈ S, (h (plaq U p) : ℂ) with hF
  have hFc : Continuous F := by
    refine (continuous_wilsonLoop γ).mul (continuous_finsetProd _ fun p _ => ?_)
    exact Complex.continuous_ofReal.comp (hh.comp (PinnedStiffness.continuous_plaquette _ _ _))
  have hT := measurePreserving_linkTwist (l := l) haar z k
  have hmap := integral_map (μ := μ) hT.measurable.aemeasurable hFc.aestronglyMeasurable
  rw [hT.map_eq] at hmap
  have htw : ∀ U, F (linkTwist z k U) = ω ^ linkPairing k γ * F U := by
    intro U
    simp only [hF]
    rw [wilsonLoop_linkTwist hz k U γ]
    have hp : ∀ p ∈ S, (h (plaq (linkTwist z k U) p) : ℂ) = (h (plaq U p) : ℂ) := by
      intro p hp
      simp only [plaq]
      rw [PinnedStiffness.plaquette_linkTwist hz.central k U p]
      obtain ⟨m, hm⟩ := hS p hp
      rw [hm, zpow_mul, zpow_natCast, hzq, one_zpow, one_mul]
    rw [Finset.prod_congr rfl hp]
    ring
  have hfix : ∫ U, F U ∂μ = ω ^ linkPairing k γ * ∫ U, F U ∂μ := by
    rw [← integral_const_mul]
    calc ∫ U, F U ∂μ = ∫ U, F (linkTwist z k U) ∂μ := hmap
      _ = ∫ U, ω ^ linkPairing k γ * F U ∂μ := integral_congr_ae (ae_of_all _ htw)
  have h1 : (1 - ω ^ linkPairing k γ) * ∫ U, F U ∂μ = 0 := by
    rw [sub_mul, one_mul, ← hfix, sub_self]
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact absurd (sub_eq_zero.mp h2).symm hγ
  · exact h2

/-! ## 5. The reduction to a witness family -/

/-- **A witness family for the loop `γ`**: every set of open plaquettes contains a member of `𝒲` or admits a centre
field separating it from the loop. -/
def SpanWitness (ω : ℂ) (q : ℕ) (γ : List (Step l)) (𝒲 : Finset (Finset (Site l × Directions))) : Prop :=
  ∀ S : Finset (Site l × Directions), (∃ A ∈ 𝒲, A ⊆ S) ∨
    ∃ k : Site l × Axis → ℤ, (∀ p ∈ S, (q : ℤ) ∣ plaqCoboundary k p) ∧ ω ^ linkPairing k γ ≠ 1

/-- The trivial witness family `{∅}`: the bound is `1`. -/
theorem spanWitness_empty (ω : ℂ) (q : ℕ) (γ : List (Step l)) : SpanWitness (l := l) ω q γ {∅} :=
  fun _ => Or.inl ⟨∅, Finset.mem_singleton_self _, Finset.empty_subset _⟩

/-- **The strong-coupling bound on a Wilson loop by a witness family**: on every torus, at every `β > 0`, for every
gauge group with a scalar centre element of finite order, `|⟨W(γ)⟩| ≤ Σ_{A ∈ 𝒲} (e^{2β} − 1)^{|A|}`. -/
theorem wilson_le_witness (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    {β : ℝ} (hβ : 0 < β) {z : g.image} {ω : ℂ} (hz : IsScalar z ω) {q : ℕ} (hzq : z ^ q = 1)
    (γ : List (Step l)) (𝒲 : Finset (Finset (Site l × Directions))) (hW : SpanWitness ω q γ 𝒲) :
    ‖∫ U, wilsonLoop U γ ∂wilsonLaw g l β haar‖ ≤ ∑ A ∈ 𝒲, (Real.exp (2 * β) - 1) ^ A.card := by
  set μ : Measure (Configuration g l) := Measure.pi fun _ : Site l × Axis => haar with hμ
  have hε0 := eps_pos hβ
  have hε1 := eps_lt_one β
  -- the pieces
  have hcont : ∀ S : Finset (Site l × Directions),
      Continuous fun U : Configuration g l => ∏ p ∈ S, hw β (plaq U p) := fun S =>
    continuous_finsetProd _ fun p _ => (continuous_hw β).comp (PinnedStiffness.continuous_plaquette _ _ _)
  have hprod1 : ∀ (S : Finset (Site l × Directions)) (U : Configuration g l),
      0 ≤ ∏ p ∈ S, hw β (plaq U p) ∧ ∏ p ∈ S, hw β (plaq U p) ≤ 1 := fun S U =>
    ⟨Finset.prod_nonneg fun p _ => hw_nonneg hβ _,
      Finset.prod_le_one (fun p _ => hw_nonneg hβ _) fun p _ => hw_le_one hβ _⟩
  have hint : ∀ S : Finset (Site l × Directions),
      Integrable (fun U : Configuration g l => ∏ p ∈ S, hw β (plaq U p)) μ := fun S =>
    Integrable.of_bound (hcont S).aestronglyMeasurable 1 (ae_of_all _ fun U => by
      rw [Real.norm_of_nonneg (hprod1 S U).1]; exact (hprod1 S U).2)
  have hintW : ∀ S : Finset (Site l × Directions),
      Integrable (fun U : Configuration g l => wilsonLoop U γ * ∏ p ∈ S, (hw β (plaq U p) : ℂ)) μ := by
    intro S
    refine Integrable.of_bound ((continuous_wilsonLoop γ).mul (continuous_finsetProd _ fun p _ =>
      Complex.continuous_ofReal.comp ((continuous_hw β).comp
        (PinnedStiffness.continuous_plaquette _ _ _)))).aestronglyMeasurable 1 (ae_of_all _ fun U => ?_)
    rw [norm_mul, norm_prod]
    have hn : ∀ p ∈ S, ‖(hw β (plaq U p) : ℂ)‖ = hw β (plaq U p) := fun p _ => by
      rw [Complex.norm_real, Real.norm_of_nonneg (hw_nonneg hβ _)]
    rw [Finset.prod_congr rfl hn]
    have := norm_wilsonLoop_le_one U γ
    have h2 := hprod1 S U
    nlinarith [norm_nonneg (wilsonLoop U γ)]
  set Zf : Finset (Site l × Directions) → ℝ := fun S => ∫ U, ∏ p ∈ S, hw β (plaq U p) ∂μ with hZf
  set J : Finset (Site l × Directions) → ℂ := fun S =>
    ∫ U, wilsonLoop U γ * ∏ p ∈ S, (hw β (plaq U p) : ℂ) ∂μ with hJ
  have hZf0 : ∀ S, 0 ≤ Zf S := fun S =>
    integral_nonneg fun U => Finset.prod_nonneg fun p _ => hw_nonneg hβ _
  have hZmono : ∀ S T, S ⊆ T → Zf T ≤ Zf S := by
    intro S T hST
    refine integral_mono (hint T) (hint S) fun U => ?_
    show ∏ p ∈ T, hw β (plaq U p) ≤ ∏ p ∈ S, hw β (plaq U p)
    rw [← Finset.prod_sdiff hST]
    have h1 : ∏ p ∈ T \ S, hw β (plaq U p) ≤ 1 :=
      Finset.prod_le_one (fun p _ => hw_nonneg hβ _) fun p _ => hw_le_one hβ _
    have h2 : 0 ≤ ∏ p ∈ S, hw β (plaq U p) := Finset.prod_nonneg fun p _ => hw_nonneg hβ _
    nlinarith
  have hJle : ∀ S, ‖J S‖ ≤ Zf S := by
    intro S
    calc ‖J S‖ ≤ ∫ U, ‖wilsonLoop U γ * ∏ p ∈ S, (hw β (plaq U p) : ℂ)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ U, ∏ p ∈ S, hw β (plaq U p) ∂μ := by
          refine integral_mono (hintW S).norm (hint S) fun U => ?_
          show ‖wilsonLoop U γ * ∏ p ∈ S, (hw β (plaq U p) : ℂ)‖ ≤ ∏ p ∈ S, hw β (plaq U p)
          rw [norm_mul, norm_prod]
          have hn : ∀ p ∈ S, ‖(hw β (plaq U p) : ℂ)‖ = hw β (plaq U p) := fun p _ => by
            rw [Complex.norm_real, Real.norm_of_nonneg (hw_nonneg hβ _)]
          rw [Finset.prod_congr rfl hn]
          have := norm_wilsonLoop_le_one U γ
          have h2 : 0 ≤ ∏ p ∈ S, hw β (plaq U p) := Finset.prod_nonneg fun p _ => hw_nonneg hβ _
          nlinarith
  have hJ0 : ∀ S, ¬ (∃ A ∈ 𝒲, A ⊆ S) → J S = 0 := by
    intro S hS
    rcases hW S with h | ⟨k, hk, hγk⟩
    · exact absurd h hS
    · exact integral_vanish haar hz hzq k S (hw β) (continuous_hw β) hk γ hγk
  -- the partition function and the numerator, expanded
  set Zβ : ℝ := ∫ V, Real.exp (-β * wilsonEnergy V) ∂μ with hZβ
  have hZβpos : 0 < Zβ := integral_exp_pos (integrable_wilsonWeight (l := l) β haar)
  have hZexp : Zβ = ∑ S ∈ (Finset.univ : Finset (Site l × Directions)).powerset, openWeight (l := l) β S * Zf S := by
    rw [hZβ]
    simp_rw [boltzmann_expand hβ]
    rw [integral_finsetSum _ fun S _ => (hint S).const_mul _]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [integral_const_mul]
  have hnum : ∫ U, (Real.exp (-β * wilsonEnergy U) : ℂ) * wilsonLoop U γ ∂μ
      = ∑ S ∈ (Finset.univ : Finset (Site l × Directions)).powerset, (openWeight (l := l) β S : ℂ) * J S := by
    simp_rw [boltzmann_expand hβ]
    have e : ∀ U : Configuration g l, ((∑ S ∈ (Finset.univ : Finset (Site l × Directions)).powerset, openWeight (l := l) β S * ∏ p ∈ S, hw β (plaq U p) : ℝ) : ℂ)
        * wilsonLoop U γ = ∑ S ∈ (Finset.univ : Finset (Site l × Directions)).powerset, (openWeight (l := l) β S : ℂ)
          * (wilsonLoop U γ * ∏ p ∈ S, (hw β (plaq U p) : ℂ)) := by
      intro U
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun S _ => ?_
      ring
    simp_rw [e]
    rw [integral_finsetSum _ fun S _ => (hintW S).const_mul _]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [integral_const_mul]
  -- the expectation
  have hexp : ∫ U, wilsonLoop U γ ∂wilsonLaw g l β haar
      = (∫ U, (Real.exp (-β * wilsonEnergy U) : ℂ) * wilsonLoop U γ ∂μ) / (Zβ : ℂ) := by
    rw [integral_wilsonLaw_eq β haar]
    rw [div_eq_mul_inv, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    show ((Real.exp (-β * wilsonEnergy U) / Zβ : ℝ) : ℂ) * wilsonLoop U γ
      = (Real.exp (-β * wilsonEnergy U) : ℂ) * wilsonLoop U γ * (Zβ : ℂ)⁻¹
    push_cast
    ring
  -- the bound on the numerator
  have hbound : ‖∑ S ∈ (Finset.univ : Finset (Site l × Directions)).powerset, (openWeight (l := l) β S : ℂ) * J S‖
      ≤ (∑ A ∈ 𝒲, (Real.exp (2 * β) - 1) ^ A.card) * Zβ := by
    have hδ : eps β / (1 - eps β) = Real.exp (2 * β) - 1 := by
      rw [one_sub_eps, div_eq_iff (Real.exp_pos _).ne']
      unfold eps
      rw [sub_mul, ← Real.exp_add, one_mul]
      simp
    have hcS : ∀ S, 0 ≤ openWeight (l := l) β S := openWeight_nonneg hβ
    have hite : ∀ (A S : Finset (Site l × Directions)),
        0 ≤ (if A ⊆ S then openWeight (l := l) β S * Zf S else 0) := fun A S => by
      split_ifs
      · exact mul_nonneg (hcS S) (hZf0 S)
      · exact le_refl 0
    have step1 : ‖∑ S ∈ (Finset.univ : Finset (Site l × Directions)).powerset,
          (openWeight (l := l) β S : ℂ) * J S‖
        ≤ ∑ S ∈ (Finset.univ : Finset (Site l × Directions)).powerset, openWeight (l := l) β S * ‖J S‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hcS S)]
    have step2 : ∀ S ∈ (Finset.univ : Finset (Site l × Directions)).powerset,
        openWeight (l := l) β S * ‖J S‖
          ≤ ∑ A ∈ 𝒲, (if A ⊆ S then openWeight (l := l) β S * Zf S else 0) := by
      intro S _
      by_cases hS : ∃ A ∈ 𝒲, A ⊆ S
      · obtain ⟨A, hA, hAS⟩ := hS
        calc openWeight (l := l) β S * ‖J S‖ ≤ openWeight (l := l) β S * Zf S :=
              mul_le_mul_of_nonneg_left (hJle S) (hcS S)
          _ = (if A ⊆ S then openWeight (l := l) β S * Zf S else 0) := by rw [if_pos hAS]
          _ ≤ ∑ A' ∈ 𝒲, (if A' ⊆ S then openWeight (l := l) β S * Zf S else 0) :=
              Finset.single_le_sum (f := fun A' => if A' ⊆ S then openWeight (l := l) β S * Zf S else 0)
                (fun A' _ => hite A' S) hA
      · rw [hJ0 S hS, norm_zero, mul_zero]
        exact Finset.sum_nonneg fun A' _ => hite A' S
    have step3 : ∑ S ∈ (Finset.univ : Finset (Site l × Directions)).powerset,
          ∑ A ∈ 𝒲, (if A ⊆ S then openWeight (l := l) β S * Zf S else 0)
        = ∑ A ∈ 𝒲, ∑ S ∈ (Finset.univ : Finset (Site l × Directions)).powerset.filter (fun S => A ⊆ S),
            openWeight (l := l) β S * Zf S := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.sum_filter]
    have step4 : ∀ A ∈ 𝒲,
        ∑ S ∈ (Finset.univ : Finset (Site l × Directions)).powerset.filter (fun S => A ⊆ S),
            openWeight (l := l) β S * Zf S
          ≤ (Real.exp (2 * β) - 1) ^ A.card * Zβ := by
      intro A _
      have h := sum_superset_le (P := Site l × Directions) hε0.le hε1 Zf hZf0 hZmono A
      rw [hδ] at h
      rw [hZexp]
      exact h
    calc ‖∑ S ∈ (Finset.univ : Finset (Site l × Directions)).powerset, (openWeight (l := l) β S : ℂ) * J S‖
        ≤ ∑ S ∈ (Finset.univ : Finset (Site l × Directions)).powerset, openWeight (l := l) β S * ‖J S‖ := step1
      _ ≤ ∑ S ∈ (Finset.univ : Finset (Site l × Directions)).powerset,
            ∑ A ∈ 𝒲, (if A ⊆ S then openWeight (l := l) β S * Zf S else 0) := Finset.sum_le_sum step2
      _ = ∑ A ∈ 𝒲, ∑ S ∈ (Finset.univ : Finset (Site l × Directions)).powerset.filter (fun S => A ⊆ S),
            openWeight (l := l) β S * Zf S := step3
      _ ≤ ∑ A ∈ 𝒲, (Real.exp (2 * β) - 1) ^ A.card * Zβ := Finset.sum_le_sum step4
      _ = (∑ A ∈ 𝒲, (Real.exp (2 * β) - 1) ^ A.card) * Zβ := by rw [Finset.sum_mul]
  rw [hexp, norm_div, Complex.norm_real, Real.norm_of_nonneg hZβpos.le, div_le_iff₀ hZβpos, hnum]
  exact hbound

end YangMills.StrongConfinement
