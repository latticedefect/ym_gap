import YMGap.StrongRange
import YMGap.FlipContraction

/-!
# The Wilson flips: the strong end through the flip, to `β < log(19/17)/2 ≈ 0.0556` (2026-11-22)

Tom, 2026-11-22: "yeah strong should be the flip and the ewak the half step rotation", then "Build them".
`FlipContraction` is the abstract core (one flip's influence is `tanh β`; the sweeps leak a small weighted mass).
This file writes the flips on their lattice and runs the argument to their partition functions.

## What is here

**The flip of a link** (`flip haar β Q e`): resample the link `e` from its law given the others, with only the
plaquettes of `Q` in the action, `flip F U = ∫ F(U[e ↦ u]) w_Q(U[e ↦ u]) du / ∫ w_Q(U[e ↦ u]) du`.
* `mp_update`, `integral_resample`: resampling one link preserves the product of the Haar measures.
* **`integral_boost_flip`**, **`gm_flip`**: the flip preserves the expectation with the plaquettes of `Q`; with all
  plaquettes, `wilsonLaw` (`gm_univ`).
* `flip_update`: the flip does not read its own link. **`flip_univ_eq`**: on a link all of whose plaquettes lie in
  `Q`, the flip with all plaquettes is the flip with those of `Q`.
* **`flip_influence`**: if `U` and `V` differ only at a link `e' ≠ e`, the flips at `e` differ by at most
  `d(e') + tanh(|β| k(e, e')) d(e)`, `k(e, e')` the number of plaquettes through both (`FlipContraction.tilt_two_tanh`:
  the two laws of `e` are tilts of each other by a factor in `[K e^{−2|β|k}, K e^{2|β|k}]`).
* **`sum_kk_le`**: in four dimensions, `Σ_{e' ≠ e} k(e, e') ≤ 18` (six plaquettes through a link, three other links
  on each). `row_le`: the weighted row sums of the influences are at most `18 λ tanh |β|`.

**The torus against the box** (`FlipContraction.leak` on their lattice).
* `isFlip_univ`: the Wilson flips are flips in the abstract sense. `gm_iterate`: sweeps of flips on links whose
  plaquettes lie in `Q` preserve `gm Q`. `abs_gm_sub_le`: `gm Q` is an average.
* **`gm_univ_sub_gm_le`**: with weights that grow by at most `λ` across a plaquette and `18 λ tanh |β| < 1`, the full
  expectation and the expectation with only the plaquettes of `Q` differ by at most `2 (Σ w d)/W`.
* **`torus_sub_box_flip`**: with the weight `λ^{(m−1) − min(depth − 1, m − 1)}` (`BoxPotential.boxPot`), a box
  observable with values in `[0, c]` read at depth `m` has full and box expectations within `2 c · #links/λ^{m−1}`.
* **`torusMean_sub_le_flip`**: two lattices of sides at least `R₀ + 2m`, within `4 c · #links/λ^{m−1}`
  (`BoxEmbedding.gibbsMean_interior_cast`: the box expectations are the same number).

**The defects.**
* `plaquetteMean_sub_le_flip`: one plaquette on the tori of sides `n` and `2n`, within `512/λ^{⌊(n−2)/2⌋−1}`.
* **`abs_doublingDefect_le_flip`**: `|D(n)| ≤ 3072 β n⁴ / λ^{⌊(n−2)/2⌋−1}` for `18 λ tanh β < 1` (the coupling
  derivative of `StrongDefect` and the mean value theorem).
* **`doublingDefect_decays_flip`**, **`timeDefect_decays_flip`**: for every `0 ≤ β` with `18 tanh β < 1`, every gauge
  group, the box defect and the time defect at the torus's own period fall like `K e^{−r n}`.
* **`flip_edge_iff`**: `18 tanh β < 1 ↔ β < log(19/17)/2 ≈ 0.0556`; `flip_range_of_le`: the range contains
  `[0, 1/20]`; **`flip_range_wider`**: twelve times `StrongRange`'s edge, more than six hundred times
  `StrongDefect`'s.

## What it does not do

It widens the strong end and changes nothing else. The SU(2) crossover at time extent 4 is at `β ≈ 2.3`
(`scratch_crossover/RESULTS.md`), about forty times `1/20`, and their family's couplings are above `6.5·10⁵`. Past
`log(19/17)/2` the influences no longer sum below one: Dobrushin's condition is a strong-coupling condition, and the
crossover needs something else (Tom's weak side, the half-step rotation, not started).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.WilsonFlip

open MeasureTheory Function
open YangMills.FlipContraction

variable {g : GaugeGroup} {l : ℕ+}

/-! ## 1. Resampling one link -/

section Resample

variable (haar : Measure g.image) [IsProbabilityMeasure haar]

/-- **Resampling a link preserves the product measure.** -/
theorem mp_update (e : Site l × Axis) :
    MeasurePreserving (fun p : Configuration g l × g.image => update p.1 e p.2)
      ((Measure.pi fun _ : Site l × Axis => haar).prod haar) (Measure.pi fun _ : Site l × Axis => haar) := by
  refine ⟨measurable_update', ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : Configuration g l × g.image => update p.1 e p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi (update s e Set.univ)) ×ˢ (s e) := by
    ext ⟨X, u⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, ?_⟩
      · by_cases hi : i = e
        · subst hi
          simp
        · have h1 := h i
          rw [update_of_ne hi] at h1 ⊢
          exact h1
      · have h1 := h e
        simpa using h1
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = e
      · subst hi
        simpa using h2
      · have h3 := h1 i
        rw [update_of_ne hi] at h3 ⊢
        exact h3
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  have hupd : ∀ i, haar (update s e Set.univ i) = update (fun i => haar (s i)) e 1 i := by
    intro i
    by_cases hi : i = e
    · subst hi
      simp
    · simp [update_of_ne hi]
  simp_rw [hupd]
  rw [Finset.prod_update_of_mem (Finset.mem_univ e), one_mul, Finset.sdiff_singleton_eq_erase,
    Finset.prod_erase_mul _ _ (Finset.mem_univ e)]

/-- **The integral is unchanged by resampling a link.** -/
theorem integral_resample (e : Site l × Axis) {F : Configuration g l → ℝ} (hF : Measurable F) {c : ℝ}
    (hc : ∀ U, |F U| ≤ c) :
    ∫ U, F U ∂(Measure.pi fun _ : Site l × Axis => haar)
      = ∫ U, ∫ u, F (update U e u) ∂haar ∂(Measure.pi fun _ : Site l × Axis => haar) := by
  have mp := mp_update haar e
  have hm : Measurable fun p : Configuration g l × g.image => F (update p.1 e p.2) :=
    hF.comp measurable_update'
  have hi : Integrable (fun p : Configuration g l × g.image => F (update p.1 e p.2))
      ((Measure.pi fun _ : Site l × Axis => haar).prod haar) :=
    Integrable.of_bound hm.aestronglyMeasurable c (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]
      exact hc _)
  calc ∫ U, F U ∂(Measure.pi fun _ : Site l × Axis => haar)
      = ∫ U, F U ∂(Measure.map (fun p : Configuration g l × g.image => update p.1 e p.2)
          ((Measure.pi fun _ : Site l × Axis => haar).prod haar)) := by rw [mp.map_eq]
    _ = ∫ p, F (update p.1 e p.2) ∂((Measure.pi fun _ : Site l × Axis => haar).prod haar) :=
        integral_map mp.aemeasurable (by rw [mp.map_eq]; exact hF.aestronglyMeasurable)
    _ = _ := integral_prod _ hi

end Resample

/-! ## 2. The flip -/

section Flip

variable (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ)

/-- The numerator of the flip at `e`. -/
def flipNum (Q : Finset (Site l × Directions)) (e : Site l × Axis) (F : Configuration g l → ℝ)
    (U : Configuration g l) : ℝ :=
  ∫ u, F (update U e u) * boostOn β Q (update U e u) ∂haar

/-- The denominator of the flip at `e`: the mass of the law of `e` given the other links. -/
def flipDen (Q : Finset (Site l × Directions)) (e : Site l × Axis) (U : Configuration g l) : ℝ :=
  ∫ u, boostOn β Q (update U e u) ∂haar

/-- **The flip of the link `e`**: its law given the other links, with the plaquettes of `Q` in the action. -/
def flip (Q : Finset (Site l × Directions)) (e : Site l × Axis) (F : Configuration g l → ℝ)
    (U : Configuration g l) : ℝ :=
  flipNum haar β Q e F U / flipDen haar β Q e U

/-- The expectation of a real function with the plaquettes of `Q` in the action. -/
def gm (Q : Finset (Site l × Directions)) (G : Configuration g l → ℝ) : ℝ :=
  (∫ U, boostOn β Q U * G U ∂(Measure.pi fun _ : Site l × Axis => haar)) / partOn β haar Q

variable {haar β}

lemma integrable_boost_update (Q : Finset (Site l × Directions)) (e : Site l × Axis) (U : Configuration g l) :
    Integrable (fun u => boostOn β Q (update U e u)) haar :=
  Integrable.of_bound ((measurable_boostOn β Q).comp (measurable_update U)).aestronglyMeasurable
    (Real.exp (2 * |β|) ^ Q.card) (ae_of_all _ fun u => by
      rw [Real.norm_of_nonneg (boostOn_pos β Q _).le]
      exact boostOn_le β Q _)

lemma integrable_mul_boost_update (Q : Finset (Site l × Directions)) (e : Site l × Axis) (U : Configuration g l)
    {F : Configuration g l → ℝ} (hF : Measurable F) {c : ℝ} (hc : ∀ U, |F U| ≤ c) :
    Integrable (fun u => F (update U e u) * boostOn β Q (update U e u)) haar :=
  Integrable.of_bound ((hF.comp (measurable_update U)).mul
    ((measurable_boostOn β Q).comp (measurable_update U))).aestronglyMeasurable
    (c * Real.exp (2 * |β|) ^ Q.card) (ae_of_all _ fun u => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (boostOn_pos β Q _).le]
      exact mul_le_mul (hc (update U e u)) (boostOn_le β Q (update U e u)) (boostOn_pos β Q (update U e u)).le
        ((abs_nonneg _).trans (hc (update U e u))))

lemma one_le_flipDen (Q : Finset (Site l × Directions)) (e : Site l × Axis) (U : Configuration g l) :
    1 ≤ flipDen haar β Q e U := by
  have h := integral_mono (integrable_const (1 : ℝ)) (integrable_boost_update (haar := haar) (β := β) Q e U)
    (fun u => one_le_boostOn β Q _)
  simpa [flipDen] using h

lemma flipDen_pos (Q : Finset (Site l × Directions)) (e : Site l × Axis) (U : Configuration g l) :
    0 < flipDen haar β Q e U :=
  zero_lt_one.trans_le (one_le_flipDen Q e U)

/-- The flip does not read its own link. -/
lemma flip_update (Q : Finset (Site l × Directions)) (e : Site l × Axis) (F : Configuration g l → ℝ)
    (U : Configuration g l) (v : g.image) :
    flip haar β Q e F (update U e v) = flip haar β Q e F U := by
  simp [flip, flipNum, flipDen, update_idem]

lemma flip_eq_of_agree (Q : Finset (Site l × Directions)) (e : Site l × Axis) (F : Configuration g l → ℝ)
    {U V : Configuration g l} (h : ∀ j, j ≠ e → U j = V j) :
    flip haar β Q e F U = flip haar β Q e F V := by
  have hU : U = update V e (U e) := by
    funext j
    by_cases hj : j = e
    · rw [hj]
      simp
    · rw [update_of_ne hj]
      exact h j hj
  rw [hU, flip_update]

lemma measurable_flip (Q : Finset (Site l × Directions)) (e : Site l × Axis) {F : Configuration g l → ℝ}
    (hF : Measurable F) : Measurable (flip haar β Q e F) := by
  have hN : Measurable (flipNum haar β Q e F) := by
    have hf : Measurable (fun p : Configuration g l × g.image =>
        F (update p.1 e p.2) * boostOn β Q (update p.1 e p.2)) :=
      (hF.comp measurable_update').mul ((measurable_boostOn β Q).comp measurable_update')
    exact (hf.stronglyMeasurable.integral_prod_right' (ν := haar)).measurable
  have hD : Measurable (flipDen haar β Q e) := by
    have hf : Measurable (fun p : Configuration g l × g.image => boostOn β Q (update p.1 e p.2)) :=
      (measurable_boostOn β Q).comp measurable_update'
    exact (hf.stronglyMeasurable.integral_prod_right' (ν := haar)).measurable
  exact hN.div hD

lemma abs_flip_le (Q : Finset (Site l × Directions)) (e : Site l × Axis) {F : Configuration g l → ℝ}
    (hF : Measurable F) {c : ℝ} (hc : ∀ U, |F U| ≤ c) (U : Configuration g l) :
    |flip haar β Q e F U| ≤ c := by
  have hD := flipDen_pos (haar := haar) (β := β) Q e U
  have hN : |flipNum haar β Q e F U| ≤ c * flipDen haar β Q e U := by
    unfold flipNum flipDen
    rw [← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono
      (integrable_mul_boost_update Q e U hF hc).abs ((integrable_boost_update Q e U).const_mul c) fun u => ?_)
    simp only
    rw [abs_mul, abs_of_pos (boostOn_pos β Q _)]
    exact mul_le_mul_of_nonneg_right (hc _) (boostOn_pos β Q _).le
  unfold flip
  rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]
  exact hN

/-- **The flip preserves the expectation with the plaquettes of `Q`.** -/
theorem integral_boost_flip (Q : Finset (Site l × Directions)) (e : Site l × Axis) {F : Configuration g l → ℝ}
    (hF : Measurable F) {c : ℝ} (hc : ∀ U, |F U| ≤ c) :
    ∫ U, boostOn β Q U * flip haar β Q e F U ∂(Measure.pi fun _ : Site l × Axis => haar)
      = ∫ U, boostOn β Q U * F U ∂(Measure.pi fun _ : Site l × Axis => haar) := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc fun _ => 1)
  have hB : ∀ U : Configuration g l, |boostOn β Q U| ≤ Real.exp (2 * |β|) ^ Q.card := fun U => by
    rw [abs_of_pos (boostOn_pos β Q U)]
    exact boostOn_le β Q U
  have hφ : Measurable fun U => boostOn β Q U * flip haar β Q e F U :=
    (measurable_boostOn β Q).mul (measurable_flip Q e hF)
  have hφb : ∀ U, |boostOn β Q U * flip haar β Q e F U| ≤ Real.exp (2 * |β|) ^ Q.card * c := fun U => by
    rw [abs_mul]
    exact mul_le_mul (hB U) (abs_flip_le Q e hF hc U) (abs_nonneg _) (by positivity)
  have hψ : Measurable fun U => F U * boostOn β Q U := hF.mul (measurable_boostOn β Q)
  have hψb : ∀ U, |F U * boostOn β Q U| ≤ c * Real.exp (2 * |β|) ^ Q.card := fun U => by
    rw [abs_mul]
    exact mul_le_mul (hc U) (hB U) (abs_nonneg _) hc0
  rw [integral_resample haar e hφ hφb]
  have hinner : ∀ U : Configuration g l,
      ∫ u, boostOn β Q (update U e u) * flip haar β Q e F (update U e u) ∂haar = flipNum haar β Q e F U := by
    intro U
    simp_rw [flip_update]
    rw [integral_mul_const]
    have hD := flipDen_pos (haar := haar) (β := β) Q e U
    show flipDen haar β Q e U * (flipNum haar β Q e F U / flipDen haar β Q e U) = _
    field_simp
  simp_rw [hinner]
  have hback := integral_resample haar e hψ hψb
  unfold flipNum
  rw [← hback]
  congr 1
  funext U
  ring

/-- **The flip preserves `gm Q`.** -/
theorem gm_flip (Q : Finset (Site l × Directions)) (e : Site l × Axis) {F : Configuration g l → ℝ}
    (hF : Measurable F) {c : ℝ} (hc : ∀ U, |F U| ≤ c) :
    gm haar β Q (flip haar β Q e F) = gm haar β Q F := by
  unfold gm
  rw [integral_boost_flip Q e hF hc]

/-- The real `gm` against the complex `gibbsMean`. -/
theorem gibbsMean_ofReal (Q : Finset (Site l × Directions)) (G : Configuration g l → ℝ) :
    gibbsMean β haar Q (fun U => (G U : ℂ)) = ((gm haar β Q G : ℝ) : ℂ) := by
  unfold gibbsMean gm
  rw [Complex.ofReal_div]
  congr 1
  rw [← integral_complex_ofReal]
  congr 1
  funext U
  push_cast
  ring

/-- With all plaquettes, `gm` is the expectation under `wilsonLaw`. -/
theorem gm_univ {G : Configuration g l → ℝ} :
    gm haar β Finset.univ G = ∫ U, G U ∂wilsonLaw g l β haar := by
  have h := gibbsMean_univ (β := β) (haar := haar) (fun U : Configuration g l => (G U : ℂ))
  rw [gibbsMean_ofReal, integral_complex_ofReal] at h
  exact_mod_cast h

/-- `boostOn` as one exponential. -/
lemma boostOn_eq_exp (Q : Finset (Site l × Directions)) (X : Configuration g l) :
    boostOn β Q X = Real.exp (∑ p ∈ Q, (2 * max β 0 - β * plaqTerm X p)) := by
  unfold boostOn boost
  rw [Real.exp_sum]

/-- **Locality**: on a link all of whose plaquettes lie in `Q`, the flip with all plaquettes is the flip with
those of `Q`. -/
theorem flip_univ_eq (Q : Finset (Site l × Directions)) (e : Site l × Axis)
    (hQ : ∀ p : Site l × Directions, e ∈ plaqLinks p → p ∈ Q) (F : Configuration g l → ℝ) (U : Configuration g l) :
    flip haar β Finset.univ e F U = flip haar β Q e F U := by
  have hsplit : ∀ X : Configuration g l, boostOn β Finset.univ X = boostOn β (Finset.univ \ Q) X * boostOn β Q X :=
    fun X => (boostOn_sdiff_mul β (Finset.subset_univ Q) X).symm
  have hconst : ∀ u, boostOn β (Finset.univ \ Q) (update U e u) = boostOn β (Finset.univ \ Q) U := by
    intro u
    unfold boostOn
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpQ : p ∉ Q := (Finset.mem_sdiff.mp hp).2
    have hep : e ∉ plaqLinks p := fun h => hpQ (hQ p h)
    exact boost_congr β p fun e' he' => update_of_ne (show e' ≠ e from fun h => hep (h ▸ he')) _ _
  set B := boostOn β (Finset.univ \ Q) U
  have hB : 0 < B := boostOn_pos β _ U
  have hN : flipNum haar β Finset.univ e F U = B * flipNum haar β Q e F U := by
    unfold flipNum
    rw [← integral_const_mul]
    congr 1
    funext u
    rw [hsplit, hconst]
    ring
  have hD : flipDen haar β Finset.univ e U = B * flipDen haar β Q e U := by
    unfold flipDen
    rw [← integral_const_mul]
    congr 1
    funext u
    rw [hsplit, hconst]
  unfold flip
  rw [hN, hD, mul_div_mul_left _ _ hB.ne']

end Flip

/-! ## 3. The influence of a flip on a neighbour -/

section Influence

variable (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ)

lemma tanh_nonneg' {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr hx) (Real.cosh_pos x).le

/-- The number of plaquettes through both `e` and `e'`. -/
def kk (e e' : Site l × Axis) : ℕ :=
  (Finset.univ.filter fun p : Site l × Directions => e ∈ plaqLinks p ∧ e' ∈ plaqLinks p).card

/-- The influence coefficient of the flip at `e` on the link `e'`. -/
def Cw (e e' : Site l × Axis) : ℝ := if e' = e then 0 else Real.tanh (|β| * kk e e')

lemma Cw_nonneg (e e' : Site l × Axis) : 0 ≤ Cw β e e' := by
  unfold Cw
  split_ifs
  · exact le_rfl
  · exact tanh_nonneg' (by positivity)

/-- A function of `u` whose values differ by at most `ω` lies in an interval `[c, c + ω]`. -/
lemma range_of_osc {Y : Type*} [Nonempty Y] (φ : Y → ℝ) {ω : ℝ} (h : ∀ u u', |φ u - φ u'| ≤ ω) :
    ∃ c, ∀ u, c ≤ φ u ∧ φ u ≤ c + ω := by
  obtain ⟨u₀⟩ := ‹Nonempty Y›
  have hbdd : BddBelow (Set.range φ) := ⟨φ u₀ - ω, by
    rintro _ ⟨u, rfl⟩
    have := (abs_le.mp (h u u₀)).1
    linarith⟩
  refine ⟨⨅ u, φ u, fun u => ⟨ciInf_le hbdd u, ?_⟩⟩
  have : φ u - ω ≤ ⨅ u, φ u := le_ciInf fun u' => by
    have := (abs_le.mp (h u u')).2
    linarith
  linarith

/-- **The influence of the flip at `e` on a link `e' ≠ e`.** -/
theorem flip_influence {F : Configuration g l → ℝ} (hF : Measurable F) {c : ℝ} (hc : ∀ U, |F U| ≤ c)
    {d : Site l × Axis → ℝ} (hd : OscBound (X := fun _ => g.image) F d) {e e' : Site l × Axis} (_hne : e' ≠ e)
    {U V : Configuration g l} (hUV : ∀ j, j ≠ e' → U j = V j) :
    |flip haar β Finset.univ e F U - flip haar β Finset.univ e F V|
      ≤ d e' + Real.tanh (|β| * kk e e') * d e := by
  set WU : g.image → ℝ := fun u => boostOn β Finset.univ (update U e u) with hWU
  set WV : g.image → ℝ := fun u => boostOn β Finset.univ (update V e u) with hWV
  set gV : g.image → ℝ := fun u => F (update V e u) with hgV
  set gU : g.image → ℝ := fun u => F (update U e u) with hgU
  have hWUpos : ∀ u, 0 < WU u := fun u => boostOn_pos β _ _
  have iWU : Integrable WU haar := integrable_boost_update Finset.univ e U
  have igU : Integrable (fun u => gU u * WU u) haar := integrable_mul_boost_update Finset.univ e U hF hc
  have igVU : Integrable (fun u => gV u * WU u) haar :=
    Integrable.of_bound ((hF.comp (measurable_update V)).mul
      ((measurable_boostOn β Finset.univ).comp (measurable_update U))).aestronglyMeasurable
      (c * Real.exp (2 * |β|) ^ (Finset.univ : Finset (Site l × Directions)).card) (ae_of_all _ fun u => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hWUpos u).le]
        exact mul_le_mul (hc (update V e u)) (boostOn_le β Finset.univ (update U e u)) (hWUpos u).le
          ((abs_nonneg _).trans (hc (update V e u))))
  have hDU := flipDen_pos (haar := haar) (β := β) Finset.univ e U
  -- the first part: the function moves at `e'`
  have hA : |flipNum haar β Finset.univ e F U / flipDen haar β Finset.univ e U
      - (∫ u, gV u * WU u ∂haar) / flipDen haar β Finset.univ e U| ≤ d e' := by
    rw [← sub_div, abs_div, abs_of_pos hDU, div_le_iff₀ hDU]
    unfold flipNum flipDen
    rw [← integral_sub igU igVU, ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono (igU.sub igVU).abs (iWU.const_mul _) fun u => ?_)
    simp only
    rw [← sub_mul, abs_mul, abs_of_pos (hWUpos u)]
    refine mul_le_mul_of_nonneg_right (hd e' _ _ fun j hj => ?_) (hWUpos u).le
    by_cases hje : j = e
    · rw [hje]
      simp
    · rw [update_of_ne hje, update_of_ne hje]
      exact hUV j hj
  -- the second part: the law of `e` is tilted
  set T := Finset.univ.filter fun p : Site l × Directions => e ∈ plaqLinks p ∧ e' ∈ plaqLinks p with hT
  set c₀ : ℝ := ∑ p ∈ Finset.univ.filter (fun p : Site l × Directions => ¬ (e ∈ plaqLinks p ∧ e' ∈ plaqLinks p)),
    (plaqTerm V p - plaqTerm U p) with hc₀
  set Δ : g.image → ℝ := fun u => ∑ p ∈ T, (plaqTerm (update V e u) p - plaqTerm (update U e u) p) with hΔ
  have hsum : ∀ u, ∑ p, (plaqTerm (update V e u) p - plaqTerm (update U e u) p) = c₀ + Δ u := by
    intro u
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : Site l × Directions => e ∈ plaqLinks p ∧ e' ∈ plaqLinks p), add_comm]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := (Finset.mem_filter.mp hp).2
    by_cases hep : e ∈ plaqLinks p
    · have he'p : e' ∉ plaqLinks p := fun h => hp' ⟨hep, h⟩
      have h1 : plaqTerm (update V e u) p = plaqTerm (update U e u) p :=
        plaqTerm_congr_links p fun j hj => by
          by_cases hje : j = e
          · rw [hje]
            simp
          · rw [update_of_ne hje, update_of_ne hje]
            exact (hUV j (show j ≠ e' from fun h => he'p (h ▸ hj))).symm
      have h2 : plaqTerm V p = plaqTerm U p :=
        plaqTerm_congr_links p fun j hj => (hUV j (show j ≠ e' from fun h => he'p (h ▸ hj))).symm
      rw [h1, h2, sub_self, sub_self]
    · have h1 : plaqTerm (update V e u) p = plaqTerm V p :=
        plaqTerm_congr_links p fun j hj => update_of_ne (show j ≠ e from fun h => hep (h ▸ hj)) _ _
      have h2 : plaqTerm (update U e u) p = plaqTerm U p :=
        plaqTerm_congr_links p fun j hj => update_of_ne (show j ≠ e from fun h => hep (h ▸ hj)) _ _
      rw [h1, h2]
  have hΔb : ∀ u, |Δ u| ≤ 2 * kk e e' := by
    intro u
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ p ∈ T, |plaqTerm (update V e u) p - plaqTerm (update U e u) p| ≤ 2 := fun p _ => by
      have a1 := plaqTerm_nonneg (update V e u) p
      have a2 := plaqTerm_le_two (update V e u) p
      have a3 := plaqTerm_nonneg (update U e u) p
      have a4 := plaqTerm_le_two (update U e u) p
      rw [abs_le]
      constructor <;> linarith
    calc ∑ p ∈ T, |plaqTerm (update V e u) p - plaqTerm (update U e u) p| ≤ ∑ _p ∈ T, (2 : ℝ) :=
          Finset.sum_le_sum this
      _ = 2 * kk e e' := by rw [Finset.sum_const, nsmul_eq_mul, kk]; ring
  set h : g.image → ℝ := fun u => Real.exp (-β * c₀) * Real.exp (-β * Δ u) with hh
  have hWVeq : ∀ u, WV u = h u * WU u := by
    intro u
    simp only [hWV, hWU, hh]
    rw [boostOn_eq_exp, boostOn_eq_exp, ← Real.exp_add, ← Real.exp_add]
    congr 1
    have e1 : ∑ p, (2 * max β 0 - β * plaqTerm (update V e u) p)
        = ∑ p, (2 * max β 0 - β * plaqTerm (update U e u) p)
          - β * ∑ p, (plaqTerm (update V e u) p - plaqTerm (update U e u) p) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [e1, hsum u]
    ring
  have hK : 0 < Real.exp (-β * c₀) := Real.exp_pos _
  have hhb : ∀ u, Real.exp (-β * c₀) * Real.exp (-(2 * (|β| * kk e e'))) ≤ h u ∧
      h u ≤ Real.exp (-β * c₀) * Real.exp (2 * (|β| * kk e e')) := by
    intro u
    have hb := hΔb u
    have hβΔ : |β * Δ u| ≤ 2 * (|β| * kk e e') := by
      rw [abs_mul]
      nlinarith [abs_nonneg β, abs_nonneg (Δ u)]
    have hlo := (abs_le.mp hβΔ).1
    have hhi := (abs_le.mp hβΔ).2
    constructor
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hK.le
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hK.le
  have hhm : Measurable h := by
    have hΔm : Measurable Δ := by
      refine Finset.measurable_sum _ fun p _ => ?_
      exact ((continuous_plaqTerm p).measurable.comp (measurable_update V)).sub
        ((continuous_plaqTerm p).measurable.comp (measurable_update U))
    exact measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_const.mul hΔm))
  have hgVosc : ∀ u u', |gV u - gV u'| ≤ d e := fun u u' => hd e _ _ fun j hj => by
    simp only [update_of_ne hj]
  obtain ⟨cg, hcg⟩ := range_of_osc gV hgVosc
  have hde : 0 ≤ d e := (abs_nonneg _).trans (hgVosc (1 : g.image) 1)
  have hgVm : Measurable gV := hF.comp (measurable_update (a := e) V)
  have hWUm : Measurable WU := (measurable_boostOn β Finset.univ).comp (measurable_update (a := e) U)
  have htilt := tilt_two_tanh (g := gV) (W := WU) (h := h) haar hgVm hWUm hhm hde zero_lt_one hK
    (by positivity : (0 : ℝ) ≤ |β| * kk e e') hcg
    (fun u => ⟨one_le_boostOn β _ (update U e u), boostOn_le β _ (update U e u)⟩) hhb
  have hNV : flipNum haar β Finset.univ e F V = ∫ u, gV u * (h u * WU u) ∂haar := by
    unfold flipNum
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    show gV u * WV u = gV u * (h u * WU u)
    rw [hWVeq u]
  have hDV : flipDen haar β Finset.univ e V = ∫ u, h u * WU u ∂haar := by
    unfold flipDen
    exact integral_congr_ae (ae_of_all _ fun u => hWVeq u)
  have hB : |(∫ u, gV u * WU u ∂haar) / flipDen haar β Finset.univ e U
      - flipNum haar β Finset.univ e F V / flipDen haar β Finset.univ e V|
      ≤ d e * Real.tanh (|β| * kk e e') := by
    rw [hNV, hDV, abs_sub_comm]
    exact htilt
  have hsplit : flip haar β Finset.univ e F U - flip haar β Finset.univ e F V
      = (flipNum haar β Finset.univ e F U / flipDen haar β Finset.univ e U
          - (∫ u, gV u * WU u ∂haar) / flipDen haar β Finset.univ e U)
        + ((∫ u, gV u * WU u ∂haar) / flipDen haar β Finset.univ e U
          - flipNum haar β Finset.univ e F V / flipDen haar β Finset.univ e V) := by
    unfold flip
    ring
  rw [hsplit]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ d e' + d e * Real.tanh (|β| * kk e e') := add_le_add hA hB
    _ = _ := by ring

/-- **In four dimensions a link shares a plaquette with at most 18 others**, counted with multiplicity. -/
theorem sum_kk_le (i : Site l × Axis) : ∑ j ∈ Finset.univ.erase i, kk i j ≤ 18 := by
  have hcard : ∀ j, kk i j = ∑ p : Site l × Directions,
      if i ∈ plaqLinks p ∧ j ∈ plaqLinks p then 1 else 0 := fun j => by
    unfold kk
    rw [Finset.card_filter]
  simp_rw [hcard]
  rw [Finset.sum_comm]
  have hp : ∀ p : Site l × Directions, ∑ j ∈ Finset.univ.erase i,
      (if i ∈ plaqLinks p ∧ j ∈ plaqLinks p then 1 else 0) ≤ if i ∈ plaqLinks p then 3 else 0 := by
    intro p
    by_cases hip : i ∈ plaqLinks p
    · simp only [hip, true_and, if_true]
      rw [← Finset.card_filter]
      have hsub : (Finset.univ.erase i).filter (fun j => j ∈ plaqLinks p) ⊆ (plaqLinks p).erase i := by
        intro j hj
        rw [Finset.mem_filter, Finset.mem_erase] at hj
        exact Finset.mem_erase.mpr ⟨hj.1.1, hj.2⟩
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_erase_of_mem hip]
      have := card_plaqLinks_le p
      omega
    · simp [hip]
  refine (Finset.sum_le_sum fun p _ => hp p).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have := card_through_le i
  omega

/-- **The weighted row sum of the influences**: if every link sharing a plaquette with `i` has weight at most
`λ` times that of `i`, then `Σ_j C(i, j) w(j) ≤ 18 λ tanh |β| · w(i)`. -/
theorem row_le {w : Site l × Axis → ℝ} (hw : ∀ j, 0 ≤ w j) {lam : ℝ} (hlam : 0 ≤ lam) (i : Site l × Axis)
    (hnb : ∀ j, 0 < kk i j → w j ≤ lam * w i) :
    ∑ j, Cw β i j * w j ≤ 18 * lam * Real.tanh |β| * w i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h0 : Cw β i i * w i = 0 := by simp [Cw]
  rw [h0, zero_add]
  have ht0 : 0 ≤ Real.tanh |β| := tanh_nonneg' (abs_nonneg β)
  have hterm : ∀ j ∈ Finset.univ.erase i,
      Cw β i j * w j ≤ (kk i j : ℝ) * (lam * Real.tanh |β| * w i) := by
    intro j hj
    rw [Cw, if_neg (Finset.ne_of_mem_erase hj)]
    rcases Nat.eq_zero_or_pos (kk i j) with h0 | hpos
    · rw [h0]
      simp
    · have h1 : Real.tanh (|β| * kk i j) ≤ kk i j * Real.tanh |β| := by
        rw [mul_comm]
        exact tanh_nat_mul_le (abs_nonneg β) _
      have h2 := hnb j hpos
      have h3 : 0 ≤ Real.tanh (|β| * kk i j) := tanh_nonneg' (by positivity)
      calc Real.tanh (|β| * kk i j) * w j ≤ (kk i j * Real.tanh |β|) * (lam * w i) :=
            mul_le_mul h1 h2 (hw j) (by positivity)
        _ = (kk i j : ℝ) * (lam * Real.tanh |β| * w i) := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hk : (∑ j ∈ Finset.univ.erase i, (kk i j : ℝ)) ≤ 18 := by exact_mod_cast sum_kk_le i
  have hpos : 0 ≤ lam * Real.tanh |β| * w i := by have := hw i; positivity
  nlinarith

end Influence


/-! ## 4. The torus against the box, through the leak -/

section Compare

variable (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ)

/-- The admissible functions: measurable and bounded. -/
def Adm (F : Configuration g l → ℝ) : Prop := Measurable F ∧ ∃ c, ∀ U, |F U| ≤ c

variable {haar β}

lemma adm_flip (Q : Finset (Site l × Directions)) (e : Site l × Axis) {F : Configuration g l → ℝ} (h : Adm F) :
    Adm (flip haar β Q e F) := by
  obtain ⟨hm, c, hc⟩ := h
  exact ⟨measurable_flip Q e hm, c, abs_flip_le Q e hm hc⟩

lemma adm_sweep (L : List (Site l × Axis)) :
    ∀ {F : Configuration g l → ℝ}, Adm F → Adm (sweep (fun e F => flip haar β Finset.univ e F) L F) := by
  induction L with
  | nil => intro F h; exact h
  | cons i L ih => intro F h; exact ih (adm_flip Finset.univ i h)

lemma adm_iterate (L : List (Site l × Axis)) (K : ℕ) :
    ∀ {F : Configuration g l → ℝ}, Adm F →
      Adm ((sweep (fun e F => flip haar β Finset.univ e F) L)^[K] F) := by
  induction K with
  | zero => intro F h; exact h
  | succ K ih => intro F h; rw [Function.iterate_succ_apply]; exact ih (adm_sweep L h)

variable (haar β)

/-- **The Wilson flips are flips** in the sense of `FlipContraction`, with the influences `Cw`. -/
theorem isFlip_univ (J : Finset (Site l × Axis)) :
    IsFlip (X := fun _ => g.image) Adm (fun e F => flip haar β Finset.univ e F) (Cw β) J := by
  intro i _ f d hA hf _
  obtain ⟨hm, c, hc⟩ := hA
  refine ⟨⟨measurable_flip _ _ hm, c, abs_flip_le _ _ hm hc⟩, ?_⟩
  intro j x y hxy
  by_cases hji : j = i
  · subst hji
    have h1 : flip haar β Finset.univ j f x = flip haar β Finset.univ j f y := flip_eq_of_agree _ _ _ hxy
    simp [upd, h1]
  · simp only [upd, if_neg hji, Cw]
    exact flip_influence haar β hm hc hf hji hxy

variable {haar β}

/-- **A sweep of the flips on links whose plaquettes lie in `Q` preserves `gm Q`.** -/
theorem gm_sweep (Q : Finset (Site l × Directions)) (L : List (Site l × Axis))
    (hL : ∀ e ∈ L, ∀ p, e ∈ plaqLinks p → p ∈ Q) :
    ∀ {F : Configuration g l → ℝ}, Adm F →
      gm haar β Q (sweep (fun e F => flip haar β Finset.univ e F) L F) = gm haar β Q F := by
  induction L with
  | nil => intro F _; rfl
  | cons i L ih =>
    intro F hF
    show gm haar β Q (sweep _ L (flip haar β Finset.univ i F)) = _
    rw [ih (fun e he => hL e (List.mem_cons_of_mem _ he)) (adm_flip Finset.univ i hF)]
    have hloc : flip haar β Finset.univ i F = flip haar β Q i F :=
      funext fun U => flip_univ_eq Q i (hL i (List.mem_cons_self ..)) F U
    rw [hloc]
    obtain ⟨hm, c, hc⟩ := hF
    exact gm_flip Q i hm hc

theorem gm_iterate (Q : Finset (Site l × Directions)) (L : List (Site l × Axis))
    (hL : ∀ e ∈ L, ∀ p, e ∈ plaqLinks p → p ∈ Q) (K : ℕ) :
    ∀ {F : Configuration g l → ℝ}, Adm F →
      gm haar β Q ((sweep (fun e F => flip haar β Finset.univ e F) L)^[K] F) = gm haar β Q F := by
  induction K with
  | zero => intro F _; rfl
  | succ K ih =>
    intro F hF
    rw [Function.iterate_succ_apply, ih (adm_sweep L hF), gm_sweep Q L hL hF]

/-- **`gm Q` is an average**: it is within `Σ d` of every value of a function with oscillations `d`. -/
theorem abs_gm_sub_le (Q : Finset (Site l × Directions)) {G : Configuration g l → ℝ} (hG : Adm G)
    {d : Site l × Axis → ℝ} (hd : OscBound (X := fun _ => g.image) G d) (U₀ : Configuration g l) :
    |gm haar β Q G - G U₀| ≤ ∑ i, d i := by
  obtain ⟨hm, c, hc⟩ := hG
  have hP := partOn_pos haar β Q
  have iB : Integrable (boostOn (g := g) β Q) (Measure.pi fun _ : Site l × Axis => haar) :=
    integrable_boostOn haar β Q
  have iBG : Integrable (fun U => boostOn β Q U * G U) (Measure.pi fun _ : Site l × Axis => haar) :=
    Integrable.of_bound ((measurable_boostOn β Q).mul hm).aestronglyMeasurable
      (Real.exp (2 * |β|) ^ Q.card * c) (ae_of_all _ fun U => by
        rw [norm_mul, Real.norm_of_nonneg (boostOn_pos β Q U).le, Real.norm_eq_abs]
        exact mul_le_mul (boostOn_le β Q U) (hc U) (abs_nonneg _) (by positivity))
  have hosc : ∀ U, |G U - G U₀| ≤ ∑ i, d i := fun U => osc_le_sum hd U U₀
  have e1 : gm haar β Q G - G U₀
      = (∫ U, boostOn β Q U * (G U - G U₀) ∂(Measure.pi fun _ : Site l × Axis => haar)) / partOn β haar Q := by
    have : ∫ U, boostOn β Q U * (G U - G U₀) ∂(Measure.pi fun _ : Site l × Axis => haar)
        = (∫ U, boostOn β Q U * G U ∂(Measure.pi fun _ : Site l × Axis => haar)) - G U₀ * partOn β haar Q := by
      have h2 : (fun U => boostOn β Q U * (G U - G U₀)) = fun U => boostOn β Q U * G U - boostOn β Q U * G U₀ := by
        funext U; ring
      rw [h2, integral_sub iBG (iB.mul_const _), integral_mul_const]
      unfold partOn
      ring
    rw [this]
    unfold gm
    field_simp
  rw [e1, abs_div, abs_of_pos hP, div_le_iff₀ hP]
  unfold partOn
  rw [← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono (iBG.sub (iB.mul_const _) |>.congr
    (ae_of_all _ fun U => by simp only [Pi.sub_apply]; ring) |>.abs) (iB.const_mul _) fun U => ?_)
  simp only
  rw [abs_mul, abs_of_pos (boostOn_pos β Q U), mul_comm]
  exact mul_le_mul_of_nonneg_right (hosc U) (boostOn_pos β Q U).le

/-- **The leak on their lattice**: if the links of `J` have all their plaquettes in `Q`, the weights grow by at most
`λ` across a plaquette from a link of `J`, and `18 λ tanh |β| < 1`, then the full expectation and the expectation
with only the plaquettes of `Q` differ by at most `2 (Σ w d)/W`, `W` the least weight off `J`. -/
theorem gm_univ_sub_gm_le (Q : Finset (Site l × Directions)) (J : Finset (Site l × Axis))
    (hJ : ∀ e ∈ J, ∀ p, e ∈ plaqLinks p → p ∈ Q) {w : Site l × Axis → ℝ} (hw1 : ∀ j, 1 ≤ w j) {W : ℝ}
    (hW : 0 < W) (hwW : ∀ j, j ∉ J → W ≤ w j) {lam : ℝ} (hlam : 0 ≤ lam)
    (hα : 18 * lam * Real.tanh |β| < 1) (hnb : ∀ i ∈ J, ∀ j, 0 < kk i j → w j ≤ lam * w i)
    {F : Configuration g l → ℝ} (hF : Adm F) {d : Site l × Axis → ℝ}
    (hf : OscBound (X := fun _ => g.image) F d) (hd : ∀ k, 0 ≤ d k) :
    |gm haar β Finset.univ F - gm haar β Q F| ≤ 2 * (mass w d / W) := by
  have hw : ∀ j, 0 ≤ w j := fun j => zero_le_one.trans (hw1 j)
  have hα0 : 0 ≤ 18 * lam * Real.tanh |β| := by
    have := tanh_nonneg' (abs_nonneg β)
    positivity
  have hrow : ∀ i ∈ J, ∑ j, Cw β i j * w j ≤ 18 * lam * Real.tanh |β| * w i :=
    fun i hi => row_le β hw hlam i (hnb i hi)
  have hP := isFlip_univ haar β J
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨K, hAK, hOK, hsK⟩ := leak hP (Cw_nonneg β) (fun j _ => hw1 j) hW hwW hα0 hα hrow J.toList
    (Finset.nodup_toList J) (Finset.toList_toFinset J) hF hf hd (half_pos hε)
  set G := (sweep (fun e F => flip haar β Finset.univ e F) J.toList)^[K] F with hG
  have h1 : gm haar β Finset.univ G = gm haar β Finset.univ F :=
    gm_iterate Finset.univ J.toList (fun _ _ p _ => Finset.mem_univ p) K hF
  have h2 : gm haar β Q G = gm haar β Q F :=
    gm_iterate Q J.toList (fun e he => hJ e (Finset.mem_toList.mp he)) K hF
  have a1 := abs_gm_sub_le (haar := haar) (β := β) Finset.univ hAK hOK (fun _ => 1)
  have a2 := abs_gm_sub_le (haar := haar) (β := β) Q hAK hOK (fun _ => 1)
  rw [← h1, ← h2]
  calc |gm haar β Finset.univ G - gm haar β Q G|
      ≤ |gm haar β Finset.univ G - G (fun _ => 1)| + |G (fun _ => 1) - gm haar β Q G| := abs_sub_le _ _ _
    _ ≤ 2 * (ε / 2 + mass w d / W) := by
        rw [abs_sub_comm (G _)]
        linarith
    _ = 2 * (mass w d / W) + ε := by ring

/-- **The torus against the box, through the flips.** For a box observable with values in `[0, c]`, on a lattice of
side at least `R₀ + 2m`, with `λ ≥ 1` and `18 λ tanh |β| < 1`: the full expectation and the expectation over the
interior plaquettes of the box `[0, R₀ + 2m)⁴` differ by at most `2 c · #links / λ^{m−1}`. -/
theorem torus_sub_box_flip (R₀ m : ℕ) (r : (BoxLink R₀ → g.image) → ℝ) (hr : Measurable r) {c : ℝ}
    (hrc : ∀ V, 0 ≤ r V ∧ r V ≤ c) (hl : R₀ + 2 * m ≤ l.val) {lam : ℝ} (hlam : 1 ≤ lam)
    (hα : 18 * lam * Real.tanh |β| < 1) :
    |gm haar β Finset.univ (fun U : Configuration g l => r fun b => U (obsEmb l R₀ m b))
      - gm haar β (interior (R₀ + 2 * m)) (fun U : Configuration g l => r fun b => U (obsEmb l R₀ m b))|
      ≤ 2 * (c * Fintype.card (BoxLink R₀) / lam ^ (m - 1)) := by
  set R := R₀ + 2 * m with hRdef
  set J : Finset (Site l × Axis) := Finset.univ.filter fun e => 1 ≤ boxPot R e with hJdef
  set X : Finset (Site l × Axis) := Finset.univ.image (obsEmb l R₀ m) with hXdef
  set F : Configuration g l → ℝ := fun U => r fun b => U (obsEmb l R₀ m b) with hFdef
  have hc0 : 0 ≤ c := ((hrc fun _ => 1).1).trans (hrc fun _ => 1).2
  have hJ : ∀ e ∈ J, ∀ p, e ∈ plaqLinks p → p ∈ interior R := by
    intro e he p hp
    by_contra hpQ
    have := boxPot_eq_zero_of_not_interior hl hpQ e hp
    have h1 := (Finset.mem_filter.mp he).2
    omega
  set w : Site l × Axis → ℝ := fun e => lam ^ ((m - 1) - min (boxPot R e) (m - 1)) with hwdef
  have hw1 : ∀ j, 1 ≤ w j := fun j => one_le_pow₀ hlam
  have hW : 0 < lam ^ (m - 1) := pow_pos (by linarith) _
  have hwW : ∀ j, j ∉ J → lam ^ (m - 1) ≤ w j := by
    intro j hj
    have h0 : boxPot R j = 0 := by
      have : ¬ 1 ≤ boxPot R j := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
    simp only [hwdef, h0, Nat.zero_min, Nat.sub_zero]
    exact le_rfl
  have hnb : ∀ i ∈ J, ∀ j, 0 < kk i j → w j ≤ lam * w i := by
    intro i _ j hpos
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    obtain ⟨hip, hjp⟩ := (Finset.mem_filter.mp hp).2
    have hb := boxPot_plaq hl p i hip j hjp
    have hexp : (m - 1) - min (boxPot R j) (m - 1) ≤ ((m - 1) - min (boxPot R i) (m - 1)) + 1 := by omega
    calc w j ≤ lam ^ (((m - 1) - min (boxPot R i) (m - 1)) + 1) := pow_le_pow_right₀ hlam hexp
      _ = lam * w i := by rw [pow_succ]; ring
  have hFm : Measurable F := hr.comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
  have hFb : ∀ U, |F U| ≤ c := fun U => by
    rw [abs_le]
    constructor <;> linarith [(hrc (fun b => U (obsEmb l R₀ m b))).1, (hrc (fun b => U (obsEmb l R₀ m b))).2]
  set d : Site l × Axis → ℝ := fun e => if e ∈ X then c else 0 with hddef
  have hd : ∀ k, 0 ≤ d k := fun k => by simp only [hddef]; split_ifs <;> linarith
  have hf : OscBound (X := fun _ => g.image) F d := by
    intro e x y hxy
    by_cases he : e ∈ X
    · simp only [hddef, if_pos he]
      have hx := hrc (fun b => x (obsEmb l R₀ m b))
      have hy := hrc (fun b => y (obsEmb l R₀ m b))
      rw [abs_le]
      constructor <;> simp only [hFdef] <;> linarith [hx.1, hx.2, hy.1, hy.2]
    · have : F x = F y := by
        simp only [hFdef]
        congr 1
        funext b
        exact hxy _ fun h => he (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ b))
      simp only [hddef, if_neg he, this, sub_self, abs_zero, le_refl]
  have hmain := gm_univ_sub_gm_le (haar := haar) (β := β) (interior R) J hJ hw1 hW hwW (by linarith) hα hnb ⟨hFm, c, hFb⟩ hf hd
  -- the mass
  have hXdeep : ∀ e ∈ X, m - 1 ≤ boxPot R e := by
    intro e he
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp he
    have hdepth : m ≤ depth (R₀ + 2 * m) (obsEmb l R₀ m b).1 := by
      refine le_depth_of_cval fun k => ?_
      have hb := (b.1 k).2
      have hval : cval (obsEmb l R₀ m b).1 k = b.1 k + m :=
        ZMod.val_natCast_of_lt (by omega)
      rw [hval]
      omega
    show m - 1 ≤ depth (R₀ + 2 * m) (obsEmb l R₀ m b).1 - 1
    omega
  have hmass : mass w d ≤ c * Fintype.card (BoxLink R₀) := by
    have hpt : ∀ e, w e * d e = d e := by
      intro e
      by_cases he : e ∈ X
      · have h1 : (m - 1) - min (boxPot R e) (m - 1) = 0 := by
          have := hXdeep e he
          omega
        simp only [hwdef, h1, pow_zero, one_mul]
      · simp only [hddef, if_neg he, mul_zero]
    unfold mass
    simp_rw [hpt]
    simp only [hddef]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hX : X.card ≤ Fintype.card (BoxLink R₀) := Finset.card_image_le.trans (by simp)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hX) hc0
  calc _ ≤ 2 * (mass w d / lam ^ (m - 1)) := hmain
    _ ≤ 2 * (c * Fintype.card (BoxLink R₀) / lam ^ (m - 1)) := by
        gcongr

variable (haar β)

/-- **Two lattices, through the flips.** For a box observable with values in `[0, c]` and lattices of sides
`l, l' ≥ R₀ + 2m`, with `λ ≥ 1` and `18 λ tanh |β| < 1`: `‖⟨a⟩_l − ⟨a⟩_{l'}‖ ≤ 4 c · #links / λ^{m−1}`. -/
theorem torusMean_sub_le_flip (R₀ m : ℕ) (r : (BoxLink R₀ → g.image) → ℝ) (hr : Measurable r) {c : ℝ}
    (hrc : ∀ V, 0 ≤ r V ∧ r V ≤ c) (l l' : ℕ+) (hl : R₀ + 2 * m ≤ l.val) (hl' : R₀ + 2 * m ≤ l'.val)
    {lam : ℝ} (hlam : 1 ≤ lam) (hα : 18 * lam * Real.tanh |β| < 1) :
    ‖torusMean β haar R₀ (fun V => (r V : ℂ)) l - torusMean β haar R₀ (fun V => (r V : ℂ)) l'‖
      ≤ 4 * (c * Fintype.card (BoxLink R₀) / lam ^ (m - 1)) := by
  have ha : Measurable fun V => (r V : ℂ) := Complex.measurable_ofReal.comp hr
  have hT : ∀ (k : ℕ+), torusMean β haar R₀ (fun V => (r V : ℂ)) k
      = ((gm haar β Finset.univ (fun U : Configuration g k => r fun b => U (obsEmb k R₀ m b)) : ℝ) : ℂ) := by
    intro k
    unfold torusMean
    rw [← integral_placed_shift haar β k R₀ m ha, gm_univ]
    exact integral_complex_ofReal
  have hbox : gm haar β (interior (R₀ + 2 * m)) (fun U : Configuration g l' => r fun b => U (obsEmb l' R₀ m b))
      = gm haar β (interior (R₀ + 2 * m)) (fun U : Configuration g l => r fun b => U (obsEmb l R₀ m b)) := by
    have h := gibbsMean_interior_cast haar β hl hl'
      (fun V : BoxLink (R₀ + 2 * m) → g.image => (fun V => (r V : ℂ)) fun b => V (liftBox R₀ m b))
      (ha.comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _))
    have e1 := gibbsMean_ofReal (haar := haar) (β := β) (l := l') (interior (R₀ + 2 * m))
      (fun U : Configuration g l' => r fun b => U (obsEmb l' R₀ m b))
    have e2 := gibbsMean_ofReal (haar := haar) (β := β) (l := l) (interior (R₀ + 2 * m))
      (fun U : Configuration g l => r fun b => U (obsEmb l R₀ m b))
    have h' : gibbsMean β haar (interior (R₀ + 2 * m))
          (fun U : Configuration g l' => ((r fun b => U (obsEmb l' R₀ m b) : ℝ) : ℂ))
        = gibbsMean β haar (interior (R₀ + 2 * m))
          (fun U : Configuration g l => ((r fun b => U (obsEmb l R₀ m b) : ℝ) : ℂ)) := h
    rw [e1, e2] at h'
    exact_mod_cast h'
  have h1 := torus_sub_box_flip (haar := haar) (β := β) (l := l) R₀ m r hr hrc hl hlam hα
  have h2 := torus_sub_box_flip (haar := haar) (β := β) (l := l') R₀ m r hr hrc hl' hlam hα
  rw [hbox] at h2
  rw [hT, hT, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  calc _ ≤ |gm haar β Finset.univ (fun U : Configuration g l => r fun b => U (obsEmb l R₀ m b))
          - gm haar β (interior (R₀ + 2 * m)) (fun U : Configuration g l => r fun b => U (obsEmb l R₀ m b))|
        + |gm haar β Finset.univ (fun U : Configuration g l' => r fun b => U (obsEmb l' R₀ m b))
          - gm haar β (interior (R₀ + 2 * m)) (fun U : Configuration g l => r fun b => U (obsEmb l R₀ m b))| := by
        rw [abs_sub_comm (gm haar β Finset.univ (fun U : Configuration g l' => r fun b => U (obsEmb l' R₀ m b)))]
        exact abs_sub_le _ _ _
    _ ≤ _ := by linarith

end Compare


/-! ## 5. The defects -/

section Defect

open YangMills.StiffnessDoor YangMills.StrongDefect YangMills.WilsonDoubling

variable {g : GaugeGroup}

/-- `tanh` does not decrease. -/
lemma tanh_le_tanh {a b : ℝ} (hab : a ≤ b) : Real.tanh a ≤ Real.tanh b := by
  have key : ∀ x, Real.tanh x = 1 - 2 / (Real.exp x * Real.exp x + 1) := by
    intro x
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    have hx := Real.exp_pos x
    field_simp
    ring
  rw [key, key]
  have h1 : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
  have h2 : Real.exp a * Real.exp a ≤ Real.exp b * Real.exp b :=
    mul_le_mul h1 h1 (Real.exp_pos a).le (Real.exp_pos b).le
  have h3 : 2 / (Real.exp b * Real.exp b + 1) ≤ 2 / (Real.exp a * Real.exp a + 1) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  linarith

/-- **One plaquette on two tori, through the flips**: `|⟨e⟩_n − ⟨e⟩_{2n}| ≤ 512/λ^{⌊(n−2)/2⌋ − 1}`. -/
theorem plaquetteMean_sub_le_flip (b : ℝ) (n : ℕ+) (hn : 2 ≤ n.val) (d : Directions) {lam : ℝ}
    (hlam : 1 ≤ lam) (hα : 18 * lam * Real.tanh |b| < 1) :
    ‖mE (g := g) b n d - mE (g := g) b (2 * n) d‖ ≤ 512 / lam ^ ((n.val - 2) / 2 - 1) := by
  rw [mE_eq_torusMean, mE_eq_torusMean]
  have hp : Continuous (boxPlaq (g := g) d) := by
    unfold boxPlaq
    fun_prop
  have hr : Measurable fun V : BoxLink 2 → g.image => g.core.price (boxPlaq d V) :=
    (g.core.continuous_price.comp hp).measurable
  have hrc : ∀ V : BoxLink 2 → g.image, 0 ≤ g.core.price (boxPlaq d V) ∧ g.core.price (boxPlaq d V) ≤ 2 :=
    fun V => g.core.price_range _
  have h := torusMean_sub_le_flip (coreHaar g) b 2 ((n.val - 2) / 2)
    (fun V : BoxLink 2 → g.image => g.core.price (boxPlaq d V)) hr hrc n (2 * n) (by omega)
    (by rw [PNat.mul_coe]; simp only [PNat.val_ofNat]; omega) hlam hα
  rw [card_boxLink] at h
  refine le_trans h (le_of_eq ?_)
  push_cast
  ring

/-- **The doubling defect, through the flips.** For every gauge group, `β ≥ 0`, `λ ≥ 1` with `18 λ tanh β < 1` and
side `n ≥ 2`: `|D(n)| ≤ 3072 β n⁴ / λ^{⌊(n−2)/2⌋ − 1}`. -/
theorem abs_doublingDefect_le_flip (n : ℕ+) (hn : 2 ≤ n.val) {β lam : ℝ} (hβ : 0 ≤ β) (hlam : 1 ≤ lam)
    (hα : 18 * lam * Real.tanh β < 1) :
    |doublingDefect g n β| ≤ 3072 * β * (n.val : ℝ) ^ 4 / lam ^ ((n.val - 2) / 2 - 1) := by
  set k := (n.val - 2) / 2 - 1 with hk
  set μn := (Measure.pi fun _ : Site n × Axis => coreHaar g) with hμn
  set μ2 := (Measure.pi fun _ : Site (2 * n) × Axis => coreHaar g) with hμ2
  have hBn := abs_wilsonEnergy_le (g := g) (l := n)
  have hB2 := abs_wilsonEnergy_le (g := g) (l := 2 * n)
  have hmn : Measurable (wilsonEnergy (g := g) (l := n)) := continuous_wilsonEnergy.measurable
  have hm2 : Measurable (wilsonEnergy (g := g) (l := 2 * n)) := continuous_wilsonEnergy.measurable
  let F : ℝ → ℝ := fun b => Real.log (bZ μn wilsonEnergy b) - Real.log (bZ μ2 wilsonEnergy b) / 16
  let F' : ℝ → ℝ := fun b =>
    -(∫ U, (wilsonEnergy U : ℂ) ∂wilsonLaw g n b (coreHaar g)).re
      - -(∫ U, (wilsonEnergy U : ℂ) ∂wilsonLaw g (2 * n) b (coreHaar g)).re / 16
  have hF : ∀ b, HasDerivAt F (F' b) b := by
    intro b
    have h1 := hasDerivAt_log_bZ μn hmn hBn b
    have h2 := hasDerivAt_log_bZ μ2 hm2 hB2 b
    rw [mean_energy_eq] at h1 h2
    exact h1.sub (h2.div_const 16)
  have hDF : doublingDefect g n β = F β := by
    unfold doublingDefect
    rw [partition_eq, partition_eq]
  have hF0 : F 0 = 0 := by
    show Real.log (bZ μn wilsonEnergy 0) - Real.log (bZ μ2 wilsonEnergy 0) / 16 = 0
    rw [bZ_zero, bZ_zero, Real.log_one]
    ring
  have hlam0 : 0 < lam ^ k := pow_pos (by linarith) k
  have hbound : ∀ b ∈ Set.Ico (0 : ℝ) β, ‖F' b‖ ≤ 3072 * (n.val : ℝ) ^ 4 / lam ^ k := by
    intro b hb
    have hb0 : 0 ≤ b := hb.1
    have hF'eq : F' b = -((n.val : ℝ) ^ 4
        * ((∑ d, mE (g := g) b n d).re - (∑ d, mE (g := g) b (2 * n) d).re)) := by
      show -(∫ U, (wilsonEnergy U : ℂ) ∂wilsonLaw g n b (coreHaar g)).re
          - -(∫ U, (wilsonEnergy U : ℂ) ∂wilsonLaw g (2 * n) b (coreHaar g)).re / 16 = _
      rw [integral_energy, integral_energy, Complex.re_ofReal_mul, Complex.re_ofReal_mul, PNat.mul_coe]
      push_cast
      ring
    have hαb : 18 * lam * Real.tanh |b| < 1 := by
      rw [abs_of_nonneg hb0]
      have h1 := tanh_le_tanh hb.2.le
      have hl0 : 0 ≤ 18 * lam := by linarith
      nlinarith
    have hdiff : ‖(∑ d, mE (g := g) b n d) - ∑ d, mE (g := g) b (2 * n) d‖ ≤ 3072 / lam ^ k := by
      rw [← Finset.sum_sub_distrib]
      calc ‖∑ d, (mE (g := g) b n d - mE (g := g) b (2 * n) d)‖
          ≤ ∑ d, ‖mE (g := g) b n d - mE (g := g) b (2 * n) d‖ := norm_sum_le _ _
        _ ≤ ∑ _d : Directions, 512 / lam ^ k :=
            Finset.sum_le_sum fun d _ => plaquetteMean_sub_le_flip b n hn d hlam hαb
        _ = 3072 / lam ^ k := by
            rw [Finset.sum_const, Finset.card_univ, card_directions, nsmul_eq_mul]
            push_cast
            ring
    rw [hF'eq, Real.norm_eq_abs, abs_neg, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n.val : ℝ) ^ 4), ← Complex.sub_re]
    calc (n.val : ℝ) ^ 4 * |((∑ d, mE (g := g) b n d) - ∑ d, mE (g := g) b (2 * n) d).re|
        ≤ (n.val : ℝ) ^ 4 * ‖(∑ d, mE (g := g) b n d) - ∑ d, mE (g := g) b (2 * n) d‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
      _ ≤ (n.val : ℝ) ^ 4 * (3072 / lam ^ k) := mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = 3072 * (n.val : ℝ) ^ 4 / lam ^ k := by ring
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := F) (f' := F') (a := 0) (b := β)
    (fun x _ => (hF x).hasDerivWithinAt) hbound β ⟨hβ, le_rfl⟩
  calc |doublingDefect g n β| = ‖F β - F 0‖ := by rw [hDF, hF0, sub_zero, Real.norm_eq_abs]
    _ ≤ 3072 * (n.val : ℝ) ^ 4 / lam ^ k * (β - 0) := hmvt
    _ = 3072 * β * (n.val : ℝ) ^ 4 / lam ^ k := by ring

/-- **The edge of the flip's range**: `18 tanh β < 1` exactly when `β < log(19/17)/2 ≈ 0.0556`. -/
theorem flip_edge_iff (β : ℝ) : 18 * Real.tanh β < 1 ↔ β < Real.log (19 / 17) / 2 := by
  have key : Real.tanh β = (Real.exp β * Real.exp β - 1) / (Real.exp β * Real.exp β + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    have hx := Real.exp_pos β
    field_simp
  have hE : Real.exp β * Real.exp β = Real.exp (β * 2) := by rw [← Real.exp_add]; ring_nf
  rw [key, hE, mul_div_assoc', div_lt_one (by positivity), lt_div_iff₀ (by norm_num : (0 : ℝ) < 2),
    Real.lt_log_iff_exp_lt (by norm_num)]
  constructor <;> intro h <;> linarith

/-- The flip's range contains `[0, 1/20]`. -/
theorem flip_range_of_le {β : ℝ} (h : β ≤ 1 / 20) : 18 * Real.tanh β < 1 := by
  rw [flip_edge_iff]
  have h1 : Real.exp (1 / 10) < 19 / 17 := by
    have a1 := Real.add_one_le_exp (-(1 / 10 : ℝ))
    have a2 : Real.exp (1 / 10) * Real.exp (-(1 / 10)) = 1 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith [Real.exp_pos (1 / 10 : ℝ), Real.exp_pos (-(1 / 10 : ℝ))]
  have h2 : 1 / 10 < Real.log (19 / 17) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact h1
  linarith

/-- **Twelve times `StrongRange`'s edge** (`1/256`), and **more than six hundred times `StrongDefect`'s**
(`e^{−4}/252`). -/
theorem flip_range_wider : 12 * (1 / 256 : ℝ) < 1 / 20 ∧ 600 * (Real.exp (-4) / 252) < 1 / 20 := by
  refine ⟨by norm_num, ?_⟩
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hpow : (2.7182818283 : ℝ) ^ 4 < Real.exp 1 ^ 4 := by gcongr
  have h54 : (54 : ℝ) < Real.exp 4 := by
    rw [h4]
    have : (54 : ℝ) < (2.7182818283 : ℝ) ^ 4 := by norm_num
    linarith
  have hinv : (Real.exp 4)⁻¹ < 1 / 54 := by
    rw [inv_lt_comm₀ (Real.exp_pos 4) (by norm_num)]
    norm_num
    linarith
  rw [Real.exp_neg]
  linarith

/-- **The doubling defect decays on the flip's range**: for `0 ≤ β` with `18 tanh β < 1` (`β < log(19/17)/2`), every
gauge group, `|D(n)| ≤ K e^{−r n}` with `r > 0` on every torus of side `n ≥ 2`. -/
theorem doublingDefect_decays_flip {β : ℝ} (hβ : 0 ≤ β) (h : 18 * Real.tanh β < 1) :
    ∃ K r : ℝ, 0 < K ∧ 0 < r ∧
      ∀ n : ℕ+, 2 ≤ n.val → |doublingDefect g n β| ≤ K * Real.exp (-(r * n.val)) := by
  set t := Real.tanh β with ht
  have ht0 : 0 ≤ t := tanh_nonneg' hβ
  set lam := 2 / (1 + 18 * t) with hlam
  have hden : 0 < 1 + 18 * t := by linarith
  have hlam1 : 1 < lam := by
    rw [hlam, lt_div_iff₀ hden]
    linarith
  have hα : 18 * lam * t < 1 := by
    have e : 18 * lam * t = 36 * t / (1 + 18 * t) := by
      rw [hlam]
      field_simp
      ring
    rw [e, div_lt_one hden]
    linarith
  set s := Real.log lam with hs
  have hs0 : 0 < s := Real.log_pos hlam1
  set C := 3072 * (β + 1) * (384 / (s / 2) ^ 4) * Real.exp (5 * s / 2) with hC
  refine ⟨C, s / 4, by positivity, by positivity, fun n hn => ?_⟩
  have hD := abs_doublingDefect_le_flip (g := g) n hn hβ hlam1.le hα
  set k := (n.val - 2) / 2 - 1 with hk
  have hkn : (n.val : ℝ) - 5 ≤ 2 * k := by
    have h1 : n.val ≤ 2 * k + 5 := by omega
    have h2 : (n.val : ℝ) ≤ 2 * k + 5 := by exact_mod_cast h1
    linarith
  have hlamk : lam ^ k = Real.exp (k * s) := by
    rw [hs, Real.exp_nat_mul, Real.exp_log (by linarith)]
  have hn4 := StrongRange.pow_four_le (half_pos hs0) (Nat.cast_nonneg (n.val) : (0 : ℝ) ≤ n.val)
  have hexp : Real.exp (s / 2 * n.val / 2) / Real.exp (k * s)
      ≤ Real.exp (5 * s / 2) * Real.exp (-(s / 4 * n.val)) := by
    rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hkn hs0.le])
  rw [hlamk] at hD
  have hb1 : β ≤ β + 1 := by linarith
  calc |doublingDefect g n β| ≤ 3072 * β * (n.val : ℝ) ^ 4 / Real.exp (k * s) := hD
    _ ≤ 3072 * (β + 1) * (384 / (s / 2) ^ 4 * Real.exp (s / 2 * n.val / 2)) / Real.exp (k * s) := by
        gcongr
    _ = 3072 * (β + 1) * (384 / (s / 2) ^ 4) * (Real.exp (s / 2 * n.val / 2) / Real.exp (k * s)) := by ring
    _ ≤ 3072 * (β + 1) * (384 / (s / 2) ^ 4) * (Real.exp (5 * s / 2) * Real.exp (-(s / 4 * n.val))) := by
        gcongr
    _ = C * Real.exp (-(s / 4 * n.val)) := by rw [hC]; ring

end Defect

section Thermal

open YM YM.Lattice YM.Wilson YM.Slice YangMills.SliceGaussLaw YangMills.StiffnessDoor

variable {g : GaugeGroup}

/-- **The time defect at the torus's own period decays on the flip's range**: for `0 ≤ β < log(19/17)/2`, every
gauge group, the thermal state at the torus's own period is pure up to `K e^{−r n}`. -/
theorem timeDefect_decays_flip {β : ℝ} (hβ : 0 ≤ β) (h : 18 * Real.tanh β < 1) :
    ∃ K r : ℝ, 0 < K ∧ 0 < r ∧ ∀ n : Side, 2 ≤ n.val →
      SliceDoubling.defect (G := g.core) (n := n) YM.timeAxis β (n : ℕ) ≤ K * Real.exp (-(r * n.val)) := by
  obtain ⟨K, r, hK, hr, hD⟩ := doublingDefect_decays_flip (g := g) hβ h
  refine ⟨2 * K, r, by positivity, hr, fun n hn => ?_⟩
  have h1 := StrongThermal.timeDefect_le_two_doublingDefect (g := g) n hβ
  have h2 := (le_abs_self _).trans (hD n hn)
  linarith

end Thermal

end YangMills.WilsonFlip
