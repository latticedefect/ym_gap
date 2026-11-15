import YMGap.BoxEmbedding
import YMGap.TimeClustering

/-!
# The infinite-volume limit exists and is unique, at strong coupling (2026-11-14)

Fix an observable `a` of the links of a box `[0, R₀)⁴`. It can be read in the lattice of any side `l ≥ R₀`
(`placed l R₀ 0 a`), and `torusMean β haar R₀ a l` is its expectation under the submission's `wilsonLaw` there.

For small `|β|` these expectations converge as `l → ∞`, exponentially fast. The argument for two lattices of sides
`l, l' ≥ R₀ + 2m`: move the observable `m` steps along every axis (translation invariance), so that it sits at depth
`m` in the box `[0, R₀ + 2m)⁴`. In each lattice, removing every plaquette outside the interior of that box changes
the expectation by at most `2 ‖a‖ λ^{m−1} θ^…` (`gibbsMean_sub_le`). What is left is the same number in both lattices
(`gibbsMean_interior_cast`).

## What is here

* `obsEmb`, `placed`, `torusMean`: one observable on every lattice.
* `integral_placed_shift`: moving the observable does not change its expectation.
* `torus_sub_box_le`: the expectation on a lattice against the expectation over the interior plaquettes of the box.
* `torusMean_sub_le`: **`‖⟨a⟩_l − ⟨a⟩_{l'}‖ ≤ 4 ‖a‖ λ^{m−1} (1 + 1/21)^{6 · #links}`** for `l, l' ≥ R₀ + 2m`, with
  `λ = 63 (e^{4|β|} − 1)`.
* `exists_infiniteVolume_limit`: **for `λ < 1` the limit `ω(a) = lim_{l → ∞} ⟨a⟩_l` exists.** The limit is over all
  lattice sizes, so every sequence of lattices whose sides tend to infinity gives the same value.
* `torusMean_sub_limit_le`: the rate, `‖⟨a⟩_l − ω(a)‖ ≤ 4 ‖a‖ λ^{m−1} (1 + 1/21)^{6 · #links}` for `l ≥ R₀ + 2m`.

## What is not here

Uniqueness is among the periodic lattices of the submission. Other boundary conditions are not treated, so this is
not uniqueness of the Gibbs state in the sense of Dobrushin, Lanford and Ruelle. Strong coupling only.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory Filter
open scoped BigOperators Topology

variable {g : GaugeGroup}

/-! ## One observable on every lattice -/

/-- The position of the support box in the lattice of side `l`, moved `m` steps along every axis. -/
def obsEmb (l : ℕ+) (R₀ m : ℕ) (b : BoxLink R₀) : Site l × Axis :=
  (fun k => ((b.1 k + m : ℕ) : ZMod l.val), b.2)

/-- The observable `a` of the box `[0, R₀)⁴`, read in the lattice of side `l` after `m` steps along every axis. -/
def placed (l : ℕ+) (R₀ m : ℕ) (a : (BoxLink R₀ → g.image) → ℂ) : Configuration g l → ℂ :=
  fun U => a fun b => U (obsEmb l R₀ m b)

lemma measurable_placed (l : ℕ+) (R₀ m : ℕ) {a : (BoxLink R₀ → g.image) → ℂ} (ha : Measurable a) :
    Measurable (placed (g := g) l R₀ m a) :=
  ha.comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)

/-- The support box inside the comparison box `[0, R₀ + 2m)⁴`. -/
def liftBox (R₀ m : ℕ) (b : BoxLink R₀) : BoxLink (R₀ + 2 * m) :=
  (fun k => ⟨b.1 k + m, by
    have := (b.1 k).2
    omega⟩, b.2)

lemma obsEmb_eq (l : ℕ+) (R₀ m : ℕ) (b : BoxLink R₀) :
    obsEmb l R₀ m b = boxEmb l (R₀ + 2 * m) (liftBox R₀ m b) := rfl

/-- Moving the observable is translating the configuration. -/
lemma placed_shift (l : ℕ+) (R₀ m : ℕ) (a : (BoxLink R₀ → g.image) → ℂ) (U : Configuration g l) :
    placed l R₀ m a U
      = placed l R₀ 0 a (shiftConfig ((fun _ => (m : ZMod l.val)) : Site l) U) := by
  unfold placed
  congr 1
  funext b
  show U (obsEmb l R₀ m b)
    = U ((obsEmb l R₀ 0 b).1 + ((fun _ => (m : ZMod l.val)) : Site l), (obsEmb l R₀ 0 b).2)
  congr 1
  refine Prod.ext (funext fun k => ?_) rfl
  show ((b.1 k + m : ℕ) : ZMod l.val) = ((b.1 k + 0 : ℕ) : ZMod l.val) + (m : ZMod l.val)
  push_cast
  ring

section

variable (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ)

/-- **Moving the observable does not change its expectation.** -/
lemma integral_placed_shift (l : ℕ+) (R₀ m : ℕ) {a : (BoxLink R₀ → g.image) → ℂ} (ha : Measurable a) :
    ∫ U : Configuration g l, placed l R₀ m a U ∂wilsonLaw g l β haar
      = ∫ U : Configuration g l, placed l R₀ 0 a U ∂wilsonLaw g l β haar :=
  calc ∫ U : Configuration g l, placed l R₀ m a U ∂wilsonLaw g l β haar
      = ∫ U : Configuration g l,
          placed l R₀ 0 a (shiftConfig ((fun _ => (m : ZMod l.val)) : Site l) U)
          ∂wilsonLaw g l β haar :=
        integral_congr_ae (ae_of_all _ fun U => placed_shift l R₀ m a U)
    _ = ∫ U : Configuration g l, placed l R₀ 0 a U ∂wilsonLaw g l β haar :=
        integral_wilsonLaw_shiftConfig β haar _ (placed l R₀ 0 a) (measurable_placed l R₀ 0 ha)

/-- The expectation of the observable on the lattice of side `l`. -/
def torusMean (β : ℝ) (haar : Measure g.image) (R₀ : ℕ) (a : (BoxLink R₀ → g.image) → ℂ) (l : ℕ+) : ℂ :=
  ∫ U : Configuration g l, placed l R₀ 0 a U ∂wilsonLaw g l β haar

lemma norm_torusMean_le (R₀ : ℕ) (a : (BoxLink R₀ → g.image) → ℂ) (c : ℝ) (hc : ∀ V, ‖a V‖ ≤ c)
    (l : ℕ+) : ‖torusMean β haar R₀ a l‖ ≤ c := by
  haveI := isProbabilityMeasure_wilsonLaw (l := l) β haar
  unfold torusMean
  calc ‖∫ U : Configuration g l, placed l R₀ 0 a U ∂wilsonLaw g l β haar‖
      ≤ ∫ _U : Configuration g l, c ∂wilsonLaw g l β haar :=
        norm_integral_le_of_norm_le (integrable_const c) (ae_of_all _ fun U => hc _)
    _ = c := by simp

/-- **The lattice against the box.** On a lattice of side at least `R₀ + 2m`, the expectation of the observable
differs from its expectation over the interior plaquettes of the box `[0, R₀ + 2m)⁴` by at most
`2 c λ^{m−1} (1 + 1/21)^{6 · #links}`. -/
theorem torus_sub_box_le (R₀ m : ℕ) (a : (BoxLink R₀ → g.image) → ℂ) (ha : Measurable a) (c : ℝ)
    (hc : ∀ V, ‖a V‖ ≤ c) (l : ℕ+) (hl : R₀ + 2 * m ≤ l.val) :
    ‖torusMean β haar R₀ a l - gibbsMean β haar (interior (R₀ + 2 * m)) (placed l R₀ m a)‖
      ≤ 2 * c * (63 * (Real.exp (4 * |β|) - 1)) ^ (m - 1)
        * (1 + 1 / 21 : ℝ) ^ (6 * Fintype.card (BoxLink R₀)) := by
  have hδ : 0 ≤ Real.exp (4 * |β|) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hθ : (1 : ℝ) ≤ 1 + 1 / 21 := by norm_num
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc fun _ => 1)
  set X : Finset (Site l × Axis) := Finset.univ.image (obsEmb l R₀ m) with hXdef
  have hX : ∀ e ∈ X, m - 1 ≤ boxPot (R₀ + 2 * m) e := by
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
  have h := gibbsMean_sub_le haar β (boxPot (R₀ + 2 * m)) (boxPot_plaq hl) 21 card_meeting_le
    (1 + 1 / 21) (63 * (Real.exp (4 * |β|) - 1)) hθ (by positivity)
    (rec_arith _ _ hδ one_add_pow_le_three) (interior (R₀ + 2 * m)) Finset.univ (Finset.subset_univ _)
    (fun p hp => boxPot_eq_zero_of_not_interior hl (Finset.mem_sdiff.mp hp).2)
    X (m - 1) hX (placed l R₀ m a) (measurable_placed l R₀ m ha) c (fun U => hc _)
    (fun U V hUV => by
      unfold placed
      congr 1
      funext b
      exact hUV _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
  rw [gibbsMean_univ, integral_placed_shift haar β l R₀ m ha] at h
  refine h.trans ?_
  have hcard : (touch (interior (R₀ + 2 * m)) X).card ≤ 6 * Fintype.card (BoxLink R₀) := by
    have h1 : (touch (interior (R₀ + 2 * m)) X).card ≤ (touch Finset.univ X).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    have h2 := card_touch_univ_le X
    have h3 : X.card ≤ Fintype.card (BoxLink R₀) := Finset.card_image_le.trans (by simp)
    omega
  have hpow : (1 + 1 / 21 : ℝ) ^ (touch (interior (R₀ + 2 * m)) X).card
      ≤ (1 + 1 / 21 : ℝ) ^ (6 * Fintype.card (BoxLink R₀)) := pow_le_pow_right₀ hθ hcard
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

/-- **Two lattices.** For lattices of sides `l, l' ≥ R₀ + 2m`,

  `‖⟨a⟩_l − ⟨a⟩_{l'}‖ ≤ 4 · c · (63 (e^{4|β|} − 1))^{m−1} · (1 + 1/21)^{6 · #links}`. -/
theorem torusMean_sub_le (R₀ m : ℕ) (a : (BoxLink R₀ → g.image) → ℂ) (ha : Measurable a) (c : ℝ)
    (hc : ∀ V, ‖a V‖ ≤ c) (l l' : ℕ+) (hl : R₀ + 2 * m ≤ l.val) (hl' : R₀ + 2 * m ≤ l'.val) :
    ‖torusMean β haar R₀ a l - torusMean β haar R₀ a l'‖
      ≤ 4 * c * (63 * (Real.exp (4 * |β|) - 1)) ^ (m - 1)
        * (1 + 1 / 21 : ℝ) ^ (6 * Fintype.card (BoxLink R₀)) := by
  have h1 := torus_sub_box_le haar β R₀ m a ha c hc l hl
  have h2 := torus_sub_box_le haar β R₀ m a ha c hc l' hl'
  -- the two box expectations are the same number
  have hbox : gibbsMean β haar (interior (R₀ + 2 * m)) (placed l' R₀ m a)
      = gibbsMean β haar (interior (R₀ + 2 * m)) (placed l R₀ m a) :=
    gibbsMean_interior_cast haar β hl hl'
      (fun V : BoxLink (R₀ + 2 * m) → g.image => a fun b => V (liftBox R₀ m b))
      (ha.comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _))
  rw [hbox] at h2
  calc ‖torusMean β haar R₀ a l - torusMean β haar R₀ a l'‖
      = ‖(torusMean β haar R₀ a l - gibbsMean β haar (interior (R₀ + 2 * m)) (placed l R₀ m a))
          - (torusMean β haar R₀ a l'
              - gibbsMean β haar (interior (R₀ + 2 * m)) (placed l R₀ m a))‖ := by
        congr 1
        ring
    _ ≤ ‖torusMean β haar R₀ a l - gibbsMean β haar (interior (R₀ + 2 * m)) (placed l R₀ m a)‖
          + ‖torusMean β haar R₀ a l'
              - gibbsMean β haar (interior (R₀ + 2 * m)) (placed l R₀ m a)‖ := norm_sub_le _ _
    _ ≤ 2 * c * (63 * (Real.exp (4 * |β|) - 1)) ^ (m - 1)
            * (1 + 1 / 21 : ℝ) ^ (6 * Fintype.card (BoxLink R₀))
          + 2 * c * (63 * (Real.exp (4 * |β|) - 1)) ^ (m - 1)
            * (1 + 1 / 21 : ℝ) ^ (6 * Fintype.card (BoxLink R₀)) := add_le_add h1 h2
    _ = 4 * c * (63 * (Real.exp (4 * |β|) - 1)) ^ (m - 1)
          * (1 + 1 / 21 : ℝ) ^ (6 * Fintype.card (BoxLink R₀)) := by ring

/-- **The infinite-volume limit exists, and is the same along every sequence of lattices.** For
`63 (e^{4|β|} − 1) < 1` and a bounded measurable observable `a` of a box, the expectations `⟨a⟩_l` under
`wilsonLaw g l β haar` converge as the side `l` tends to infinity. -/
theorem exists_infiniteVolume_limit (hβ : 63 * (Real.exp (4 * |β|) - 1) < 1) (R₀ : ℕ)
    (a : (BoxLink R₀ → g.image) → ℂ) (ha : Measurable a) (c : ℝ) (hc : ∀ V, ‖a V‖ ≤ c) :
    ∃ ω : ℂ, Tendsto (torusMean β haar R₀ a) atTop (𝓝 ω) := by
  have hδ : 0 ≤ Real.exp (4 * |β|) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hlam0 : 0 ≤ 63 * (Real.exp (4 * |β|) - 1) := by positivity
  have hθ : (1 : ℝ) ≤ 1 + 1 / 21 := by norm_num
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc fun _ => 1)
  refine cauchySeq_tendsto_of_complete ?_
  refine cauchySeq_of_le_tendsto_0
    (fun N : ℕ+ => 4 * c * (63 * (Real.exp (4 * |β|) - 1)) ^ (((N : ℕ) - R₀) / 2 - 1)
      * (1 + 1 / 21 : ℝ) ^ (6 * Fintype.card (BoxLink R₀))) ?_ ?_
  · intro n n' N hn hn'
    have hn1 : (N : ℕ) ≤ n := hn
    have hn1' : (N : ℕ) ≤ n' := hn'
    rw [dist_eq_norm]
    by_cases hN : R₀ ≤ (N : ℕ)
    · exact torusMean_sub_le haar β R₀ (((N : ℕ) - R₀) / 2) a ha c hc n n' (by
        show R₀ + 2 * (((N : ℕ) - R₀) / 2) ≤ (n : ℕ)
        omega) (by
        show R₀ + 2 * (((N : ℕ) - R₀) / 2) ≤ (n' : ℕ)
        omega)
    · -- too small a lattice for the box: the trivial bound
      have hm : ((N : ℕ) - R₀) / 2 - 1 = 0 := by omega
      rw [hm, pow_zero, mul_one]
      have hθE : (1 : ℝ) ≤ (1 + 1 / 21 : ℝ) ^ (6 * Fintype.card (BoxLink R₀)) := one_le_pow₀ hθ
      calc ‖torusMean β haar R₀ a n - torusMean β haar R₀ a n'‖
          ≤ ‖torusMean β haar R₀ a n‖ + ‖torusMean β haar R₀ a n'‖ := norm_sub_le _ _
        _ ≤ c + c := add_le_add (norm_torusMean_le haar β R₀ a c hc n)
            (norm_torusMean_le haar β R₀ a c hc n')
        _ ≤ 4 * c * (1 + 1 / 21 : ℝ) ^ (6 * Fintype.card (BoxLink R₀)) := by nlinarith
  · have hf : Tendsto (fun N : ℕ+ => ((N : ℕ) - R₀) / 2 - 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨⟨2 * (b + 1) + R₀ + 1, by omega⟩, fun N hN => by
        have h1 : 2 * (b + 1) + R₀ + 1 ≤ (N : ℕ) := hN
        omega⟩
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0 hβ).comp hf
    have h := (hpow.const_mul (4 * c)).mul_const
      ((1 + 1 / 21 : ℝ) ^ (6 * Fintype.card (BoxLink R₀)))
    simpa using h

/-- **The rate of convergence.** For `l ≥ R₀ + 2m`,
`‖⟨a⟩_l − ω(a)‖ ≤ 4 · c · (63 (e^{4|β|} − 1))^{m−1} · (1 + 1/21)^{6 · #links}`. -/
theorem torusMean_sub_limit_le (R₀ : ℕ) (a : (BoxLink R₀ → g.image) → ℂ) (ha : Measurable a) (c : ℝ)
    (hc : ∀ V, ‖a V‖ ≤ c) {ω : ℂ} (hω : Tendsto (torusMean β haar R₀ a) atTop (𝓝 ω)) (m : ℕ) (l : ℕ+)
    (hl : R₀ + 2 * m ≤ l.val) :
    ‖torusMean β haar R₀ a l - ω‖
      ≤ 4 * c * (63 * (Real.exp (4 * |β|) - 1)) ^ (m - 1)
        * (1 + 1 / 21 : ℝ) ^ (6 * Fintype.card (BoxLink R₀)) := by
  refine le_of_tendsto ((tendsto_const_nhds.sub hω).norm) ?_
  filter_upwards [Filter.eventually_ge_atTop (⟨R₀ + 2 * m + 1, by omega⟩ : ℕ+)] with l' hl'
  have h1 : R₀ + 2 * m + 1 ≤ (l' : ℕ) := hl'
  exact torusMean_sub_le haar β R₀ m a ha c hc l l' hl (by
    show R₀ + 2 * m ≤ (l' : ℕ)
    omega)

end

end YangMills
