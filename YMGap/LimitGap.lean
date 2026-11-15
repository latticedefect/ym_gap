import YMGap.InfiniteVolume
import YMGap.HankelLimit

/-!
# The infinite-volume limit has a mass gap, at strong coupling (2026-11-14)

`HankelLimit.lean` proves the gap inequality for any sequence of lattices along which the correlators converge.
`InfiniteVolume.lean` proves that the expectation of every observable of a box converges. This file joins them: the
time correlator of an observable of a box is itself the expectation of an observable of a larger box, so it
converges, and the gap inequality holds for the limit with no hypothesis of convergence.

## What is here

* `fwdBox`, `bwdBox`, `reflObs`, `corObs`: the forward and the reflected copy of an observable, in the coordinates
  of a larger box.
* `timeCorrelator_placed`: the time correlator of an observable of a box is the expectation of `corObs`.
* `integral_placed_reflect`: so is the expectation of the reflected observable.
* `timeCorrelator_sub_const`: the correlator of an observable with its mean removed.
* `limit_has_gap`: **for every bounded measurable observable of a box, the connected time correlators converge along
  the lattices of even side, and their limits satisfy the Hankel gap inequality with `λ = 63 (e^{4|β|} − 1)`.**
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory Filter
open scoped BigOperators ComplexConjugate Topology

variable {g : GaugeGroup}

/-! ## Coordinates of the forward and the reflected copy -/

section Coordinates

variable (R₀ t : ℕ)

/-- The coordinates of a link of the box after `t + R₀` steps forward in time. -/
def fwdCoord (b : BoxLink R₀) (k : Axis) : ℕ :=
  if k = timeAxis then b.1 k + t + R₀ else b.1 k

/-- The coordinates of the reflection of a link of the box, after `R₀` steps forward in time. -/
def bwdCoord (b : BoxLink R₀) (k : Axis) : ℕ :=
  if k = timeAxis then (if b.2 = timeAxis then R₀ - 1 - b.1 k else R₀ - b.1 k) else b.1 k

lemma fwdCoord_lt (b : BoxLink R₀) (k : Axis) : fwdCoord R₀ t b k < 2 * R₀ + t + 1 := by
  unfold fwdCoord
  have := (b.1 k).2
  split_ifs <;> omega

lemma bwdCoord_lt (b : BoxLink R₀) (k : Axis) : bwdCoord R₀ b k < 2 * R₀ + t + 1 := by
  unfold bwdCoord
  have := (b.1 k).2
  split_ifs <;> omega

/-- The forward copy of a link, in the box `[0, 2 R₀ + t + 1)⁴`. -/
def fwdBox (b : BoxLink R₀) : BoxLink (2 * R₀ + t + 1) :=
  (fun k => ⟨fwdCoord R₀ t b k, fwdCoord_lt R₀ t b k⟩, b.2)

/-- The reflected copy of a link, in the box `[0, 2 R₀ + t + 1)⁴`. -/
def bwdBox (b : BoxLink R₀) : BoxLink (2 * R₀ + t + 1) :=
  (fun k => ⟨bwdCoord R₀ b k, bwdCoord_lt R₀ t b k⟩, b.2)

/-- The reflected observable, in the coordinates of the larger box. -/
def reflObs (a : (BoxLink R₀ → g.image) → ℂ) (V : BoxLink (2 * R₀ + t + 1) → g.image) : ℂ :=
  a fun b => if b.2 = timeAxis then (V (bwdBox R₀ t b))⁻¹ else V (bwdBox R₀ t b)

/-- The observable whose expectation is the time correlator at separation `t`. -/
def corObs (a : (BoxLink R₀ → g.image) → ℂ) (V : BoxLink (2 * R₀ + t + 1) → g.image) : ℂ :=
  a (fun b => V (fwdBox R₀ t b)) * conj (reflObs R₀ t a V)

variable {R₀ t}

lemma measurable_reflObs {a : (BoxLink R₀ → g.image) → ℂ} (ha : Measurable a) :
    Measurable (reflObs (g := g) R₀ t a) := by
  refine ha.comp (measurable_pi_iff.mpr fun b => ?_)
  by_cases hb : b.2 = timeAxis
  · simp only [hb, if_true]
    exact (measurable_pi_apply _).inv
  · simp only [hb, if_false]
    exact measurable_pi_apply _

lemma measurable_corObs {a : (BoxLink R₀ → g.image) → ℂ} (ha : Measurable a) :
    Measurable (corObs (g := g) R₀ t a) :=
  (ha.comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)).mul
    (Complex.continuous_conj.measurable.comp (measurable_reflObs ha))

lemma norm_reflObs_le {a : (BoxLink R₀ → g.image) → ℂ} {c : ℝ} (hc : ∀ V, ‖a V‖ ≤ c)
    (V : BoxLink (2 * R₀ + t + 1) → g.image) : ‖reflObs R₀ t a V‖ ≤ c := hc _

lemma norm_corObs_le {a : (BoxLink R₀ → g.image) → ℂ} {c : ℝ} (hc : ∀ V, ‖a V‖ ≤ c)
    (V : BoxLink (2 * R₀ + t + 1) → g.image) : ‖corObs R₀ t a V‖ ≤ c * c := by
  have h0 : 0 ≤ c := (norm_nonneg _).trans (hc fun _ => 1)
  unfold corObs
  rw [norm_mul, RCLike.norm_conj]
  exact mul_le_mul (hc _) (norm_reflObs_le hc V) (norm_nonneg _) h0

end Coordinates

/-! ## The links read by the two copies -/

section Links

variable {l : ℕ+}

lemma nsmul_timeStep_time (l : ℕ+) (n : ℕ) : (n • timeStep l) timeAxis = (n : ZMod l.val) := by
  simp [timeStep]

lemma nsmul_timeStep_of_ne (l : ℕ+) (n : ℕ) {k : Axis} (hk : k ≠ timeAxis) :
    (n • timeStep l) k = 0 := by
  simp [timeStep, Pi.single_eq_of_ne hk]

/-- The link read by the forward copy. -/
lemma fwd_link (R₀ t : ℕ) (l : ℕ+) (b : BoxLink R₀) :
    ((obsEmb l R₀ 0 b).1 + (t + R₀) • timeStep l, (obsEmb l R₀ 0 b).2)
      = obsEmb l (2 * R₀ + t + 1) 0 (fwdBox R₀ t b) := by
  refine Prod.ext (funext fun k => ?_) rfl
  show ((b.1 k + 0 : ℕ) : ZMod l.val) + ((t + R₀) • timeStep l) k
    = ((fwdCoord R₀ t b k + 0 : ℕ) : ZMod l.val)
  unfold fwdCoord
  by_cases hk : k = timeAxis
  · subst hk
    rw [nsmul_timeStep_time, if_pos rfl]
    push_cast
    ring
  · rw [nsmul_timeStep_of_ne l _ hk, if_neg hk, add_zero]

/-- The link read by the reflected copy. -/
lemma bwd_link (R₀ t : ℕ) (l : ℕ+) (b : BoxLink R₀) :
    ((reflectLink (obsEmb l R₀ 0 b)).1 + R₀ • timeStep l, (reflectLink (obsEmb l R₀ 0 b)).2)
      = obsEmb l (2 * R₀ + t + 1) 0 (bwdBox R₀ t b) := by
  have hbt := (b.1 timeAxis).2
  refine Prod.ext (funext fun k => ?_) (reflectLink_snd _)
  show (reflectLink (obsEmb l R₀ 0 b)).1 k + (R₀ • timeStep l) k
    = ((bwdCoord R₀ b k + 0 : ℕ) : ZMod l.val)
  have he : obsEmb l R₀ 0 b = ((fun j => ((b.1 j + 0 : ℕ) : ZMod l.val) : Site l), b.2) := rfl
  rw [he]
  unfold bwdCoord
  by_cases hb : b.2 = timeAxis
  · rw [hb, reflectLink_time]
    by_cases hk : k = timeAxis
    · subst hk
      rw [nsmul_timeStep_time, if_pos rfl, if_pos rfl]
      have hcast : ((R₀ - 1 - (b.1 timeAxis : ℕ) + 0 : ℕ) : ZMod l.val)
          = (R₀ : ZMod l.val) - 1 - ((b.1 timeAxis : ℕ) : ZMod l.val) := by
        rw [add_zero, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast]
      show reflectSite _ timeAxis - (timeStep l) timeAxis + (R₀ : ZMod l.val) = _
      rw [reflectSite_time]
      simp [timeStep]
      ring
    · rw [nsmul_timeStep_of_ne l _ hk, if_neg hk, add_zero]
      show reflectSite _ k - (timeStep l) k = _
      rw [reflectSite_of_ne _ hk]
      simp [timeStep, Pi.single_eq_of_ne hk]
  · rw [reflectLink_spatial _ hb]
    by_cases hk : k = timeAxis
    · subst hk
      rw [nsmul_timeStep_time, if_pos rfl, if_neg hb]
      have hcast : ((R₀ - (b.1 timeAxis : ℕ) + 0 : ℕ) : ZMod l.val)
          = (R₀ : ZMod l.val) - ((b.1 timeAxis : ℕ) : ZMod l.val) := by
        rw [add_zero, Nat.cast_sub (by omega)]
      rw [hcast]
      simp only [reflectSite_time]
      push_cast
      ring
    · rw [nsmul_timeStep_of_ne l _ hk, if_neg hk, add_zero]
      simp only [reflectSite_of_ne _ hk]

/-- The forward copy, as an observable of the larger box. -/
lemma placed_forward (R₀ t : ℕ) (l : ℕ+) (a : (BoxLink R₀ → g.image) → ℂ) (U : Configuration g l) :
    placed l R₀ 0 a (shiftTime t (shiftTime R₀ U))
      = placed l (2 * R₀ + t + 1) 0 (fun V => a fun b => V (fwdBox R₀ t b)) U := by
  rw [shiftTime_shiftTime]
  unfold placed
  congr 1
  funext b
  exact congrArg U (fwd_link R₀ t l b)

/-- The reflected copy, as an observable of the larger box. -/
lemma placed_reflect (R₀ t : ℕ) (l : ℕ+) (a : (BoxLink R₀ → g.image) → ℂ) (U : Configuration g l) :
    placed l R₀ 0 a (reflectConfig (shiftTime R₀ U))
      = placed l (2 * R₀ + t + 1) 0 (reflObs R₀ t a) U := by
  unfold placed reflObs
  congr 1
  funext b
  rw [reflectConfig_apply]
  have h : shiftTime R₀ U (reflectLink (obsEmb l R₀ 0 b))
      = U (obsEmb l (2 * R₀ + t + 1) 0 (bwdBox R₀ t b)) := congrArg U (bwd_link R₀ t l b)
  rw [h]
  rfl

end Links

/-! ## The correlator as an expectation -/

section

variable (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ)

/-- **The time correlator of an observable of a box is the expectation of an observable of a larger box.** -/
theorem timeCorrelator_placed (R₀ t : ℕ) (a : (BoxLink R₀ → g.image) → ℂ) (ha : Measurable a) (l : ℕ+) :
    timeCorrelator β haar (placed l R₀ 0 a) t
      = torusMean β haar (2 * R₀ + t + 1) (corObs R₀ t a) l := by
  have hH : Measurable fun U : Configuration g l =>
      placed l R₀ 0 a (shiftTime t U) * conj (placed l R₀ 0 a (reflectConfig U)) :=
    ((measurable_placed l R₀ 0 ha).comp (measurable_shiftTime t)).mul
      (Complex.continuous_conj.measurable.comp
        ((measurable_placed l R₀ 0 ha).comp measurable_reflectConfig))
  unfold timeCorrelator torusMean
  rw [← integral_wilsonLaw_shiftConfig β haar (R₀ • timeStep l)
    (fun U : Configuration g l =>
      placed l R₀ 0 a (shiftTime t U) * conj (placed l R₀ 0 a (reflectConfig U))) hH]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  show placed l R₀ 0 a (shiftTime t (shiftTime R₀ U))
      * conj (placed l R₀ 0 a (reflectConfig (shiftTime R₀ U)))
    = placed l (2 * R₀ + t + 1) 0 (corObs R₀ t a) U
  rw [placed_forward, placed_reflect]
  rfl

/-- The expectation of the reflected observable is the expectation of an observable of a larger box. -/
theorem integral_placed_reflect (R₀ t : ℕ) (a : (BoxLink R₀ → g.image) → ℂ) (ha : Measurable a)
    (l : ℕ+) :
    ∫ V : Configuration g l, placed l R₀ 0 a (reflectConfig V) ∂wilsonLaw g l β haar
      = torusMean β haar (2 * R₀ + t + 1) (reflObs R₀ t a) l := by
  have hH : Measurable fun V : Configuration g l => placed l R₀ 0 a (reflectConfig V) :=
    (measurable_placed l R₀ 0 ha).comp measurable_reflectConfig
  unfold torusMean
  rw [← integral_wilsonLaw_shiftConfig β haar (R₀ • timeStep l)
    (fun V : Configuration g l => placed l R₀ 0 a (reflectConfig V)) hH]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  exact placed_reflect R₀ t l a U

/-- **The correlator of an observable with its mean removed.** -/
theorem timeCorrelator_sub_const {l : ℕ+} (F : Configuration g l → ℂ) (hF : Measurable F) (c : ℝ)
    (hc : ∀ U, ‖F U‖ ≤ c) (t : ℕ) :
    timeCorrelator β haar (fun U => F U - ∫ V : Configuration g l, F V ∂wilsonLaw g l β haar) t
      = timeCorrelator β haar F t
        - (∫ V : Configuration g l, F V ∂wilsonLaw g l β haar)
          * conj (∫ V : Configuration g l, F (reflectConfig V) ∂wilsonLaw g l β haar) := by
  haveI := isProbabilityMeasure_wilsonLaw (l := l) β haar
  have h0 : 0 ≤ c := (norm_nonneg _).trans (hc fun _ => 1)
  set z : ℂ := ∫ V : Configuration g l, F V ∂wilsonLaw g l β haar with hz
  have m1 : Measurable fun U : Configuration g l => F (shiftTime t U) := hF.comp (measurable_shiftTime t)
  have m2 : Measurable fun U : Configuration g l => conj (F (reflectConfig U)) :=
    Complex.continuous_conj.measurable.comp (hF.comp measurable_reflectConfig)
  have i1 : Integrable (fun U : Configuration g l => F (shiftTime t U) * conj (F (reflectConfig U)))
      (wilsonLaw g l β haar) :=
    Integrable.of_bound (m1.mul m2).aestronglyMeasurable (c * c) (ae_of_all _ fun U => by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (hc _) (hc _) (norm_nonneg _) h0)
  have i2 : Integrable (fun U : Configuration g l => F (shiftTime t U)) (wilsonLaw g l β haar) :=
    Integrable.of_bound m1.aestronglyMeasurable c (ae_of_all _ fun U => hc _)
  have i3 : Integrable (fun U : Configuration g l => conj (F (reflectConfig U)))
      (wilsonLaw g l β haar) :=
    Integrable.of_bound m2.aestronglyMeasurable c (ae_of_all _ fun U => by
      rw [RCLike.norm_conj]
      exact hc _)
  have e2 : ∫ U : Configuration g l, F (shiftTime t U) ∂wilsonLaw g l β haar = z :=
    integral_wilsonLaw_shiftConfig β haar (t • timeStep l) F hF
  have e3 : ∫ U : Configuration g l, conj (F (reflectConfig U)) ∂wilsonLaw g l β haar
      = conj (∫ U : Configuration g l, F (reflectConfig U) ∂wilsonLaw g l β haar) := integral_conj
  have hpt : ∀ U : Configuration g l, (F (shiftTime t U) - z) * conj (F (reflectConfig U) - z)
      = F (shiftTime t U) * conj (F (reflectConfig U)) - conj z * F (shiftTime t U)
        - z * conj (F (reflectConfig U)) + z * conj z := by
    intro U
    rw [map_sub]
    ring
  have j1 : Integrable (fun U : Configuration g l => conj z * F (shiftTime t U))
      (wilsonLaw g l β haar) := i2.const_mul _
  have j2 : Integrable (fun U : Configuration g l => z * conj (F (reflectConfig U)))
      (wilsonLaw g l β haar) := i3.const_mul _
  have j12 : Integrable (fun U : Configuration g l =>
      F (shiftTime t U) * conj (F (reflectConfig U)) - conj z * F (shiftTime t U))
      (wilsonLaw g l β haar) := i1.sub j1
  have j123 : Integrable (fun U : Configuration g l =>
      F (shiftTime t U) * conj (F (reflectConfig U)) - conj z * F (shiftTime t U)
        - z * conj (F (reflectConfig U))) (wilsonLaw g l β haar) := j12.sub j2
  show ∫ U : Configuration g l, (F (shiftTime t U) - z) * conj (F (reflectConfig U) - z)
      ∂wilsonLaw g l β haar = _
  simp_rw [hpt]
  rw [integral_add j123 (integrable_const _), integral_sub j12 j2, integral_sub i1 j1,
    integral_const_mul, integral_const_mul, e2, e3]
  unfold timeCorrelator
  simp
  ring

/-! ## The gap of the limit -/

/-- The lattice of side `2 (k + 1)`. -/
def evenSide (k : ℕ) : ℕ+ := ⟨2 * (k + 1), by omega⟩

lemma tendsto_evenSide : Tendsto evenSide atTop atTop :=
  tendsto_atTop_atTop.mpr fun b => ⟨(b : ℕ), fun k hk => by
    show (b : ℕ) ≤ 2 * (k + 1)
    omega⟩

/-- A link of the box is in the time slab `[0, R₀]` of every lattice. -/
lemma inSlab_obsEmb (l : ℕ+) (R₀ : ℕ) (b : BoxLink R₀) : InSlab R₀ (obsEmb l R₀ 0 b) := by
  have hb := (b.1 timeAxis).2
  have hv : timeVal (obsEmb l R₀ 0 b).1 ≤ b.1 timeAxis := by
    show (((b.1 timeAxis + 0 : ℕ) : ZMod l.val)).val ≤ b.1 timeAxis
    rw [ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans (by omega)
  show if b.2 = timeAxis then timeVal (obsEmb l R₀ 0 b).1 < R₀ else timeVal (obsEmb l R₀ 0 b).1 ≤ R₀
  split_ifs <;> omega

/-- **The infinite-volume limit has a mass gap, at strong coupling.** Let `haar` be a probability measure invariant
under inversion, `λ = 63 (e^{4|β|} − 1) < 1`, and `a` a bounded measurable observable of the links of a box. Along
the lattices of even side, the time correlators of `a` with its mean removed converge, `C(t) → cor t` for every `t`,
and for every family of shifts `n` and every complex `x`

  `Re Σᵢ Σⱼ xᵢ conj xⱼ cor(nᵢ + nⱼ + 2) ≤ λ² · Re Σᵢ Σⱼ xᵢ conj xⱼ cor(nᵢ + nⱼ)`.

In operator language: on the vectors `u = Σ xᵢ T^{nᵢ} (a − ⟨a⟩)` of the limit, `⟨T u, T u⟩ ≤ λ² ⟨u, u⟩`. -/
theorem limit_has_gap [haar.IsInvInvariant] (hβ : 63 * (Real.exp (4 * |β|) - 1) < 1) (R₀ : ℕ)
    (a : (BoxLink R₀ → g.image) → ℂ) (ha : Measurable a) (c : ℝ) (hc : ∀ V, ‖a V‖ ≤ c) :
    ∃ cor : ℕ → ℂ,
      (∀ t, Tendsto (fun k : ℕ => timeCorrelator β haar
          (fun U : Configuration g (evenSide k) =>
            placed (evenSide k) R₀ 0 a U - torusMean β haar R₀ a (evenSide k)) t) atTop (𝓝 (cor t))) ∧
      ∀ (m : ℕ) (n : Fin m → ℕ) (x : Fin m → ℂ),
        (∑ i : Fin m, ∑ j : Fin m, x i * conj (x j) * cor (n i + n j + 2)).re
          ≤ (63 * (Real.exp (4 * |β|) - 1)) ^ 2
            * (∑ i : Fin m, ∑ j : Fin m, x i * conj (x j) * cor (n i + n j)).re := by
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc fun _ => 1)
  obtain ⟨ω, hω⟩ := exists_infiniteVolume_limit haar β hβ R₀ a ha c hc
  obtain ⟨ω', hω'⟩ := exists_infiniteVolume_limit haar β hβ (2 * R₀ + 0 + 1) (reflObs R₀ 0 a)
    (measurable_reflObs (t := 0) ha) c (norm_reflObs_le (t := 0) hc)
  have hcorF : ∀ t, ∃ ξ : ℂ, Tendsto (torusMean β haar (2 * R₀ + t + 1) (corObs R₀ t a)) atTop (𝓝 ξ) :=
    fun t => exists_infiniteVolume_limit haar β hβ (2 * R₀ + t + 1) (corObs R₀ t a)
      (measurable_corObs (t := t) ha) (c * c) (norm_corObs_le (t := t) hc)
  choose ξ hξ using hcorF
  -- the connected correlators converge
  have hconv : ∀ t, Tendsto (fun k : ℕ => timeCorrelator β haar
      (fun U : Configuration g (evenSide k) =>
        placed (evenSide k) R₀ 0 a U - torusMean β haar R₀ a (evenSide k)) t) atTop
      (𝓝 (ξ t - ω * conj ω')) := by
    intro t
    have h1 : ∀ k : ℕ, timeCorrelator β haar
        (fun U : Configuration g (evenSide k) =>
          placed (evenSide k) R₀ 0 a U - torusMean β haar R₀ a (evenSide k)) t
        = torusMean β haar (2 * R₀ + t + 1) (corObs R₀ t a) (evenSide k)
          - torusMean β haar R₀ a (evenSide k)
            * conj (torusMean β haar (2 * R₀ + 0 + 1) (reflObs R₀ 0 a) (evenSide k)) := by
      intro k
      have h := timeCorrelator_sub_const haar β (placed (evenSide k) R₀ 0 a)
        (measurable_placed (evenSide k) R₀ 0 ha) c (fun U => hc _) t
      rw [timeCorrelator_placed haar β R₀ t a ha (evenSide k),
        integral_placed_reflect haar β R₀ 0 a ha (evenSide k)] at h
      exact h
    simp_rw [h1]
    exact ((hξ t).comp tendsto_evenSide).sub
      ((hω.comp tendsto_evenSide).mul
        ((Complex.continuous_conj.tendsto _).comp (hω'.comp tendsto_evenSide)))
  refine ⟨fun t => ξ t - ω * conj ω', hconv, fun m n x => ?_⟩
  exact hankel_gap_in_limit (fun k => evenSide k) (fun k => k + 1) (fun k => rfl)
    (tendsto_add_atTop_nat 1) haar β hβ.le R₀ (Fintype.card (BoxLink R₀)) (c + c)
    (fun k => Finset.univ.image (obsEmb (evenSide k) R₀ 0))
    (fun k => Finset.card_image_le.trans (by simp))
    (fun k e he => by
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp he
      exact inSlab_obsEmb (evenSide k) R₀ b)
    (fun k (U : Configuration g (evenSide k)) =>
      placed (evenSide k) R₀ 0 a U - torusMean β haar R₀ a (evenSide k))
    (fun k => (measurable_placed (evenSide k) R₀ 0 ha).sub measurable_const)
    (fun k U => (norm_sub_le _ _).trans
      (add_le_add (hc _) (norm_torusMean_le haar β R₀ a c hc (evenSide k))))
    (fun k U V hUV => by
      show placed (evenSide k) R₀ 0 a U - _ = placed (evenSide k) R₀ 0 a V - _
      have : placed (evenSide k) R₀ 0 a U = placed (evenSide k) R₀ 0 a V := by
        unfold placed
        congr 1
        funext b
        exact hUV _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))
      rw [this])
    (fun k => by
      haveI := isProbabilityMeasure_wilsonLaw (l := evenSide k) β haar
      have hint : Integrable (placed (evenSide k) R₀ 0 a) (wilsonLaw g (evenSide k) β haar) :=
        Integrable.of_bound (measurable_placed (evenSide k) R₀ 0 ha).aestronglyMeasurable c
          (ae_of_all _ fun U => hc _)
      rw [integral_sub hint (integrable_const _)]
      simp [torusMean])
    (fun t => ξ t - ω * conj ω') hconv n x

end

end YangMills
