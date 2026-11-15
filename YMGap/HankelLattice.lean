import YMGap.Translation

/-!
# Time-translated correlators have positive Hankel matrices (2026-11-14)

A transfer operator `T` would give, for an observable `F` of the positive half, correlators
`C(n) = ⟨F, Tⁿ F⟩`, and `⟨Tⁱ F, Tʲ F⟩ = C(i + j)`. This file proves the consequence of that picture that does not
need the operator: on the submission's lattice the matrix `[C(i + j)]` is positive semidefinite. It follows from
reflection positivity and translation invariance alone.

A transfer operator on the Gel'fand space of the positive half is not available on a finite torus, because
translations move observables out of the half. The statement below is the finite-torus form: it holds for windows
that fit inside the half.

## What is here

* `InSlab a`, `DependsOnSlab a F`: the links of the time slab `[0, a]`, and observables that read only those.
* `reflection_positive_slab`: reflection positivity for an observable of the slab `[0, L]`:
  `∫ F(U) · conj F(reflected U)` is a nonnegative real.
* `shiftTime n`, `timeCorrelator β haar F n = ∫ F(shifted by n) · conj F(reflected)`.
* `integral_shiftTime_mul_conj`: `∫ F(shift i) · conj F(shift j of reflected) = C(i + j)`.
* `timeCorrelator_psd`: **for an observable of the slab `[0, a]` and any finite family of time shifts `n` with
  `a + nᵢ ≤ L`, the form `Σ xᵢ conj xⱼ C(nᵢ + nⱼ)` is a nonnegative real**, for every complex `x`.
* `hankel_timeCorrelator_psd`: the case `nᵢ = i`, `i ≤ N`: the Hankel matrix `[C(i + j)]` is positive semidefinite.
* `timeCorrelator_even_nonneg`: in particular `C(2k)` is a nonnegative real.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory
open scoped BigOperators ComplexConjugate

variable {g : GaugeGroup} {l : ℕ+} {L : ℕ}

/-! ## Observables of a time slab -/

/-- The links of the time slab `[0, a]`: spatial links at times `≤ a`, time links starting at times `< a`. -/
def InSlab (a : ℕ) (e : Site l × Axis) : Prop :=
  if e.2 = timeAxis then timeVal e.1 < a else timeVal e.1 ≤ a

lemma inSlab_time (a : ℕ) (y : Site l) : InSlab a (y, timeAxis) ↔ timeVal y < a := by
  simp [InSlab]

lemma inSlab_spatial (a : ℕ) (y : Site l) {k : Axis} (hk : k ≠ timeAxis) :
    InSlab a (y, k) ↔ timeVal y ≤ a := by
  simp [InSlab, hk]

lemma inSlab_mono {a b : ℕ} (h : a ≤ b) {e : Site l × Axis} (he : InSlab a e) : InSlab b e := by
  obtain ⟨y, k⟩ := e
  by_cases hk : k = timeAxis
  · subst hk
    rw [inSlab_time] at he ⊢
    omega
  · rw [inSlab_spatial _ _ hk] at he ⊢
    omega

/-- A link of the slab `[0, L]` is shared or positive. -/
lemma fixed_or_pos_of_inSlab {e : Site l × Axis} (h : InSlab L e) : IsFixedLink L e ∨ IsPosLink L e := by
  obtain ⟨y, k⟩ := e
  by_cases hk : k = timeAxis
  · subst hk
    exact Or.inr ((isPosLink_time y).mpr ((inSlab_time L y).mp h))
  · exact fixed_or_pos_spatial y hk ((inSlab_spatial L y hk).mp h)

/-- An observable that reads only the links of the slab `[0, a]`. -/
def DependsOnSlab (a : ℕ) (F : Configuration g l → ℂ) : Prop :=
  ∀ U V : Configuration g l, (∀ e : Site l × Axis, InSlab a e → U e = V e) → F U = F V

lemma DependsOnSlab.mono {a b : ℕ} (h : a ≤ b) {F : Configuration g l → ℂ} (hF : DependsOnSlab a F) :
    DependsOnSlab b F :=
  fun U V hUV => hF U V fun e he => hUV e (inSlab_mono h he)

/-! ## Reflection positivity for observables of the positive half -/

lemma glueHalf_self (U : Configuration g l) {e : Site l × Axis}
    (h : IsFixedLink L e ∨ IsPosLink L e) :
    glueHalf (L := L) (fun f => U f.1, fun p => U p.1) e = U e := by
  rcases h with h | h
  · rw [glueHalf_fixed _ h]
  · rw [glueHalf_pos _ h]

lemma glueHalf_reflected (hL : l.val = 2 * L) (U : Configuration g l) {e : Site l × Axis}
    (h : IsFixedLink L e ∨ IsPosLink L e) :
    glueHalf (L := L) (fun f => U f.1, fun p => reflectConfig U p.1) e = reflectConfig U e := by
  rcases h with h | h
  · rw [glueHalf_fixed _ h, reflectConfig_apply, if_neg h.1, reflectLink_of_fixed hL h]
  · rw [glueHalf_pos _ h]

/-- **Reflection positivity for an observable of the slab `[0, L]`.** -/
theorem reflection_positive_slab (hL : l.val = 2 * L) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsInvInvariant] (β : ℝ)
    (F : Configuration g l → ℂ) (hF : Measurable F) (hdep : DependsOnSlab L F)
    (C : ℝ) (hC : ∀ U, ‖F U‖ ≤ C) :
    ∃ r : ℝ, 0 ≤ r ∧
      ∫ U : Configuration g l, F U * conj (F (reflectConfig U)) ∂wilsonLaw g l β haar = (r : ℂ) := by
  obtain ⟨r, hr, h⟩ := reflection_positive_wilsonLaw hL haar β
    (fun z : (FixedIdx l L → g.image) × (PosIdx l L → g.image) => F (glueHalf z))
    (hF.comp measurable_glueHalf) C (fun z => hC _)
  refine ⟨r, hr, ?_⟩
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  have h1 : F (glueHalf (L := L) (fun f => U f.1, fun p => U p.1)) = F U :=
    hdep _ _ fun e he => glueHalf_self U (fixed_or_pos_of_inSlab he)
  have h2 : F (glueHalf (L := L) (fun f => U f.1, fun p => reflectConfig U p.1)) = F (reflectConfig U) :=
    hdep _ _ fun e he => glueHalf_reflected hL U (fixed_or_pos_of_inSlab he)
  show F U * conj (F (reflectConfig U))
    = F (glueHalf (L := L) (fun f => U f.1, fun p => U p.1))
      * conj (F (glueHalf (L := L) (fun f => U f.1, fun p => reflectConfig U p.1)))
  rw [h1, h2]

/-! ## Time translations -/

/-- Translation by `n` steps in the time direction. -/
def shiftTime (n : ℕ) (U : Configuration g l) : Configuration g l := shiftConfig (n • timeStep l) U

lemma measurable_shiftTime (n : ℕ) : Measurable (shiftTime (g := g) (l := l) n) :=
  measurable_shiftConfig _

lemma timeVal_add_nsmul (x : Site l) (n : ℕ) (h : timeVal x + n < l.val) :
    timeVal (x + n • timeStep l) = timeVal x + n := by
  induction n with
  | zero => simp
  | succ k ih =>
      have hk : timeVal (x + k • timeStep l) = timeVal x + k := ih (by omega)
      rw [succ_nsmul, ← add_assoc, timeVal_add_timeStep _ (by rw [hk]; omega), hk]
      omega

/-- A translated slab observable is an observable of the translated slab. -/
lemma DependsOnSlab.shiftTime {a : ℕ} {F : Configuration g l → ℂ} (hF : DependsOnSlab a F) (n : ℕ)
    (h : a + n < l.val) : DependsOnSlab (a + n) (fun U => F (shiftTime n U)) := by
  intro U V hUV
  apply hF
  rintro ⟨x, i⟩ he
  show U (x + n • timeStep l, i) = V (x + n • timeStep l, i)
  apply hUV
  by_cases hi : i = timeAxis
  · subst hi
    rw [inSlab_time] at he ⊢
    rw [timeVal_add_nsmul x n (by omega)]
    omega
  · rw [inSlab_spatial _ _ hi] at he ⊢
    rw [timeVal_add_nsmul x n (by omega)]
    omega

/-- Translating the reflected configuration forward is reflecting the configuration translated backward. -/
lemma shiftTime_reflectConfig (j : ℕ) (U : Configuration g l) :
    shiftTime j (reflectConfig U) = reflectConfig (shiftConfig (-(j • timeStep l)) U) := by
  have h : reflectSite (-(j • timeStep l)) = j • timeStep l := by
    have := reflectSite_involutive (l := l) (j • timeStep l)
    rwa [reflectSite_nsmul_timeStep] at this
  rw [reflectConfig_shiftConfig, h]
  rfl

/-! ## The correlator -/

/-- **The time correlator of `F`**: `C(n) = ⟨F shifted by n in time · conj (F of the reflected configuration)⟩`. -/
def timeCorrelator (β : ℝ) (haar : Measure g.image) (F : Configuration g l → ℂ) (n : ℕ) : ℂ :=
  ∫ U : Configuration g l, F (shiftTime n U) * conj (F (reflectConfig U)) ∂wilsonLaw g l β haar

/-- **`⟨Tⁱ F, Tʲ F⟩ = C(i + j)`**, from translation invariance. -/
theorem integral_shiftTime_mul_conj (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    (F : Configuration g l → ℂ) (hF : Measurable F) (i j : ℕ) :
    ∫ U : Configuration g l, F (shiftTime i U) * conj (F (shiftTime j (reflectConfig U)))
        ∂wilsonLaw g l β haar = timeCorrelator β haar F (i + j) := by
  set H : Configuration g l → ℂ := fun V =>
    F (shiftTime i V) * conj (F (reflectConfig (shiftConfig (-(j • timeStep l)) V))) with hH
  have hHm : Measurable H :=
    (hF.comp (measurable_shiftTime i)).mul
      (Complex.continuous_conj.measurable.comp
        (hF.comp (measurable_reflectConfig.comp (measurable_shiftConfig _))))
  have h1 : ∫ U : Configuration g l, F (shiftTime i U) * conj (F (shiftTime j (reflectConfig U)))
        ∂wilsonLaw g l β haar = ∫ U : Configuration g l, H U ∂wilsonLaw g l β haar := by
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    show F (shiftTime i U) * conj (F (shiftTime j (reflectConfig U)))
      = F (shiftTime i U) * conj (F (reflectConfig (shiftConfig (-(j • timeStep l)) U)))
    rw [shiftTime_reflectConfig]
  rw [h1, ← integral_wilsonLaw_shiftConfig β haar (j • timeStep l) H hHm]
  unfold timeCorrelator
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  show F (shiftTime i (shiftConfig (j • timeStep l) U))
      * conj (F (reflectConfig (shiftConfig (-(j • timeStep l)) (shiftConfig (j • timeStep l) U))))
    = F (shiftTime (i + j) U) * conj (F (reflectConfig U))
  have e1 : shiftTime i (shiftConfig (j • timeStep l) U) = shiftTime (i + j) U := by
    unfold shiftTime
    rw [shiftConfig_shiftConfig, add_nsmul]
  have e2 : shiftConfig (-(j • timeStep l)) (shiftConfig (j • timeStep l) U) = U := by
    rw [shiftConfig_shiftConfig, neg_add_cancel, shiftConfig_zero]
  rw [e1, e2]

/-! ## Hankel positivity -/

/-- **The correlator is a positive kernel in the time shifts.** Let `F` be a bounded measurable observable of the
slab `[0, a]` on a lattice of side `2 L`, and let `n` be a finite family of time shifts with `a + nᵢ ≤ L`. Then for
every complex `x`, the form `Σᵢ Σⱼ xᵢ · conj xⱼ · C(nᵢ + nⱼ)` is a nonnegative real number. -/
theorem timeCorrelator_psd (hL : l.val = 2 * L) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsInvInvariant] (β : ℝ)
    (F : Configuration g l → ℂ) (hF : Measurable F) (C : ℝ) (hC : ∀ U, ‖F U‖ ≤ C)
    (a : ℕ) (hdep : DependsOnSlab a F) {ι : Type*} [Fintype ι] (n : ι → ℕ) (hn : ∀ i, a + n i ≤ L)
    (x : ι → ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧
      ∑ i : ι, ∑ j : ι, x i * conj (x j) * timeCorrelator β haar F (n i + n j) = (r : ℂ) := by
  haveI := isProbabilityMeasure_wilsonLaw (l := l) β haar
  have hlpos : 0 < l.val := l.pos
  -- the combination `Φ = Σ xᵢ · F ∘ shiftᵢ` is an observable of the positive half
  set Φ : Configuration g l → ℂ := fun U => ∑ i : ι, x i * F (shiftTime (n i) U) with hΦ
  have hΦm : Measurable Φ :=
    Finset.measurable_sum _ fun i _ => measurable_const.mul (hF.comp (measurable_shiftTime _))
  have hΦb : ∀ U, ‖Φ U‖ ≤ ∑ i : ι, ‖x i‖ * C := fun U =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
  have hΦdep : DependsOnSlab L Φ := by
    intro U V hUV
    show ∑ i : ι, x i * F (shiftTime (n i) U) = ∑ i : ι, x i * F (shiftTime (n i) V)
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : a + (n i) ≤ L := hn i
    have hslab : DependsOnSlab L (fun U => F (shiftTime (n i) U)) :=
      (hdep.shiftTime (n i) (by omega)).mono hi
    have heq : F (shiftTime (n i) U) = F (shiftTime (n i) V) := hslab U V hUV
    rw [heq]
  obtain ⟨r, hr, h⟩ := reflection_positive_slab hL haar β Φ hΦm hΦdep _ hΦb
  refine ⟨r, hr, ?_⟩
  rw [← h]
  -- expand the product of the two sums
  have hexp : ∀ U : Configuration g l, Φ U * conj (Φ (reflectConfig U))
      = ∑ i : ι, ∑ j : ι,
          x i * conj (x j) * (F (shiftTime (n i) U) * conj (F (shiftTime (n j) (reflectConfig U)))) := by
    intro U
    simp only [hΦ, map_sum, map_mul, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hexp]
  have hint : ∀ i j : ι, Integrable (fun U : Configuration g l =>
      x i * conj (x j) * (F (shiftTime (n i) U) * conj (F (shiftTime (n j) (reflectConfig U)))))
      (wilsonLaw g l β haar) := by
    intro i j
    have hm : Measurable fun U : Configuration g l =>
        x i * conj (x j) * (F (shiftTime (n i) U) * conj (F (shiftTime (n j) (reflectConfig U)))) :=
      measurable_const.mul ((hF.comp (measurable_shiftTime _)).mul
        (Complex.continuous_conj.measurable.comp
          (hF.comp ((measurable_shiftTime _).comp measurable_reflectConfig))))
    refine Integrable.of_bound hm.aestronglyMeasurable (‖x i * conj (x j)‖ * (C * C))
      (ae_of_all _ fun U => ?_)
    have h0 : 0 ≤ C := (norm_nonneg _).trans (hC U)
    have hFF : ‖F (shiftTime (n i) U) * conj (F (shiftTime (n j) (reflectConfig U)))‖ ≤ C * C := by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (hC _) (hC _) (norm_nonneg _) h0
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hFF (norm_nonneg _)
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_shiftTime_mul_conj β haar F hF]

/-- **The Hankel matrices of the time correlator are positive semidefinite**: for a window with `a + N ≤ L` and every
complex `x`, the Hankel form `Σᵢ Σⱼ xᵢ · conj xⱼ · C(i + j)` over `i, j ≤ N` is a nonnegative real number. -/
theorem hankel_timeCorrelator_psd (hL : l.val = 2 * L) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsInvInvariant] (β : ℝ)
    (F : Configuration g l → ℂ) (hF : Measurable F) (C : ℝ) (hC : ∀ U, ‖F U‖ ≤ C)
    (a : ℕ) (hdep : DependsOnSlab a F) (N : ℕ) (hN : a + N ≤ L) (x : Fin (N + 1) → ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧
      ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        x i * conj (x j) * timeCorrelator β haar F (i.val + j.val) = (r : ℂ) :=
  timeCorrelator_psd hL haar β F hF C hC a hdep (fun i : Fin (N + 1) => i.val)
    (fun i => by have := i.2; omega) x

/-- **Even correlators are nonnegative reals**: `C(2k) = ⟨Tᵏ F, Tᵏ F⟩ ≥ 0`, for `a + k ≤ L`. -/
theorem timeCorrelator_even_nonneg (hL : l.val = 2 * L) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsInvInvariant] (β : ℝ)
    (F : Configuration g l → ℂ) (hF : Measurable F) (C : ℝ) (hC : ∀ U, ‖F U‖ ≤ C)
    (a : ℕ) (hdep : DependsOnSlab a F) (k : ℕ) (hk : a + k ≤ L) :
    ∃ r : ℝ, 0 ≤ r ∧ timeCorrelator β haar F (k + k) = (r : ℂ) := by
  obtain ⟨r, hr, h⟩ := timeCorrelator_psd hL haar β F hF C hC a hdep (fun _ : Unit => k)
    (fun _ => hk) (fun _ => 1)
  refine ⟨r, hr, ?_⟩
  rw [← h]
  simp

end YangMills
