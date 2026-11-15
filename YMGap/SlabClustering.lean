import YMGap.TimeClustering

/-!
# Clustering for observables of a time slab, and the correlator of a mean-zero observable (2026-11-14)

`TimeClustering.lean` treats an observable based at time zero. The transfer-operator argument needs the correlator
`C(n) = ⟨F shifted by n · conj (F reflected)⟩` of an observable `F` of a slab `[0, a]`: the reflected copy then sits
in the slab `[−a, 0]`. This file proves clustering against observables of the slab of links within time distance `a`
of `t = 0`, and the resulting bound on the correlator of a mean-zero observable.

## What is here

* `time_clustering_slab`: `‖⟨A B⟩ − ⟨A⟩⟨B⟩‖ ≤ 2 ‖A‖ ‖B‖ (63 δ)ᵐ (1 + 1/21)^{6 |X|}` when `A` reads a finite set `X`
  of links at time distance at least `m + a`, and `B` reads links at time distance at most `a`.
* `timeDist_reflectLink_le`: the reflection of a link of the slab `[0, a]` is within time distance `a`.
* `timeCorrelator_meanZero_bound`: for a mean-zero `G` reading finitely many links `X₀` of the slab `[0, a]`,
  `‖C(n)‖ ≤ 2 ‖G‖² (63 δ)^{min(n, l − a − n) − a} (1 + 1/21)^{6 |X₀|}`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory
open scoped BigOperators ComplexConjugate

variable {g : GaugeGroup} {l : ℕ+}

lemma timeVal_le_of_inSlab {a : ℕ} {e : Site l × Axis} (h : InSlab a e) : timeVal e.1 ≤ a := by
  obtain ⟨x, i⟩ := e
  by_cases hi : i = timeAxis
  · subst hi
    rw [inSlab_time] at h
    exact h.le
  · exact (inSlab_spatial _ _ hi).mp h

/-- The reflection of a link of the slab `[0, a]` is within time distance `a` of the hyperplane `t = 0`. -/
lemma timeDist_reflectLink_le {a : ℕ} {e : Site l × Axis} (h : InSlab a e) :
    timeDist (reflectLink e) ≤ a := by
  obtain ⟨x, i⟩ := e
  have hlt := timeVal_lt x
  by_cases hi : i = timeAxis
  · subst hi
    rw [inSlab_time] at h
    rw [reflectLink_time]
    show siteDist (reflectSite x - timeStep l) ≤ a
    unfold siteDist
    rw [timeVal_reflect_sub]
    omega
  · rw [inSlab_spatial _ _ hi] at h
    rw [reflectLink_spatial x hi]
    show siteDist (reflectSite x) ≤ a
    unfold siteDist
    rw [timeVal_reflectSite]
    split_ifs with h0 <;> omega

section

variable (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ)

/-- **Clustering against a slab.** If `A` reads only a finite set `X` of links whose time distance exceeds `a` by at
least `m`, and `B` reads only links at time distance at most `a`, then

  `‖⟨A B⟩ − ⟨A⟩⟨B⟩‖ ≤ 2 · cA · cB · (63 (e^{4|β|} − 1))ᵐ · (1 + 1/21)^{6 |X|}`. -/
theorem time_clustering_slab (a : ℕ) (X : Finset (Site l × Axis)) (m : ℕ)
    (hX : ∀ e ∈ X, m ≤ timeDist e - a)
    (A B : Configuration g l → ℂ) (hA : Measurable A) (hB : Measurable B) (cA cB : ℝ)
    (hAb : ∀ U, ‖A U‖ ≤ cA) (hBb : ∀ U, ‖B U‖ ≤ cB)
    (hAdep : ∀ U V : Configuration g l, (∀ e ∈ X, U e = V e) → A U = A V)
    (hBdep : ∀ U V : Configuration g l, (∀ e : Site l × Axis, timeDist e ≤ a → U e = V e) → B U = B V) :
    ‖∫ U : Configuration g l, A U * B U ∂wilsonLaw g l β haar
        - (∫ U : Configuration g l, A U ∂wilsonLaw g l β haar)
          * ∫ U : Configuration g l, B U ∂wilsonLaw g l β haar‖
      ≤ 2 * cA * cB * (63 * (Real.exp (4 * |β|) - 1)) ^ m * (1 + 1 / 21 : ℝ) ^ (6 * X.card) := by
  have hδ : 0 ≤ Real.exp (4 * |β|) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hθ : (1 : ℝ) ≤ 1 + 1 / 21 := by norm_num
  have hcA : 0 ≤ cA := (norm_nonneg _).trans (hAb fun _ => 1)
  have hcB : 0 ≤ cB := (norm_nonneg _).trans (hBb fun _ => 1)
  have h := covariance_bound haar β (fun e : Site l × Axis => timeDist e - a)
    (fun p e he e' he' => by
      have := timeDist_plaq p e he e' he'
      show timeDist e - a ≤ timeDist e' - a + 1
      omega)
    21 card_meeting_le (1 + 1 / 21) (63 * (Real.exp (4 * |β|) - 1)) hθ (by positivity)
    (rec_arith _ _ hδ one_add_pow_le_three) X m hX A B hA hB cA cB hAb hBb hAdep
    (fun U V hUV => hBdep U V fun e he => hUV e (by
      show timeDist e - a = 0
      omega))
  refine h.trans ?_
  have hpow : (1 + 1 / 21 : ℝ) ^ (touch Finset.univ X).card ≤ (1 + 1 / 21 : ℝ) ^ (6 * X.card) :=
    pow_le_pow_right₀ hθ (card_touch_univ_le X)
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

/-- **The correlator of a mean-zero local observable of a slab decays in the torus distance.** Let `G` have mean
zero and read only a finite set `X₀` of links of the slab `[0, a]`. Then for `n + a < l`

  `‖C(n)‖ ≤ 2 · c² · (63 (e^{4|β|} − 1))^{min(n, l − a − n) − a} · (1 + 1/21)^{6 |X₀|}`. -/
theorem timeCorrelator_meanZero_bound (a : ℕ) (X₀ : Finset (Site l × Axis))
    (hX₀ : ∀ e ∈ X₀, InSlab a e)
    (G : Configuration g l → ℂ) (hG : Measurable G) (c : ℝ) (hc : ∀ U, ‖G U‖ ≤ c)
    (hdep : ∀ U V : Configuration g l, (∀ e ∈ X₀, U e = V e) → G U = G V)
    (hmean : ∫ U : Configuration g l, G U ∂wilsonLaw g l β haar = 0)
    (n : ℕ) (hn : n + a < l.val) :
    ‖timeCorrelator β haar G n‖
      ≤ 2 * c * c * (63 * (Real.exp (4 * |β|) - 1)) ^ (min n (l.val - a - n) - a)
        * (1 + 1 / 21 : ℝ) ^ (6 * X₀.card) := by
  have hδ : 0 ≤ Real.exp (4 * |β|) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hθ : (1 : ℝ) ≤ 1 + 1 / 21 := by norm_num
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc fun _ => 1)
  set X : Finset (Site l × Axis) := X₀.image fun e => (e.1 + n • timeStep l, e.2) with hXdef
  have hX : ∀ e ∈ X, min n (l.val - a - n) - a ≤ timeDist e - a := by
    intro e he
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
    have h0 := timeVal_le_of_inSlab (hX₀ e₀ he₀)
    have hval : timeVal (e₀.1 + n • timeStep l) = timeVal e₀.1 + n :=
      timeVal_add_nsmul e₀.1 n (by omega)
    show min n (l.val - a - n) - a ≤ siteDist (e₀.1 + n • timeStep l) - a
    unfold siteDist
    rw [hval]
    omega
  have hbound := time_clustering_slab haar β a X (min n (l.val - a - n) - a) hX
    (fun U => G (shiftTime n U)) (fun U => conj (G (reflectConfig U)))
    (hG.comp (measurable_shiftTime n))
    (Complex.continuous_conj.measurable.comp (hG.comp measurable_reflectConfig)) c c
    (fun U => hc _) (fun U => by rw [RCLike.norm_conj]; exact hc _)
    (fun U V hUV => hdep _ _ fun e he =>
      hUV (e.1 + n • timeStep l, e.2) (Finset.mem_image.mpr ⟨e, he, rfl⟩))
    (fun U V hUV => by
      show conj (G (reflectConfig U)) = conj (G (reflectConfig V))
      rw [hdep (reflectConfig U) (reflectConfig V) fun e he => by
        rw [reflectConfig_apply, reflectConfig_apply,
          hUV (reflectLink e) (timeDist_reflectLink_le (hX₀ e he))]])
  have e2 : ∫ U : Configuration g l, G (shiftTime n U) ∂wilsonLaw g l β haar = 0 := by
    rw [← hmean]
    exact integral_wilsonLaw_shiftConfig β haar (n • timeStep l) G hG
  rw [e2, zero_mul, sub_zero] at hbound
  change ‖timeCorrelator β haar G n‖ ≤ _ at hbound
  refine hbound.trans ?_
  have hcard : X.card ≤ X₀.card := Finset.card_image_le
  have hpow : (1 + 1 / 21 : ℝ) ^ (6 * X.card) ≤ (1 + 1 / 21 : ℝ) ^ (6 * X₀.card) :=
    pow_le_pow_right₀ hθ (Nat.mul_le_mul_left 6 hcard)
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

end

end YangMills
