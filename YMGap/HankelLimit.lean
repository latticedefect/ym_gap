import YMGap.SpectralGap

/-!
# The Hankel gap condition holds in the infinite-volume limit at strong coupling (2026-11-14)

`gap_in_limit` is `⟨T G, T G⟩ ≤ λ² ⟨G, G⟩` in the limit, for one mean-zero local observable `G`. A combination
`u = Σ xᵢ T^{nᵢ} G` of time translates is again a mean-zero local observable, and its correlators are the Hankel sums
`⟨T^t u, u⟩ = Σᵢ Σⱼ xᵢ conj xⱼ C(nᵢ + nⱼ + t)`. So in the limit

  `Σᵢ Σⱼ xᵢ conj xⱼ c(nᵢ + nⱼ + 2) ≤ λ² · Σᵢ Σⱼ xᵢ conj xⱼ c(nᵢ + nⱼ)`

for the limiting correlator `c`, every family of shifts and every complex `x`. With `r = 1/λ` this is the Hankel gap
condition `⟨u, (1 − r² T²) u⟩ ≥ 0` of `ChannelGap.lean`, which the finite periodic lattice cannot satisfy and the
limit does.

## What is here

* `shiftTime_shiftTime`, `inSlab_shift`.
* `timeCorrelator_comb`: the correlator of a combination of time translates is a Hankel sum.
* `hankel_gap_in_limit`: the inequality above.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory Filter
open scoped BigOperators ComplexConjugate Topology

section

variable {g : GaugeGroup} {l : ℕ+}

lemma shiftTime_shiftTime (a b : ℕ) (U : Configuration g l) :
    shiftTime a (shiftTime b U) = shiftTime (a + b) U := by
  unfold shiftTime
  rw [shiftConfig_shiftConfig, add_nsmul]

/-- A link of the slab `[0, a]`, moved `n` steps forward in time, is in the slab `[0, a + n]`. -/
lemma inSlab_shift {a : ℕ} {e : Site l × Axis} (h : InSlab a e) (n : ℕ) (hn : a + n < l.val) :
    InSlab (a + n) (e.1 + n • timeStep l, e.2) := by
  obtain ⟨x, i⟩ := e
  have ht : timeVal x ≤ a := timeVal_le_of_inSlab h
  have hval : timeVal (x + n • timeStep l) = timeVal x + n := timeVal_add_nsmul x n (by omega)
  by_cases hi : i = timeAxis
  · subst hi
    rw [inSlab_time] at h
    show InSlab (a + n) (x + n • timeStep l, timeAxis)
    rw [inSlab_time]
    omega
  · rw [inSlab_spatial _ _ hi] at h
    show InSlab (a + n) (x + n • timeStep l, i)
    rw [inSlab_spatial _ _ hi]
    omega

/-- **The correlator of a combination of time translates is a Hankel sum.** -/
theorem timeCorrelator_comb (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    (G : Configuration g l → ℂ) (hG : Measurable G) (c : ℝ) (hc : ∀ U, ‖G U‖ ≤ c)
    {m : ℕ} (n : Fin m → ℕ) (x : Fin m → ℂ) (t : ℕ) :
    timeCorrelator β haar (fun U => ∑ i : Fin m, x i * G (shiftTime (n i) U)) t
      = ∑ i : Fin m, ∑ j : Fin m, x i * conj (x j) * timeCorrelator β haar G (n i + n j + t) := by
  haveI := isProbabilityMeasure_wilsonLaw (l := l) β haar
  have hexp : ∀ U : Configuration g l,
      (∑ i : Fin m, x i * G (shiftTime (n i) (shiftTime t U)))
          * conj (∑ i : Fin m, x i * G (shiftTime (n i) (reflectConfig U)))
        = ∑ i : Fin m, ∑ j : Fin m, x i * conj (x j)
            * (G (shiftTime (n i + t) U) * conj (G (shiftTime (n j) (reflectConfig U)))) := by
    intro U
    simp only [map_sum, map_mul, Finset.sum_mul_sum, shiftTime_shiftTime]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hint : ∀ i j : Fin m, Integrable (fun U : Configuration g l =>
      x i * conj (x j) * (G (shiftTime (n i + t) U) * conj (G (shiftTime (n j) (reflectConfig U)))))
      (wilsonLaw g l β haar) := by
    intro i j
    have hm : Measurable fun U : Configuration g l =>
        x i * conj (x j) * (G (shiftTime (n i + t) U) * conj (G (shiftTime (n j) (reflectConfig U)))) :=
      measurable_const.mul ((hG.comp (measurable_shiftTime _)).mul
        (Complex.continuous_conj.measurable.comp
          (hG.comp ((measurable_shiftTime _).comp measurable_reflectConfig))))
    refine Integrable.of_bound hm.aestronglyMeasurable (‖x i * conj (x j)‖ * (c * c))
      (ae_of_all _ fun U => ?_)
    have h0 : 0 ≤ c := (norm_nonneg _).trans (hc U)
    have hFF : ‖G (shiftTime (n i + t) U) * conj (G (shiftTime (n j) (reflectConfig U)))‖ ≤ c * c := by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (hc _) (hc _) (norm_nonneg _) h0
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hFF (norm_nonneg _)
  show ∫ U : Configuration g l, (∑ i : Fin m, x i * G (shiftTime (n i) (shiftTime t U)))
      * conj (∑ i : Fin m, x i * G (shiftTime (n i) (reflectConfig U))) ∂wilsonLaw g l β haar = _
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_shiftTime_mul_conj β haar G hG, add_right_comm (n i) t (n j)]

end

/-- **The Hankel gap condition in the infinite-volume limit, at strong coupling.** With the lattices and the family
`G` of `gap_in_limit`, suppose the correlators converge, `C(t) → cor t` for every `t`. Then for every family of
shifts `n` and every complex `x`,

  `Re Σᵢ Σⱼ xᵢ conj xⱼ cor(nᵢ + nⱼ + 2) ≤ λ² · Re Σᵢ Σⱼ xᵢ conj xⱼ cor(nᵢ + nⱼ)`,   `λ = 63 (e^{4|β|} − 1)`.

In operator language: `⟨T u, T u⟩ ≤ λ² ⟨u, u⟩` for `u = Σ xᵢ T^{nᵢ} G`. -/
theorem hankel_gap_in_limit {g : GaugeGroup} (l : ℕ → ℕ+) (L : ℕ → ℕ) (hl : ∀ k, (l k).val = 2 * L k)
    (hL : Tendsto L atTop atTop)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsInvInvariant] (β : ℝ)
    (hβ : 63 * (Real.exp (4 * |β|) - 1) ≤ 1)
    (a M : ℕ) (c : ℝ)
    (X : (k : ℕ) → Finset (Site (l k) × Axis)) (hXcard : ∀ k, (X k).card ≤ M)
    (hXslab : ∀ k, ∀ e ∈ X k, InSlab a e)
    (G : (k : ℕ) → Configuration g (l k) → ℂ) (hG : ∀ k, Measurable (G k))
    (hc : ∀ k U, ‖G k U‖ ≤ c)
    (hdep : ∀ k, ∀ U V : Configuration g (l k), (∀ e ∈ X k, U e = V e) → G k U = G k V)
    (hmean : ∀ k, ∫ U : Configuration g (l k), G k U ∂wilsonLaw g (l k) β haar = 0)
    (cor : ℕ → ℂ)
    (hcor : ∀ t, Tendsto (fun k => timeCorrelator β haar (G k) t) atTop (𝓝 (cor t)))
    {m : ℕ} (n : Fin m → ℕ) (x : Fin m → ℂ) :
    (∑ i : Fin m, ∑ j : Fin m, x i * conj (x j) * cor (n i + n j + 2)).re
      ≤ (63 * (Real.exp (4 * |β|) - 1)) ^ 2
        * (∑ i : Fin m, ∑ j : Fin m, x i * conj (x j) * cor (n i + n j)).re := by
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc 0 fun _ => 1)
  have hn : ∀ i : Fin m, n i ≤ ∑ i : Fin m, n i := fun i =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  -- from some index on, every shift fits
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp (hL.eventually_ge_atTop (a + (∑ i : Fin m, n i) + 1))
  have hfit : ∀ k (i : Fin m), a + n i < (l (k + k₀)).val := fun k i => by
    have h1 := hk₀ (k + k₀) (by omega)
    have h2 := hl (k + k₀)
    have h3 := hn i
    omega
  have hlimC : ∀ t, Tendsto (fun k => (timeCorrelator β haar
      (fun U : Configuration g (l (k + k₀)) => ∑ i : Fin m, x i * G (k + k₀) (shiftTime (n i) U)) t).re)
      atTop (𝓝 ((∑ i : Fin m, ∑ j : Fin m, x i * conj (x j) * cor (n i + n j + t)).re)) := by
    intro t
    have h1 : ∀ k, timeCorrelator β haar
        (fun U : Configuration g (l (k + k₀)) => ∑ i : Fin m, x i * G (k + k₀) (shiftTime (n i) U)) t
          = ∑ i : Fin m, ∑ j : Fin m, x i * conj (x j)
              * timeCorrelator β haar (G (k + k₀)) (n i + n j + t) :=
      fun k => timeCorrelator_comb β haar (G (k + k₀)) (hG _) c (hc _) n x t
    simp_rw [h1]
    refine (Complex.continuous_re.tendsto _).comp ?_
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact ((hcor (n i + n j + t)).comp (tendsto_add_atTop_nat k₀)).const_mul _
  have key := gap_in_limit (fun k => l (k + k₀)) (fun k => L (k + k₀)) (fun k => hl (k + k₀))
    (hL.comp (tendsto_add_atTop_nat k₀)) haar β hβ (a + ∑ i : Fin m, n i) (m * M)
    (∑ i : Fin m, ‖x i‖ * c)
    (fun k => Finset.univ.biUnion fun i : Fin m =>
      (X (k + k₀)).image fun e => (e.1 + n i • timeStep (l (k + k₀)), e.2))
    (fun k => by
      refine Finset.card_biUnion_le.trans ?_
      refine (Finset.sum_le_sum fun i _ => Finset.card_image_le.trans (hXcard (k + k₀))).trans ?_
      simp)
    (fun k e he => by
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp he
      obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp hi
      exact inSlab_mono (Nat.add_le_add_left (hn i) a)
        (inSlab_shift (hXslab (k + k₀) e₀ he₀) (n i) (hfit k i)))
    (fun k (U : Configuration g (l (k + k₀))) => ∑ i : Fin m, x i * G (k + k₀) (shiftTime (n i) U))
    (fun k => Finset.measurable_sum _ fun i _ =>
      measurable_const.mul ((hG (k + k₀)).comp (measurable_shiftTime _)))
    (fun k U => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hc _ _) (norm_nonneg _)))
    (fun k U V h => Finset.sum_congr rfl fun i _ => by
      rw [hdep (k + k₀) (shiftTime (n i) U) (shiftTime (n i) V) fun e he =>
        h (e.1 + n i • timeStep (l (k + k₀)), e.2)
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨e, he, rfl⟩⟩)])
    (fun k => by
      haveI := isProbabilityMeasure_wilsonLaw (l := l (k + k₀)) β haar
      have hint : ∀ i : Fin m, Integrable
          (fun U : Configuration g (l (k + k₀)) => x i * G (k + k₀) (shiftTime (n i) U))
          (wilsonLaw g (l (k + k₀)) β haar) := fun i =>
        Integrable.of_bound
          (measurable_const.mul ((hG (k + k₀)).comp (measurable_shiftTime _))).aestronglyMeasurable
          (‖x i‖ * c) (ae_of_all _ fun U => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hc _ _) (norm_nonneg _))
      rw [integral_finsetSum _ fun i _ => hint i]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_const_mul]
      have hshift : ∫ U : Configuration g (l (k + k₀)), G (k + k₀) (shiftTime (n i) U)
          ∂wilsonLaw g (l (k + k₀)) β haar = 0 := by
        rw [← hmean (k + k₀)]
        exact integral_wilsonLaw_shiftConfig β haar (n i • timeStep (l (k + k₀))) (G (k + k₀))
          (hG (k + k₀))
      rw [hshift, mul_zero])
    _ _ (hlimC 0) (hlimC 2)
  exact key

end YangMills
