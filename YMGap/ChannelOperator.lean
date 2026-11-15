import YMGap.LimitGap
import YMGap.MomentOperator

/-!
# The transfer operator of the limit, in the channel of an observable (2026-11-14)

`limit_has_gap` gives, for an observable `a` of a box, the limiting connected time correlators `cor t` and the Hankel
gap inequality. Together with positivity in the limit (`hankel_psd_in_limit`), `exists_moment_operator` turns them
into an operator: a real Hilbert space `H`, a vector `v` and a self-adjoint `T` with

  `‖T‖ ≤ λ`,   every point of the spectrum of `T` of absolute value at most `λ`,   `⟪Tᵐ v, Tⁿ v⟫ = Re cor(m + n)`.

`H` is the closure of the span of the time translates `Tⁿ (a − ⟨a⟩)` in the reflection inner product of the limit,
`v` is the class of `a − ⟨a⟩`, and `T` is translation by one step in time.

## What is here

* `hankel_psd_in_limit`: the Hankel sums of the limiting correlators are nonnegative.
* `re_hankel_sum`: the real part of a Hankel sum with real coefficients.
* `limit_channel_operator`: **the operator.**

## What is not here

The space is the cyclic space of one observable, not a single space carrying all observables at once. The bound
`‖T‖ ≤ λ` holds in every channel with the same `λ`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory Filter Polynomial
open scoped BigOperators ComplexConjugate Topology InnerProductSpace

/-- **Positivity in the limit.** For lattices of even sides tending to infinity and observables `G k` on them that
are uniformly bounded and read only a fixed time slab, if the time correlators converge, `C(t) → cor t`, then every
Hankel sum `Σᵢ Σⱼ xᵢ conj xⱼ cor(nᵢ + nⱼ)` has nonnegative real part. -/
theorem hankel_psd_in_limit {g : GaugeGroup} (l : ℕ → ℕ+) (L : ℕ → ℕ) (hl : ∀ k, (l k).val = 2 * L k)
    (hL : Tendsto L atTop atTop)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsInvInvariant] (β : ℝ) (a : ℕ) (c : ℝ)
    (G : (k : ℕ) → Configuration g (l k) → ℂ) (hG : ∀ k, Measurable (G k))
    (hc : ∀ k U, ‖G k U‖ ≤ c) (hslab : ∀ k, DependsOnSlab a (G k))
    (cor : ℕ → ℂ)
    (hcor : ∀ t, Tendsto (fun k => timeCorrelator β haar (G k) t) atTop (𝓝 (cor t)))
    {m : ℕ} (n : Fin m → ℕ) (x : Fin m → ℂ) :
    0 ≤ (∑ i : Fin m, ∑ j : Fin m, x i * conj (x j) * cor (n i + n j)).re := by
  have hlim : Tendsto (fun k => (∑ i : Fin m, ∑ j : Fin m,
      x i * conj (x j) * timeCorrelator β haar (G k) (n i + n j)).re) atTop
      (𝓝 ((∑ i : Fin m, ∑ j : Fin m, x i * conj (x j) * cor (n i + n j)).re)) := by
    refine (Complex.continuous_re.tendsto _).comp ?_
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact (hcor (n i + n j)).const_mul _
  refine ge_of_tendsto hlim ?_
  filter_upwards [hL.eventually_ge_atTop (a + ∑ i : Fin m, n i)] with k hk
  have hn : ∀ i : Fin m, a + n i ≤ L k := fun i => by
    have h1 : n i ≤ ∑ i : Fin m, n i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  obtain ⟨r, hr, e⟩ := timeCorrelator_psd (hl k) haar β (G k) (hG k) c (hc k) a (hslab k) n hn x
  rw [e, Complex.ofReal_re]
  exact hr

/-- The real part of a Hankel sum with real coefficients, as a sum over a range. -/
lemma re_hankel_sum (cor : ℕ → ℂ) (N : ℕ) (x : ℕ → ℝ) (s : ℕ) :
    (∑ i : Fin N, ∑ j : Fin N, (x i.val : ℂ) * conj (x j.val : ℂ) * cor (i.val + j.val + s)).re
      = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, x i * x j * (cor (i + j + s)).re := by
  rw [Complex.re_sum, ← Fin.sum_univ_eq_sum_range
    (fun i => ∑ j ∈ Finset.range N, x i * x j * (cor (i + j + s)).re) N]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum, ← Fin.sum_univ_eq_sum_range (fun j => x i.val * x j * (cor (i.val + j + s)).re) N]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.re_ofReal_mul]

/-- **The transfer operator of the limit in the channel of an observable, with its gap.** Let `haar` be a
probability measure invariant under inversion, `λ = 63 (e^{4|β|} − 1) < 1`, and `a` a bounded measurable observable
of the links of a box. Let `cor t` be the limit, along the lattices of even side, of the time correlator of
`a − ⟨a⟩` at separation `t`. There are a real Hilbert space `H`, a vector `v` and a bounded operator `T` on `H` with

  `T` self-adjoint,   `‖T‖ ≤ λ`,   `|s| ≤ λ` for every `s` in the spectrum of `T`,   `⟪Tᵐ v, Tⁿ v⟫ = Re cor(m + n)`. -/
theorem limit_channel_operator {g : GaugeGroup} (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsInvInvariant] (β : ℝ) (hβ : 63 * (Real.exp (4 * |β|) - 1) < 1) (R₀ : ℕ)
    (a : (BoxLink R₀ → g.image) → ℂ) (ha : Measurable a) (c : ℝ) (hc : ∀ V, ‖a V‖ ≤ c) :
    ∃ (cor : ℕ → ℂ) (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (v : H) (T : H →L[ℝ] H),
      (∀ t, Tendsto (fun k : ℕ => timeCorrelator β haar
          (fun U : Configuration g (evenSide k) =>
            placed (evenSide k) R₀ 0 a U - torusMean β haar R₀ a (evenSide k)) t) atTop (𝓝 (cor t))) ∧
      IsSelfAdjoint T ∧ ‖T‖ ≤ 63 * (Real.exp (4 * |β|) - 1) ∧
      (∀ s ∈ spectrum ℝ T, |s| ≤ 63 * (Real.exp (4 * |β|) - 1)) ∧
      ∀ m n : ℕ, ⟪(T ^ m) v, (T ^ n) v⟫_ℝ = (cor (m + n)).re := by
  have hδ : 0 ≤ Real.exp (4 * |β|) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hlam0 : 0 ≤ 63 * (Real.exp (4 * |β|) - 1) := by positivity
  obtain ⟨cor, hconv, hgap⟩ := limit_has_gap haar β hβ R₀ a ha c hc
  -- positivity of the limiting correlators
  have hpsd : ∀ (m : ℕ) (n : Fin m → ℕ) (x : Fin m → ℂ),
      0 ≤ (∑ i : Fin m, ∑ j : Fin m, x i * conj (x j) * cor (n i + n j)).re := fun m n x =>
    hankel_psd_in_limit (fun k => evenSide k) (fun k => k + 1) (fun k => rfl)
      (tendsto_add_atTop_nat 1) haar β R₀ (c + c)
      (fun k (U : Configuration g (evenSide k)) =>
        placed (evenSide k) R₀ 0 a U - torusMean β haar R₀ a (evenSide k))
      (fun k => (measurable_placed (evenSide k) R₀ 0 ha).sub measurable_const)
      (fun k U => (norm_sub_le _ _).trans
        (add_le_add (hc _) (norm_torusMean_le haar β R₀ a c hc (evenSide k))))
      (fun k U V h => by
        show placed (evenSide k) R₀ 0 a U - _ = placed (evenSide k) R₀ 0 a V - _
        have hUV : placed (evenSide k) R₀ 0 a U = placed (evenSide k) R₀ 0 a V := by
          unfold placed
          congr 1
          funext b
          exact h _ (inSlab_obsEmb (evenSide k) R₀ b)
        rw [hUV])
      cor hconv n x
  -- the two conditions on the moment functional
  have hP : ∀ p : ℝ[X], 0 ≤ momentFunctional (fun n => (cor n).re) (p * p) := by
    intro p
    rw [momentFunctional_mul]
    have h := hpsd (p.natDegree + 1) (fun i => i.val) (fun i => (p.coeff i.val : ℂ))
    have e0 : (∑ i : Fin (p.natDegree + 1), ∑ j : Fin (p.natDegree + 1),
        (p.coeff i.val : ℂ) * conj (p.coeff j.val : ℂ) * cor (i.val + j.val)).re
        = ∑ i ∈ Finset.range (p.natDegree + 1), ∑ j ∈ Finset.range (p.natDegree + 1),
            p.coeff i * p.coeff j * (cor (i + j)).re :=
      re_hankel_sum cor (p.natDegree + 1) (fun i => p.coeff i) 0
    rw [e0] at h
    exact h
  have hGp : ∀ p : ℝ[X], momentFunctional (fun n => (cor n).re) (X * p * (X * p))
      ≤ (63 * (Real.exp (4 * |β|) - 1)) ^ 2 * momentFunctional (fun n => (cor n).re) (p * p) := by
    intro p
    rw [momentFunctional_X_mul_mul, momentFunctional_mul]
    have h := hgap (p.natDegree + 1) (fun i => i.val) (fun i => (p.coeff i.val : ℂ))
    have e0 : (∑ i : Fin (p.natDegree + 1), ∑ j : Fin (p.natDegree + 1),
        (p.coeff i.val : ℂ) * conj (p.coeff j.val : ℂ) * cor (i.val + j.val)).re
        = ∑ i ∈ Finset.range (p.natDegree + 1), ∑ j ∈ Finset.range (p.natDegree + 1),
            p.coeff i * p.coeff j * (cor (i + j)).re :=
      re_hankel_sum cor (p.natDegree + 1) (fun i => p.coeff i) 0
    have e2 : (∑ i : Fin (p.natDegree + 1), ∑ j : Fin (p.natDegree + 1),
        (p.coeff i.val : ℂ) * conj (p.coeff j.val : ℂ) * cor (i.val + j.val + 2)).re
        = ∑ i ∈ Finset.range (p.natDegree + 1), ∑ j ∈ Finset.range (p.natDegree + 1),
            p.coeff i * p.coeff j * (cor (i + j + 2)).re :=
      re_hankel_sum cor (p.natDegree + 1) (fun i => p.coeff i) 2
    rw [e0, e2] at h
    exact h
  obtain ⟨H, i1, i2, i3, v, T, hsa, hnorm, hspec, hmom⟩ :=
    exists_moment_operator (fun n => (cor n).re) (63 * (Real.exp (4 * |β|) - 1)) hlam0 hP hGp
  exact ⟨cor, H, i1, i2, i3, v, T, hconv, hsa, hnorm, hspec, hmom⟩

end YangMills
