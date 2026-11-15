import Mathlib

/-!
# A Hilbert space and a self-adjoint operator from a moment sequence (2026-11-14)

The Hankel conditions of `ChannelGap.lean`, for a real sequence `c`, say two things about the linear functional `L`
on polynomials with `L(Xⁿ) = c n`:

* positivity, `L(p²) ≥ 0`, which is `Σ pᵢ pⱼ c(i + j) ≥ 0`;
* the gap, `L((X p)²) ≤ λ² L(p²)`, which is `Σ pᵢ pⱼ c(i + j + 2) ≤ λ² Σ pᵢ pⱼ c(i + j)`.

From them this file builds a real Hilbert space `H`, a vector `v` and a bounded operator `T` with

  `T` self-adjoint,   `‖T‖ ≤ λ`,   `⟪Tᵐ v, Tⁿ v⟫ = c(m + n)`.

The space is the completion of the polynomials for the semi-inner product `⟪p, q⟫ = L(p q)`; `T` is multiplication
by `X`; `v` is the constant polynomial `1`. This is the converse direction of the thesis's Hankel criterion without
the restriction to finite dimension: the Hankel condition produces the operator and bounds its norm.

## What is here

* `momentFunctional c`, `momentFunctional_monomial`, `momentFunctional_mul`, `momentFunctional_X_mul_mul`.
* `exists_moment_operator`: the Hilbert space, the vector and the operator.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open Polynomial
open scoped InnerProductSpace

/-- The linear functional on real polynomials with `L(Xⁿ) = c n`. -/
def momentFunctional (c : ℕ → ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  Polynomial.lsum fun n => LinearMap.mulLeft ℝ (c n)

lemma momentFunctional_monomial (c : ℕ → ℝ) (n : ℕ) (a : ℝ) :
    momentFunctional c (monomial n a) = c n * a := by
  show (monomial n a).sum (fun k b => c k * b) = c n * a
  exact Polynomial.sum_monomial_index a _ (by simp)

/-- `L(p q) = Σᵢ Σⱼ pᵢ qⱼ c(i + j)`. -/
lemma momentFunctional_mul (c : ℕ → ℝ) (p q : ℝ[X]) :
    momentFunctional c (p * q)
      = ∑ i ∈ Finset.range (p.natDegree + 1), ∑ j ∈ Finset.range (q.natDegree + 1),
          p.coeff i * q.coeff j * c (i + j) := by
  conv_lhs => rw [p.as_sum_range, q.as_sum_range, Finset.sum_mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [monomial_mul_monomial, momentFunctional_monomial]
  ring

/-- `L((X p)(X q)) = Σᵢ Σⱼ pᵢ qⱼ c(i + j + 2)`. -/
lemma momentFunctional_X_mul_mul (c : ℕ → ℝ) (p q : ℝ[X]) :
    momentFunctional c (X * p * (X * q))
      = ∑ i ∈ Finset.range (p.natDegree + 1), ∑ j ∈ Finset.range (q.natDegree + 1),
          p.coeff i * q.coeff j * c (i + j + 2) := by
  conv_lhs => rw [p.as_sum_range, q.as_sum_range, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul_sum,
    map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [X_mul_monomial, X_mul_monomial, monomial_mul_monomial, momentFunctional_monomial]
  have e : i + 1 + (j + 1) = i + j + 2 := by omega
  rw [e]
  ring

/-- **A Hilbert space and a self-adjoint operator from a moment sequence.** If `L(p²) ≥ 0` and
`L((X p)²) ≤ λ² L(p²)` for every real polynomial `p`, where `L(Xⁿ) = c n`, there are a real Hilbert space `H`, a
vector `v` and a bounded operator `T` on `H` with `T` self-adjoint, `‖T‖ ≤ λ`, every point of the spectrum of `T` of
absolute value at most `λ`, and `⟪Tᵐ v, Tⁿ v⟫ = c(m + n)`. -/
theorem exists_moment_operator (c : ℕ → ℝ) (lam : ℝ) (hlam : 0 ≤ lam)
    (hP : ∀ p : ℝ[X], 0 ≤ momentFunctional c (p * p))
    (hG : ∀ p : ℝ[X], momentFunctional c (X * p * (X * p)) ≤ lam ^ 2 * momentFunctional c (p * p)) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H) (v : H)
      (T : H →L[ℝ] H),
      IsSelfAdjoint T ∧ ‖T‖ ≤ lam ∧ (∀ s ∈ spectrum ℝ T, |s| ≤ lam) ∧
        ∀ m n : ℕ, ⟪(T ^ m) v, (T ^ n) v⟫_ℝ = c (m + n) := by
  let core : PreInnerProductSpace.Core ℝ ℝ[X] :=
    { inner := fun p q => momentFunctional c (p * q)
      conj_inner_symm := fun p q => by simp [mul_comm]
      re_inner_nonneg := fun p => by simpa using hP p
      add_left := fun p q r => by simp [add_mul]
      smul_left := fun p q r => by simp }
  letI : SeminormedAddCommGroup ℝ[X] :=
    @InnerProductSpace.Core.toSeminormedAddCommGroup ℝ ℝ[X] _ _ _ core
  letI : InnerProductSpace ℝ ℝ[X] := InnerProductSpace.ofCore core
  have hinner : ∀ p q : ℝ[X], ⟪p, q⟫_ℝ = momentFunctional c (p * q) := fun _ _ => rfl
  -- multiplication by `X` is bounded by `lam`
  have hbound : ∀ p : ℝ[X], ‖(LinearMap.mulLeft ℝ (X : ℝ[X])) p‖ ≤ lam * ‖p‖ := by
    intro p
    have h1 : ‖X * p‖ ^ 2 ≤ (lam * ‖p‖) ^ 2 := by
      rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hinner, hinner]
      exact hG p
    exact (abs_le_of_sq_le_sq' h1 (mul_nonneg hlam (norm_nonneg p))).2
  let T₀ : ℝ[X] →L[ℝ] ℝ[X] := (LinearMap.mulLeft ℝ (X : ℝ[X])).mkContinuous lam hbound
  have hT₀ : ∀ p : ℝ[X], T₀ p = X * p := fun _ => rfl
  let T : UniformSpace.Completion ℝ[X] →L[ℝ] UniformSpace.Completion ℝ[X] := T₀.completion
  have hTcoe : ∀ p : ℝ[X], T (p : UniformSpace.Completion ℝ[X]) = ((X * p : ℝ[X]) : UniformSpace.Completion ℝ[X]) :=
    fun p => by
      show T₀.completion (p : UniformSpace.Completion ℝ[X]) = _
      rw [ContinuousLinearMap.completion_apply_coe, hT₀]
  have hpow : ∀ n : ℕ, (T ^ n) ((1 : ℝ[X]) : UniformSpace.Completion ℝ[X])
      = ((X ^ n : ℝ[X]) : UniformSpace.Completion ℝ[X]) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      show T ((T ^ n) ((1 : ℝ[X]) : UniformSpace.Completion ℝ[X])) = _
      rw [ih, hTcoe, ← pow_succ']
  have hnorm : ‖T‖ ≤ lam := by
    refine ContinuousLinearMap.opNorm_le_bound T hlam fun x => ?_
    refine UniformSpace.Completion.induction_on x
      (isClosed_le (continuous_norm.comp T.continuous) (continuous_const.mul continuous_norm)) fun p => ?_
    rw [hTcoe, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    exact hbound p
  refine ⟨UniformSpace.Completion ℝ[X], inferInstance, inferInstance, inferInstance,
    ((1 : ℝ[X]) : UniformSpace.Completion ℝ[X]), T, ?_, hnorm, ?_, ?_⟩
  · -- self-adjoint
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    refine UniformSpace.Completion.induction_on₂ x y
      (isClosed_eq ((T.continuous.comp continuous_fst).inner continuous_snd)
        (continuous_fst.inner (T.continuous.comp continuous_snd))) fun p q => ?_
    show ⟪T (p : UniformSpace.Completion ℝ[X]), (q : UniformSpace.Completion ℝ[X])⟫_ℝ
      = ⟪(p : UniformSpace.Completion ℝ[X]), T (q : UniformSpace.Completion ℝ[X])⟫_ℝ
    rw [hTcoe, hTcoe, UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe, hinner,
      hinner]
    congr 1
    ring
  · -- the spectrum
    intro s hs
    have h1 := spectrum.norm_le_norm_mul_of_mem hs
    have h2 : ‖(1 : UniformSpace.Completion ℝ[X] →L[ℝ] UniformSpace.Completion ℝ[X])‖ ≤ 1 :=
      ContinuousLinearMap.norm_id_le
    rw [Real.norm_eq_abs] at h1
    calc |s| ≤ ‖T‖ * ‖(1 : UniformSpace.Completion ℝ[X] →L[ℝ] UniformSpace.Completion ℝ[X])‖ := h1
      _ ≤ lam * 1 := mul_le_mul hnorm h2 (ContinuousLinearMap.opNorm_nonneg _) hlam
      _ = lam := mul_one lam
  · -- the moments
    intro m n
    rw [hpow, hpow, UniformSpace.Completion.inner_coe, hinner, ← pow_add, X_pow_eq_monomial,
      momentFunctional_monomial, mul_one]

end YangMills
