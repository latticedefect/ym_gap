import Mathlib

/-!
# The Hankel criterion for a gap (2026-10-29)

Tom: "Lean first" (the Yang–Mills twin of `re_eq_half_of_eigen_of_ge_quarter`). In lattice Yang–Mills, reflection
positivity (Osterwalder–Seiler) makes the transfer matrix `T` self-adjoint, so for a vacuum-orthogonal vector `v`
(an observable applied to the vacuum) the connected correlator is `C(n) = ⟪v, Tⁿ v⟫ = Σₖ wₖ μₖⁿ` with weights
`wₖ = ⟪bₖ, v⟫² ≥ 0`. A gap `Δ` in the channel of `v` means `μₖ ≤ e^{-aΔ}` for every eigenvalue that `v` sees.
With `r = e^{aΔ}`, that is `μₖ·r ≤ 1`, and it is equivalent to positivity of one Hankel form, for every window:

  `0 ≤ Σᵢ Σⱼ xᵢ xⱼ (r^{i+j} C(i+j) − r^{i+j+1} C(i+j+1))` for all `N` and `x : Fin N → ℝ`.

Each eigenvalue above `1/r` that `v` sees gives one negative direction (the interpolating polynomial), as an
off-line zero pair does in the rectangle form of the explicit formula.

## What is proved here (standard axioms only)

* `hankelDiff_eq`: the form is `Σₖ wₖ (1 − sₖ) (Σᵢ xᵢ sₖⁱ)²`.
* `gap_iff_hankelDiff_nonneg`: for weights `w ≥ 0` and nodes `s`, `(∀ k, 0 < wₖ → sₖ ≤ 1)` iff the form is
  nonnegative for every `N` and `x`. No positivity or distinctness of the nodes is assumed; repeated nodes are
  handled by Lagrange interpolation on the set of distinct values.
* `inner_pow_eigen_sum`: `⟪v, Tⁿ v⟫ = Σₖ ⟪bₖ, v⟫² μₖⁿ` for a symmetric `T` on a finite-dimensional real inner
  product space, in its eigenvector basis.
* `gap_iff_hankel`: the operator form. Every eigenvalue `μₖ` whose eigenvector `v` meets satisfies `μₖ·r ≤ 1` iff the
  shifted Hankel form of `n ↦ ⟪v, Tⁿ v⟫` is nonnegative for every window.

## What is not here

Finite dimension only. The Yang–Mills gap needs this for every local observable, uniformly in the volume and in
the lattice spacing, with `Δ` fixed in physical units; that uniformity is the open problem, not this lemma.
-/

open Finset

namespace BrandtBridge.HankelGap

/-- The shifted Hankel difference form of the moment sequence `n ↦ Σₖ wₖ sₖⁿ`, on a window of length `N`. -/
noncomputable def hankelDiff {m : ℕ} (s w : Fin m → ℝ) (N : ℕ) (x : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, x i * x j * ∑ k : Fin m, w k * (s k ^ ((i : ℕ) + j) - s k ^ ((i : ℕ) + j + 1))

/-- **The form diagonalises over the nodes.** -/
theorem hankelDiff_eq {m N : ℕ} (s w : Fin m → ℝ) (x : Fin N → ℝ) :
    hankelDiff s w N x = ∑ k : Fin m, w k * (1 - s k) * (∑ i : Fin N, x i * s k ^ (i : ℕ)) ^ 2 := by
  have key : ∀ k : Fin m, w k * (1 - s k) * (∑ i : Fin N, x i * s k ^ (i : ℕ)) ^ 2
      = ∑ i : Fin N, ∑ j : Fin N,
          x i * x j * (w k * (s k ^ ((i : ℕ) + j) - s k ^ ((i : ℕ) + j + 1))) := by
    intro k
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  unfold hankelDiff
  simp_rw [key, Finset.mul_sum]
  exact (Finset.sum_congr rfl (fun i _ => Finset.sum_comm)).trans Finset.sum_comm

/-- **The criterion.** For nonnegative weights, every node that carries weight is at most one iff the shifted
Hankel form is nonnegative on every window. -/
theorem gap_iff_hankelDiff_nonneg {m : ℕ} (s w : Fin m → ℝ) (hw : ∀ k, 0 ≤ w k) :
    (∀ k, 0 < w k → s k ≤ 1) ↔ ∀ (N : ℕ) (x : Fin N → ℝ), 0 ≤ hankelDiff s w N x := by
  constructor
  · intro h N x
    rw [hankelDiff_eq]
    refine Finset.sum_nonneg (fun k _ => ?_)
    rcases (hw k).lt_or_eq with hpos | hzero
    · have h1 : 0 ≤ 1 - s k := by linarith [h k hpos]
      have h2 := (hw k)
      positivity
    · rw [← hzero]; simp
  · intro h k hk
    by_contra hcon
    push Not at hcon
    -- Lagrange interpolation on the distinct node values: 1 at `s k`, 0 at the others.
    set S : Finset ℝ := Finset.univ.image s with hS
    set val : ℝ → ℝ := fun y => if y = s k then 1 else 0 with hval
    set p : Polynomial ℝ := Lagrange.interpolate S id val with hp
    have hinj : Set.InjOn id (S : Set ℝ) := Set.injOn_id _
    have hnode : ∀ j, p.eval (s j) = if s j = s k then 1 else 0 := by
      intro j
      have hmem : s j ∈ S := Finset.mem_image_of_mem s (Finset.mem_univ j)
      have := Lagrange.eval_interpolate_at_node (s := S) (v := id) val hinj hmem
      simpa [hp, hval] using this
    have hp0 : p ≠ 0 := by
      intro h0
      have := hnode k
      rw [h0] at this
      simp at this
    have hdeg : p.natDegree < S.card := by
      rw [Polynomial.natDegree_lt_iff_degree_lt hp0]
      exact Lagrange.degree_interpolate_lt (s := S) (v := id) val hinj
    set N := S.card
    let x : Fin N → ℝ := fun i => p.coeff i
    have hsum : ∀ j, ∑ i : Fin N, x i * s j ^ (i : ℕ) = p.eval (s j) := by
      intro j
      rw [Polynomial.eval_eq_sum_range' hdeg]
      exact Fin.sum_univ_eq_sum_range (fun i => p.coeff i * s j ^ i) N
    have hform := h N x
    rw [hankelDiff_eq] at hform
    simp_rw [hsum, hnode] at hform
    -- every term is ≤ 0 and the `k` term is < 0
    set g : Fin m → ℝ := fun j => w j * (1 - s j) * (if s j = s k then (1 : ℝ) else 0) ^ 2 with hg
    have hle : ∀ j, g j ≤ 0 := by
      intro j
      by_cases hj : s j = s k
      · have h1 : (1 : ℝ) - s j ≤ 0 := by rw [hj]; linarith
        have h2 : g j = w j * (1 - s j) := by simp [hg, hj]
        rw [h2]; exact mul_nonpos_of_nonneg_of_nonpos (hw j) h1
      · simp [hg, hj]
    have hk' : g k < 0 := by
      have h2 : g k = w k * (1 - s k) := by simp [hg]
      rw [h2]; exact mul_neg_of_pos_of_neg hk (by linarith)
    have hsplit : ∑ j, g j = g k + ∑ j ∈ Finset.univ.erase k, g j :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
    have hrest : ∑ j ∈ Finset.univ.erase k, g j ≤ 0 := Finset.sum_nonpos (fun j _ => hle j)
    have : ∑ j, g j < 0 := by linarith
    exact absurd hform (not_le.mpr this)

section Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open scoped InnerProductSpace

/-- Powers of a symmetric map act on its eigenvector basis by powers of the eigenvalues. -/
theorem pow_apply_eigenvectorBasis {n : ℕ} (hn : Module.finrank ℝ E = n) {T : E →ₗ[ℝ] E}
    (hT : T.IsSymmetric) (k : Fin n) (m : ℕ) :
    (T ^ m) (hT.eigenvectorBasis hn k) = (hT.eigenvalues hn k) ^ m • hT.eigenvectorBasis hn k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, hT.apply_eigenvectorBasis, smul_smul]
    congr 1

/-- **Spectral form of the correlator.** `⟪v, Tᵐ v⟫ = Σₖ ⟪bₖ, v⟫² μₖᵐ`. -/
theorem inner_pow_eigen_sum {n : ℕ} (hn : Module.finrank ℝ E = n) {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    (v : E) (m : ℕ) :
    ⟪v, (T ^ m) v⟫_ℝ = ∑ k, ⟪hT.eigenvectorBasis hn k, v⟫_ℝ ^ 2 * (hT.eigenvalues hn k) ^ m := by
  set b := hT.eigenvectorBasis hn with hb
  have hTv : (T ^ m) v = ∑ k, (⟪b k, v⟫_ℝ * (hT.eigenvalues hn k) ^ m) • b k := by
    conv_lhs => rw [← b.sum_repr' v]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_smul, hb, pow_apply_eigenvectorBasis hn hT, smul_smul, mul_comm]
  rw [hTv, inner_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [real_inner_smul_right, real_inner_comm]
  ring

/-- **The criterion for an operator.** For a symmetric `T` on a finite-dimensional real inner product space and
any `v`, every eigenvalue `μₖ` whose eigenvector `v` meets satisfies `μₖ·r ≤ 1` iff the shifted Hankel form of the
correlator `n ↦ ⟪v, Tⁿ v⟫` is nonnegative on every window. With `μₖ = e^{-aEₖ}` and `r = e^{aΔ}`: every state that
`v` reaches has `Eₖ ≥ Δ`. -/
theorem gap_iff_hankel {n : ℕ} (hn : Module.finrank ℝ E = n) {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    (v : E) (r : ℝ) :
    (∀ k, ⟪hT.eigenvectorBasis hn k, v⟫_ℝ ≠ 0 → hT.eigenvalues hn k * r ≤ 1) ↔
    ∀ (N : ℕ) (x : Fin N → ℝ), 0 ≤ ∑ i : Fin N, ∑ j : Fin N, x i * x j *
      (r ^ ((i : ℕ) + j) * ⟪v, (T ^ ((i : ℕ) + j)) v⟫_ℝ
        - r ^ ((i : ℕ) + j + 1) * ⟪v, (T ^ ((i : ℕ) + j + 1)) v⟫_ℝ) := by
  set s : Fin n → ℝ := fun k => hT.eigenvalues hn k * r with hs
  set w : Fin n → ℝ := fun k => ⟪hT.eigenvectorBasis hn k, v⟫_ℝ ^ 2 with hw'
  have hw : ∀ k, 0 ≤ w k := fun k => sq_nonneg _
  have hform : ∀ (N : ℕ) (x : Fin N → ℝ), (∑ i : Fin N, ∑ j : Fin N, x i * x j *
      (r ^ ((i : ℕ) + j) * ⟪v, (T ^ ((i : ℕ) + j)) v⟫_ℝ
        - r ^ ((i : ℕ) + j + 1) * ⟪v, (T ^ ((i : ℕ) + j + 1)) v⟫_ℝ)) = hankelDiff s w N x := by
    intro N x
    unfold hankelDiff
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    congr 1
    rw [inner_pow_eigen_sum hn hT, inner_pow_eigen_sum hn hT, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [hs, hw', mul_pow]
    ring
  simp_rw [hform]
  rw [← gap_iff_hankelDiff_nonneg s w hw]
  refine forall_congr' (fun k => ?_)
  simp only [hs, hw']
  constructor
  · intro h hpos
    refine h (fun h0 => ?_)
    rw [h0] at hpos
    simp at hpos
  · intro h hne
    exact h (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne)))

end Operator

end BrandtBridge.HankelGap
