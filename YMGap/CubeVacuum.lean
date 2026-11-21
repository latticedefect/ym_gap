import YMGap.CubeTransfer

/-!
# The vacuum lies in the block of the fixed states: Perron–Frobenius for the cube-adapted form (2026-11-20)

## Where this comes from

Step S4 of `CubeSkeleton`. `CubeTransfer.CubeQuad.labelled_iff` reads the labelled states as the block of the fixed
states when that block attains the largest eigenvalue. For a matrix with real nonnegative entries, invariant under a
group permuting its indices, this is Perron–Frobenius: the entrywise modulus of a top eigenvector is a top eigenvector,
and its average over the group is a nonzero fixed one.

## The argument

`μ` the largest eigenvalue of the two blocks (the top of `blockSpec`).
* `sub_psd_of_le`: `M·1 − A` is positive semidefinite when `M` bounds the eigenvalues of a Hermitian `A` (the
  spectral theorem). So `μ·1 − H = Σ_b Pb (μ·1 − H Pb) Pb` is positive semidefinite (`mu_sub_psd`).
* `u` the top eigenvector (`P_b u = u`, `H u = μ u`), `w = |u|` entrywise. With real nonnegative entries
  `w* H w ≥ |u* H u| = μ ‖u‖²`, so `w*(μ·1 − H)w ≤ 0`, so `(μ·1 − H) w = 0`: `H w = μ w` (`top_abs_eigen`).
* `v = P w`: the entries of `v` add up to those of `w` (`sum_avg_mulVec`), so `v ≠ 0`; `H P v = μ v`, so
  `v* (M·1 − H P) v ≥ 0` with `M` the largest eigenvalue of the `P`-block gives `μ ≤ M`.

## What is here

**`vacuum_fixed`**: the hypothesis of `labelled_iff`, from real nonnegative invariant entries and `P = avgMat`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.CubeSkeleton

open Matrix YangMills.CubeTransfer YangMills.TransferTrace
open scoped ComplexOrder

section spectral

variable {d : ℕ}

/-- **`M·1 − A` is positive semidefinite** when `M` bounds every eigenvalue of the Hermitian `A`. -/
lemma sub_psd_of_le {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) {M : ℝ} (hM : ∀ i, hA.eigenvalues i ≤ M) :
    ((M : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A).PosSemidef := by
  set U : Matrix (Fin d) (Fin d) ℂ := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) with hU
  have hspec : A = U * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U := by
    have := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hD : diagonal (fun i => ((M - hA.eigenvalues i : ℝ) : ℂ))
      = (M : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have e : (M : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A
      = U * diagonal (fun i => ((M - hA.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    rw [← Matrix.star_eq_conjTranspose, hD, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hUU', ← hspec]
  rw [e]
  refine (PosSemidef.diagonal fun i => ?_).mul_mul_conjTranspose_same U
  exact Complex.zero_le_real.mpr (sub_nonneg.mpr (hM i))

/-- A complex number that is `≥ 0` with real part `≤ 0` is `0`. -/
lemma eq_zero_of_nonneg_re_nonpos {z : ℂ} (h0 : 0 ≤ z) (h1 : z.re ≤ 0) : z = 0 := by
  obtain ⟨hr, hi⟩ := Complex.nonneg_iff.mp h0
  exact Complex.ext (le_antisymm h1 hr) hi.symm

end spectral

section group

variable {d : ℕ} {Γ : Type*} [Group Γ] [Fintype Γ] [MulAction Γ (Fin d)]

omit [Fintype Γ] in
lemma moveMat_mulVec_apply (g : Γ) (w : Fin d → ℂ) (i : Fin d) :
    ((moveMat g : Matrix (Fin d) (Fin d) ℂ) *ᵥ w) i = w (g⁻¹ • i) := by
  simp only [moveMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (g⁻¹ • i)]
  · rw [smul_inv_smul, if_pos rfl, one_mul]
  · intro b _ hb
    have : g • b ≠ i := fun h => hb (by rw [← h, inv_smul_smul])
    rw [if_neg this, zero_mul]
  · simp

/-- **The average keeps the sum of the entries.** -/
lemma sum_avg_mulVec (w : Fin d → ℂ) : ∑ i, ((avgMat (Γ := Γ)) *ᵥ w) i = ∑ i, w i := by
  unfold avgMat
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [moveMat_mulVec_apply]
  have h : ∀ g : Γ, ∑ i, w (g⁻¹ • i) = ∑ i, w i := fun g =>
    Equiv.sum_comp (MulAction.toPerm g⁻¹) w
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

end group

section vacuum

variable {G : YM.Gauge} {β : ℝ} {n : YM.Lattice.Side} {k : ℕ} {P0 P1 P2 : ℝ}
  (Q : CubeQuad G β n k P0 P1 P2) (j : ℕ)

/-- `μ·1 − H` is positive semidefinite, `μ` the top of the block spectrum. -/
lemma mu_sub_psd :
    (((Q.lamB j (Q.topB j) : ℝ) : ℂ) • (1 : Matrix (Fin (Q.d j)) (Fin (Q.d j)) ℂ) - Q.H j).PosSemidef := by
  set μ := Q.lamB j (Q.topB j)
  have hb : ∀ b, ((Q.proj j).blk b)ᴴ * ((μ : ℂ) • 1 - Q.Hb j b) * (Q.proj j).blk b
      = (μ : ℂ) • (Q.proj j).blk b - Q.H j * (Q.proj j).blk b := by
    intro b
    rw [← Matrix.star_eq_conjTranspose, (Q.proj j).blk_self_adj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, (Q.proj j).blk_idem]
    unfold CubeQuad.Hb
    rw [← Matrix.mul_assoc, (Q.proj j).blk_comm_H, Matrix.mul_assoc, (Q.proj j).blk_idem, Matrix.mul_assoc,
      (Q.proj j).blk_idem]
  have hpsd : ∀ b, ((μ : ℂ) • (Q.proj j).blk b - Q.H j * (Q.proj j).blk b).PosSemidef := by
    intro b
    rw [← hb]
    refine PosSemidef.conjTranspose_mul_mul_same ?_ _
    exact sub_psd_of_le (Q.psdb j b).1 fun i => Q.le_topB j (b, i)
  have e : (μ : ℂ) • (1 : Matrix (Fin (Q.d j)) (Fin (Q.d j)) ℂ) - Q.H j
      = ((μ : ℂ) • (Q.proj j).blk true - Q.H j * (Q.proj j).blk true)
        + ((μ : ℂ) • (Q.proj j).blk false - Q.H j * (Q.proj j).blk false) := by
    simp only [Proj.blk, if_true, Bool.false_eq_true, if_false]
    rw [Matrix.mul_sub, Matrix.mul_one, smul_sub]
    abel
  rw [e]
  exact (hpsd true).add (hpsd false)

/-- The top eigenvector is fixed by its block and is an eigenvector of `H`. -/
lemma top_eigen :
    let u := ⇑((Q.psdb j (Q.topB j).1).1.eigenvectorBasis (Q.topB j).2)
    Q.H j *ᵥ u = (Q.lamB j (Q.topB j) : ℂ) • u := by
  intro u
  set b := (Q.topB j).1
  have he : Q.Hb j b *ᵥ u = (Q.psdb j b).1.eigenvalues (Q.topB j).2 • u :=
    (Q.psdb j b).1.mulVec_eigenvectorBasis _
  have hμ : (Q.psdb j b).1.eigenvalues (Q.topB j).2 = Q.lamB j (Q.topB j) := rfl
  have hne : Q.lamB j (Q.topB j) ≠ 0 := (Q.topB_pos j).ne'
  have hP : (Q.proj j).blk b *ᵥ (Q.Hb j b *ᵥ u) = Q.Hb j b *ᵥ u := by
    rw [Matrix.mulVec_mulVec]
    unfold CubeQuad.Hb
    rw [(Q.proj j).blk_mul_block]
  rw [he, Matrix.mulVec_smul] at hP
  have hfix : (Q.proj j).blk b *ᵥ u = u := smul_right_injective _ (by rwa [hμ]) hP
  have hHu : Q.H j *ᵥ u = Q.Hb j b *ᵥ u := by
    unfold CubeQuad.Hb
    rw [← Matrix.mulVec_mulVec, hfix]
  rw [hHu, he, hμ, Complex.coe_smul]

/-- **Perron–Frobenius for the block spectrum**: with real nonnegative entries, the entrywise modulus of the top
eigenvector is an eigenvector of `H` with the top eigenvalue, and it is nonzero. -/
lemma top_abs_eigen (hpos : ∀ i i', 0 ≤ (Q.H j i i').re ∧ (Q.H j i i').im = 0) :
    let u := ⇑((Q.psdb j (Q.topB j).1).1.eigenvectorBasis (Q.topB j).2)
    let w : Fin (Q.d j) → ℂ := fun i => ((‖u i‖ : ℝ) : ℂ)
    Q.H j *ᵥ w = (Q.lamB j (Q.topB j) : ℂ) • w := by
  intro u w
  set μ := Q.lamB j (Q.topB j)
  have hu := top_eigen Q j
  have hreal : ∀ i i', Q.H j i i' = (((Q.H j i i').re : ℝ) : ℂ) := fun i i' =>
    Complex.ext rfl (by simp [(hpos i i').2])
  -- the quadratic form of `H` at `w` is at least `μ ‖u‖²`
  have hsu : star u ⬝ᵥ u = ((∑ i, ‖u i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, RCLike.star_def, Complex.mul_conj']
  have hsw : star w ⬝ᵥ w = ((∑ i, ‖u i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, w]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.star_def, Complex.conj_ofReal, sq]
  have hqu : star u ⬝ᵥ (Q.H j *ᵥ u) = (μ : ℂ) * ((∑ i, ‖u i‖ ^ 2 : ℝ) : ℂ) := by
    rw [hu, dotProduct_smul, hsu, smul_eq_mul]
  have hqw_re : ‖star u ⬝ᵥ (Q.H j *ᵥ u)‖ ≤ (star w ⬝ᵥ (Q.H j *ᵥ w)).re := by
    have e1 : star u ⬝ᵥ (Q.H j *ᵥ u) = ∑ i, ∑ i', star (u i) * Q.H j i i' * u i' := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
    have e2 : (star w ⬝ᵥ (Q.H j *ᵥ w)).re = ∑ i, ∑ i', ‖u i‖ * (Q.H j i i').re * ‖u i'‖ := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum, w]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
      rw [RCLike.star_def, Complex.conj_ofReal, hreal i i']
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [e1, e2]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i' _ => le_of_eq ?_))
    rw [norm_mul, norm_mul, norm_star, hreal i i', Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hpos i i').1, Complex.ofReal_re]
  -- so the form of `μ·1 − H` at `w` has real part `≤ 0`
  have hq0 : star w ⬝ᵥ ((((μ : ℝ) : ℂ) • (1 : Matrix (Fin (Q.d j)) (Fin (Q.d j)) ℂ) - Q.H j) *ᵥ w) = 0 := by
    refine eq_zero_of_nonneg_re_nonpos ((mu_sub_psd Q j).dotProduct_mulVec_nonneg w) ?_
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      hsw, smul_eq_mul]
    have h1 : (((μ : ℝ) : ℂ) * ((∑ i, ‖u i‖ ^ 2 : ℝ) : ℂ)).re = ‖star u ⬝ᵥ (Q.H j *ᵥ u)‖ := by
      rw [hqu, ← Complex.ofReal_mul, Complex.norm_real, Complex.ofReal_re, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Q.topB_pos j).le (Finset.sum_nonneg fun i _ => sq_nonneg _))]
    rw [h1]
    linarith
  have hk := ((mu_sub_psd Q j).dotProduct_mulVec_zero_iff w).mp hq0
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hk
  exact hk.symm

/-- **S4: the vacuum lies in the block of the fixed states.** For a matrix with real nonnegative entries, invariant
under a group acting on the indices, with the projection the average of the group, the `P`-block attains the largest
eigenvalue. -/
theorem vacuum_fixed (Γ : Type) [Group Γ] [Fintype Γ] [act : MulAction Γ (Fin (Q.d j))]
    (hP : (Q.proj j).P = avgMat (Γ := Γ)) (_hH : ∀ (g : Γ) i i', Q.H j (g • i) (g • i') = Q.H j i i')
    (hpos : ∀ i i', 0 ≤ (Q.H j i i').re ∧ (Q.H j i i').im = 0) :
    ∃ a : Fin (Q.d j), ∀ x, Q.lamB j x ≤ Q.lamB j (true, a) := by
  set μ := Q.lamB j (Q.topB j)
  set u := ⇑((Q.psdb j (Q.topB j).1).1.eigenvectorBasis (Q.topB j).2)
  set w : Fin (Q.d j) → ℂ := fun i => ((‖u i‖ : ℝ) : ℂ)
  have hw : Q.H j *ᵥ w = (μ : ℂ) • w := top_abs_eigen Q j hpos
  set v := (Q.proj j).P *ᵥ w
  -- `v ≠ 0`: its entries add up to those of `w`
  have hu0 : u ≠ 0 := by
    intro h0
    have hn := ((Q.psdb j (Q.topB j).1).1.eigenvectorBasis).orthonormal.1 (Q.topB j).2
    have : (Q.psdb j (Q.topB j).1).1.eigenvectorBasis (Q.topB j).2 = 0 := by
      apply PiLp.ext; intro i; exact congrFun h0 i
    rw [this, norm_zero] at hn
    exact zero_ne_one hn
  have hsum : ∑ i, v i = ∑ i, w i := by
    simp only [v]; rw [hP]; exact sum_avg_mulVec w
  have hw_pos : 0 < ∑ i, ‖u i‖ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu0
    exact lt_of_lt_of_le (norm_pos_iff.mpr hi)
      (Finset.single_le_sum (f := fun i => ‖u i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  have hv0 : v ≠ 0 := by
    intro h0
    have : ∑ i, w i = 0 := by rw [← hsum, h0]; simp
    have h2 : ∑ i, w i = ((∑ i, ‖u i‖ : ℝ) : ℂ) := by simp [w]
    rw [h2, Complex.ofReal_eq_zero] at this
    linarith
  -- `H P v = μ v`
  have hPv : (Q.proj j).P *ᵥ v = v := by
    simp only [v]; rw [Matrix.mulVec_mulVec, (Q.proj j).idem]
  have hHPv : (Q.H j * (Q.proj j).P) *ᵥ v = (μ : ℂ) • v := by
    rw [← Matrix.mulVec_mulVec, hPv]
    simp only [v]
    rw [Matrix.mulVec_mulVec, ← (Q.proj j).comm_H, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul]
  -- the largest eigenvalue `M` of the `P`-block is at least `μ`
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (fun a => Q.lamB j (true, a))
    (by obtain ⟨i, -⟩ := univ_nonempty_of_trace (Q.trpos j); exact ⟨i, Finset.mem_univ _⟩)
  set M := Q.lamB j (true, a)
  have hMpsd : (((M : ℝ) : ℂ) • (1 : Matrix (Fin (Q.d j)) (Fin (Q.d j)) ℂ) - Q.Hb j true).PosSemidef :=
    sub_psd_of_le (Q.psdb j true).1 fun i => ha i (Finset.mem_univ i)
  have hHb : Q.Hb j true = Q.H j * (Q.proj j).P := by
    unfold CubeQuad.Hb Proj.blk; rw [if_pos rfl]
  have hq := hMpsd.dotProduct_mulVec_nonneg v
  rw [hHb, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hHPv, ← sub_smul, dotProduct_smul,
    smul_eq_mul] at hq
  have hvv : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, RCLike.star_def, Complex.mul_conj']
  have hvpos : 0 < ∑ i, ‖v i‖ ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
      (Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  rw [hvv, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.zero_le_real] at hq
  have hμM : μ ≤ M := by
    by_contra hlt
    push Not at hlt
    have : (M - μ) * ∑ i, ‖v i‖ ^ 2 < 0 := mul_neg_of_neg_of_pos (by linarith) hvpos
    linarith
  exact ⟨a, fun x => (Q.le_topB j x).trans hμM⟩

end vacuum

end YangMills.CubeSkeleton
