import Mathlib

/-!
# Schur's lemma for the conjugation action of the unitary group (2026-11-21)

## Where this comes from

`YMGap/LinkAdjoint.lean` (the same day) computes one link shared by two traces under the kinetic weight from a
hypothesis on the gauge group, `AdjointCommutant`: only the maps `X ↦ c X + b (tr X) 1` commute with conjugation by
the group. The record had the corresponding statement for the defining representation
(`UnitaryCommutant.scalar_of_commute_unitary`: a matrix that commutes with every unitary matrix is a scalar) and not
this one. This file proves it for the full unitary group, with no hypothesis.

## What is here

`T` a linear map on the `d × d` complex matrices with `T (U X U⁻¹) = U (T X) U⁻¹` for every unitary `U`
(`Equivariant T`).

* **Diagonal phases** (`diagonal_mem`, `phase_rel`, `ph`): `T` of a matrix unit `E_bc`, `b ≠ c`, is a multiple of
  `E_bc` (`single_offdiag`), and `T E_bb` is diagonal (`single_diag`). So `map_offdiag`: `(T X)_bc = X_bc (T E_bc)_bc`,
  and `map_diag`: `(T X)_kk = Σ_x X_xx (T E_xx)_kk`.
* **One reflection that is not a permutation with phases**: `refl b c = 1 − (2/5) w wᵀ`, `w = e_b − 2 e_c`, which in
  the plane of `b, c` is `[[3/5, 4/5], [4/5, −3/5]]` (`refl_mul_refl`, `star_refl`, `refl_mem`). Its equation at
  `E_bb` gives `alpha_eq` (`(T E_bc)_bc = (T E_bb)_bb − (T E_bb)_cc`), `sym_rel`, `diag_rel`, `col_rel`.
* **`conj_commutant`**: `∃ c b, ∀ X, T X = c X + b (tr X) 1`.

The diagonal matrices and the permutations alone leave three numbers; the reflection removes one.

## What is not here

A group smaller than the unitary group up to scalars. The gauge groups `U(d)` and `SU(d)` are covered through
`LinkAdjoint.adjointCommutant_of_projectively_full`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.ConjCommutant

open Matrix

variable {d : Type*} [Fintype d] [DecidableEq d]

/-! ### Matrix units and conjugates -/

lemma conj_single_apply (M N : Matrix d d ℂ) (a b c e : d) :
    (M * single b c (1 : ℂ) * N) a e = M a b * N c e := by
  simp only [Matrix.mul_apply, Matrix.single_apply]
  have h1 : ∀ x, (∑ y, M a y * if b = y ∧ c = x then (1 : ℂ) else 0) = if c = x then M a b else 0 := by
    intro x
    by_cases hx : c = x
    · subst hx
      simp
    · simp [hx]
  simp only [h1, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

omit [DecidableEq d] in
lemma conj_apply_sum (M X N : Matrix d d ℂ) (a e : d) :
    (M * X * N) a e = ∑ k, ∑ l, X k l * (M a k * N l e) := by
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

lemma map_apply_sum (T : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) (X : Matrix d d ℂ) (a e : d) :
    T X a e = ∑ i, ∑ j, X i j * T (single i j (1 : ℂ)) a e := by
  have hX : X = ∑ i, ∑ j, X i j • single i j (1 : ℂ) := by
    conv_lhs => rw [matrix_eq_sum_single X]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [hX]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-! ### Diagonal unitary matrices -/

lemma diagonal_mem {θ : d → ℂ} (hθ : ∀ i, θ i * star (θ i) = 1) :
    Matrix.diagonal θ ∈ Matrix.unitaryGroup d ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext i
  simpa using hθ i

lemma diagonal_conj_apply (θ : d → ℂ) (X : Matrix d d ℂ) (a e : d) :
    (Matrix.diagonal θ * X * star (Matrix.diagonal θ)) a e = θ a * X a e * star (θ e) := by
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rfl

/-- The phase `z` at `k`, one elsewhere. -/
def ph (k : d) (z : ℂ) : d → ℂ := fun i => if i = k then z else 1

omit [Fintype d] in
lemma ph_unit (k : d) {z : ℂ} (hz : z * star z = 1) (i : d) : ph k z i * star (ph k z i) = 1 := by
  unfold ph
  split_ifs
  · exact hz
  · simp

lemma neg_one_unit : (-1 : ℂ) * star (-1 : ℂ) = 1 := by simp

lemma I_unit : Complex.I * star Complex.I = 1 := by simp

lemma star_I : star Complex.I = -Complex.I := by simp

/-! ### The reflection `1 − (2/5) w wᵀ`, `w = e_b − 2 e_c` -/

/-- The vector `e_b − 2 e_c`. -/
def wv (b c : d) : d → ℂ := fun i => if i = b then 1 else if i = c then -2 else 0

/-- **The reflection `1 − (2/5) w wᵀ`**: in the plane of `b, c` it is `[[3/5, 4/5], [4/5, −3/5]]`. -/
def refl (b c : d) : Matrix d d ℂ :=
  Matrix.of fun x y => (if x = y then (1 : ℂ) else 0) - 2 / 5 * (wv b c x * wv b c y)

omit [Fintype d] in
lemma refl_apply (b c x y : d) :
    refl b c x y = (if x = y then (1 : ℂ) else 0) - 2 / 5 * (wv b c x * wv b c y) := rfl

omit [Fintype d] in
lemma wv_left (b c : d) : wv b c b = 1 := by simp [wv]

omit [Fintype d] in
lemma wv_right {b c : d} (hbc : b ≠ c) : wv b c c = -2 := by simp [wv, hbc.symm]

omit [Fintype d] in
lemma wv_other {b c k : d} (hkb : k ≠ b) (hkc : k ≠ c) : wv b c k = 0 := by simp [wv, hkb, hkc]

omit [Fintype d] in
lemma star_wv (b c x : d) : star (wv b c x) = wv b c x := by
  unfold wv
  split_ifs <;> simp

lemma wv_sq_sum {b c : d} (hbc : b ≠ c) : ∑ k, wv b c k * wv b c k = 5 := by
  rw [Finset.sum_eq_add b c hbc (fun k _ hk => by rw [wv_other hk.1 hk.2, mul_zero])
    (fun h => absurd (Finset.mem_univ b) h) (fun h => absurd (Finset.mem_univ c) h),
    wv_left, wv_right hbc]
  norm_num

omit [Fintype d] in
lemma star_refl (b c : d) : star (refl b c) = refl b c := by
  ext x y
  rw [Matrix.star_apply, refl_apply, refl_apply, star_sub, star_mul', star_mul', star_wv, star_wv]
  have h1 : star (if y = x then (1 : ℂ) else 0) = if x = y then (1 : ℂ) else 0 := by
    by_cases h : x = y
    · subst h
      simp
    · have h' : ¬ y = x := fun e => h e.symm
      simp [h, h']
  have h2 : star (2 / 5 : ℂ) = 2 / 5 := by simp
  rw [h1, h2]
  ring

lemma refl_mul_refl {b c : d} (hbc : b ≠ c) : refl b c * refl b c = 1 := by
  ext x y
  rw [Matrix.mul_apply]
  have e : ∀ k, refl b c x k * refl b c k y
      = (if x = k then (if k = y then (1 : ℂ) else 0) else 0)
        - 2 / 5 * (if x = k then wv b c k * wv b c y else 0)
        - 2 / 5 * (if k = y then wv b c x * wv b c k else 0)
        + 4 / 25 * (wv b c x * wv b c y) * (wv b c k * wv b c k) := by
    intro k
    rw [refl_apply, refl_apply]
    split_ifs <;> ring
  simp_rw [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, wv_sq_sum hbc, Matrix.one_apply]
  ring

lemma refl_mem {b c : d} (hbc : b ≠ c) : refl b c ∈ Matrix.unitaryGroup d ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_refl, refl_mul_refl hbc]

omit [Fintype d] in
lemma refl_bb (b c : d) : refl b c b b = 3 / 5 := by
  rw [refl_apply, wv_left, if_pos rfl]
  norm_num

omit [Fintype d] in
lemma refl_bc {b c : d} (hbc : b ≠ c) : refl b c b c = 4 / 5 := by
  rw [refl_apply, wv_left, wv_right hbc, if_neg hbc]
  norm_num

omit [Fintype d] in
lemma refl_cb {b c : d} (hbc : b ≠ c) : refl b c c b = 4 / 5 := by
  rw [refl_apply, wv_left, wv_right hbc, if_neg hbc.symm]
  norm_num

omit [Fintype d] in
lemma refl_cc {b c : d} (hbc : b ≠ c) : refl b c c c = -3 / 5 := by
  rw [refl_apply, wv_right hbc, if_pos rfl]
  norm_num

omit [Fintype d] in
lemma refl_left_other {b c k : d} (hkb : k ≠ b) (hkc : k ≠ c) (x : d) :
    refl b c x k = if x = k then 1 else 0 := by
  rw [refl_apply, wv_other hkb hkc, mul_zero, mul_zero, sub_zero]

omit [Fintype d] in
lemma refl_right_other {b c k : d} (hkb : k ≠ b) (hkc : k ≠ c) (y : d) :
    refl b c k y = if k = y then 1 else 0 := by
  rw [refl_apply, wv_other hkb hkc, zero_mul, mul_zero, sub_zero]

/-- The conjugate by the reflection of a matrix with zero off-diagonal part. -/
lemma refl_conj_diag {b c : d} (Δ : Matrix d d ℂ) (hΔ : ∀ k l, k ≠ l → Δ k l = 0) (a e : d) :
    (refl b c * Δ * star (refl b c)) a e = ∑ m, Δ m m * (refl b c a m * refl b c m e) := by
  rw [star_refl, conj_apply_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k]
  · intro l _ hl
    rw [hΔ k l (Ne.symm hl), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ k) h

/-! ### The commutant -/

/-- `T` commutes with conjugation by every unitary matrix. -/
def Equivariant (T : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) : Prop :=
  ∀ U ∈ Matrix.unitaryGroup d ℂ, ∀ X : Matrix d d ℂ, T (U * X * star U) = U * T X * star U

variable {T : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ}

lemma phase_rel (hT : Equivariant T) {θ : d → ℂ} (hθ : ∀ i, θ i * star (θ i) = 1) (b c a e : d) :
    θ b * star (θ c) * T (single b c (1 : ℂ)) a e = θ a * T (single b c (1 : ℂ)) a e * star (θ e) := by
  have key := hT _ (diagonal_mem hθ) (single b c (1 : ℂ))
  have e1 : Matrix.diagonal θ * single b c (1 : ℂ) * star (Matrix.diagonal θ)
      = (θ b * star (θ c)) • single b c (1 : ℂ) := by
    ext x y
    rw [diagonal_conj_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    split_ifs with hxy
    · obtain ⟨rfl, rfl⟩ := hxy
      ring
    · ring
  rw [e1, map_smul] at key
  have k2 := congrFun (congrFun key a) e
  rw [Matrix.smul_apply, smul_eq_mul, diagonal_conj_apply] at k2
  exact k2

/-- **`T` of an off-diagonal matrix unit is a multiple of it.** -/
lemma single_offdiag (hT : Equivariant T) {b c : d} (hbc : b ≠ c) {a e : d} (hne : ¬(a = b ∧ e = c)) :
    T (single b c (1 : ℂ)) a e = 0 := by
  by_cases hae : a = e
  · subst hae
    have r := phase_rel hT (ph_unit b neg_one_unit) b c a a
    have hb : ph b (-1 : ℂ) b = -1 := by simp [ph]
    have hc : ph b (-1 : ℂ) c = 1 := by simp [ph, hbc.symm]
    have ha := ph_unit b neg_one_unit a
    rw [hb, hc] at r
    simp only [star_one, mul_one] at r
    generalize T (single b c (1 : ℂ)) a a = M at r ⊢
    linear_combination (-1 / 2 : ℂ) * r - (M / 2) * ha
  · by_cases hab : a = b
    · subst hab
      have hec : e ≠ c := fun h => hne ⟨rfl, h⟩
      have r := phase_rel hT (ph_unit c I_unit) a c a e
      have h1 : ph c Complex.I a = 1 := by simp [ph, hbc]
      have h2 : ph c Complex.I c = Complex.I := by simp [ph]
      have h3 : ph c Complex.I e = 1 := by simp [ph, hec]
      rw [h1, h2, h3] at r
      simp only [star_one, mul_one, one_mul] at r
      rw [star_I] at r
      generalize T (single a c (1 : ℂ)) a e = M at r ⊢
      have hne' : (-Complex.I - 1 : ℂ) ≠ 0 := by
        intro h
        have := congrArg Complex.re h
        simp at this
      have h0 : (-Complex.I - 1) * M = 0 := by linear_combination r
      exact (mul_eq_zero.mp h0).resolve_left hne'
    · have r := phase_rel hT (ph_unit b I_unit) b c a e
      have h1 : ph b Complex.I b = Complex.I := by simp [ph]
      have h2 : ph b Complex.I c = 1 := by simp [ph, hbc.symm]
      have h3 : ph b Complex.I a = 1 := by simp [ph, hab]
      rw [h1, h2, h3] at r
      simp only [star_one, mul_one, one_mul] at r
      by_cases heb : e = b
      · have h4 : ph b Complex.I e = Complex.I := by simp [ph, heb]
        rw [h4, star_I] at r
        generalize T (single b c (1 : ℂ)) a e = M at r ⊢
        have h0 : Complex.I * M = 0 := by linear_combination (1 / 2 : ℂ) * r
        exact (mul_eq_zero.mp h0).resolve_left Complex.I_ne_zero
      · have h4 : ph b Complex.I e = 1 := by simp [ph, heb]
        rw [h4] at r
        simp only [star_one, mul_one] at r
        generalize T (single b c (1 : ℂ)) a e = M at r ⊢
        have hne' : (Complex.I - 1 : ℂ) ≠ 0 := by
          intro h
          have := congrArg Complex.re h
          simp at this
        have h0 : (Complex.I - 1) * M = 0 := by linear_combination r
        exact (mul_eq_zero.mp h0).resolve_left hne'

/-- **`T` of a diagonal matrix unit is diagonal.** -/
lemma single_diag (hT : Equivariant T) {b a e : d} (hae : a ≠ e) : T (single b b (1 : ℂ)) a e = 0 := by
  have r := phase_rel hT (ph_unit a neg_one_unit) b b a e
  have h1 : ph a (-1 : ℂ) a = -1 := by simp [ph]
  have h2 : ph a (-1 : ℂ) e = 1 := by simp [ph, hae.symm]
  have hx := ph_unit a neg_one_unit b
  rw [h1, h2] at r
  simp only [star_one, mul_one] at r
  generalize T (single b b (1 : ℂ)) a e = M at r ⊢
  linear_combination (1 / 2 : ℂ) * r - (M / 2) * hx

lemma single_entry_zero (hT : Equivariant T) {i j a e : d} (hae : a ≠ e) (hne : ¬(a = i ∧ e = j)) :
    T (single i j (1 : ℂ)) a e = 0 := by
  by_cases hij : i = j
  · subst hij
    exact single_diag hT hae
  · exact single_offdiag hT hij hne

/-- An off-diagonal entry of `T X` reads one entry of `X`. -/
lemma map_offdiag (hT : Equivariant T) {b c : d} (hbc : b ≠ c) (X : Matrix d d ℂ) :
    T X b c = X b c * T (single b c (1 : ℂ)) b c := by
  rw [map_apply_sum T X b c, Finset.sum_eq_single b, Finset.sum_eq_single c]
  · intro j _ hj
    rw [single_entry_zero hT hbc (fun h => hj h.2.symm), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ c) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [single_entry_zero hT hbc (fun h => hi h.1.symm), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ b) h

/-- A diagonal entry of `T X` reads the diagonal of `X`. -/
lemma map_diag (hT : Equivariant T) (k : d) (X : Matrix d d ℂ) :
    T X k k = ∑ x, X x x * T (single x x (1 : ℂ)) k k := by
  rw [map_apply_sum T X k k]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · intro j _ hj
    rw [single_offdiag hT (Ne.symm hj) (fun h => hj (h.2.symm.trans h.1)), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- **The off-diagonal multiple is the difference of the two diagonal numbers.** -/
lemma alpha_eq (hT : Equivariant T) {b c : d} (hbc : b ≠ c) :
    T (single b c (1 : ℂ)) b c = T (single b b (1 : ℂ)) b b - T (single b b (1 : ℂ)) c c := by
  have key := congrFun (congrFun (hT _ (refl_mem hbc) (single b b (1 : ℂ))) b) c
  have hL : T (refl b c * single b b (1 : ℂ) * star (refl b c)) b c
      = 12 / 25 * T (single b c (1 : ℂ)) b c := by
    rw [map_offdiag hT hbc, conj_single_apply, star_refl, refl_bb, refl_bc hbc]
    ring
  have hR : (refl b c * T (single b b (1 : ℂ)) * star (refl b c)) b c
      = 12 / 25 * T (single b b (1 : ℂ)) b b - 12 / 25 * T (single b b (1 : ℂ)) c c := by
    rw [refl_conj_diag _ (fun k l hkl => single_diag hT hkl) b c,
      Finset.sum_eq_add b c hbc
        (fun k _ hk => by rw [refl_left_other hk.1 hk.2 b, if_neg (Ne.symm hk.1), zero_mul, mul_zero])
        (fun h => absurd (Finset.mem_univ b) h) (fun h => absurd (Finset.mem_univ c) h),
      refl_bb, refl_bc hbc, refl_cc hbc]
    ring
  rw [hL, hR] at key
  linear_combination (25 / 12 : ℂ) * key

lemma diag_left (hT : Equivariant T) {b c : d} (hbc : b ≠ c) (k : d) :
    T (refl b c * single b b (1 : ℂ) * star (refl b c)) k k
      = 9 / 25 * T (single b b (1 : ℂ)) k k + 16 / 25 * T (single c c (1 : ℂ)) k k := by
  rw [map_diag hT k]
  simp_rw [conj_single_apply, star_refl]
  rw [Finset.sum_eq_add b c hbc
      (fun x _ hx => by rw [refl_right_other hx.1 hx.2 b, if_neg hx.1, zero_mul, zero_mul])
      (fun h => absurd (Finset.mem_univ b) h) (fun h => absurd (Finset.mem_univ c) h),
    refl_bb, refl_cb hbc, refl_bc hbc]
  ring

lemma sym_rel (hT : Equivariant T) {b c : d} (hbc : b ≠ c) :
    T (single c c (1 : ℂ)) b b = T (single b b (1 : ℂ)) c c := by
  have key := congrFun (congrFun (hT _ (refl_mem hbc) (single b b (1 : ℂ))) b) b
  have hR : (refl b c * T (single b b (1 : ℂ)) * star (refl b c)) b b
      = 9 / 25 * T (single b b (1 : ℂ)) b b + 16 / 25 * T (single b b (1 : ℂ)) c c := by
    rw [refl_conj_diag _ (fun k l hkl => single_diag hT hkl) b b,
      Finset.sum_eq_add b c hbc
        (fun k _ hk => by rw [refl_left_other hk.1 hk.2 b, if_neg (Ne.symm hk.1), zero_mul, mul_zero])
        (fun h => absurd (Finset.mem_univ b) h) (fun h => absurd (Finset.mem_univ c) h),
      refl_bb, refl_bc hbc, refl_cb hbc]
    ring
  rw [diag_left hT hbc b, hR] at key
  linear_combination (25 / 16 : ℂ) * key

lemma diag_rel (hT : Equivariant T) {b c : d} (hbc : b ≠ c) :
    T (single c c (1 : ℂ)) c c = T (single b b (1 : ℂ)) b b := by
  have key := congrFun (congrFun (hT _ (refl_mem hbc) (single b b (1 : ℂ))) c) c
  have hR : (refl b c * T (single b b (1 : ℂ)) * star (refl b c)) c c
      = 16 / 25 * T (single b b (1 : ℂ)) b b + 9 / 25 * T (single b b (1 : ℂ)) c c := by
    rw [refl_conj_diag _ (fun k l hkl => single_diag hT hkl) c c,
      Finset.sum_eq_add b c hbc
        (fun k _ hk => by rw [refl_left_other hk.1 hk.2 c, if_neg (Ne.symm hk.2), zero_mul, mul_zero])
        (fun h => absurd (Finset.mem_univ b) h) (fun h => absurd (Finset.mem_univ c) h),
      refl_cb hbc, refl_bc hbc, refl_cc hbc]
    ring
  rw [diag_left hT hbc c, hR] at key
  linear_combination (25 / 16 : ℂ) * key

lemma col_rel (hT : Equivariant T) {b c k : d} (hbc : b ≠ c) (hkb : k ≠ b) (hkc : k ≠ c) :
    T (single c c (1 : ℂ)) k k = T (single b b (1 : ℂ)) k k := by
  have key := congrFun (congrFun (hT _ (refl_mem hbc) (single b b (1 : ℂ))) k) k
  have hR : (refl b c * T (single b b (1 : ℂ)) * star (refl b c)) k k = T (single b b (1 : ℂ)) k k := by
    rw [refl_conj_diag _ (fun k l hkl => single_diag hT hkl) k k, Finset.sum_eq_single k]
    · rw [refl_right_other hkb hkc k, if_pos rfl]
      ring
    · intro m _ hm
      rw [refl_right_other hkb hkc m, if_neg (Ne.symm hm), zero_mul, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ k) h
  rw [diag_left hT hbc k, hR] at key
  linear_combination (25 / 16 : ℂ) * key

/-- For a fixed column, the diagonal numbers of the other rows agree. -/
lemma col_const (hT : Equivariant T) {x y k : d} (hx : x ≠ k) (hy : y ≠ k) :
    T (single x x (1 : ℂ)) k k = T (single y y (1 : ℂ)) k k := by
  by_cases hxy : x = y
  · subst hxy
    rfl
  · exact col_rel hT (Ne.symm hxy) (Ne.symm hy) (Ne.symm hx)

/-- **Schur's lemma for the conjugation action of the unitary group**: a linear map on matrices that commutes with
conjugation by every unitary matrix is `X ↦ c X + b (tr X) 1`. -/
theorem conj_commutant (hT : Equivariant T) :
    ∃ c b : ℂ, ∀ X : Matrix d d ℂ, T X = c • X + (b * X.trace) • (1 : Matrix d d ℂ) := by
  by_cases hd : ∃ b₀ c₀ : d, b₀ ≠ c₀
  · obtain ⟨b₀, c₀, h₀⟩ := hd
    have hA : ∀ b, T (single b b (1 : ℂ)) b b = T (single b₀ b₀ (1 : ℂ)) b₀ b₀ := by
      intro b
      by_cases h : b = b₀
      · subst h
        rfl
      · exact diag_rel hT (Ne.symm h)
    have hB : ∀ b k, b ≠ k → T (single b b (1 : ℂ)) k k = T (single b₀ b₀ (1 : ℂ)) c₀ c₀ := by
      intro b k hbk
      by_cases hk : k = b₀
      · subst hk
        rw [col_const hT hbk (Ne.symm h₀), sym_rel hT h₀]
      · rw [col_const hT hbk (Ne.symm hk), sym_rel hT hk, col_const hT hk (Ne.symm h₀), sym_rel hT h₀]
    refine ⟨T (single b₀ b₀ (1 : ℂ)) b₀ b₀ - T (single b₀ b₀ (1 : ℂ)) c₀ c₀,
      T (single b₀ b₀ (1 : ℂ)) c₀ c₀, fun X => ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [map_diag hT i]
      have hx : ∀ x, X x x * T (single x x (1 : ℂ)) i i
          = T (single b₀ b₀ (1 : ℂ)) c₀ c₀ * X x x
            + (if x = i then (T (single b₀ b₀ (1 : ℂ)) b₀ b₀ - T (single b₀ b₀ (1 : ℂ)) c₀ c₀) * X x x
                else 0) := by
        intro x
        by_cases h : x = i
        · subst h
          rw [hA, if_pos rfl]
          ring
        · rw [hB x i h, if_neg h]
          ring
      simp_rw [hx, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, Matrix.trace,
        Matrix.diag]
      ring
    · rw [map_offdiag hT hij, alpha_eq hT hij, hA, hB i j hij]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero,
        add_zero]
      ring
  · have hd' : ∀ b₀ c₀ : d, b₀ = c₀ := fun b₀ c₀ => by
      by_contra h
      exact hd ⟨b₀, c₀, h⟩
    have hX : ∀ X : Matrix d d ℂ, X = X.trace • (1 : Matrix d d ℂ) := by
      intro X
      ext i j
      have hij : i = j := hd' i j
      subst hij
      rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.trace]
      exact (Fintype.sum_eq_single (f := X.diag) i (fun k hk => absurd (hd' k i) hk)).symm
    refine ⟨0, (T 1).trace, fun X => ?_⟩
    rw [zero_smul, zero_add]
    conv_lhs => rw [hX X, map_smul, hX (T 1)]
    rw [smul_smul, mul_comm]

end YangMills.ConjCommutant
