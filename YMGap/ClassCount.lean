import YMGap.LevelCount
import YMGap.Ramanujan167a
import YMGap.InertiaFlow

/-!
# The count door on the class walks of degree 4 and 6: strong to weak at level 167 (2026-11-22)

Tom, 2026-11-22: "should be for when we go from 3 ->5"; "look up the weakforce in the thesis final in newphysics";
"degree"; "just run with it".

## Where it comes from

The thesis (`new-physics/thesis_final`, Ch. 9 §9.1.2c and the table "The four forces ARE four step-sizes on one
graph", read for this): the Hecke operator `T_q` is a `(q + 1)`-regular graph on the fifteen supersingular classes of
level 167; strong is `q = 3` (degree 4, hexagonal, tiling, "Confinement IS tiling closing"), weak is `q = 5`
(degree 6, pentagonal, golden, "tiling failing"); the gaps it names are `(√3 − 1)² = 4 − 2√3` and
`(√5 − 1)² = 4/φ²`, which are `(q + 1) − 2√q` on these graphs; and strong × weak is `T₁₅ = T₃ T₅`.

Here: the count door of `LevelCount` on the class walks of degree 4 and 6, where its two hypotheses are theorems. The
averaged half-step `P = B_q/(q + 1)` of a family (`HalfStepFamily`) is self-adjoint for the masses; in the frame of the
masses it is the Hermitian matrix `sym` (`√m_i · B_q(i, j)/(q + 1)/√m_j`), which fixes `√m` (`op_sym_vac`). With the
bound of Ramanujan (`HalfStepFamily.Ramanujan`, proved at level 167 for `q = 3` and `q = 5` by certificates,
`level167_three_ramanujan`, `level167q5_ramanujan`), every eigenvalue of its square is `1` or at most
`κ = 4q/(q + 1)²` (`eig_one_or_le`), and only one is `1` (`eig_one_unique`): **the gap**. There are fifteen classes:
**the count** of excited levels is at most fourteen at every threshold. So `LevelCount.excited_le_of_count` gives the
excited weight `≤ 14 κⁿ/(1 − e^{−n})` and the defect at the period `n` twice that.

## What is here

* `sym`, `sym_hermitian`, `vac`, `op_sym_vac`; **`sym_contracts`** (Ramanujan in the frame of the masses:
  `‖S x‖² ≤ κ ‖x‖²` for `x ⊥ √m`); `sq = S²`, `sq_psd`, `inner_sq`.
* **`eig_one_or_le`**, **`eig_one_unique`**, `top_eq_one`, `others_le`: the spectrum of `S²`.
* **`classSpectrum`**: it as a `Spectrum`, top `1`; **`classSpectrum_gap`**, **`classSpectrum_count`** (at most
  `card − 1`), **`classSpectrum_excited`**, **`classSpectrum_p`**: the door's two hypotheses and its conclusion.
* At level 167: `strongSpectrum` (`q = 3`, degree 4, `κ = 3/4`), `weakSpectrum` (`q = 5`, degree 6, `κ = 5/9`);
  **`strong_p`**, **`weak_p`**: the defect at the period `n` is at most `28 (3/4)ⁿ/(1 − e^{−n})`, resp.
  `28 (5/9)ⁿ/(1 − e^{−n})`.
* **`composite_contracts`**, **`strong_weak_composite`**: from 3 to 5, the composite step `S₃ S₅` (the walk of
  `T₃ T₅ = T₁₅`) contracts off `√m` by `κ₃ κ₅ = (3/4)(5/9) = 5/12`. That `T₃ T₅` is the Brandt matrix of 15 is
  Hecke multiplicativity, checked by the thesis in Sage, not a Lean statement here.

## What it does not do

These are the class walks: one lattice class per state, no gauge field and no plaquette (the thesis's model; the
record's verdict on it, PLAN Γ12 and `ClassHolonomy`, stands). What is shown is that the count door's hypotheses,
the gap and the count, hold where the gap is Ramanujan's and the count is the number of classes, at the strong and
the weak degree. The Wilson theory's gap and count along the family stay open (`LevelCount.FamilyLevelCountConnected`).
-/

set_option autoImplicit false

noncomputable section

open Matrix Finset
open scoped InnerProductSpace ComplexOrder

namespace YangMills.ClassCount

open YangMills.InertiaFlow YangMills.TraceConcentration YangMills.Ramanujan167

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : HalfStepFamily ι)

/-- The averaged half-step in the frame of the masses: `√m_i · count i j / (q + 1) / √m_j`. -/
def symR (i j : ι) : ℝ := Real.sqrt (F.mass i) * (F.count i j : ℝ) / ((F.q : ℝ) + 1) / Real.sqrt (F.mass j)

/-- As a complex matrix. -/
def sym : Matrix ι ι ℂ := Matrix.of fun i j => ((symR F i j : ℝ) : ℂ)

lemma symR_symm (i j : ι) : symR F i j = symR F j i := by
  unfold symR
  have hb := F.balance i j
  have hi := F.mass_pos i
  have hj := F.mass_pos j
  have e1 : Real.sqrt (F.mass i) * Real.sqrt (F.mass i) = F.mass i := Real.mul_self_sqrt hi.le
  have e2 : Real.sqrt (F.mass j) * Real.sqrt (F.mass j) = F.mass j := Real.mul_self_sqrt hj.le
  have ha : 0 < Real.sqrt (F.mass i) := Real.sqrt_pos.mpr hi
  have hb' : 0 < Real.sqrt (F.mass j) := Real.sqrt_pos.mpr hj
  have hQ : 0 < (F.q : ℝ) + 1 := by positivity
  rw [div_div, div_div, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination ((F.q : ℝ) + 1) * (F.count i j : ℝ) * e1 - ((F.q : ℝ) + 1) * (F.count j i : ℝ) * e2
    + ((F.q : ℝ) + 1) * hb

lemma sym_hermitian : (sym F).IsHermitian := by
  ext i j
  simp [sym, Matrix.conjTranspose_apply, symR_symm F i j]

/-- The vacuum in the frame of the masses: `√m`. -/
def vac : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i => ((Real.sqrt (F.mass i) : ℝ) : ℂ))

lemma symR_vac (i : ι) : ∑ j, symR F i j * Real.sqrt (F.mass j) = Real.sqrt (F.mass i) := by
  have hQ : (F.q : ℝ) + 1 ≠ 0 := by positivity
  have hs : ∀ j, symR F i j * Real.sqrt (F.mass j) =
      Real.sqrt (F.mass i) / ((F.q : ℝ) + 1) * (F.count i j : ℝ) := by
    intro j
    unfold symR
    have hj : Real.sqrt (F.mass j) ≠ 0 := (Real.sqrt_pos.mpr (F.mass_pos j)).ne'
    field_simp
  simp_rw [hs]
  rw [← Finset.mul_sum]
  have hw : ∑ j, (F.count i j : ℝ) = (F.q : ℝ) + 1 := by exact_mod_cast F.ward i
  rw [hw]
  field_simp

lemma op_sym_vac : op (sym F) (vac F) = vac F := by
  rw [op_apply]
  ext i
  simp only [vac, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, sym, Matrix.of_apply]
  have := symR_vac F i
  exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) this

/-- **The bound of Ramanujan in the frame of the masses**, for real vectors orthogonal to `√m`. -/
lemma sym_contracts_real (h : F.Ramanujan) (y : ι → ℝ) (hy : ∑ i, Real.sqrt (F.mass i) * y i = 0) :
    ∑ i, (∑ j, symR F i j * y j) ^ 2 ≤ F.kappa * ∑ i, y i ^ 2 := by
  set u : ι → ℝ := fun j => y j / Real.sqrt (F.mass j) with hu
  have hsq : ∀ j, Real.sqrt (F.mass j) ≠ 0 := fun j => (Real.sqrt_pos.mpr (F.mass_pos j)).ne'
  have hm : ∀ j, F.mass j = Real.sqrt (F.mass j) * Real.sqrt (F.mass j) :=
    fun j => (Real.mul_self_sqrt (F.mass_pos j).le).symm
  have hu0 : ∑ i, F.mass i * u i = 0 := by
    rw [← hy]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hu]
    calc F.mass i * (y i / Real.sqrt (F.mass i))
        = (Real.sqrt (F.mass i) * Real.sqrt (F.mass i)) * (y i / Real.sqrt (F.mass i)) := by
          rw [Real.mul_self_sqrt (F.mass_pos i).le]
      _ = Real.sqrt (F.mass i) * y i := by rw [mul_assoc, mul_div_cancel₀ _ (hsq i)]
  have hR := h u hu0
  have hQ : (0 : ℝ) < (F.q : ℝ) + 1 := by positivity
  have e1 : ∀ i, ∑ j, symR F i j * y j = Real.sqrt (F.mass i) / ((F.q : ℝ) + 1) * ∑ j, (F.count i j : ℝ) * u j := by
    intro i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [symR, hu]
    field_simp
  have e2 : ∑ i, (∑ j, symR F i j * y j) ^ 2 =
      (∑ i, F.mass i * (∑ j, (F.count i j : ℝ) * u j) ^ 2) / ((F.q : ℝ) + 1) ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e1 i, mul_pow, div_pow, Real.sq_sqrt (F.mass_pos i).le]
    ring
  have e3 : ∑ i, F.mass i * u i ^ 2 = ∑ i, y i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hu]
    rw [div_pow, Real.sq_sqrt (F.mass_pos i).le, mul_div_cancel₀ _ (F.mass_pos i).ne']
  rw [e2, HalfStepFamily.kappa, ← e3, div_le_iff₀ (by positivity)]
  have : (4 * (F.q : ℝ) / ((F.q : ℝ) + 1) ^ 2 * ∑ i, F.mass i * u i ^ 2) * ((F.q : ℝ) + 1) ^ 2
      = 4 * (F.q : ℝ) * ∑ i, F.mass i * u i ^ 2 := by
    field_simp
  rw [this]
  exact hR


/-- **The bound of Ramanujan for complex vectors orthogonal to `√m`.** -/
lemma sym_contracts (h : F.Ramanujan) (x : EuclideanSpace ℂ ι) (hx : ⟪vac F, x⟫_ℂ = 0) :
    ‖op (sym F) x‖ ^ 2 ≤ F.kappa * ‖x‖ ^ 2 := by
  set a : ι → ℝ := fun i => (x.ofLp i).re
  set b : ι → ℝ := fun i => (x.ofLp i).im
  have hinner : ⟪vac F, x⟫_ℂ = ∑ i, ((Real.sqrt (F.mass i) : ℝ) : ℂ) * x.ofLp i := by
    simp [vac, PiLp.inner_apply, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
  have ha : ∑ i, Real.sqrt (F.mass i) * a i = 0 := by
    have := congrArg Complex.re hx
    rw [hinner] at this
    simpa [a, Complex.re_sum, Complex.mul_re] using this
  have hb : ∑ i, Real.sqrt (F.mass i) * b i = 0 := by
    have := congrArg Complex.im hx
    rw [hinner] at this
    simpa [b, Complex.im_sum, Complex.mul_im] using this
  have hSx : ∀ i, (op (sym F) x).ofLp i = ∑ j, ((symR F i j : ℝ) : ℂ) * x.ofLp j := by
    intro i
    rw [op_apply]
    simp [Matrix.mulVec, dotProduct, sym]
  have hre : ∀ i, ((op (sym F) x).ofLp i).re = ∑ j, symR F i j * a j := by
    intro i; rw [hSx i]; simp [a, Complex.re_sum, Complex.mul_re]
  have him : ∀ i, ((op (sym F) x).ofLp i).im = ∑ j, symR F i j * b j := by
    intro i; rw [hSx i]; simp [b, Complex.im_sum, Complex.mul_im]
  have hn : ∀ z : EuclideanSpace ℂ ι, ‖z‖ ^ 2 = ∑ i, ((z.ofLp i).re ^ 2 + (z.ofLp i).im ^ 2) := by
    intro z
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hn, hn]
  simp_rw [hre, him]
  have h1 := sym_contracts_real F h a ha
  have h2 := sym_contracts_real F h b hb
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add]
  exact add_le_add h1 h2

/-- The squared step in the frame of the masses. -/
def sq : Matrix ι ι ℂ := sym F * sym F

lemma sq_psd : (sq F).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (sym F)
  rwa [(sym_hermitian F).eq] at h

lemma op_sq (x : EuclideanSpace ℂ ι) : op (sq F) x = op (sym F) (op (sym F) x) := by
  simp [sq, op, map_mul]

lemma inner_sq (x : EuclideanSpace ℂ ι) : ⟪x, op (sq F) x⟫_ℂ = ((‖op (sym F) x‖ ^ 2 : ℝ) : ℂ) := by
  have hs : ⟪op (sym F) x, op (sym F) x⟫_ℂ = ⟪x, op (sym F) (op (sym F) x)⟫_ℂ :=
    (op_isSymmetric (sym_hermitian F)) x (op (sym F) x)
  rw [op_sq, ← hs, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

lemma op_sq_vac : op (sq F) (vac F) = vac F := by
  rw [op_sq, op_sym_vac, op_sym_vac]

lemma vac_ne_zero [Nonempty ι] : vac F ≠ 0 := by
  intro h
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  have := congrArg (fun z : EuclideanSpace ℂ ι => z.ofLp i) h
  simp only [vac, WithLp.ofLp_toLp, WithLp.ofLp_zero, Pi.zero_apply, Complex.ofReal_eq_zero] at this
  exact (Real.sqrt_pos.mpr (F.mass_pos i)).ne' this

section Eigen

variable {F}

/-- An eigenvalue of the squared step is the squared norm of the step on its eigenvector. -/
lemma eig_eq (j : ι) : (sq_psd F).isHermitian.eigenvalues j = ‖op (sym F) ((sq_psd F).isHermitian.eigenvectorBasis j)‖ ^ 2 := by
  set e := (sq_psd F).isHermitian.eigenvectorBasis
  have h1 := inner_sq F (e j)
  rw [op_eigen (sq_psd F).isHermitian j, inner_smul_right, inner_self_eq_norm_sq_to_K,
    e.orthonormal.1 j] at h1
  have h2 : (((sq_psd F).isHermitian.eigenvalues j : ℝ) : ℂ) = ((‖op (sym F) (e j)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]
    simpa using h1
  exact_mod_cast h2

/-- An eigenvector orthogonal to `√m` has eigenvalue at most `κ`. -/
lemma eig_le_of_orth (hR : F.Ramanujan) (j : ι) (h : ⟪vac F, (sq_psd F).isHermitian.eigenvectorBasis j⟫_ℂ = 0) :
    (sq_psd F).isHermitian.eigenvalues j ≤ F.kappa := by
  have := sym_contracts F hR _ h
  rw [(sq_psd F).isHermitian.eigenvectorBasis.orthonormal.1 j, one_pow, mul_one] at this
  rw [eig_eq]
  exact this

/-- **Every eigenvalue of the squared step is `1` or at most `κ`.** -/
lemma eig_one_or_le (hR : F.Ramanujan) (j : ι) :
    (sq_psd F).isHermitian.eigenvalues j = 1 ∨ (sq_psd F).isHermitian.eigenvalues j ≤ F.kappa := by
  set e := (sq_psd F).isHermitian.eigenvectorBasis
  set μ := (sq_psd F).isHermitian.eigenvalues j
  by_cases h1 : μ = 1
  · exact Or.inl h1
  · right
    apply eig_le_of_orth hR j
    have hsymm : ⟪op (sq F) (vac F), e j⟫_ℂ = ⟪vac F, op (sq F) (e j)⟫_ℂ :=
      (op_isSymmetric (sq_psd F).isHermitian) (vac F) (e j)
    rw [op_sq_vac, op_eigen (sq_psd F).isHermitian j, inner_smul_right] at hsymm
    -- `⟪√m, e⟫ = μ ⟪√m, e⟫`
    have : ((μ : ℂ) - 1) * ⟪vac F, e j⟫_ℂ = 0 := by
      rw [sub_mul, one_mul, ← hsymm]; ring
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd (by exact_mod_cast sub_eq_zero.mp h0) h1
    · exact h0


/-- **Only one eigenvalue of the squared step is `1`** when `κ < 1`: two would give a vector orthogonal to `√m`
fixed by the step. -/
lemma eig_one_unique (hR : F.Ramanujan) (hk : F.kappa < 1) {j t : ι} (hjt : j ≠ t)
    (hj : (sq_psd F).isHermitian.eigenvalues j = 1) (ht : (sq_psd F).isHermitian.eigenvalues t = 1) : False := by
  set e := (sq_psd F).isHermitian.eigenvectorBasis with he
  set α := ⟪vac F, e t⟫_ℂ
  set β := ⟪vac F, e j⟫_ℂ
  set x : EuclideanSpace ℂ ι := α • e j - β • e t with hxdef
  have hx0 : ⟪vac F, x⟫_ℂ = 0 := by
    rw [hxdef, inner_sub_right, inner_smul_right, inner_smul_right]
    ring
  have hMx : op (sq F) x = x := by
    rw [hxdef, map_sub, map_smul, map_smul, op_eigen (sq_psd F).isHermitian j,
      op_eigen (sq_psd F).isHermitian t, hj, ht]
    simp only [Complex.ofReal_one, one_smul]
    rfl
  have hnorm : ‖op (sym F) x‖ ^ 2 = ‖x‖ ^ 2 := by
    have hs : ⟪op (sym F) x, op (sym F) x⟫_ℂ = ⟪x, op (sym F) (op (sym F) x)⟫_ℂ :=
      (op_isSymmetric (sym_hermitian F)) x (op (sym F) x)
    rw [← op_sq, hMx] at hs
    have h3 := congrArg RCLike.re hs
    rwa [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h3
  have hc := sym_contracts F hR x hx0
  rw [hnorm] at hc
  have hx2 : ‖x‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x‖]
  have hx : x = 0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hx2)
  have hjj : ⟪e j, e j⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 j]; simp
  have hjt' : ⟪e j, e t⟫_ℂ = 0 := e.orthonormal.2 hjt
  have hα : α = 0 := by
    have h1 := congrArg (fun y => ⟪e j, y⟫_ℂ) hx
    simp only [hxdef, inner_sub_right, inner_smul_right, hjj, hjt', inner_zero_right] at h1
    simpa using h1
  have hle := eig_le_of_orth hR t hα
  rw [ht] at hle
  linarith

lemma exists_top [Nonempty ι] : ∃ t, ∀ j, (sq_psd F).isHermitian.eigenvalues j ≤ (sq_psd F).isHermitian.eigenvalues t :=
  Finite.exists_max _

/-- **The top eigenvalue is `1`**: the step fixes `√m`. -/
lemma top_eq_one [Nonempty ι] (hR : F.Ramanujan) (hk : F.kappa < 1) {t : ι}
    (ht : ∀ j, (sq_psd F).isHermitian.eigenvalues j ≤ (sq_psd F).isHermitian.eigenvalues t) :
    (sq_psd F).isHermitian.eigenvalues t = 1 := by
  rcases eig_one_or_le hR t with h | h
  · exact h
  exfalso
  have hn := norm_op_eq (sq_psd F) ht
  have h1 := (op (sq F)).le_opNorm (vac F)
  rw [op_sq_vac, hn] at h1
  have hv : 0 < ‖vac F‖ := norm_pos_iff.mpr (vac_ne_zero F)
  nlinarith

/-- **Every other eigenvalue is at most `κ`.** -/
lemma others_le [Nonempty ι] (hR : F.Ramanujan) (hk : F.kappa < 1) {t : ι}
    (ht : ∀ j, (sq_psd F).isHermitian.eigenvalues j ≤ (sq_psd F).isHermitian.eigenvalues t) {j : ι}
    (hjt : j ≠ t) : (sq_psd F).isHermitian.eigenvalues j ≤ F.kappa := by
  rcases eig_one_or_le hR j with h | h
  · exact (eig_one_unique hR hk hjt h (top_eq_one hR hk ht)).elim
  · exact h

end Eigen

section Spectrum

variable {F}

/-- **The class spectrum**: the eigenvalues of the squared averaged half-step, its top the vacuum `√m`. -/
def classSpectrum [Nonempty ι] (hR : F.Ramanujan) (hk : F.kappa < 1) : Spectrum ι where
  lam := (sq_psd F).isHermitian.eigenvalues
  nonneg := (sq_psd F).eigenvalues_nonneg
  top := Classical.choose (exists_top (F := F))
  top_pos := by rw [top_eq_one hR hk (Classical.choose_spec (exists_top (F := F)))]; norm_num
  le_top := Classical.choose_spec (exists_top (F := F))

variable [Nonempty ι] (hR : F.Ramanujan) (hk : F.kappa < 1)

theorem classSpectrum_top : (classSpectrum hR hk).lam (classSpectrum hR hk).top = 1 :=
  top_eq_one hR hk (Classical.choose_spec (exists_top (F := F)))

/-- **The gap**: every excited level is at most `κ` times the top. -/
theorem classSpectrum_gap (i : ι) (hi : i ≠ (classSpectrum hR hk).top) :
    (classSpectrum hR hk).lam i ≤ F.kappa * (classSpectrum hR hk).lam (classSpectrum hR hk).top := by
  rw [classSpectrum_top, mul_one]
  exact others_le hR hk (Classical.choose_spec (exists_top (F := F))) hi

/-- **The count**: at every threshold at most `card − 1` excited levels. -/
theorem classSpectrum_count (t : ℝ) :
    (LevelCount.count (classSpectrum hR hk) t : ℝ) ≤ (Fintype.card ι : ℝ) - 1 := by
  have h1 : LevelCount.count (classSpectrum hR hk) t ≤ (Finset.univ.erase (classSpectrum hR hk).top).card :=
    Finset.card_filter_le _ _
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at h1
  have hc : 1 ≤ Fintype.card ι := Fintype.card_pos
  have : (LevelCount.count (classSpectrum hR hk) t : ℝ) ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) := by exact_mod_cast h1
  rwa [Nat.cast_sub hc, Nat.cast_one] at this

/-- **The count door on the class walk**: the excited weight at the period `n` is at most `(card − 1) κⁿ/(1 − e^{−n})`. -/
theorem classSpectrum_excited (hk0 : 0 < F.kappa) {n : ℕ} (hn : 0 < n) :
    LevelCount.excited (classSpectrum hR hk) n ≤
      ((Fintype.card ι : ℝ) - 1) * F.kappa ^ n / (1 - Real.exp (-(n : ℝ))) := by
  have hgap : ∀ i, i ≠ (classSpectrum hR hk).top →
      (classSpectrum hR hk).lam i ≤ Real.exp (-(-Real.log F.kappa)) * (classSpectrum hR hk).lam (classSpectrum hR hk).top := by
    intro i hi
    rw [neg_neg, Real.exp_log hk0]
    exact classSpectrum_gap hR hk i hi
  have hcount : ∀ k : ℕ, (LevelCount.count (classSpectrum hR hk) (-Real.log F.kappa + ((k : ℝ) + 1) * 1) : ℝ) ≤
      ((Fintype.card ι : ℝ) - 1) * Real.exp (0 * (((k : ℝ) + 1) * 1)) := by
    intro k
    have := classSpectrum_count hR hk (-Real.log F.kappa + ((k : ℝ) + 1) * 1)
    simpa using this
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h := LevelCount.excited_le_of_count (classSpectrum hR hk) (t₀ := -Real.log F.kappa) (δ := 1)
    (A := (Fintype.card ι : ℝ) - 1) (b := 0) one_pos hgap hcount hn hnR
  have e1 : Real.exp (-((n : ℝ) * -Real.log F.kappa)) = F.kappa ^ n := by
    rw [show -((n : ℝ) * -Real.log F.kappa) = (n : ℝ) * Real.log F.kappa by ring, Real.exp_nat_mul,
      Real.exp_log hk0]
  rw [zero_mul, Real.exp_zero, mul_one, e1, show ((n : ℝ) - 0) * 1 = (n : ℝ) by ring] at h
  exact h

/-- **The defect of the class walk at the period `n`** is at most twice the excited weight. -/
theorem classSpectrum_p (hk0 : 0 < F.kappa) {n : ℕ} (hn : 0 < n) :
    (classSpectrum hR hk).p n ≤ 2 * (((Fintype.card ι : ℝ) - 1) * F.kappa ^ n / (1 - Real.exp (-(n : ℝ)))) :=
  (LevelCount.p_le_two_excited _ n).trans (by linarith [classSpectrum_excited hR hk hk0 hn])

end Spectrum

/-! ### From 3 to 5 -/

/-- **The composite of two class steps with the same masses contracts by the product**: from `κ_G` then `κ_F`. -/
theorem composite_contracts {F G : HalfStepFamily ι} (hv : vac F = vac G) (hF : F.Ramanujan) (hG : G.Ramanujan)
    (x : EuclideanSpace ℂ ι) (hx : ⟪vac F, x⟫_ℂ = 0) :
    ‖op (sym F) (op (sym G) x)‖ ^ 2 ≤ F.kappa * G.kappa * ‖x‖ ^ 2 := by
  have hGx : ⟪vac G, op (sym G) x⟫_ℂ = 0 := by
    have hs : ⟪op (sym G) (vac G), x⟫_ℂ = ⟪vac G, op (sym G) x⟫_ℂ :=
      (op_isSymmetric (sym_hermitian G)) (vac G) x
    rw [← hs, op_sym_vac, ← hv, hx]
  have h1 := sym_contracts F hF (op (sym G) x) (by rw [hv]; exact hGx)
  have h2 := sym_contracts G hG x (by rw [← hv]; exact hx)
  have hk : 0 ≤ F.kappa := F.kappa_nonneg
  calc ‖op (sym F) (op (sym G) x)‖ ^ 2 ≤ F.kappa * ‖op (sym G) x‖ ^ 2 := h1
    _ ≤ F.kappa * (G.kappa * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left h2 hk
    _ = F.kappa * G.kappa * ‖x‖ ^ 2 := by ring

/-! ### At level 167: strong `q = 3` (degree 4) and weak `q = 5` (degree 6) -/

theorem kappa_three : level167_three.kappa = 3 / 4 := by
  norm_num [HalfStepFamily.kappa, level167_three]

theorem kappa_five : level167q5.kappa = 5 / 9 := by
  norm_num [HalfStepFamily.kappa, level167q5]

/-- The strong class spectrum: `T₃(167)`, degree 4. -/
def strongSpectrum : Spectrum (Fin 15) :=
  classSpectrum level167_three_ramanujan (by rw [kappa_three]; norm_num)

/-- The weak class spectrum: `T₅(167)`, degree 6. -/
def weakSpectrum : Spectrum (Fin 15) :=
  classSpectrum level167q5_ramanujan (by rw [kappa_five]; norm_num)

/-- **Strong**: the defect of the degree-4 class walk at the period `n` is at most `28 (3/4)ⁿ/(1 − e^{−n})`. -/
theorem strong_p {n : ℕ} (hn : 0 < n) :
    strongSpectrum.p n ≤ 2 * (14 * (3 / 4 : ℝ) ^ n / (1 - Real.exp (-(n : ℝ)))) := by
  have h := classSpectrum_p level167_three_ramanujan (by rw [kappa_three]; norm_num)
    (by rw [kappa_three]; norm_num) hn
  calc strongSpectrum.p n ≤ _ := h
    _ = 2 * (14 * (3 / 4 : ℝ) ^ n / (1 - Real.exp (-(n : ℝ)))) := by
      rw [kappa_three, Fintype.card_fin]; norm_num

/-- **Weak**: the defect of the degree-6 class walk at the period `n` is at most `28 (5/9)ⁿ/(1 − e^{−n})`. -/
theorem weak_p {n : ℕ} (hn : 0 < n) :
    weakSpectrum.p n ≤ 2 * (14 * (5 / 9 : ℝ) ^ n / (1 - Real.exp (-(n : ℝ)))) := by
  have h := classSpectrum_p level167q5_ramanujan (by rw [kappa_five]; norm_num)
    (by rw [kappa_five]; norm_num) hn
  calc weakSpectrum.p n ≤ _ := h
    _ = 2 * (14 * (5 / 9 : ℝ) ^ n / (1 - Real.exp (-(n : ℝ)))) := by
      rw [kappa_five, Fintype.card_fin]; norm_num

/-- **From 3 to 5**: the composite strong-then-weak step (the walk of `T₃ T₅ = T₁₅`) contracts off `√m` by `5/12`. -/
theorem strong_weak_composite (x : EuclideanSpace ℂ (Fin 15)) (hx : ⟪vac level167_three, x⟫_ℂ = 0) :
    ‖op (sym level167_three) (op (sym level167q5) x)‖ ^ 2 ≤ 5 / 12 * ‖x‖ ^ 2 := by
  have h := composite_contracts (F := level167_three) (G := level167q5) rfl level167_three_ramanujan
    level167q5_ramanujan x hx
  rw [kappa_three, kappa_five] at h
  linarith

end YangMills.ClassCount
