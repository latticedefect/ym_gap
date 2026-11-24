import YMGap.SU3Group
import YMGap.StiffnessConnected

/-!
# `SU(3)` is connected: every element is `exp Z · exp Y` in `su(3)` (2026-11-24)

Tom, 2026-11-24: "is this all wired up?"; "Yes, both". `SU3Group` made `SU(3)` a simple `GaugeGroup`; its one door sat on
`MixingExponent.MixingByGroup`, which `SO3Defect.not_mixingByGroup` refutes. The live doors are asked of the simple
*connected* groups (`ConnectedStart.ConnectedGroup`), so `SU(3)` needs to be connected. Nothing in the record proved any
group connected; Mathlib has no spectral theorem for unitary matrices at this pin.

## What is here

1. **A shift off `−1`** (`exists_unit_shift`): for every `3 × 3` matrix `U` there is `z` on the unit circle with
   `det(zU + 1) ≠ 0` (`det(X U + 1)` is a nonzero cubic in `X`, so one of `1, −1, i, −i` is not a root).
2. **The Cayley transform** (`cay V = (V − 1)(V + 1)⁻¹`). For a unitary `V` with `V + 1` invertible it is
   skew-Hermitian (`cay_skew`) and `(1 − X) V = 1 + X` (`one_sub_cay_mul`).
3. **The logarithm.** `cayley_scalar`: `(1 − is) e^{2i arctan s} = 1 + is`. `conj_diag_eq`: on the eigenframe of the
   Hermitian `−iX` (the spectral theorem), `V = W diag(e^{2i arctan sₖ}) W*`.
4. **`exists_exp_mul_exp`**: every `U ∈ SU(3)` is `exp Z · exp Y` with `Z`, `Y` traceless skew-Hermitian: `U = exp Y₀`
   with `Y₀` skew-Hermitian, `det U = 1` makes `tr Y₀ = 3w` with `e^{3w} = 1`, and `U = exp(diag(w, w, −2w)) ·
   exp(Y₀ − w)`.
5. **`isPathConnected₃`**: `t ↦ exp(tZ) exp(tY)` is a path in `SU(3)` from `1` to `U`; **`connected₃ :
   ConnectedGroup gauge₃`**.
6. **On the routes.** **`jointExistenceWithGapAt₃_of_connected`**: the connected terminal asks
   `JointExistenceWithGapAt gauge₃`. **`mixingByConnectedGroup_at₃`**: the door
   `StiffnessConnected.MixingByConnectedGroup` has a witness at `SU(3)`, and it is never the heat-kernel model's scale
   at the matched start (`SU3Group.not_mixingLengthAt_matched₃`).

Standard axioms (checked 2026-11-24).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

noncomputable section

namespace YangMills.SU3Connected

open Matrix NormedSpace Polynomial
open scoped Matrix.Norms.Frobenius
open YangMills.SU3Group (M3 det_exp_skew G₃ gauge₃ isSimple₃ mem_lie_iff)
open YangMills.SpecialUnitary

lemma det_shift_eval (U : M3) (z : ℂ) :
    Polynomial.eval z (det ((X : ℂ[X]) • U.map C + (1 : M3).map C)) = (z • U + 1).det := by
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.one_apply]
  split_ifs <;> simp [mul_comm]

theorem exists_unit_shift (U : M3) : ∃ z : ℂ, ‖z‖ = 1 ∧ (z • U + 1).det ≠ 0 := by
  classical
  obtain ⟨q, hq⟩ : ∃ q : ℂ[X], q = det ((X : ℂ[X]) • U.map C + (1 : M3).map C) := ⟨_, rfl⟩
  have hq0 : q ≠ 0 := by
    intro h
    have := coeff_det_X_add_C_zero U (1 : M3)
    rw [← hq, h, coeff_zero, det_one] at this
    exact zero_ne_one this
  have hdeg : q.natDegree ≤ 3 := by
    have := natDegree_det_X_add_C_le U (1 : M3)
    rw [← hq, Fintype.card_fin] at this
    exact this
  by_contra hall
  push Not at hall
  have hroot : ∀ z : ℂ, ‖z‖ = 1 → z ∈ q.roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, mem_roots hq0, IsRoot, hq, det_shift_eval]
    exact hall z hz
  have hsub : ({1, -1, Complex.I, -Complex.I} : Finset ℂ) ⊆ q.roots.toFinset := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> exact hroot _ (by simp)
  have hcard4 : ({1, -1, Complex.I, -Complex.I} : Finset ℂ).card = 4 := by
    have h1 : (1 : ℂ) ≠ -1 := by norm_num
    have h2 : (1 : ℂ) ≠ Complex.I := by intro h; have := congrArg Complex.im h; simp at this
    have h3 : (1 : ℂ) ≠ -Complex.I := by intro h; have := congrArg Complex.im h; simp at this
    have h4 : (-1 : ℂ) ≠ Complex.I := by intro h; have := congrArg Complex.im h; simp at this
    have h5 : (-1 : ℂ) ≠ -Complex.I := by intro h; have := congrArg Complex.im h; simp at this
    have h6 : Complex.I ≠ -Complex.I := by intro h; have := congrArg Complex.im h; simp at this; norm_num at this
    rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3]), Finset.card_insert_of_notMem (by simp [h4, h5]),
      Finset.card_insert_of_notMem (by simp [h6]), Finset.card_singleton]
  have := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ((card_roots' q).trans hdeg))
  rw [hcard4] at this
  omega


/-- `(1 + is)/(1 − is) = e^{2i arctan s}`, as `(1 − is) e^{2i arctan s} = 1 + is`. -/
lemma cayley_scalar (s : ℝ) :
    (1 - Complex.I * s) * Complex.exp (Complex.I * (2 * Real.arctan s)) = 1 + Complex.I * s := by
  set θ := Real.arctan s with hθ
  have hc : 0 < Real.cos θ := Real.cos_arctan_pos s
  have ht : Real.tan θ = s := Real.tan_arctan s
  have hs : (s : ℂ) = (Real.sin θ : ℂ) / (Real.cos θ : ℂ) := by
    rw [← ht, Real.tan_eq_sin_div_cos]; push_cast; ring
  have hcne : (Real.cos θ : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [hs, show Complex.I * (2 * (θ : ℂ)) = (2 * θ : ℝ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
  field_simp
  push_cast
  rw [Complex.cos_two_mul, Complex.sin_two_mul]
  have hsc := Complex.sin_sq_add_cos_sq (θ : ℂ)
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at *
  linear_combination (2 * (Real.cos θ : ℂ)) * hsc + (-2 * (Real.cos θ : ℂ) * (Real.sin θ : ℂ) ^ 2) * Complex.I_sq


section cayley
variable {V : M3} (hVu : star V * V = 1) (hVu' : V * star V = 1) (hA : IsUnit (V + 1).det)
include hA

lemma comm_inv {B : M3} (hB : B * (V + 1) = (V + 1) * B) : B * (V + 1)⁻¹ = (V + 1)⁻¹ * B := by
  have h1 := Matrix.nonsing_inv_mul (V + 1) hA
  have h2 := Matrix.mul_nonsing_inv (V + 1) hA
  calc B * (V + 1)⁻¹ = ((V + 1)⁻¹ * (V + 1)) * B * (V + 1)⁻¹ := by rw [h1, one_mul]
    _ = (V + 1)⁻¹ * (B * (V + 1)) * (V + 1)⁻¹ := by rw [hB]; simp only [Matrix.mul_assoc]
    _ = (V + 1)⁻¹ * B * ((V + 1) * (V + 1)⁻¹) := by simp only [Matrix.mul_assoc]
    _ = (V + 1)⁻¹ * B := by rw [h2, mul_one]

/-- The Cayley transform. -/
noncomputable def cay (V : M3) : M3 := (V - 1) * (V + 1)⁻¹

lemma cay_eq : cay V = (V + 1)⁻¹ * (V - 1) := by
  unfold cay
  exact comm_inv hA (by simp [mul_add, add_mul, sub_mul, mul_sub]; abel)

lemma cancel_left {M N : M3} (h : (V + 1) * M = (V + 1) * N) : M = N := by
  have h1 := Matrix.nonsing_inv_mul (V + 1) hA
  calc M = (V + 1)⁻¹ * ((V + 1) * M) := by rw [← Matrix.mul_assoc, h1, one_mul]
    _ = (V + 1)⁻¹ * ((V + 1) * N) := by rw [h]
    _ = N := by rw [← Matrix.mul_assoc, h1, one_mul]

/-- `(1 − X) V = 1 + X`. -/
lemma one_sub_cay_mul : (1 - cay V) * V = 1 + cay V := by
  apply cancel_left hA
  have h2 := Matrix.mul_nonsing_inv (V + 1) hA
  have hX : (V + 1) * cay V = V - 1 := by rw [cay_eq hA, ← Matrix.mul_assoc, h2, one_mul]
  rw [← Matrix.mul_assoc, mul_sub, mul_one, hX, mul_add, mul_one, hX]
  noncomm_ring

omit hA in
include hVu hVu' in
lemma star_comm : star V * (V + 1) = (V + 1) * star V := by
  rw [mul_add, add_mul, hVu, hVu', mul_one, one_mul]

include hVu hVu' in
/-- **The Cayley transform of a unitary is skew-Hermitian.** -/
lemma cay_skew : star (cay V) = -cay V := by
  have hsA : IsUnit (star (V + 1)).det := by
    rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose]; exact hA.star
  have h2 := Matrix.mul_nonsing_inv (V + 1) hA
  have hX : (V + 1) * cay V = V - 1 := by rw [cay_eq hA, ← Matrix.mul_assoc, h2, one_mul]
  have hst : star (cay V) * star (V + 1) = star V - 1 := by
    rw [← star_mul, hX, star_sub, star_one]
  have hneg : (-cay V) * star (V + 1) = star V - 1 := by
    have hs1 : star (V + 1) = star V * (V + 1) := by rw [star_add, star_one, mul_add, hVu, mul_one, add_comm]
    rw [hs1]
    unfold cay
    have hc := comm_inv hA (star_comm hVu hVu')
    calc -((V - 1) * (V + 1)⁻¹) * (star V * (V + 1))
        = -((V - 1) * ((V + 1)⁻¹ * star V) * (V + 1)) := by simp only [Matrix.mul_assoc, neg_mul]
      _ = -((V - 1) * (star V * (V + 1)⁻¹) * (V + 1)) := by rw [hc]
      _ = -((V - 1) * star V * ((V + 1)⁻¹ * (V + 1))) := by simp only [Matrix.mul_assoc]
      _ = star V - 1 := by
          rw [Matrix.nonsing_inv_mul _ hA, mul_one, sub_mul, hVu', one_mul]; abel
  have h1 := Matrix.mul_nonsing_inv (star (V + 1)) hsA
  calc star (cay V) = star (cay V) * star (V + 1) * (star (V + 1))⁻¹ := by
        rw [Matrix.mul_assoc, h1, mul_one]
    _ = (-cay V) * star (V + 1) * (star (V + 1))⁻¹ := by rw [hst, hneg]
    _ = -cay V := by rw [Matrix.mul_assoc, h1, mul_one]

end cayley


lemma smul_one_eq_diag (c : ℂ) : c • (1 : M3) = diagonal fun _ => c := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, diagonal_apply, h]

lemma exp_diag (d : Fin (2 + 1) → ℂ) : exp (diagonal d) = diagonal fun i => Complex.exp (d i) := by
  rw [Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.exp_def, Complex.exp_eq_exp_ℂ]

lemma exp_smul_one (c : ℂ) : exp (c • (1 : M3)) = Complex.exp c • (1 : M3) := by
  rw [smul_one_eq_diag, exp_diag, smul_one_eq_diag]

/-- A diagonal matrix with entries `e^{x}` on a unitary frame, read back. -/
lemma conj_diag_eq {W : M3} (hW : W * star W = 1) (hW' : star W * W = 1) {V : M3} {s : Fin (2 + 1) → ℝ}
    (key : (1 - W * diagonal (fun i => Complex.I * (s i : ℂ)) * star W) * V =
      1 + W * diagonal (fun i => Complex.I * (s i : ℂ)) * star W)
    {e : Fin (2 + 1) → ℂ} (he : ∀ i, (1 - Complex.I * (s i : ℂ)) * e i = 1 + Complex.I * (s i : ℂ)) :
    V = W * diagonal e * star W := by
  set D := diagonal (fun i => Complex.I * (s i : ℂ))
  set V' := star W * V * W with hV'
  have hV : V = W * V' * star W := by
    rw [hV']; simp only [← Matrix.mul_assoc, hW, one_mul]; rw [Matrix.mul_assoc, hW, mul_one]
  have hc : (1 - D) * V' = 1 + D := by
    have := congrArg (fun M => star W * M * W) key
    have e1 : star W * ((1 - W * D * star W) * V) * W = (1 - D) * V' := by
      rw [hV']
      simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star W) W, hW', one_mul]
    have e2 : star W * (1 + W * D * star W) * W = 1 + D := by
      simp only [add_mul, mul_add, one_mul, mul_one, Matrix.mul_assoc]
      rw [hW', ← Matrix.mul_assoc (star W) W, hW', one_mul, mul_one]
    rw [e1, e2] at this
    exact this
  have hV'e : V' = diagonal e := by
    ext i j
    have hij := congrFun (congrFun hc i) j
    have hd : (1 - D) = diagonal (fun i => 1 - Complex.I * (s i : ℂ)) := by
      ext a b; by_cases h : a = b <;> simp [D, diagonal_apply, Matrix.one_apply, h]
    rw [hd, Matrix.diagonal_mul] at hij
    have hne : (1 - Complex.I * (s i : ℂ)) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this
    by_cases h : i = j
    · subst h
      simp [D, diagonal_apply] at hij
      simp only [diagonal_apply_eq]
      have := he i
      calc V' i i = (1 - Complex.I * (s i : ℂ)) * V' i i / (1 - Complex.I * (s i : ℂ)) := by field_simp
        _ = (1 + Complex.I * (s i : ℂ)) / (1 - Complex.I * (s i : ℂ)) := by rw [hij]
        _ = e i := by rw [← this]; field_simp
    · simp [D, diagonal_apply, h] at hij
      simp [diagonal_apply, h]
      rcases hij with h1 | h1
      · exact absurd h1 hne
      · exact h1
  rw [hV, hV'e]


/-- **Every element of `SU(3)` is `exp Z · exp Y` with `Z`, `Y` traceless skew-Hermitian.** -/
theorem exists_exp_mul_exp {U : M3} (hUs : star U * U = 1) (hUs' : U * star U = 1) (hdet : U.det = 1) :
    ∃ Z Y : M3, (star Z = -Z ∧ Z.trace = 0) ∧ (star Y = -Y ∧ Y.trace = 0) ∧ exp Z * exp Y = U := by
  classical
  obtain ⟨z, hz1, hzdet⟩ := exists_unit_shift U
  have hzz : star z * z = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hz1]; norm_num
  have hzz' : z * star z = 1 := by rw [mul_comm]; exact hzz
  set V : M3 := z • U with hVdef
  have hVu : star V * V = 1 := by
    rw [hVdef, star_smul, smul_mul_smul_comm, hzz, hUs, one_smul]
  have hVu' : V * star V = 1 := by
    rw [hVdef, star_smul, smul_mul_smul_comm, hzz', hUs', one_smul]
  have hA : IsUnit (V + 1).det := isUnit_iff_ne_zero.mpr hzdet
  have hXs : star (cay V) = -cay V := cay_skew hVu hVu' hA
  have key : (1 - cay V) * V = 1 + cay V := one_sub_cay_mul hA
  set H : M3 := (-Complex.I) • cay V with hH
  have hHerm : H.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hH, Matrix.conjTranspose_smul, ← Matrix.star_eq_conjTranspose, hXs]
    simp [smul_neg]
  have hXH : cay V = Complex.I • H := by rw [hH, smul_smul]; simp
  have hs := hHerm.spectral_theorem
  set W : M3 := (hHerm.eigenvectorUnitary : M3) with hWdef
  have hW : W * star W = 1 := Matrix.mem_unitaryGroup_iff.mp hHerm.eigenvectorUnitary.2
  have hW' : star W * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hHerm.eigenvectorUnitary.2
  set s : Fin (2 + 1) → ℝ := hHerm.eigenvalues with hsdef
  have hD : Complex.I • diagonal (RCLike.ofReal ∘ s) = diagonal (fun i => Complex.I * (s i : ℂ)) := by
    ext i j; by_cases h : i = j <;> simp [diagonal, h]
  have hs' : H = W * diagonal (RCLike.ofReal ∘ s) * star W := hs
  have hX2 : cay V = W * diagonal (fun i => Complex.I * (s i : ℂ)) * star W := by
    rw [hXH, hs', ← smul_mul_assoc, ← mul_smul_comm, hD]
  rw [hX2] at key
  have hV := conj_diag_eq hW hW' key (e := fun i => Complex.exp (Complex.I * (2 * Real.arctan (s i))))
    (fun i => by simpa using cayley_scalar (s i))
  -- U from V
  set α : ℝ := Complex.arg z
  have hzexp : z = Complex.exp (α * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hz1] at this; simpa using this.symm
  have hstz : star z = Complex.exp (-(α * Complex.I)) := by
    rw [hzexp, Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_ofReal]
  set d : Fin (2 + 1) → ℂ := fun i => Complex.I * ((2 * Real.arctan (s i) - α : ℝ) : ℂ) with hddef
  have hU1 : U = star z • V := by rw [hVdef, smul_smul, hzz, one_smul]
  have hUe : U = W * diagonal (fun i => Complex.exp (d i)) * star W := by
    rw [hU1, hV]
    have : star z • diagonal (fun i => Complex.exp (Complex.I * (2 * Real.arctan (s i)))) =
        diagonal (fun i => Complex.exp (d i)) := by
      ext i j
      by_cases h : i = j
      · subst h; simp only [Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul, hstz, hddef, ← Complex.exp_add]
        congr 1; push_cast; ring
      · simp [diagonal_apply, h]
    rw [← this]; simp [Matrix.mul_smul, Matrix.smul_mul]
  set Y : M3 := W * diagonal d * star W with hYdef
  have hinv : W⁻¹ = star W := Matrix.inv_eq_right_inv hW
  have hunit : IsUnit W := ⟨⟨W, star W, hW, hW'⟩, rfl⟩
  have hexpY : exp Y = U := by
    rw [hYdef, ← hinv, Matrix.exp_conj _ _ hunit, exp_diag, hinv, ← hUe]
  have hdstar : ∀ i, star (d i) = -d i := by
    intro i
    simp only [hddef, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hYs : star Y = -Y := by
    rw [hYdef, star_mul, star_mul, star_star, Matrix.star_eq_conjTranspose (diagonal d),
      Matrix.diagonal_conjTranspose]
    have : star d = -d := funext fun i => hdstar i
    have hneg : diagonal (-d) = -diagonal d := by
      ext i j; by_cases h : i = j <;> simp [diagonal_apply, h]
    rw [this, hneg, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc]
  have htrY : Y.trace = ∑ i, d i := by
    rw [hYdef, Matrix.trace_mul_cycle, hW', one_mul, Matrix.trace_diagonal]
  have hexptr : Complex.exp Y.trace = 1 := by
    rw [← det_exp_skew hYs, hexpY, hdet]
  set w : ℂ := Y.trace / 3 with hwdef
  have hws : star w = -w := by
    rw [hwdef, htrY, star_div₀, star_sum]
    simp only [hdstar, Finset.sum_neg_distrib]
    norm_num; ring
  have h3w : 3 * w = Y.trace := by rw [hwdef]; ring
  refine ⟨diagonal ![w, w, -2 * w], Y - w • 1, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    ext i j
    by_cases h : i = j
    · subst h; fin_cases i <;> simp [hws]
    · simp [diagonal_apply, h]
  · rw [Matrix.trace_diagonal, Fin.sum_univ_three]; simp; ring
  · rw [star_sub, hYs, star_smul, star_one, hws]; simp [neg_smul]; abel
  · rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]; simp [h3w.symm]; ring
  · have hcomm : Commute Y ((-w) • (1 : M3)) := (Commute.one_right Y).smul_right _
    rw [sub_eq_add_neg, ← neg_smul, Matrix.exp_add_of_commute _ _ hcomm, exp_smul_one, hexpY, exp_diag]
    have hm2 : Complex.exp (-2 * w) = Complex.exp w := by
      have h1 : Complex.exp (3 * w) = 1 := by rw [h3w]; exact hexptr
      have : Complex.exp (-2 * w) * Complex.exp (3 * w) = Complex.exp w := by
        rw [← Complex.exp_add]; ring_nf
      rw [h1, mul_one] at this; exact this
    have hdz : diagonal (fun i => Complex.exp (![w, w, -2 * w] i)) = Complex.exp w • (1 : M3) := by
      have hm2' : Complex.exp (-(2 * w)) = Complex.exp w := by rw [← neg_mul]; exact hm2
      rw [smul_one_eq_diag]; congr 1; funext i; fin_cases i <;> simp [hm2']
    rw [hdz, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul, ← Complex.exp_add]
    simp


/-! ## 5. The path -/

lemma continuous_exp_smul (A : M3) : Continuous fun t : ℝ => exp (t • A) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul_const A t).continuousAt

lemma star_smul_neg {A : M3} (h : star A = -A) (t : ℝ) : star (t • A) = -(t • A) := by
  rw [star_smul, h, star_trivial, smul_neg]

lemma exp_smul_mem {A : M3} (h : star A = -A) (t : ℝ) : exp (t • A) ∈ Matrix.unitaryGroup (Fin (2 + 1)) ℂ :=
  exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr (star_smul_neg h t))

lemma det_exp_smul {A : M3} (h : star A = -A) (htr : A.trace = 0) (t : ℝ) : (exp (t • A)).det = 1 := by
  rw [det_exp_skew (star_smul_neg h t), Matrix.trace_smul, htr, smul_zero, Complex.exp_zero]

/-- **`SU(3)` is path-connected.** -/
theorem isPathConnected₃ :
    IsPathConnected (suSubgroup 2 : Set (Matrix.unitaryGroup (Fin (2 + 1)) ℂ)) := by
  refine ⟨1, (suSubgroup 2).one_mem, fun y hy => ?_⟩
  have hys : star (y : M3) * (y : M3) = 1 := Matrix.mem_unitaryGroup_iff'.mp y.2
  have hys' : (y : M3) * star (y : M3) = 1 := Matrix.mem_unitaryGroup_iff.mp y.2
  have hyd : (y : M3).det = 1 := (mem_suSubgroup 2 y).mp hy
  obtain ⟨Z, Y, ⟨hZs, hZt⟩, ⟨hYs, hYt⟩, hZY⟩ := exists_exp_mul_exp hys hys' hyd
  let f : ℝ → M3 := fun t => exp (t • Z) * exp (t • Y)
  have hfm : ∀ t, f t ∈ Matrix.unitaryGroup (Fin (2 + 1)) ℂ := fun t =>
    Submonoid.mul_mem _ (exp_smul_mem hZs t) (exp_smul_mem hYs t)
  have hfd : ∀ t, (f t).det = 1 := fun t => by
    simp only [f, Matrix.det_mul, det_exp_smul hZs hZt, det_exp_smul hYs hYt, mul_one]
  have hfc : Continuous f := (continuous_exp_smul Z).mul (continuous_exp_smul Y)
  let γ : Path (1 : Matrix.unitaryGroup (Fin (2 + 1)) ℂ) y :=
    { toFun := fun t => ⟨f t, hfm t⟩
      continuous_toFun := (hfc.comp continuous_subtype_val).subtype_mk _
      source' := by ext1; simp [f]
      target' := by ext1; simp [f, hZY] }
  exact ⟨γ, fun t => (mem_suSubgroup 2 _).mpr (hfd t)⟩

/-- **`SU(3)` is connected.** -/
theorem connected₃ : ConnectedStart.ConnectedGroup gauge₃ := isPathConnected₃.isConnected

/-! ## 6. On the routes -/

/-- **The connected terminal at `SU(3)`**: `JointExistenceWithGapConnected` asks `JointExistenceWithGapAt gauge₃`. -/
theorem jointExistenceWithGapAt₃_of_connected (h : ConnectedStart.JointExistenceWithGapConnected) :
    ConnectedStart.JointExistenceWithGapAt gauge₃ :=
  h gauge₃ isSimple₃ connected₃

open YangMills.MixingExponent in
/-- **The door `MixingByConnectedGroup` at `SU(3)`**: its input there is a pair `(X, K)` with `MixingLengthAt gauge₃ X`,
and that `X` is never the heat-kernel model's scale `mixScale c d q_b` of a count at the matched start with a gain
`κ ≤ 3/16`. -/
theorem mixingByConnectedGroup_at₃ (h : StiffnessConnected.MixingByConnectedGroup) :
    ∃ (X : ℝ → ℝ) (K : ℝ), PinnedMixingAt gauge₃ X K ∧ MixingLengthAt gauge₃ X ∧
      ∀ {κ cs c d qb : ℝ} {c₀ : ℝ → ℝ}, 0 < κ → κ ≤ 3 / 16 → 0 ≤ cs → (∀ b, 0 ≤ b → 0 < c₀ b) →
        (∀ b, 0 ≤ b → (1 + κ * cs) / (κ * c₀ b) ≤ c * b + d) →
        (∀ ε : ℝ, 0 < ε → ∃ b₁ : ℝ, ∀ b, b₁ ≤ b → c₀ b ≤ (6 + ε) / b) → 0 < qb → qb < 1 →
        X ≠ HierarchicalDoor.mixScale c d qb := by
  obtain ⟨X, K, hP, hL⟩ := h gauge₃ isSimple₃ connected₃
  refine ⟨X, K, hP, hL, ?_⟩
  intro κ cs c d qb c₀ hκ hκ3 hcs hpos hcd hM hq0 hq1 hX
  exact SU3Group.not_mixingLengthAt_matched₃ hκ hκ3 hcs hpos hcd hM hq0 hq1 (hX ▸ hL)

end YangMills.SU3Connected
