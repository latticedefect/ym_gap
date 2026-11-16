import Mathlib
import YMGap.UnitaryCommutant

/-!
# `SU(d)` as a gauge group, and the letter for it (2026-11-16)

`YMGap/UnitaryCommutant.lean` proves Schur's lemma (`ScalarCommutant`) for a gauge group that contains every
unitary matrix up to a nonzero scalar, and from it the letter and the plaquette letter for `U(d)` with no
hypothesis. `U(d)` is not a simple group, and the submission's main theorem assumes `G.Simple`. This file does the
same for `SU(d)`.

## What is here

* **`exists_scalar_det_one`**: every unitary matrix `U` of size `n + 1` has a scalar `c` of modulus one with
  `det (c • U) = 1`: an `(n + 1)`-th root of the inverse of the determinant.
* `suSubgroup n`, `mem_suSubgroup`, `isClosed_suSubgroup`: the unitary matrices of determinant one, a closed
  subgroup of `U(n + 1)`. `suGauge n`: `SU(n + 1)` as a gauge group of the submission's type, in its defining
  representation.
* **`scalarCommutant_suGauge`**: only the scalars commute with `SU(d)`.
* **`kinetic_entry_su`**, **`kin_plaquette_su`**: for `SU(d)`, every matrix entry of a link is an eigenfunction of
  the one-link kinetic step with eigenvalue `letter β` relative to the vacuum, and on a torus of side at least two
  a spatial plaquette is a letter of weight `letter β ^ 4` of the kinetic kernel. No hypothesis on the
  representation.

## What is not here

That `suGauge n` satisfies the submission's `G.Simple` for `n ≥ 1` (a statement about its Lie algebra,
`YM/Gauge/Lie.lean`). So this file does not yet place the letter under the hypotheses of the submission's main
theorem; it removes the representation-theoretic hypothesis for the group that theorem is about.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.SpecialUnitary

open YM YangMills.LatticeLetter YangMills.PlaquetteLetter YangMills.UnitaryCommutant MeasureTheory

/-! ### A unitary matrix is a scalar times one of determinant one -/

/-- **Every unitary matrix is a scalar of modulus one times a unitary matrix of determinant one.** -/
theorem exists_scalar_det_one (n : ℕ) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
    ∃ c : ℂ, c ≠ 0 ∧ c * star c = 1 ∧ (c • U).det = 1 := by
  have hUU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hδ : U.det * star U.det = 1 := by
    have h := congrArg Matrix.det hUU
    rwa [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, Matrix.det_one] at h
  have hδ0 : U.det ≠ 0 := left_ne_zero_of_mul_eq_one hδ
  have hδN : Complex.normSq U.det = 1 := by
    rw [Complex.star_def, Complex.mul_conj] at hδ
    exact_mod_cast hδ
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (U.det)⁻¹ (Nat.succ_pos n)
  have hN : Complex.normSq c ^ (n + 1) = 1 := by
    rw [← map_pow, hc, map_inv₀, hδN, inv_one]
  have hN1 : Complex.normSq c = 1 :=
    (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg c) (Nat.succ_ne_zero n)).mp hN
  have hcc : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, hN1]
    simp
  refine ⟨c, left_ne_zero_of_mul_eq_one hcc, hcc, ?_⟩
  rw [Matrix.det_smul, Fintype.card_fin, hc]
  exact inv_mul_cancel₀ hδ0

/-! ### The gauge group `SU(d)` -/

/-- The unitary matrices of determinant one, as a subgroup of `U(n + 1)`. -/
def suSubgroup (n : ℕ) : Subgroup (GaugeU n) :=
  (Matrix.detMonoidHom.comp (Matrix.unitaryGroup (Fin (n + 1)) ℂ).subtype).ker

lemma mem_suSubgroup (n : ℕ) (U : GaugeU n) :
    U ∈ suSubgroup n ↔ (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).det = 1 :=
  MonoidHom.mem_ker

lemma isClosed_suSubgroup (n : ℕ) : IsClosed (suSubgroup n : Set (GaugeU n)) := by
  have hc : Continuous fun U : GaugeU n => (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).det :=
    continuous_subtype_val.matrix_det
  have he : (suSubgroup n : Set (GaugeU n)) =
      (fun U : GaugeU n => (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).det) ⁻¹' {1} := by
    ext U
    exact mem_suSubgroup n U
  rw [he]
  exact isClosed_singleton.preimage hc

/-- The gauge group `SU(n + 1)` in its defining representation. -/
def suGauge (n : ℕ) : Gauge where
  n := n
  imageGroup := suSubgroup n
  closed_imageGroup := isClosed_suSubgroup n

/-- Every unitary matrix is a nonzero scalar multiple of an element of `SU(d)`. -/
lemma su_projectively_full (n : ℕ) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ g : (suGauge n).El, (suGauge n).mat g = c • U := by
  obtain ⟨c, hc0, hcc, hdet⟩ := exists_scalar_det_one n U hU
  have hV : c • U ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mem_unitaryGroup_iff.mp hU, smul_smul, hcc, one_smul]
  exact ⟨c, hc0, ⟨⟨c • U, hV⟩, (mem_suSubgroup n _).mpr hdet⟩, rfl⟩

/-- **Only the scalars commute with `SU(d)`.** -/
theorem scalarCommutant_suGauge (n : ℕ) : ScalarCommutant (suGauge n) :=
  scalarCommutant_of_projectively_full _ (su_projectively_full n)

/-! ### The letter for `SU(d)`, without a hypothesis -/

/-- **For `SU(d)`, every matrix entry of a link is an eigenfunction of the one-link kinetic step**, with eigenvalue
`letter β` relative to the vacuum. -/
theorem kinetic_entry_su (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) (h : (suGauge n).El) (i j : Fin (suGauge n).repDim) :
    ∫ g, (linkWeight (suGauge n) β (h * g⁻¹) : ℂ) * (suGauge n).mat g i j ∂(suGauge n).probHaar =
      ((linkZ (suGauge n) β * letter (suGauge n) β : ℝ) : ℂ) * (suGauge n).mat h i j :=
  kinetic_entry _ (scalarCommutant_suGauge n) hβ h i j

open YM.Lattice YM.Slice in
/-- **For `SU(d)` on a torus of side at least two, a spatial plaquette is a letter of weight `letter⁴`** of the
kinetic kernel. -/
theorem kin_plaquette_su (d : ℕ) {n : Side} (a : Axis) {β : ℝ} (hβ : 0 ≤ β) (hn : 1 < n.val)
    (X : Leaf (suGauge d) a n) (f : SmallFace a n) :
    ∫ Y, kin (suGauge d) a β X Y * ((suGauge d).mat (smallLoop a Y f)).trace ∂(trans n (suGauge d) a) =
      (linkZ (suGauge d) β : ℂ) ^ Fintype.card (Tile a n) * (letter (suGauge d) β : ℂ) ^ 4 *
        ((suGauge d).mat (smallLoop a X f)).trace :=
  kin_plaquette _ a (scalarCommutant_suGauge d) hβ hn X f

end YangMills.SpecialUnitary
