import Mathlib
import YMGap.PlaquetteLetter

/-!
# Schur's lemma for the full unitary group: the letter without a hypothesis (2026-11-16)

`YMGap/LatticeLetter.lean` and `YMGap/PlaquetteLetter.lean` prove that the matrix entries of a link, and the trace
of a spatial plaquette, are eigenfunctions of the kinetic step with eigenvalues `letter β` and `letter β ^ 4`
relative to the vacuum, under the hypothesis `ScalarCommutant G`: only the scalars commute with the defining
representation. That hypothesis was proved only in dimension one.

It does not follow from the submission's `G.Simple`, which is a condition on the Lie algebra: a simple group can
sit in a reducible faithful representation. This file proves it for the gauge groups that contain every unitary
matrix up to a scalar, and in particular for the full unitary group `U(d)`.

## What is here

* `reflection k`, `reflection_mem`: the diagonal matrix with `−1` at `k` and `1` elsewhere is unitary.
  `perm_mem`: permutation matrices are unitary.
* **`scalar_of_commute_unitary`**: a matrix `A` with `U A = A U` for every unitary `U` is a scalar.
  Commuting with the reflections makes it diagonal; commuting with the transpositions makes the diagonal constant.
* **`scalarCommutant_of_projectively_full`**: if every unitary matrix is a nonzero scalar multiple of an element
  of the gauge group, then `ScalarCommutant G`. `scalarCommutant_of_full`: in particular if the gauge group is all
  of `U(d)`.
* `unitaryGauge n`: the gauge group `U(n + 1)`. **`scalarCommutant_unitaryGauge`**.
* **`kinetic_entry_unitary`**, **`kin_plaquette_unitary`**: the letter and the plaquette letter for `U(d)`, with no
  hypothesis on the representation.

## What is not here

`SU(d)` as a gauge group of the submission's type. It satisfies the hypothesis of
`scalarCommutant_of_projectively_full` (a unitary matrix is a `d`-th root of its determinant times a matrix of
determinant one), so the same results hold for it; the subgroup and the root are not set up here.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.UnitaryCommutant

open YM YangMills.LatticeLetter YangMills.PlaquetteLetter MeasureTheory

/-! ### Matrices that commute with every unitary matrix -/

section Abstract

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The reflection in the `k`-th coordinate: `−1` at `k`, `1` elsewhere. -/
def reflection (k : d) : Matrix d d ℂ := Matrix.diagonal fun i => if i = k then -1 else 1

lemma reflection_mem (k : d) : reflection k ∈ Matrix.unitaryGroup d ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, reflection, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext i
  by_cases hik : i = k <;> simp [hik]

lemma perm_mem (σ : Equiv.Perm d) : σ.permMatrix ℂ ∈ Matrix.unitaryGroup d ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
    ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

/-- **A matrix that commutes with every unitary matrix is a scalar.** -/
theorem scalar_of_commute_unitary (i₀ : d) (A : Matrix d d ℂ)
    (h : ∀ U ∈ Matrix.unitaryGroup d ℂ, U * A = A * U) : ∃ c : ℂ, A = c • (1 : Matrix d d ℂ) := by
  have hdiag : ∀ i j, i ≠ j → A i j = 0 := fun i j hij => by
    have e := congrFun (congrFun (h _ (reflection_mem i)) i) j
    simp only [reflection, Matrix.diagonal_mul, Matrix.mul_diagonal, if_true, hij.symm, if_false] at e
    linear_combination (-(1 : ℂ) / 2) * e
  have heq : ∀ i j, A i i = A j j := fun i j => by
    have e := congrFun (congrFun (h _ (perm_mem (Equiv.swap i j))) i) j
    rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv] at e
    simp only [Matrix.submatrix_apply, id, Equiv.swap_apply_left, Equiv.symm_swap,
      Equiv.swap_apply_right] at e
    exact e.symm
  refine ⟨A i₀ i₀, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [heq i i₀]
  · simp [hdiag i j hij, Matrix.one_apply_ne hij]

end Abstract

/-! ### Gauge groups -/

/-- **Schur's lemma when the gauge group contains every unitary matrix up to a scalar.** -/
theorem scalarCommutant_of_projectively_full (G : Gauge)
    (hG : ∀ U ∈ Matrix.unitaryGroup (Fin G.repDim) ℂ, ∃ c : ℂ, c ≠ 0 ∧ ∃ g : G.El, G.mat g = c • U) :
    ScalarCommutant G := by
  intro A hA
  refine scalar_of_commute_unitary (0 : Fin G.repDim) A fun U hU => ?_
  obtain ⟨c, hc, g, hg⟩ := hG U hU
  have e := hA g
  rw [hg, Matrix.smul_mul, Matrix.mul_smul] at e
  exact smul_right_injective _ hc e

/-- **Schur's lemma for the full unitary group.** -/
theorem scalarCommutant_of_full (G : Gauge) (hG : G.imageGroup = ⊤) : ScalarCommutant G :=
  scalarCommutant_of_projectively_full G fun U hU =>
    ⟨1, one_ne_zero, ⟨⟨U, hU⟩, by rw [hG]; exact Subgroup.mem_top _⟩, (one_smul ℂ U).symm⟩

/-- The gauge group `U(n + 1)` in its defining representation. -/
def unitaryGauge (n : ℕ) : Gauge where
  n := n
  imageGroup := ⊤
  closed_imageGroup := by
    rw [Subgroup.coe_top]
    exact isClosed_univ

/-- **Only the scalars commute with `U(d)`.** -/
theorem scalarCommutant_unitaryGauge (n : ℕ) : ScalarCommutant (unitaryGauge n) :=
  scalarCommutant_of_full _ rfl

/-! ### The letter for `U(d)`, without a hypothesis -/

/-- **For `U(d)`, every matrix entry of a link is an eigenfunction of the one-link kinetic step**, with eigenvalue
`letter β` relative to the vacuum. -/
theorem kinetic_entry_unitary (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) (h : (unitaryGauge n).El)
    (i j : Fin (unitaryGauge n).repDim) :
    ∫ g, (linkWeight (unitaryGauge n) β (h * g⁻¹) : ℂ) * (unitaryGauge n).mat g i j
        ∂(unitaryGauge n).probHaar =
      ((linkZ (unitaryGauge n) β * letter (unitaryGauge n) β : ℝ) : ℂ) * (unitaryGauge n).mat h i j :=
  kinetic_entry _ (scalarCommutant_unitaryGauge n) hβ h i j

open YM.Lattice YM.Slice in
/-- **For `U(d)` on a torus of side at least two, a spatial plaquette is a letter of weight `letter⁴`** of the
kinetic kernel. -/
theorem kin_plaquette_unitary (d : ℕ) {n : Side} (a : Axis) {β : ℝ} (hβ : 0 ≤ β) (hn : 1 < n.val)
    (X : Leaf (unitaryGauge d) a n) (f : SmallFace a n) :
    ∫ Y, kin (unitaryGauge d) a β X Y * ((unitaryGauge d).mat (smallLoop a Y f)).trace
        ∂(trans n (unitaryGauge d) a) =
      (linkZ (unitaryGauge d) β : ℂ) ^ Fintype.card (Tile a n) * (letter (unitaryGauge d) β : ℂ) ^ 4 *
        ((unitaryGauge d).mat (smallLoop a X f)).trace :=
  kin_plaquette _ a (scalarCommutant_unitaryGauge d) hβ hn X f

end YangMills.UnitaryCommutant
