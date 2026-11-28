import YMGap.LatticeClasses
import YMGap.InertiaFlow

set_option autoImplicit false

noncomputable section

open Matrix Finset
open scoped InnerProductSpace ComplexOrder

namespace YangMills.ClassCountTest

open YangMills.InertiaFlow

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
    rw [hm i]
    field_simp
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
    rw [div_pow, Real.sq_sqrt (F.mass_pos i).le]
    field_simp [(F.mass_pos i).ne']
  rw [e2, HalfStepFamily.kappa, ← e3, div_le_iff₀ (by positivity)]
  have : 4 * (F.q : ℝ) / ((F.q : ℝ) + 1) ^ 2 * ∑ i, F.mass i * u i ^ 2 * ((F.q : ℝ) + 1) ^ 2
      = 4 * (F.q : ℝ) * ∑ i, F.mass i * u i ^ 2 := by
    field_simp
  rw [this]
  exact hR

end YangMills.ClassCountTest
