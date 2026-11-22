import Mathlib

set_option autoImplicit false

noncomputable section

namespace SO3Core

/-! ## Rotation matrices of quaternion coordinates -/

/-- The adjoint matrix of `U = [[a, b], [−b̄, ā]]`, `a = a₁ + i a₂`, `b = b₁ + i b₂`, on the Pauli basis
(`conj_pauli`: `U σ_q U† = ∑_p rot_{pq} σ_p`). Homogeneous of degree two in `(a₁, a₂, b₁, b₂)`. -/
def rot (a1 a2 b1 b2 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a1^2 - a2^2 - b1^2 + b2^2, 2*a1*a2 + 2*b1*b2, -2*a1*b1 + 2*a2*b2;
     -2*a1*a2 + 2*b1*b2, a1^2 - a2^2 + b1^2 - b2^2, 2*a2*b1 + 2*a1*b2;
     2*a1*b1 + 2*a2*b2, 2*a2*b1 - 2*a1*b2, a1^2 + a2^2 - b1^2 - b2^2]

/-- **`rot` is multiplicative**: the coordinates of `U V` (with `U = [[a, b], [−b̄, ā]]`, `V = [[c, d], [−d̄, c̄]]`,
`(UV)₀₀ = ac − b d̄`, `(UV)₀₁ = ad + b c̄`) rotate by the product. A polynomial identity. -/
theorem rot_mul (a1 a2 b1 b2 c1 c2 d1 d2 : ℝ) :
    rot (a1*c1 - a2*c2 - (b1*d1 + b2*d2)) (a1*c2 + a2*c1 - b2*d1 + b1*d2)
        (a1*d1 - a2*d2 + b1*c1 + b2*c2) (a1*d2 + a2*d1 + b2*c1 - b1*c2) =
      rot a1 a2 b1 b2 * rot c1 c2 d1 d2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- The norm of the product of quaternion coordinates. -/
lemma norm_mul (a1 a2 b1 b2 c1 c2 d1 d2 : ℝ) :
    (a1*c1 - a2*c2 - (b1*d1 + b2*d2))^2 + (a1*c2 + a2*c1 - b2*d1 + b1*d2)^2 +
        (a1*d1 - a2*d2 + b1*c1 + b2*c2)^2 + (a1*d2 + a2*d1 + b2*c1 - b1*c2)^2 =
      (a1^2 + a2^2 + b1^2 + b2^2) * (c1^2 + c2^2 + d1^2 + d2^2) := by ring

theorem rot_mul_transpose (a1 a2 b1 b2 : ℝ) :
    rot a1 a2 b1 b2 * (rot a1 a2 b1 b2).transpose =
      ((a1^2 + a2^2 + b1^2 + b2^2)^2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem det_rot (a1 a2 b1 b2 : ℝ) : (rot a1 a2 b1 b2).det = (a1^2 + a2^2 + b1^2 + b2^2)^3 := by
  rw [Matrix.det_fin_three]; simp [rot]; ring

theorem trace_rot (a1 a2 b1 b2 : ℝ) : (rot a1 a2 b1 b2).trace = 3*a1^2 - a2^2 - b1^2 - b2^2 := by
  rw [Matrix.trace_fin_three]; simp [rot]; ring

/-- On unit coordinates `rot` is orthogonal. -/
lemma rot_orth {a1 a2 b1 b2 : ℝ} (h : a1^2 + a2^2 + b1^2 + b2^2 = 1) :
    rot a1 a2 b1 b2 * (rot a1 a2 b1 b2).transpose = 1 := by
  rw [rot_mul_transpose, h]; simp

/-- On unit coordinates `rot` has determinant one. -/
lemma rot_det {a1 a2 b1 b2 : ℝ} (h : a1^2 + a2^2 + b1^2 + b2^2 = 1) : (rot a1 a2 b1 b2).det = 1 := by
  rw [det_rot, h]; norm_num

/-- The Pauli matrices. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- **`rot` is the adjoint action on the Pauli basis**: `U σ_q U† = ∑_p rot_{pq} σ_p` for
`U = [[a, b], [−b̄, ā]]`. -/
theorem conj_pauli (a b : ℂ) (q : Fin 3) :
    !![a, b; -star b, star a] * pauli q * star !![a, b; -star b, star a] =
      ∑ p, ((rot a.re a.im b.re b.im p q : ℝ) : ℂ) • pauli p := by
  fin_cases q <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, rot, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.star_eq_conjTranspose,
      Complex.ext_iff, pow_two] <;> (try constructor) <;> ring

/-- **The kernel on unit coordinates**: `rot q = 1` exactly at `q = (±1, 0, 0, 0)`. -/
theorem rot_eq_one_iff {a1 a2 b1 b2 : ℝ} (h : a1^2 + a2^2 + b1^2 + b2^2 = 1) :
    rot a1 a2 b1 b2 = 1 ↔ a2 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ (a1 = 1 ∨ a1 = -1) := by
  constructor
  · intro hr
    have e0 := congrFun (congrFun hr 0) 0
    have e1 := congrFun (congrFun hr 1) 1
    have e2 := congrFun (congrFun hr 2) 2
    simp [rot] at e0 e1 e2
    have ha : a1 * a1 = 1 := by nlinarith
    refine ⟨by nlinarith [sq_nonneg a2, sq_nonneg b1, sq_nonneg b2],
      by nlinarith [sq_nonneg a2, sq_nonneg b1, sq_nonneg b2],
      by nlinarith [sq_nonneg a2, sq_nonneg b1, sq_nonneg b2], mul_self_eq_one_iff.mp ha⟩
  · rintro ⟨rfl, rfl, rfl, h1 | h1⟩ <;> subst h1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [rot]

/-! ## Every rotation is a `rot` (Shepperd) -/

/-- **Shepperd's quaternion of a rotation, as ten polynomial identities.** For a real `3 × 3` matrix with
`R Rᵀ = Rᵀ R = 1` and `det R = 1` (written entrywise), the unnormalised quaternion
`q' = (1 + tr R, r₀₁ − r₁₀, r₂₀ − r₀₂, r₁₂ − r₂₁)` has `|q'|² = 4 (1 + tr R)` and `rot q' = 4 (1 + tr R) R`.
Each identity is an explicit combination of the thirteen relations (ideal-membership certificates computed with
Sage, `certificates_lean.sage`). -/
theorem shepperd (r00 r01 r02 r10 r11 r12 r20 r21 r22 : ℝ)
    (hA01 : r00*r10 + r01*r11 + r02*r12 = 0)
    (hA02 : r00*r20 + r01*r21 + r02*r22 = 0) (hA11 : r10*r10 + r11*r11 + r12*r12 = 1)
    (hA12 : r10*r20 + r11*r21 + r12*r22 = 0) (hA22 : r20*r20 + r21*r21 + r22*r22 = 1)
    (hB00 : r00*r00 + r10*r10 + r20*r20 = 1) (hB01 : r00*r01 + r10*r11 + r20*r21 = 0)
    (hB02 : r00*r02 + r10*r12 + r20*r22 = 0) (hB11 : r01*r01 + r11*r11 + r21*r21 = 1)
    (hB12 : r01*r02 + r11*r12 + r21*r22 = 0) (hB22 : r02*r02 + r12*r12 + r22*r22 = 1)
    (hdet : r00*r11*r22 - r00*r12*r21 - r01*r10*r22 + r01*r12*r20 + r02*r10*r21 - r02*r11*r20 = 1) :
    ((1 + r00 + r11 + r22)^2 + (r01 - r10)^2 + (r20 - r02)^2 + (r12 - r21)^2 = 4 * (1 + r00 + r11 + r22)) ∧
    ((1 + r00 + r11 + r22)^2 - (r01 - r10)^2 - (r20 - r02)^2 + (r12 - r21)^2 = 4 * (1 + r00 + r11 + r22) * r00) ∧
    (2*(1 + r00 + r11 + r22)*(r01 - r10) + 2*(r20 - r02)*(r12 - r21) = 4 * (1 + r00 + r11 + r22) * r01) ∧
    (-2*(1 + r00 + r11 + r22)*(r20 - r02) + 2*(r01 - r10)*(r12 - r21) = 4 * (1 + r00 + r11 + r22) * r02) ∧
    (-2*(1 + r00 + r11 + r22)*(r01 - r10) + 2*(r20 - r02)*(r12 - r21) = 4 * (1 + r00 + r11 + r22) * r10) ∧
    ((1 + r00 + r11 + r22)^2 - (r01 - r10)^2 + (r20 - r02)^2 - (r12 - r21)^2 = 4 * (1 + r00 + r11 + r22) * r11) ∧
    (2*(r01 - r10)*(r20 - r02) + 2*(1 + r00 + r11 + r22)*(r12 - r21) = 4 * (1 + r00 + r11 + r22) * r12) ∧
    (2*(1 + r00 + r11 + r22)*(r20 - r02) + 2*(r01 - r10)*(r12 - r21) = 4 * (1 + r00 + r11 + r22) * r20) ∧
    (2*(r01 - r10)*(r20 - r02) - 2*(1 + r00 + r11 + r22)*(r12 - r21) = 4 * (1 + r00 + r11 + r22) * r21) ∧
    ((1 + r00 + r11 + r22)^2 + (r01 - r10)^2 - (r20 - r02)^2 - (r12 - r21)^2 = 4 * (1 + r00 + r11 + r22) * r22) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (2*r12*r20*r22 - 2*r12*r20) * hA01 + (2*r20*r22^2 + 2*r11*r20 - 2*r10*r21 - 2*r20*r22 - 2*r20) * hA02 + (-2*r02*r20*r22 + 2*r02*r20) * hA11 + (-2*r01*r20 + 2*r00*r21) * hA12 + (-2*r02*r20*r22 + 2*r01*r10 - 2*r00*r11 + 2*r02*r20 + 2*r00) * hA22 + (2*r02*r20*r22 - 2*r02*r20 + 1) * hB00 + (2*r02*r21*r22 - 2*r01*r22^2 - 2*r02*r21 + 2*r01*r22) * hB01 + (-2*r02*r21^2 - 2*r00*r20*r22 + 2*r01*r21*r22 + 2*r00*r20) * hB02 + (2*r00*r22^2 - 2*r00*r22 + 1) * hB11 + (2*r02*r20*r21 - 4*r00*r21*r22 + 2*r00*r21) * hB12 + (-2*r01*r20*r21 + 2*r00*r21^2 + 1) * hB22 + (2*r12*r21 - 2*r11*r22 + 2*r11 + 2*r22) * hdet
  · linear_combination (2*r12*r20*r22 + 2*r12*r20) * hA01 + (2*r20*r22^2 - 2*r11*r20 + 2*r10*r21 + 2*r20*r22 - 2*r20) * hA02 + (-2*r02*r20*r22 - 2*r02*r20 + 2) * hA11 + (2*r01*r20 - 2*r00*r21) * hA12 + (-2*r02*r20*r22 - 2*r01*r10 + 2*r00*r11 - 2*r02*r20 + 2*r00 + 2) * hA22 + (2*r02*r20*r22 + 2*r02*r20 - 3) * hB00 + (2*r02*r21*r22 - 2*r01*r22^2 + 2*r02*r21 - 2*r01*r22) * hB01 + (-2*r02*r21^2 - 2*r00*r20*r22 + 2*r01*r21*r22 - 2*r00*r20) * hB02 + (2*r00*r22^2 + 2*r00*r22 - 1) * hB11 + (2*r02*r20*r21 - 4*r00*r21*r22 - 2*r00*r21) * hB12 + (-2*r01*r20*r21 + 2*r00*r21^2 - 1) * hB22 + (2*r12*r21 - 2*r11*r22 - 2*r11 - 2*r22) * hdet
  · linear_combination (-2*r11 - 2) * hA01 + (2*r01*r11*r20 + 2*r10*r11*r20 + 2*r02*r12*r20 - 2*r01*r10*r21 - 2*r10^2*r21 - 2*r02*r10*r22 - 2*r21) * hA02 + (2*r01) * hA11 + (-2*r01^2*r20 - 2*r02^2*r20 - 2*r01*r10*r20 + 2*r00*r01*r21 + 2*r00*r10*r21 + 2*r00*r02*r22 + 2*r20) * hA12 + (2*r01^2*r10 + 2*r02^2*r10 + 2*r01*r10^2 - 2*r00*r01*r11 - 2*r00*r10*r11 - 2*r00*r02*r12 + 2*r01 - 2*r10) * hA22 + (-2*r11 - 2) * hB01 + (2*r02*r20*r21 - 2*r01*r20*r22 - 2*r12) * hB02 + (2*r10) * hB11 + (-2*r02*r20^2 + 2*r00*r20*r22 + 2*r02) * hB12 + (2*r01*r20^2 - 2*r00*r20*r21 - 2*r01 + 2*r10) * hB22 + (-2*r12*r20 - 2*r02*r21 + 2*r01*r22 + 2*r10*r22) * hdet
  · linear_combination (-2*r02*r12*r20 - 2*r12*r20^2) * hA01 + (2*r10*r12*r20 - 2*r10^2*r22 - 2*r02*r20*r22 - 2*r20^2*r22 - 2*r00 - 2) * hA02 + (2*r02^2*r20 + 2*r02*r20^2 - 2*r20) * hA11 + (-2*r02*r10*r20 + 2*r00*r10*r22) * hA12 + (2*r02*r10^2 - 2*r00*r10*r12 + 2*r02^2*r20 + 2*r02*r20^2 - 2*r20) * hA22 + (-2*r02^2*r20 - 2*r02*r20^2 + 2*r02 + 2*r20) * hB00 + (-2*r02^2*r21 - 2*r02*r20*r21 + 2*r01*r02*r22 + 2*r01*r20*r22) * hB01 + (2*r00*r02*r20 + 2*r00*r20^2 + 2*r01*r02*r21 - 2*r01^2*r22 - 2*r00 - 2) * hB02 + (-2*r00*r02*r22 - 2*r00*r20*r22 + 2*r20) * hB11 + (-2*r01*r02*r20 + 2*r00*r02*r21 + 2*r00*r20*r21 + 2*r00*r01*r22) * hB12 + (2*r01^2*r20 - 2*r00*r01*r21 + 2*r20) * hB22 + (2*r02*r11 - 2*r01*r12 + 2*r11*r20 - 2*r10*r21) * hdet
  · linear_combination (-2*r11 - 2) * hA01 + (2*r01*r11*r20 + 2*r10*r11*r20 + 2*r02*r12*r20 - 2*r01*r10*r21 - 2*r10^2*r21 - 2*r02*r10*r22 - 2*r21) * hA02 + (2*r01) * hA11 + (-2*r01^2*r20 - 2*r02^2*r20 - 2*r01*r10*r20 + 2*r00*r01*r21 + 2*r00*r10*r21 + 2*r00*r02*r22 + 2*r20) * hA12 + (2*r01^2*r10 + 2*r02^2*r10 + 2*r01*r10^2 - 2*r00*r01*r11 - 2*r00*r10*r11 - 2*r00*r02*r12 + 2*r01 - 2*r10) * hA22 + (-2*r11 - 2) * hB01 + (2*r02*r20*r21 - 2*r01*r20*r22 - 2*r12) * hB02 + (2*r10) * hB11 + (-2*r02*r20^2 + 2*r00*r20*r22 + 2*r02) * hB12 + (2*r01*r20^2 - 2*r00*r20*r21 - 2*r01 + 2*r10) * hB22 + (-2*r12*r20 - 2*r02*r21 + 2*r01*r22 + 2*r10*r22) * hdet
  · linear_combination (-2*r12*r20*r22 - 2*r12*r20) * hA01 + (-2*r20*r22^2 - 2*r11*r20 + 2*r10*r21 - 2*r20*r22 + 2*r20) * hA02 + (2*r02*r20*r22 + 2*r02*r20 - 2) * hA11 + (2*r01*r20 - 2*r00*r21) * hA12 + (2*r02*r20*r22 - 2*r01*r10 + 2*r00*r11 + 2*r02*r20 - 2*r00) * hA22 + (-2*r02*r20*r22 - 2*r02*r20 + 1) * hB00 + (-2*r02*r21*r22 + 2*r01*r22^2 - 2*r02*r21 + 2*r01*r22) * hB01 + (2*r02*r21^2 + 2*r00*r20*r22 - 2*r01*r21*r22 + 2*r00*r20) * hB02 + (-2*r00*r22^2 - 2*r00*r22 - 1) * hB11 + (-2*r02*r20*r21 + 4*r00*r21*r22 + 2*r00*r21) * hB12 + (2*r01*r20*r21 - 2*r00*r21^2 + 1) * hB22 + (-2*r12*r21 + 2*r11*r22 + 2*r11 - 2*r22) * hdet
  · linear_combination (-2*r12*r20 + 2*r10*r22) * hA02 + (2*r02*r20 - 2*r00*r22 - 2) * hA12 + (-2*r02*r10 + 2*r00*r12) * hA22 + (-2*r02*r21 + 2*r01*r22) * hB02 + (2*r02*r20 - 2*r00*r22 - 2) * hB12 + (-2*r01*r20 + 2*r00*r21) * hB22 + (2*r12 + 2*r21) * hdet
  · linear_combination (-2*r02*r12*r20 - 2*r12*r20^2) * hA01 + (2*r10*r12*r20 - 2*r10^2*r22 - 2*r02*r20*r22 - 2*r20^2*r22 - 2*r00 - 2) * hA02 + (2*r02^2*r20 + 2*r02*r20^2 - 2*r20) * hA11 + (-2*r02*r10*r20 + 2*r00*r10*r22) * hA12 + (2*r02*r10^2 - 2*r00*r10*r12 + 2*r02^2*r20 + 2*r02*r20^2 - 2*r20) * hA22 + (-2*r02^2*r20 - 2*r02*r20^2 + 2*r02 + 2*r20) * hB00 + (-2*r02^2*r21 - 2*r02*r20*r21 + 2*r01*r02*r22 + 2*r01*r20*r22) * hB01 + (2*r00*r02*r20 + 2*r00*r20^2 + 2*r01*r02*r21 - 2*r01^2*r22 - 2*r00 - 2) * hB02 + (-2*r00*r02*r22 - 2*r00*r20*r22 + 2*r20) * hB11 + (-2*r01*r02*r20 + 2*r00*r02*r21 + 2*r00*r20*r21 + 2*r00*r01*r22) * hB12 + (2*r01^2*r20 - 2*r00*r01*r21 + 2*r20) * hB22 + (2*r02*r11 - 2*r01*r12 + 2*r11*r20 - 2*r10*r21) * hdet
  · linear_combination (-2*r12*r20 + 2*r10*r22) * hA02 + (2*r02*r20 - 2*r00*r22 - 2) * hA12 + (-2*r02*r10 + 2*r00*r12) * hA22 + (-2*r02*r21 + 2*r01*r22) * hB02 + (2*r02*r20 - 2*r00*r22 - 2) * hB12 + (-2*r01*r20 + 2*r00*r21) * hB22 + (2*r12 + 2*r21) * hdet
  · linear_combination (-2*r12*r20*r22 + 2*r12*r20) * hA01 + (-2*r20*r22^2 + 2*r11*r20 - 2*r10*r21 + 2*r20*r22 + 2*r20) * hA02 + (2*r02*r20*r22 - 2*r02*r20) * hA11 + (-2*r01*r20 + 2*r00*r21) * hA12 + (2*r02*r20*r22 + 2*r01*r10 - 2*r00*r11 - 2*r02*r20 - 2*r00 - 2) * hA22 + (-2*r02*r20*r22 + 2*r02*r20 + 1) * hB00 + (-2*r02*r21*r22 + 2*r01*r22^2 + 2*r02*r21 - 2*r01*r22) * hB01 + (2*r02*r21^2 + 2*r00*r20*r22 - 2*r01*r21*r22 - 2*r00*r20) * hB02 + (-2*r00*r22^2 + 2*r00*r22 + 1) * hB11 + (-2*r02*r20*r21 + 4*r00*r21*r22 - 2*r00*r21) * hB12 + (2*r01*r20*r21 - 2*r00*r21^2 - 1) * hB22 + (-2*r12*r21 + 2*r11*r22 - 2*r11 + 2*r22) * hdet

/-- The entrywise relations of a rotation. -/
lemma rel_of {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R * R.transpose = 1) (i j : Fin 3) :
    R i 0 * R j 0 + R i 1 * R j 1 + R i 2 * R j 2 = if i = j then 1 else 0 := by
  have := congrFun (congrFun hR i) j
  simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] using this

lemma rel_of' {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R.transpose * R = 1) (i j : Fin 3) :
    R 0 i * R 0 j + R 1 i * R 1 j + R 2 i * R 2 j = if i = j then 1 else 0 := by
  have := congrFun (congrFun hR i) j
  simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] using this

/-- **A rotation with `1 + tr R > 0` is `rot` of unit coordinates**: `q = q' / (2 √(1 + tr R))`. -/
theorem exists_rot_of_trace (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R * R.transpose = 1) (hdet : R.det = 1)
    (ht : 0 < 1 + R.trace) :
    ∃ a1 a2 b1 b2 : ℝ, a1^2 + a2^2 + b1^2 + b2^2 = 1 ∧ rot a1 a2 b1 b2 = R := by
  have hR' : R.transpose * R = 1 := mul_eq_one_comm.mp hR
  rw [Matrix.det_fin_three] at hdet
  rw [Matrix.trace_fin_three] at ht
  obtain ⟨hn, h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ :=
    shepperd (R 0 0) (R 0 1) (R 0 2) (R 1 0) (R 1 1) (R 1 2) (R 2 0) (R 2 1) (R 2 2)
      (by simpa using rel_of hR 0 1) (by simpa using rel_of hR 0 2) (by simpa using rel_of hR 1 1)
      (by simpa using rel_of hR 1 2) (by simpa using rel_of hR 2 2) (by simpa using rel_of' hR' 0 0)
      (by simpa using rel_of' hR' 0 1) (by simpa using rel_of' hR' 0 2) (by simpa using rel_of' hR' 1 1)
      (by simpa using rel_of' hR' 1 2) (by simpa using rel_of' hR' 2 2) hdet
  have ht' : 0 < 1 + R 0 0 + R 1 1 + R 2 2 := by linarith
  have hs := Real.sq_sqrt ht'.le
  have hs0 := Real.sqrt_pos.mpr ht'
  set c := 1 / (2 * Real.sqrt (1 + R 0 0 + R 1 1 + R 2 2)) with hc_def
  have hc : c ^ 2 * (4 * (1 + R 0 0 + R 1 1 + R 2 2)) = 1 := by
    rw [hc_def, div_pow, mul_pow, hs]; field_simp; ring
  refine ⟨c * (1 + R 0 0 + R 1 1 + R 2 2), c * (R 0 1 - R 1 0), c * (R 2 0 - R 0 2), c * (R 1 2 - R 2 1),
    ?_, ?_⟩
  · linear_combination c ^ 2 * hn + hc
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [rot]
    · linear_combination c ^ 2 * h00 + R 0 0 * hc
    · linear_combination c ^ 2 * h01 + R 0 1 * hc
    · linear_combination c ^ 2 * h02 + R 0 2 * hc
    · linear_combination c ^ 2 * h10 + R 1 0 * hc
    · linear_combination c ^ 2 * h11 + R 1 1 * hc
    · linear_combination c ^ 2 * h12 + R 1 2 * hc
    · linear_combination c ^ 2 * h20 + R 2 0 * hc
    · linear_combination c ^ 2 * h21 + R 2 1 * hc
    · linear_combination c ^ 2 * h22 + R 2 2 * hc

/-- Right multiplication by `rot e` of a unit `e` with `rot e * rot e = 1` reduces the general case. -/
lemma exists_rot_of_mul (R : Matrix (Fin 3) (Fin 3) ℝ) (c1 c2 d1 d2 : ℝ)
    (hc : c1^2 + c2^2 + d1^2 + d2^2 = 1) (hsq : rot c1 c2 d1 d2 * rot c1 c2 d1 d2 = 1)
    (h : ∃ a1 a2 b1 b2 : ℝ, a1^2 + a2^2 + b1^2 + b2^2 = 1 ∧ rot a1 a2 b1 b2 = R * rot c1 c2 d1 d2) :
    ∃ a1 a2 b1 b2 : ℝ, a1^2 + a2^2 + b1^2 + b2^2 = 1 ∧ rot a1 a2 b1 b2 = R := by
  obtain ⟨a1, a2, b1, b2, ha, hr⟩ := h
  refine ⟨a1*c1 - a2*c2 - (b1*d1 + b2*d2), a1*c2 + a2*c1 - b2*d1 + b1*d2, a1*d1 - a2*d2 + b1*c1 + b2*c2,
    a1*d2 + a2*d1 + b2*c1 - b1*c2, ?_, ?_⟩
  · rw [norm_mul, ha, hc, one_mul]
  · rw [rot_mul, hr, Matrix.mul_assoc, hsq, Matrix.mul_one]

/-- **Every rotation is `rot` of unit coordinates** (`SU(2) → SO(3)` is onto). One of `1 + tr R`,
`1 + tr (R diag(1,−1,−1))`, `1 + tr (R diag(−1,1,−1))`, `1 + tr (R diag(−1,−1,1))` is positive (they sum to `4`). -/
theorem exists_rot (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R * R.transpose = 1) (hdet : R.det = 1) :
    ∃ a1 a2 b1 b2 : ℝ, a1^2 + a2^2 + b1^2 + b2^2 = 1 ∧ rot a1 a2 b1 b2 = R := by
  have key : ∀ c1 c2 d1 d2 : ℝ, c1^2 + c2^2 + d1^2 + d2^2 = 1 → rot c1 c2 d1 d2 * rot c1 c2 d1 d2 = 1 →
      0 < 1 + (R * rot c1 c2 d1 d2).trace →
      ∃ a1 a2 b1 b2 : ℝ, a1^2 + a2^2 + b1^2 + b2^2 = 1 ∧ rot a1 a2 b1 b2 = R := by
    intro c1 c2 d1 d2 hc hsq ht
    refine exists_rot_of_mul R c1 c2 d1 d2 hc hsq (exists_rot_of_trace _ ?_ ?_ ht)
    · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (rot c1 c2 d1 d2), rot_orth hc,
        Matrix.one_mul, hR]
    · rw [Matrix.det_mul, hdet, rot_det hc, one_mul]
  have sq : ∀ c1 c2 d1 d2 : ℝ, (c1 = 0 ∨ c1 = 1) → (c2 = 0 ∨ c2 = 1) → (d1 = 0 ∨ d1 = 1) → (d2 = 0 ∨ d2 = 1) →
      c1 + c2 + d1 + d2 = 1 → rot c1 c2 d1 d2 * rot c1 c2 d1 d2 = 1 := by
    intro c1 c2 d1 d2 h1 h2 h3 h4 hs
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
      rcases h4 with rfl | rfl <;> norm_num at hs <;>
      (ext i j; fin_cases i <;> fin_cases j <;> simp [rot, Matrix.mul_apply, Fin.sum_univ_three])
  have t1 : (R * rot 1 0 0 0).trace = R 0 0 + R 1 1 + R 2 2 := by
    simp [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three, rot]
  have t2 : (R * rot 0 0 0 1).trace = R 0 0 - R 1 1 - R 2 2 := by
    simp [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three, rot]; ring
  have t3 : (R * rot 0 0 1 0).trace = -R 0 0 + R 1 1 - R 2 2 := by
    simp [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three, rot]; ring
  have t4 : (R * rot 0 1 0 0).trace = -R 0 0 - R 1 1 + R 2 2 := by
    simp [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three, rot]; ring
  by_cases h1 : 0 < 1 + (R * rot 1 0 0 0).trace
  · exact key 1 0 0 0 (by norm_num) (sq 1 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)) h1
  by_cases h2 : 0 < 1 + (R * rot 0 0 0 1).trace
  · exact key 0 0 0 1 (by norm_num) (sq 0 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)) h2
  by_cases h3 : 0 < 1 + (R * rot 0 0 1 0).trace
  · exact key 0 0 1 0 (by norm_num) (sq 0 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)) h3
  · refine key 0 1 0 0 (by norm_num) (sq 0 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)) ?_
    rw [t1] at h1; rw [t2] at h2; rw [t3] at h3; rw [t4]
    linarith

/-! ## The block embedding `ℝ³ˣ³ → M₇`: the rotation on the first three coordinates, `1₄` on the last four -/

/-- Local copies of `Centreless.M7`, `Centreless.E`, `Centreless.IsReal` (test only). -/
abbrev M7 := Matrix (Fin (6 + 1)) (Fin (6 + 1)) ℂ
def E : M7 := Matrix.diagonal fun k => if 3 ≤ k.val then 1 else 0
def IsReal (M : M7) : Prop := ∀ i j, star (M i j) = M i j

/-- The real `3 × 3` block on the first three coordinates and `1₄` on the last four: the form of `SO(3) ⊕ 1₄`. -/
def emb (R : Matrix (Fin 3) (Fin 3) ℝ) : M7 := Matrix.of fun i j =>
  if h : i.val < 3 ∧ j.val < 3 then ((R ⟨i.val, h.1⟩ ⟨j.val, h.2⟩ : ℝ) : ℂ) else if i = j then 1 else 0

lemma emb_mul (R S : Matrix (Fin 3) (Fin 3) ℝ) : emb (R * S) = emb R * emb S := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [emb, Matrix.mul_apply, Fin.sum_univ_succ]

lemma emb_one : emb 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [emb]

lemma star_emb (R : Matrix (Fin 3) (Fin 3) ℝ) : star (emb R) = emb R.transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [emb, Matrix.star_apply]

lemma emb_injective : Function.Injective emb := by
  intro R S h
  ext i j
  have := congrFun (congrFun h ⟨i.val, by omega⟩) ⟨j.val, by omega⟩
  simpa [emb] using this

lemma emb_unitary {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R * R.transpose = 1) :
    emb R ∈ Matrix.unitaryGroup (Fin (6 + 1)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_emb, ← emb_mul, hR, emb_one]

lemma isReal_emb (R : Matrix (Fin 3) (Fin 3) ℝ) : IsReal (emb R) := by
  intro i j
  simp only [emb, Matrix.of_apply]
  split_ifs <;> simp

lemma emb_E (R : Matrix (Fin 3) (Fin 3) ℝ) : emb R * E = E := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [emb, E, Matrix.mul_diagonal]

lemma det_emb (R : Matrix (Fin 3) (Fin 3) ℝ) : (emb R).det = (R.det : ℂ) := by
  have e : Matrix.reindex (finSumFinEquiv (m := 3) (n := 4)).symm (finSumFinEquiv (m := 3) (n := 4)).symm (emb R)
      = Matrix.fromBlocks (R.map (fun x : ℝ => (x : ℂ))) 0 0 1 := by
    ext (i | i) (j | j) <;>
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂] <;>
      fin_cases i <;> fin_cases j <;> simp [emb, Fin.ext_iff]
  rw [← Matrix.det_reindex_self (finSumFinEquiv (m := 3) (n := 4)).symm, e, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one]
  exact (Complex.ofRealHom.map_det R).symm

lemma trace_emb (R : Matrix (Fin 3) (Fin 3) ℝ) : (emb R).trace = (R.trace : ℂ) + 4 := by
  simp [Matrix.trace, emb, Fin.sum_univ_succ]
  ring

/-- The real block of a `7 × 7` matrix. -/
def block (M : M7) : Matrix (Fin 3) (Fin 3) ℝ := fun i j => (M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩).re

/-- **A real matrix fixing the last four coordinates on both sides is the embedding of its block.** -/
lemma eq_emb_block {M : M7} (hr : IsReal M) (hE : M * E = E) (hE' : E * M = E) : M = emb (block M) := by
  have hcol : ∀ i j : Fin (6 + 1), 3 ≤ j.val → M i j = if i = j then 1 else 0 := by
    intro i j hj
    have := congrFun (congrFun hE i) j
    simp only [E, Matrix.mul_diagonal, Matrix.diagonal_apply, hj, if_true, mul_one] at this
    rw [this]
    by_cases h : i = j
    · subst h; simp [hj]
    · simp [h]
  have hrow : ∀ i j : Fin (6 + 1), 3 ≤ i.val → M i j = if i = j then 1 else 0 := by
    intro i j hi
    have := congrFun (congrFun hE' i) j
    simp only [E, Matrix.diagonal_mul, Matrix.diagonal_apply, hi, if_true, one_mul] at this
    rw [this]
  ext i j
  simp only [emb, block, Matrix.of_apply]
  split_ifs with h h'
  · exact (Complex.conj_eq_iff_re.mp (hr i j)).symm
  · subst h'
    by_cases hj : 3 ≤ i.val
    · rw [hcol i i hj, if_pos rfl]
    · exact absurd ⟨by omega, by omega⟩ h
  · by_cases hj : 3 ≤ j.val
    · rw [hcol i j hj, if_neg h']
    · rw [hrow i j (by omega), if_neg h']

lemma block_orth {M : M7} (hr : IsReal M) (hE : M * E = E) (hE' : E * M = E) (hu : M * star M = 1) :
    block M * (block M).transpose = 1 := by
  apply emb_injective
  rw [emb_mul, ← star_emb, ← eq_emb_block hr hE hE', emb_one]
  exact hu

lemma block_det {M : M7} (hr : IsReal M) (hE : M * E = E) (hE' : E * M = E) (hd : M.det = 1) :
    (block M).det = 1 := by
  have h := det_emb (block M)
  rw [← eq_emb_block hr hE hE', hd] at h
  exact_mod_cast h.symm

/-! ## `2 × 2` matrices of `SU(2)` -/

/-- A `2 × 2` unitary of determinant one is `[[a, b], [−b̄, ā]]`. -/
lemma fin_two_form {A : Matrix (Fin 2) (Fin 2) ℂ} (hdet : A.det = 1) (hA : star A * A = 1) :
    A = !![A 0 0, A 0 1; -star (A 0 1), star (A 0 0)] := by
  have hinv : star A = A.adjugate := by
    calc star A = star A * (A * A.adjugate) := by rw [Matrix.mul_adjugate, hdet, one_smul, Matrix.mul_one]
      _ = (star A * A) * A.adjugate := by rw [Matrix.mul_assoc]
      _ = A.adjugate := by rw [hA, Matrix.one_mul]
  have e00 := congrFun (congrFun hinv 0) 0
  have e01 := congrFun (congrFun hinv 0) 1
  rw [Matrix.adjugate_fin_two] at e00 e01
  simp [Matrix.star_apply] at e00 e01
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · rw [← Complex.conj_conj (A 1 0), e01, map_neg]
  · rw [← e00]

/-- The first row of a unitary has norm one. -/
lemma fin_two_unit {A : Matrix (Fin 2) (Fin 2) ℂ} (hu : A * star A = 1) :
    (A 0 0).re ^ 2 + (A 0 0).im ^ 2 + (A 0 1).re ^ 2 + (A 0 1).im ^ 2 = 1 := by
  have h := congrFun (congrFun hu 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] at h
  have h' := congrArg Complex.re h
  simp [Complex.mul_re] at h'
  nlinarith [h']

/-- The rotation of a `2 × 2` matrix: `rot` of the real and imaginary parts of its first row. -/
def rotOf (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  rot (A 0 0).re (A 0 0).im (A 0 1).re (A 0 1).im

lemma rotOf_mul (a b c d : ℂ) :
    rotOf (!![a, b; -star b, star a] * !![c, d; -star d, star c]) =
      rotOf !![a, b; -star b, star a] * rotOf !![c, d; -star d, star c] := by
  simp only [rotOf, Matrix.mul_fin_two]
  rw [← rot_mul]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  congr 1 <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

lemma fin_two_11 {A : Matrix (Fin 2) (Fin 2) ℂ} (hdet : A.det = 1) (hA : star A * A = 1) :
    A 1 1 = star (A 0 0) := by
  have := congrFun (congrFun (fin_two_form hdet hA) 1) 1
  simpa using this

lemma fin_two_10 {A : Matrix (Fin 2) (Fin 2) ℂ} (hdet : A.det = 1) (hA : star A * A = 1) :
    A 1 0 = -star (A 0 1) := by
  have := congrFun (congrFun (fin_two_form hdet hA) 1) 0
  simpa using this

lemma re_trace_fin_two {A : Matrix (Fin 2) (Fin 2) ℂ} (h : A 1 1 = star (A 0 0)) :
    A.trace.re = 2 * (A 0 0).re := by
  rw [Matrix.trace_fin_two, h]; simp; ring

lemma im_trace_fin_two {A : Matrix (Fin 2) (Fin 2) ℂ} (h : A 1 1 = star (A 0 0)) : A.trace.im = 0 := by
  rw [Matrix.trace_fin_two, h]; simp

/-- The matrix `[[a, b], [−b̄, ā]]` of coordinates `a = a₁ + i a₂`, `b = b₁ + i b₂`. -/
def suMat (a1 a2 b1 b2 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨a1, a2⟩, ⟨b1, b2⟩; -star (⟨b1, b2⟩ : ℂ), star (⟨a1, a2⟩ : ℂ)]

lemma suMat_mul_star {a1 a2 b1 b2 : ℝ} (h : a1^2 + a2^2 + b1^2 + b2^2 = 1) :
    suMat a1 a2 b1 b2 * star (suMat a1 a2 b1 b2) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [suMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose, Complex.ext_iff] <;>
    (try constructor) <;> nlinarith [h]

lemma suMat_det {a1 a2 b1 b2 : ℝ} (h : a1^2 + a2^2 + b1^2 + b2^2 = 1) : (suMat a1 a2 b1 b2).det = 1 := by
  rw [suMat, Matrix.det_fin_two_of]
  apply Complex.ext <;> simp <;> nlinarith [h]

lemma rotOf_suMat (a1 a2 b1 b2 : ℝ) : rotOf (suMat a1 a2 b1 b2) = rot a1 a2 b1 b2 := by
  simp [rotOf, suMat]

end SO3Core
