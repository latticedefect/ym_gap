import YMGap.TwoComponent
import YMGap.SpecialUnitary

/-!
# The lift of `SO(3) ⊕ 1₄` to `SU(2)` on their objects (scratch, 2026-11-21)

The first exact pieces of the Mack–Petkova lift of `SO(3)` to `SU(2)`, on the objects of `YMGap`: `SU(2)` is
`SpecialUnitary.suGauge 1`, `SO(3) ⊕ 1₄` is `TwoComponent.SO = Centreless.gaugeSO.core` (the real unitary `7 × 7`
matrices of determinant one fixing the last four basis vectors: `Centreless.imageSO`).

## What is here

* `rot a₁ a₂ b₁ b₂`: the adjoint matrix of `U = [[a, b], [−b̄, ā]]` (`a = a₁ + i a₂`, `b = b₁ + i b₂`) on the Pauli
  basis, **`conj_pauli`**: `U σ_q U† = ∑_p rot_{pq} σ_p`. `rot_mul` (multiplicative), `rot_orth`, `rot_det`
  (`SO(3)` on unit coordinates), `trace_rot`, **`rot_eq_one_iff`** (kernel `(±1, 0, 0, 0)`).
* **`exists_rot`**: every `R` with `R Rᵀ = 1`, `det R = 1` is `rot` of unit coordinates. `shepperd`: the ten
  polynomial identities behind it, each an explicit combination of the thirteen relations of `SO(3)` (ideal-membership
  certificates computed by Sage, `certificates_lean.sage`); `exists_rot_of_trace` (case `1 + tr R > 0`), and the
  three other cases by right multiplication with `diag(1,−1,−1)`, `diag(−1,1,−1)`, `diag(−1,−1,1)`.
* `emb`: a real `3 × 3` block on the first three coordinates and `1₄` on the last four, the block form of
  `imageSO`; `emb_mul`, `star_emb`, `det_emb`, `trace_emb`, `eq_emb_block` (every element of `imageSO` is `emb` of
  its block), `block_orth`, `block_det`.
* **`ad : SU2.El →* SO.El`**, `mat_ad` (`SO.mat (ad g) = emb (rot (coordinates of g))`), **`continuous_ad`**,
  **`ad_surjective`**, **`ad_eq_one_iff`** (`ad g = 1 ↔ g = 1 ∨ g = negSU`, `mat_negSU`: `negSU` is `−1`).
* **`map_ad_probHaar`**: `Measure.map ad SU2.probHaar = SO.probHaar` (uniqueness of Haar, as `TwoComponent.probHaar₂`).
* **`trace_ad`**: `tr (ad U) = (|tr U|² − 1) + 4` (the `3 × 3` block has trace `|tr U|² − 1`); **`price_ad`**:
  `SO.price (ad U) = (4 − (Re tr U)²)/7`, `price_ad_su`: `= (4/7) s (2 − s)` with `s = SU2.price U`.
* **`energy_ad`**: the `SO` Wilson energy of `ad ∘ U` is `adEnergy U = ∑_p (4 − (Re tr U_p)²)/7`, the
  adjoint-action energy of the `SU(2)` configuration.
* **`partition_SO_eq`**: `partition SO m β = ∫ exp(−β · adEnergy U) d(prior SU2 m)`.
* `price_ad_adj`: `SO.price (ad U) = (3/7)(1 − χ₁(U)/3)`, `χ₁ = |tr U|² − 1` the adjoint character: their `SO`
  Wilson action at `β` is the `SU(2)` adjoint action `1 − χ₁/3` at `3β/7`.
* Monopoles. `faceValue_four` (their plaquette in four links), **`cube_bianchi`** (the six faces of an elementary
  cube, each carried to the corner `x` along one link and oriented outward, multiply to `1`; the order was found by a
  search in the free group on the twelve links, `bianchi_search.sage`). `sgn U = sign Re tr U ∈ ℤˣ`,
  `Monopole U x a b c`: the six face signs multiply to `−1`. **`exists_tr2_le`** (the deterministic core: six links
  of product `1` with sign product `−1` have one with `|Re tr| ≤ 17/9`, by their chord: the sign-corrected links
  multiply to `−1`, chord `2`, subadditive), **`monopole_face_cost`** (a monopole cube has a face with
  `SO.price (ad U_p) ≥ 5/81`), **`monopole_energy`** (`adEnergy U ≥ 5/81`), **`monopole_weight`**
  (`bare β (lift U) ≤ e^{−5β/81}` for `β ≥ 0`).

## Not here

The polymer expansion of the monopole gas, the `ℤ/2` sign field as a gauge field coupled to `SO(3)`, and any
statement about `SliceDoubling.defect (G := SO)`: this file gives the exact identities the Mack–Petkova route starts
from, not the decay of the time defect.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.SO3Lift

open YangMills.Centreless (M7 E IsReal)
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

lemma rotOf_one : rotOf (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotOf, rot]


/-! ## The adjoint homomorphism `SU(2) → SO(3) ⊕ 1₄` -/

open YM YM.Lattice YM.Wilson MeasureTheory

/-- `SU(2)` in its defining representation, `SpecialUnitary.suGauge 1`. -/
abbrev SU2 : YM.Gauge := SpecialUnitary.suGauge 1

/-- `SO(3) ⊕ 1₄` as their `Gauge`: `TwoComponent.SO = Centreless.gaugeSO.core`. -/
abbrev SO : YM.Gauge := TwoComponent.SO

lemma su2_det (g : SU2.El) : (SU2.mat g).det = 1 := (SpecialUnitary.mem_suSubgroup 1 g.1).mp g.2

/-- **A link of `SU(2)` is `[[a, b], [−b̄, ā]]`.** -/
lemma su2_form (g : SU2.El) :
    SU2.mat g = !![SU2.mat g 0 0, SU2.mat g 0 1; -star (SU2.mat g 0 1), star (SU2.mat g 0 0)] :=
  fin_two_form (A := SU2.mat g) (su2_det g) (SU2.mat_star_mul g)

lemma su2_11 (g : SU2.El) : SU2.mat g 1 1 = star (SU2.mat g 0 0) :=
  fin_two_11 (A := SU2.mat g) (su2_det g) (SU2.mat_star_mul g)

lemma su2_unit (g : SU2.El) :
    (SU2.mat g 0 0).re ^ 2 + (SU2.mat g 0 0).im ^ 2 + (SU2.mat g 0 1).re ^ 2 + (SU2.mat g 0 1).im ^ 2 = 1 :=
  fin_two_unit (A := SU2.mat g) (SU2.mat_mul_star g)

/-- The rotation of a link of `SU(2)`: `rot` of its coordinates. -/
def rotSU (g : SU2.El) : Matrix (Fin 3) (Fin 3) ℝ := rotOf (SU2.mat g)

lemma rotSU_eq (g : SU2.El) :
    rotSU g = rot (SU2.mat g 0 0).re (SU2.mat g 0 0).im (SU2.mat g 0 1).re (SU2.mat g 0 1).im := rfl

lemma rotSU_mul (g h : SU2.El) : rotSU (g * h) = rotSU g * rotSU h := by
  have e := rotOf_mul (SU2.mat g 0 0) (SU2.mat g 0 1) (SU2.mat h 0 0) (SU2.mat h 0 1)
  rw [← su2_form g, ← su2_form h] at e
  exact e

lemma rotSU_one : rotSU 1 = 1 := rotOf_one

lemma rotSU_orth (g : SU2.El) : rotSU g * (rotSU g).transpose = 1 := rot_orth (su2_unit g)

lemma rotSU_det (g : SU2.El) : (rotSU g).det = 1 := rot_det (su2_unit g)

/-- `emb R` of a rotation is in `imageSO`. -/
lemma mem_imageSO {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R * R.transpose = 1) (hd : R.det = 1) :
    (⟨emb R, emb_unitary hR⟩ : Matrix.unitaryGroup (Fin (6 + 1)) ℂ) ∈ Centreless.imageSO := by
  refine ⟨⟨isReal_emb R, emb_E R⟩, ?_⟩
  show (emb R).det = 1
  rw [det_emb, hd, Complex.ofReal_one]

/-- The adjoint image of a link. -/
def adEl (g : SU2.El) : SO.El :=
  ⟨⟨emb (rotSU g), emb_unitary (rotSU_orth g)⟩, mem_imageSO (rotSU_orth g) (rotSU_det g)⟩

lemma mat_adEl (g : SU2.El) : SO.mat (adEl g) = emb (rotSU g) := rfl

/-- **The adjoint homomorphism** `SU(2) → SO(3) ⊕ 1₄`, `U ↦ diag(Ad U, 1₄)`, `Ad U` on the Pauli basis
(`conj_pauli`). -/
def ad : SU2.El →* SO.El where
  toFun := adEl
  map_one' := by
    apply SO.mat_injective
    rw [mat_adEl, rotSU_one, emb_one]
    rfl
  map_mul' g h := by
    apply SO.mat_injective
    rw [YM.Gauge.mat_mul, mat_adEl, mat_adEl, mat_adEl, rotSU_mul, emb_mul]
    rfl

lemma mat_ad (g : SU2.El) : SO.mat (ad g) = emb (rotSU g) := rfl

/-- The matrix of a link of `SU(2)` as a `2 × 2` matrix. -/
def m2 (g : SU2.El) : Matrix (Fin 2) (Fin 2) ℂ := SU2.mat g

lemma m2_form (g : SU2.El) : m2 g = !![m2 g 0 0, m2 g 0 1; -star (m2 g 0 1), star (m2 g 0 0)] := su2_form g

/-- **`ad` is the adjoint action**: `U σ_q U† = ∑_p (ad U)_{pq} σ_p`, the `3 × 3` block of `ad U` on the Pauli basis
(`mat_ad`: `SO.mat (ad U) = emb (rotSU U)`). -/
theorem ad_conj_pauli (g : SU2.El) (q : Fin 3) :
    m2 g * pauli q * star (m2 g) = ∑ p : Fin 3, ((rotSU g p q : ℝ) : ℂ) • pauli p := by
  have e := conj_pauli (m2 g 0 0) (m2 g 0 1) q
  rw [← m2_form g] at e
  exact e

lemma continuous_emb : Continuous emb := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [emb, Matrix.of_apply]
  split_ifs
  · exact Complex.continuous_ofReal.comp ((continuous_apply _).comp (continuous_apply _))
  · exact continuous_const
  · exact continuous_const

lemma continuous_rotSU : Continuous rotSU := by
  have c00 : Continuous fun g : SU2.El => SU2.mat g 0 0 :=
    (continuous_apply 0).comp ((continuous_apply 0).comp SU2.continuous_mat)
  have c01 : Continuous fun g : SU2.El => SU2.mat g 0 1 :=
    (continuous_apply 1).comp ((continuous_apply 0).comp SU2.continuous_mat)
  have r1 : Continuous fun g : SU2.El => (SU2.mat g 0 0).re := Complex.continuous_re.comp c00
  have r2 : Continuous fun g : SU2.El => (SU2.mat g 0 0).im := Complex.continuous_im.comp c00
  have r3 : Continuous fun g : SU2.El => (SU2.mat g 0 1).re := Complex.continuous_re.comp c01
  have r4 : Continuous fun g : SU2.El => (SU2.mat g 0 1).im := Complex.continuous_im.comp c01
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp only [rotSU_eq, rot] <;> simp <;> fun_prop

/-- **`ad` is continuous.** -/
theorem continuous_ad : Continuous ad := by
  show Continuous fun g => adEl g
  exact Continuous.subtype_mk (Continuous.subtype_mk (continuous_emb.comp continuous_rotSU) _) _

/-- The element of `SU(2)` of unit coordinates `(a₁, a₂, b₁, b₂)`. -/
def suOf (a1 a2 b1 b2 : ℝ) (h : a1^2 + a2^2 + b1^2 + b2^2 = 1) : SU2.El :=
  ⟨⟨suMat a1 a2 b1 b2, Matrix.mem_unitaryGroup_iff.mpr (suMat_mul_star h)⟩,
    (SpecialUnitary.mem_suSubgroup 1 _).mpr (suMat_det h)⟩

lemma rotSU_suOf (a1 a2 b1 b2 : ℝ) (h : a1^2 + a2^2 + b1^2 + b2^2 = 1) :
    rotSU (suOf a1 a2 b1 b2 h) = rot a1 a2 b1 b2 :=
  rotOf_suMat a1 a2 b1 b2

/-- **`ad` is onto `SO(3) ⊕ 1₄`.** -/
theorem ad_surjective : Function.Surjective ad := by
  intro A
  have hm := TwoComponent.memSO A
  have hr : IsReal (TwoComponent.unSO A : M7) := hm.1.1
  have hE : (TwoComponent.unSO A : M7) * E = E := hm.1.2
  have hE' : E * (TwoComponent.unSO A : M7) = E := TwoComponent.imageSO_E' hm
  have hd : (TwoComponent.unSO A : M7).det = 1 := hm.2
  have hu : (TwoComponent.unSO A : M7) * star (TwoComponent.unSO A : M7) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (TwoComponent.unSO A).2
  obtain ⟨a1, a2, b1, b2, hn, hrot⟩ :=
    exists_rot (block (TwoComponent.unSO A : M7)) (block_orth hr hE hE' hu) (block_det hr hE hE' hd)
  refine ⟨suOf a1 a2 b1 b2 hn, SO.mat_injective ?_⟩
  rw [mat_ad, rotSU_suOf, hrot, ← eq_emb_block hr hE hE']
  rfl

/-- `−1 ∈ SU(2)`. -/
def negSU : SU2.El := suOf (-1) 0 0 0 (by norm_num)

lemma mat_negSU : SU2.mat negSU = -1 := by
  show suMat (-1) 0 0 0 = -1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [suMat, Complex.ext_iff]

/-- **The kernel of `ad` is `{±1}`.** -/
theorem ad_eq_one_iff (g : SU2.El) : ad g = 1 ↔ g = 1 ∨ g = negSU := by
  constructor
  · intro h
    have h1 : emb (rotSU g) = emb 1 := by
      rw [emb_one, ← mat_ad, h]
      rfl
    have h2 := (rot_eq_one_iff (su2_unit g)).mp (by rw [← rotSU_eq]; exact emb_injective h1)
    obtain ⟨ha2, hb1, hb2, ha1⟩ := h2
    have h01 : SU2.mat g 0 1 = 0 := Complex.ext hb1 hb2
    have hf := m2_form g
    have h01' : m2 g 0 1 = 0 := h01
    rcases ha1 with ha1 | ha1
    · left
      apply SU2.mat_injective
      have h00 : m2 g 0 0 = 1 := Complex.ext ha1 ha2
      show m2 g = (1 : Matrix (Fin 2) (Fin 2) ℂ)
      rw [hf, h00, h01']
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    · right
      apply SU2.mat_injective
      have h00 : m2 g 0 0 = -1 := Complex.ext (by rw [Complex.neg_re, Complex.one_re]; exact ha1)
        (by rw [Complex.neg_im, Complex.one_im, neg_zero]; exact ha2)
      show m2 g = suMat (-1) 0 0 0
      rw [hf, h00, h01']
      ext i j
      fin_cases i <;> fin_cases j <;> simp [suMat, Complex.ext_iff]
  · rintro (rfl | rfl)
    · exact map_one ad
    · apply SO.mat_injective
      rw [mat_ad, show negSU = suOf (-1) 0 0 0 (by norm_num) from rfl, rotSU_suOf,
        (rot_eq_one_iff (by norm_num)).mpr ⟨rfl, rfl, rfl, Or.inr rfl⟩, emb_one]
      rfl

/-- The kernel of `ad` as a subgroup membership. -/
theorem mem_ker_ad (g : SU2.El) : g ∈ ad.ker ↔ g = 1 ∨ g = negSU := by
  rw [MonoidHom.mem_ker]
  exact ad_eq_one_iff g

/-! ## Haar -/

/-- **The pushforward of the Haar measure of `SU(2)` under `ad` is the Haar measure of `SO(3) ⊕ 1₄`.** -/
theorem map_ad_probHaar : Measure.map ad SU2.probHaar = SO.probHaar := by
  haveI : Measure.IsHaarMeasure (Measure.map ad SU2.probHaar) :=
    Measure.isHaarMeasure_map_of_isFiniteMeasure _ ad continuous_ad ad_surjective
  have h := Measure.haarMeasure_unique (Measure.map ad SU2.probHaar) SO.allElements
  have huniv : ((SO.allElements : TopologicalSpace.PositiveCompacts SO.El) : Set SO.El) = Set.univ := rfl
  rw [huniv, Measure.map_apply continuous_ad.measurable MeasurableSet.univ, Set.preimage_univ,
    measure_univ, one_smul] at h
  exact h

theorem measurePreserving_ad : MeasurePreserving ad SU2.probHaar SO.probHaar :=
  ⟨continuous_ad.measurable, map_ad_probHaar⟩

/-! ## The plaquette identity -/

lemma re_trace_su2 (g : SU2.El) : (SU2.mat g).trace.re = 2 * (SU2.mat g 0 0).re :=
  re_trace_fin_two (A := SU2.mat g) (su2_11 g)

lemma im_trace_su2 (g : SU2.El) : (SU2.mat g).trace.im = 0 :=
  im_trace_fin_two (A := SU2.mat g) (su2_11 g)

/-- **The trace of the adjoint**: the `3 × 3` block of `ad U` has trace `|tr U|² − 1`, and the four fixed
coordinates add `4`. -/
theorem trace_ad (g : SU2.El) :
    (SO.mat (ad g)).trace = ((Complex.normSq (SU2.mat g).trace - 1 : ℝ) : ℂ) + 4 := by
  have e : (SO.mat (ad g)).trace = (emb (rotSU g)).trace := rfl
  rw [e, trace_emb, rotSU_eq, trace_rot, Complex.normSq_apply, re_trace_su2, im_trace_su2]
  have hu := su2_unit g
  congr 2
  linear_combination -hu

/-- **The plaquette identity**: `SO.price (ad U) = (4 − (Re tr U)²)/7`. -/
theorem price_ad (g : SU2.El) : SO.price (ad g) = (4 - (SU2.mat g).trace.re ^ 2) / 7 := by
  have h1 : SO.price (ad g) = 1 - (SO.mat (ad g)).trace.re / 7 := by
    show 1 - (Matrix.trace (SO.mat (ad g))).re / ((6 + 1 : ℕ) : ℝ) = _
    norm_num
  rw [h1, trace_ad, Complex.add_re, Complex.ofReal_re, Complex.normSq_apply, im_trace_su2]
  norm_num
  ring

/-- The plaquette identity in the `SU(2)` price `s = 1 − Re tr U / 2`: `SO.price (ad U) = (4/7) s (2 − s)`. -/
theorem price_ad_su (g : SU2.El) : SO.price (ad g) = 4 / 7 * SU2.price g * (2 - SU2.price g) := by
  have h : SU2.price g = 1 - (SU2.mat g).trace.re / 2 := by
    show 1 - (Matrix.trace (SU2.mat g)).re / ((1 + 1 : ℕ) : ℝ) = _
    norm_num
  rw [price_ad, h]
  ring

/-- The plaquette identity through the adjoint character `χ₁ = |tr U|² − 1`: `SO.price (ad U) = (3/7)(1 − χ₁/3)`. -/
theorem price_ad_adj (g : SU2.El) :
    SO.price (ad g) = 3 / 7 * (1 - (Complex.normSq (SU2.mat g).trace - 1) / 3) := by
  rw [price_ad, Complex.normSq_apply, im_trace_su2]
  ring

/-- The adjoint-action energy of an `SU(2)` configuration: `∑_p (4 − (Re tr U_p)²)/7`. -/
def adEnergy {m : Side} (U : Config SU2 m) : ℝ :=
  ∑ p : Face (Per m), (4 - (SU2.mat (faceValue U p)).trace.re ^ 2) / 7

/-- The `SO(3) ⊕ 1₄` configuration of an `SU(2)` configuration, link by link. -/
def lift (m : Side) (U : Config SU2 m) : Config SO m := fun e => ad (U e)

/-- **The `SO` Wilson energy of `ad ∘ U` is the adjoint-action energy of `U`.** -/
theorem energy_ad {m : Side} (U : Config SU2 m) : energy (lift m U) = adEnergy U := by
  unfold energy adEnergy lift
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [TwoComponent.faceValue_hom ad U p, price_ad]

/-! ## The partition functions -/

theorem measurePreserving_lift (m : Side) : MeasurePreserving (lift m) (prior SU2 m) (prior SO m) :=
  measurePreserving_pi (fun _ : Edge (Site m) => SU2.probHaar) (fun _ => SO.probHaar)
    (fun _ => measurePreserving_ad)

/-- **The `SO(3)` Wilson partition function is the `SU(2)` integral of the adjoint-action Boltzmann weight.** -/
theorem partition_SO_eq (m : Side) (β : ℝ) :
    partition SO m β = ∫ U, Real.exp (-β * adEnergy U) ∂(prior SU2 m) := by
  have hL := measurePreserving_lift m
  unfold partition
  rw [← hL.map_eq, integral_map hL.measurable.aemeasurable (bare_cont β).aestronglyMeasurable]
  congr 1
  funext U
  simp only [bare, energy_ad]

/-! ## Monopoles -/

section Monopole

/-- Their plaquette in four links: `U(y,i) U(y+i,j) U(y+j,i)⁻¹ U(y,j)⁻¹`. -/
lemma faceValue_four {R K : Type*} [AddCommGroup R] [One R] [Group K] (U : Links R K) (y : Four R)
    (i j : Axis) (h : i < j) :
    faceValue U (y, ⟨(i, j), h⟩) = U (y, i) * U (y + step i, j) * (U (y + step j, i))⁻¹ * (U (y, j))⁻¹ := by
  simp only [YM.Lattice.faceValue, YM.Lattice.square, YM.Lattice.travel, Step.read, posDir, negDir, Step.used,
    Step.vec, if_true, if_false, Bool.false_eq_true]
  have e1 : y + step i + step j - step i = y + step j := by abel
  have e2 : y + step i + step j + -step i - step j = y := by abel
  rw [e1, e2]
  group

/-- **The Bianchi identity of the elementary cube** `x`, axes `a, b, c`, in their conventions: the six faces, each
carried to `x` along one link and oriented outward, multiply to `1`:
`P_ab(x) · B P_ac(x+b) B⁻¹ · P_bc(x) · C P_ab(x+c)⁻¹ C⁻¹ · P_ac(x)⁻¹ · A P_bc(x+a)⁻¹ A⁻¹ = 1`, with
`A, B, C` the links from `x` (found by a search in the free group on the twelve links, `bianchi_search.sage`). -/
theorem cube_bianchi {R K : Type*} [AddCommGroup R] [One R] [Group K] (U : Links R K) (x : Four R)
    (a b c : Axis) (hab : a < b) (hac : a < c) (hbc : b < c) :
    faceValue U (x, ⟨(a, b), hab⟩) * (U (x, b) * faceValue U (x + step b, ⟨(a, c), hac⟩) * (U (x, b))⁻¹) *
        faceValue U (x, ⟨(b, c), hbc⟩) *
        (U (x, c) * (faceValue U (x + step c, ⟨(a, b), hab⟩))⁻¹ * (U (x, c))⁻¹) *
        (faceValue U (x, ⟨(a, c), hac⟩))⁻¹ *
        (U (x, a) * (faceValue U (x + step a, ⟨(b, c), hbc⟩))⁻¹ * (U (x, a))⁻¹) = 1 := by
  simp only [faceValue_four]
  rw [show x + step b + step a = x + step a + step b from add_right_comm _ _ _,
    show x + step c + step a = x + step a + step c from add_right_comm _ _ _,
    show x + step c + step b = x + step b + step c from add_right_comm _ _ _]
  group

/-- The real trace of a link of `SU(2)`. -/
def tr2 (V : SU2.El) : ℝ := (SU2.mat V).trace.re

lemma price_su2 (V : SU2.El) : SU2.price V = 1 - tr2 V / 2 := by
  show 1 - (Matrix.trace (SU2.mat V)).re / ((1 + 1 : ℕ) : ℝ) = _
  unfold tr2
  norm_num

lemma tr2_conj (g V : SU2.El) : tr2 (g * V * g⁻¹) = tr2 V := by
  unfold tr2
  have h : (SU2.mat (g * V * g⁻¹)).trace = (SU2.mat V).trace := by
    simp only [YM.Gauge.mat_mul, YM.Gauge.mat_inv, Matrix.trace_mul_cycle, YM.Gauge.mat_star_mul, one_mul]
  rw [h]

lemma tr2_inv (V : SU2.El) : tr2 V⁻¹ = tr2 V := by
  unfold tr2
  rw [YM.Gauge.mat_inv, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, Complex.star_def,
    Complex.conj_re]

/-- The sign of a plaquette, `sign Re tr U` (with `+1` at `Re tr U = 0`). -/
def sgn (V : SU2.El) : ℤˣ := if 0 ≤ tr2 V then 1 else -1

lemma sgn_conj (g V : SU2.El) : sgn (g * V * g⁻¹) = sgn V := by
  unfold sgn; rw [tr2_conj]

lemma sgn_inv (V : SU2.El) : sgn V⁻¹ = sgn V := by
  unfold sgn; rw [tr2_inv]

lemma negSU_mul_self : negSU * negSU = 1 := by
  apply SU2.mat_injective
  rw [YM.Gauge.mat_mul, mat_negSU, neg_mul_neg, one_mul]
  rfl

lemma negSU_comm (V : SU2.El) : negSU * V = V * negSU := by
  apply SU2.mat_injective
  rw [YM.Gauge.mat_mul, YM.Gauge.mat_mul, mat_negSU, neg_one_mul, mul_neg_one]

/-- `ℤˣ → SU(2)`: `−1 ↦ −1`. -/
def ofSign : ℤˣ →* SU2.El where
  toFun u := if u = 1 then 1 else negSU
  map_one' := if_pos rfl
  map_mul' u v := by
    have h1 : (-1 : ℤˣ) ≠ 1 := by decide
    have h2 : (-1 : ℤˣ) * -1 = 1 := by decide
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp [h1, h2, negSU_mul_self]

lemma ofSign_neg_one : ofSign (-1) = negSU := by
  show (if (-1 : ℤˣ) = 1 then (1 : SU2.El) else negSU) = negSU
  rw [if_neg (by decide)]

lemma ofSign_comm (u : ℤˣ) (V : SU2.El) : ofSign u * V = V * ofSign u := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [map_one, one_mul, mul_one]
  · rw [ofSign_neg_one]; exact negSU_comm V

/-- The sign-corrected link `σ(V) V`; its real trace is `|Re tr V|`. -/
def flip (V : SU2.El) : SU2.El := ofSign (sgn V) * V

lemma tr2_flip (V : SU2.El) : tr2 (flip V) = |tr2 V| := by
  unfold flip sgn
  split_ifs with h
  · rw [map_one, one_mul, abs_of_nonneg h]
  · rw [abs_of_neg (not_le.mp h), ofSign_neg_one]
    unfold tr2
    rw [YM.Gauge.mat_mul, mat_negSU, neg_one_mul, Matrix.trace_neg, Complex.neg_re]

/-- The signs come out of a product of sign-corrected links: they are central. -/
lemma prod_flip (l : List SU2.El) : (l.map flip).prod = ofSign (l.map sgn).prod * l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons, map_mul]
    show ofSign (sgn a) * a * (ofSign (l.map sgn).prod * l.prod) =
      ofSign (sgn a) * ofSign (l.map sgn).prod * (a * l.prod)
    calc ofSign (sgn a) * a * (ofSign (l.map sgn).prod * l.prod)
        = ofSign (sgn a) * ((a * ofSign (l.map sgn).prod) * l.prod) := by simp only [mul_assoc]
      _ = ofSign (sgn a) * ((ofSign (l.map sgn).prod * a) * l.prod) := by rw [← ofSign_comm (l.map sgn).prod a]
      _ = ofSign (sgn a) * ofSign (l.map sgn).prod * (a * l.prod) := by simp only [mul_assoc]

/-- Their chord is subadditive along a product. -/
lemma chord_prod_le (l : List SU2.El) : SU2.chord l.prod ≤ (l.map SU2.chord).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, List.map_cons, List.sum_cons]
    exact (SU2.chord_triangle a l.prod).trans (by linarith)

lemma tr2_negSU : tr2 negSU = -2 := by
  unfold tr2
  rw [re_trace_su2]
  show 2 * (suMat (-1) 0 0 0 0 0).re = -2
  simp [suMat]

lemma chord_negSU : SU2.chord negSU = 2 := by
  have h := SU2.chord_price negSU
  rw [price_su2, tr2_negSU] at h
  nlinarith [SU2.chord_nonneg negSU]

/-- **The deterministic core of the monopole cost.** Six links of `SU(2)` with product `1` whose signs
`sign Re tr` multiply to `−1`: one of them has `|Re tr| ≤ 17/9`. The sign-corrected links multiply to `−1`,
whose chord is `2`; the chord is subadditive, so one sign-corrected link has chord at least `1/3`, i.e.
`2 − |Re tr| ≥ 1/9`. -/
theorem exists_tr2_le (l : List SU2.El) (hlen : l.length = 6) (hprod : l.prod = 1)
    (hsgn : (l.map sgn).prod = -1) : ∃ V ∈ l, |tr2 V| ≤ 17 / 9 := by
  have hflip : (l.map flip).prod = negSU := by
    rw [prod_flip, hsgn, hprod, mul_one, ofSign_neg_one]
  have h2 : 2 ≤ (l.map (fun V => SU2.chord (flip V))).sum := by
    have := chord_prod_le (l.map flip)
    rw [hflip, chord_negSU, List.map_map] at this
    exact this
  have hne : l ≠ [] := by
    intro h
    rw [h] at hlen
    simp at hlen
  have hconst : (l.map (fun _ => (1 / 3 : ℝ))).sum = 2 := by
    rw [List.map_const', List.sum_replicate, hlen, nsmul_eq_mul]
    norm_num
  obtain ⟨V, hV, hle⟩ := List.exists_le_of_sum_le hne (fun _ => (1 / 3 : ℝ)) (fun V => SU2.chord (flip V))
    (by rw [hconst]; exact h2)
  refine ⟨V, hV, ?_⟩
  have hc := SU2.chord_price (flip V)
  rw [price_su2, tr2_flip] at hc
  have hle' : (1 / 3 : ℝ) ≤ SU2.chord (flip V) := hle
  nlinarith [hle', SU2.chord_nonneg (flip V)]

/-- `|Re tr U| ≤ 17/9` gives adjoint energy at least `5/81`. -/
lemma price_ad_ge {V : SU2.El} (h : |tr2 V| ≤ 17 / 9) : 5 / 81 ≤ SO.price (ad V) := by
  rw [price_ad]
  have h2 : tr2 V ^ 2 ≤ (17 / 9) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  unfold tr2 at h2
  linarith

/-- The six faces of the elementary cube at `x` with axes `a < b < c`, in the order of `cube_bianchi`. -/
def cubeFaces {m : Side} (x : Site m) (a b c : Axis) (hab : a < b) (hac : a < c) (hbc : b < c) :
    List (Face (Per m)) :=
  [(x, ⟨(a, b), hab⟩), (x + step b, ⟨(a, c), hac⟩), (x, ⟨(b, c), hbc⟩), (x + step c, ⟨(a, b), hab⟩),
    (x, ⟨(a, c), hac⟩), (x + step a, ⟨(b, c), hbc⟩)]

/-- **A monopole in the cube** `x`, axes `a < b < c`: the product of the six face signs `sign Re tr U_p` is `−1`. -/
def Monopole {m : Side} (U : Config SU2 m) (x : Site m) (a b c : Axis) (hab : a < b) (hac : a < c)
    (hbc : b < c) : Prop :=
  ((cubeFaces x a b c hab hac hbc).map fun p => sgn (faceValue U p)).prod = -1

/-- **A monopole costs action**: if the cube carries a monopole, one of its six faces has adjoint energy
`SO.price (ad U_p) = (4 − (Re tr U_p)²)/7` at least `5/81`. -/
theorem monopole_face_cost {m : Side} (U : Config SU2 m) (x : Site m) (a b c : Axis) (hab : a < b)
    (hac : a < c) (hbc : b < c) (hM : Monopole U x a b c hab hac hbc) :
    ∃ p ∈ cubeFaces x a b c hab hac hbc, 5 / 81 ≤ SO.price (ad (faceValue U p)) := by
  let l : List SU2.El :=
    [faceValue U (x, ⟨(a, b), hab⟩), U (x, b) * faceValue U (x + step b, ⟨(a, c), hac⟩) * (U (x, b))⁻¹,
      faceValue U (x, ⟨(b, c), hbc⟩), U (x, c) * (faceValue U (x + step c, ⟨(a, b), hab⟩))⁻¹ * (U (x, c))⁻¹,
      (faceValue U (x, ⟨(a, c), hac⟩))⁻¹, U (x, a) * (faceValue U (x + step a, ⟨(b, c), hbc⟩))⁻¹ * (U (x, a))⁻¹]
  have hprod : l.prod = 1 := by
    have hb := cube_bianchi U x a b c hab hac hbc
    simp only [l, List.prod_cons, List.prod_nil, mul_one]
    simp only [mul_assoc] at hb ⊢
    exact hb
  have hsgn : (l.map sgn).prod = -1 := by
    have e : l.map sgn = (cubeFaces x a b c hab hac hbc).map fun p => sgn (faceValue U p) := by
      simp only [l, cubeFaces, List.map_cons, List.map_nil, sgn_conj, sgn_inv]
    rw [e]
    exact hM
  obtain ⟨V, hV, hle⟩ := exists_tr2_le l rfl hprod hsgn
  simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hV
  rcases hV with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(x, ⟨(a, b), hab⟩), by simp [cubeFaces], price_ad_ge hle⟩
  · rw [tr2_conj] at hle
    exact ⟨(x + step b, ⟨(a, c), hac⟩), by simp [cubeFaces], price_ad_ge hle⟩
  · exact ⟨(x, ⟨(b, c), hbc⟩), by simp [cubeFaces], price_ad_ge hle⟩
  · rw [tr2_conj, tr2_inv] at hle
    exact ⟨(x + step c, ⟨(a, b), hab⟩), by simp [cubeFaces], price_ad_ge hle⟩
  · rw [tr2_inv] at hle
    exact ⟨(x, ⟨(a, c), hac⟩), by simp [cubeFaces], price_ad_ge hle⟩
  · rw [tr2_conj, tr2_inv] at hle
    exact ⟨(x + step a, ⟨(b, c), hbc⟩), by simp [cubeFaces], price_ad_ge hle⟩

/-- **A monopole costs at least `5/81` of adjoint-action energy.** -/
theorem monopole_energy {m : Side} (U : Config SU2 m) (x : Site m) (a b c : Axis) (hab : a < b)
    (hac : a < c) (hbc : b < c) (hM : Monopole U x a b c hab hac hbc) : 5 / 81 ≤ adEnergy U := by
  obtain ⟨p, -, hp⟩ := monopole_face_cost U x a b c hab hac hbc hM
  unfold adEnergy
  rw [price_ad] at hp
  refine hp.trans (Finset.single_le_sum (f := fun q : Face (Per m) =>
    (4 - (SU2.mat (faceValue U q)).trace.re ^ 2) / 7) (fun q _ => ?_) (Finset.mem_univ p))
  rw [← price_ad]
  exact (SO.price_range _).1

/-- **A monopole costs at least `β · 5/81` in the action**: the `SO(3)` Boltzmann weight of the lifted
configuration is at most `e^{−5β/81}`. -/
theorem monopole_weight {m : Side} (U : Config SU2 m) (x : Site m) (a b c : Axis) (hab : a < b)
    (hac : a < c) (hbc : b < c) (hM : Monopole U x a b c hab hac hbc) {β : ℝ} (hβ : 0 ≤ β) :
    bare β (lift m U) ≤ Real.exp (-β * (5 / 81)) := by
  unfold bare
  rw [energy_ad]
  have := monopole_energy U x a b c hab hac hbc hM
  exact Real.exp_le_exp.mpr (by nlinarith)

end Monopole

end YangMills.SO3Lift

/-! ## Axioms -/

#print axioms YangMills.SO3Lift.ad_surjective
#print axioms YangMills.SO3Lift.ad_eq_one_iff
#print axioms YangMills.SO3Lift.ad_conj_pauli
#print axioms YangMills.SO3Lift.map_ad_probHaar
#print axioms YangMills.SO3Lift.trace_ad
#print axioms YangMills.SO3Lift.price_ad
#print axioms YangMills.SO3Lift.price_ad_adj
#print axioms YangMills.SO3Lift.energy_ad
#print axioms YangMills.SO3Lift.partition_SO_eq
#print axioms YangMills.SO3Lift.cube_bianchi
#print axioms YangMills.SO3Lift.exists_tr2_le
#print axioms YangMills.SO3Lift.monopole_face_cost
#print axioms YangMills.SO3Lift.monopole_energy
#print axioms YangMills.SO3Lift.monopole_weight
