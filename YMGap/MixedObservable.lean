import YMGap.MixedWard

/-!
# The mixed fourth response as the mean of an explicit observable (2026-11-18)

Tom, 2026-11-18: "Yes, the observable" (the first of the three pieces that the lower bound on the mixed fourth
responses of a family still needs; `CurrentMoment.lean`, "What is not here").

## Their observable

In `openai-math/lean/OAI/Probability/ClassicalON/` the mixed response is the mean of `mixedObservable`
(`MixedWard.lean`), which is `MixedAlgebra.four` (`RotationWork.lean`) on the coefficients of the configuration:
fifteen terms, one for each way of splitting the four functions `u, v, w, z` into blocks, each block giving the
derivative of the energy in the functions of the block. Their energy is a sum over the bonds with one twist on
each bond, so the derivative in a block is a sum over the bonds of a number on the bond times the product of the
functions of the block there (`weighted`), with the symmetrised products of the two axes for the numbers
(`mixedAB = ½ (AB + BA)`, `mixedAAB`, `mixedABB`, `mixedAABB`).

## The same on the lattice

On the lattice law a plaquette has four corners and the twist puts a matrix at each. The `k`-th derivative of
its trace puts `k` matrices on the corners in every way: `ordw U [Z₁, …, Z_k]` is the sum, over the ways of
giving each of `Z₁, …, Z_k` a corner, of the trace of the plaquette with those matrices at their corners,
multiplied in the order of the list where two share a corner. So the derivative in a block is a sum over the
plaquettes of a form on the corners, not a number times a product: `ordE`.

* Section 1 (real numbers): `alt_tuples`, the alternating sum over four signs of a sum over four indices keeps
  the tuples of four different indices, sixteen times. `bell_tuples`: the fourth derivative of `exp(−β E)` at a
  combination of four directions is a sum over four indices. `fourObs`: the fifteen terms, with the ordered forms
  symmetrised (`sym2`, `sym3`, `sym4`); `symB_eq_four`.
* Section 2 (one plaquette): `ordw`; `iter_eq_ordw` (the `k`-th derivative of the word with one axis at each
  corner is `ordw` of `k` copies of the axes); `ordw_entry_add`, `ordw_entry_smul` (linear in each entry);
  `abs_ordw_le` (bounded by the size times the product, over the entries, of the sum of their norms at the four
  corners).
* Section 3 (the cell): `ordE`, `naiveE2_ordE`; the four directions `dirY` (`0`: `f` along `A`, `1`: `h` along
  `A`, `2`: `g` along `B`, `3`: `k` along `B`, each with the differences of its function at the corners);
  `ord1`, …, `ord4`, the ordered forms of the energy in the directions;

  **`mixedObs`**: `fourObs` on them. With `G_S = −β ·` (the symmetrised form of the directions in `S`):

    `G₀₁₂₃ + Σ_j G_j G_{rest} + G₀₁G₂₃ + G₀₂G₁₃ + G₀₃G₁₂ + Σ_{a<b} G_a G_b G_{rest} + G₀G₁G₂G₃`.

  **`alt_fourthObs2`**: the alternating sum over the four signs of the fourth-order observables of
  `(ε₁ f + ε₂ h) A + (ε₃ g + ε₄ k) B` is `384 · mixedObs`, at every configuration.

  **`mixedR_eq_mean`**: `MixedWard.mixedR` is the mean of `mixedObs` against the Wilson weight.
  `integrable_mixedObs`. `ord1_eq_Lg`: the first-order forms are the currents of `MixedWard.lean`, of the
  differences of the functions (`exactSp_self`); `abs_ordE_le`.

## What is not here

* **The contraction over the family** (their `four_family_contraction`, `familyObservable_contraction`): the sum
  over the pairs of a family as the square of the paired current plus eleven sums in the kernel. On the lattice
  the kernel is over pairs of corners of plaquettes. (Same day, `FamilyContraction.lean`: proved;
  `four_family_contraction`, `mixedObs_eq_four`, `family_contraction`, `family_mean`.)
* **The eleven bounds** (their `norm_familyRemainder_le`), with `CurrentMoment.current_moment`.
* Complex profiles: `mixedObs` is for four real functions; `MixedWard.mixedC` is a combination of eight of them.

`FamilyBlockStart` is not reduced. No door uses this file.
-/

namespace YangMills

namespace MixedObservable

open MeasureTheory

noncomputable section

/-! ### 1. Four signs and four directions -/

section tuples

open MixedWard

/-- A sign, as an integer. -/
def sgZ : Bool → ℤ
  | true => 1
  | false => -1

/-- The four signs, as integers. -/
def epsZ (s : T4) : Fin 4 → ℤ := ![sgZ s.1, sgZ s.2.1, sgZ s.2.2.1, sgZ s.2.2.2]

/-- The four signs, as a vector. -/
def eps (s : T4) : Fin 4 → ℝ := ![sg s.1, sg s.2.1, sg s.2.2.1, sg s.2.2.2]

/-- Four indices, all different. -/
abbrev dist4 (j0 j1 j2 j3 : Fin 4) : Prop :=
  j0 ≠ j1 ∧ j0 ≠ j2 ∧ j0 ≠ j3 ∧ j1 ≠ j2 ∧ j1 ≠ j3 ∧ j2 ≠ j3

/-- The sum over the signs of the product of the four signs and of four more of them: sixteen when the four
are different, zero otherwise. -/
theorem alt_epsZ : ∀ j0 j1 j2 j3 : Fin 4,
    (∑ s : T4, epsZ s 0 * epsZ s 1 * epsZ s 2 * epsZ s 3
        * (epsZ s j0 * epsZ s j1 * epsZ s j2 * epsZ s j3))
      = if dist4 j0 j1 j2 j3 then 16 else 0 := by
  decide +kernel

lemma sg_cast (b : Bool) : sg b = ((sgZ b : ℤ) : ℝ) := by
  cases b <;> simp [sg, sgZ]

lemma eps_cast (s : T4) (j : Fin 4) : eps s j = ((epsZ s j : ℤ) : ℝ) := by
  fin_cases j <;> simp [eps, epsZ, sg_cast]

lemma sgn_eq (s : T4) : sgn s = eps s 0 * eps s 1 * eps s 2 * eps s 3 := rfl

theorem alt_eps (j0 j1 j2 j3 : Fin 4) :
    ∑ s : T4, sgn s * (eps s j0 * eps s j1 * eps s j2 * eps s j3)
      = if dist4 j0 j1 j2 j3 then 16 else 0 := by
  have h := congrArg (fun z : ℤ => (z : ℝ)) (alt_epsZ j0 j1 j2 j3)
  simp only [Int.cast_sum, Int.cast_mul, ← eps_cast] at h
  simp only [sgn_eq]
  rw [h]
  split_ifs <;> simp

/-- **The alternating sum of a sum over four indices** keeps the tuples of four different indices. -/
theorem alt_tuples (c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ s : T4, sgn s * ∑ j0, ∑ j1, ∑ j2, ∑ j3,
        eps s j0 * eps s j1 * eps s j2 * eps s j3 * c j0 j1 j2 j3
      = 16 * ∑ j0, ∑ j1, ∑ j2, ∑ j3, if dist4 j0 j1 j2 j3 then c j0 j1 j2 j3 else 0 := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j0 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j1 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j2 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j3 _ => ?_
  have h := alt_eps j0 j1 j2 j3
  calc ∑ s : T4, sgn s * (eps s j0 * eps s j1 * eps s j2 * eps s j3 * c j0 j1 j2 j3)
      = (∑ s : T4, sgn s * (eps s j0 * eps s j1 * eps s j2 * eps s j3)) * c j0 j1 j2 j3 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        ring
    _ = 16 * if dist4 j0 j1 j2 j3 then c j0 j1 j2 j3 else 0 := by
        rw [h]
        split_ifs <;> ring

/-- The fourth derivative of `exp(−β E)` at no twist, divided by the weight, in the first four derivatives of
`E`. -/
def bell4 (β x1 x2 x3 x4 : ℝ) : ℝ :=
  -β * x4 + β ^ 2 * (4 * (x1 * x3) + 3 * x2 ^ 2) - 6 * β ^ 3 * (x1 ^ 2 * x2) + β ^ 4 * x1 ^ 4

/-- The same with the four derivatives taken in four directions, in a given order. -/
def ctot (β : ℝ) (a1 : Fin 4 → ℝ) (a2 : Fin 4 → Fin 4 → ℝ) (a3 : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (a4 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (j0 j1 j2 j3 : Fin 4) : ℝ :=
  -β * a4 j0 j1 j2 j3 + β ^ 2 * (4 * (a1 j0 * a3 j1 j2 j3) + 3 * (a2 j0 j1 * a2 j2 j3))
    - 6 * β ^ 3 * (a1 j0 * a1 j1 * a2 j2 j3) + β ^ 4 * (a1 j0 * a1 j1 * a1 j2 * a1 j3)

lemma sum1_mul_sum3 (x : Fin 4 → ℝ) (y : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ i, x i) * (∑ j, ∑ k, ∑ m, y j k m) = ∑ i, ∑ j, ∑ k, ∑ m, x i * y j k m := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.mul_sum]

lemma sum2_mul_sum2 (x y : Fin 4 → Fin 4 → ℝ) :
    (∑ i, ∑ j, x i j) * (∑ k, ∑ m, y k m) = ∑ i, ∑ j, ∑ k, ∑ m, x i j * y k m := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.mul_sum]

/-- **The fourth derivative at a combination of four directions is a sum over four indices.** -/
theorem bell_tuples (β : ℝ) (ε : Fin 4 → ℝ) (a1 : Fin 4 → ℝ) (a2 : Fin 4 → Fin 4 → ℝ)
    (a3 : Fin 4 → Fin 4 → Fin 4 → ℝ) (a4 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    bell4 β (∑ j, ε j * a1 j) (∑ j0, ∑ j1, ε j0 * ε j1 * a2 j0 j1)
        (∑ j0, ∑ j1, ∑ j2, ε j0 * ε j1 * ε j2 * a3 j0 j1 j2)
        (∑ j0, ∑ j1, ∑ j2, ∑ j3, ε j0 * ε j1 * ε j2 * ε j3 * a4 j0 j1 j2 j3)
      = ∑ j0, ∑ j1, ∑ j2, ∑ j3, ε j0 * ε j1 * ε j2 * ε j3 * ctot β a1 a2 a3 a4 j0 j1 j2 j3 := by
  have h13 : (∑ j, ε j * a1 j) * (∑ j0, ∑ j1, ∑ j2, ε j0 * ε j1 * ε j2 * a3 j0 j1 j2)
      = ∑ j0, ∑ j1, ∑ j2, ∑ j3, ε j0 * a1 j0 * (ε j1 * ε j2 * ε j3 * a3 j1 j2 j3) :=
    sum1_mul_sum3 _ _
  have h11 : (∑ j, ε j * a1 j) ^ 2 = ∑ j0, ∑ j1, ε j0 * a1 j0 * (ε j1 * a1 j1) := by
    rw [pow_two]
    exact Finset.sum_mul_sum _ _ _ _
  have h22 : (∑ j0, ∑ j1, ε j0 * ε j1 * a2 j0 j1) ^ 2
      = ∑ j0, ∑ j1, ∑ j2, ∑ j3, ε j0 * ε j1 * a2 j0 j1 * (ε j2 * ε j3 * a2 j2 j3) := by
    rw [pow_two]
    exact sum2_mul_sum2 _ _
  have h112 : (∑ j, ε j * a1 j) ^ 2 * (∑ j0, ∑ j1, ε j0 * ε j1 * a2 j0 j1)
      = ∑ j0, ∑ j1, ∑ j2, ∑ j3, ε j0 * a1 j0 * (ε j1 * a1 j1) * (ε j2 * ε j3 * a2 j2 j3) := by
    rw [h11]
    exact sum2_mul_sum2 _ _
  have h1111 : (∑ j, ε j * a1 j) ^ 4
      = ∑ j0, ∑ j1, ∑ j2, ∑ j3, ε j0 * a1 j0 * (ε j1 * a1 j1) * (ε j2 * a1 j2 * (ε j3 * a1 j3)) := by
    rw [show (∑ j, ε j * a1 j) ^ 4 = (∑ j, ε j * a1 j) ^ 2 * (∑ j, ε j * a1 j) ^ 2 by ring, h11]
    exact sum2_mul_sum2 _ _
  unfold bell4
  rw [h13, h22, h112, h1111]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j0 _ => Finset.sum_congr rfl fun j1 _ =>
    Finset.sum_congr rfl fun j2 _ => Finset.sum_congr rfl fun j3 _ => ?_
  unfold ctot
  ring

/-- The sum over the orderings of four different directions of the ordered expression. -/
def symB (β : ℝ) (a1 : Fin 4 → ℝ) (a2 : Fin 4 → Fin 4 → ℝ) (a3 : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (a4 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ j0, ∑ j1, ∑ j2, ∑ j3, if dist4 j0 j1 j2 j3 then ctot β a1 a2 a3 a4 j0 j1 j2 j3 else 0

/-- **The alternating sum over the signs of the fourth derivative at the signed combination** is sixteen times
the sum over the orderings. -/
theorem alt_bell (β : ℝ) (a1 : Fin 4 → ℝ) (a2 : Fin 4 → Fin 4 → ℝ) (a3 : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (a4 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ s : T4, sgn s * bell4 β (∑ j, eps s j * a1 j) (∑ j0, ∑ j1, eps s j0 * eps s j1 * a2 j0 j1)
        (∑ j0, ∑ j1, ∑ j2, eps s j0 * eps s j1 * eps s j2 * a3 j0 j1 j2)
        (∑ j0, ∑ j1, ∑ j2, ∑ j3, eps s j0 * eps s j1 * eps s j2 * eps s j3 * a4 j0 j1 j2 j3)
      = 16 * symB β a1 a2 a3 a4 := by
  simp only [bell_tuples]
  exact alt_tuples _

/-- A form of two directions, symmetrised. -/
def sym2 (a2 : Fin 4 → Fin 4 → ℝ) (i j : Fin 4) : ℝ := (a2 i j + a2 j i) / 2

/-- A form of three directions, symmetrised. -/
def sym3 (a3 : Fin 4 → Fin 4 → Fin 4 → ℝ) (i j k : Fin 4) : ℝ :=
  (a3 i j k + a3 i k j + a3 j i k + a3 j k i + a3 k i j + a3 k j i) / 6

/-- The form of the four directions, symmetrised. -/
def sym4 (a4 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  (a4 0 1 2 3 + a4 0 1 3 2 + a4 0 2 1 3 + a4 0 2 3 1 + a4 0 3 1 2 + a4 0 3 2 1
    + a4 1 0 2 3 + a4 1 0 3 2 + a4 1 2 0 3 + a4 1 2 3 0 + a4 1 3 0 2 + a4 1 3 2 0
    + a4 2 0 1 3 + a4 2 0 3 1 + a4 2 1 0 3 + a4 2 1 3 0 + a4 2 3 0 1 + a4 2 3 1 0
    + a4 3 0 1 2 + a4 3 0 2 1 + a4 3 1 0 2 + a4 3 1 2 0 + a4 3 2 0 1 + a4 3 2 1 0) / 24

/-- **The fifteen terms** (their `MixedAlgebra.four`): one for each way of splitting the four directions into
blocks, a block `S` giving `−β` times the symmetrised form of the directions in `S`. -/
def fourObs (β : ℝ) (a1 : Fin 4 → ℝ) (a2 : Fin 4 → Fin 4 → ℝ) (a3 : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (a4 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  -β * sym4 a4
    + β ^ 2 * (a1 0 * sym3 a3 1 2 3 + a1 1 * sym3 a3 0 2 3 + a1 2 * sym3 a3 0 1 3
        + a1 3 * sym3 a3 0 1 2
        + sym2 a2 0 1 * sym2 a2 2 3 + sym2 a2 0 2 * sym2 a2 1 3 + sym2 a2 0 3 * sym2 a2 1 2)
    - β ^ 3 * (a1 0 * a1 1 * sym2 a2 2 3 + a1 0 * a1 2 * sym2 a2 1 3 + a1 0 * a1 3 * sym2 a2 1 2
        + a1 1 * a1 2 * sym2 a2 0 3 + a1 1 * a1 3 * sym2 a2 0 2 + a1 2 * a1 3 * sym2 a2 0 1)
    + β ^ 4 * (a1 0 * a1 1 * a1 2 * a1 3)

/-- The sum over the twenty-four orderings is twenty-four times the fifteen terms. -/
theorem symB_eq_four (β : ℝ) (a1 : Fin 4 → ℝ) (a2 : Fin 4 → Fin 4 → ℝ)
    (a3 : Fin 4 → Fin 4 → Fin 4 → ℝ) (a4 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    symB β a1 a2 a3 a4 = 24 * fourObs β a1 a2 a3 a4 := by
  unfold symB
  simp only [Fin.sum_univ_four]
  simp only [dist4, ne_eq, Fin.isValue, Fin.reduceEq, not_true_eq_false, not_false_eq_true,
    and_self, and_true, and_false, if_true, if_false, add_zero, zero_add]
  unfold ctot fourObs sym2 sym3 sym4
  ring

end tuples

/-! ### 2. A plaquette with a list of matrices put on its corners in every way -/

section word

open scoped Matrix.Norms.L2Operator
open TwistCalculus CommutatorForm FourthWard CommutatorBound TwoSidedWard

variable {n : ℕ}

/-- **The plaquette with a list of matrices put on its corners in every way.** Each entry of the list is a
matrix for each corner; `ordw U [Z₁, …, Z_k] P₀ P₁ P₂ P₃` is the sum, over the ways of giving each entry a
corner, of the trace of the plaquette with `P_c` times the entries given to the corner `c`, in the order of the
list, at the corner `c`. -/
def ordw (U : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    List (Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ → ℝ
  | [], P0, P1, P2, P3 => q4 U P0 P1 P2 P3
  | Z :: r, P0, P1, P2, P3 =>
      ordw U r (P0 * Z 0) P1 P2 P3 + ordw U r P0 (P1 * Z 1) P2 P3 + ordw U r P0 P1 (P2 * Z 2) P3
        + ordw U r P0 P1 P2 (P3 * Z 3)

/-- **The `k`-th derivative of the word with one axis at each corner** is the plaquette with `k` copies of the
axes put on its corners in every way. -/
theorem iter_eq_ordw (X U : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ∀ k a b c d : ℕ, iter ones (wordm X U) k a b c d 0
      = ordw U (List.replicate k X) (X 0 ^ a) (X 1 ^ b) (X 2 ^ c) (X 3 ^ d)
  | 0, a, b, c, d => wordm_zero' U X a b c d
  | k + 1, a, b, c, d => by
      show ones 0 * iter ones (wordm X U) k (a + 1) b c d 0
          + ones 1 * iter ones (wordm X U) k a (b + 1) c d 0
          + ones 2 * iter ones (wordm X U) k a b (c + 1) d 0
          + ones 3 * iter ones (wordm X U) k a b c (d + 1) 0
        = ordw U (List.replicate k X) (X 0 ^ a * X 0) (X 1 ^ b) (X 2 ^ c) (X 3 ^ d)
          + ordw U (List.replicate k X) (X 0 ^ a) (X 1 ^ b * X 1) (X 2 ^ c) (X 3 ^ d)
          + ordw U (List.replicate k X) (X 0 ^ a) (X 1 ^ b) (X 2 ^ c * X 2) (X 3 ^ d)
          + ordw U (List.replicate k X) (X 0 ^ a) (X 1 ^ b) (X 2 ^ c) (X 3 ^ d * X 3)
      rw [iter_eq_ordw X U k (a + 1) b c d, iter_eq_ordw X U k a (b + 1) c d,
        iter_eq_ordw X U k a b (c + 1) d, iter_eq_ordw X U k a b c (d + 1)]
      simp only [ones, one_mul, pow_succ]

variable (U : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)

lemma q4_add0 (M0 N0 M1 M2 M3 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    q4 U (M0 + N0) M1 M2 M3 = q4 U M0 M1 M2 M3 + q4 U N0 M1 M2 M3 := by
  unfold q4
  simp only [add_mul, tr6_add]

lemma q4_add1 (M0 M1 N1 M2 M3 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    q4 U M0 (M1 + N1) M2 M3 = q4 U M0 M1 M2 M3 + q4 U M0 N1 M2 M3 := by
  unfold q4
  simp only [add_mul, mul_add, tr6_add]

lemma q4_add2 (M0 M1 M2 N2 M3 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    q4 U M0 M1 (M2 + N2) M3 = q4 U M0 M1 M2 M3 + q4 U M0 M1 N2 M3 := by
  unfold q4
  simp only [add_mul, mul_add, tr6_add]

lemma q4_add3 (M0 M1 M2 M3 N3 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    q4 U M0 M1 M2 (M3 + N3) = q4 U M0 M1 M2 M3 + q4 U M0 M1 M2 N3 := by
  unfold q4
  simp only [add_mul, mul_add, tr6_add]

/-! #### Linear in what is already at each corner -/

lemma ordw_add0 (L : List (Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
    (P0 P0' P1 P2 P3 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ordw U L (P0 + P0') P1 P2 P3 = ordw U L P0 P1 P2 P3 + ordw U L P0' P1 P2 P3 := by
  induction L generalizing P0 P0' P1 P2 P3 with
  | nil => simp only [ordw, q4_add0]
  | cons Z r ih =>
      simp only [ordw, add_mul, ih]
      ring

lemma ordw_add1 (L : List (Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
    (P0 P1 P1' P2 P3 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ordw U L P0 (P1 + P1') P2 P3 = ordw U L P0 P1 P2 P3 + ordw U L P0 P1' P2 P3 := by
  induction L generalizing P0 P1 P1' P2 P3 with
  | nil => simp only [ordw, q4_add1]
  | cons Z r ih =>
      simp only [ordw, add_mul, ih]
      ring

lemma ordw_add2 (L : List (Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
    (P0 P1 P2 P2' P3 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ordw U L P0 P1 (P2 + P2') P3 = ordw U L P0 P1 P2 P3 + ordw U L P0 P1 P2' P3 := by
  induction L generalizing P0 P1 P2 P2' P3 with
  | nil => simp only [ordw, q4_add2]
  | cons Z r ih =>
      simp only [ordw, add_mul, ih]
      ring

lemma ordw_add3 (L : List (Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
    (P0 P1 P2 P3 P3' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ordw U L P0 P1 P2 (P3 + P3') = ordw U L P0 P1 P2 P3 + ordw U L P0 P1 P2 P3' := by
  induction L generalizing P0 P1 P2 P3 P3' with
  | nil => simp only [ordw, q4_add3]
  | cons Z r ih =>
      simp only [ordw, add_mul, ih]
      ring

lemma ordw_smul0 (c : ℝ) (L : List (Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
    (P0 P1 P2 P3 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ordw U L (c • P0) P1 P2 P3 = c * ordw U L P0 P1 P2 P3 := by
  induction L generalizing P0 P1 P2 P3 with
  | nil => simp only [ordw, q4_smul0]
  | cons Z r ih =>
      simp only [ordw, smul_mul_assoc, ih]
      ring

lemma ordw_smul1 (c : ℝ) (L : List (Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
    (P0 P1 P2 P3 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ordw U L P0 (c • P1) P2 P3 = c * ordw U L P0 P1 P2 P3 := by
  induction L generalizing P0 P1 P2 P3 with
  | nil => simp only [ordw, q4_smul1]
  | cons Z r ih =>
      simp only [ordw, smul_mul_assoc, ih]
      ring

lemma ordw_smul2 (c : ℝ) (L : List (Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
    (P0 P1 P2 P3 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ordw U L P0 P1 (c • P2) P3 = c * ordw U L P0 P1 P2 P3 := by
  induction L generalizing P0 P1 P2 P3 with
  | nil => simp only [ordw, q4_smul2]
  | cons Z r ih =>
      simp only [ordw, smul_mul_assoc, ih]
      ring

lemma ordw_smul3 (c : ℝ) (L : List (Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
    (P0 P1 P2 P3 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ordw U L P0 P1 P2 (c • P3) = c * ordw U L P0 P1 P2 P3 := by
  induction L generalizing P0 P1 P2 P3 with
  | nil => simp only [ordw, q4_smul3]
  | cons Z r ih =>
      simp only [ordw, smul_mul_assoc, ih]
      ring

/-! #### Linear in each entry of the list -/

theorem ordw_entry_add (L1 : List (Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
    (Z Z' : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (L2 : List (Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
    (P0 P1 P2 P3 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ordw U (L1 ++ (Z + Z') :: L2) P0 P1 P2 P3
      = ordw U (L1 ++ Z :: L2) P0 P1 P2 P3 + ordw U (L1 ++ Z' :: L2) P0 P1 P2 P3 := by
  induction L1 generalizing P0 P1 P2 P3 with
  | nil =>
      simp only [List.nil_append, ordw, Pi.add_apply, mul_add, ordw_add0, ordw_add1, ordw_add2,
        ordw_add3]
      ring
  | cons Y r ih =>
      simp only [List.cons_append, ordw, ih]
      ring

theorem ordw_entry_smul (L1 : List (Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) (c : ℝ)
    (Z : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (L2 : List (Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
    (P0 P1 P2 P3 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ordw U (L1 ++ (c • Z) :: L2) P0 P1 P2 P3 = c * ordw U (L1 ++ Z :: L2) P0 P1 P2 P3 := by
  induction L1 generalizing P0 P1 P2 P3 with
  | nil =>
      simp only [List.nil_append, ordw, Pi.smul_apply, mul_smul_comm, ordw_smul0, ordw_smul1,
        ordw_smul2, ordw_smul3]
      ring
  | cons Y r ih =>
      simp only [List.cons_append, ordw, ih]
      ring

/-- An entry that is a combination of four directions. -/
theorem ordw_entry_sum (L1 : List (Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) (ε : Fin 4 → ℝ)
    (Y : Fin 4 → Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (L2 : List (Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
    (P0 P1 P2 P3 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ordw U (L1 ++ (∑ j, ε j • Y j) :: L2) P0 P1 P2 P3
      = ∑ j, ε j * ordw U (L1 ++ Y j :: L2) P0 P1 P2 P3 := by
  simp only [Fin.sum_univ_four, ordw_entry_add, ordw_entry_smul]

/-! #### Bounded -/

lemma abs_q4_le (hU : ∀ i, ‖U i‖ ≤ 1) (P0 P1 P2 P3 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    |q4 U P0 P1 P2 P3| ≤ ((n + 1 : ℕ) : ℝ) * (‖P0‖ * ‖P1‖ * ‖P2‖ * ‖P3‖) := by
  unfold q4
  refine (abs_tr6_le _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have h := norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le
    (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le (le_refl ‖P0‖) (hU 0)) (le_refl ‖P1‖))
      (hU 1)) (le_refl ‖P2‖)) (hU 2)) (le_refl ‖P3‖)) (hU 3)
  refine h.trans (le_of_eq ?_)
  ring

/-- The size of an entry: the sum of its norms at the four corners. -/
def entryNorm (Z : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : ℝ := ‖Z 0‖ + ‖Z 1‖ + ‖Z 2‖ + ‖Z 3‖

lemma entryNorm_nonneg (Z : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : 0 ≤ entryNorm Z := by
  unfold entryNorm
  positivity

/-- **The plaquette with a list of matrices on its corners is bounded** by the size of the matrices times the
product, over the entries, of the sum of their norms at the four corners. -/
theorem abs_ordw_le (hU : ∀ i, ‖U i‖ ≤ 1) (L : List (Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
    (P0 P1 P2 P3 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    |ordw U L P0 P1 P2 P3|
      ≤ ((n + 1 : ℕ) : ℝ) * (‖P0‖ * ‖P1‖ * ‖P2‖ * ‖P3‖) * (L.map entryNorm).prod := by
  induction L generalizing P0 P1 P2 P3 with
  | nil =>
      simp only [ordw, List.map_nil, List.prod_nil, mul_one]
      exact abs_q4_le U hU P0 P1 P2 P3
  | cons Z r ih =>
      have hR0 : 0 ≤ (r.map entryNorm).prod := List.prod_nonneg (by
        intro x hx
        obtain ⟨Y, _, rfl⟩ := List.mem_map.mp hx
        exact entryNorm_nonneg Y)
      obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (r.map entryNorm).prod := ⟨_, rfl⟩
      rw [← hR] at hR0
      have h0 : |ordw U r (P0 * Z 0) P1 P2 P3|
          ≤ ((n + 1 : ℕ) : ℝ) * (‖P0‖ * ‖Z 0‖ * ‖P1‖ * ‖P2‖ * ‖P3‖) * R := by
        refine (ih (P0 * Z 0) P1 P2 P3).trans ?_
        rw [← hR]
        gcongr
        exact norm_mul_le _ _
      have h1 : |ordw U r P0 (P1 * Z 1) P2 P3|
          ≤ ((n + 1 : ℕ) : ℝ) * (‖P0‖ * (‖P1‖ * ‖Z 1‖) * ‖P2‖ * ‖P3‖) * R := by
        refine (ih P0 (P1 * Z 1) P2 P3).trans ?_
        rw [← hR]
        gcongr
        exact norm_mul_le _ _
      have h2 : |ordw U r P0 P1 (P2 * Z 2) P3|
          ≤ ((n + 1 : ℕ) : ℝ) * (‖P0‖ * ‖P1‖ * (‖P2‖ * ‖Z 2‖) * ‖P3‖) * R := by
        refine (ih P0 P1 (P2 * Z 2) P3).trans ?_
        rw [← hR]
        gcongr
        exact norm_mul_le _ _
      have h3 : |ordw U r P0 P1 P2 (P3 * Z 3)|
          ≤ ((n + 1 : ℕ) : ℝ) * (‖P0‖ * ‖P1‖ * ‖P2‖ * (‖P3‖ * ‖Z 3‖)) * R := by
        refine (ih P0 P1 P2 (P3 * Z 3)).trans ?_
        rw [← hR]
        gcongr
        exact norm_mul_le _ _
      show |ordw U r (P0 * Z 0) P1 P2 P3 + ordw U r P0 (P1 * Z 1) P2 P3
          + ordw U r P0 P1 (P2 * Z 2) P3 + ordw U r P0 P1 P2 (P3 * Z 3)|
        ≤ ((n + 1 : ℕ) : ℝ) * (‖P0‖ * ‖P1‖ * ‖P2‖ * ‖P3‖) * ((Z :: r).map entryNorm).prod
      rw [List.map_cons, List.prod_cons, ← hR]
      refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add h0 h1)) h2)) h3).trans (le_of_eq ?_))
      unfold entryNorm
      ring

end word

/-! ### 3. The cell: the ordered forms of the energy, and the observable -/

section cell

open scoped Matrix.Norms.L2Operator
open TwistCalculus CornerTwist PinnedStiffness CommutatorForm FourthWard CommutatorBound TwoSidedWard
open MixedWard

variable {g : GaugeGroup} {l : ℕ+}

/-- **The ordered form of the energy**: a list of fields of matrices on the corners of the plaquettes, put on the
corners of each plaquette in every way, summed over the plaquettes. With `k` copies of the axes of a twist it is
the `k`-th derivative of the energy of the twist (`naiveE2_ordE`). -/
def ordE (Y : List (Site l × Directions → Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ))
    (W : Configuration g l) : ℝ :=
  -∑ p : Site l × Directions,
    ordw (matsN W p) (Y.map fun y => y p) 1 1 1 1 / ((g.n + 1 : ℕ) : ℝ)

lemma naiveE2_ordE (F : Site l × Axis → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) {k : ℕ}
    (hk : k ≠ 0) (W : Configuration g l) :
    naiveE2 F k 0 W = ordE (List.replicate k (gensN2 F)) W := by
  unfold naiveE2 genE ordE
  rw [if_neg hk, zero_sub]
  simp only [iter_eq_ordw, pow_zero, List.map_replicate]

/-- Linear in each entry: an entry that is a combination of four directions. -/
theorem ordE_entry_sum (W : Configuration g l)
    (L1 L2 : List (Site l × Directions → Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ))
    (ε : Fin 4 → ℝ)
    (Y : Fin 4 → Site l × Directions → Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) :
    ordE (L1 ++ (∑ j, ε j • Y j) :: L2) W = ∑ j, ε j * ordE (L1 ++ Y j :: L2) W := by
  have key : ∀ o : Site l × Directions → Fin 4 → ℝ,
      -∑ p, (∑ j, ε j * o p j) / ((g.n + 1 : ℕ) : ℝ)
        = ∑ j, ε j * -∑ p, o p j / ((g.n + 1 : ℕ) : ℝ) := by
    intro o
    simp only [Finset.sum_div, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, mul_div_assoc]
    rw [Finset.sum_comm]
  unfold ordE
  simp only [List.map_append, List.map_cons, Finset.sum_apply, Pi.smul_apply, ordw_entry_sum]
  exact key fun p j =>
    ordw (matsN W p) (List.map (fun y => y p) L1 ++ Y j p :: List.map (fun y => y p) L2) 1 1 1 1

variable (W : Configuration g l) (ε : Fin 4 → ℝ)
  (Y : Fin 4 → Site l × Directions → Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)

lemma ordE_expand1 : ordE [∑ j, ε j • Y j] W = ∑ j, ε j * ordE [Y j] W :=
  ordE_entry_sum W [] [] ε Y

lemma ordE_expand2 :
    ordE [∑ j, ε j • Y j, ∑ j, ε j • Y j] W = ∑ j0, ∑ j1, ε j0 * ε j1 * ordE [Y j0, Y j1] W := by
  have h0 := ordE_entry_sum W [] [∑ j, ε j • Y j] ε Y
  have h1 := fun j0 => ordE_entry_sum W [Y j0] [] ε Y
  simp only [List.nil_append, List.cons_append] at h0 h1
  rw [h0]
  simp only [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j0 _ => Finset.sum_congr rfl fun j1 _ => ?_
  ring

lemma ordE_expand3 :
    ordE [∑ j, ε j • Y j, ∑ j, ε j • Y j, ∑ j, ε j • Y j] W
      = ∑ j0, ∑ j1, ∑ j2, ε j0 * ε j1 * ε j2 * ordE [Y j0, Y j1, Y j2] W := by
  have h0 := ordE_entry_sum W [] [∑ j, ε j • Y j, ∑ j, ε j • Y j] ε Y
  have h1 := fun j0 => ordE_entry_sum W [Y j0] [∑ j, ε j • Y j] ε Y
  have h2 := fun j0 j1 => ordE_entry_sum W [Y j0, Y j1] [] ε Y
  simp only [List.nil_append, List.cons_append] at h0 h1 h2
  rw [h0]
  simp only [h1, h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j0 _ => Finset.sum_congr rfl fun j1 _ =>
    Finset.sum_congr rfl fun j2 _ => ?_
  ring

lemma ordE_expand4 :
    ordE [∑ j, ε j • Y j, ∑ j, ε j • Y j, ∑ j, ε j • Y j, ∑ j, ε j • Y j] W
      = ∑ j0, ∑ j1, ∑ j2, ∑ j3, ε j0 * ε j1 * ε j2 * ε j3 * ordE [Y j0, Y j1, Y j2, Y j3] W := by
  have h0 := ordE_entry_sum W [] [∑ j, ε j • Y j, ∑ j, ε j • Y j, ∑ j, ε j • Y j] ε Y
  have h1 := fun j0 => ordE_entry_sum W [Y j0] [∑ j, ε j • Y j, ∑ j, ε j • Y j] ε Y
  have h2 := fun j0 j1 => ordE_entry_sum W [Y j0, Y j1] [∑ j, ε j • Y j] ε Y
  have h3 := fun j0 j1 j2 => ordE_entry_sum W [Y j0, Y j1, Y j2] [] ε Y
  simp only [List.nil_append, List.cons_append] at h0 h1 h2 h3
  rw [h0]
  simp only [h1, h2, h3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j0 _ => Finset.sum_congr rfl fun j1 _ =>
    Finset.sum_congr rfl fun j2 _ => Finset.sum_congr rfl fun j3 _ => ?_
  ring

/-! #### The four directions -/

variable (A B : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (f gg h k : Site l × Axis → ℝ)

/-- The four functions, in the order of the directions: `f`, `h` (along `A`), `g`, `k` (along `B`). -/
def fn4 : Fin 4 → Site l × Axis → ℝ := ![f, h, gg, k]

/-- The axes of the four directions: `A`, `A`, `B`, `B`. -/
def ax4 : Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ := ![A, A, B, B]

/-- **The four directions**: at every corner of every plaquette, the difference of the function of the direction
between the link after the corner and the link before it, times the axis of the direction. -/
def dirY (j : Fin 4) (p : Site l × Directions) :
    Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ :=
  fun i => (fn4 f gg h k j (nextL p i) - fn4 f gg h k j (prevL p i)) • ax4 A B j

/-- The axes of the naive two-sided twist of `(ε₁ f + ε₂ h) A + (ε₃ g + ε₄ k) B` are the signed combination of
the four directions. -/
lemma gens_signed (s : T4) :
    gensN2 (planeF A B (fS f h s) (gS gg k s)) = ∑ j, eps s j • dirY A B f gg h k j := by
  funext p i
  show (sg s.1 * f (nextL p i) + sg s.2.1 * h (nextL p i)) • A
        + (sg s.2.2.1 * gg (nextL p i) + sg s.2.2.2 * k (nextL p i)) • B
      - ((sg s.1 * f (prevL p i) + sg s.2.1 * h (prevL p i)) • A
        + (sg s.2.2.1 * gg (prevL p i) + sg s.2.2.2 * k (prevL p i)) • B)
    = (∑ j, eps s j • dirY A B f gg h k j) p i
  rw [Fin.sum_univ_four]
  show _ = sg s.1 • ((f (nextL p i) - f (prevL p i)) • A)
      + sg s.2.1 • ((h (nextL p i) - h (prevL p i)) • A)
      + sg s.2.2.1 • ((gg (nextL p i) - gg (prevL p i)) • B)
      + sg s.2.2.2 • ((k (nextL p i) - k (prevL p i)) • B)
  module

/-- The ordered forms of the energy in the four directions: first order. -/
def ord1 (W : Configuration g l) (j : Fin 4) : ℝ := ordE [dirY A B f gg h k j] W

/-- Second order. -/
def ord2 (W : Configuration g l) (j0 j1 : Fin 4) : ℝ :=
  ordE [dirY A B f gg h k j0, dirY A B f gg h k j1] W

/-- Third order. -/
def ord3 (W : Configuration g l) (j0 j1 j2 : Fin 4) : ℝ :=
  ordE [dirY A B f gg h k j0, dirY A B f gg h k j1, dirY A B f gg h k j2] W

/-- Fourth order. -/
def ord4 (W : Configuration g l) (j0 j1 j2 j3 : Fin 4) : ℝ :=
  ordE [dirY A B f gg h k j0, dirY A B f gg h k j1, dirY A B f gg h k j2, dirY A B f gg h k j3] W

lemma naive_one (s : T4) :
    naiveE2 (planeF A B (fS f h s) (gS gg k s)) 1 0 W = ∑ j, eps s j * ord1 A B f gg h k W j := by
  rw [naiveE2_ordE _ one_ne_zero, gens_signed]
  exact ordE_expand1 W (eps s) (dirY A B f gg h k)

lemma naive_two (s : T4) :
    naiveE2 (planeF A B (fS f h s) (gS gg k s)) 2 0 W
      = ∑ j0, ∑ j1, eps s j0 * eps s j1 * ord2 A B f gg h k W j0 j1 := by
  rw [naiveE2_ordE _ two_ne_zero, gens_signed]
  exact ordE_expand2 W (eps s) (dirY A B f gg h k)

lemma naive_three (s : T4) :
    naiveE2 (planeF A B (fS f h s) (gS gg k s)) 3 0 W
      = ∑ j0, ∑ j1, ∑ j2, eps s j0 * eps s j1 * eps s j2 * ord3 A B f gg h k W j0 j1 j2 := by
  rw [naiveE2_ordE _ three_ne_zero, gens_signed]
  exact ordE_expand3 W (eps s) (dirY A B f gg h k)

lemma naive_four (s : T4) :
    naiveE2 (planeF A B (fS f h s) (gS gg k s)) 4 0 W
      = ∑ j0, ∑ j1, ∑ j2, ∑ j3,
          eps s j0 * eps s j1 * eps s j2 * eps s j3 * ord4 A B f gg h k W j0 j1 j2 j3 := by
  rw [naiveE2_ordE _ four_ne_zero, gens_signed]
  exact ordE_expand4 W (eps s) (dirY A B f gg h k)

/-- **The mixed observable** (their `mixedObservable`): the fifteen terms on the ordered forms of the energy in
the four directions `f A`, `h A`, `g B`, `k B`. -/
def mixedObs (β : ℝ) (W : Configuration g l) : ℝ :=
  fourObs β (ord1 A B f gg h k W) (ord2 A B f gg h k W) (ord3 A B f gg h k W) (ord4 A B f gg h k W)

/-- **The alternating sum of the fourth-order observables is the mixed observable**, at every configuration:
the sum over four signs, with the product of the signs, of the fourth derivative of the weight along the naive
two-sided twist of `(ε₁ f + ε₂ h) A + (ε₃ g + ε₄ k) B`, divided by the weight, is `384` times the fifteen
terms. -/
theorem alt_fourthObs2 (β : ℝ) :
    ∑ s : T4, sgn s * fourthObs2 (planeF A B (fS f h s) (gS gg k s)) β W
      = 384 * mixedObs A B f gg h k β W := by
  have hb : ∀ s : T4, fourthObs2 (planeF A B (fS f h s) (gS gg k s)) β W
      = bell4 β (∑ j, eps s j * ord1 A B f gg h k W j)
          (∑ j0, ∑ j1, eps s j0 * eps s j1 * ord2 A B f gg h k W j0 j1)
          (∑ j0, ∑ j1, ∑ j2, eps s j0 * eps s j1 * eps s j2 * ord3 A B f gg h k W j0 j1 j2)
          (∑ j0, ∑ j1, ∑ j2, ∑ j3,
            eps s j0 * eps s j1 * eps s j2 * eps s j3 * ord4 A B f gg h k W j0 j1 j2 j3) := by
    intro s
    rw [← naive_one W A B f gg h k s, ← naive_two W A B f gg h k s, ← naive_three W A B f gg h k s,
      ← naive_four W A B f gg h k s]
    rfl
  simp only [hb]
  rw [alt_bell, symB_eq_four]
  unfold mixedObs
  ring

variable (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (β : ℝ) (haar : Measure g.image)
  [IsProbabilityMeasure haar]

lemma integrable_signed (hA : A ∈ g.lieAlgebra) (hB : B ∈ g.lieAlgebra) (V : Configuration g l)
    (s : T4) :
    Integrable (fun W : Configuration g l =>
      fourthObs2 (planeF A B (fS f h s) (gS gg k s)) β W * Real.exp (-β * wilsonEnergy W))
      (pinnedLaw Λ haar V) := by
  have hi := integrable_wt (pinnedLaw Λ haar V)
    (naive2_family (planeF A B (fS f h s) (gS gg k s)) (planeF_mem A B _ _ hA hB)) β 4 0
  exact hi.congr (ae_of_all _ fun W => wt_naive2_four _ β W)

omit [DecidablePred (· ∈ Λ)] [IsProbabilityMeasure haar] in
lemma mixedObs_weight (W : Configuration g l) :
    mixedObs A B f gg h k β W * Real.exp (-β * wilsonEnergy W)
      = (1 / 384) * ∑ s : T4, sgn s
          * (fourthObs2 (planeF A B (fS f h s) (gS gg k s)) β W * Real.exp (-β * wilsonEnergy W)) := by
  have e : ∑ s : T4, sgn s
        * (fourthObs2 (planeF A B (fS f h s) (gS gg k s)) β W * Real.exp (-β * wilsonEnergy W))
      = (∑ s : T4, sgn s * fourthObs2 (planeF A B (fS f h s) (gS gg k s)) β W)
        * Real.exp (-β * wilsonEnergy W) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [e, alt_fourthObs2]
  ring

/-- The mixed observable against the Wilson weight is integrable. -/
theorem integrable_mixedObs (hA : A ∈ g.lieAlgebra) (hB : B ∈ g.lieAlgebra) (V : Configuration g l) :
    Integrable (fun W : Configuration g l =>
      mixedObs A B f gg h k β W * Real.exp (-β * wilsonEnergy W)) (pinnedLaw Λ haar V) := by
  have hs := (integrable_finsetSum (Finset.univ : Finset T4) fun s _ =>
    (integrable_signed A B f gg h k Λ β haar hA hB V s).const_mul (sgn s)).const_mul (1 / 384 : ℝ)
  exact hs.congr (ae_of_all _ fun W => (mixedObs_weight A B f gg h k β W).symm)

/-- **The mixed fourth response is the mean of the mixed observable** against the Wilson weight, under the law
of the pinned cell. -/
theorem mixedR_eq_mean (hA : A ∈ g.lieAlgebra) (hB : B ∈ g.lieAlgebra) (V : Configuration g l) :
    mixedR A B Λ β haar V f gg h k
      = ∫ W, mixedObs A B f gg h k β W * Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V := by
  unfold mixedR FR2
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun s _ =>
    (integrable_signed A B f gg h k Λ β haar hA hB V s).const_mul (sgn s), ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun W => (mixedObs_weight A B f gg h k β W).symm)

/-! #### The first-order forms are the currents; the forms are bounded -/

omit [DecidablePred (· ∈ Λ)] in
/-- The speeds of the exact twist of one function on both sides are its differences at the corners. -/
lemma exactSp_self (φ : Site l × Axis → ℝ) (p : Site l × Directions) (i : Fin 4) :
    exactSp φ φ p i = φ (nextL p i) - φ (prevL p i) := by
  fin_cases i <;> rfl

omit [DecidablePred (· ∈ Λ)] [IsProbabilityMeasure haar] in
/-- **The first-order forms are the currents** of `MixedWard.lean`: the current, along the axis of the direction,
of the differences of its function. -/
theorem ord1_eq_Lg (j : Fin 4) :
    ord1 A B f gg h k W j
      = Lg (ax4 A B j) W (exactSp (fn4 f gg h k j) (fn4 f gg h k j)) := by
  unfold ord1 ordE Lg
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  show ordw (matsN W p) [dirY A B f gg h k j p] 1 1 1 1
    = ln (ax4 A B j) (matsN W p) (exactSp (fn4 f gg h k j) (fn4 f gg h k j) p)
  unfold ln
  simp only [ordw, one_mul, dirY, q4_smul0, q4_smul1, q4_smul2, q4_smul3, exactSp_self]

omit [DecidablePred (· ∈ Λ)] [IsProbabilityMeasure haar] in
/-- **The ordered forms are bounded**, at every configuration: by the sum over the plaquettes of the product,
over the entries, of the sum of their norms at the four corners. -/
theorem abs_ordE_le
    (L : List (Site l × Directions → Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)) :
    |ordE L W| ≤ ∑ p : Site l × Directions, (L.map fun y => entryNorm (y p)).prod := by
  unfold ordE
  rw [abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  have hN : (0 : ℝ) < ((g.n + 1 : ℕ) : ℝ) := by positivity
  rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
  have hb := abs_ordw_le (matsN W p) (fun i => norm_mats_le W _ _ _ i) (L.map fun y => y p) 1 1 1 1
  refine hb.trans (le_of_eq ?_)
  rw [List.map_map, norm_one]
  show ((g.n + 1 : ℕ) : ℝ) * (1 * 1 * 1 * 1) * (List.map (fun y => entryNorm (y p)) L).prod
    = (List.map (fun y => entryNorm (y p)) L).prod * ((g.n + 1 : ℕ) : ℝ)
  ring

end cell

end

end MixedObservable

end YangMills
