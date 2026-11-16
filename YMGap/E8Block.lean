import YMGap.HalfBlock
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# A block step on `E₈`: the octonion product and the quaternions over `ℤ[φ]` (2026-11-16)

Tom: "can you use quanterion or octoanion here on e8"; "Yes, promote it".

`YMGap/HalfBlock.lean` reads `ℤ⁴` as the integer quaternions: multiplication by a quaternion `α` of norm `q` is a
half-step of a block, a similarity of scale `√q`, and `α` followed by its conjugate is the scalar block `q · ℤ⁴`.
`E₈` carries two such multiplications, and each gives a block step on it.

## Where it comes from

* The octonion product, from the thesis's seven-dimensional cross product, with the 240 unit octavians (the `E₈`
  roots) and the closure of their lattice under the product: rh-lean
  `intake/raw/plans_2026-11-01/connect_groups/Octavians.lean`. The product here is copied from it.
* The icosians (quaternions over `ℤ[φ]`), their 120 units, the `E₈` form as a twisted trace of the reduced norm,
  and multiplication by `φ` acting as `φ` on one four-dimensional space and as its conjugate on the other: rh-lean
  `intake/raw/plans_2026-10-31/golden_icosian/IcosianGroup.lean` and its `NOTES.md`. The fold itself: rh-lean
  `intake/raw/plans_2026-11-01/e8fold/E8Fold.lean`.

## The octonion half-step, in eight dimensions

`Oct R` is the octonions over a commutative ring, in coordinates.

* `Oct.normSq_mul`: the norm is multiplicative (the eight-square identity): multiplication by `α` is a similarity
  of scale `√N(α)`.
* **`Oct.conj_mul_mul`**, `Oct.mul_conj_mul`: `ᾱ (α x) = N(α) x`. Two half-steps are the scalar block. The product
  is not associative; this identity does not need it.
* `ofQ4_mul`, `normSq_ofQ4`: the quaternion half-step of `HalfBlock.lean` is this one on a quaternion line.

## The icosian step

`Ico` is a point of `ℤ[φ]⁴`, the quaternion with coordinates `a_i + b_i φ`. Its reduced norm is `A + B φ`; `A` is
the sum of the eight squares, the `E₈` form in these coordinates; `N = A² + AB − B²` is the field norm of the
reduced norm.

* `up`, `down`, `down_up`, `up_down`: the step up a level is multiplication by `φ`, a bijection of the lattice.
  Every level is the same lattice.
* `par`, `perp`, **`par_up`**, **`perp_up`**: the two squared lengths, in the two four-dimensional spaces (the
  reduced norm at `φ` and at its conjugate). The step stretches one by `φ` and shrinks the other by `1/φ`: a boost.
* **`N_up`**, `N_eq_par_mul_perp`: the product of the two squared lengths is the same at every level.
* **`N_eq_sq`**, `N_nonneg`: it is a sum of squares of integers,
  `(Σ nᵢ)² + 5 Σ_{i<j} (aᵢ bⱼ − aⱼ bᵢ)²`, with `nᵢ` the norms of the coordinates.
* **`three_term`**: `A(φx) + A(φ⁻¹x) = 3 A(x)`. Along the levels the `E₈` form satisfies a three-term recursion
  with the roots `φ²` and `φ⁻²`.
* **`A_up_mul_A_down`**, `A_sq_le`: `A(φx) A(φ⁻¹x) − A(x)² = N(x) ≥ 0`. The `E₈` form is logarithmically convex in
  the level, with the field norm as the exact defect. `loss_sq_le` of `YMGap/LossContraction.lean` has this shape.
* `mul`, `conj`, `gsmul`, `mul_phi`, **`A_mul`**, `B_mul`, `N_mul`, **`conj_mul_mul`**: the quaternion product over
  `ℤ[φ]`. A step by an icosian `α` is a similarity in each of the two spaces (the reduced norm is multiplicative in
  `ℤ[φ]`), `ᾱ (α x)` is the scalar `nrd(α)`, and the step by `φ` is the case `α = φ`.

## What is not here

* **`E₈` itself.** The identities are proved for every point of the ambient rings (`Oct ℤ`, or any commutative
  ring, and `ℤ[φ]⁴`). `E₈` is a sublattice of each in doubled coordinates: the octavians, and the icosians. That
  those sublattices are closed under the products is in the rh-lean files above and is not ported.
* The closed form `A(φⁿ x) = h₁ φ²ⁿ + h₂ φ⁻²ⁿ`. It follows from `three_term`; it is not written.
* **A gauge field, a measure, a block kernel.** Nothing here is about fields on these lattices. The only block map
  for gauge fields in this project is the deterministic quaternion half-step on `ℤ⁴`
  (`YMGap/HalfBlockKernel.lean`); the submission's levels are scalar blocks of odd side on `ℤ⁴`.
* **A contraction.** Nothing here bounds anything of the Yang–Mills construction. The file states the geometry of
  two block steps.
* A count of the half-steps of a given norm (`240 σ₃(n)` octavians; `120 σ_K(ν)` icosians, a computation in
  rh-lean's `golden_icosian/check_theta.out`).
-/

set_option autoImplicit false

namespace YangMills.E8Block

/-! ### Octonions: the half-step in eight dimensions -/

/-- An octonion in coordinates: `x0` real, `x1 … x7` the imaginary units, in the order of the thesis's
seven-dimensional cross product (rh-lean `connect_groups/Octavians.lean`). -/
@[ext] structure Oct (R : Type*) where
  x0 : R
  x1 : R
  x2 : R
  x3 : R
  x4 : R
  x5 : R
  x6 : R
  x7 : R

namespace Oct

variable {R : Type*} [CommRing R]

/-- The octonion product `(a, x)(b, y) = (ab − x·y, a y + b x + x × y)`. -/
def mul (x y : Oct R) : Oct R :=
  ⟨x.x0 * y.x0 - x.x1 * y.x1 - x.x2 * y.x2 - x.x3 * y.x3 - x.x4 * y.x4 - x.x5 * y.x5 - x.x6 * y.x6
      - x.x7 * y.x7,
    x.x0 * y.x1 + y.x0 * x.x1
      + (x.x2 * y.x3 - x.x3 * y.x2 + x.x4 * y.x5 - x.x5 * y.x4 - x.x6 * y.x7 + x.x7 * y.x6),
    x.x0 * y.x2 + y.x0 * x.x2
      + (- x.x1 * y.x3 + x.x3 * y.x1 + x.x4 * y.x6 - x.x6 * y.x4 + x.x5 * y.x7 - x.x7 * y.x5),
    x.x0 * y.x3 + y.x0 * x.x3
      + (x.x1 * y.x2 - x.x2 * y.x1 + x.x4 * y.x7 - x.x7 * y.x4 - x.x5 * y.x6 + x.x6 * y.x5),
    x.x0 * y.x4 + y.x0 * x.x4
      + (- x.x1 * y.x5 + x.x5 * y.x1 - x.x2 * y.x6 + x.x6 * y.x2 - x.x3 * y.x7 + x.x7 * y.x3),
    x.x0 * y.x5 + y.x0 * x.x5
      + (x.x1 * y.x4 - x.x4 * y.x1 - x.x2 * y.x7 + x.x7 * y.x2 + x.x3 * y.x6 - x.x6 * y.x3),
    x.x0 * y.x6 + y.x0 * x.x6
      + (x.x1 * y.x7 - x.x7 * y.x1 + x.x2 * y.x4 - x.x4 * y.x2 - x.x3 * y.x5 + x.x5 * y.x3),
    x.x0 * y.x7 + y.x0 * x.x7
      + (- x.x1 * y.x6 + x.x6 * y.x1 + x.x2 * y.x5 - x.x5 * y.x2 + x.x3 * y.x4 - x.x4 * y.x3)⟩

/-- The norm: the sum of the eight squares. -/
def normSq (x : Oct R) : R :=
  x.x0 ^ 2 + x.x1 ^ 2 + x.x2 ^ 2 + x.x3 ^ 2 + x.x4 ^ 2 + x.x5 ^ 2 + x.x6 ^ 2 + x.x7 ^ 2

/-- The conjugate. -/
def conj (x : Oct R) : Oct R := ⟨x.x0, -x.x1, -x.x2, -x.x3, -x.x4, -x.x5, -x.x6, -x.x7⟩

/-- Multiplication of every coordinate by a scalar. -/
def smul (c : R) (x : Oct R) : Oct R :=
  ⟨c * x.x0, c * x.x1, c * x.x2, c * x.x3, c * x.x4, c * x.x5, c * x.x6, c * x.x7⟩

/-- **An octonion half-step is a similarity of scale `√N(α)`**: the norm is multiplicative (the eight-square
identity). -/
theorem normSq_mul (a x : Oct R) : normSq (mul a x) = normSq a * normSq x := by
  simp only [normSq, mul]
  ring

/-- **Two octonion half-steps are the scalar block**: `ᾱ (α x) = N(α) x`. No associativity is used. -/
theorem conj_mul_mul (a x : Oct R) : mul (conj a) (mul a x) = smul (normSq a) x := by
  ext <;> simp only [mul, conj, normSq, smul] <;> ring

/-- `α (ᾱ x) = N(α) x`. -/
theorem mul_conj_mul (a x : Oct R) : mul a (mul (conj a) x) = smul (normSq a) x := by
  ext <;> simp only [mul, conj, normSq, smul] <;> ring

theorem normSq_smul (c : R) (x : Oct R) : normSq (smul c x) = c ^ 2 * normSq x := by
  simp only [normSq, smul]
  ring

theorem normSq_conj (x : Oct R) : normSq (conj x) = normSq x := by
  simp only [normSq, conj]
  ring

end Oct

/-- The integer quaternions of `YMGap/HalfBlock.lean`, on the quaternion line `x1, x2, x3` of the octonions. -/
def ofQ4 (q : HalfBlock.Q4) : Oct ℤ := ⟨q.1, q.2.1, q.2.2.1, q.2.2.2, 0, 0, 0, 0⟩

/-- **The quaternion half-step of `HalfBlock.lean` is the octonion half-step on a quaternion line.** -/
theorem ofQ4_mul (p q : HalfBlock.Q4) : ofQ4 (HalfBlock.mul p q) = Oct.mul (ofQ4 p) (ofQ4 q) := by
  ext <;> simp only [ofQ4, HalfBlock.mul, Oct.mul] <;> ring

theorem normSq_ofQ4 (q : HalfBlock.Q4) : Oct.normSq (ofQ4 q) = HalfBlock.normSq q := by
  simp only [ofQ4, HalfBlock.normSq, Oct.normSq]
  ring

/-! ### Quaternions over `ℤ[φ]`: the icosian step -/

/-- The rational part of `(a + bφ)(c + dφ)`, with `φ² = φ + 1`. -/
def gA (a b c d : ℤ) : ℤ := a * c + b * d

/-- The `φ` part of `(a + bφ)(c + dφ)`. -/
def gB (a b c d : ℤ) : ℤ := a * d + b * c + b * d

/-- A point of `ℤ[φ]⁴`: the quaternion with coordinates `a_i + b_i φ`. The icosians, doubled, are a sublattice
(rh-lean `golden_icosian/IcosianGroup.lean`), and with the form `A` below they are `E₈`. -/
@[ext] structure Ico where
  a0 : ℤ
  a1 : ℤ
  a2 : ℤ
  a3 : ℤ
  b0 : ℤ
  b1 : ℤ
  b2 : ℤ
  b3 : ℤ

namespace Ico

/-- **The `E₈` form**, in these coordinates the sum of the eight squares. It is the rational part of the reduced
norm `Σ (a_i + b_i φ)² = A + B φ`. -/
def A (x : Ico) : ℤ :=
  x.a0 ^ 2 + x.a1 ^ 2 + x.a2 ^ 2 + x.a3 ^ 2 + x.b0 ^ 2 + x.b1 ^ 2 + x.b2 ^ 2 + x.b3 ^ 2

/-- The `φ` part of the reduced norm. -/
def B (x : Ico) : ℤ :=
  (2 * x.a0 * x.b0 + x.b0 ^ 2) + (2 * x.a1 * x.b1 + x.b1 ^ 2) + (2 * x.a2 * x.b2 + x.b2 ^ 2)
    + (2 * x.a3 * x.b3 + x.b3 ^ 2)

/-- **The field norm of the reduced norm**: `(A + Bφ)(A + Bψ) = A² + AB − B²`, the product of the squared lengths
in the two four-dimensional spaces. -/
def N (x : Ico) : ℤ := A x ^ 2 + A x * B x - B x ^ 2

/-- **The step up a level**: multiplication by `φ`. `(a + bφ) φ = b + (a + b) φ`. -/
def up (x : Ico) : Ico :=
  ⟨x.b0, x.b1, x.b2, x.b3, x.a0 + x.b0, x.a1 + x.b1, x.a2 + x.b2, x.a3 + x.b3⟩

/-- **The step down a level**: multiplication by `φ⁻¹ = φ − 1`. -/
def down (x : Ico) : Ico :=
  ⟨x.b0 - x.a0, x.b1 - x.a1, x.b2 - x.a2, x.b3 - x.a3, x.a0, x.a1, x.a2, x.a3⟩

/-- The step by `φ` is a bijection of the lattice: every level is the same lattice. -/
theorem down_up (x : Ico) : down (up x) = x := by
  ext <;> simp only [up, down] <;> ring

theorem up_down (x : Ico) : up (down x) = x := by
  ext <;> simp only [up, down] <;> ring

/-- The reduced norm is multiplied by `φ² = 1 + φ`. -/
theorem A_up (x : Ico) : A (up x) = A x + B x := by
  simp only [A, B, up]
  ring

theorem B_up (x : Ico) : B (up x) = A x + 2 * B x := by
  simp only [A, B, up]
  ring

theorem A_down (x : Ico) : A (down x) = 2 * A x - B x := by
  simp only [A, B, down]
  ring

theorem B_down (x : Ico) : B (down x) = B x - A x := by
  simp only [A, B, down]
  ring

/-- **The field norm is the same at every level.** The step by `φ` stretches one four-dimensional space by `φ` and
shrinks the other by `1/φ`; the product of the two squared lengths does not change. -/
theorem N_up (x : Ico) : N (up x) = N x := by
  simp only [N, A_up, B_up]
  ring

theorem N_down (x : Ico) : N (down x) = N x := by
  simp only [N, A_down, B_down]
  ring

/-- **The `E₈` form along the levels: a three-term recursion.** `A(φx) + A(φ⁻¹x) = 3 A(x)`, since
`φ² + φ⁻² = 3`. So along the levels `A(φⁿ x) = h₁ φ²ⁿ + h₂ φ⁻²ⁿ`: the two-place height. -/
theorem three_term (x : Ico) : A (up x) + A (down x) = 3 * A x := by
  rw [A_up, A_down]
  ring

/-- **Perfect squares: the field norm is a sum of squares of integers.** With `n_i = a_i² + a_i b_i − b_i²` the
norms of the coordinates, `N = (Σ n_i)² + 5 Σ_{i<j} (a_i b_j − a_j b_i)²`. -/
theorem N_eq_sq (x : Ico) :
    N x = ((x.a0 ^ 2 + x.a0 * x.b0 - x.b0 ^ 2) + (x.a1 ^ 2 + x.a1 * x.b1 - x.b1 ^ 2)
          + (x.a2 ^ 2 + x.a2 * x.b2 - x.b2 ^ 2) + (x.a3 ^ 2 + x.a3 * x.b3 - x.b3 ^ 2)) ^ 2
      + 5 * ((x.a0 * x.b1 - x.a1 * x.b0) ^ 2 + (x.a0 * x.b2 - x.a2 * x.b0) ^ 2
          + (x.a0 * x.b3 - x.a3 * x.b0) ^ 2 + (x.a1 * x.b2 - x.a2 * x.b1) ^ 2
          + (x.a1 * x.b3 - x.a3 * x.b1) ^ 2 + (x.a2 * x.b3 - x.a3 * x.b2) ^ 2) := by
  simp only [N, A, B]
  ring

theorem N_nonneg (x : Ico) : 0 ≤ N x := by
  rw [N_eq_sq]
  positivity

/-- **The `E₈` form is logarithmically convex in the level**, with the field norm as the exact defect:
`A(φx) A(φ⁻¹x) − A(x)² = N(x)`. The same shape as `loss_sq_le` of `YMGap/LossContraction.lean`. -/
theorem A_up_mul_A_down (x : Ico) : A (up x) * A (down x) - A x ^ 2 = N x := by
  rw [A_up, A_down, N]
  ring

theorem A_sq_le (x : Ico) : A x ^ 2 ≤ A (up x) * A (down x) := by
  have h := A_up_mul_A_down x
  have h0 := N_nonneg x
  linarith

/-- The quaternion product over `ℤ[φ]`. -/
def mul (α x : Ico) : Ico where
  a0 := gA α.a0 α.b0 x.a0 x.b0 - gA α.a1 α.b1 x.a1 x.b1 - gA α.a2 α.b2 x.a2 x.b2
    - gA α.a3 α.b3 x.a3 x.b3
  a1 := gA α.a0 α.b0 x.a1 x.b1 + gA α.a1 α.b1 x.a0 x.b0 + gA α.a2 α.b2 x.a3 x.b3
    - gA α.a3 α.b3 x.a2 x.b2
  a2 := gA α.a0 α.b0 x.a2 x.b2 - gA α.a1 α.b1 x.a3 x.b3 + gA α.a2 α.b2 x.a0 x.b0
    + gA α.a3 α.b3 x.a1 x.b1
  a3 := gA α.a0 α.b0 x.a3 x.b3 + gA α.a1 α.b1 x.a2 x.b2 - gA α.a2 α.b2 x.a1 x.b1
    + gA α.a3 α.b3 x.a0 x.b0
  b0 := gB α.a0 α.b0 x.a0 x.b0 - gB α.a1 α.b1 x.a1 x.b1 - gB α.a2 α.b2 x.a2 x.b2
    - gB α.a3 α.b3 x.a3 x.b3
  b1 := gB α.a0 α.b0 x.a1 x.b1 + gB α.a1 α.b1 x.a0 x.b0 + gB α.a2 α.b2 x.a3 x.b3
    - gB α.a3 α.b3 x.a2 x.b2
  b2 := gB α.a0 α.b0 x.a2 x.b2 - gB α.a1 α.b1 x.a3 x.b3 + gB α.a2 α.b2 x.a0 x.b0
    + gB α.a3 α.b3 x.a1 x.b1
  b3 := gB α.a0 α.b0 x.a3 x.b3 + gB α.a1 α.b1 x.a2 x.b2 - gB α.a2 α.b2 x.a1 x.b1
    + gB α.a3 α.b3 x.a0 x.b0

/-- The quaternion conjugate. -/
def conj (α : Ico) : Ico := ⟨α.a0, -α.a1, -α.a2, -α.a3, α.b0, -α.b1, -α.b2, -α.b3⟩

/-- Multiplication of every coordinate by `A + Bφ`. -/
def gsmul (A B : ℤ) (x : Ico) : Ico :=
  ⟨gA A B x.a0 x.b0, gA A B x.a1 x.b1, gA A B x.a2 x.b2, gA A B x.a3 x.b3,
    gB A B x.a0 x.b0, gB A B x.a1 x.b1, gB A B x.a2 x.b2, gB A B x.a3 x.b3⟩

/-- The element `φ`. -/
def phi : Ico := ⟨0, 0, 0, 0, 1, 0, 0, 0⟩

/-- The step up a level is the quaternion step by `φ`. -/
theorem mul_phi (x : Ico) : mul phi x = up x := by
  ext <;> simp only [mul, phi, up, gA, gB] <;> ring

/-- **An icosian step is a similarity in each of the two four-dimensional spaces**: the reduced norm is
multiplicative in `ℤ[φ]`. -/
theorem A_mul (α x : Ico) : A (mul α x) = gA (A α) (B α) (A x) (B x) := by
  simp only [A, B, mul, gA, gB]
  ring

theorem B_mul (α x : Ico) : B (mul α x) = gB (A α) (B α) (A x) (B x) := by
  simp only [A, B, mul, gA, gB]
  ring

/-- The field norm is multiplicative. -/
theorem N_mul (α x : Ico) : N (mul α x) = N α * N x := by
  simp only [N, A_mul, B_mul, gA, gB]
  ring

/-- **Two icosian half-steps are the scalar block**: `ᾱ (α x) = nrd(α) x`, the reduced norm a scalar of
`ℤ[φ]`. -/
theorem conj_mul_mul (α x : Ico) : mul (conj α) (mul α x) = gsmul (A α) (B α) x := by
  ext <;> simp only [mul, conj, gsmul, A, B, gA, gB] <;> ring

open scoped goldenRatio

/-- The squared length in the first four-dimensional space: the reduced norm at `φ`. -/
noncomputable def par (x : Ico) : ℝ := (A x : ℝ) + (B x : ℝ) * φ

/-- The squared length in the second: the reduced norm at the conjugate `ψ = −1/φ`. -/
noncomputable def perp (x : Ico) : ℝ := (A x : ℝ) + (B x : ℝ) * ψ

theorem par_eq_sum_sq (x : Ico) :
    par x = ((x.a0 : ℝ) + x.b0 * φ) ^ 2 + ((x.a1 : ℝ) + x.b1 * φ) ^ 2 + ((x.a2 : ℝ) + x.b2 * φ) ^ 2
      + ((x.a3 : ℝ) + x.b3 * φ) ^ 2 := by
  simp only [par, A, B]
  push_cast
  linear_combination
    (-((x.b0 : ℝ) ^ 2 + x.b1 ^ 2 + x.b2 ^ 2 + x.b3 ^ 2)) * Real.goldenRatio_sq

theorem perp_eq_sum_sq (x : Ico) :
    perp x = ((x.a0 : ℝ) + x.b0 * ψ) ^ 2 + ((x.a1 : ℝ) + x.b1 * ψ) ^ 2 + ((x.a2 : ℝ) + x.b2 * ψ) ^ 2
      + ((x.a3 : ℝ) + x.b3 * ψ) ^ 2 := by
  simp only [perp, A, B]
  push_cast
  linear_combination
    (-((x.b0 : ℝ) ^ 2 + x.b1 ^ 2 + x.b2 ^ 2 + x.b3 ^ 2)) * Real.goldenConj_sq

theorem par_nonneg (x : Ico) : 0 ≤ par x := by
  rw [par_eq_sum_sq]
  positivity

theorem perp_nonneg (x : Ico) : 0 ≤ perp x := by
  rw [perp_eq_sum_sq]
  positivity

/-- **The step up a level stretches the first space by `φ`** (squared length by `φ²`). -/
theorem par_up (x : Ico) : par (up x) = φ ^ 2 * par x := by
  simp only [par, A_up, B_up]
  push_cast
  linear_combination (-(A x : ℝ) - (B x : ℝ) * (φ + 1)) * Real.goldenRatio_sq

/-- **and shrinks the second by `1/φ`** (squared length by `ψ² = φ⁻²`). -/
theorem perp_up (x : Ico) : perp (up x) = ψ ^ 2 * perp x := by
  simp only [perp, A_up, B_up]
  push_cast
  linear_combination (-(A x : ℝ) - (B x : ℝ) * (ψ + 1)) * Real.goldenConj_sq

/-- The field norm is the product of the two squared lengths. -/
theorem N_eq_par_mul_perp (x : Ico) : (N x : ℝ) = par x * perp x := by
  simp only [N, par, perp]
  push_cast
  linear_combination (-(A x : ℝ) * B x) * Real.goldenRatio_add_goldenConj
    - ((B x : ℝ) ^ 2) * Real.goldenRatio_mul_goldenConj

end Ico

end YangMills.E8Block
