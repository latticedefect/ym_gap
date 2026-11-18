import Mathlib
import YMGap.FrobeniusPoints
import YMGap.Flip167

/-!
# The golden plane at 167 is the Frobenius of a curve: point counts over `𝔽₂`, `𝔽₄`, `𝔽₃`, `𝔽₉` (2026-11-17)

Tom, on what `HurwitzOrder.lean` left open (the eigenvalues of the walk at 167 are not traces of a Frobenius here,
so its bound is not a Hasse argument): "would lmfdb not have it"; "Yes, write both". This is the first of the two;
the second is `HalfStepLetters.lean`.

## Where this comes from

* `Flip167.lean`: on the observables of the fifteen classes that are odd under the flip, the half-steps of norm 2
  and 3 satisfy `B₂² + B₂ = 1` and `B₃² + B₃ = 1` (`golden_two`, `golden_three`). `Level167Curves.lean`: the flip
  is Frobenius on the fifteen supersingular curves.
* LMFDB (read through its connector on 2026-11-17; the rows and the queries are in
  `scratch_half_step_letters/lmfdb_rows.json`): the curve of genus two `27889.a.27889.1`,

    `y² + (x³ + x + 1) y = x⁵ − x² − x − 1`,

  of conductor `167²` and discriminant `167²`, with real multiplication, has the Euler factors of the newform
  `167.2.a.a` (the form of dimension two, with field `ℚ(√5)`) at the first twenty-five primes; at `2` and `3` they
  are `1 + T + 3T² + 2T³ + 4T⁴` and `1 + T + 5T² + 3T³ + 9T⁴`.

## What is here

`pointsC l`: the number of points of that curve over a ring whose elements are the list `l`: the solutions of the
equation, and two points at infinity (at infinity the equation is `y² + x³y = 0` in weights `(1, 3)`, with the two
solutions `y = 0` and `y = −x³`).

* The fields: `ZMod 2`, `ZMod 3`, `FrobeniusPoints.F4` (`ω² = ω + 1`), `F9` (`i² = −1`), with the lists of their
  elements (`elts2_complete`, `elts3_complete`, `FrobeniusPoints.elts4_complete`, `elts9_complete`); `F4` and `F9`
  are fields (`factF4`, `factF9`).
* **`points_two`, `points_four`, `points_three`, `points_nine`**: `4` and `10` points over `𝔽₂` and `𝔽₄`; `5` and
  `19` over `𝔽₃` and `𝔽₉`. By the kernel.
* `eulerFactor`, **`euler_two`**, **`euler_three`**: the Euler factors computed from those counts are LMFDB's.
* `traceSum`, `traceProd`: for a curve of genus two the Frobenius has two traces `a, a'` (its four eigenvalues are
  two pairs with product `q`); `a + a' = q + 1 − N₁` and `2aa' = (a + a')² − (q² + 1 − N₂) − 4q`.
  **`sumTwo_eq`, `prodTwo_eq`, `sumThree_eq`, `prodThree_eq`**: at `2` and at `3`, `a + a' = −1` and `aa' = −1`:
  the two traces are the roots of `x² + x − 1`.
* **`walk_two_frobenius`**, **`walk_three_frobenius`**: for an observable `u` of the fifteen classes odd under
  the flip, with `B = (q + 1) P` the half-step, `B²u − (a + a') Bu + (aa') u = 0`, the coefficients being the two
  numbers computed from the points of the curve. The half-step on the odd plane satisfies the equation of the
  Frobenius traces of the curve, at `2` and at `3`.
* **`golden_weil`**: a root of `x² + x − 1` has `a² ≤ 4·2`: both traces are on the rotation side of the ladder
  (`a²/q ≤ 4`) at `2`, and so at `3`. For this plane the bound of Ramanujan is Weil's bound for the curve.

## What is and is not established

Proved: the four numbers of points, the two Euler factors, the equation of the traces, and that the half-step on
the odd plane satisfies that same equation with those coefficients.

Not proved. That the curve's Jacobian is the factor of the Jacobian of the modular curve of level 167 belonging to
`167.2.a.a` (Eichler and Shimura; LMFDB's agreement of the Euler factors is data, and here it is checked at `2` and
`3`). That the equation of the counts is the characteristic equation of the Frobenius (Weil; the formulas of
`traceSum`, `traceProd` are the classical ones and are definitions here). Weil's bound itself: `golden_weil` is the
inequality for the two numbers, not a proof from the curve. The primes above `3` (the primes `5, 7, 11, 13`, and the curve at 167: `GoldenJacobian.lean`). The other twelve dimensions
(`167.2.a.b`): LMFDB has no curve or variety for them, only the form and its `L`-function; there the bound is
the certificate of `level167_two_ramanujan`. Nothing about a gauge field. Not on a route.
-/

set_option autoImplicit false

namespace YangMills.GoldenCurve

open YangMills.Flip167

/-! ## The curve and its points -/

/-- The number of solutions of `y² + (x³ + x + 1) y = x⁵ − x² − x − 1` over a ring with the elements `l`. -/
def affineC {F : Type*} [CommRing F] [DecidableEq F] (l : List F) : ℕ :=
  ((l.flatMap fun x => l.map fun y => (x, y)).filter fun p =>
    p.2 ^ 2 + (p.1 ^ 3 + p.1 + 1) * p.2 = p.1 ^ 5 - p.1 ^ 2 - p.1 - 1).length

/-- The number of points of the curve: its affine points and the two at infinity. -/
def pointsC {F : Type*} [CommRing F] [DecidableEq F] (l : List F) : ℕ := affineC l + 2

/-- The elements of the field of two elements. -/
def elts2 : List (ZMod 2) := [0, 1]

/-- The elements of the field of three elements. -/
def elts3 : List (ZMod 3) := [0, 1, 2]

/-- The field of nine elements: `i² = −1`. -/
abbrev F9 := QuadraticAlgebra (ZMod 3) (-1) 0

/-- Its nine elements. -/
def elts9 : List F9 := [⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨0, 2⟩, ⟨1, 2⟩, ⟨2, 2⟩]

/-- `x² = x + 1` has no root in the field of two elements: `F4` is a field. -/
instance factF4 : Fact (∀ r : ZMod 2, r ^ 2 ≠ 1 + 1 * r) := ⟨by decide⟩

/-- `−1` is not a square in the field of three elements: `F9` is a field. -/
instance factF9 : Fact (∀ r : ZMod 3, r ^ 2 ≠ -1 + 0 * r) := ⟨by decide⟩

theorem elts2_complete (z : ZMod 2) : z ∈ elts2 := by fin_cases z <;> decide

theorem elts3_complete (z : ZMod 3) : z ∈ elts3 := by fin_cases z <;> decide

theorem elts9_complete (z : F9) : z ∈ elts9 := by
  obtain ⟨r, i⟩ := z
  fin_cases r <;> fin_cases i <;> decide

/-- **Four points over `𝔽₂`.** -/
theorem points_two : pointsC elts2 = 4 := by decide +kernel

/-- **Ten points over `𝔽₄`.** -/
theorem points_four : pointsC FrobeniusPoints.elts4 = 10 := by decide +kernel

/-- **Five points over `𝔽₃`.** -/
theorem points_three : pointsC elts3 = 5 := by decide +kernel

/-- **Nineteen points over `𝔽₉`.** -/
theorem points_nine : pointsC elts9 = 19 := by decide +kernel

/-! ## The Euler factors and the two traces -/

/-- The Euler factor `1 + c₁T + c₂T² + q c₁T³ + q²T⁴` of a curve of genus two with `N₁` and `N₂` points over the
fields of `q` and `q²` elements. -/
def eulerFactor (q N₁ N₂ : ℤ) : List ℤ :=
  [1, N₁ - q - 1, (N₂ - q ^ 2 - 1 + (N₁ - q - 1) ^ 2) / 2, q * (N₁ - q - 1), q ^ 2]

/-- **The Euler factor at `2` is LMFDB's**, `1 + T + 3T² + 2T³ + 4T⁴`. -/
theorem euler_two : eulerFactor 2 (pointsC elts2) (pointsC FrobeniusPoints.elts4) = [1, 1, 3, 2, 4] := by
  decide +kernel

/-- **The Euler factor at `3` is LMFDB's**, `1 + T + 5T² + 3T³ + 9T⁴`. -/
theorem euler_three : eulerFactor 3 (pointsC elts3) (pointsC elts9) = [1, 1, 5, 3, 9] := by decide +kernel

/-- The sum `a + a'` of the two Frobenius traces of a curve of genus two with `N₁` points over the field of `q`
elements. -/
def traceSum (q N₁ : ℤ) : ℤ := q + 1 - N₁

/-- Their product `aa'`, from the numbers of points over the fields of `q` and `q²` elements. -/
def traceProd (q N₁ N₂ : ℤ) : ℤ := ((q + 1 - N₁) ^ 2 - (q ^ 2 + 1 - N₂) - 4 * q) / 2

/-- The sum of the traces at `2`. -/
def sumTwo : ℤ := traceSum 2 (pointsC elts2)

/-- The product of the traces at `2`. -/
def prodTwo : ℤ := traceProd 2 (pointsC elts2) (pointsC FrobeniusPoints.elts4)

/-- The sum of the traces at `3`. -/
def sumThree : ℤ := traceSum 3 (pointsC elts3)

/-- The product of the traces at `3`. -/
def prodThree : ℤ := traceProd 3 (pointsC elts3) (pointsC elts9)

theorem sumTwo_eq : sumTwo = -1 := by decide +kernel

theorem prodTwo_eq : prodTwo = -1 := by decide +kernel

theorem sumThree_eq : sumThree = -1 := by decide +kernel

theorem prodThree_eq : prodThree = -1 := by decide +kernel

/-! ## The half-step on the odd plane -/

/-- **The half-step of norm 2 on the plane odd under the flip satisfies the equation of the Frobenius traces of
the curve over `𝔽₂`**: `B²u − (a + a') Bu + (aa') u = 0` with `B = 3P`. -/
theorem walk_two_frobenius {u : Fin 15 → ℝ} (hu : FlipOdd u) (i : Fin 15) :
    9 * level167_two.walk.step (level167_two.walk.step u) i
      - (sumTwo : ℝ) * (3 * level167_two.walk.step u i) + (prodTwo : ℝ) * u i = 0 := by
  rw [sumTwo_eq, prodTwo_eq, golden_two hu i]
  push_cast
  ring

/-- **The half-step of norm 3 on the plane odd under the flip satisfies the equation of the Frobenius traces of
the curve over `𝔽₃`**: `B²u − (a + a') Bu + (aa') u = 0` with `B = 4P`. -/
theorem walk_three_frobenius {u : Fin 15 → ℝ} (hu : FlipOdd u) (i : Fin 15) :
    16 * level167_three.walk.step (level167_three.walk.step u) i
      - (sumThree : ℝ) * (4 * level167_three.walk.step u i) + (prodThree : ℝ) * u i = 0 := by
  rw [sumThree_eq, prodThree_eq, golden_three hu i]
  push_cast
  ring

/-- **Both traces are on the rotation side of the ladder**: a root of `x² + x − 1` has `a² ≤ 4·2`. -/
theorem golden_weil (a : ℝ) (h : a ^ 2 + a - 1 = 0) : a ^ 2 ≤ 4 * 2 ∧ a ^ 2 ≤ 4 * 3 := by
  have h1 : a ^ 2 = 1 - a := by linarith
  have h2 : -2 ≤ a := by nlinarith [sq_nonneg (a + 3)]
  constructor <;> linarith

end YangMills.GoldenCurve

#print axioms YangMills.GoldenCurve.points_two
#print axioms YangMills.GoldenCurve.points_four
#print axioms YangMills.GoldenCurve.points_nine
#print axioms YangMills.GoldenCurve.euler_two
#print axioms YangMills.GoldenCurve.euler_three
#print axioms YangMills.GoldenCurve.walk_two_frobenius
#print axioms YangMills.GoldenCurve.walk_three_frobenius
#print axioms YangMills.GoldenCurve.golden_weil
