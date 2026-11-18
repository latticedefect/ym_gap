import Mathlib
import YMGap.QuaternionLadder
import YMGap.LatticeClasses

/-!
# The Hurwitz order with its product: units, half-steps by trace, and Hasse's argument (2026-11-17)

Tom, on the list "Not done" of `QuaternionLadder.lean` (the product of Hurwitz quaternions is not set up; no count
of half-steps of a norm by their trace beyond the units; `N(π − 1)` as a number of points is not joined;
`s ≤ 4` is Cauchy–Schwarz for one quaternion, not Ramanujan for a walk): "chase this". This file is the first,
the second and the fourth; the third is `FrobeniusPoints.lean`.

## Where this comes from

`QuaternionLadder.lean` wrote a Hurwitz quaternion in doubled coordinates, which carry the norm and the trace and
no product. `HalfBlock.lean` has the product of integer quaternions. `LatticeClasses.lean` has the walk between
classes, its bound `Ramanujan`, the family with one class (`oneClass`, whose bound is empty) and the bound at 167
by a certificate (`level167_two_ramanujan`, `ramanujan_of_certificate`: a sum of squares).

## What is here

**1. The order and its product.** `Hur`: `a ω + b i + c j + d k` with integers `a, b, c, d` and
`ω = (1 + i + j + k)/2`; every Hurwitz quaternion is one of these, once (`double`, `isHurwitz_double`,
`exists_double`, `double_injective`). `Hur.mul`: the product, with integer coefficients; **`double_mul`**: it is
the quaternion product of `HalfBlock` (the product of the doubles is twice the double of the product), so no
division is used. `mul_assoc`, `one_mul`, `mul_one`. `norm`, `tr`, `conj`: `four_norm`, `tr_double`,
**`norm_mul`** (the norm is multiplicative), `conj_mul` (`ᾱ α = N(α)`), `norm_sub_one`
(`N(α − 1) = N(α) − tr α + 1`). `ladderOf`, `ladderOf_double`, `ladderOf_le_four`.

**2. The units.** `halfSteps n`: all elements of norm `n`, for `n ≤ 3` (`mem_halfSteps`). `length_one`:
twenty-four units; with `norm_mul` and `conj_mul` they are a group. **`units_orders`**: a unit of trace `0` has
`u² = −1`; of trace `1`, `u³ = −1`; of trace `−1`, `u³ = 1`; of trace `±2` it is `±1`. With `count_one` (six,
eight, eight, one, one): the six units at the corner `i` of `(2,3,∞)` (ladder value `0`) are the square roots of
`−1`, of order four; the sixteen at the corner `ρ` (ladder value `1`) are the cube roots of `∓1`, of order six
and three; the two at the cusp are `±1`. The orders of the stabilisers of the two corners in `SL₂(ℤ)`, four and
six, are the orders of these units.

**3. The half-steps by trace.** `countBy n t`: the number of elements of norm `n` and trace `t`.

| norm | trace `−3` | `−2` | `−1` | `0` | `1` | `2` | `3` | all |
|---|---|---|---|---|---|---|---|---|
| 1 | | 1 | 8 | 6 | 8 | 1 | | 24 |
| 2 | | 6 | 0 | 12 | 0 | 6 | | 24 |
| 3 | 8 | 12 | 24 | 8 | 24 | 12 | 8 | 96 |

(`count_one`, `count_two`, `count_three`, `length_two`, `length_three`.) By `norm_sub_one` the distance
`N(α − 1)` is `n + 1 − t`: at norm two it is `1, 3, 5` for `6, 12, 6` half-steps, and no half-step of norm two has
trace `±1`; at norm three it is `1, …, 7`. **`mean_ladder`**: the sum of `tr²` over the half-steps of norm `n` is
`n` times their number, for `n = 1, 2, 3`: the mean ladder value of a half-step is `1`, the value of the corner
`ρ`. `onePlusOmega`, `onePlusI`: `(1 + ω)² = 3ω`, `(1 + ω)³ = 3(i + j + k)`, `(1 + i)² = 2i`, with the product
(`onePlusOmega_sq`, `onePlusOmega_cube`, `onePlusI_sq`); `double_onePlusOmega`: it is the element of
`QuaternionLadder`.

**4. One quaternion and the walk.** `norm_lin`: `N(m + nα) = m² + mn·tr α + n²·N(α)`. **`hasse_iff`**: a form
`m² + mnt + n²q` is nonnegative on the integers exactly when `t² ≤ 4q`. So `tr_sq_le` (`tr² ≤ 4N`, the ladder
value at most `4`) is the nonnegativity of the norm on the lattice `ℤ + ℤα`: Hasse's argument, which for a
Frobenius is the Riemann hypothesis of its curve. `pencil_eq_norm`: the pencil `1 − z·tr α + z²·N(α)` at an
integer `z` is the norm of `1 − zα`. `defect_eq`: `4N − tr²` is a sum of three squares.
`halfSteps_three_oneClass`: the `96` half-steps of norm three are `24` times the count `q + 1` of the family
`oneClass 3`.

So the two statements stand as follows. For one half-step, `4q − t²` is a sum of three squares (`defect_eq`). For
the walk on the classes of an order, the bound `Ramanujan` says `4q M − BᵀMB` is nonnegative off the constants;
at 167 it is proved by writing it as a sum of squares (`level167_two_ramanujan`). For the Hurwitz order the walk
has one class and the bound is empty (`oneClass_ramanujan`): every half-step of norm `q` leads back to the same
lattice, and the only eigenvalue is `q + 1`, beyond the edge. The two meet only for an order with more than one
class.

## What is not established

That the eigenvalues of the walk at 167 are traces of something whose norm form is positive (Eichler and Shimura:
the Frobenius of the Jacobian of the modular curve), which would make the certificate a consequence of a
Hasse argument: not here, and not in the thesis as a proof. The fifteen orders of the quaternion algebra of
discriminant 167, whose elements of norm 2 are the half-steps of `level167_two`: not set up. A general count by
trace (class numbers of imaginary quadratic orders): the three rows above are by the kernel. The mean ladder
value `1` is proved for the three norms, not in general (it is the symmetry of the four coordinates). Nothing
about a gauge field. Not on a route.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.HurwitzOrder

open YangMills.QuaternionLadder (IsHurwitz)

/-- A Hurwitz quaternion `a ω + b i + c j + d k`, with `ω = (1 + i + j + k)/2`. -/
@[ext] structure Hur where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving DecidableEq

namespace Hur

/-! ## 1. The order and its product -/

/-- The double of a Hurwitz quaternion: an integer quaternion whose four coordinates have one parity. -/
def double (x : Hur) : HalfBlock.Q4 := (x.a, x.a + 2 * x.b, x.a + 2 * x.c, x.a + 2 * x.d)

/-- Twice an integer quaternion. -/
def twice (x : HalfBlock.Q4) : HalfBlock.Q4 := (2 * x.1, 2 * x.2.1, 2 * x.2.2.1, 2 * x.2.2.2)

/-- The product of two Hurwitz quaternions, in the basis `ω, i, j, k`. -/
def mul (x y : Hur) : Hur where
  a := -x.a * y.a - x.b * y.a - x.c * y.a - x.d * y.a - x.a * y.b - 2 * x.b * y.b - x.a * y.c
    - 2 * x.c * y.c - x.a * y.d - 2 * x.d * y.d
  b := x.a * y.a + x.b * y.a + x.c * y.a + x.a * y.b + x.b * y.b + x.c * y.c - x.d * y.c + x.a * y.d
    + x.c * y.d + x.d * y.d
  c := x.a * y.a + x.c * y.a + x.d * y.a + x.a * y.b + x.b * y.b + x.d * y.b + x.a * y.c + x.c * y.c
    - x.b * y.d + x.d * y.d
  d := x.a * y.a + x.b * y.a + x.d * y.a + x.b * y.b - x.c * y.b + x.a * y.c + x.b * y.c + x.c * y.c
    + x.a * y.d + x.d * y.d

/-- The quaternion `1 = 2ω − i − j − k`. -/
def one : Hur := ⟨2, -1, -1, -1⟩

/-- `ω = (1 + i + j + k)/2`. -/
def omega : Hur := ⟨1, 0, 0, 0⟩

/-- The quaternion `i`. -/
def I : Hur := ⟨0, 1, 0, 0⟩

def neg (x : Hur) : Hur := ⟨-x.a, -x.b, -x.c, -x.d⟩

def add (x y : Hur) : Hur := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩

def sub (x y : Hur) : Hur := ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩

/-- The norm. -/
def norm (x : Hur) : ℤ := x.a ^ 2 + x.a * x.b + x.b ^ 2 + x.a * x.c + x.c ^ 2 + x.a * x.d + x.d ^ 2

/-- The trace. -/
def tr (x : Hur) : ℤ := x.a

/-- The conjugate. -/
def conj (x : Hur) : Hur := ⟨x.a, -x.a - x.b, -x.a - x.c, -x.a - x.d⟩

/-- The double has four coordinates of one parity. -/
theorem isHurwitz_double (x : Hur) : IsHurwitz (double x) := by
  show x.a % 2 = (x.a + 2 * x.b) % 2 ∧ (x.a + 2 * x.b) % 2 = (x.a + 2 * x.c) % 2 ∧
    (x.a + 2 * x.c) % 2 = (x.a + 2 * x.d) % 2
  refine ⟨by omega, by omega, by omega⟩

/-- Every integer quaternion with four coordinates of one parity is a double. -/
theorem exists_double {x : HalfBlock.Q4} (hx : IsHurwitz x) : ∃ h : Hur, double h = x := by
  obtain ⟨p, q, r, s⟩ := x
  obtain ⟨h1, h2, h3⟩ := hx
  have h1' : p % 2 = q % 2 := h1
  have h2' : q % 2 = r % 2 := h2
  have h3' : r % 2 = s % 2 := h3
  refine ⟨⟨p, (q - p) / 2, (r - p) / 2, (s - p) / 2⟩, ?_⟩
  show (p, p + 2 * ((q - p) / 2), p + 2 * ((r - p) / 2), p + 2 * ((s - p) / 2)) = (p, q, r, s)
  rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
  refine ⟨rfl, by omega, by omega, by omega⟩

theorem double_injective : Function.Injective double := by
  intro x y h
  have h' : (x.a, x.a + 2 * x.b, x.a + 2 * x.c, x.a + 2 * x.d) =
      (y.a, y.a + 2 * y.b, y.a + 2 * y.c, y.a + 2 * y.d) := h
  rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at h'
  obtain ⟨ha, hb, hc, hd⟩ := h'
  ext
  · exact ha
  · omega
  · omega
  · omega

/-- **The product is the quaternion product**: the product of the doubles is twice the double of the
product. -/
theorem double_mul (x y : Hur) : HalfBlock.mul (double x) (double y) = twice (double (mul x y)) := by
  simp only [double, mul, HalfBlock.mul, twice, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem mul_assoc (x y z : Hur) : mul (mul x y) z = mul x (mul y z) := by
  ext <;> simp only [mul] <;> ring

theorem one_mul (x : Hur) : mul one x = x := by
  ext <;> simp only [mul, one] <;> ring

theorem mul_one (x : Hur) : mul x one = x := by
  ext <;> simp only [mul, one] <;> ring

/-- Four times the norm is the norm of the double. -/
theorem four_norm (x : Hur) : 4 * norm x = HalfBlock.normSq (double x) := by
  simp only [norm, double, HalfBlock.normSq]
  ring

theorem norm_nonneg (x : Hur) : 0 ≤ norm x := by
  have h := four_norm x
  have h2 := QuaternionLadder.normSq_nonneg (double x)
  omega

/-- The trace of the double, as an integer quaternion, is twice the trace. -/
theorem tr_double (x : Hur) : QuaternionLadder.tr (double x) = 2 * tr x := rfl

/-- **The norm is multiplicative.** -/
theorem norm_mul (x y : Hur) : norm (mul x y) = norm x * norm y := by
  simp only [norm, mul]
  ring

/-- `ᾱ α = N(α)`. -/
theorem conj_mul (x : Hur) : mul (conj x) x = ⟨2 * norm x, -norm x, -norm x, -norm x⟩ := by
  ext <;> simp only [mul, conj, norm] <;> ring

/-- `N(α − 1) = N(α) − tr α + 1`. -/
theorem norm_sub_one (x : Hur) : norm (sub x one) = norm x - tr x + 1 := by
  simp only [norm, sub, one, tr]
  ring

/-- The ladder value of a Hurwitz quaternion: the trace squared over the norm. -/
def ladderOf (x : Hur) : ℝ := (tr x : ℝ) ^ 2 / (norm x : ℝ)

/-- It is the ladder value of the double. -/
theorem ladderOf_double (x : Hur) : QuaternionLadder.ladderOf (double x) = ladderOf x := by
  unfold QuaternionLadder.ladderOf ladderOf
  rw [tr_double, ← four_norm]
  push_cast
  rw [show ((2 : ℝ) * (tr x : ℝ)) ^ 2 = 4 * (tr x : ℝ) ^ 2 by ring, mul_div_mul_left _ _ four_ne_zero]

theorem ladderOf_le_four (x : Hur) : ladderOf x ≤ 4 := by
  rw [← ladderOf_double]
  exact QuaternionLadder.ladderOf_le_four _

/-! ## 2. The elements of norm at most three -/

/-- The coordinates an element of norm at most three can have. -/
def range3 : List ℤ := [-3, -2, -1, 0, 1, 2, 3]

/-- The elements with coordinates in `[−3, 3]`. -/
def box : List Hur :=
  range3.flatMap fun a => range3.flatMap fun b => range3.flatMap fun c => range3.map fun d => (⟨a, b, c, d⟩ : Hur)

/-- The Hurwitz quaternions of norm `n` (all of them, for `n ≤ 3`). -/
def halfSteps (n : ℤ) : List Hur := box.filter fun x => norm x = n

/-- An element of norm at most three has every coordinate between `−3` and `3`. -/
theorem coord_bound (x : Hur) (h : norm x ≤ 3) :
    (-3 ≤ x.a ∧ x.a ≤ 3) ∧ (-3 ≤ x.b ∧ x.b ≤ 3) ∧ (-3 ≤ x.c ∧ x.c ≤ 3) ∧ (-3 ≤ x.d ∧ x.d ≤ 3) := by
  have h4 := four_norm x
  have hs : x.a ^ 2 + (x.a + 2 * x.b) ^ 2 + (x.a + 2 * x.c) ^ 2 + (x.a + 2 * x.d) ^ 2 ≤ 12 := by
    have h5 : HalfBlock.normSq (double x) =
        x.a ^ 2 + (x.a + 2 * x.b) ^ 2 + (x.a + 2 * x.c) ^ 2 + (x.a + 2 * x.d) ^ 2 := rfl
    omega
  have key : ∀ t : ℤ, t ^ 2 ≤ 12 → -3 ≤ t ∧ t ≤ 3 := by
    intro t ht
    have h16 : t ^ 2 < 4 ^ 2 := by omega
    obtain ⟨h1, h2⟩ := abs_lt_of_sq_lt_sq' h16 (by norm_num)
    omega
  have s0 := sq_nonneg x.a
  have sb := sq_nonneg (x.a + 2 * x.b)
  have sc := sq_nonneg (x.a + 2 * x.c)
  have sd := sq_nonneg (x.a + 2 * x.d)
  have ha := key x.a (by linarith)
  have hb := key (x.a + 2 * x.b) (by linarith)
  have hc := key (x.a + 2 * x.c) (by linarith)
  have hd := key (x.a + 2 * x.d) (by linarith)
  refine ⟨ha, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

/-- For `n ≤ 3`, `halfSteps n` lists all Hurwitz quaternions of norm `n`. -/
theorem mem_halfSteps {n : ℤ} (hn : n ≤ 3) (x : Hur) : x ∈ halfSteps n ↔ norm x = n := by
  unfold halfSteps
  rw [List.mem_filter]
  simp only [decide_eq_true_eq]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := coord_bound x (h ▸ hn)
  obtain ⟨a, b, c, d⟩ := x
  simp only at a1 a2 b1 b2 c1 c2 d1 d2
  simp only [box, List.mem_flatMap, List.mem_map, range3, List.mem_cons, List.not_mem_nil, or_false,
    Hur.mk.injEq]
  refine ⟨a, ?_, b, ?_, c, ?_, d, ?_, rfl, rfl, rfl, rfl⟩ <;> omega

/-- The Hurwitz order has twenty-four units. -/
theorem length_one : (halfSteps 1).length = 24 := by decide +kernel

/-- Twenty-four elements of norm two. -/
theorem length_two : (halfSteps 2).length = 24 := by decide +kernel

/-- Ninety-six elements of norm three. -/
theorem length_three : (halfSteps 3).length = 96 := by decide +kernel

/-- **The orders of the units, by their trace.** Trace `0`: a square root of `−1`. Trace `1`: a cube root of
`−1`. Trace `−1`: a cube root of `1`. Trace `±2`: `±1`. -/
theorem units_orders :
    (∀ u ∈ halfSteps 1, tr u = 0 → mul u u = neg one) ∧
    (∀ u ∈ halfSteps 1, tr u = 1 → mul u (mul u u) = neg one) ∧
    (∀ u ∈ halfSteps 1, tr u = -1 → mul u (mul u u) = one) ∧
    (∀ u ∈ halfSteps 1, tr u = 2 → u = one) ∧
    (∀ u ∈ halfSteps 1, tr u = -2 → u = neg one) := by decide +kernel

/-! ## 3. The half-steps by trace -/

/-- The number of Hurwitz quaternions of norm `n` and trace `t` (for `n ≤ 3`). -/
def countBy (n t : ℤ) : ℕ := ((halfSteps n).filter fun x => tr x = t).length

/-- The units by trace: `1, 8, 6, 8, 1` at the traces `−2, …, 2`. -/
theorem count_one :
    [countBy 1 (-2), countBy 1 (-1), countBy 1 0, countBy 1 1, countBy 1 2] = [1, 8, 6, 8, 1] := by
  decide +kernel

/-- **Norm two by trace**: `6, 0, 12, 0, 6` at the traces `−2, …, 2`. No half-step of norm two has trace `±1`. -/
theorem count_two :
    [countBy 2 (-2), countBy 2 (-1), countBy 2 0, countBy 2 1, countBy 2 2] = [6, 0, 12, 0, 6] := by
  decide +kernel

/-- **Norm three by trace**: `8, 12, 24, 8, 24, 12, 8` at the traces `−3, …, 3`. -/
theorem count_three :
    [countBy 3 (-3), countBy 3 (-2), countBy 3 (-1), countBy 3 0, countBy 3 1, countBy 3 2, countBy 3 3] =
      [8, 12, 24, 8, 24, 12, 8] := by
  decide +kernel

/-- **The mean ladder value of a half-step is one**: the sum of `tr²` over the elements of norm `n` is `n` times
their number, for `n = 1, 2, 3`. -/
theorem mean_ladder :
    ((halfSteps 1).map fun x => tr x ^ 2).sum = 1 * ((halfSteps 1).length : ℤ) ∧
    ((halfSteps 2).map fun x => tr x ^ 2).sum = 2 * ((halfSteps 2).length : ℤ) ∧
    ((halfSteps 3).map fun x => tr x ^ 2).sum = 3 * ((halfSteps 3).length : ℤ) := by
  decide +kernel

/-- The half-step `1 + ω` of norm three. -/
def onePlusOmega : Hur := add one omega

/-- The half-step `1 + i` of norm two. -/
def onePlusI : Hur := add one I

theorem onePlusOmega_norm : norm onePlusOmega = 3 ∧ tr onePlusOmega = 3 := by decide

theorem onePlusI_norm : norm onePlusI = 2 ∧ tr onePlusI = 2 := by decide

/-- `(1 + ω)² = 3ω`. -/
theorem onePlusOmega_sq : mul onePlusOmega onePlusOmega = ⟨3, 0, 0, 0⟩ := by decide

/-- `(1 + ω)³ = 3(i + j + k)`: no real part. -/
theorem onePlusOmega_cube : mul onePlusOmega (mul onePlusOmega onePlusOmega) = ⟨0, 3, 3, 3⟩ := by decide

/-- `(1 + i)² = 2i`: no real part. -/
theorem onePlusI_sq : mul onePlusI onePlusI = ⟨0, 2, 0, 0⟩ := by decide

/-- `ω³ = −1`. -/
theorem omega_cube : mul omega (mul omega omega) = neg one := by decide

/-- It is the element of `QuaternionLadder`, in doubled coordinates. -/
theorem double_onePlusOmega : double onePlusOmega = QuaternionLadder.onePlusOmega := by decide

/-! ## 4. One quaternion and the walk -/

/-- `N(m + nα) = m² + mn·tr α + n²·N(α)`. -/
theorem norm_lin (m n : ℤ) (x : Hur) :
    norm ⟨2 * m + n * x.a, -m + n * x.b, -m + n * x.c, -m + n * x.d⟩ =
      m ^ 2 + m * n * tr x + n ^ 2 * norm x := by
  simp only [norm, tr]
  ring

/-- **Hasse's argument.** A form `m² + mnt + n²q` is nonnegative on the integers exactly when `t² ≤ 4q`. -/
theorem hasse_iff (t q : ℤ) : (∀ m n : ℤ, 0 ≤ m ^ 2 + m * n * t + n ^ 2 * q) ↔ t ^ 2 ≤ 4 * q := by
  constructor
  · intro h
    have h2 := h (-t) 2
    nlinarith
  · intro h m n
    nlinarith [sq_nonneg (2 * m + n * t), mul_nonneg (sq_nonneg n) (sub_nonneg.mpr h)]

/-- **`tr² ≤ 4N`**: the norm is nonnegative on the lattice `ℤ + ℤα`. -/
theorem tr_sq_le (x : Hur) : tr x ^ 2 ≤ 4 * norm x :=
  (hasse_iff _ _).mp fun m n => by
    rw [← norm_lin]
    exact norm_nonneg _

/-- The pencil `1 − z·tr α + z²·N(α)` at an integer `z` is the norm of `1 − zα`. -/
theorem pencil_eq_norm (z : ℤ) (x : Hur) :
    norm ⟨2 - z * x.a, -1 - z * x.b, -1 - z * x.c, -1 - z * x.d⟩ = 1 - z * tr x + z ^ 2 * norm x := by
  simp only [norm, tr]
  ring

/-- **`4N − tr²` is a sum of three squares.** -/
theorem defect_eq (x : Hur) :
    4 * norm x - tr x ^ 2 = (x.a + 2 * x.b) ^ 2 + (x.a + 2 * x.c) ^ 2 + (x.a + 2 * x.d) ^ 2 := by
  simp only [norm, tr]
  ring

/-- The half-steps of norm three are twenty-four times the count of the family with one class. -/
theorem halfSteps_three_oneClass : (halfSteps 3).length = 24 * (oneClass 3).count () () := by
  rw [length_three]
  rfl

end Hur

end YangMills.HurwitzOrder

#print axioms YangMills.HurwitzOrder.Hur.double_mul
#print axioms YangMills.HurwitzOrder.Hur.norm_mul
#print axioms YangMills.HurwitzOrder.Hur.mul_assoc
#print axioms YangMills.HurwitzOrder.Hur.mem_halfSteps
#print axioms YangMills.HurwitzOrder.Hur.units_orders
#print axioms YangMills.HurwitzOrder.Hur.count_three
#print axioms YangMills.HurwitzOrder.Hur.mean_ladder
#print axioms YangMills.HurwitzOrder.Hur.hasse_iff
#print axioms YangMills.HurwitzOrder.Hur.tr_sq_le
#print axioms YangMills.HurwitzOrder.Hur.defect_eq
