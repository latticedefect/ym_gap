import Mathlib
import YMGap.HalfStepLetters

/-!
# The half-steps on the gauge group, as operators: zero up to spin `5/2`, a Hecke eigenvalue from spin 3 (2026-11-17)

Tom, on `HalfStepLetters.lean`, which proved the traces and left the rest as numbers that agree: "so why aren't
you proving the rest in lean". This file proves the statements about operators that the traces only suggested.

## What was open

`HalfStepLetters.lean`: the sum over the Hurwitz quaternions of norm `p` of their traces on the `n`-th symmetric
power (`heckeTr n p`) is `0` for `n ≤ 5` and is `24·a_p` for LMFDB's newforms of level 2 from `n = 6` on. Left
there as not proved: that up to spin `5/2` the half-step average is the zero operator and not only of trace zero;
and that the sums are Hecke traces.

## What is here

The representation. A Hurwitz quaternion, doubled, is `x₀ + x₁i + x₂j + x₃k` with integers (`Hur.double`), and
acts on the plane by the matrix with rows `(x₀ + x₁i, x₂ + x₃i)`, `(−x₂ + x₃i, x₀ − x₁i)` over the Gaussian
integers (`Gi`; `m11`, `m12`, `m21`, `m22`). On binary forms of degree `n` it acts by the substitution
`X ↦ m11·X + m21·Y`, `Y ↦ m12·X + m22·Y`: `symMat n x`, the matrix of the `n`-th symmetric power in the basis
`Xⁿ, Xⁿ⁻¹Y, …, Yⁿ`, column by column. `opSum n p`: the sum of these matrices over the Hurwitz quaternions of norm
`p` (it is `2ⁿ` times the sum over the quaternions themselves, the doubles being used).

By the kernel, at the norms `1, 2, 3`:

* **`design`**: for `n = 1, …, 5`, `opSum n p` is the zero matrix. **The half-step average is the zero operator
  on every representation of spin `1/2, …, 5/2`**, as the Haar average is (`RepLetter.numC_zero_of_nontrivial`).
  `spin_five_zero`: also at `n = 10`.
* **`units_projection`**: for `n = 6, 8, 12, 14` the sum over the twenty-four units squares to `2ⁿ·24` times
  itself: it is `2ⁿ·24` times a projection, the projection on the vectors fixed by the units
  (`units_trace`: of rank `1, 1, 2, 1`).
* **`hecke_spin_three`**: `opSum 6 2 = −8 · opSum 6 1` and `opSum 6 3 = 12 · opSum 6 1`. On spin 3 the half-steps
  of norm `p` act as `a_p` times the projection on the vector fixed by the units: a Hecke operator with its
  eigenvalue, `−8` at `2` and `12` at `3`. **`hecke_spin_four`**: `16` and `−156` at spin 4.
  **`hecke_spin_seven`**: `−128` and `6252` at spin 7.
* **`hecke_spin_six`**: at spin 6, where the units fix a plane, `opSum 12 2` squares to `64²` and `opSum 12 3`
  satisfies `T² + 600T − 1836·1236 = 0` on it (in the scaling of `units_projection`): the eigenvalues `±64` at `2`
  and `−1836, 1236` at `3`.
* `trace_link`: the trace of `opSum n p` is `2ⁿ · heckeTr n p`, for `n = 6, 8` (the join with
  `HalfStepLetters`).

The eigenvalues are the coefficients `a₂, a₃` of LMFDB's newforms `2.8.a.a`, `2.10.a.a`, `2.16.a.a`, and of the
two forms of weight 14 (`scratch_half_step_letters/lmfdb_rows.json`).

## What this settles and what it does not

Settled, as theorems about operators on the representations of `SU(2)`: the half-step weight of norm `1, 2, 3`
has letter zero, as an operator, up to spin `5/2`; from spin 3 it is a multiple of the projection on the vectors
fixed by the units, with the multiples above. The one-link weight of the submission acts on an irreducible
representation by a scalar (`RepLetter.repMatrix_eq`); this one acts by a scalar times a projection.

Still classical: that the vectors fixed by the units are the forms of level 2 and weight `n + 2` (Eichler;
Jacquet and Langlands), which is what makes the multiples coefficients of modular forms; here they are the numbers
LMFDB lists, proved as eigenvalues. Deligne's bound for all weights and primes. Norms above three, spins above
seven. That `symMat` is multiplicative is not proved (it is a substitution, and is used only through these sums).
No kinetic step with this weight is built on the submission's objects. Not on a route.
-/

set_option autoImplicit false

namespace YangMills.HalfStepOperators

open YangMills.HurwitzOrder YangMills.HalfStepLetters

/-! ## Gaussian integers, binary forms, matrices -/

/-- A Gaussian integer `re + im·i`. -/
structure Gi where
  re : ℤ
  im : ℤ
deriving DecidableEq

namespace Gi

def zero : Gi := ⟨0, 0⟩

def one : Gi := ⟨1, 0⟩

def ofInt (n : ℤ) : Gi := ⟨n, 0⟩

def add (x y : Gi) : Gi := ⟨x.re + y.re, x.im + y.im⟩

def mul (x y : Gi) : Gi := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩

end Gi

/-- The sum of two binary forms, as lists of coefficients. -/
def padd : List Gi → List Gi → List Gi
  | [], v => v
  | u, [] => u
  | a :: u, b :: v => Gi.add a b :: padd u v

/-- The product of two binary forms. -/
def pmul : List Gi → List Gi → List Gi
  | [], _ => []
  | a :: u, v => padd (v.map (Gi.mul a)) (Gi.zero :: pmul u v)

/-- A power of a binary form. -/
def ppow (u : List Gi) : ℕ → List Gi
  | 0 => [Gi.one]
  | k + 1 => pmul u (ppow u k)

/-- The entries of the matrix of the double of a Hurwitz quaternion. -/
def m11 (x : Hur) : Gi := ⟨(Hur.double x).1, (Hur.double x).2.1⟩

def m12 (x : Hur) : Gi := ⟨(Hur.double x).2.2.1, (Hur.double x).2.2.2⟩

def m21 (x : Hur) : Gi := ⟨-(Hur.double x).2.2.1, (Hur.double x).2.2.2⟩

def m22 (x : Hur) : Gi := ⟨(Hur.double x).1, -(Hur.double x).2.1⟩

/-- The matrix of the `n`-th symmetric power of the double of `x`, by columns: the column `k` is the image of
`Xⁿ⁻ᵏYᵏ` under `X ↦ m11·X + m21·Y`, `Y ↦ m12·X + m22·Y`. -/
def symMat (n : ℕ) (x : Hur) : List (List Gi) :=
  (List.range (n + 1)).map fun k => pmul (ppow [m11 x, m21 x] (n - k)) (ppow [m12 x, m22 x] k)

/-- The zero matrix of size `n + 1`. -/
def mzero (n : ℕ) : List (List Gi) := List.replicate (n + 1) (List.replicate (n + 1) Gi.zero)

/-- The sum of two matrices. -/
def madd (A B : List (List Gi)) : List (List Gi) := List.zipWith padd A B

/-- An integer multiple of a matrix. -/
def msmul (c : ℤ) (A : List (List Gi)) : List (List Gi) := A.map fun col => col.map (Gi.mul (Gi.ofInt c))

/-- The product of two matrices given by columns. -/
def mmul (n : ℕ) (A B : List (List Gi)) : List (List Gi) :=
  B.map fun col =>
    (List.zipWith (fun b acol => acol.map (Gi.mul b)) col A).foldr padd (List.replicate (n + 1) Gi.zero)

/-- The trace of a matrix given by columns. -/
def mtrace (n : ℕ) (A : List (List Gi)) : Gi :=
  ((List.range (n + 1)).map fun k => (A.getD k []).getD k Gi.zero).foldr Gi.add Gi.zero

/-- **The sum over the Hurwitz quaternions of norm `p` of the matrices of the `n`-th symmetric power** of their
doubles. -/
def opSum (n : ℕ) (p : ℤ) : List (List Gi) := ((Hur.halfSteps p).map (symMat n)).foldr madd (mzero n)

/-! ## Up to spin `5/2`: the zero operator -/

/-- **The half-steps of norm `1, 2, 3` add up to the zero operator on every representation of spin
`1/2, …, 5/2`.** -/
theorem design : ∀ n ∈ [1, 2, 3, 4, 5],
    opSum n 1 = mzero n ∧ opSum n 2 = mzero n ∧ opSum n 3 = mzero n := by
  decide +kernel

/-- Also at spin 5. -/
theorem spin_five_zero : opSum 10 1 = mzero 10 ∧ opSum 10 2 = mzero 10 ∧ opSum 10 3 = mzero 10 := by
  decide +kernel

/-! ## From spin 3: a multiple of the projection on the vectors fixed by the units -/

/-- **The sum over the units is `2ⁿ·24` times a projection**, at `n = 6, 8, 12, 14`. -/
theorem units_projection : ∀ n ∈ [6, 8, 12, 14],
    mmul n (opSum n 1) (opSum n 1) = msmul (2 ^ n * 24) (opSum n 1) := by
  decide +kernel

/-- The rank of that projection: `1, 1, 2, 1` at `n = 6, 8, 12, 14`. -/
theorem units_trace :
    mtrace 6 (opSum 6 1) = Gi.ofInt (2 ^ 6 * 24 * 1) ∧ mtrace 8 (opSum 8 1) = Gi.ofInt (2 ^ 8 * 24 * 1) ∧
    mtrace 12 (opSum 12 1) = Gi.ofInt (2 ^ 12 * 24 * 2) ∧ mtrace 14 (opSum 14 1) = Gi.ofInt (2 ^ 14 * 24 * 1) := by
  decide +kernel

/-- **Spin 3**: the half-steps of norm 2 and 3 are `−8` and `12` times the sum over the units. -/
theorem hecke_spin_three :
    opSum 6 2 = msmul (-8) (opSum 6 1) ∧ opSum 6 3 = msmul 12 (opSum 6 1) := by
  decide +kernel

/-- **Spin 4**: `16` and `−156`. -/
theorem hecke_spin_four :
    opSum 8 2 = msmul 16 (opSum 8 1) ∧ opSum 8 3 = msmul (-156) (opSum 8 1) := by
  decide +kernel

/-- **Spin 7**: `−128` and `6252`. -/
theorem hecke_spin_seven :
    opSum 14 2 = msmul (-128) (opSum 14 1) ∧ opSum 14 3 = msmul 6252 (opSum 14 1) := by
  decide +kernel

/-- **Spin 6**, where the units fix a plane: at norm 2 the square is `64²`; at norm 3 the operator satisfies
`T² + 600T − 1836·1236 = 0`. -/
theorem hecke_spin_six :
    mmul 12 (opSum 12 2) (opSum 12 2) = msmul (64 ^ 2 * (2 ^ 12 * 24)) (opSum 12 1) ∧
    madd (mmul 12 (opSum 12 3) (opSum 12 3)) (msmul (600 * (2 ^ 12 * 24)) (opSum 12 3)) =
      msmul (1836 * 1236 * (2 ^ 12 * 24)) (opSum 12 1) := by
  decide +kernel

/-- The trace of the operator is `2ⁿ` times the sum of the traces of `HalfStepLetters`. -/
theorem trace_link :
    (∀ p ∈ [(1 : ℤ), 2, 3], mtrace 6 (opSum 6 p) = Gi.ofInt (2 ^ 6 * heckeTr 6 p)) ∧
    (∀ p ∈ [(1 : ℤ), 2, 3], mtrace 8 (opSum 8 p) = Gi.ofInt (2 ^ 8 * heckeTr 8 p)) := by
  decide +kernel

end YangMills.HalfStepOperators

#print axioms YangMills.HalfStepOperators.design
#print axioms YangMills.HalfStepOperators.units_projection
#print axioms YangMills.HalfStepOperators.hecke_spin_three
#print axioms YangMills.HalfStepOperators.hecke_spin_four
#print axioms YangMills.HalfStepOperators.hecke_spin_six
#print axioms YangMills.HalfStepOperators.hecke_spin_seven
#print axioms YangMills.HalfStepOperators.trace_link
