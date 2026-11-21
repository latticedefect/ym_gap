import Mathlib
import YMGap.H4Fold
set_option profiler true


set_option autoImplicit false
set_option maxRecDepth 100000

namespace YangMills.IcosianOperators

open YangMills.E8Block
open scoped goldenRatio

deriving instance DecidableEq for Ico

/-! ## `ℤ[φ][i]`, binary forms, matrices -/

/-- `(a + bφ) + (c + dφ)·i`. -/
structure Zφi where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving DecidableEq

namespace Zφi

def zero : Zφi := ⟨0, 0, 0, 0⟩

def one : Zφi := ⟨1, 0, 0, 0⟩

def ofInt (n : ℤ) : Zφi := ⟨n, 0, 0, 0⟩

def add (x y : Zφi) : Zφi := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩

/-- `(p + q i)(r + s i) = (pr − qs) + (ps + qr) i`, with `φ² = φ + 1` in `ℤ[φ]` (`gA`, `gB`). -/
def mul (x y : Zφi) : Zφi :=
  ⟨gA x.a x.b y.a y.b - gA x.c x.d y.c y.d, gB x.a x.b y.a y.b - gB x.c x.d y.c y.d,
    gA x.a x.b y.c y.d + gA x.c x.d y.a y.b, gB x.a x.b y.c y.d + gB x.c x.d y.a y.b⟩

end Zφi

/-- The sum of two binary forms, as lists of coefficients. -/
def padd : List Zφi → List Zφi → List Zφi
  | [], v => v
  | u, [] => u
  | a :: u, b :: v => Zφi.add a b :: padd u v

/-- The product of two binary forms. -/
def pmul : List Zφi → List Zφi → List Zφi
  | [], _ => []
  | a :: u, v => padd (v.map (Zφi.mul a)) (Zφi.zero :: pmul u v)

/-- A power of a binary form. -/
def ppow (u : List Zφi) : ℕ → List Zφi
  | 0 => [Zφi.one]
  | k + 1 => pmul u (ppow u k)

/-- The entries of the matrix of a doubled icosian. -/
def m11 (x : Ico) : Zφi := ⟨x.a0, x.b0, x.a1, x.b1⟩

def m12 (x : Ico) : Zφi := ⟨x.a2, x.b2, x.a3, x.b3⟩

def m21 (x : Ico) : Zφi := ⟨-x.a2, -x.b2, x.a3, x.b3⟩

def m22 (x : Ico) : Zφi := ⟨x.a0, x.b0, -x.a1, -x.b1⟩

/-- The matrix of the `n`-th symmetric power of `x`, by columns: the column `k` is the image of `Xⁿ⁻ᵏYᵏ` under
`X ↦ m11·X + m21·Y`, `Y ↦ m12·X + m22·Y`. -/
def symMat (n : ℕ) (x : Ico) : List (List Zφi) :=
  (List.range (n + 1)).map fun k => pmul (ppow [m11 x, m21 x] (n - k)) (ppow [m12 x, m22 x] k)

/-- The zero matrix of size `n + 1`. -/
def mzero (n : ℕ) : List (List Zφi) := List.replicate (n + 1) (List.replicate (n + 1) Zφi.zero)

def madd (A B : List (List Zφi)) : List (List Zφi) := List.zipWith padd A B

/-- A multiple of a matrix by a scalar of `ℤ[φ][i]`. -/
def mscale (c : Zφi) (A : List (List Zφi)) : List (List Zφi) := A.map fun col => col.map (Zφi.mul c)

/-- The product of two matrices given by columns. -/
def mmul (n : ℕ) (A B : List (List Zφi)) : List (List Zφi) :=
  B.map fun col =>
    (List.zipWith (fun b acol => acol.map (Zφi.mul b)) col A).foldr padd (List.replicate (n + 1) Zφi.zero)

/-- The trace of a matrix given by columns. -/
def mtrace (n : ℕ) (A : List (List Zφi)) : Zφi :=
  ((List.range (n + 1)).map fun k => (A.getD k []).getD k Zφi.zero).foldr Zφi.add Zφi.zero

/-- **The sum of the matrices of the `n`-th symmetric power over a list of doubled icosians.** -/
def opSum (n : ℕ) (L : List Ico) : List (List Zφi) := (L.map (symMat n)).foldr madd (mzero n)

-- BEGIN GENERATED basis
def basisIdx : List ℕ := [0, 1, 2, 3, 4, 5, 7, 11]
-- END GENERATED basis

-- BEGIN GENERATED repsTwo
def repsTwo : List Ico := [
  ⟨-2, -2, 0, 0, 0, 0, 0, 0⟩,
  ⟨-2, -1, -1, 0, 0, 0, 1, -1⟩,
  ⟨-2, -1, -1, 0, 0, 0, 1, 1⟩,
  ⟨-2, -1, -1, 0, 1, -1, 0, 0⟩,
  ⟨-2, -1, 0, -1, 0, 1, 1, 0⟩]
def certTwo : List (List ℤ) := [
  [2, -1, 0, 0, 0, 0, -1, 0],
  [2, -1, 0, 1, -1, 0, -1, 0],
  [3, -1, 1, -1, -1, -1, -1, -1],
  [2, -1, 1, 0, 0, -1, -1, 0],
  [1, 0, 0, 0, -1, 1, 0, -1]]
-- END GENERATED repsTwo

-- BEGIN GENERATED repsSqrt5
def repsSqrt5 : List Ico := [
  ⟨-2, -1, -1, 0, -1, 1, 0, 0⟩,
  ⟨-2, -1, -1, 0, 0, 0, -1, -1⟩,
  ⟨-2, -1, -1, 0, 0, 0, -1, 1⟩,
  ⟨-2, -1, 0, -1, -1, 0, 0, 1⟩,
  ⟨-2, -1, 0, -1, 0, -1, 1, 0⟩,
  ⟨-2, -1, 0, 1, 0, -1, 1, 0⟩]
def certSqrt5 : List (List ℤ) := [
  [2, -1, -1, 0, 0, 0, 0, 0],
  [1, -1, -1, 1, 1, 0, 0, 1],
  [2, -1, 0, -1, 1, -1, 0, 0],
  [2, -1, 0, -1, 0, 0, 0, 0],
  [2, -1, 1, 0, -1, 0, -1, 0],
  [3, -2, 1, 0, -1, -1, -2, 0]]
-- END GENERATED repsSqrt5

-- BEGIN GENERATED repsEleven
def repsEleven : List Ico := [
  ⟨-3, -1, 0, 0, 0, -1, 0, -1⟩,
  ⟨-3, -1, 0, 0, 0, -1, 0, 1⟩,
  ⟨-3, 0, -1, 0, 0, -1, -1, 0⟩,
  ⟨-3, 0, -1, 0, 0, 1, -1, 0⟩,
  ⟨-3, 0, 0, -1, 0, 0, -1, -1⟩,
  ⟨-3, 0, 0, -1, 0, 0, 1, -1⟩,
  ⟨-3, 0, 0, 1, 0, 0, -1, 1⟩,
  ⟨-3, 0, 0, 1, 0, 0, 1, 1⟩,
  ⟨-3, 0, 1, 0, 0, -1, 1, 0⟩,
  ⟨-3, 0, 1, 0, 0, 1, 1, 0⟩,
  ⟨-3, 1, 0, 0, 0, 1, 0, -1⟩,
  ⟨-3, 1, 0, 0, 0, 1, 0, 1⟩]
def certEleven : List (List ℤ) := [
  [2, -2, 0, 1, 0, 0, -1, 1],
  [3, -2, 1, -1, 0, -1, -1, 0],
  [2, -2, 0, 0, 1, -1, 0, 1],
  [1, -1, -1, 0, 1, 0, 1, 0],
  [0, -1, -1, 1, 1, 1, 1, 1],
  [1, -1, 0, 1, -1, 1, 0, 0],
  [2, -2, 0, -1, 1, -1, 0, 0],
  [3, -2, 1, -1, -1, -1, -1, -1],
  [2, -2, 1, 0, -1, 0, -1, 0],
  [1, -1, 0, 0, -1, 1, 0, -1],
  [0, -1, -1, 1, 0, 1, 1, 0],
  [1, -1, 0, -1, 0, 0, 1, -1]]
-- END GENERATED repsEleven
-- BEGIN GENERATED P12
def P12 : List (List Zφi) := [
  [⟨50400, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨221760, -443520, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-1663200, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-443520, 887040, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-1663200, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨221760, -443520, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨50400, 0, 0, 0⟩],
  [⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩],
  [⟨3360, -6720, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨73920, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-110880, 221760, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-147840, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-110880, 221760, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨73920, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨3360, -6720, 0, 0⟩],
  [⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩],
  [⟨-3360, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-14784, 29568, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨110880, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨29568, -59136, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨110880, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-14784, 29568, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-3360, 0, 0, 0⟩],
  [⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩],
  [⟨-480, 960, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-10560, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨15840, -31680, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨21120, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨15840, -31680, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-10560, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-480, 960, 0, 0⟩],
  [⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩],
  [⟨-3360, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-14784, 29568, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨110880, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨29568, -59136, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨110880, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-14784, 29568, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-3360, 0, 0, 0⟩],
  [⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩],
  [⟨3360, -6720, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨73920, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-110880, 221760, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-147840, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-110880, 221760, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨73920, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨3360, -6720, 0, 0⟩],
  [⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩],
  [⟨50400, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨221760, -443520, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-1663200, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-443520, 887040, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-1663200, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨221760, -443520, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨50400, 0, 0, 0⟩]]
-- END GENERATED P12
/-- The eigenvalues, `a + bφ`. -/
def tTwo : Zφi := ⟨-100, 0, 0, 0⟩

def tSqrt5 : Zφi := ⟨-450, -720, 0, 0⟩

def tEleven : Zφi := ⟨11916, 19152, 0, 0⟩
/-- **At `π = 3 + φ`**: by `11916 + 19152φ = 21492 + 9576√5`. -/
theorem hecke_eleven :
    mmul 12 P12 (opSum 12 repsEleven) = mscale (Zφi.mul (Zφi.ofInt (2 ^ 12)) tEleven) P12 := by
  decide +kernel
end YangMills.IcosianOperators
