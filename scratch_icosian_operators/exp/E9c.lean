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

/-! ## The 120 units -/


/-! V2: direct Int operations, multiplication by one linear factor at a time. -/
def zadd (x y : Zφi) : Zφi := ⟨Int.add x.a y.a, Int.add x.b y.b, Int.add x.c y.c, Int.add x.d y.d⟩
/-- `(p + qφ)(r + sφ) = (pr + qs) + (ps + qr + qs)φ` on each of the four products. -/
def zmul (x y : Zφi) : Zφi :=
  ⟨Int.sub (Int.add (Int.mul x.a y.a) (Int.mul x.b y.b)) (Int.add (Int.mul x.c y.c) (Int.mul x.d y.d)),
   Int.sub (Int.add (Int.add (Int.mul x.a y.b) (Int.mul x.b y.a)) (Int.mul x.b y.b))
     (Int.add (Int.add (Int.mul x.c y.d) (Int.mul x.d y.c)) (Int.mul x.d y.d)),
   Int.add (Int.add (Int.mul x.a y.c) (Int.mul x.b y.d)) (Int.add (Int.mul x.c y.a) (Int.mul x.d y.b)),
   Int.add (Int.add (Int.add (Int.mul x.a y.d) (Int.mul x.b y.c)) (Int.mul x.b y.d))
     (Int.add (Int.add (Int.mul x.c y.b) (Int.mul x.d y.a)) (Int.mul x.d y.b))⟩
/-- `(a + bX)·p`, for `p` given by its coefficients: `new_j = a p_j + b p_{j-1}`. -/
def mulLin (a b : Zφi) : List Zφi → Zφi → List Zφi
  | [], prev => [zmul b prev]
  | p :: ps, prev => zadd (zmul a p) (zmul b prev) :: mulLin a b ps p
def linPow (a b : Zφi) : ℕ → List Zφi → List Zφi
  | 0, p => p
  | k + 1, p => linPow a b k (mulLin a b p Zφi.zero)
def symMat2 (n : ℕ) (x : Ico) : List (List Zφi) :=
  (List.range (n + 1)).map fun k => linPow (m11 x) (m21 x) (n - k) (linPow (m12 x) (m22 x) k [Zφi.one])

def S12 : List (List Zφi) := [
  [⟨-239, 0, 308, -616⟩, ⟨-3696, 276, -3420, -276⟩, ⟨6270, -12540, -7788, 0⟩, ⟨-5280, -15620, 20900, -15620⟩, ⟨-39105, 0, -3960, 7920⟩, ⟨6336, -22968, -16632, 22968⟩, ⟨6468, -12936, 20328, 0⟩, ⟨-9504, 3960, 5544, 3960⟩, ⟨495, 0, -1980, 3960⟩, ⟨880, -220, 660, 220⟩, ⟨-66, 132, 132, 0⟩, ⟨0, 12, -12, 12⟩, ⟨1, 0, 0, 0⟩],
  [⟨-308, 23, -285, -23⟩, ⟨760, -1520, -944, 0⟩, ⟨-528, -1562, 2090, -1562⟩, ⟨0, 0, 0, 0⟩, ⟨-1320, 4785, 3465, -4785⟩, ⟨-3696, 7392, -11616, 0⟩, ⟨11088, -4620, -6468, -4620⟩, ⟨-1056, 0, 4224, -8448⟩, ⟨-3300, 825, -2475, -825⟩, ⟨440, -880, -880, 0⟩, ⟨0, -154, 154, -154⟩, ⟨-32, 0, 0, 0⟩, ⟨0, -1, -1, 1⟩],
  [⟨95, -190, -118, 0⟩, ⟨-96, -284, 380, -284⟩, ⟨474, 0, 48, -96⟩, ⟨-480, 1740, 1260, -1740⟩, ⟨-735, 1470, -2310, 0⟩, ⟨-864, 360, 504, 360⟩, ⟨588, 0, -2352, 4704⟩, ⟨4512, -1128, 3384, 1128⟩, ⟨-1215, 2430, 2430, 0⟩, ⟨0, 820, -820, 820⟩, ⟨346, 0, 0, 0⟩, ⟨0, 28, 28, -28⟩, ⟨-1, 2, -2, 0⟩],
  [⟨-24, -71, 95, -71⟩, ⟨0, 0, 0, 0⟩, ⟨-144, 522, 378, -522⟩, ⟨-168, 336, -528, 0⟩, ⟨-1188, 495, 693, 495⟩, ⟨288, 0, -1152, 2304⟩, ⟨336, -84, 252, 84⟩, ⟨720, -1440, -1440, 0⟩, ⟨0, -1449, 1449, -1449⟩, ⟨-1376, 0, 0, 0⟩, ⟨0, -246, -246, 246⟩, ⟨24, -48, 48, 0⟩, ⟨-4, 1, 3, 1⟩],
  [⟨-79, 0, -8, 16⟩, ⟨-32, 116, 84, -116⟩, ⟨-98, 196, -308, 0⟩, ⟨-528, 220, 308, 220⟩, ⟨127, 0, -508, 1016⟩, ⟨-544, 136, -408, -136⟩, ⟨644, -1288, -1288, 0⟩, ⟨0, -328, 328, -328⟩, ⟨1039, 0, 0, 0⟩, ⟨0, 644, 644, -644⟩, ⟨-162, 324, -324, 0⟩, ⟨80, -20, -60, -20⟩, ⟨1, 0, 4, -8⟩],
  [⟨8, -29, -21, 29⟩, ⟨-56, 112, -176, 0⟩, ⟨-72, 30, 42, 30⟩, ⟨80, 0, -320, 640⟩, ⟨-340, 85, -255, -85⟩, ⟨432, -864, -864, 0⟩, ⟨0, 196, -196, 196⟩, ⟨1408, 0, 0, 0⟩, ⟨0, 205, 205, -205⟩, ⟨200, -400, 400, 0⟩, ⟨-376, 94, 282, 94⟩, ⟨-16, 0, -64, 128⟩, ⟨12, -5, 7, 5⟩],
  [⟨7, -14, 22, 0⟩, ⟨144, -60, -84, -60⟩, ⟨42, 0, -168, 336⟩, ⟨80, -20, 60, 20⟩, ⟨345, -690, -690, 0⟩, ⟨0, 168, -168, 168⟩, ⟨1324, 0, 0, 0⟩, ⟨0, -168, -168, 168⟩, ⟨345, -690, 690, 0⟩, ⟨-80, 20, 60, 20⟩, ⟨42, 0, 168, -336⟩, ⟨-144, 60, -84, -60⟩, ⟨7, -14, -22, 0⟩],
  [⟨-12, 5, 7, 5⟩, ⟨-16, 0, 64, -128⟩, ⟨376, -94, 282, 94⟩, ⟨200, -400, -400, 0⟩, ⟨0, -205, 205, -205⟩, ⟨1408, 0, 0, 0⟩, ⟨0, -196, -196, 196⟩, ⟨432, -864, 864, 0⟩, ⟨340, -85, -255, -85⟩, ⟨80, 0, 320, -640⟩, ⟨72, -30, 42, 30⟩, ⟨-56, 112, 176, 0⟩, ⟨-8, 29, -21, 29⟩],
  [⟨1, 0, -4, 8⟩, ⟨-80, 20, -60, -20⟩, ⟨-162, 324, 324, 0⟩, ⟨0, -644, 644, -644⟩, ⟨1039, 0, 0, 0⟩, ⟨0, 328, 328, -328⟩, ⟨644, -1288, 1288, 0⟩, ⟨544, -136, -408, -136⟩, ⟨127, 0, 508, -1016⟩, ⟨528, -220, 308, 220⟩, ⟨-98, 196, 308, 0⟩, ⟨32, -116, 84, -116⟩, ⟨-79, 0, 8, -16⟩],
  [⟨4, -1, 3, 1⟩, ⟨24, -48, -48, 0⟩, ⟨0, 246, -246, 246⟩, ⟨-1376, 0, 0, 0⟩, ⟨0, 1449, 1449, -1449⟩, ⟨720, -1440, 1440, 0⟩, ⟨-336, 84, 252, 84⟩, ⟨288, 0, 1152, -2304⟩, ⟨1188, -495, 693, 495⟩, ⟨-168, 336, 528, 0⟩, ⟨144, -522, 378, -522⟩, ⟨0, 0, 0, 0⟩, ⟨24, 71, 95, -71⟩],
  [⟨-1, 2, 2, 0⟩, ⟨0, -28, 28, -28⟩, ⟨346, 0, 0, 0⟩, ⟨0, -820, -820, 820⟩, ⟨-1215, 2430, -2430, 0⟩, ⟨-4512, 1128, 3384, 1128⟩, ⟨588, 0, 2352, -4704⟩, ⟨864, -360, 504, 360⟩, ⟨-735, 1470, 2310, 0⟩, ⟨480, -1740, 1260, -1740⟩, ⟨474, 0, -48, 96⟩, ⟨96, 284, 380, -284⟩, ⟨95, -190, 118, 0⟩],
  [⟨0, 1, -1, 1⟩, ⟨-32, 0, 0, 0⟩, ⟨0, 154, 154, -154⟩, ⟨440, -880, 880, 0⟩, ⟨3300, -825, -2475, -825⟩, ⟨-1056, 0, -4224, 8448⟩, ⟨-11088, 4620, -6468, -4620⟩, ⟨-3696, 7392, 11616, 0⟩, ⟨1320, -4785, 3465, -4785⟩, ⟨0, 0, 0, 0⟩, ⟨528, 1562, 2090, -1562⟩, ⟨760, -1520, 944, 0⟩, ⟨308, -23, -285, -23⟩],
  [⟨1, 0, 0, 0⟩, ⟨0, -12, -12, 12⟩, ⟨-66, 132, -132, 0⟩, ⟨-880, 220, 660, 220⟩, ⟨495, 0, 1980, -3960⟩, ⟨9504, -3960, 5544, 3960⟩, ⟨6468, -12936, -20328, 0⟩, ⟨-6336, 22968, -16632, 22968⟩, ⟨-39105, 0, 3960, -7920⟩, ⟨5280, 15620, 20900, -15620⟩, ⟨6270, -12540, 7788, 0⟩, ⟨3696, -276, -3420, -276⟩, ⟨-239, 0, -308, 616⟩]]

theorem sym12 : symMat2 12 ⟨-1, 0, 0, -1, 1, -1, 0, 0⟩ = S12 := by decide +kernel

end YangMills.IcosianOperators
