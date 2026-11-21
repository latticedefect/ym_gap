import Mathlib

/-! Scratch: the bridge from the list matrices of `IcosianOperators` to matrices over `ℂ`, with stub copies of
`E8Block.gA`, `gB`, `Ico`, `Ico.mul`, `Ico.gsmul` so that it can be checked against Mathlib alone. -/

set_option autoImplicit false

namespace BridgeTest

open Polynomial
open scoped goldenRatio

def gA (a b c d : ℤ) : ℤ := a * c + b * d

def gB (a b c d : ℤ) : ℤ := a * d + b * c + b * d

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

def gsmul (A B : ℤ) (x : Ico) : Ico :=
  ⟨gA A B x.a0 x.b0, gA A B x.a1 x.b1, gA A B x.a2 x.b2, gA A B x.a3 x.b3,
    gB A B x.a0 x.b0, gB A B x.a1 x.b1, gB A B x.a2 x.b2, gB A B x.a3 x.b3⟩

def conj (α : Ico) : Ico := ⟨α.a0, -α.a1, -α.a2, -α.a3, α.b0, -α.b1, -α.b2, -α.b3⟩

def A (x : Ico) : ℤ :=
  x.a0 ^ 2 + x.a1 ^ 2 + x.a2 ^ 2 + x.a3 ^ 2 + x.b0 ^ 2 + x.b1 ^ 2 + x.b2 ^ 2 + x.b3 ^ 2

def B (x : Ico) : ℤ :=
  (2 * x.a0 * x.b0 + x.b0 ^ 2) + (2 * x.a1 * x.b1 + x.b1 ^ 2) + (2 * x.a2 * x.b2 + x.b2 ^ 2)
    + (2 * x.a3 * x.b3 + x.b3 ^ 2)

theorem A_mul (α x : Ico) : A (mul α x) = gA (A α) (B α) (A x) (B x) := by
  simp only [A, B, mul, gA, gB]
  ring

theorem B_mul (α x : Ico) : B (mul α x) = gB (A α) (B α) (A x) (B x) := by
  simp only [A, B, mul, gA, gB]
  ring

theorem conj_mul_mul (α x : Ico) : mul (conj α) (mul α x) = gsmul (A α) (B α) x := by
  ext <;> simp only [mul, conj, gsmul, A, B, gA, gB] <;> ring

end Ico

def halfIco (x : Ico) : Ico := ⟨x.a0 / 2, x.a1 / 2, x.a2 / 2, x.a3 / 2, x.b0 / 2, x.b1 / 2, x.b2 / 2, x.b3 / 2⟩

/-! ## Copied from the draft -/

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

def mul (x y : Zφi) : Zφi :=
  ⟨gA x.a x.b y.a y.b - gA x.c x.d y.c y.d, gB x.a x.b y.a y.b - gB x.c x.d y.c y.d,
    gA x.a x.b y.c y.d + gA x.c x.d y.a y.b, gB x.a x.b y.c y.d + gB x.c x.d y.a y.b⟩

end Zφi

def padd : List Zφi → List Zφi → List Zφi
  | [], v => v
  | u, [] => u
  | a :: u, b :: v => Zφi.add a b :: padd u v

def pmul : List Zφi → List Zφi → List Zφi
  | [], _ => []
  | a :: u, v => padd (v.map (Zφi.mul a)) (Zφi.zero :: pmul u v)

def ppow (u : List Zφi) : ℕ → List Zφi
  | 0 => [Zφi.one]
  | k + 1 => pmul u (ppow u k)

def m11 (x : Ico) : Zφi := ⟨x.a0, x.b0, x.a1, x.b1⟩

def m12 (x : Ico) : Zφi := ⟨x.a2, x.b2, x.a3, x.b3⟩

def m21 (x : Ico) : Zφi := ⟨-x.a2, -x.b2, x.a3, x.b3⟩

def m22 (x : Ico) : Zφi := ⟨x.a0, x.b0, -x.a1, -x.b1⟩

def symMat (n : ℕ) (x : Ico) : List (List Zφi) :=
  (List.range (n + 1)).map fun k => pmul (ppow [m11 x, m21 x] (n - k)) (ppow [m12 x, m22 x] k)

def mzero (n : ℕ) : List (List Zφi) := List.replicate (n + 1) (List.replicate (n + 1) Zφi.zero)

def madd (A B : List (List Zφi)) : List (List Zφi) := List.zipWith padd A B

def mscale (c : Zφi) (A : List (List Zφi)) : List (List Zφi) := A.map fun col => col.map (Zφi.mul c)

def mmul (n : ℕ) (A B : List (List Zφi)) : List (List Zφi) :=
  B.map fun col =>
    (List.zipWith (fun b acol => acol.map (Zφi.mul b)) col A).foldr padd (List.replicate (n + 1) Zφi.zero)

def opSum (n : ℕ) (L : List Ico) : List (List Zφi) := (L.map (symMat n)).foldr madd (mzero n)

/-! ## The bridge -/

/-! ### `ℤ[φ]` and `ℤ[φ][i]` in `ℂ` -/

/-- `a + bφ`, in `ℂ`. -/
noncomputable def gc (a b : ℤ) : ℂ := (a : ℂ) + (b : ℂ) * (φ : ℂ)

theorem φ_sq_C : ((φ : ℝ) : ℂ) ^ 2 = (φ : ℂ) + 1 := by exact_mod_cast Real.goldenRatio_sq

theorem gc_mul (a b c d : ℤ) : gc (gA a b c d) (gB a b c d) = gc a b * gc c d := by
  unfold gc gA gB; simp only [Int.cast_add, Int.cast_mul]; linear_combination (-(b : ℂ) * d) * φ_sq_C

theorem gc_add (a b c d : ℤ) : gc (a + c) (b + d) = gc a b + gc c d := by
  unfold gc; simp only [Int.cast_add]; ring

theorem gc_sub (a b c d : ℤ) : gc (a - c) (b - d) = gc a b - gc c d := by
  unfold gc; simp only [Int.cast_sub]; ring

theorem gc_neg (a b : ℤ) : gc (-a) (-b) = -gc a b := by unfold gc; simp only [Int.cast_neg]; ring

/-- `(a + bφ) + (c + dφ)·i`, in `ℂ`. -/
noncomputable def toC (z : Zφi) : ℂ := gc z.a z.b + gc z.c z.d * Complex.I

theorem toC_zero : toC Zφi.zero = 0 := by simp [toC, Zφi.zero, gc]

theorem toC_one : toC Zφi.one = 1 := by simp [toC, Zφi.one, gc]

theorem toC_ofInt (n : ℤ) : toC (Zφi.ofInt n) = n := by simp [toC, Zφi.ofInt, gc]

theorem toC_add (x y : Zφi) : toC (Zφi.add x y) = toC x + toC y := by
  simp only [toC, Zφi.add, gc_add]; ring

theorem toC_mul (x y : Zφi) : toC (Zφi.mul x y) = toC x * toC y := by
  simp only [toC, Zφi.mul, gc_sub, gc_add, gc_mul]
  linear_combination (-(gc x.c x.d * gc y.c y.d)) * Complex.I_sq

/-! ### Lists as polynomials -/

/-- The polynomial with coefficient list `l`. -/
noncomputable def toPoly : List Zφi → ℂ[X]
  | [] => 0
  | a :: l => C (toC a) + X * toPoly l

theorem coeff_toPoly (l : List Zφi) (i : ℕ) : (toPoly l).coeff i = toC (l.getD i Zφi.zero) := by
  induction l generalizing i with
  | nil => simp [toPoly, toC_zero]
  | cons a l ih =>
    cases i with
    | zero => simp [toPoly]
    | succ i => simp [toPoly, ih]

theorem toPoly_padd (u v : List Zφi) : toPoly (padd u v) = toPoly u + toPoly v := by
  induction u generalizing v with
  | nil => simp [padd, toPoly]
  | cons a u ih =>
    cases v with
    | nil => simp [padd, toPoly]
    | cons b v => simp only [padd, toPoly, ih, toC_add, map_add]; ring

theorem toPoly_map_mul (a : Zφi) (v : List Zφi) : toPoly (v.map (Zφi.mul a)) = C (toC a) * toPoly v := by
  induction v with
  | nil => simp [toPoly]
  | cons b v ih => simp only [List.map_cons, toPoly, ih, toC_mul, map_mul]; ring

theorem toPoly_pmul (u v : List Zφi) : toPoly (pmul u v) = toPoly u * toPoly v := by
  induction u with
  | nil => simp [pmul, toPoly]
  | cons a u ih => simp only [pmul, toPoly_padd, toPoly_map_mul, toPoly, ih, toC_zero, map_zero]; ring

theorem toPoly_ppow (u : List Zφi) (k : ℕ) : toPoly (ppow u k) = toPoly u ^ k := by
  induction k with
  | zero => simp [ppow, toPoly, toC_one]
  | succ k ih => rw [ppow, toPoly_pmul, ih, pow_succ, mul_comm]

theorem toPoly_replicate_zero (m : ℕ) : toPoly (List.replicate m Zφi.zero) = 0 := by
  induction m with
  | zero => simp [toPoly]
  | succ m ih => simp [List.replicate_succ, toPoly, ih, toC_zero]

/-- The linear form `a + bX`. -/
noncomputable def lin (a b : ℂ) : ℂ[X] := C a + C b * X

theorem toPoly_pair (a b : Zφi) : toPoly [a, b] = lin (toC a) (toC b) := by
  simp [toPoly, lin]

theorem natDegree_lin (a b : ℂ) : (lin a b).natDegree ≤ 1 := by
  unfold lin; rw [add_comm]; exact natDegree_linear_le

/-! ### Homogenisation -/

/-- `Σ_{j ≤ N} f(p_j) u^{N−j} v^j`: the binary form of degree `N` whose dehomogenisation is `p`, at `(u, v)`. -/
noncomputable def homog {B : Type*} [CommRing B] (f : ℂ →+* B) (u v : B) (N : ℕ) (p : ℂ[X]) : B :=
  ∑ j ∈ Finset.range (N + 1), f (p.coeff j) * u ^ (N - j) * v ^ j

theorem homog_lin_mul {B : Type*} [CommRing B] (f : ℂ →+* B) (u v : B) (N : ℕ) (a b : ℂ) (p : ℂ[X])
    (hp : p.natDegree ≤ N) :
    homog f u v (N + 1) (lin a b * p) = (f a * u + f b * v) * homog f u v N p := by
  unfold homog lin
  have e : ∀ j, ((C a + C b * X) * p).coeff j = a * p.coeff j + b * (X * p).coeff j := by
    intro j; rw [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_C_mul]
  simp_rw [e, map_add, map_mul, add_mul, Finset.sum_add_distrib]
  have h1 : ∑ j ∈ Finset.range (N + 1 + 1), f a * f (p.coeff j) * u ^ (N + 1 - j) * v ^ j =
      f a * u * ∑ j ∈ Finset.range (N + 1), f (p.coeff j) * u ^ (N - j) * v ^ j := by
    rw [Finset.sum_range_succ, coeff_eq_zero_of_natDegree_lt (by omega), map_zero, mul_zero, zero_mul,
      zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have : N + 1 - j = (N - j) + 1 := by have := Finset.mem_range.1 hj; omega
    rw [this, pow_succ]; ring
  have h2 : ∑ j ∈ Finset.range (N + 1 + 1), f b * f ((X * p).coeff j) * u ^ (N + 1 - j) * v ^ j =
      f b * v * ∑ j ∈ Finset.range (N + 1), f (p.coeff j) * u ^ (N - j) * v ^ j := by
    rw [Finset.sum_range_succ', coeff_X_mul_zero, map_zero, mul_zero, zero_mul, zero_mul, add_zero,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_X_mul, show N + 1 - (j + 1) = N - j by omega, pow_succ]; ring
  rw [h1, h2]

theorem natDegree_lin_pow (a b c d : ℂ) (m l : ℕ) : (lin a b ^ m * lin c d ^ l).natDegree ≤ m + l := by
  refine natDegree_mul_le.trans (add_le_add ?_ ?_)
  · exact (natDegree_pow_le_of_le m (natDegree_lin a b)).trans (by simp)
  · exact (natDegree_pow_le_of_le l (natDegree_lin c d)).trans (by simp)

/-- **The homogenisation of a product of linear forms is the product of the homogenised forms.** -/
theorem homog_lin_pow {B : Type*} [CommRing B] (f : ℂ →+* B) (u v : B) (a b c d : ℂ) (m l : ℕ) :
    homog f u v (m + l) (lin a b ^ m * lin c d ^ l) = (f a * u + f b * v) ^ m * (f c * u + f d * v) ^ l := by
  induction m with
  | zero =>
    simp only [pow_zero, one_mul, zero_add]
    induction l with
    | zero => simp [homog]
    | succ l ih =>
      rw [pow_succ', homog_lin_mul f u v l c d _ (by simpa using natDegree_lin_pow a b c d 0 l), ih,
        pow_succ']
  | succ m ih =>
    rw [show m + 1 + l = (m + l) + 1 by omega, pow_succ', mul_assoc,
      homog_lin_mul f u v (m + l) a b _ (natDegree_lin_pow a b c d m l), ih, pow_succ']
    ring

/-! ### The matrix of a doubled icosian on the binary forms of degree `n` -/

noncomputable def αc (x : Ico) : ℂ := toC (m11 x)

noncomputable def βc (x : Ico) : ℂ := toC (m12 x)

noncomputable def γc (x : Ico) : ℂ := toC (m21 x)

noncomputable def δc (x : Ico) : ℂ := toC (m22 x)

/-- A list matrix, by columns, as a matrix over `ℂ` of size `n + 1`. -/
noncomputable def toMat (n : ℕ) (A : List (List Zφi)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun i k => (toPoly (A.getD k [])).coeff i

/-- **The `n`-th symmetric power of a doubled icosian**, as a matrix over `ℂ`. -/
noncomputable def rep (n : ℕ) (x : Ico) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := toMat n (symMat n x)

theorem rep_apply (n : ℕ) (x : Ico) (i k : Fin (n + 1)) :
    rep n x i k = (lin (αc x) (γc x) ^ (n - k) * lin (βc x) (δc x) ^ (k : ℕ)).coeff i := by
  simp only [rep, toMat, symMat, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range k.isLt,
    Option.map_some, Option.getD_some, toPoly_pmul, toPoly_ppow, toPoly_pair, αc, βc, γc, δc]

theorem q0_mul (x y : Ico) : gc (Ico.mul x y).a0 (Ico.mul x y).b0 =
    gc x.a0 x.b0 * gc y.a0 y.b0 - gc x.a1 x.b1 * gc y.a1 y.b1 - gc x.a2 x.b2 * gc y.a2 y.b2
      - gc x.a3 x.b3 * gc y.a3 y.b3 := by
  simp only [Ico.mul, gc_sub, gc_mul]

theorem q1_mul (x y : Ico) : gc (Ico.mul x y).a1 (Ico.mul x y).b1 =
    gc x.a0 x.b0 * gc y.a1 y.b1 + gc x.a1 x.b1 * gc y.a0 y.b0 + gc x.a2 x.b2 * gc y.a3 y.b3
      - gc x.a3 x.b3 * gc y.a2 y.b2 := by
  simp only [Ico.mul, gc_sub, gc_add, gc_mul]

theorem q2_mul (x y : Ico) : gc (Ico.mul x y).a2 (Ico.mul x y).b2 =
    gc x.a0 x.b0 * gc y.a2 y.b2 - gc x.a1 x.b1 * gc y.a3 y.b3 + gc x.a2 x.b2 * gc y.a0 y.b0
      + gc x.a3 x.b3 * gc y.a1 y.b1 := by
  simp only [Ico.mul, gc_sub, gc_add, gc_mul]

theorem q3_mul (x y : Ico) : gc (Ico.mul x y).a3 (Ico.mul x y).b3 =
    gc x.a0 x.b0 * gc y.a3 y.b3 + gc x.a1 x.b1 * gc y.a2 y.b2 - gc x.a2 x.b2 * gc y.a1 y.b1
      + gc x.a3 x.b3 * gc y.a0 y.b0 := by
  simp only [Ico.mul, gc_sub, gc_add, gc_mul]

/-- **The matrix of a product is the product of the matrices**: the plane representation is a homomorphism. -/
theorem αc_mul (x y : Ico) : αc (Ico.mul x y) = αc x * αc y + βc x * γc y := by
  simp only [αc, βc, γc, toC, m11, m12, m21, gc_neg]
  rw [q0_mul, q1_mul]
  linear_combination (-(gc x.a1 x.b1 * gc y.a1 y.b1 + gc x.a3 x.b3 * gc y.a3 y.b3)) * Complex.I_sq

theorem γc_mul (x y : Ico) : γc (Ico.mul x y) = γc x * αc y + δc x * γc y := by
  simp only [αc, γc, δc, toC, m11, m21, m22, gc_neg]
  rw [q2_mul, q3_mul]
  linear_combination (gc x.a1 x.b1 * gc y.a3 y.b3 - gc x.a3 x.b3 * gc y.a1 y.b1) * Complex.I_sq

theorem βc_mul (x y : Ico) : βc (Ico.mul x y) = αc x * βc y + βc x * δc y := by
  simp only [αc, βc, δc, toC, m11, m12, m22, gc_neg]
  rw [q2_mul, q3_mul]
  linear_combination (gc x.a3 x.b3 * gc y.a1 y.b1 - gc x.a1 x.b1 * gc y.a3 y.b3) * Complex.I_sq

theorem δc_mul (x y : Ico) : δc (Ico.mul x y) = γc x * βc y + δc x * δc y := by
  simp only [βc, γc, δc, toC, m12, m21, m22, gc_neg]
  rw [q0_mul, q1_mul]
  linear_combination (-(gc x.a1 x.b1 * gc y.a1 y.b1 + gc x.a3 x.b3 * gc y.a3 y.b3)) * Complex.I_sq

theorem lin_mul₁ (x y : Ico) : lin (αc (Ico.mul x y)) (γc (Ico.mul x y)) =
    C (αc y) * lin (αc x) (γc x) + C (γc y) * lin (βc x) (δc x) := by
  rw [αc_mul, γc_mul]; simp only [lin, map_add, map_mul]; ring

theorem lin_mul₂ (x y : Ico) : lin (βc (Ico.mul x y)) (δc (Ico.mul x y)) =
    C (βc y) * lin (αc x) (γc x) + C (δc y) * lin (βc x) (δc x) := by
  rw [βc_mul, δc_mul]; simp only [lin, map_add, map_mul]; ring

/-- **`rep n` is multiplicative**: the substitution by a product is the product of the substitutions. -/
theorem rep_mul (n : ℕ) (x y : Ico) : rep n (Ico.mul x y) = rep n x * rep n y := by
  ext i k
  have hk : (k : ℕ) ≤ n := Nat.lt_succ_iff.1 k.isLt
  have h := homog_lin_pow (C : ℂ →+* ℂ[X]) (lin (αc x) (γc x)) (lin (βc x) (δc x)) (αc y) (γc y) (βc y)
    (δc y) (n - k) k
  rw [Nat.sub_add_cancel hk] at h
  rw [rep_apply, lin_mul₁, lin_mul₂, ← h, homog, finsetSum_coeff, Matrix.mul_apply]
  simp only [rep_apply]
  rw [Fin.sum_univ_eq_sum_range (fun j => (lin (αc x) (γc x) ^ (n - j) * lin (βc x) (δc x) ^ j).coeff i *
    (lin (αc y) (γc y) ^ (n - k) * lin (βc y) (δc y) ^ (k : ℕ)).coeff j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, coeff_C_mul, mul_comm]

/-- **Homogeneity**: twice a doubled icosian acts by `2ⁿ` times it. -/
theorem rep_gsmul_two (n : ℕ) (w : Ico) : rep n (Ico.gsmul 2 0 w) = (2 : ℂ) ^ n • rep n w := by
  have h2 : ∀ a b : ℤ, gc (gA 2 0 a b) (gB 2 0 a b) = 2 * gc a b := by
    intro a b; rw [gc_mul]; simp [gc]
  have hα : αc (Ico.gsmul 2 0 w) = 2 * αc w := by
    simp only [αc, toC, m11, Ico.gsmul, h2]; ring
  have hβ : βc (Ico.gsmul 2 0 w) = 2 * βc w := by
    simp only [βc, toC, m12, Ico.gsmul, h2]; ring
  have hγ : γc (Ico.gsmul 2 0 w) = 2 * γc w := by
    simp only [γc, toC, m21, Ico.gsmul, gc_neg, h2]; ring
  have hδ : δc (Ico.gsmul 2 0 w) = 2 * δc w := by
    simp only [δc, toC, m22, Ico.gsmul, gc_neg, h2]; ring
  ext i k
  have hk : (k : ℕ) ≤ n := Nat.lt_succ_iff.1 k.isLt
  have hl : ∀ a b : ℂ, lin (2 * a) (2 * b) = C 2 * lin a b := by
    intro a b; simp only [lin, map_mul]; ring
  have h2n : C ((2 : ℂ) ^ n) = C 2 ^ (n - k) * C 2 ^ (k : ℕ) := by
    rw [← map_pow, ← map_pow, ← map_mul, ← pow_add, Nat.sub_add_cancel hk]
  rw [Matrix.smul_apply, rep_apply, rep_apply, hα, hβ, hγ, hδ, hl, hl, mul_pow, mul_pow,
    show C (2 : ℂ) ^ (n - k) * lin (αc w) (γc w) ^ (n - k) * (C 2 ^ (k : ℕ) * lin (βc w) (δc w) ^ (k : ℕ)) =
      C ((2 : ℂ) ^ n) * (lin (αc w) (γc w) ^ (n - k) * lin (βc w) (δc w) ^ (k : ℕ)) by rw [h2n]; ring,
    coeff_C_mul, smul_eq_mul]

/-! ### The list operations, over `ℂ` -/

theorem length_symMat (n : ℕ) (x : Ico) : (symMat n x).length = n + 1 := by simp [symMat]

theorem length_mzero (n : ℕ) : (mzero n).length = n + 1 := by simp [mzero]

theorem toMat_mzero (n : ℕ) : toMat n (mzero n) = 0 := by
  ext i k
  simp only [toMat, mzero, Matrix.zero_apply, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> simp [toPoly_replicate_zero, toPoly]

theorem getD_zipWith {α β γ : Type*} (f : α → β → γ) (A : List α) (B : List β) (k : ℕ) (da : α) (db : β)
    (dc : γ) (hA : k < A.length) (hB : k < B.length) :
    (List.zipWith f A B).getD k dc = f (A.getD k da) (B.getD k db) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem hA,
    List.getElem?_eq_getElem hB]

theorem toMat_madd (n : ℕ) (A B : List (List Zφi)) (hA : A.length = n + 1) (hB : B.length = n + 1) :
    toMat n (madd A B) = toMat n A + toMat n B := by
  ext i k
  simp only [toMat, madd, Matrix.add_apply]
  rw [getD_zipWith padd A B k [] [] [] (by omega) (by omega), toPoly_padd, coeff_add]

theorem length_madd (A B : List (List Zφi)) : (madd A B).length = min A.length B.length := by
  simp [madd]

/-- The sum of the matrices over a list, over `ℂ`. -/
theorem toMat_opSum (n : ℕ) (L : List Ico) :
    (opSum n L).length = n + 1 ∧ toMat n (opSum n L) = (L.map (rep n)).sum := by
  induction L with
  | nil => exact ⟨length_mzero n, by simp [opSum, toMat_mzero]⟩
  | cons x L ih =>
    have e : opSum n (x :: L) = madd (symMat n x) (opSum n L) := by simp [opSum]
    rw [e]
    refine ⟨by rw [length_madd, length_symMat, ih.1, min_self], ?_⟩
    rw [toMat_madd n _ _ (length_symMat n x) ih.1, ih.2, List.map_cons, List.sum_cons]
    rfl

theorem toMat_mscale (n : ℕ) (c : Zφi) (A : List (List Zφi)) :
    toMat n (mscale c A) = toC c • toMat n A := by
  ext i k
  simp only [toMat, mscale, Matrix.smul_apply, smul_eq_mul]
  by_cases hk : k < A.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some,
      Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some,
      toPoly_map_mul, coeff_C_mul]
  · rw [List.getD_eq_default _ _ (by simpa using hk), List.getD_eq_default _ _ (by simpa using hk)]
    simp [toPoly]

theorem toPoly_col (z : List Zφi) (col : List Zφi) (A : List (List Zφi)) :
    toPoly ((List.zipWith (fun b acol => acol.map (Zφi.mul b)) col A).foldr padd z) =
      toPoly z + ∑ j ∈ Finset.range A.length, C (toC (col.getD j Zφi.zero)) * toPoly (A.getD j []) := by
  induction A generalizing col with
  | nil => simp
  | cons a A ih =>
    cases col with
    | nil => simp [toC_zero]
    | cons b col =>
      rw [List.zipWith_cons_cons, List.foldr_cons, toPoly_padd, toPoly_map_mul, ih, List.length_cons,
        Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      ring

theorem toMat_mmul (n : ℕ) (A B : List (List Zφi)) (hA : A.length = n + 1) (hB : B.length = n + 1) :
    toMat n (mmul n A B) = toMat n A * toMat n B := by
  ext i k
  have hk : (k : ℕ) < B.length := by omega
  simp only [toMat, mmul, Matrix.mul_apply]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some,
    Option.getD_some, toPoly_col, toPoly_replicate_zero, zero_add, hA, finsetSum_coeff]
  rw [Fin.sum_univ_eq_sum_range (fun j => (toPoly (A.getD j [])).coeff i * (toPoly (B.getD k [])).coeff j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [coeff_C_mul, coeff_toPoly, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  ring

/-! ## The algebra of `Ico` used for the group and the cosets -/

namespace Ico

theorem mul_assoc' (x y z : Ico) : mul (mul x y) z = mul x (mul y z) := by
  ext <;> simp only [mul, gA, gB] <;> ring

theorem gsmul_mul (c : ℤ) (x y : Ico) : mul (gsmul c 0 x) y = gsmul c 0 (mul x y) := by
  ext <;> simp only [mul, gsmul, gA, gB] <;> ring

theorem mul_gsmul (c : ℤ) (x y : Ico) : mul x (gsmul c 0 y) = gsmul c 0 (mul x y) := by
  ext <;> simp only [mul, gsmul, gA, gB] <;> ring

theorem gsmul_gsmul (c d : ℤ) (x : Ico) : gsmul c 0 (gsmul d 0 x) = gsmul (c * d) 0 x := by
  ext <;> simp only [gsmul, gA, gB] <;> ring

theorem gsmul_inj {c : ℤ} (hc : c ≠ 0) {x y : Ico} (h : gsmul c 0 x = gsmul c 0 y) : x = y := by
  cases x; cases y
  simp only [gsmul, gA, gB, Ico.mk.injEq, add_zero, zero_mul, mul_right_inj' hc] at h ⊢
  exact h

theorem halfIco_gsmul_two (x : Ico) : halfIco (gsmul 2 0 x) = x := by
  cases x; simp only [halfIco, gsmul, gA, gB, Ico.mk.injEq]; omega

theorem one2_mul (v : Ico) : mul ⟨2, 0, 0, 0, 0, 0, 0, 0⟩ v = gsmul 2 0 v := by
  ext <;> simp only [mul, gsmul, gA, gB] <;> ring

theorem m1_mul (v : Ico) : mul ⟨-2, 0, 0, 0, 0, 0, 0, 0⟩ v = gsmul 2 0 (gsmul (-1) 0 v) := by
  ext <;> simp only [mul, gsmul, gA, gB] <;> ring

theorem mul_mul_conj (α x : Ico) : mul (mul x α) (conj α) = gsmul (A α) (B α) x := by
  ext <;> simp only [mul, conj, gsmul, A, B, gA, gB] <;> ring

theorem gsmul_conjNorm (a b : ℤ) (x : Ico) :
    gsmul (a + b) (-b) (gsmul a b x) = gsmul (a ^ 2 + a * b - b ^ 2) 0 x := by
  ext <;> simp only [gsmul, gA, gB] <;> ring

/-- Multiplication by `a + bφ` is injective when its norm `a² + ab − b²` is not zero. -/
theorem gsmul_inj' {a b : ℤ} (h0 : a ^ 2 + a * b - b ^ 2 ≠ 0) {x y : Ico} (h : gsmul a b x = gsmul a b y) :
    x = y :=
  gsmul_inj h0 (by rw [← gsmul_conjNorm, ← gsmul_conjNorm, h])

theorem A_gsmul_two (x : Ico) : A (gsmul 2 0 x) = 4 * A x := by
  simp only [A, gsmul, gA, gB]; ring

theorem B_gsmul_two (x : Ico) : B (gsmul 2 0 x) = 4 * B x := by
  simp only [B, gsmul, gA, gB]; ring

end Ico

/-! ## The group, from two generators and words -/

/-- A word in two generators, applied right to left, each letter a half-step `x ↦ (g x)/2`, from `2·1`. -/
def evalWord (g : Bool → Ico) : List Bool → Ico
  | [] => ⟨2, 0, 0, 0, 0, 0, 0, 0⟩
  | b :: w => halfIco (Ico.mul (g b) (evalWord g w))

/-- **Closure from the generators**: if `2·1 ∈ U`, each generator sends `U` into `2U`, and every element of `U` is a
word, then the product of two elements of `U` is twice an element of `U`. -/
theorem closure_of_words (U : List Ico) (g : Bool → Ico) (words : List (List Bool))
    (h1 : (⟨2, 0, 0, 0, 0, 0, 0, 0⟩ : Ico) ∈ U)
    (hstep : ∀ b, ∀ v ∈ U,
      Ico.mul (g b) v = Ico.gsmul 2 0 (halfIco (Ico.mul (g b) v)) ∧ halfIco (Ico.mul (g b) v) ∈ U)
    (hw : U = words.map (evalWord g)) :
    ∀ u ∈ U, ∀ v ∈ U, ∃ w ∈ U, Ico.mul u v = Ico.gsmul 2 0 w := by
  have key : ∀ w, evalWord g w ∈ U ∧ ∀ v ∈ U, ∃ z ∈ U, Ico.mul (evalWord g w) v = Ico.gsmul 2 0 z := by
    intro w
    induction w with
    | nil => exact ⟨h1, fun v hv => ⟨v, hv, Ico.one2_mul v⟩⟩
    | cons b w ih =>
      obtain ⟨hx, hmul⟩ := ih
      obtain ⟨hgx, hy⟩ := hstep b _ hx
      refine ⟨hy, fun v hv => ?_⟩
      obtain ⟨z, hz, hxz⟩ := hmul v hv
      obtain ⟨hgz, hz'⟩ := hstep b z hz
      refine ⟨halfIco (Ico.mul (g b) z), hz', Ico.gsmul_inj (c := 2) (by norm_num) ?_⟩
      show Ico.gsmul 2 0 (Ico.mul (halfIco (Ico.mul (g b) (evalWord g w))) v) = _
      rw [← Ico.gsmul_mul, ← hgx, Ico.mul_assoc', hxz, Ico.mul_gsmul, hgz, Ico.halfIco_gsmul_two]
  intro u hu v hv
  rw [hw] at hu
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hu
  exact (key w).2 v hv

/-- With `−2·1 ∈ U`, closure gives `−u ∈ U`. -/
theorem neg_mem_of (U : List Ico) (hU : ∀ u ∈ U, ∀ v ∈ U, ∃ w ∈ U, Ico.mul u v = Ico.gsmul 2 0 w)
    (hm1 : (⟨-2, 0, 0, 0, 0, 0, 0, 0⟩ : Ico) ∈ U) : ∀ u ∈ U, Ico.gsmul (-1) 0 u ∈ U := by
  intro u hu
  obtain ⟨w, hw, h⟩ := hU _ hm1 u hu
  rw [Ico.m1_mul] at h
  rwa [Ico.gsmul_inj (by norm_num) h]

/-- An injective self-map of a list without repetitions permutes it. -/
theorem perm_of_inj_mem {l : List Ico} (f : Ico → Ico) (hl : l.Nodup)
    (hf : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) (hmem : ∀ x ∈ l, f x ∈ l) : (l.map f).Perm l := by
  have hn : (l.map f).Nodup := List.Nodup.map_on hf hl
  refine (hn.subperm fun y hy => ?_).perm_of_length_le (by simp)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  exact hmem x hx

theorem rep_gsmul (n : ℕ) (c : ℤ) (w : Ico) : rep n (Ico.gsmul c 0 w) = (c : ℂ) ^ n • rep n w := by
  have h2 : ∀ a b : ℤ, gc (gA c 0 a b) (gB c 0 a b) = c * gc a b := by
    intro a b; rw [gc_mul]; simp [gc]
  have hα : αc (Ico.gsmul c 0 w) = c * αc w := by
    simp only [αc, toC, m11, Ico.gsmul, h2]; ring
  have hβ : βc (Ico.gsmul c 0 w) = c * βc w := by
    simp only [βc, toC, m12, Ico.gsmul, h2]; ring
  have hγ : γc (Ico.gsmul c 0 w) = c * γc w := by
    simp only [γc, toC, m21, Ico.gsmul, gc_neg, h2]; ring
  have hδ : δc (Ico.gsmul c 0 w) = c * δc w := by
    simp only [δc, toC, m22, Ico.gsmul, gc_neg, h2]; ring
  ext i k
  have hk : (k : ℕ) ≤ n := Nat.lt_succ_iff.1 k.isLt
  have hl : ∀ a b : ℂ, lin (c * a) (c * b) = C (c : ℂ) * lin a b := by
    intro a b; simp only [lin, map_mul]; ring
  have hcn : C ((c : ℂ) ^ n) = C (c : ℂ) ^ (n - k) * C (c : ℂ) ^ (k : ℕ) := by
    rw [← map_pow, ← map_pow, ← map_mul, ← pow_add, Nat.sub_add_cancel hk]
  rw [Matrix.smul_apply, rep_apply, rep_apply, hα, hβ, hγ, hδ, hl, hl, mul_pow, mul_pow,
    show C (c : ℂ) ^ (n - k) * lin (αc w) (γc w) ^ (n - k) * (C (c : ℂ) ^ (k : ℕ) * lin (βc w) (δc w) ^ (k : ℕ)) =
      C ((c : ℂ) ^ n) * (lin (αc w) (γc w) ^ (n - k) * lin (βc w) (δc w) ^ (k : ℕ)) by rw [hcn]; ring,
    coeff_C_mul, smul_eq_mul]

/-- **The average over a list closed under `u ↦ −u` vanishes in odd degree.** -/
theorem sum_odd_zero (U : List Ico) (hU : U.Nodup) (hneg : ∀ u ∈ U, Ico.gsmul (-1) 0 u ∈ U) (n : ℕ)
    (hn : Odd n) : (U.map (rep n)).sum = 0 := by
  have hp := perm_of_inj_mem (Ico.gsmul (-1) 0) hU (fun x _ y _ h => Ico.gsmul_inj (by norm_num) h) hneg
  have e : ((U.map (Ico.gsmul (-1) 0)).map (rep n)).sum = (U.map (rep n)).sum := (hp.map _).sum_eq
  rw [List.map_map] at e
  have e2 : U.map (rep n ∘ Ico.gsmul (-1) 0) = (U.map (rep n)).map ((-1 : ℂ) ^ n • ·) := by
    rw [List.map_map]; exact List.map_congr_left fun u _ => by simp [rep_gsmul]
  rw [e2, ← List.smul_sum, Odd.neg_one_pow hn, neg_one_smul] at e
  have h2 : (2 : ℂ) • (U.map (rep n)).sum = 0 := by
    rw [two_smul]; nth_rewrite 1 [← e]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-! ## Cosets -/

/-- The units times the representatives, halved. -/
def cosetList (U reps : List Ico) : List Ico := U.flatMap fun u => reps.map fun a => halfIco (Ico.mul u a)

/-- **The sum over the cosets is the product of the sums**, by `rep_mul`. -/
theorem cosetSum (U reps : List Ico)
    (heven : ∀ u ∈ U, ∀ a ∈ reps, Ico.mul u a = Ico.gsmul 2 0 (halfIco (Ico.mul u a))) (n : ℕ) :
    (2 : ℂ) ^ n • ((cosetList U reps).map (rep n)).sum = (U.map (rep n)).sum * (reps.map (rep n)).sum := by
  induction U with
  | nil => simp [cosetList]
  | cons u U ih =>
    have ih' := ih fun u' hu' a ha => heven u' (List.mem_cons_of_mem _ hu') a ha
    have h1 : (2 : ℂ) ^ n • ((reps.map fun a => halfIco (Ico.mul u a)).map (rep n)).sum =
        rep n u * (reps.map (rep n)).sum := by
      rw [List.smul_sum, List.map_map, List.map_map, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun a ha => ?_
      simp only [Function.comp]
      have := rep_gsmul n 2 (halfIco (Ico.mul u a))
      push_cast at this
      rw [← this, ← heven u List.mem_cons_self a ha, rep_mul]
    simp only [cosetList, List.flatMap_cons, List.map_append, List.sum_append, smul_add, List.map_cons,
      List.sum_cons, add_mul] at ih' ⊢
    rw [h1, ih']

/-- **Different units or representatives give different half-steps**, when the representatives lie in different
cosets. -/
theorem coset_inj (U reps : List Ico) (hU : ∀ u ∈ U, ∀ v ∈ U, ∃ w ∈ U, Ico.mul u v = Ico.gsmul 2 0 w)
    (hconj : ∀ u ∈ U, Ico.conj u ∈ U) (hnormU : ∀ u ∈ U, Ico.A u = 4 ∧ Ico.B u = 0)
    (heven : ∀ u ∈ U, ∀ a ∈ reps, Ico.mul u a = Ico.gsmul 2 0 (halfIco (Ico.mul u a)))
    (hnormR : ∀ a ∈ reps, Ico.A a ^ 2 + Ico.A a * Ico.B a - Ico.B a ^ 2 ≠ 0)
    (hineq : ∀ a ∈ reps, ∀ w ∈ U, ∀ a' ∈ reps, halfIco (Ico.mul w a) = a' → a' = a)
    {u u' a a' : Ico} (hu : u ∈ U) (hu' : u' ∈ U) (ha : a ∈ reps) (ha' : a' ∈ reps)
    (h : halfIco (Ico.mul u a) = halfIco (Ico.mul u' a')) : u = u' ∧ a = a' := by
  have e : Ico.mul u a = Ico.mul u' a' := by rw [heven u hu a ha, heven u' hu' a' ha', h]
  have haa : a = a' := by
    obtain ⟨w, hw, hcw⟩ := hU _ (hconj u' hu') u hu
    have e1 : Ico.mul (Ico.conj u') (Ico.mul u a) = Ico.gsmul 4 0 a' := by
      rw [e, Ico.conj_mul_mul, (hnormU u' hu').1, (hnormU u' hu').2]
    have e2 : Ico.mul (Ico.conj u') (Ico.mul u a) = Ico.gsmul 4 0 (halfIco (Ico.mul w a)) := by
      rw [← Ico.mul_assoc', hcw, Ico.gsmul_mul, heven w hw a ha, Ico.gsmul_gsmul, Ico.halfIco_gsmul_two]
      norm_num
    have := Ico.gsmul_inj (by norm_num) (e1.symm.trans e2)
    exact (hineq a ha w hw a' ha' this.symm).symm
  subst haa
  refine ⟨Ico.gsmul_inj' (hnormR a ha) ?_, rfl⟩
  rw [← Ico.mul_mul_conj, ← Ico.mul_mul_conj, e]

theorem cosetList_nodup (U reps : List Ico) (hUn : U.Nodup) (hRn : reps.Nodup)
    (hinj : ∀ {u u' a a' : Ico}, u ∈ U → u' ∈ U → a ∈ reps → a' ∈ reps →
      halfIco (Ico.mul u a) = halfIco (Ico.mul u' a') → u = u' ∧ a = a') :
    (cosetList U reps).Nodup := by
  rw [cosetList, List.nodup_flatMap]
  refine ⟨fun u hu => List.Nodup.map_on (fun a ha a' ha' h => (hinj hu hu ha ha' h).2) hRn, ?_⟩
  refine List.Pairwise.imp_of_mem (fun {u u'} hu hu' hne => ?_) hUn
  intro x hx hx'
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  obtain ⟨a', ha', h⟩ := List.mem_map.1 hx'
  exact hne (hinj hu hu' ha ha' h.symm).1

/-- The half-steps have the norm of their representative. -/
theorem coset_norm {u a : Ico} (hu : Ico.A u = 4 ∧ Ico.B u = 0)
    (he : Ico.mul u a = Ico.gsmul 2 0 (halfIco (Ico.mul u a))) :
    Ico.A (halfIco (Ico.mul u a)) = Ico.A a ∧ Ico.B (halfIco (Ico.mul u a)) = Ico.B a := by
  have hA := congrArg Ico.A he
  have hB := congrArg Ico.B he
  rw [Ico.A_mul, Ico.A_gsmul_two, hu.1, hu.2] at hA
  rw [Ico.B_mul, Ico.B_gsmul_two, hu.1, hu.2] at hB
  simp only [gA, gB] at hA hB
  constructor <;> linarith

/-! ## Sums in chunks, the fold of `madd`, the trace -/

theorem sum_take_drop {M : Type*} [AddCommMonoid M] (f : Ico → M) (l : List Ico) (m : ℕ) :
    (l.map f).sum = ((l.take m).map f).sum + ((l.drop m).map f).sum := by
  rw [← List.sum_append, ← List.map_append, List.take_append_drop]

/-- A sum over a list, in chunks of `m`. -/
theorem sum_chunks {M : Type*} [AddCommMonoid M] (f : Ico → M) (m : ℕ) :
    ∀ (C : ℕ) (l : List Ico), l.length ≤ C * m →
      (l.map f).sum = ∑ k ∈ Finset.range C, (((l.drop (k * m)).take m).map f).sum
  | 0, l, h => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    subst this; simp
  | C + 1, l, h => by
    rw [Finset.sum_range_succ', sum_take_drop f l m,
      sum_chunks f m C (l.drop m) (by simp only [List.length_drop]; rw [Nat.succ_mul] at h; omega)]
    simp only [List.drop_drop, zero_mul, List.drop_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show m + k * m = (k + 1) * m by ring]

theorem length_foldr_madd (n : ℕ) (L : List (List (List Zφi))) (h : ∀ A ∈ L, A.length = n + 1) :
    (L.foldr madd (mzero n)).length = n + 1 := by
  induction L with
  | nil => exact length_mzero n
  | cons A L ih =>
    rw [List.foldr_cons, length_madd, h A List.mem_cons_self,
      ih fun B hB => h B (List.mem_cons_of_mem _ hB), min_self]

theorem toMat_foldr_madd (n : ℕ) (L : List (List (List Zφi))) (h : ∀ A ∈ L, A.length = n + 1) :
    toMat n (L.foldr madd (mzero n)) = (L.map (toMat n)).sum := by
  induction L with
  | nil => simp [toMat_mzero]
  | cons A L ih =>
    have h' : ∀ B ∈ L, B.length = n + 1 := fun B hB => h B (List.mem_cons_of_mem _ hB)
    rw [List.foldr_cons, toMat_madd n _ _ (h A List.mem_cons_self) (length_foldr_madd n L h'), ih h',
      List.map_cons, List.sum_cons]

def mtrace (n : ℕ) (A : List (List Zφi)) : Zφi :=
  ((List.range (n + 1)).map fun k => (A.getD k []).getD k Zφi.zero).foldr Zφi.add Zφi.zero

theorem toC_foldr_add (l : List Zφi) : toC (l.foldr Zφi.add Zφi.zero) = (l.map toC).sum := by
  induction l with
  | nil => simp [toC_zero]
  | cons a l ih => simp [toC_add, ih]

theorem list_sum_range {M : Type*} [AddCommMonoid M] (g : ℕ → M) (n : ℕ) :
    ((List.range n).map g).sum = ∑ k ∈ Finset.range n, g k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem toC_mtrace (n : ℕ) (A : List (List Zφi)) : toC (mtrace n A) = (toMat n A).trace := by
  rw [mtrace, toC_foldr_add, List.map_map, list_sum_range]
  simp only [Matrix.trace, Matrix.diag, toMat]
  rw [Fin.sum_univ_eq_sum_range (fun k => (toPoly (A.getD k [])).coeff k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [coeff_toPoly]

end BridgeTest
