import Mathlib
import YMGap.H4Fold

/-!
# The icosian half-steps as operators: zero up to spin `11/2`, a Hecke eigenvalue at spin 6

Tom, 2026-11-18, on what else the fold of `E₈` onto `H₄` can do in the Yang–Mills work: "Yes, build them" (the
icosian half-steps: `HalfStepOperators.lean` with the 120 unit icosians in place of the 24 Hurwitz units). The draft
of that day (`scratch_icosian_operators/IcosianOperators.lean`) never compiled: its `decide +kernel` tables summed
120 symmetric-power matrices in one declaration and searched `120³` products, and passed 29 GB. Tom, 2026-11-20:
"in the ymgap can you start and finish the icosine work please". This file is that work finished: the same
statements, the heavy tables replaced by the representation theory they stand for (the receipts of the rewrite are
in `scratch_icosian_operators/`, `check_capped.sh` and `exp/`).

## Where it stood

`HalfStepOperators.lean` proves, by the kernel, that the Hurwitz half-steps of norm `1, 2, 3` add up to the zero
operator on every representation of `SU(2)` of spin `1/2, …, 5/2`, and from spin 3 act as Hecke operators with the
eigenvalues of LMFDB's newforms of level 2. `H4Fold.lean` has the 120 doubled unit icosians (`units600`, the big
shell of the fold, halved) and proves that their traces vanish up to spin `11/2` (`ico_design`); it leaves open that
they are a group and that the averages are zero as operators.

## What is here

The coefficients are `ℤ[φ][i]` (`Zφi`). A doubled icosian `x₀ + x₁i + x₂j + x₃k`, `x_k = a_k + b_k φ`
(`E8Block.Ico`), acts on the plane by the matrix with rows `(x₀ + x₁i, x₂ + x₃i)`, `(−x₂ + x₃i, x₀ − x₁i)`, and on
binary forms of degree `n` by substitution: `symMat n x`, by columns, as in `HalfStepOperators`; `opSum n L` is the
sum over a list. Over `ℂ` (`φ ↦ goldenRatio`, `i ↦ I`) the same matrix is `rep n x`.

* **The representation is multiplicative.** **`rep_mul`**: `rep n (x y) = rep n x · rep n y` for all doubled icosians
  and all `n` (the plane matrix is a homomorphism, `αc_mul` … `δc_mul`, and the substitution of a product is the
  product of the substitutions, `homog_lin_pow`: the homogenisation of a product of linear forms). **`rep_gsmul`**:
  `rep n (c x) = cⁿ rep n x`. The list matrices of the kernel are the matrices over `ℂ` (`toMat_opSum`,
  `toMat_mmul`, `toMat_mscale`, `toC_mtrace`). This is the step `HalfStepOperators` left ("that `symMat` is
  multiplicative is not proved").
* **The units are a group.** `units` is `H4Fold.units600` (**`units_eq`**), 120 distinct (`units_nodup`), of reduced
  norm 1 (`units_norm`), with `2·1` and the conjugates (`units_one`, `units_conj`). Two of them generate:
  each sends the units into twice the units (`gen_step`) and every unit is a word in them (**`words_eval`**, words of
  length at most 8). Hence **`units_mul`**: the product of two units is twice a unit (`closure_of_words`), the gap
  `H4Fold` left, and `units_neg`.
* **Up to spin `11/2`, the zero operator.** **`unitSum_zero`**: for `n = 1, …, 11`, `Σ_u rep n u = 0`. In odd
  degree from `−1` alone (`unitSum_odd`, `sum_odd_zero`); in degree `2, 4, 6` by the kernel over all 120 at once, in
  degree `8, 10` in chunks of 60 and 30 (`chunk_two` … `chunks_ten`). The Hurwitz units of `HalfStepOperators` stop at `5/2`; this is
  Klein's degree 12 of the icosahedral invariants.
* **Spin 6: a projection of rank one.** **`unitSum_twelve`**: `Σ_u rep 12 u = P`, the matrix `P12` written out, in six
  chunks of 20 (`chunks_twelve`). **`P_sq`**: `P² = 2¹²·120·P`; **`P_trace`**: `tr P = 2¹²·120`. So `P` is `2¹²·120`
  times the projection on the one line of spin 6 fixed by the units.
* **The half-steps of three prime norms.** For `π = 2` (inert, `N π = 4`), `π = φ√5 = 2 + φ` (ramified, `N π = 5`)
  and `π = 3 + φ` (split, `N π = 11`): `halfStepsTwo`, `halfStepsSqrt5`, `halfStepsEleven` are the units times
  `N π + 1` representatives, halved (`cosetList`), and the halving is exact (`even_two` …). They have reduced norm `π`
  (**`halfSteps_norm`**), there are `120 (N π + 1)` of them, 600, 720, 1440 (`halfSteps_count`), all different
  (**`halfSteps_nodup`**: the representatives lie in different cosets, `inequiv_two` …, and `coset_inj`). Each
  representative is an integer combination of eight units (`reps_in_ring`).
* **The Hecke operator at spin 6.** With `T π = Σ_a rep 12 a` over the representatives: **`P_hecke_two`**,
  **`P_hecke_sqrt5`**, **`P_hecke_eleven`**: `P · T π = 2¹²·t_π·P` with `t_2 = −100`, `t_{φ√5} = −450 − 720φ`,
  `t_{3+φ} = 11916 + 19152φ` (the kernel's `hecke_two` …). On the line fixed by the units, `T π / 2¹²` acts by `t_π`.
* **The half-step averages themselves.** **`halfSteps_sum_zero`**: for `n = 1, …, 11` the sum of `rep n x` over the
  600, 720, 1440 half-steps of each norm is the zero matrix; **`halfSteps_sum_twelve`**: at spin 6 it is `t_π · P`.
  These come from `rep_mul` and the cosets (`cosetSum`: `2ⁿ Σ_x rep n x = (Σ_u rep n u)(Σ_a rep n a)`), with no
  sum over the half-steps computed. They were item (i) of the draft's open list.
* **Ramanujan at spin 6.** `ramanujan_two`, `ramanujan_sqrt5`, `ramanujan_eleven`: `t_π² ≤ 4 N π · π¹²` in both real
  embeddings of `ℚ(√5)` (`atφ`, `atψ`): the eigenvalue of the normalised operator `T π / π⁶`, a sum of `N π + 1`
  unitaries, is at most `2√(N π)` in size: `1.56 ≤ 4`, `0.72 ≤ 4.47`, and `4.42` (and `0.43`) `≤ 6.63`.

## What this settles and what it does not

Settled, by the kernel and by proof: the unit icosians are a group; their average is the zero operator up to spin
`11/2` and `2¹²·120` times a projection of rank one at spin 6; the half-steps of norms `2, φ√5, 3 + φ` are
`120 (N π + 1)` distinct doubled icosians of that norm, the units times `N π + 1` representatives; their average is
the zero operator up to spin `11/2`, and at spin 6 it is `t_π` times the projection, inside Ramanujan's bound.

Not settled here. (ii) That the lists are all the icosians of these norms: Sage enumerates them in a box and finds
the same sets (`scratch_icosian_operators/compute.sage`, `halfsteps.json`); the count `120 (N π + 1)` is the
classical one (the icosian ring has one class). In Lean this needs the icosian ring mod 2 (its residues are a code
of 16 words, the span of the eight basis units, `scratch_icosian_operators/`) and an enumeration of its vectors of
norm `8` and `12`; not written. (iii) That `t_π` are Hecke eigenvalues of a Hilbert modular form over `ℚ(√5)` of
weight `(14, 2)` (Jacquet–Langlands); LMFDB's tables over `ℚ(√5)` are of parallel weight and are not compared. (iv)
The bound for all primes and spins (Blasius).

For the Yang–Mills statement: the gauge group here is `SU(2)`, while `JointExistenceWithGap` asks for every simple
gauge group; and, as in `HalfStepOperators`, no kinetic step with this weight is built on the submission's objects.
The icosians have one class, so there is no walk on classes: the gain is in the letters (zero on a band of spins
twice as wide as the Hurwitz one), not on the class side. Not on a route.
-/


set_option autoImplicit false
set_option maxRecDepth 100000

namespace YangMills.IcosianOperators

open YangMills.E8Block
open YangMills.H4Fold (halfIco)
open Polynomial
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

-- BEGIN GENERATED units
def units : List Ico := [
  ⟨-1, -1, -1, -1, 0, 0, 0, 0⟩,
  ⟨1, -1, -1, -1, 0, 0, 0, 0⟩,
  ⟨-1, 0, 0, -1, 1, -1, 0, 0⟩,
  ⟨-1, 0, -1, 0, 1, 0, 0, -1⟩,
  ⟨-1, -1, 0, 0, 1, 0, -1, 0⟩,
  ⟨-1, -1, 1, -1, 0, 0, 0, 0⟩,
  ⟨-1, -1, 0, 0, 0, 1, 0, -1⟩,
  ⟨-1, 1, -1, -1, 0, 0, 0, 0⟩,
  ⟨-1, 0, 0, -1, 0, 0, -1, 1⟩,
  ⟨-1, 0, -1, 0, 0, -1, 1, 0⟩,
  ⟨-1, -1, -1, 1, 0, 0, 0, 0⟩,
  ⟨1, 0, 0, -1, -1, -1, 0, 0⟩,
  ⟨1, 0, -1, 0, -1, 0, 0, -1⟩,
  ⟨1, -1, 0, 0, -1, 0, -1, 0⟩,
  ⟨-1, 1, 0, 0, 0, -1, 0, -1⟩,
  ⟨-1, 0, 1, 0, 0, -1, -1, 0⟩,
  ⟨-1, 0, 0, 1, 0, 0, -1, -1⟩,
  ⟨0, 1, -1, 0, -1, -1, 0, 0⟩,
  ⟨0, -1, 0, 1, -1, 0, 0, -1⟩,
  ⟨0, 0, 1, -1, -1, 0, -1, 0⟩,
  ⟨-2, 0, 0, 0, 0, 0, 0, 0⟩,
  ⟨0, -1, -1, 0, -1, 1, 0, 0⟩,
  ⟨0, -1, 0, -1, -1, 0, 0, 1⟩,
  ⟨0, 0, -1, -1, -1, 0, 1, 0⟩,
  ⟨0, 0, 1, 1, -1, 0, -1, 0⟩,
  ⟨0, 1, 0, 1, -1, 0, 0, -1⟩,
  ⟨0, 1, 1, 0, -1, -1, 0, 0⟩,
  ⟨0, 0, -1, 1, -1, 0, 1, 0⟩,
  ⟨0, 1, 0, -1, -1, 0, 0, 1⟩,
  ⟨0, -1, 1, 0, -1, 1, 0, 0⟩,
  ⟨0, 0, -1, 1, 0, -1, 0, -1⟩,
  ⟨0, 1, 0, -1, 0, -1, -1, 0⟩,
  ⟨0, 0, -2, 0, 0, 0, 0, 0⟩,
  ⟨0, 0, -1, -1, 0, -1, 0, 1⟩,
  ⟨0, 1, 0, 1, 0, -1, -1, 0⟩,
  ⟨0, -1, 1, 0, 0, 0, -1, -1⟩,
  ⟨0, -2, 0, 0, 0, 0, 0, 0⟩,
  ⟨0, -1, -1, 0, 0, 0, 1, -1⟩,
  ⟨0, 0, 1, 1, 0, -1, 0, -1⟩,
  ⟨0, -1, 0, -1, 0, 1, -1, 0⟩,
  ⟨0, 0, 0, -2, 0, 0, 0, 0⟩,
  ⟨0, 1, 1, 0, 0, 0, -1, -1⟩,
  ⟨0, -1, 0, 1, 0, 1, -1, 0⟩,
  ⟨0, 0, -1, 1, 0, 1, 0, -1⟩,
  ⟨0, -1, 1, 0, 0, 0, -1, 1⟩,
  ⟨-1, 0, 0, -1, 1, 1, 0, 0⟩,
  ⟨-1, -1, 0, 0, 1, 0, 1, 0⟩,
  ⟨1, -1, 1, -1, 0, 0, 0, 0⟩,
  ⟨1, -1, 0, 0, 0, 1, 0, -1⟩,
  ⟨-1, 0, 1, 0, 1, 0, 0, -1⟩,
  ⟨-1, 0, -1, 0, 1, 0, 0, 1⟩,
  ⟨1, 1, -1, -1, 0, 0, 0, 0⟩,
  ⟨1, 0, 0, -1, 0, 0, -1, 1⟩,
  ⟨-1, 1, 0, 0, 1, 0, -1, 0⟩,
  ⟨1, 0, -1, 0, 0, -1, 1, 0⟩,
  ⟨1, -1, -1, 1, 0, 0, 0, 0⟩,
  ⟨-1, 0, 0, 1, 1, -1, 0, 0⟩,
  ⟨1, 1, 0, 0, 0, -1, 0, -1⟩,
  ⟨1, 0, 1, 0, 0, -1, -1, 0⟩,
  ⟨1, 0, 0, 1, 0, 0, -1, -1⟩,
  ⟨-1, 0, 0, -1, 0, 0, 1, 1⟩,
  ⟨-1, 0, -1, 0, 0, 1, 1, 0⟩,
  ⟨-1, -1, 0, 0, 0, 1, 0, 1⟩,
  ⟨1, 0, 0, -1, -1, 1, 0, 0⟩,
  ⟨-1, 1, 1, -1, 0, 0, 0, 0⟩,
  ⟨-1, 0, 1, 0, 0, 1, -1, 0⟩,
  ⟨1, -1, 0, 0, -1, 0, 1, 0⟩,
  ⟨-1, 0, 0, 1, 0, 0, 1, -1⟩,
  ⟨-1, -1, 1, 1, 0, 0, 0, 0⟩,
  ⟨1, 0, 1, 0, -1, 0, 0, -1⟩,
  ⟨1, 0, -1, 0, -1, 0, 0, 1⟩,
  ⟨-1, 1, 0, 0, 0, -1, 0, 1⟩,
  ⟨-1, 1, -1, 1, 0, 0, 0, 0⟩,
  ⟨1, 1, 0, 0, -1, 0, -1, 0⟩,
  ⟨1, 0, 0, 1, -1, -1, 0, 0⟩,
  ⟨0, 1, -1, 0, 0, 0, 1, -1⟩,
  ⟨0, 0, 1, -1, 0, -1, 0, 1⟩,
  ⟨0, 1, 0, -1, 0, -1, 1, 0⟩,
  ⟨0, -1, -1, 0, 0, 0, 1, 1⟩,
  ⟨0, 0, 0, 2, 0, 0, 0, 0⟩,
  ⟨0, 1, 0, 1, 0, -1, 1, 0⟩,
  ⟨0, 0, -1, -1, 0, 1, 0, 1⟩,
  ⟨0, 1, 1, 0, 0, 0, -1, 1⟩,
  ⟨0, 2, 0, 0, 0, 0, 0, 0⟩,
  ⟨0, 1, -1, 0, 0, 0, 1, 1⟩,
  ⟨0, -1, 0, -1, 0, 1, 1, 0⟩,
  ⟨0, 0, 1, 1, 0, 1, 0, -1⟩,
  ⟨0, 0, 2, 0, 0, 0, 0, 0⟩,
  ⟨0, -1, 0, 1, 0, 1, 1, 0⟩,
  ⟨0, 0, 1, -1, 0, 1, 0, 1⟩,
  ⟨0, 1, -1, 0, 1, -1, 0, 0⟩,
  ⟨0, -1, 0, 1, 1, 0, 0, -1⟩,
  ⟨0, 0, 1, -1, 1, 0, -1, 0⟩,
  ⟨0, -1, -1, 0, 1, 1, 0, 0⟩,
  ⟨0, -1, 0, -1, 1, 0, 0, 1⟩,
  ⟨0, 0, -1, -1, 1, 0, 1, 0⟩,
  ⟨0, 0, 1, 1, 1, 0, -1, 0⟩,
  ⟨0, 1, 0, 1, 1, 0, 0, -1⟩,
  ⟨0, 1, 1, 0, 1, -1, 0, 0⟩,
  ⟨2, 0, 0, 0, 0, 0, 0, 0⟩,
  ⟨0, 0, -1, 1, 1, 0, 1, 0⟩,
  ⟨0, 1, 0, -1, 1, 0, 0, 1⟩,
  ⟨0, -1, 1, 0, 1, 1, 0, 0⟩,
  ⟨1, 0, 0, -1, 0, 0, 1, 1⟩,
  ⟨1, 0, -1, 0, 0, 1, 1, 0⟩,
  ⟨1, -1, 0, 0, 0, 1, 0, 1⟩,
  ⟨-1, 1, 0, 0, 1, 0, 1, 0⟩,
  ⟨-1, 0, 1, 0, 1, 0, 0, 1⟩,
  ⟨-1, 0, 0, 1, 1, 1, 0, 0⟩,
  ⟨1, 1, 1, -1, 0, 0, 0, 0⟩,
  ⟨1, 0, 1, 0, 0, 1, -1, 0⟩,
  ⟨1, 0, 0, 1, 0, 0, 1, -1⟩,
  ⟨1, -1, 1, 1, 0, 0, 0, 0⟩,
  ⟨1, 1, 0, 0, 0, -1, 0, 1⟩,
  ⟨1, 1, -1, 1, 0, 0, 0, 0⟩,
  ⟨1, 1, 0, 0, -1, 0, 1, 0⟩,
  ⟨1, 0, 1, 0, -1, 0, 0, 1⟩,
  ⟨1, 0, 0, 1, -1, 1, 0, 0⟩,
  ⟨-1, 1, 1, 1, 0, 0, 0, 0⟩,
  ⟨1, 1, 1, 1, 0, 0, 0, 0⟩]
-- END GENERATED units

theorem units_eq : units = H4Fold.units600 := by decide +kernel

theorem units_norm : ∀ u ∈ units, Ico.A u = 4 ∧ Ico.B u = 0 := by decide +kernel

theorem units_nodup : units.length = 120 ∧ units.Nodup := by decide +kernel

/-- The unit `1`, doubled. -/
theorem units_one : (⟨2, 0, 0, 0, 0, 0, 0, 0⟩ : Ico) ∈ units := by decide +kernel

theorem units_conj : ∀ u ∈ units, Ico.conj u ∈ units := by decide +kernel

/-! ## The algebra of `Ico` used for the group and the cosets -/


theorem ico_mul_assoc (x y z : Ico) : Ico.mul (Ico.mul x y) z = Ico.mul x (Ico.mul y z) := by
  ext <;> simp only [Ico.mul, gA, gB] <;> ring

theorem ico_gsmul_mul (c : ℤ) (x y : Ico) : Ico.mul (Ico.gsmul c 0 x) y = Ico.gsmul c 0 (Ico.mul x y) := by
  ext <;> simp only [Ico.mul, Ico.gsmul, gA, gB] <;> ring

theorem ico_mul_gsmul (c : ℤ) (x y : Ico) : Ico.mul x (Ico.gsmul c 0 y) = Ico.gsmul c 0 (Ico.mul x y) := by
  ext <;> simp only [Ico.mul, Ico.gsmul, gA, gB] <;> ring

theorem ico_gsmul_gsmul (c d : ℤ) (x : Ico) : Ico.gsmul c 0 (Ico.gsmul d 0 x) = Ico.gsmul (c * d) 0 x := by
  ext <;> simp only [Ico.gsmul, gA, gB] <;> ring

theorem ico_gsmul_inj {c : ℤ} (hc : c ≠ 0) {x y : Ico} (h : Ico.gsmul c 0 x = Ico.gsmul c 0 y) : x = y := by
  cases x; cases y
  simp only [Ico.gsmul, gA, gB, Ico.mk.injEq, add_zero, zero_mul, mul_right_inj' hc] at h ⊢
  exact h

theorem ico_halfIco_gsmul_two (x : Ico) : halfIco (Ico.gsmul 2 0 x) = x := by
  cases x; simp only [halfIco, Ico.gsmul, gA, gB, Ico.mk.injEq]; omega

theorem ico_one2_mul (v : Ico) : Ico.mul ⟨2, 0, 0, 0, 0, 0, 0, 0⟩ v = Ico.gsmul 2 0 v := by
  ext <;> simp only [Ico.mul, Ico.gsmul, gA, gB] <;> ring

theorem ico_m1_mul (v : Ico) : Ico.mul ⟨-2, 0, 0, 0, 0, 0, 0, 0⟩ v = Ico.gsmul 2 0 (Ico.gsmul (-1) 0 v) := by
  ext <;> simp only [Ico.mul, Ico.gsmul, gA, gB] <;> ring

theorem ico_mul_mul_conj (α x : Ico) : Ico.mul (Ico.mul x α) (Ico.conj α) = Ico.gsmul (Ico.A α) (Ico.B α) x := by
  ext <;> simp only [Ico.mul, Ico.conj, Ico.gsmul, Ico.A, Ico.B, gA, gB] <;> ring

theorem ico_gsmul_conjNorm (a b : ℤ) (x : Ico) :
    Ico.gsmul (a + b) (-b) (Ico.gsmul a b x) = Ico.gsmul (a ^ 2 + a * b - b ^ 2) 0 x := by
  ext <;> simp only [Ico.gsmul, gA, gB] <;> ring

/-- Multiplication by `a + bφ` is injective when its norm `a² + ab − b²` is not zero. -/
theorem ico_gsmul_inj_norm {a b : ℤ} (h0 : a ^ 2 + a * b - b ^ 2 ≠ 0) {x y : Ico} (h : Ico.gsmul a b x = Ico.gsmul a b y) :
    x = y :=
  ico_gsmul_inj h0 (by rw [← ico_gsmul_conjNorm, ← ico_gsmul_conjNorm, h])

theorem ico_A_gsmul_two (x : Ico) : Ico.A (Ico.gsmul 2 0 x) = 4 * Ico.A x := by
  simp only [Ico.A, Ico.gsmul, gA, gB]; ring

theorem ico_B_gsmul_two (x : Ico) : Ico.B (Ico.gsmul 2 0 x) = 4 * Ico.B x := by
  simp only [Ico.B, Ico.gsmul, gA, gB]; ring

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
    | nil => exact ⟨h1, fun v hv => ⟨v, hv, ico_one2_mul v⟩⟩
    | cons b w ih =>
      obtain ⟨hx, hmul⟩ := ih
      obtain ⟨hgx, hy⟩ := hstep b _ hx
      refine ⟨hy, fun v hv => ?_⟩
      obtain ⟨z, hz, hxz⟩ := hmul v hv
      obtain ⟨hgz, hz'⟩ := hstep b z hz
      refine ⟨halfIco (Ico.mul (g b) z), hz', ico_gsmul_inj (c := 2) (by norm_num) ?_⟩
      show Ico.gsmul 2 0 (Ico.mul (halfIco (Ico.mul (g b) (evalWord g w))) v) = _
      rw [← ico_gsmul_mul, ← hgx, ico_mul_assoc, hxz, ico_mul_gsmul, hgz, ico_halfIco_gsmul_two]
  intro u hu v hv
  rw [hw] at hu
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hu
  exact (key w).2 v hv

/-- With `−2·1 ∈ U`, closure gives `−u ∈ U`. -/
theorem neg_mem_of (U : List Ico) (hU : ∀ u ∈ U, ∀ v ∈ U, ∃ w ∈ U, Ico.mul u v = Ico.gsmul 2 0 w)
    (hm1 : (⟨-2, 0, 0, 0, 0, 0, 0, 0⟩ : Ico) ∈ U) : ∀ u ∈ U, Ico.gsmul (-1) 0 u ∈ U := by
  intro u hu
  obtain ⟨w, hw, h⟩ := hU _ hm1 u hu
  rw [ico_m1_mul] at h
  rwa [ico_gsmul_inj (by norm_num) h]

/-- An injective self-map of a list without repetitions permutes it. -/
theorem perm_of_inj_mem {l : List Ico} (f : Ico → Ico) (hl : l.Nodup)
    (hf : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) (hmem : ∀ x ∈ l, f x ∈ l) : (l.map f).Perm l := by
  have hn : (l.map f).Nodup := List.Nodup.map_on hf hl
  refine (hn.subperm fun y hy => ?_).perm_of_length_le (by simp)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  exact hmem x hx

/-- The two generators: `units[0]` and `units[24]`. -/
def gen : Bool → Ico
  | false => ⟨-1, -1, -1, -1, 0, 0, 0, 0⟩
  | true => ⟨0, 0, 1, 1, -1, 0, -1, 0⟩

theorem gen_mem : gen false ∈ units ∧ gen true ∈ units := by decide +kernel

/-- `−2·1`, the doubled `−1`. -/
theorem units_m1 : (⟨-2, 0, 0, 0, 0, 0, 0, 0⟩ : Ico) ∈ units := by decide +kernel

/-- **Each generator sends the units into twice the units**: `g v = 2 w`, `w` a unit. -/
theorem gen_step_false : ∀ v ∈ units,
    Ico.mul (gen false) v = Ico.gsmul 2 0 (halfIco (Ico.mul (gen false) v)) ∧
      halfIco (Ico.mul (gen false) v) ∈ units := by decide +kernel

theorem gen_step_true : ∀ v ∈ units,
    Ico.mul (gen true) v = Ico.gsmul 2 0 (halfIco (Ico.mul (gen true) v)) ∧
      halfIco (Ico.mul (gen true) v) ∈ units := by decide +kernel

theorem gen_step : ∀ b, ∀ v ∈ units,
    Ico.mul (gen b) v = Ico.gsmul 2 0 (halfIco (Ico.mul (gen b) v)) ∧ halfIco (Ico.mul (gen b) v) ∈ units
  | false => gen_step_false
  | true => gen_step_true

/-- The words, letter `false` for `gen false`, found by a search from `2·1`: the unit `units[i]` is `words[i]`. -/
def words : List (List Bool) := [
  [false],
  [true, false, true, false, true],
  [true, false, false],
  [false, false, true],
  [false, true, false],
  [false, true, false, true, true, false],
  [false, true, true, false, true, false],
  [true, false, true, true, false, false],
  [true, true, false, true, false, false],
  [false, false, true, true, false, true],
  [false, false, true, false, true, true],
  [true, true, false, false, true],
  [true, false, false, true, true],
  [true, false, true],
  [true, false, true, false, true, true, false, false],
  [true, true, true, false, false, true, true],
  [true, true, false, false, true, true, true],
  [false, true, false, false, true, false],
  [true, false, false, true, false, false],
  [false, false, true, false, false, true],
  [true, false, true, false, true, false],
  [false, false, true, true, true, true, false],
  [false, true, true, true, true, false, false],
  [true, true, true, true],
  [true],
  [false, true, false, false],
  [false, false, true, false],
  [true, true, false, true, false, true, true, false],
  [false, true, true, false, true, false, true, true],
  [true, false, true, true, false, true],
  [true, false, false, true, false, false, true, false],
  [true, false, true, true, false, true, false, false],
  [true, false, false, true, true, true, false],
  [false, true, true, true, false, false, true],
  [false, false, true, true, true, false, false],
  [true, true, false, true, false, true, true],
  [true, false, true, false, false, true, false, false],
  [true, true, true, false, false, true, false],
  [false, true, true, true],
  [false, false, true, false, false, true, false, true],
  [true, true, false, false, true, false, true],
  [true, true, true, false],
  [false, true, false, false, true, false, true, true],
  [false, true, true, false, true, false, false, true],
  [true, true, false, true, false, false, true, false],
  [false, true, true, true, false, false],
  [false, false, true, true, true, false],
  [false, false, true, false, true, true, false, false],
  [false, false, true, true, false, true, false, false],
  [true, true],
  [true, true, true],
  [false, true, false, true, true],
  [false, true, true, false, true],
  [false, false, true, true, false],
  [true, true, false, true, false],
  [true, false, true, true, false],
  [false, true, true, false, false],
  [false, true, true, true, true, false],
  [false, false, true, true, true, true],
  [true, true, true, true, false, false],
  [false, true, false, true],
  [true, false, true, false],
  [true, true, false, false, true, false],
  [false, false, true, true, true],
  [true, false, false, true, true, true, false, false],
  [true, false, false, true, true, true, true],
  [true, true, true, false, false],
  [false, false, true, true, true, false, false, true],
  [true, true, true, true, false, false, true],
  [false, false, true, true, false, false],
  [false, true, true, true, false],
  [true, false, false, true, false, true],
  [true, false, true, false, false, true],
  [false, true, true],
  [true, true, false],
  [true, false, false, true, false, true, true],
  [true, false, false, true, false, true, true, false],
  [true, true, false, true, false, false, true],
  [false, false, true, true],
  [false, true, false, true, true, false, false],
  [false, true, true, false, true, false, false],
  [true, true, false, false],
  [false, false, true, true, false, true, false],
  [false, false, true, false, true, true, false],
  [true, false, false, true],
  [false, true, true, false],
  [true, true, false, true],
  [true, false, true, true],
  [false, false, true, false, false, true, false],
  [false, true, false, false, true, false, false],
  [false, false, true, false, false, true, false, false],
  [false, true, false, false, true],
  [true, false, false, true, false],
  [true, false, true, false, true, true, false],
  [false, true, true, false, true, false, true],
  [true, true, false, true, false, true, false],
  [false, true, false, true, false],
  [false, false, true, false, true],
  [true, false, true, false, false],
  [],
  [true, false, true, true, false, true, false],
  [false, true, false, true, true, false, true],
  [true, false, false, true, false, false, true],
  [false, true],
  [true, false],
  [false, false, true, false, false],
  [false, false, true, true, true, true, false, false],
  [true, true, true, true, false],
  [false, true, true, true, true],
  [true, false, true, false, false, true, false],
  [true, true, true, false, false, true],
  [false, true, false, false, true, false, true],
  [true, false, false, true, true, true],
  [true, true, false, false, true, false, true, true],
  [true, true, true, true, false, false, true, false],
  [true, true, false, false, true, true, true, false],
  [true, false, true, false, true, true],
  [true, true, false, true, false, true],
  [false, false],
  [true, true, false, false, true, true]]


/-- **Every unit is a word in the two generators.** -/
theorem words_eval : units = words.map (evalWord gen) := by decide +kernel

/-- **The 120 unit icosians are closed under the product** (halved): the product of two of them is twice a third. -/
theorem units_mul : ∀ u ∈ units, ∀ v ∈ units, ∃ w ∈ units, Ico.mul u v = Ico.gsmul 2 0 w :=
  closure_of_words units gen words units_one gen_step words_eval

/-- `−u` is a unit with `u`. -/
theorem units_neg : ∀ u ∈ units, Ico.gsmul (-1) 0 u ∈ units := neg_mem_of units units_mul units_m1

/-! ## Cosets -/

/-- The units times the representatives, halved. -/
def cosetList (U reps : List Ico) : List Ico := U.flatMap fun u => reps.map fun a => halfIco (Ico.mul u a)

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
      rw [← ico_mul_assoc, hcw, ico_gsmul_mul, heven w hw a ha, ico_gsmul_gsmul, ico_halfIco_gsmul_two]
      norm_num
    have := ico_gsmul_inj (by norm_num) (e1.symm.trans e2)
    exact (hineq a ha w hw a' ha' this.symm).symm
  subst haa
  refine ⟨ico_gsmul_inj_norm (hnormR a ha) ?_, rfl⟩
  rw [← ico_mul_mul_conj, ← ico_mul_mul_conj, e]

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
  rw [Ico.A_mul, ico_A_gsmul_two, hu.1, hu.2] at hA
  rw [Ico.B_mul, ico_B_gsmul_two, hu.1, hu.2] at hB
  simp only [gA, gB] at hA hB
  constructor <;> linarith

/-! ## Spin 6: the projection -/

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

theorem P12_length : P12.length = 13 := by decide +kernel

/-- `P12² = 2¹²·120·P12`. -/
theorem units_projection : mmul 12 P12 P12 = mscale (Zφi.ofInt (2 ^ 12 * 120)) P12 := by decide +kernel

/-- Its trace is `2¹²·120`. -/
theorem units_rank_one : mtrace 12 P12 = Zφi.ofInt (2 ^ 12 * 120) := by decide +kernel


/-! ## The representatives -/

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

/-- The sum of two points of `ℤ[φ]⁴`. -/
def iadd (x y : Ico) : Ico :=
  ⟨x.a0 + y.a0, x.a1 + y.a1, x.a2 + y.a2, x.a3 + y.a3, x.b0 + y.b0, x.b1 + y.b1, x.b2 + y.b2, x.b3 + y.b3⟩

def ismul (c : ℤ) (x : Ico) : Ico := ⟨c * x.a0, c * x.a1, c * x.a2, c * x.a3, c * x.b0, c * x.b1, c * x.b2, c * x.b3⟩

/-- The integer combination of the eight units of `basisIdx` with coefficients `c`. -/
def combo (c : List ℤ) : Ico :=
  ((c.zip basisIdx).map fun p => ismul p.1 (units.getD p.2 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩)).foldr iadd
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩


theorem reps_norm :
    (∀ a ∈ repsTwo, Ico.A a = 8 ∧ Ico.B a = 0) ∧ (∀ a ∈ repsSqrt5, Ico.A a = 8 ∧ Ico.B a = 4) ∧
      (∀ a ∈ repsEleven, Ico.A a = 12 ∧ Ico.B a = 4) := by decide +kernel

theorem reps_count : repsTwo.length = 5 ∧ repsSqrt5.length = 6 ∧ repsEleven.length = 12 := by decide +kernel

theorem reps_nodup : repsTwo.Nodup ∧ repsSqrt5.Nodup ∧ repsEleven.Nodup := by decide +kernel

/-- **The representatives are in the icosian ring**: integer combinations of eight units. -/
theorem reps_in_ring :
    (∀ p ∈ repsTwo.zip certTwo, combo p.2 = p.1) ∧ (∀ p ∈ repsSqrt5.zip certSqrt5, combo p.2 = p.1) ∧
      (∀ p ∈ repsEleven.zip certEleven, combo p.2 = p.1) := by decide +kernel

/-- Every product of a unit and a representative is even, so halving it is exact. -/
theorem even_two : ∀ u ∈ units, ∀ a ∈ repsTwo, Ico.mul u a = Ico.gsmul 2 0 (halfIco (Ico.mul u a)) := by
  decide +kernel

theorem even_sqrt5 : ∀ u ∈ units, ∀ a ∈ repsSqrt5, Ico.mul u a = Ico.gsmul 2 0 (halfIco (Ico.mul u a)) := by
  decide +kernel

theorem even_eleven : ∀ u ∈ units, ∀ a ∈ repsEleven, Ico.mul u a = Ico.gsmul 2 0 (halfIco (Ico.mul u a)) := by
  decide +kernel

/-- **The representatives lie in different cosets**: a unit times one of them, halved, is no other. -/
theorem inequiv_two : ∀ a ∈ repsTwo, ∀ w ∈ units, ∀ a' ∈ repsTwo, halfIco (Ico.mul w a) = a' → a' = a := by
  decide +kernel

theorem inequiv_sqrt5 : ∀ a ∈ repsSqrt5, ∀ w ∈ units, ∀ a' ∈ repsSqrt5, halfIco (Ico.mul w a) = a' → a' = a := by
  decide +kernel

theorem inequiv_eleven :
    ∀ a ∈ repsEleven, ∀ w ∈ units, ∀ a' ∈ repsEleven, halfIco (Ico.mul w a) = a' → a' = a := by
  decide +kernel


/-! ## The half-steps of three prime norms -/

/-- The doubled icosians of reduced norm `2`: the units times the five representatives, halved. -/
def halfStepsTwo : List Ico := cosetList units repsTwo

/-- Of reduced norm `φ√5 = 2 + φ`. -/
def halfStepsSqrt5 : List Ico := cosetList units repsSqrt5

/-- Of reduced norm `3 + φ`. -/
def halfStepsEleven : List Ico := cosetList units repsEleven

theorem units_length : units.length = 120 := units_nodup.1

/-- **`120 (N π + 1)` of them**: 600, 720, 1440. -/
theorem halfSteps_count :
    halfStepsTwo.length = 600 ∧ halfStepsSqrt5.length = 720 ∧ halfStepsEleven.length = 1440 := by
  decide +kernel

theorem mem_cosetList {reps : List Ico} {x : Ico} :
    x ∈ cosetList units reps ↔ ∃ u ∈ units, ∃ a ∈ reps, x = halfIco (Ico.mul u a) := by
  simp only [cosetList, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨u, hu, a, ha, rfl⟩; exact ⟨u, hu, a, ha, rfl⟩
  · rintro ⟨u, hu, a, ha, rfl⟩; exact ⟨u, hu, a, ha, rfl⟩

theorem cosets_norm {reps : List Ico} {N₁ N₂ : ℤ}
    (heven : ∀ u ∈ units, ∀ a ∈ reps, Ico.mul u a = Ico.gsmul 2 0 (halfIco (Ico.mul u a)))
    (hr : ∀ a ∈ reps, Ico.A a = N₁ ∧ Ico.B a = N₂) : ∀ x ∈ cosetList units reps, Ico.A x = N₁ ∧ Ico.B x = N₂ := by
  intro x hx
  obtain ⟨u, hu, a, ha, rfl⟩ := mem_cosetList.1 hx
  rw [(coset_norm (units_norm u hu) (heven u hu a ha)).1, (coset_norm (units_norm u hu) (heven u hu a ha)).2]
  exact hr a ha

/-- **Reduced norm `π`**, doubled: `A + Bφ = 4π`. -/
theorem halfSteps_norm :
    (∀ x ∈ halfStepsTwo, Ico.A x = 8 ∧ Ico.B x = 0) ∧ (∀ x ∈ halfStepsSqrt5, Ico.A x = 8 ∧ Ico.B x = 4) ∧
      (∀ x ∈ halfStepsEleven, Ico.A x = 12 ∧ Ico.B x = 4) :=
  ⟨cosets_norm even_two reps_norm.1, cosets_norm even_sqrt5 reps_norm.2.1, cosets_norm even_eleven reps_norm.2.2⟩

theorem cosets_nodup {reps : List Ico} (hRn : reps.Nodup)
    (heven : ∀ u ∈ units, ∀ a ∈ reps, Ico.mul u a = Ico.gsmul 2 0 (halfIco (Ico.mul u a)))
    (hnormR : ∀ a ∈ reps, Ico.A a ^ 2 + Ico.A a * Ico.B a - Ico.B a ^ 2 ≠ 0)
    (hineq : ∀ a ∈ reps, ∀ w ∈ units, ∀ a' ∈ reps, halfIco (Ico.mul w a) = a' → a' = a) :
    (cosetList units reps).Nodup :=
  cosetList_nodup units reps units_nodup.2 hRn fun hu hu' ha ha' h =>
    coset_inj units reps units_mul units_conj units_norm heven hnormR hineq hu hu' ha ha' h

/-- **No repetitions**: the cosets are disjoint and each has 120 elements. -/
theorem halfSteps_nodup : halfStepsTwo.Nodup ∧ halfStepsSqrt5.Nodup ∧ halfStepsEleven.Nodup := by
  refine ⟨cosets_nodup reps_nodup.1 even_two (fun a ha => ?_) inequiv_two,
    cosets_nodup reps_nodup.2.1 even_sqrt5 (fun a ha => ?_) inequiv_sqrt5,
    cosets_nodup reps_nodup.2.2 even_eleven (fun a ha => ?_) inequiv_eleven⟩
  · rw [(reps_norm.1 a ha).1, (reps_norm.1 a ha).2]; norm_num
  · rw [(reps_norm.2.1 a ha).1, (reps_norm.2.1 a ha).2]; norm_num
  · rw [(reps_norm.2.2 a ha).1, (reps_norm.2.2 a ha).2]; norm_num


/-! ## The Hecke operator at spin 6 -/

/-- The eigenvalues, `a + bφ`. -/
def tTwo : Zφi := ⟨-100, 0, 0, 0⟩

def tSqrt5 : Zφi := ⟨-450, -720, 0, 0⟩

def tEleven : Zφi := ⟨11916, 19152, 0, 0⟩

/-- **At `π = 2`**: on the line fixed by the units, the sum over the five representatives acts by `−100`. -/
theorem hecke_two : mmul 12 P12 (opSum 12 repsTwo) = mscale (Zφi.mul (Zφi.ofInt (2 ^ 12)) tTwo) P12 := by
  decide +kernel

/-- **At `π = φ√5`**: by `−450 − 720φ = −810 − 360√5`. -/
theorem hecke_sqrt5 :
    mmul 12 P12 (opSum 12 repsSqrt5) = mscale (Zφi.mul (Zφi.ofInt (2 ^ 12)) tSqrt5) P12 := by
  decide +kernel

/-- **At `π = 3 + φ`**: by `11916 + 19152φ = 21492 + 9576√5`. -/
theorem hecke_eleven :
    mmul 12 P12 (opSum 12 repsEleven) = mscale (Zφi.mul (Zφi.ofInt (2 ^ 12)) tEleven) P12 := by
  decide +kernel


/-! ## Ramanujan at spin 6 -/

/-- The product in `ℤ[φ]`, on pairs `(a, b) = a + bφ`. -/
def zmul (x y : ℤ × ℤ) : ℤ × ℤ := (gA x.1 x.2 y.1 y.2, gB x.1 x.2 y.1 y.2)

def zpow (x : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 => zmul x (zpow x k)

/-- The two real embeddings. -/
noncomputable def atφ (x : ℤ × ℤ) : ℝ := x.1 + x.2 * φ

noncomputable def atψ (x : ℤ × ℤ) : ℝ := x.1 + x.2 * ψ

theorem atφ_mul (x y : ℤ × ℤ) : atφ (zmul x y) = atφ x * atφ y := by
  simp only [atφ, zmul, gA, gB]
  push_cast
  linear_combination (-(x.2 : ℝ) * y.2) * Real.goldenRatio_sq

theorem atψ_mul (x y : ℤ × ℤ) : atψ (zmul x y) = atψ x * atψ y := by
  simp only [atψ, zmul, gA, gB]
  push_cast
  linear_combination (-(x.2 : ℝ) * y.2) * Real.goldenConj_sq

theorem atφ_pow (x : ℤ × ℤ) (n : ℕ) : atφ (zpow x n) = atφ x ^ n := by
  induction n with
  | zero => simp [zpow, atφ]
  | succ k ih => rw [zpow, atφ_mul, ih, pow_succ, mul_comm]

theorem atψ_pow (x : ℤ × ℤ) (n : ℕ) : atψ (zpow x n) = atψ x ^ n := by
  induction n with
  | zero => simp [zpow, atψ]
  | succ k ih => rw [zpow, atψ_mul, ih, pow_succ, mul_comm]

theorem atφ_nonneg {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ atφ (a, b) := by
  have h1 : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have h2 : (0 : ℝ) ≤ b := by exact_mod_cast hb
  have := Real.goldenRatio_pos
  simp only [atφ]
  nlinarith

/-- `a + bψ ≥ 0` from integer inequalities: `ψ = (1 − √5)/2`, and `b√5 ≤ 2a + b` once its square is. -/
theorem atψ_nonneg {a b : ℤ} (hb : 0 ≤ b) (h0 : 0 ≤ 2 * a + b) (h : 5 * b ^ 2 ≤ (2 * a + b) ^ 2) :
    0 ≤ atψ (a, b) := by
  have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
  have h0' : (0 : ℝ) ≤ 2 * a + b := by exact_mod_cast h0
  have h' : (5 : ℝ) * b ^ 2 ≤ (2 * a + b) ^ 2 := by exact_mod_cast h
  have hs : √5 * b ≤ 2 * a + b := by
    have e : √5 * b = √(5 * b ^ 2) := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hb']
    rw [e]
    calc √(5 * b ^ 2) ≤ √((2 * a + b) ^ 2) := Real.sqrt_le_sqrt h'
      _ = 2 * a + b := Real.sqrt_sq h0'
  simp only [atψ, Real.goldenConj]
  nlinarith

/-- `4N·πⁿ − t²`, in `ℤ[φ]`. -/
def ramGap (t p : ℤ × ℤ) (N : ℤ) (n : ℕ) : ℤ × ℤ :=
  (4 * N * (zpow p n).1 - (zmul t t).1, 4 * N * (zpow p n).2 - (zmul t t).2)

theorem ramanujan_φ (t p : ℤ × ℤ) (N : ℤ) (n : ℕ) (h : 0 ≤ atφ (ramGap t p N n)) :
    atφ t ^ 2 ≤ 4 * N * atφ p ^ n := by
  have e : atφ (ramGap t p N n) = 4 * N * atφ (zpow p n) - atφ (zmul t t) := by
    simp only [ramGap, atφ]; push_cast; ring
  rw [e, atφ_pow, atφ_mul] at h
  nlinarith

theorem ramanujan_ψ (t p : ℤ × ℤ) (N : ℤ) (n : ℕ) (h : 0 ≤ atψ (ramGap t p N n)) :
    atψ t ^ 2 ≤ 4 * N * atψ p ^ n := by
  have e : atψ (ramGap t p N n) = 4 * N * atψ (zpow p n) - atψ (zmul t t) := by
    simp only [ramGap, atψ]; push_cast; ring
  rw [e, atψ_pow, atψ_mul] at h
  nlinarith

theorem ramGap_two : ramGap (-100, 0) (2, 0) 4 12 = (55536, 0) := by decide +kernel

theorem ramGap_sqrt5 : ramGap (-450, -720) (2, 1) 5 12 = (27091600, 43833600) := by decide +kernel

theorem ramGap_eleven : ramGap (11916, 19152) (3, 1) 11 12 = (636376060, 1027313280) := by decide +kernel

/-- **Ramanujan at `π = 2`**: `t² ≤ 4·4·2¹²`, i.e. `|t|/2⁶ ≤ 2√4`. -/
theorem ramanujan_two :
    atφ (-100, 0) ^ 2 ≤ 4 * 4 * atφ (2, 0) ^ 12 ∧ atψ (-100, 0) ^ 2 ≤ 4 * 4 * atψ (2, 0) ^ 12 := by
  refine ⟨ramanujan_φ _ _ _ _ ?_, ramanujan_ψ _ _ _ _ ?_⟩ <;>
    simp only [Nat.cast_ofNat, ramGap_two]
  · exact atφ_nonneg (by norm_num) (by norm_num)
  · exact atψ_nonneg (by norm_num) (by norm_num) (by norm_num)

/-- **Ramanujan at `π = φ√5`**, in both embeddings (`0.72 ≤ 2√5` in each). -/
theorem ramanujan_sqrt5 :
    atφ (-450, -720) ^ 2 ≤ 4 * 5 * atφ (2, 1) ^ 12 ∧ atψ (-450, -720) ^ 2 ≤ 4 * 5 * atψ (2, 1) ^ 12 := by
  refine ⟨ramanujan_φ _ _ _ _ ?_, ramanujan_ψ _ _ _ _ ?_⟩ <;>
    simp only [Nat.cast_ofNat, ramGap_sqrt5]
  · exact atφ_nonneg (by norm_num) (by norm_num)
  · exact atψ_nonneg (by norm_num) (by norm_num) (by norm_num)

/-- **Ramanujan at `π = 3 + φ`**, in both embeddings (`4.42` and `0.43`, against `2√11 = 6.63`). -/
theorem ramanujan_eleven :
    atφ (11916, 19152) ^ 2 ≤ 4 * 11 * atφ (3, 1) ^ 12 ∧
      atψ (11916, 19152) ^ 2 ≤ 4 * 11 * atψ (3, 1) ^ 12 := by
  refine ⟨ramanujan_φ _ _ _ _ ?_, ramanujan_ψ _ _ _ _ ?_⟩ <;>
    simp only [Nat.cast_ofNat, ramGap_eleven]
  · exact atφ_nonneg (by norm_num) (by norm_num)
  · exact atψ_nonneg (by norm_num) (by norm_num) (by norm_num)


/-! ## Spin 1 to 6: the sums over the units, in chunks -/

theorem chunk_two : opSum 2 units = mzero 2 := by decide +kernel

theorem chunk_four : opSum 4 units = mzero 4 := by decide +kernel

theorem chunk_six : opSum 6 units = mzero 6 := by decide +kernel

theorem chunk_eight_0 : opSum 8 (units.take 60) = mzero 8 := by decide +kernel

theorem chunk_eight_1 : opSum 8 ((units.drop 60).take 60) = mzero 8 := by decide +kernel

def c10_0 : List (List Zφi) := [
  [⟨1776, 140, -196, -380⟩, ⟨160, 1400, 0, 0⟩, ⟨-6120, -2700, 4500, -180⟩, ⟨960, 7200, 0, 0⟩, ⟨-3360, -14280, 15960, -5880⟩, ⟨4032, -5040, 0, 0⟩, ⟨5040, 4200, -15960, 5880⟩, ⟨960, 7200, 0, 0⟩, ⟨-12240, 1980, -4500, 180⟩, ⟨160, 1400, 0, 0⟩, ⟨1080, -1500, 196, 380⟩],
  [⟨48, 144, 596, -344⟩, ⟨1440, -440, -96, 96⟩, ⟨-144, 720, -2556, 1800⟩, ⟨-1728, 480, -1152, 384⟩, ⟨-672, 672, 840, -4368⟩, ⟨4032, -3024, 4032, -4032⟩, ⟨-672, 672, 2184, -336⟩, ⟨7488, 480, -1152, 384⟩, ⟨-144, 720, -1692, -1368⟩, ⟨2976, -440, -96, 96⟩, ⟨48, 144, 116, 136⟩],
  [⟨-136, -60, -4, 100⟩, ⟨-224, 72, 0, 0⟩, ⟨2096, 220, -300, -20⟩, ⟨-704, -288, 0, 0⟩, ⟨560, 1960, -2856, -56⟩, ⟨-1344, 560, 0, 0⟩, ⟨-3360, 1400, 2856, 56⟩, ⟨-704, -288, 0, 0⟩, ⟨600, 660, 300, 20⟩, ⟨-224, 72, 0, 0⟩, ⟨-272, 44, 4, -100⟩],
  [⟨-8, 56, 84, -8⟩, ⟨624, 40, 16, -48⟩, ⟨-360, 408, -588, -312⟩, ⟨640, 480, 448, 64⟩, ⟨-784, 560, 392, -560⟩, ⟨672, -1680, -672, 2016⟩, ⟨-784, 560, 168, -784⟩, ⟨2176, 480, 448, 64⟩, ⟨-360, 408, -348, -264⟩, ⟨-144, 40, 16, -48⟩, ⟨-8, 56, 36, 8⟩],
  [⟨-16, -68, -4, 20⟩, ⟨-320, 88, 0, 0⟩, ⟨120, 420, 84, -132⟩, ⟨-704, -96, 0, 0⟩, ⟨3296, -360, 344, -600⟩, ⟨-384, 912, 0, 0⟩, ⟨-1680, 840, -344, 600⟩, ⟨-704, -96, 0, 0⟩, ⟨-720, 300, -84, 132⟩, ⟨-320, 88, 0, 0⟩, ⟨24, 20, 4, -20⟩],
  [⟨0, 0, 4, -40⟩, ⟨160, -120, 0, 0⟩, ⟨0, 0, -300, 280⟩, ⟨320, -800, 0, 0⟩, ⟨0, 0, 40, 80⟩, ⟨-64, -80, 0, 0⟩, ⟨0, 0, 40, 80⟩, ⟨320, -800, 0, 0⟩, ⟨0, 0, -300, 280⟩, ⟨160, -120, 0, 0⟩, ⟨0, 0, 4, -40⟩],
  [⟨24, 20, -4, 20⟩, ⟨320, -88, 0, 0⟩, ⟨-720, 300, 84, -132⟩, ⟨704, 96, 0, 0⟩, ⟨-1680, 840, 344, -600⟩, ⟨384, -912, 0, 0⟩, ⟨3296, -360, -344, 600⟩, ⟨704, 96, 0, 0⟩, ⟨120, 420, -84, 132⟩, ⟨320, -88, 0, 0⟩, ⟨-16, -68, 4, -20⟩],
  [⟨8, -56, 36, 8⟩, ⟨-144, 40, -16, 48⟩, ⟨360, -408, -348, -264⟩, ⟨2176, 480, -448, -64⟩, ⟨784, -560, 168, -784⟩, ⟨672, -1680, 672, -2016⟩, ⟨784, -560, 392, -560⟩, ⟨640, 480, -448, -64⟩, ⟨360, -408, -588, -312⟩, ⟨624, 40, -16, 48⟩, ⟨8, -56, 84, -8⟩],
  [⟨-272, 44, -4, 100⟩, ⟨224, -72, 0, 0⟩, ⟨600, 660, -300, -20⟩, ⟨704, 288, 0, 0⟩, ⟨-3360, 1400, -2856, -56⟩, ⟨1344, -560, 0, 0⟩, ⟨560, 1960, 2856, 56⟩, ⟨704, 288, 0, 0⟩, ⟨2096, 220, 300, 20⟩, ⟨224, -72, 0, 0⟩, ⟨-136, -60, 4, -100⟩],
  [⟨-48, -144, 116, 136⟩, ⟨2976, -440, 96, -96⟩, ⟨144, -720, -1692, -1368⟩, ⟨7488, 480, 1152, -384⟩, ⟨672, -672, 2184, -336⟩, ⟨4032, -3024, -4032, 4032⟩, ⟨672, -672, 840, -4368⟩, ⟨-1728, 480, 1152, -384⟩, ⟨144, -720, -2556, 1800⟩, ⟨1440, -440, 96, -96⟩, ⟨-48, -144, 596, -344⟩],
  [⟨1080, -1500, -196, -380⟩, ⟨-160, -1400, 0, 0⟩, ⟨-12240, 1980, 4500, -180⟩, ⟨-960, -7200, 0, 0⟩, ⟨5040, 4200, 15960, -5880⟩, ⟨-4032, 5040, 0, 0⟩, ⟨-3360, -14280, -15960, 5880⟩, ⟨-960, -7200, 0, 0⟩, ⟨-6120, -2700, -4500, 180⟩, ⟨-160, -1400, 0, 0⟩, ⟨1776, 140, 196, 380⟩]]

theorem chunk_ten_0 : opSum 10 (units.take 30) = c10_0 := by decide +kernel

def c10_1 : List (List Zφi) := [
  [⟨-1776, -140, 196, 380⟩, ⟨-160, -1400, 0, 0⟩, ⟨6120, 2700, -4500, 180⟩, ⟨-960, -7200, 0, 0⟩, ⟨3360, 14280, -15960, 5880⟩, ⟨-4032, 5040, 0, 0⟩, ⟨-5040, -4200, 15960, -5880⟩, ⟨-960, -7200, 0, 0⟩, ⟨12240, -1980, 4500, -180⟩, ⟨-160, -1400, 0, 0⟩, ⟨-1080, 1500, -196, -380⟩],
  [⟨-48, -144, -596, 344⟩, ⟨-1440, 440, 96, -96⟩, ⟨144, -720, 2556, -1800⟩, ⟨1728, -480, 1152, -384⟩, ⟨672, -672, -840, 4368⟩, ⟨-4032, 3024, -4032, 4032⟩, ⟨672, -672, -2184, 336⟩, ⟨-7488, -480, 1152, -384⟩, ⟨144, -720, 1692, 1368⟩, ⟨-2976, 440, 96, -96⟩, ⟨-48, -144, -116, -136⟩],
  [⟨136, 60, 4, -100⟩, ⟨224, -72, 0, 0⟩, ⟨-2096, -220, 300, 20⟩, ⟨704, 288, 0, 0⟩, ⟨-560, -1960, 2856, 56⟩, ⟨1344, -560, 0, 0⟩, ⟨3360, -1400, -2856, -56⟩, ⟨704, 288, 0, 0⟩, ⟨-600, -660, -300, -20⟩, ⟨224, -72, 0, 0⟩, ⟨272, -44, -4, 100⟩],
  [⟨8, -56, -84, 8⟩, ⟨-624, -40, -16, 48⟩, ⟨360, -408, 588, 312⟩, ⟨-640, -480, -448, -64⟩, ⟨784, -560, -392, 560⟩, ⟨-672, 1680, 672, -2016⟩, ⟨784, -560, -168, 784⟩, ⟨-2176, -480, -448, -64⟩, ⟨360, -408, 348, 264⟩, ⟨144, -40, -16, 48⟩, ⟨8, -56, -36, -8⟩],
  [⟨16, 68, 4, -20⟩, ⟨320, -88, 0, 0⟩, ⟨-120, -420, -84, 132⟩, ⟨704, 96, 0, 0⟩, ⟨-3296, 360, -344, 600⟩, ⟨384, -912, 0, 0⟩, ⟨1680, -840, 344, -600⟩, ⟨704, 96, 0, 0⟩, ⟨720, -300, 84, -132⟩, ⟨320, -88, 0, 0⟩, ⟨-24, -20, -4, 20⟩],
  [⟨0, 0, -4, 40⟩, ⟨-160, 120, 0, 0⟩, ⟨0, 0, 300, -280⟩, ⟨-320, 800, 0, 0⟩, ⟨0, 0, -40, -80⟩, ⟨64, 80, 0, 0⟩, ⟨0, 0, -40, -80⟩, ⟨-320, 800, 0, 0⟩, ⟨0, 0, 300, -280⟩, ⟨-160, 120, 0, 0⟩, ⟨0, 0, -4, 40⟩],
  [⟨-24, -20, 4, -20⟩, ⟨-320, 88, 0, 0⟩, ⟨720, -300, -84, 132⟩, ⟨-704, -96, 0, 0⟩, ⟨1680, -840, -344, 600⟩, ⟨-384, 912, 0, 0⟩, ⟨-3296, 360, 344, -600⟩, ⟨-704, -96, 0, 0⟩, ⟨-120, -420, 84, -132⟩, ⟨-320, 88, 0, 0⟩, ⟨16, 68, -4, 20⟩],
  [⟨-8, 56, -36, -8⟩, ⟨144, -40, 16, -48⟩, ⟨-360, 408, 348, 264⟩, ⟨-2176, -480, 448, 64⟩, ⟨-784, 560, -168, 784⟩, ⟨-672, 1680, -672, 2016⟩, ⟨-784, 560, -392, 560⟩, ⟨-640, -480, 448, 64⟩, ⟨-360, 408, 588, 312⟩, ⟨-624, -40, 16, -48⟩, ⟨-8, 56, -84, 8⟩],
  [⟨272, -44, 4, -100⟩, ⟨-224, 72, 0, 0⟩, ⟨-600, -660, 300, 20⟩, ⟨-704, -288, 0, 0⟩, ⟨3360, -1400, 2856, 56⟩, ⟨-1344, 560, 0, 0⟩, ⟨-560, -1960, -2856, -56⟩, ⟨-704, -288, 0, 0⟩, ⟨-2096, -220, -300, -20⟩, ⟨-224, 72, 0, 0⟩, ⟨136, 60, -4, 100⟩],
  [⟨48, 144, -116, -136⟩, ⟨-2976, 440, -96, 96⟩, ⟨-144, 720, 1692, 1368⟩, ⟨-7488, -480, -1152, 384⟩, ⟨-672, 672, -2184, 336⟩, ⟨-4032, 3024, 4032, -4032⟩, ⟨-672, 672, -840, 4368⟩, ⟨1728, -480, -1152, 384⟩, ⟨-144, 720, 2556, -1800⟩, ⟨-1440, 440, -96, 96⟩, ⟨48, 144, -596, 344⟩],
  [⟨-1080, 1500, 196, 380⟩, ⟨160, 1400, 0, 0⟩, ⟨12240, -1980, -4500, 180⟩, ⟨960, 7200, 0, 0⟩, ⟨-5040, -4200, -15960, 5880⟩, ⟨4032, -5040, 0, 0⟩, ⟨3360, 14280, 15960, -5880⟩, ⟨960, 7200, 0, 0⟩, ⟨6120, 2700, 4500, -180⟩, ⟨160, 1400, 0, 0⟩, ⟨-1776, -140, -196, -380⟩]]

theorem chunk_ten_1 : opSum 10 ((units.drop 30).take 30) = c10_1 := by decide +kernel

def c10_2 : List (List Zφi) := [
  [⟨-1776, -140, 196, 380⟩, ⟨-160, -1400, 0, 0⟩, ⟨6120, 2700, -4500, 180⟩, ⟨-960, -7200, 0, 0⟩, ⟨3360, 14280, -15960, 5880⟩, ⟨-4032, 5040, 0, 0⟩, ⟨-5040, -4200, 15960, -5880⟩, ⟨-960, -7200, 0, 0⟩, ⟨12240, -1980, 4500, -180⟩, ⟨-160, -1400, 0, 0⟩, ⟨-1080, 1500, -196, -380⟩],
  [⟨-48, -144, -596, 344⟩, ⟨-1440, 440, 96, -96⟩, ⟨144, -720, 2556, -1800⟩, ⟨1728, -480, 1152, -384⟩, ⟨672, -672, -840, 4368⟩, ⟨-4032, 3024, -4032, 4032⟩, ⟨672, -672, -2184, 336⟩, ⟨-7488, -480, 1152, -384⟩, ⟨144, -720, 1692, 1368⟩, ⟨-2976, 440, 96, -96⟩, ⟨-48, -144, -116, -136⟩],
  [⟨136, 60, 4, -100⟩, ⟨224, -72, 0, 0⟩, ⟨-2096, -220, 300, 20⟩, ⟨704, 288, 0, 0⟩, ⟨-560, -1960, 2856, 56⟩, ⟨1344, -560, 0, 0⟩, ⟨3360, -1400, -2856, -56⟩, ⟨704, 288, 0, 0⟩, ⟨-600, -660, -300, -20⟩, ⟨224, -72, 0, 0⟩, ⟨272, -44, -4, 100⟩],
  [⟨8, -56, -84, 8⟩, ⟨-624, -40, -16, 48⟩, ⟨360, -408, 588, 312⟩, ⟨-640, -480, -448, -64⟩, ⟨784, -560, -392, 560⟩, ⟨-672, 1680, 672, -2016⟩, ⟨784, -560, -168, 784⟩, ⟨-2176, -480, -448, -64⟩, ⟨360, -408, 348, 264⟩, ⟨144, -40, -16, 48⟩, ⟨8, -56, -36, -8⟩],
  [⟨16, 68, 4, -20⟩, ⟨320, -88, 0, 0⟩, ⟨-120, -420, -84, 132⟩, ⟨704, 96, 0, 0⟩, ⟨-3296, 360, -344, 600⟩, ⟨384, -912, 0, 0⟩, ⟨1680, -840, 344, -600⟩, ⟨704, 96, 0, 0⟩, ⟨720, -300, 84, -132⟩, ⟨320, -88, 0, 0⟩, ⟨-24, -20, -4, 20⟩],
  [⟨0, 0, -4, 40⟩, ⟨-160, 120, 0, 0⟩, ⟨0, 0, 300, -280⟩, ⟨-320, 800, 0, 0⟩, ⟨0, 0, -40, -80⟩, ⟨64, 80, 0, 0⟩, ⟨0, 0, -40, -80⟩, ⟨-320, 800, 0, 0⟩, ⟨0, 0, 300, -280⟩, ⟨-160, 120, 0, 0⟩, ⟨0, 0, -4, 40⟩],
  [⟨-24, -20, 4, -20⟩, ⟨-320, 88, 0, 0⟩, ⟨720, -300, -84, 132⟩, ⟨-704, -96, 0, 0⟩, ⟨1680, -840, -344, 600⟩, ⟨-384, 912, 0, 0⟩, ⟨-3296, 360, 344, -600⟩, ⟨-704, -96, 0, 0⟩, ⟨-120, -420, 84, -132⟩, ⟨-320, 88, 0, 0⟩, ⟨16, 68, -4, 20⟩],
  [⟨-8, 56, -36, -8⟩, ⟨144, -40, 16, -48⟩, ⟨-360, 408, 348, 264⟩, ⟨-2176, -480, 448, 64⟩, ⟨-784, 560, -168, 784⟩, ⟨-672, 1680, -672, 2016⟩, ⟨-784, 560, -392, 560⟩, ⟨-640, -480, 448, 64⟩, ⟨-360, 408, 588, 312⟩, ⟨-624, -40, 16, -48⟩, ⟨-8, 56, -84, 8⟩],
  [⟨272, -44, 4, -100⟩, ⟨-224, 72, 0, 0⟩, ⟨-600, -660, 300, 20⟩, ⟨-704, -288, 0, 0⟩, ⟨3360, -1400, 2856, 56⟩, ⟨-1344, 560, 0, 0⟩, ⟨-560, -1960, -2856, -56⟩, ⟨-704, -288, 0, 0⟩, ⟨-2096, -220, -300, -20⟩, ⟨-224, 72, 0, 0⟩, ⟨136, 60, -4, 100⟩],
  [⟨48, 144, -116, -136⟩, ⟨-2976, 440, -96, 96⟩, ⟨-144, 720, 1692, 1368⟩, ⟨-7488, -480, -1152, 384⟩, ⟨-672, 672, -2184, 336⟩, ⟨-4032, 3024, 4032, -4032⟩, ⟨-672, 672, -840, 4368⟩, ⟨1728, -480, -1152, 384⟩, ⟨-144, 720, 2556, -1800⟩, ⟨-1440, 440, -96, 96⟩, ⟨48, 144, -596, 344⟩],
  [⟨-1080, 1500, 196, 380⟩, ⟨160, 1400, 0, 0⟩, ⟨12240, -1980, -4500, 180⟩, ⟨960, 7200, 0, 0⟩, ⟨-5040, -4200, -15960, 5880⟩, ⟨4032, -5040, 0, 0⟩, ⟨3360, 14280, 15960, -5880⟩, ⟨960, 7200, 0, 0⟩, ⟨6120, 2700, 4500, -180⟩, ⟨160, 1400, 0, 0⟩, ⟨-1776, -140, -196, -380⟩]]

theorem chunk_ten_2 : opSum 10 ((units.drop 60).take 30) = c10_2 := by decide +kernel

def c10_3 : List (List Zφi) := [
  [⟨1776, 140, -196, -380⟩, ⟨160, 1400, 0, 0⟩, ⟨-6120, -2700, 4500, -180⟩, ⟨960, 7200, 0, 0⟩, ⟨-3360, -14280, 15960, -5880⟩, ⟨4032, -5040, 0, 0⟩, ⟨5040, 4200, -15960, 5880⟩, ⟨960, 7200, 0, 0⟩, ⟨-12240, 1980, -4500, 180⟩, ⟨160, 1400, 0, 0⟩, ⟨1080, -1500, 196, 380⟩],
  [⟨48, 144, 596, -344⟩, ⟨1440, -440, -96, 96⟩, ⟨-144, 720, -2556, 1800⟩, ⟨-1728, 480, -1152, 384⟩, ⟨-672, 672, 840, -4368⟩, ⟨4032, -3024, 4032, -4032⟩, ⟨-672, 672, 2184, -336⟩, ⟨7488, 480, -1152, 384⟩, ⟨-144, 720, -1692, -1368⟩, ⟨2976, -440, -96, 96⟩, ⟨48, 144, 116, 136⟩],
  [⟨-136, -60, -4, 100⟩, ⟨-224, 72, 0, 0⟩, ⟨2096, 220, -300, -20⟩, ⟨-704, -288, 0, 0⟩, ⟨560, 1960, -2856, -56⟩, ⟨-1344, 560, 0, 0⟩, ⟨-3360, 1400, 2856, 56⟩, ⟨-704, -288, 0, 0⟩, ⟨600, 660, 300, 20⟩, ⟨-224, 72, 0, 0⟩, ⟨-272, 44, 4, -100⟩],
  [⟨-8, 56, 84, -8⟩, ⟨624, 40, 16, -48⟩, ⟨-360, 408, -588, -312⟩, ⟨640, 480, 448, 64⟩, ⟨-784, 560, 392, -560⟩, ⟨672, -1680, -672, 2016⟩, ⟨-784, 560, 168, -784⟩, ⟨2176, 480, 448, 64⟩, ⟨-360, 408, -348, -264⟩, ⟨-144, 40, 16, -48⟩, ⟨-8, 56, 36, 8⟩],
  [⟨-16, -68, -4, 20⟩, ⟨-320, 88, 0, 0⟩, ⟨120, 420, 84, -132⟩, ⟨-704, -96, 0, 0⟩, ⟨3296, -360, 344, -600⟩, ⟨-384, 912, 0, 0⟩, ⟨-1680, 840, -344, 600⟩, ⟨-704, -96, 0, 0⟩, ⟨-720, 300, -84, 132⟩, ⟨-320, 88, 0, 0⟩, ⟨24, 20, 4, -20⟩],
  [⟨0, 0, 4, -40⟩, ⟨160, -120, 0, 0⟩, ⟨0, 0, -300, 280⟩, ⟨320, -800, 0, 0⟩, ⟨0, 0, 40, 80⟩, ⟨-64, -80, 0, 0⟩, ⟨0, 0, 40, 80⟩, ⟨320, -800, 0, 0⟩, ⟨0, 0, -300, 280⟩, ⟨160, -120, 0, 0⟩, ⟨0, 0, 4, -40⟩],
  [⟨24, 20, -4, 20⟩, ⟨320, -88, 0, 0⟩, ⟨-720, 300, 84, -132⟩, ⟨704, 96, 0, 0⟩, ⟨-1680, 840, 344, -600⟩, ⟨384, -912, 0, 0⟩, ⟨3296, -360, -344, 600⟩, ⟨704, 96, 0, 0⟩, ⟨120, 420, -84, 132⟩, ⟨320, -88, 0, 0⟩, ⟨-16, -68, 4, -20⟩],
  [⟨8, -56, 36, 8⟩, ⟨-144, 40, -16, 48⟩, ⟨360, -408, -348, -264⟩, ⟨2176, 480, -448, -64⟩, ⟨784, -560, 168, -784⟩, ⟨672, -1680, 672, -2016⟩, ⟨784, -560, 392, -560⟩, ⟨640, 480, -448, -64⟩, ⟨360, -408, -588, -312⟩, ⟨624, 40, -16, 48⟩, ⟨8, -56, 84, -8⟩],
  [⟨-272, 44, -4, 100⟩, ⟨224, -72, 0, 0⟩, ⟨600, 660, -300, -20⟩, ⟨704, 288, 0, 0⟩, ⟨-3360, 1400, -2856, -56⟩, ⟨1344, -560, 0, 0⟩, ⟨560, 1960, 2856, 56⟩, ⟨704, 288, 0, 0⟩, ⟨2096, 220, 300, 20⟩, ⟨224, -72, 0, 0⟩, ⟨-136, -60, 4, -100⟩],
  [⟨-48, -144, 116, 136⟩, ⟨2976, -440, 96, -96⟩, ⟨144, -720, -1692, -1368⟩, ⟨7488, 480, 1152, -384⟩, ⟨672, -672, 2184, -336⟩, ⟨4032, -3024, -4032, 4032⟩, ⟨672, -672, 840, -4368⟩, ⟨-1728, 480, 1152, -384⟩, ⟨144, -720, -2556, 1800⟩, ⟨1440, -440, 96, -96⟩, ⟨-48, -144, 596, -344⟩],
  [⟨1080, -1500, -196, -380⟩, ⟨-160, -1400, 0, 0⟩, ⟨-12240, 1980, 4500, -180⟩, ⟨-960, -7200, 0, 0⟩, ⟨5040, 4200, 15960, -5880⟩, ⟨-4032, 5040, 0, 0⟩, ⟨-3360, -14280, -15960, 5880⟩, ⟨-960, -7200, 0, 0⟩, ⟨-6120, -2700, -4500, 180⟩, ⟨-160, -1400, 0, 0⟩, ⟨1776, 140, 196, 380⟩]]

theorem chunk_ten_3 : opSum 10 ((units.drop 90).take 30) = c10_3 := by decide +kernel

theorem chunks_ten : [c10_0, c10_1, c10_2, c10_3].foldr madd (mzero 10) = mzero 10 := by decide +kernel

theorem chunks_ten_length : ∀ A ∈ [c10_0, c10_1, c10_2, c10_3], A.length = 11 := by decide +kernel

def c12_0 : List (List Zφi) := [
  [⟨7359, -1080, 88, -968⟩, ⟨-3720, 396, 948, 8388⟩, ⟨36234, -81972, 1452, -18480⟩, ⟨-4840, -9900, -53020, 40260⟩, ⟨-345015, 11880, 69300, -7920⟩, ⟨36432, -46728, -70488, -83160⟩, ⟨-246708, 138600, 16632, 7392⟩, ⟨11088, 18216, 94248, 97416⟩, ⟨-333135, -11880, -63360, 19800⟩, ⟨11000, 33660, -24860, 660⟩, ⟨7722, -56628, -9636, 19536⟩, ⟨-552, 4356, -1740, -4428⟩, ⟨2951, 1080, 1012, 352⟩],
  [⟨-922, 193, -31, 385⟩, ⟨-1972, -664, 304, 456⟩, ⟨2684, -1650, 2002, -3102⟩, ⟨-1980, 0, 1320, 22440⟩, ⟨-5610, 6435, 9735, -4125⟩, ⟨-1320, 6864, 6336, -1584⟩, ⟨16632, -12012, -13860, -10164⟩, ⟨-19800, 21120, -2640, 528⟩, ⟨-3630, -6105, -4785, 4455⟩, ⟨3740, -440, 2640, 11880⟩, ⟨1804, 990, -814, 594⟩, ⟨2772, -4224, -792, 456⟩, ⟨306, 181, 9, -11⟩],
  [⟨933, -1242, -334, 128⟩, ⟨-56, -204, 964, -1260⟩, ⟨12734, -704, 288, -1056⟩, ⟨1240, -100, -2700, -1660⟩, ⟨-19125, 41370, -6030, 3360⟩, ⟨-7440, 72, 12360, 6408⟩, ⟨-36540, 0, 1008, 4704⟩, ⟨9168, -5640, -1080, -6072⟩, ⟨-9765, 27930, 3990, 960⟩, ⟨1800, -4220, 820, 740⟩, ⟨13566, 704, 240, 960⟩, ⟨-104, 876, 1028, 1332⟩, ⟨501, -858, 70, 160⟩],
  [⟨-186, -301, 105, -83⟩, ⟨-108, 0, -72, 504⟩, ⟨804, 1842, 594, -990⟩, ⟨28, -1848, 272, 792⟩, ⟨-522, 3249, 783, 783⟩, ⟨-216, -1152, -2160, -144⟩, ⟨168, 588, 4956, -2772⟩, ⟨4824, -1584, -2304, 3888⟩, ⟨-270, -5355, 999, -1557⟩, ⟨-4860, 5760, -264, 792⟩, ⟨-588, -2046, 210, 306⟩, ⟨204, -24, 432, -72⟩, ⟨82, 167, -31, 25⟩],
  [⟨-697, 24, -108, 48⟩, ⟨-120, 28, 116, -428⟩, ⟨-3318, 5516, 276, -656⟩, ⟨-280, -1116, -476, 1012⟩, ⟨16209, -264, 184, 1432⟩, ⟨-2192, 1560, -88, 1224⟩, ⟨-756, -9240, -728, -1120⟩, ⟨112, -312, 1576, -4632⟩, ⟨18761, 264, -2492, -416⟩, ⟨1224, 76, -988, 356⟩, ⟨-2070, 3724, -828, 496⟩, ⟨-24, -236, 244, 164⟩, ⟨-673, -24, -16, -40⟩],
  [⟨-38, -75, -23, -11⟩, ⟨-20, 104, -192, 72⟩, ⟨644, -10, -30, 346⟩, ⟨-60, -320, -680, -2680⟩, ⟨-350, -385, 175, 95⟩, ⟨2968, -1584, -2336, -1584⟩, ⟨-1176, 644, -644, 924⟩, ⟨2088, -1536, -1392, -1584⟩, ⟨990, -685, -345, -685⟩, ⟨1340, -440, -1760, -1560⟩, ⟨-364, 6, 290, -118⟩, ⟨-300, 320, -296, 40⟩, ⟨38, 57, 1, 25⟩],
  [⟨117, 150, 38, -16⟩, ⟨600, -252, 132, 324⟩, ⟨-2610, 0, -552, 144⟩, ⟨680, 620, -1420, 980⟩, ⟨5355, -4950, 30, 1200⟩, ⟨-240, 1128, -696, -1560⟩, ⟨-5020, 0, 0, 0⟩, ⟨240, -1128, -696, -1560⟩, ⟨5355, -4950, -30, -1200⟩, ⟨-680, -620, -1420, 980⟩, ⟨-2610, 0, 552, -144⟩, ⟨-600, 252, 132, 324⟩, ⟨117, 150, -38, 16⟩],
  [⟨-38, -57, 1, 25⟩, ⟨-300, 320, 296, -40⟩, ⟨364, -6, 290, -118⟩, ⟨1340, -440, 1760, 1560⟩, ⟨-990, 685, -345, -685⟩, ⟨2088, -1536, 1392, 1584⟩, ⟨1176, -644, -644, 924⟩, ⟨2968, -1584, 2336, 1584⟩, ⟨350, 385, 175, 95⟩, ⟨-60, -320, 680, 2680⟩, ⟨-644, 10, -30, 346⟩, ⟨-20, 104, 192, -72⟩, ⟨38, 75, -23, -11⟩],
  [⟨-673, -24, 16, 40⟩, ⟨24, 236, 244, 164⟩, ⟨-2070, 3724, 828, -496⟩, ⟨-1224, -76, -988, 356⟩, ⟨18761, 264, 2492, 416⟩, ⟨-112, 312, 1576, -4632⟩, ⟨-756, -9240, 728, 1120⟩, ⟨2192, -1560, -88, 1224⟩, ⟨16209, -264, -184, -1432⟩, ⟨280, 1116, -476, 1012⟩, ⟨-3318, 5516, -276, 656⟩, ⟨120, -28, 116, -428⟩, ⟨-697, 24, 108, -48⟩],
  [⟨-82, -167, -31, 25⟩, ⟨204, -24, -432, 72⟩, ⟨588, 2046, 210, 306⟩, ⟨-4860, 5760, 264, -792⟩, ⟨270, 5355, 999, -1557⟩, ⟨4824, -1584, 2304, -3888⟩, ⟨-168, -588, 4956, -2772⟩, ⟨-216, -1152, 2160, 144⟩, ⟨522, -3249, 783, 783⟩, ⟨28, -1848, -272, -792⟩, ⟨-804, -1842, 594, -990⟩, ⟨-108, 0, 72, -504⟩, ⟨186, 301, 105, -83⟩],
  [⟨501, -858, -70, -160⟩, ⟨104, -876, 1028, 1332⟩, ⟨13566, 704, -240, -960⟩, ⟨-1800, 4220, 820, 740⟩, ⟨-9765, 27930, -3990, -960⟩, ⟨-9168, 5640, -1080, -6072⟩, ⟨-36540, 0, -1008, -4704⟩, ⟨7440, -72, 12360, 6408⟩, ⟨-19125, 41370, 6030, -3360⟩, ⟨-1240, 100, -2700, -1660⟩, ⟨12734, -704, -288, 1056⟩, ⟨56, 204, 964, -1260⟩, ⟨933, -1242, 334, -128⟩],
  [⟨-306, -181, 9, -11⟩, ⟨2772, -4224, 792, -456⟩, ⟨-1804, -990, -814, 594⟩, ⟨3740, -440, -2640, -11880⟩, ⟨3630, 6105, -4785, 4455⟩, ⟨-19800, 21120, 2640, -528⟩, ⟨-16632, 12012, -13860, -10164⟩, ⟨-1320, 6864, -6336, 1584⟩, ⟨5610, -6435, 9735, -4125⟩, ⟨-1980, 0, -1320, -22440⟩, ⟨-2684, 1650, 2002, -3102⟩, ⟨-1972, -664, -304, -456⟩, ⟨922, -193, -31, 385⟩],
  [⟨2951, 1080, -1012, -352⟩, ⟨552, -4356, -1740, -4428⟩, ⟨7722, -56628, 9636, -19536⟩, ⟨-11000, -33660, -24860, 660⟩, ⟨-333135, -11880, 63360, -19800⟩, ⟨-11088, -18216, 94248, 97416⟩, ⟨-246708, 138600, -16632, -7392⟩, ⟨-36432, 46728, -70488, -83160⟩, ⟨-345015, 11880, -69300, 7920⟩, ⟨4840, 9900, -53020, 40260⟩, ⟨36234, -81972, -1452, 18480⟩, ⟨3720, -396, 948, 8388⟩, ⟨7359, -1080, -88, 968⟩]]

theorem chunk_twelve_0 : opSum 12 (units.take 20) = c12_0 := by decide +kernel

def c12_1 : List (List Zφi) := [
  [⟨10465, 3240, -528, 264⟩, ⟨-1536, -252, -4740, -4764⟩, ⟨13134, -73788, -1980, -528⟩, ⟨-14960, -32340, 38940, -23980⟩, ⟨-229185, -35640, -9900, 7920⟩, ⟨-53856, 30888, -15048, 24552⟩, ⟨-89628, 179256, -9240, -7392⟩, ⟨-44352, 7128, 7128, 5544⟩, ⟨-165825, 35640, -11880, 11880⟩, ⟨-1760, -31020, 18700, -8140⟩, ⟨63822, -80124, -9900, -528⟩, ⟨6384, -8964, -1332, -4476⟩, ⟨15201, -3240, -220, -352⟩],
  [⟨420, -177, -113, -419⟩, ⟨1144, 1992, -944, -152⟩, ⟨2288, -1474, 594, 3718⟩, ⟨4400, 3080, -6160, -7480⟩, ⟨5280, -495, -9075, 3795⟩, ⟨-12144, -20592, -7392, -10032⟩, ⟨-33264, 13860, 12012, 17556⟩, ⟨35904, -16368, -5280, -5808⟩, ⟨8580, -16335, 14025, -9405⟩, ⟨-6600, 1320, -7920, 13640⟩, ⟨-704, 6622, 4290, -2266⟩, ⟨-8880, 5608, 304, -152⟩, ⟨504, 111, 91, 397⟩],
  [⟨199, -1118, 190, -144⟩, ⟨448, -476, -76, -116⟩, ⟨13834, 2112, 192, -864⟩, ⟨-2880, 3660, -60, -260⟩, ⟨-10215, 28350, 5310, -2160⟩, ⟨7392, 3048, -2712, -1032⟩, ⟨-12180, 0, 336, -7392⟩, ⟨-7200, 7320, 168, -264⟩, ⟨-29415, 50910, 570, -2160⟩, ⟨-3680, 7540, -2140, 2300⟩, ⟨9226, -2112, 240, -960⟩, ⟨-224, -1124, -428, 140⟩, ⟨967, -1214, 74, -144⟩],
  [⟨48, 105, -197, 133⟩, ⟨240, 168, 336, -168⟩, ⟨-528, 210, -414, 1014⟩, ⟨-1832, 5544, -400, -264⟩, ⟨-396, 3159, -1431, -405⟩, ⟨1152, 2448, 1440, 1584⟩, ⟨-1008, 252, -5460, 3444⟩, ⟨-6192, 4752, 2016, -4176⟩, ⟨3960, -297, -1107, 2331⟩, ⟨5456, -7224, 144, -264⟩, ⟨960, -1038, -270, -810⟩, ⟨-360, 72, -720, 984⟩, ⟨36, 105, -17, -11⟩],
  [⟨-463, -72, 84, -48⟩, ⟨48, 196, -84, -124⟩, ⟨-1362, 3780, -4, 80⟩, ⟨-896, 1388, 556, -76⟩, ⟨22639, 792, 1200, -600⟩, ⟨3200, -2904, -616, 1192⟩, ⟨4900, -9800, 3192, 1120⟩, ⟨416, 216, 120, 1000⟩, ⟨17391, -792, 692, 416⟩, ⟨-1520, 1556, 892, -940⟩, ⟨-3922, 6788, 12, 80⟩, ⟨288, 316, -228, -28⟩, ⟨-335, 72, 72, -24⟩],
  [⟨-96, 75, 23, 49⟩, ⟨-184, -312, -176, 136⟩, ⟨600, -106, 370, -546⟩, ⟨320, 680, -400, 1320⟩, ⟨660, -1275, -475, -1105⟩, ⟨-5456, 4752, -224, 528⟩, ⟨0, -588, -84, -1372⟩, ⟨-7840, -432, -2976, 528⟩, ⟨360, 405, 1025, 335⟩, ⟨-1720, 1320, 1040, -280⟩, ⟨744, -266, -30, 446⟩, ⟨544, -248, -80, 72⟩, ⟨36, 27, 3, -47⟩],
  [⟨-97, 194, -22, 0⟩, ⟨-240, 36, 36, -84⟩, ⟨-870, 0, 168, -336⟩, ⟨-560, -500, -940, 540⟩, ⟨2625, -5250, 690, 0⟩, ⟨-768, -408, 840, -72⟩, ⟨12620, 0, 0, 0⟩, ⟨768, 408, 840, -72⟩, ⟨2625, -5250, -690, 0⟩, ⟨560, 500, -940, 540⟩, ⟨-870, 0, -168, 336⟩, ⟨240, -36, 36, -84⟩, ⟨-97, 194, 22, 0⟩],
  [⟨-36, -27, 3, -47⟩, ⟨544, -248, 80, -72⟩, ⟨-744, 266, -30, 446⟩, ⟨-1720, 1320, -1040, 280⟩, ⟨-360, -405, 1025, 335⟩, ⟨-7840, -432, 2976, -528⟩, ⟨0, 588, -84, -1372⟩, ⟨-5456, 4752, 224, -528⟩, ⟨-660, 1275, -475, -1105⟩, ⟨320, 680, 400, -1320⟩, ⟨-600, 106, 370, -546⟩, ⟨-184, -312, 176, -136⟩, ⟨96, -75, 23, 49⟩],
  [⟨-335, 72, -72, 24⟩, ⟨-288, -316, -228, -28⟩, ⟨-3922, 6788, -12, -80⟩, ⟨1520, -1556, 892, -940⟩, ⟨17391, -792, -692, -416⟩, ⟨-416, -216, 120, 1000⟩, ⟨4900, -9800, -3192, -1120⟩, ⟨-3200, 2904, -616, 1192⟩, ⟨22639, 792, -1200, 600⟩, ⟨896, -1388, 556, -76⟩, ⟨-1362, 3780, 4, -80⟩, ⟨-48, -196, -84, -124⟩, ⟨-463, -72, -84, 48⟩],
  [⟨-36, -105, -17, -11⟩, ⟨-360, 72, 720, -984⟩, ⟨-960, 1038, -270, -810⟩, ⟨5456, -7224, -144, 264⟩, ⟨-3960, 297, -1107, 2331⟩, ⟨-6192, 4752, -2016, 4176⟩, ⟨1008, -252, -5460, 3444⟩, ⟨1152, 2448, -1440, -1584⟩, ⟨396, -3159, -1431, -405⟩, ⟨-1832, 5544, 400, 264⟩, ⟨528, -210, -414, 1014⟩, ⟨240, 168, -336, 168⟩, ⟨-48, -105, -197, 133⟩],
  [⟨967, -1214, -74, 144⟩, ⟨224, 1124, -428, 140⟩, ⟨9226, -2112, -240, 960⟩, ⟨3680, -7540, -2140, 2300⟩, ⟨-29415, 50910, -570, 2160⟩, ⟨7200, -7320, 168, -264⟩, ⟨-12180, 0, -336, 7392⟩, ⟨-7392, -3048, -2712, -1032⟩, ⟨-10215, 28350, -5310, 2160⟩, ⟨2880, -3660, -60, -260⟩, ⟨13834, 2112, -192, 864⟩, ⟨-448, 476, -76, -116⟩, ⟨199, -1118, -190, 144⟩],
  [⟨-504, -111, 91, 397⟩, ⟨-8880, 5608, -304, 152⟩, ⟨704, -6622, 4290, -2266⟩, ⟨-6600, 1320, 7920, -13640⟩, ⟨-8580, 16335, 14025, -9405⟩, ⟨35904, -16368, 5280, 5808⟩, ⟨33264, -13860, 12012, 17556⟩, ⟨-12144, -20592, 7392, 10032⟩, ⟨-5280, 495, -9075, 3795⟩, ⟨4400, 3080, 6160, 7480⟩, ⟨-2288, 1474, 594, 3718⟩, ⟨1144, 1992, 944, 152⟩, ⟨-420, 177, -113, -419⟩],
  [⟨15201, -3240, 220, 352⟩, ⟨-6384, 8964, -1332, -4476⟩, ⟨63822, -80124, 9900, 528⟩, ⟨1760, 31020, 18700, -8140⟩, ⟨-165825, 35640, 11880, -11880⟩, ⟨44352, -7128, 7128, 5544⟩, ⟨-89628, 179256, 9240, 7392⟩, ⟨53856, -30888, -15048, 24552⟩, ⟨-229185, -35640, 9900, -7920⟩, ⟨14960, 32340, 38940, -23980⟩, ⟨13134, -73788, 1980, 528⟩, ⟨1536, 252, -4740, -4764⟩, ⟨10465, 3240, 528, -264⟩]]

theorem chunk_twelve_1 : opSum 12 ((units.drop 20).take 20) = c12_1 := by decide +kernel

def c12_2 : List (List Zφi) := [
  [⟨7376, -2160, 440, 704⟩, ⟨5256, -144, 3792, -3624⟩, ⟨61512, -66000, 528, 19008⟩, ⟨19800, 42240, 14080, -16280⟩, ⟨-257400, 23760, -59400, 0⟩, ⟨17424, 15840, 85536, 58608⟩, ⟨114576, 125664, -7392, 0⟩, ⟨33264, -25344, -101376, -102960⟩, ⟨-332640, -23760, 75240, -31680⟩, ⟨-9240, -2640, 6160, 7480⟩, ⟨39336, -85008, 19536, -19008⟩, ⟨-5832, 4608, 3072, 8904⟩, ⟨7048, 2160, -792, 0⟩],
  [⟨502, -16, 144, 34⟩, ⟨828, -1328, 640, -304⟩, ⟨-4972, 3124, -2596, -616⟩, ⟨-2420, -3080, 4840, -14960⟩, ⟨330, -5940, -660, 330⟩, ⟨13464, 13728, 1056, 11616⟩, ⟨16632, -1848, 1848, -7392⟩, ⟨-16104, -4752, 7920, 5280⟩, ⟨-4950, 22440, -9240, 4950⟩, ⟨2860, -880, 5280, -25520⟩, ⟨-1100, -7612, -3476, 1672⟩, ⟨6108, -1384, 488, -304⟩, ⟨-810, -292, -100, -386⟩],
  [⟨548, -1000, 144, 16⟩, ⟨-392, 680, -888, 1376⟩, ⟨10392, -1408, -480, 1920⟩, ⟨1640, -3560, 2760, 1920⟩, ⟨-26100, 41160, 720, -1200⟩, ⟨48, -3120, -9648, -5376⟩, ⟨-25200, 0, -1344, 2688⟩, ⟨-1968, -1680, 912, 6336⟩, ⟨-16260, 32040, -4560, 1200⟩, ⟨1880, -3320, 1320, -3040⟩, ⟨14168, 1408, -480, 0⟩, ⟨328, 248, -600, -1472⟩, ⟨212, -1288, -144, -16⟩],
  [⟨138, 196, 92, -50⟩, ⟨-132, -168, -264, -336⟩, ⟨-276, -2052, -180, -24⟩, ⟨1804, -3696, 128, -528⟩, ⟨918, -6408, 648, -378⟩, ⟨-936, -1296, 720, -1440⟩, ⟨840, -840, 504, -672⟩, ⟨1368, -3168, 288, 288⟩, ⟨-3690, 5652, 108, -774⟩, ⟨-596, 1464, 120, -528⟩, ⟨-372, 3084, 60, 504⟩, ⟨156, -48, 288, -912⟩, ⟨-118, -272, 48, -14⟩],
  [⟨-520, 48, 24, 0⟩, ⟨72, -224, -32, 552⟩, ⟨-2712, 5488, -272, 576⟩, ⟨1176, -272, -80, -936⟩, ⟨16592, -528, -1384, -832⟩, ⟨-1008, 1344, 704, -2416⟩, ⟨10640, -10528, -2464, 0⟩, ⟨-528, 96, -1696, 3632⟩, ⟨19288, 528, 1800, 0⟩, ⟨296, -1632, 96, 584⟩, ⟨-1400, 4272, 816, -576⟩, ⟨-264, -80, -16, -136⟩, ⟨-672, -48, -56, 64⟩],
  [⟨134, 0, 0, -38⟩, ⟨204, 208, 368, -208⟩, ⟨-1244, 116, -340, 200⟩, ⟨-260, -360, 1080, 1360⟩, ⟨-310, 1660, 300, 1010⟩, ⟨2488, -3168, 2560, 1056⟩, ⟨1176, -56, 728, 448⟩, ⟨5752, 1968, 4368, 1056⟩, ⟨-1350, 280, -680, 350⟩, ⟨380, -880, 720, 1840⟩, ⟨-380, 260, -260, -328⟩, ⟨-244, -72, 376, -112⟩, ⟨-74, -84, -4, 22⟩],
  [⟨-260, 136, -16, 16⟩, ⟨-360, 216, -168, -240⟩, ⟨-1800, 0, 384, 192⟩, ⟨-120, -120, 2360, -1520⟩, ⟨-60, -5640, -720, -1200⟩, ⟨1008, -720, -144, 1632⟩, ⟨2960, 0, 0, 0⟩, ⟨-1008, 720, -144, 1632⟩, ⟨-60, -5640, 720, 1200⟩, ⟨120, 120, 2360, -1520⟩, ⟨-1800, 0, -384, -192⟩, ⟨360, -216, -168, -240⟩, ⟨-260, 136, 16, -16⟩],
  [⟨74, 84, -4, 22⟩, ⟨-244, -72, -376, 112⟩, ⟨380, -260, -260, -328⟩, ⟨380, -880, -720, -1840⟩, ⟨1350, -280, -680, 350⟩, ⟨5752, 1968, -4368, -1056⟩, ⟨-1176, 56, 728, 448⟩, ⟨2488, -3168, -2560, -1056⟩, ⟨310, -1660, 300, 1010⟩, ⟨-260, -360, -1080, -1360⟩, ⟨1244, -116, -340, 200⟩, ⟨204, 208, -368, 208⟩, ⟨-134, 0, 0, -38⟩],
  [⟨-672, -48, 56, -64⟩, ⟨264, 80, -16, -136⟩, ⟨-1400, 4272, -816, 576⟩, ⟨-296, 1632, 96, 584⟩, ⟨19288, 528, -1800, 0⟩, ⟨528, -96, -1696, 3632⟩, ⟨10640, -10528, 2464, 0⟩, ⟨1008, -1344, 704, -2416⟩, ⟨16592, -528, 1384, 832⟩, ⟨-1176, 272, -80, -936⟩, ⟨-2712, 5488, 272, -576⟩, ⟨-72, 224, -32, 552⟩, ⟨-520, 48, -24, 0⟩],
  [⟨118, 272, 48, -14⟩, ⟨156, -48, -288, 912⟩, ⟨372, -3084, 60, 504⟩, ⟨-596, 1464, -120, 528⟩, ⟨3690, -5652, 108, -774⟩, ⟨1368, -3168, -288, -288⟩, ⟨-840, 840, 504, -672⟩, ⟨-936, -1296, -720, 1440⟩, ⟨-918, 6408, 648, -378⟩, ⟨1804, -3696, -128, 528⟩, ⟨276, 2052, -180, -24⟩, ⟨-132, -168, 264, 336⟩, ⟨-138, -196, 92, -50⟩],
  [⟨212, -1288, 144, 16⟩, ⟨-328, -248, -600, -1472⟩, ⟨14168, 1408, 480, 0⟩, ⟨-1880, 3320, 1320, -3040⟩, ⟨-16260, 32040, 4560, -1200⟩, ⟨1968, 1680, 912, 6336⟩, ⟨-25200, 0, 1344, -2688⟩, ⟨-48, 3120, -9648, -5376⟩, ⟨-26100, 41160, -720, 1200⟩, ⟨-1640, 3560, 2760, 1920⟩, ⟨10392, -1408, 480, -1920⟩, ⟨392, -680, -888, 1376⟩, ⟨548, -1000, -144, -16⟩],
  [⟨810, 292, -100, -386⟩, ⟨6108, -1384, -488, 304⟩, ⟨1100, 7612, -3476, 1672⟩, ⟨2860, -880, -5280, 25520⟩, ⟨4950, -22440, -9240, 4950⟩, ⟨-16104, -4752, -7920, -5280⟩, ⟨-16632, 1848, 1848, -7392⟩, ⟨13464, 13728, -1056, -11616⟩, ⟨-330, 5940, -660, 330⟩, ⟨-2420, -3080, -4840, 14960⟩, ⟨4972, -3124, -2596, -616⟩, ⟨828, -1328, -640, 304⟩, ⟨-502, 16, 144, 34⟩],
  [⟨7048, 2160, 792, 0⟩, ⟨5832, -4608, 3072, 8904⟩, ⟨39336, -85008, -19536, 19008⟩, ⟨9240, 2640, 6160, 7480⟩, ⟨-332640, -23760, -75240, 31680⟩, ⟨-33264, 25344, -101376, -102960⟩, ⟨114576, 125664, 7392, 0⟩, ⟨-17424, -15840, 85536, 58608⟩, ⟨-257400, 23760, 59400, 0⟩, ⟨-19800, -42240, 14080, -16280⟩, ⟨61512, -66000, -528, -19008⟩, ⟨-5256, 144, 3792, -3624⟩, ⟨7376, -2160, -440, -704⟩]]

theorem chunk_twelve_2 : opSum 12 ((units.drop 40).take 20) = c12_2 := by decide +kernel

def c12_3 : List (List Zφi) := [
  [⟨7376, -2160, 440, 704⟩, ⟨5256, -144, 3792, -3624⟩, ⟨61512, -66000, 528, 19008⟩, ⟨19800, 42240, 14080, -16280⟩, ⟨-257400, 23760, -59400, 0⟩, ⟨17424, 15840, 85536, 58608⟩, ⟨114576, 125664, -7392, 0⟩, ⟨33264, -25344, -101376, -102960⟩, ⟨-332640, -23760, 75240, -31680⟩, ⟨-9240, -2640, 6160, 7480⟩, ⟨39336, -85008, 19536, -19008⟩, ⟨-5832, 4608, 3072, 8904⟩, ⟨7048, 2160, -792, 0⟩],
  [⟨502, -16, 144, 34⟩, ⟨828, -1328, 640, -304⟩, ⟨-4972, 3124, -2596, -616⟩, ⟨-2420, -3080, 4840, -14960⟩, ⟨330, -5940, -660, 330⟩, ⟨13464, 13728, 1056, 11616⟩, ⟨16632, -1848, 1848, -7392⟩, ⟨-16104, -4752, 7920, 5280⟩, ⟨-4950, 22440, -9240, 4950⟩, ⟨2860, -880, 5280, -25520⟩, ⟨-1100, -7612, -3476, 1672⟩, ⟨6108, -1384, 488, -304⟩, ⟨-810, -292, -100, -386⟩],
  [⟨548, -1000, 144, 16⟩, ⟨-392, 680, -888, 1376⟩, ⟨10392, -1408, -480, 1920⟩, ⟨1640, -3560, 2760, 1920⟩, ⟨-26100, 41160, 720, -1200⟩, ⟨48, -3120, -9648, -5376⟩, ⟨-25200, 0, -1344, 2688⟩, ⟨-1968, -1680, 912, 6336⟩, ⟨-16260, 32040, -4560, 1200⟩, ⟨1880, -3320, 1320, -3040⟩, ⟨14168, 1408, -480, 0⟩, ⟨328, 248, -600, -1472⟩, ⟨212, -1288, -144, -16⟩],
  [⟨138, 196, 92, -50⟩, ⟨-132, -168, -264, -336⟩, ⟨-276, -2052, -180, -24⟩, ⟨1804, -3696, 128, -528⟩, ⟨918, -6408, 648, -378⟩, ⟨-936, -1296, 720, -1440⟩, ⟨840, -840, 504, -672⟩, ⟨1368, -3168, 288, 288⟩, ⟨-3690, 5652, 108, -774⟩, ⟨-596, 1464, 120, -528⟩, ⟨-372, 3084, 60, 504⟩, ⟨156, -48, 288, -912⟩, ⟨-118, -272, 48, -14⟩],
  [⟨-520, 48, 24, 0⟩, ⟨72, -224, -32, 552⟩, ⟨-2712, 5488, -272, 576⟩, ⟨1176, -272, -80, -936⟩, ⟨16592, -528, -1384, -832⟩, ⟨-1008, 1344, 704, -2416⟩, ⟨10640, -10528, -2464, 0⟩, ⟨-528, 96, -1696, 3632⟩, ⟨19288, 528, 1800, 0⟩, ⟨296, -1632, 96, 584⟩, ⟨-1400, 4272, 816, -576⟩, ⟨-264, -80, -16, -136⟩, ⟨-672, -48, -56, 64⟩],
  [⟨134, 0, 0, -38⟩, ⟨204, 208, 368, -208⟩, ⟨-1244, 116, -340, 200⟩, ⟨-260, -360, 1080, 1360⟩, ⟨-310, 1660, 300, 1010⟩, ⟨2488, -3168, 2560, 1056⟩, ⟨1176, -56, 728, 448⟩, ⟨5752, 1968, 4368, 1056⟩, ⟨-1350, 280, -680, 350⟩, ⟨380, -880, 720, 1840⟩, ⟨-380, 260, -260, -328⟩, ⟨-244, -72, 376, -112⟩, ⟨-74, -84, -4, 22⟩],
  [⟨-260, 136, -16, 16⟩, ⟨-360, 216, -168, -240⟩, ⟨-1800, 0, 384, 192⟩, ⟨-120, -120, 2360, -1520⟩, ⟨-60, -5640, -720, -1200⟩, ⟨1008, -720, -144, 1632⟩, ⟨2960, 0, 0, 0⟩, ⟨-1008, 720, -144, 1632⟩, ⟨-60, -5640, 720, 1200⟩, ⟨120, 120, 2360, -1520⟩, ⟨-1800, 0, -384, -192⟩, ⟨360, -216, -168, -240⟩, ⟨-260, 136, 16, -16⟩],
  [⟨74, 84, -4, 22⟩, ⟨-244, -72, -376, 112⟩, ⟨380, -260, -260, -328⟩, ⟨380, -880, -720, -1840⟩, ⟨1350, -280, -680, 350⟩, ⟨5752, 1968, -4368, -1056⟩, ⟨-1176, 56, 728, 448⟩, ⟨2488, -3168, -2560, -1056⟩, ⟨310, -1660, 300, 1010⟩, ⟨-260, -360, -1080, -1360⟩, ⟨1244, -116, -340, 200⟩, ⟨204, 208, -368, 208⟩, ⟨-134, 0, 0, -38⟩],
  [⟨-672, -48, 56, -64⟩, ⟨264, 80, -16, -136⟩, ⟨-1400, 4272, -816, 576⟩, ⟨-296, 1632, 96, 584⟩, ⟨19288, 528, -1800, 0⟩, ⟨528, -96, -1696, 3632⟩, ⟨10640, -10528, 2464, 0⟩, ⟨1008, -1344, 704, -2416⟩, ⟨16592, -528, 1384, 832⟩, ⟨-1176, 272, -80, -936⟩, ⟨-2712, 5488, 272, -576⟩, ⟨-72, 224, -32, 552⟩, ⟨-520, 48, -24, 0⟩],
  [⟨118, 272, 48, -14⟩, ⟨156, -48, -288, 912⟩, ⟨372, -3084, 60, 504⟩, ⟨-596, 1464, -120, 528⟩, ⟨3690, -5652, 108, -774⟩, ⟨1368, -3168, -288, -288⟩, ⟨-840, 840, 504, -672⟩, ⟨-936, -1296, -720, 1440⟩, ⟨-918, 6408, 648, -378⟩, ⟨1804, -3696, -128, 528⟩, ⟨276, 2052, -180, -24⟩, ⟨-132, -168, 264, 336⟩, ⟨-138, -196, 92, -50⟩],
  [⟨212, -1288, 144, 16⟩, ⟨-328, -248, -600, -1472⟩, ⟨14168, 1408, 480, 0⟩, ⟨-1880, 3320, 1320, -3040⟩, ⟨-16260, 32040, 4560, -1200⟩, ⟨1968, 1680, 912, 6336⟩, ⟨-25200, 0, 1344, -2688⟩, ⟨-48, 3120, -9648, -5376⟩, ⟨-26100, 41160, -720, 1200⟩, ⟨-1640, 3560, 2760, 1920⟩, ⟨10392, -1408, 480, -1920⟩, ⟨392, -680, -888, 1376⟩, ⟨548, -1000, -144, -16⟩],
  [⟨810, 292, -100, -386⟩, ⟨6108, -1384, -488, 304⟩, ⟨1100, 7612, -3476, 1672⟩, ⟨2860, -880, -5280, 25520⟩, ⟨4950, -22440, -9240, 4950⟩, ⟨-16104, -4752, -7920, -5280⟩, ⟨-16632, 1848, 1848, -7392⟩, ⟨13464, 13728, -1056, -11616⟩, ⟨-330, 5940, -660, 330⟩, ⟨-2420, -3080, -4840, 14960⟩, ⟨4972, -3124, -2596, -616⟩, ⟨828, -1328, -640, 304⟩, ⟨-502, 16, 144, 34⟩],
  [⟨7048, 2160, 792, 0⟩, ⟨5832, -4608, 3072, 8904⟩, ⟨39336, -85008, -19536, 19008⟩, ⟨9240, 2640, 6160, 7480⟩, ⟨-332640, -23760, -75240, 31680⟩, ⟨-33264, 25344, -101376, -102960⟩, ⟨114576, 125664, 7392, 0⟩, ⟨-17424, -15840, 85536, 58608⟩, ⟨-257400, 23760, 59400, 0⟩, ⟨-19800, -42240, 14080, -16280⟩, ⟨61512, -66000, -528, -19008⟩, ⟨-5256, 144, 3792, -3624⟩, ⟨7376, -2160, -440, -704⟩]]

theorem chunk_twelve_3 : opSum 12 ((units.drop 60).take 20) = c12_3 := by decide +kernel

def c12_4 : List (List Zφi) := [
  [⟨10465, 3240, -528, 264⟩, ⟨-1536, -252, -4740, -4764⟩, ⟨13134, -73788, -1980, -528⟩, ⟨-14960, -32340, 38940, -23980⟩, ⟨-229185, -35640, -9900, 7920⟩, ⟨-53856, 30888, -15048, 24552⟩, ⟨-89628, 179256, -9240, -7392⟩, ⟨-44352, 7128, 7128, 5544⟩, ⟨-165825, 35640, -11880, 11880⟩, ⟨-1760, -31020, 18700, -8140⟩, ⟨63822, -80124, -9900, -528⟩, ⟨6384, -8964, -1332, -4476⟩, ⟨15201, -3240, -220, -352⟩],
  [⟨420, -177, -113, -419⟩, ⟨1144, 1992, -944, -152⟩, ⟨2288, -1474, 594, 3718⟩, ⟨4400, 3080, -6160, -7480⟩, ⟨5280, -495, -9075, 3795⟩, ⟨-12144, -20592, -7392, -10032⟩, ⟨-33264, 13860, 12012, 17556⟩, ⟨35904, -16368, -5280, -5808⟩, ⟨8580, -16335, 14025, -9405⟩, ⟨-6600, 1320, -7920, 13640⟩, ⟨-704, 6622, 4290, -2266⟩, ⟨-8880, 5608, 304, -152⟩, ⟨504, 111, 91, 397⟩],
  [⟨199, -1118, 190, -144⟩, ⟨448, -476, -76, -116⟩, ⟨13834, 2112, 192, -864⟩, ⟨-2880, 3660, -60, -260⟩, ⟨-10215, 28350, 5310, -2160⟩, ⟨7392, 3048, -2712, -1032⟩, ⟨-12180, 0, 336, -7392⟩, ⟨-7200, 7320, 168, -264⟩, ⟨-29415, 50910, 570, -2160⟩, ⟨-3680, 7540, -2140, 2300⟩, ⟨9226, -2112, 240, -960⟩, ⟨-224, -1124, -428, 140⟩, ⟨967, -1214, 74, -144⟩],
  [⟨48, 105, -197, 133⟩, ⟨240, 168, 336, -168⟩, ⟨-528, 210, -414, 1014⟩, ⟨-1832, 5544, -400, -264⟩, ⟨-396, 3159, -1431, -405⟩, ⟨1152, 2448, 1440, 1584⟩, ⟨-1008, 252, -5460, 3444⟩, ⟨-6192, 4752, 2016, -4176⟩, ⟨3960, -297, -1107, 2331⟩, ⟨5456, -7224, 144, -264⟩, ⟨960, -1038, -270, -810⟩, ⟨-360, 72, -720, 984⟩, ⟨36, 105, -17, -11⟩],
  [⟨-463, -72, 84, -48⟩, ⟨48, 196, -84, -124⟩, ⟨-1362, 3780, -4, 80⟩, ⟨-896, 1388, 556, -76⟩, ⟨22639, 792, 1200, -600⟩, ⟨3200, -2904, -616, 1192⟩, ⟨4900, -9800, 3192, 1120⟩, ⟨416, 216, 120, 1000⟩, ⟨17391, -792, 692, 416⟩, ⟨-1520, 1556, 892, -940⟩, ⟨-3922, 6788, 12, 80⟩, ⟨288, 316, -228, -28⟩, ⟨-335, 72, 72, -24⟩],
  [⟨-96, 75, 23, 49⟩, ⟨-184, -312, -176, 136⟩, ⟨600, -106, 370, -546⟩, ⟨320, 680, -400, 1320⟩, ⟨660, -1275, -475, -1105⟩, ⟨-5456, 4752, -224, 528⟩, ⟨0, -588, -84, -1372⟩, ⟨-7840, -432, -2976, 528⟩, ⟨360, 405, 1025, 335⟩, ⟨-1720, 1320, 1040, -280⟩, ⟨744, -266, -30, 446⟩, ⟨544, -248, -80, 72⟩, ⟨36, 27, 3, -47⟩],
  [⟨-97, 194, -22, 0⟩, ⟨-240, 36, 36, -84⟩, ⟨-870, 0, 168, -336⟩, ⟨-560, -500, -940, 540⟩, ⟨2625, -5250, 690, 0⟩, ⟨-768, -408, 840, -72⟩, ⟨12620, 0, 0, 0⟩, ⟨768, 408, 840, -72⟩, ⟨2625, -5250, -690, 0⟩, ⟨560, 500, -940, 540⟩, ⟨-870, 0, -168, 336⟩, ⟨240, -36, 36, -84⟩, ⟨-97, 194, 22, 0⟩],
  [⟨-36, -27, 3, -47⟩, ⟨544, -248, 80, -72⟩, ⟨-744, 266, -30, 446⟩, ⟨-1720, 1320, -1040, 280⟩, ⟨-360, -405, 1025, 335⟩, ⟨-7840, -432, 2976, -528⟩, ⟨0, 588, -84, -1372⟩, ⟨-5456, 4752, 224, -528⟩, ⟨-660, 1275, -475, -1105⟩, ⟨320, 680, 400, -1320⟩, ⟨-600, 106, 370, -546⟩, ⟨-184, -312, 176, -136⟩, ⟨96, -75, 23, 49⟩],
  [⟨-335, 72, -72, 24⟩, ⟨-288, -316, -228, -28⟩, ⟨-3922, 6788, -12, -80⟩, ⟨1520, -1556, 892, -940⟩, ⟨17391, -792, -692, -416⟩, ⟨-416, -216, 120, 1000⟩, ⟨4900, -9800, -3192, -1120⟩, ⟨-3200, 2904, -616, 1192⟩, ⟨22639, 792, -1200, 600⟩, ⟨896, -1388, 556, -76⟩, ⟨-1362, 3780, 4, -80⟩, ⟨-48, -196, -84, -124⟩, ⟨-463, -72, -84, 48⟩],
  [⟨-36, -105, -17, -11⟩, ⟨-360, 72, 720, -984⟩, ⟨-960, 1038, -270, -810⟩, ⟨5456, -7224, -144, 264⟩, ⟨-3960, 297, -1107, 2331⟩, ⟨-6192, 4752, -2016, 4176⟩, ⟨1008, -252, -5460, 3444⟩, ⟨1152, 2448, -1440, -1584⟩, ⟨396, -3159, -1431, -405⟩, ⟨-1832, 5544, 400, 264⟩, ⟨528, -210, -414, 1014⟩, ⟨240, 168, -336, 168⟩, ⟨-48, -105, -197, 133⟩],
  [⟨967, -1214, -74, 144⟩, ⟨224, 1124, -428, 140⟩, ⟨9226, -2112, -240, 960⟩, ⟨3680, -7540, -2140, 2300⟩, ⟨-29415, 50910, -570, 2160⟩, ⟨7200, -7320, 168, -264⟩, ⟨-12180, 0, -336, 7392⟩, ⟨-7392, -3048, -2712, -1032⟩, ⟨-10215, 28350, -5310, 2160⟩, ⟨2880, -3660, -60, -260⟩, ⟨13834, 2112, -192, 864⟩, ⟨-448, 476, -76, -116⟩, ⟨199, -1118, -190, 144⟩],
  [⟨-504, -111, 91, 397⟩, ⟨-8880, 5608, -304, 152⟩, ⟨704, -6622, 4290, -2266⟩, ⟨-6600, 1320, 7920, -13640⟩, ⟨-8580, 16335, 14025, -9405⟩, ⟨35904, -16368, 5280, 5808⟩, ⟨33264, -13860, 12012, 17556⟩, ⟨-12144, -20592, 7392, 10032⟩, ⟨-5280, 495, -9075, 3795⟩, ⟨4400, 3080, 6160, 7480⟩, ⟨-2288, 1474, 594, 3718⟩, ⟨1144, 1992, 944, 152⟩, ⟨-420, 177, -113, -419⟩],
  [⟨15201, -3240, 220, 352⟩, ⟨-6384, 8964, -1332, -4476⟩, ⟨63822, -80124, 9900, 528⟩, ⟨1760, 31020, 18700, -8140⟩, ⟨-165825, 35640, 11880, -11880⟩, ⟨44352, -7128, 7128, 5544⟩, ⟨-89628, 179256, 9240, 7392⟩, ⟨53856, -30888, -15048, 24552⟩, ⟨-229185, -35640, 9900, -7920⟩, ⟨14960, 32340, 38940, -23980⟩, ⟨13134, -73788, 1980, 528⟩, ⟨1536, 252, -4740, -4764⟩, ⟨10465, 3240, 528, -264⟩]]

theorem chunk_twelve_4 : opSum 12 ((units.drop 80).take 20) = c12_4 := by decide +kernel

def c12_5 : List (List Zφi) := [
  [⟨7359, -1080, 88, -968⟩, ⟨-3720, 396, 948, 8388⟩, ⟨36234, -81972, 1452, -18480⟩, ⟨-4840, -9900, -53020, 40260⟩, ⟨-345015, 11880, 69300, -7920⟩, ⟨36432, -46728, -70488, -83160⟩, ⟨-246708, 138600, 16632, 7392⟩, ⟨11088, 18216, 94248, 97416⟩, ⟨-333135, -11880, -63360, 19800⟩, ⟨11000, 33660, -24860, 660⟩, ⟨7722, -56628, -9636, 19536⟩, ⟨-552, 4356, -1740, -4428⟩, ⟨2951, 1080, 1012, 352⟩],
  [⟨-922, 193, -31, 385⟩, ⟨-1972, -664, 304, 456⟩, ⟨2684, -1650, 2002, -3102⟩, ⟨-1980, 0, 1320, 22440⟩, ⟨-5610, 6435, 9735, -4125⟩, ⟨-1320, 6864, 6336, -1584⟩, ⟨16632, -12012, -13860, -10164⟩, ⟨-19800, 21120, -2640, 528⟩, ⟨-3630, -6105, -4785, 4455⟩, ⟨3740, -440, 2640, 11880⟩, ⟨1804, 990, -814, 594⟩, ⟨2772, -4224, -792, 456⟩, ⟨306, 181, 9, -11⟩],
  [⟨933, -1242, -334, 128⟩, ⟨-56, -204, 964, -1260⟩, ⟨12734, -704, 288, -1056⟩, ⟨1240, -100, -2700, -1660⟩, ⟨-19125, 41370, -6030, 3360⟩, ⟨-7440, 72, 12360, 6408⟩, ⟨-36540, 0, 1008, 4704⟩, ⟨9168, -5640, -1080, -6072⟩, ⟨-9765, 27930, 3990, 960⟩, ⟨1800, -4220, 820, 740⟩, ⟨13566, 704, 240, 960⟩, ⟨-104, 876, 1028, 1332⟩, ⟨501, -858, 70, 160⟩],
  [⟨-186, -301, 105, -83⟩, ⟨-108, 0, -72, 504⟩, ⟨804, 1842, 594, -990⟩, ⟨28, -1848, 272, 792⟩, ⟨-522, 3249, 783, 783⟩, ⟨-216, -1152, -2160, -144⟩, ⟨168, 588, 4956, -2772⟩, ⟨4824, -1584, -2304, 3888⟩, ⟨-270, -5355, 999, -1557⟩, ⟨-4860, 5760, -264, 792⟩, ⟨-588, -2046, 210, 306⟩, ⟨204, -24, 432, -72⟩, ⟨82, 167, -31, 25⟩],
  [⟨-697, 24, -108, 48⟩, ⟨-120, 28, 116, -428⟩, ⟨-3318, 5516, 276, -656⟩, ⟨-280, -1116, -476, 1012⟩, ⟨16209, -264, 184, 1432⟩, ⟨-2192, 1560, -88, 1224⟩, ⟨-756, -9240, -728, -1120⟩, ⟨112, -312, 1576, -4632⟩, ⟨18761, 264, -2492, -416⟩, ⟨1224, 76, -988, 356⟩, ⟨-2070, 3724, -828, 496⟩, ⟨-24, -236, 244, 164⟩, ⟨-673, -24, -16, -40⟩],
  [⟨-38, -75, -23, -11⟩, ⟨-20, 104, -192, 72⟩, ⟨644, -10, -30, 346⟩, ⟨-60, -320, -680, -2680⟩, ⟨-350, -385, 175, 95⟩, ⟨2968, -1584, -2336, -1584⟩, ⟨-1176, 644, -644, 924⟩, ⟨2088, -1536, -1392, -1584⟩, ⟨990, -685, -345, -685⟩, ⟨1340, -440, -1760, -1560⟩, ⟨-364, 6, 290, -118⟩, ⟨-300, 320, -296, 40⟩, ⟨38, 57, 1, 25⟩],
  [⟨117, 150, 38, -16⟩, ⟨600, -252, 132, 324⟩, ⟨-2610, 0, -552, 144⟩, ⟨680, 620, -1420, 980⟩, ⟨5355, -4950, 30, 1200⟩, ⟨-240, 1128, -696, -1560⟩, ⟨-5020, 0, 0, 0⟩, ⟨240, -1128, -696, -1560⟩, ⟨5355, -4950, -30, -1200⟩, ⟨-680, -620, -1420, 980⟩, ⟨-2610, 0, 552, -144⟩, ⟨-600, 252, 132, 324⟩, ⟨117, 150, -38, 16⟩],
  [⟨-38, -57, 1, 25⟩, ⟨-300, 320, 296, -40⟩, ⟨364, -6, 290, -118⟩, ⟨1340, -440, 1760, 1560⟩, ⟨-990, 685, -345, -685⟩, ⟨2088, -1536, 1392, 1584⟩, ⟨1176, -644, -644, 924⟩, ⟨2968, -1584, 2336, 1584⟩, ⟨350, 385, 175, 95⟩, ⟨-60, -320, 680, 2680⟩, ⟨-644, 10, -30, 346⟩, ⟨-20, 104, 192, -72⟩, ⟨38, 75, -23, -11⟩],
  [⟨-673, -24, 16, 40⟩, ⟨24, 236, 244, 164⟩, ⟨-2070, 3724, 828, -496⟩, ⟨-1224, -76, -988, 356⟩, ⟨18761, 264, 2492, 416⟩, ⟨-112, 312, 1576, -4632⟩, ⟨-756, -9240, 728, 1120⟩, ⟨2192, -1560, -88, 1224⟩, ⟨16209, -264, -184, -1432⟩, ⟨280, 1116, -476, 1012⟩, ⟨-3318, 5516, -276, 656⟩, ⟨120, -28, 116, -428⟩, ⟨-697, 24, 108, -48⟩],
  [⟨-82, -167, -31, 25⟩, ⟨204, -24, -432, 72⟩, ⟨588, 2046, 210, 306⟩, ⟨-4860, 5760, 264, -792⟩, ⟨270, 5355, 999, -1557⟩, ⟨4824, -1584, 2304, -3888⟩, ⟨-168, -588, 4956, -2772⟩, ⟨-216, -1152, 2160, 144⟩, ⟨522, -3249, 783, 783⟩, ⟨28, -1848, -272, -792⟩, ⟨-804, -1842, 594, -990⟩, ⟨-108, 0, 72, -504⟩, ⟨186, 301, 105, -83⟩],
  [⟨501, -858, -70, -160⟩, ⟨104, -876, 1028, 1332⟩, ⟨13566, 704, -240, -960⟩, ⟨-1800, 4220, 820, 740⟩, ⟨-9765, 27930, -3990, -960⟩, ⟨-9168, 5640, -1080, -6072⟩, ⟨-36540, 0, -1008, -4704⟩, ⟨7440, -72, 12360, 6408⟩, ⟨-19125, 41370, 6030, -3360⟩, ⟨-1240, 100, -2700, -1660⟩, ⟨12734, -704, -288, 1056⟩, ⟨56, 204, 964, -1260⟩, ⟨933, -1242, 334, -128⟩],
  [⟨-306, -181, 9, -11⟩, ⟨2772, -4224, 792, -456⟩, ⟨-1804, -990, -814, 594⟩, ⟨3740, -440, -2640, -11880⟩, ⟨3630, 6105, -4785, 4455⟩, ⟨-19800, 21120, 2640, -528⟩, ⟨-16632, 12012, -13860, -10164⟩, ⟨-1320, 6864, -6336, 1584⟩, ⟨5610, -6435, 9735, -4125⟩, ⟨-1980, 0, -1320, -22440⟩, ⟨-2684, 1650, 2002, -3102⟩, ⟨-1972, -664, -304, -456⟩, ⟨922, -193, -31, 385⟩],
  [⟨2951, 1080, -1012, -352⟩, ⟨552, -4356, -1740, -4428⟩, ⟨7722, -56628, 9636, -19536⟩, ⟨-11000, -33660, -24860, 660⟩, ⟨-333135, -11880, 63360, -19800⟩, ⟨-11088, -18216, 94248, 97416⟩, ⟨-246708, 138600, -16632, -7392⟩, ⟨-36432, 46728, -70488, -83160⟩, ⟨-345015, 11880, -69300, 7920⟩, ⟨4840, 9900, -53020, 40260⟩, ⟨36234, -81972, -1452, 18480⟩, ⟨3720, -396, 948, 8388⟩, ⟨7359, -1080, -88, 968⟩]]

theorem chunk_twelve_5 : opSum 12 ((units.drop 100).take 20) = c12_5 := by decide +kernel

theorem chunks_twelve : [c12_0, c12_1, c12_2, c12_3, c12_4, c12_5].foldr madd (mzero 12) = P12 := by decide +kernel

theorem chunks_twelve_length : ∀ A ∈ [c12_0, c12_1, c12_2, c12_3, c12_4, c12_5], A.length = 13 := by decide +kernel


/-! ## Over `ℂ`: the operators -/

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
  have hp := perm_of_inj_mem (Ico.gsmul (-1) 0) hU (fun x _ y _ h => ico_gsmul_inj (by norm_num) h) hneg
  have e : ((U.map (Ico.gsmul (-1) 0)).map (rep n)).sum = (U.map (rep n)).sum := (hp.map _).sum_eq
  rw [List.map_map] at e
  have e2 : U.map (rep n ∘ Ico.gsmul (-1) 0) = (U.map (rep n)).map ((-1 : ℂ) ^ n • ·) := by
    rw [List.map_map]; exact List.map_congr_left fun u _ => by simp [rep_gsmul]
  rw [e2, ← List.smul_sum, Odd.neg_one_pow hn, neg_one_smul] at e
  have h2 : (2 : ℂ) • (U.map (rep n)).sum = 0 := by
    rw [two_smul]; nth_rewrite 1 [← e]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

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

/-! ## The operators over `ℂ` -/

/-- **The sum over the 120 units of the matrices of the `n`-th symmetric power.** -/
noncomputable def unitSum (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (units.map (rep n)).sum

/-- The spin-6 matrix `P12`, over `ℂ`. -/
noncomputable def P : Matrix (Fin (12 + 1)) (Fin (12 + 1)) ℂ := toMat 12 P12

/-- The sum over the representatives at spin 6. -/
noncomputable def hecke (reps : List Ico) : Matrix (Fin (12 + 1)) (Fin (12 + 1)) ℂ := (reps.map (rep 12)).sum

/-- **Odd degree**: the units are closed under `u ↦ −u`, which acts by `−1`. -/
theorem unitSum_odd {n : ℕ} (hn : Odd n) : unitSum n = 0 := sum_odd_zero units units_nodup.2 units_neg n hn

theorem unitSum_of_opSum {n : ℕ} (h : opSum n units = mzero n) : unitSum n = 0 := by
  rw [unitSum, ← (toMat_opSum n units).2, h, toMat_mzero]

theorem unitSum_eight : unitSum 8 = 0 := by
  rw [unitSum, sum_chunks (rep 8) 60 2 units (by simp [units_length])]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zero_mul, one_mul, List.drop_zero]
  rw [← (toMat_opSum 8 _).2, ← (toMat_opSum 8 _).2, chunk_eight_0, chunk_eight_1, toMat_mzero, add_zero]

theorem unitSum_ten : unitSum 10 = 0 := by
  rw [unitSum, sum_chunks (rep 10) 30 4 units (by simp [units_length])]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zero_mul, one_mul, Nat.reduceMul,
    List.drop_zero]
  rw [← (toMat_opSum 10 _).2, ← (toMat_opSum 10 _).2, ← (toMat_opSum 10 _).2, ← (toMat_opSum 10 _).2,
    chunk_ten_0, chunk_ten_1, chunk_ten_2, chunk_ten_3]
  have h := toMat_foldr_madd 10 _ chunks_ten_length
  rw [chunks_ten, toMat_mzero] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
  rw [h]; abel

/-- **Up to spin `11/2` the average over the units is the zero operator.** -/
theorem unitSum_zero : ∀ n ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], unitSum n = 0 := by
  intro n hn
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact unitSum_odd ⟨0, rfl⟩
  · exact unitSum_of_opSum chunk_two
  · exact unitSum_odd ⟨1, rfl⟩
  · exact unitSum_of_opSum chunk_four
  · exact unitSum_odd ⟨2, rfl⟩
  · exact unitSum_of_opSum chunk_six
  · exact unitSum_odd ⟨3, rfl⟩
  · exact unitSum_eight
  · exact unitSum_odd ⟨4, rfl⟩
  · exact unitSum_ten
  · exact unitSum_odd ⟨5, rfl⟩

/-- **Spin 6: the average over the units is `P`.** -/
theorem unitSum_twelve : unitSum 12 = P := by
  rw [unitSum, sum_chunks (rep 12) 20 6 units (by simp [units_length])]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zero_mul, one_mul, Nat.reduceMul,
    List.drop_zero]
  rw [← (toMat_opSum 12 _).2, ← (toMat_opSum 12 _).2, ← (toMat_opSum 12 _).2, ← (toMat_opSum 12 _).2,
    ← (toMat_opSum 12 _).2, ← (toMat_opSum 12 _).2, chunk_twelve_0, chunk_twelve_1, chunk_twelve_2,
    chunk_twelve_3, chunk_twelve_4, chunk_twelve_5]
  have h := toMat_foldr_madd 12 _ chunks_twelve_length
  rw [chunks_twelve] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
  rw [P, h]; abel

/-- **`P² = 2¹²·120·P`.** -/
theorem P_sq : P * P = ((2 : ℂ) ^ 12 * 120) • P := by
  have h := congrArg (toMat 12) units_projection
  rw [toMat_mmul 12 _ _ P12_length P12_length, toMat_mscale, toC_ofInt] at h
  rw [P, h]; norm_num

/-- **`tr P = 2¹²·120`**: `P / (2¹²·120)` is a projection of rank one. -/
theorem P_trace : P.trace = 2 ^ 12 * 120 := by
  rw [P, ← toC_mtrace, units_rank_one, toC_ofInt]; norm_num

theorem P_hecke {reps : List Ico} {t : Zφi}
    (h : mmul 12 P12 (opSum 12 reps) = mscale (Zφi.mul (Zφi.ofInt (2 ^ 12)) t) P12) :
    P * hecke reps = ((2 : ℂ) ^ 12 * toC t) • P := by
  have e := congrArg (toMat 12) h
  rw [toMat_mmul 12 _ _ P12_length (toMat_opSum 12 reps).1, toMat_mscale, toC_mul, toC_ofInt,
    (toMat_opSum 12 reps).2] at e
  rw [P, hecke, e]; norm_num

/-- **The Hecke operator at `π = 2` acts on the fixed line by `2¹²·(−100)`.** -/
theorem P_hecke_two : P * hecke repsTwo = ((2 : ℂ) ^ 12 * toC tTwo) • P := P_hecke hecke_two

/-- At `π = φ√5`, by `2¹²·(−450 − 720φ)`. -/
theorem P_hecke_sqrt5 : P * hecke repsSqrt5 = ((2 : ℂ) ^ 12 * toC tSqrt5) • P := P_hecke hecke_sqrt5

/-- At `π = 3 + φ`, by `2¹²·(11916 + 19152φ)`. -/
theorem P_hecke_eleven : P * hecke repsEleven = ((2 : ℂ) ^ 12 * toC tEleven) • P := P_hecke hecke_eleven

theorem halfSteps_sum_zero_of {reps : List Ico}
    (heven : ∀ u ∈ units, ∀ a ∈ reps, Ico.mul u a = Ico.gsmul 2 0 (halfIco (Ico.mul u a))) {n : ℕ}
    (hn : unitSum n = 0) : ((cosetList units reps).map (rep n)).sum = 0 := by
  have h := cosetSum units reps heven n
  rw [show (units.map (rep n)).sum = unitSum n from rfl, hn, zero_mul] at h
  exact (smul_eq_zero.1 h).resolve_left (pow_ne_zero _ two_ne_zero)

/-- **The half-step averages are the zero operator up to spin `11/2`**, for the three norms. -/
theorem halfSteps_sum_zero : ∀ n ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    (halfStepsTwo.map (rep n)).sum = 0 ∧ (halfStepsSqrt5.map (rep n)).sum = 0 ∧
      (halfStepsEleven.map (rep n)).sum = 0 := fun n hn =>
  ⟨halfSteps_sum_zero_of even_two (unitSum_zero n hn), halfSteps_sum_zero_of even_sqrt5 (unitSum_zero n hn),
    halfSteps_sum_zero_of even_eleven (unitSum_zero n hn)⟩

theorem halfSteps_sum_twelve_of {reps : List Ico} {t : Zφi}
    (heven : ∀ u ∈ units, ∀ a ∈ reps, Ico.mul u a = Ico.gsmul 2 0 (halfIco (Ico.mul u a)))
    (h : P * hecke reps = ((2 : ℂ) ^ 12 * toC t) • P) : ((cosetList units reps).map (rep 12)).sum = toC t • P := by
  have e := cosetSum units reps heven 12
  rw [show (units.map (rep 12)).sum = unitSum 12 from rfl, unitSum_twelve,
    show (reps.map (rep 12)).sum = hecke reps from rfl, h, mul_smul] at e
  exact smul_right_injective _ (pow_ne_zero 12 two_ne_zero) e

/-- **At spin 6 the half-step average of norm `π` is `t_π · P`**: the Hecke eigenvalue, on all the half-steps. -/
theorem halfSteps_sum_twelve :
    (halfStepsTwo.map (rep 12)).sum = toC tTwo • P ∧ (halfStepsSqrt5.map (rep 12)).sum = toC tSqrt5 • P ∧
      (halfStepsEleven.map (rep 12)).sum = toC tEleven • P :=
  ⟨halfSteps_sum_twelve_of even_two P_hecke_two, halfSteps_sum_twelve_of even_sqrt5 P_hecke_sqrt5,
    halfSteps_sum_twelve_of even_eleven P_hecke_eleven⟩


end YangMills.IcosianOperators
