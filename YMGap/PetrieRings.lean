import Mathlib
import YMGap.H4Fold

/-!
# The eight rings of thirty: a Coxeter element on the roots of `E8Names`, and the fold as its golden eigenspace
(2026-11-20)

## Where it comes from

J. G. Moxness, *The 3D Visualization of E8 using an H4 Folding Matrix* (2014), rh-lean
`literature/papers/E8toH4fold.pdf`, Fig. 1: the Petrie projection of `E₈`, the 240 roots on eight rings of thirty.
`YMGap/H4Fold.lean` has the paper's fold, its twin, the 240 roots and their images in `E8Block.Ico`; its header
leaves the eight rings to the browser. The element used here is found by `scratch_petrie/find.sage` and its literals
are written by `scratch_petrie/gen.sage` (output `scratch_petrie/literals.txt`): on the icosians,
`C x = −a x b` with `a`, `b` the unit icosians `aU / 2`, `bU / 2` of orders 5 and 3 taken from the big shell
(`units600`), with `2 Re a = ϕ = φ − 1` and `2 Re b = −1`; written in the paper's simple-root coordinates
(`E8Names.srm`, `Row.rt`) it is the integer matrix `cox`. The arguments for the order and the characteristic
polynomial are those of rh-lean `Vendor/Nov01/E8Arithmetic.lean`, adapted (`scratch_petrie/pin.diff`).

## What is here

* **The element.** `cox`, an integer matrix in the simple-root coordinates of eq. (7) of the paper.
  `cox_pow_two` … `cox_pow_twentyfour`: its powers, each one product of two known matrices.
  **`cox_pow_fifteen`**: `C¹⁵ = −1`; **`cox_pow_thirty`**: `C³⁰ = 1`; **`orderOf_cox`**: order exactly 30.
  **`cox_cyclotomic`**: `C⁸ + C⁷ − C⁵ − C⁴ − C³ + C + 1 = 0`; **`cox_charpoly`**: `charpoly C = Φ₃₀`.
  **`cox_isometry`**: `C` keeps the Gram matrix `Sᵀ S` of the simple roots (`srmMat`, the doubled simple roots as
  columns).
* **The eight rings.** `act`: `C` on a list of eight integers (`toV_act`: it is `cox *ᵥ`). `rings`: eight lists of
  thirty roots in simple-root coordinates. **`act_roots`**: `C` maps the 240 roots of `H4Fold.rootRows` to roots.
  **`ring_step`**: `C` moves each entry of a ring to the next, cyclically. **`eight_rings`**: eight rings of
  thirty, no root twice, every root of `rootRows` in exactly one ring, every entry a root. **`ring_orbit`**,
  **`ring_period`**: each ring is an orbit of `C`, and every entry has minimal period exactly 30.
  **`root_orbit`**: so every one of the 240 roots has an orbit of exactly 30 points, which is one of the eight rings.
* **The join with the fold.** `foldS n = foldIco (S n)`: the fold of the root with simple-root coordinates `n`
  (`image_eq_foldS`). `aU`, `bU`: two doubled unit icosians of the big shell (`units_ab`), of orders 5 and 3
  (`aU_order`, `bU_order`). **`fold_cox`**: `aU · fold(n) · bU = −4 fold(C n)`, for every `n` of `ℤ⁸`: under the fold,
  `C` is `x ↦ −a x b`. **`fold_cox_six`**: `C⁶` is left multiplication by `a`; **`fold_cox_ten`**: `C¹⁰` is right
  multiplication by `b`. **`fold_gold`**: with `G = C⁶ + C²⁴`, `fold(G n) = Ico.down (fold n)`: `G` is
  multiplication by `a + ā = ϕ`. **`gold_golden`**: `G² + G − 1 = 0`. **`gold_fold_coord`**, **`gold_twin_coord`**:
  on the fold's coordinates (`H4Fold.fold`, rows 1–4) `G` is multiplication by `ϕ`, on the twin's by `−φ`, the two
  roots of `t² + t = 1` (`H4Fold.golden_unit_roots`).
* **The exponents.** **`two_cos_fifth`**: `2 cos(2π/5) = ϕ` and `2 cos(4π/5) = −φ`. **`exponent_split`**: on an
  eigenline `ζᵐ` of `C` (`ζ = e^{2πi/30}`) the eigenvalue of `G` is `ζ⁶ᵐ + ζ⁻⁶ᵐ = 2 cos(2πm/5)`, which is `ϕ` for
  `m ≡ ±1 mod 5` and `−φ` for `m ≡ ±2 mod 5`; `exponent_classes`: the exponents `1, 11, 19, 29` are `±1 mod 5`, the
  exponents `7, 13, 17, 23` are `±2 mod 5`. `foldA`, `foldB`, `foldS_eq`, `foldAB_gold`: the fold's coordinates as
  two integer matrices, and `fold_gold` on them. `coxC`, `zeta_gold`, **`gold_eigen`**: over `ℂ`. **`eigen_split`**: a complex eigenvector of `C` with eigenvalue `ζᵐ`
  is killed by the twin rows when `m ≡ ±1 mod 5` and by the fold rows when `m ≡ ±2 mod 5`: the fold is the sum of
  the eigenlines `m = 1, 11, 19, 29`, the twin of `m = 7, 13, 17, 23`.

## What this settles and what it does not

Settled: the 240 roots of `H4Fold`/`E8Names` are the disjoint union of eight orbits of thirty of one element `C` of
order 30 with characteristic polynomial `Φ₃₀`, and under the paper's fold `C` is the icosian map `x ↦ −a x b`; its
golden part `C⁶ + C²⁴` is the icosian step `Ico.down` of `E8Block`, multiplication by `ϕ` on the fold and by `−φ` on
the twin. So the fold and the twin of eq. (1) are the two eigenspaces of `C⁶ + C⁻⁶`, and the residue of the exponent
mod 5 says on which side an eigenline lies.

Not settled. That `C` is a product of eight simple reflections is not proved (every automorphism of `E₈` is in the
Weyl group and every element with characteristic polynomial `Φ₃₀` is a Coxeter element, but neither is proved here).

The picture of Fig. 1 is not proved. `scratch_petrie/plane.sage` (output `plane.out`, 200-bit floats) finds: the plane
of eq. (3)'s `X`, `Y` (`H4Fold.eq3_X`, `eq3_Y`) is not invariant under this `C` (only under `C³`, which turns the whole
twin space by one angle); there is another element `C'` of the lattice, with characteristic polynomial `Φ₃₀` and
entries `0, ±½` in the row coordinates, that turns that plane by `2π/30`; and the 240 roots have exactly eight
squared radii `(X·v)² + (Y·v)²` there. An exact proof needs identities in `ℚ(cos(π/30))`, a field of degree 8: the
entries of `X`, `Y` and `cos(2π/30)`, `sin(2π/30)` as polynomials in `c = cos(π/30)`, and a polynomial relation of
`c` all of whose roots satisfy them (its minimal polynomial; `T₁₀(c) = ½` has spurious roots, to be excluded by
bounds on `c`). Mathlib has `cos(π/5)` (`Real.cos_pi_div_five`) and nothing for `cos(π/30)`; this is not done here.
-/

set_option autoImplicit false

namespace YangMills.PetrieRings

open Matrix Polynomial
open scoped goldenRatio
open YangMills.E8Block YangMills.E8Names YangMills.H4Fold

/-! ## The element and its powers -/

/-- **The element `C`**, in the simple-root coordinates of the paper's eq. (7) (`E8Names.srm`): on the icosians it is
`x ↦ −a x b` (`fold_cox`). -/
def cox : Matrix (Fin 8) (Fin 8) ℤ := !![1, 0, 0, -1, -1, 0, 1, 0;
     2, -1, 0, -1, -2, 0, 1, 1;
     2, -1, -1, -1, -3, 0, 2, 1;
     2, -1, -1, -2, -4, 0, 3, 1;
     1, 0, -1, -1, -1, 0, 1, 1;
     2, 0, -2, -1, -3, 0, 2, 1;
     3, -1, -2, -2, -5, 1, 3, 1;
     2, -1, -1, -1, -2, 0, 2, 0]

/-- `C²`. -/
def pw2 : Matrix (Fin 8) (Fin 8) ℤ := !![1, 0, 0, 0, -1, 1, 0, -1;
     1, 0, 0, 0, -1, 1, 1, -3;
     1, 0, 0, 0, -2, 2, 1, -4;
     1, 0, 0, 1, -2, 3, 0, -5;
     1, 0, 0, 0, 0, 1, 0, -2;
     1, 0, 1, 0, -1, 2, 0, -4;
     1, 1, 0, 1, -2, 3, 0, -6;
     0, 1, 0, 0, -1, 2, 0, -3]

/-- `C³`. -/
def pw3 : Matrix (Fin 8) (Fin 8) ℤ := !![0, 1, 0, 0, -1, 0, 0, 0;
     -1, 2, 0, 0, -2, 1, -1, 1;
     -2, 3, 0, 1, -2, 1, -2, 1;
     -3, 4, 0, 1, -2, 0, -2, 2;
     -1, 2, 0, 0, 0, 0, -1, 1;
     -2, 3, 0, 1, -1, 0, -2, 2;
     -3, 4, 1, 1, -2, 0, -3, 3;
     -1, 2, 0, 1, -1, 0, -2, 2]

/-- `C⁴`. -/
def pw4 : Matrix (Fin 8) (Fin 8) ℤ := !![1, -1, 1, 0, -1, 0, 0, 0;
     2, -2, 1, 1, -1, -1, 0, 0;
     2, -3, 2, 1, -1, -2, 0, 1;
     3, -5, 3, 1, -1, -2, 0, 1;
     2, -2, 1, 0, 0, -1, 0, 1;
     3, -4, 2, 0, -1, -2, 1, 1;
     4, -6, 3, 1, -1, -3, 1, 1;
     2, -3, 2, 0, 0, -2, 1, 0]

/-- `C⁵`. -/
def pw5 : Matrix (Fin 8) (Fin 8) ℤ := !![0, 0, 0, 0, -1, 0, 1, -1;
     -1, 0, 1, -1, -1, 0, 2, -2;
     -1, -1, 1, -1, -1, 0, 3, -3;
     -2, 0, 0, -1, -1, 0, 4, -4;
     0, 0, 0, -1, 0, 0, 2, -2;
     -1, 0, 0, -1, -1, 1, 3, -4;
     -2, 0, 0, -2, -2, 1, 5, -5;
     -1, 0, 0, -1, -1, 1, 2, -2]

/-- `C⁶`. -/
def pw6 : Matrix (Fin 8) (Fin 8) ℤ := !![0, 0, 0, 0, -2, 1, 0, 0;
     0, 0, -1, 1, -3, 2, -1, 1;
     -1, 1, -2, 1, -4, 3, -1, 1;
     -1, 1, -2, 1, -5, 4, -2, 2;
     0, 1, -1, 0, -2, 2, -1, 1;
     -1, 2, -2, 1, -4, 3, -2, 2;
     -1, 2, -3, 2, -6, 5, -3, 2;
     0, 1, -2, 1, -3, 2, -1, 1]

/-- `C⁷`. -/
def pw7 : Matrix (Fin 8) (Fin 8) ℤ := !![0, 0, 0, 1, -1, 0, 0, -1;
     0, 0, 0, 1, -1, -1, 1, -2;
     0, 0, 0, 2, -1, -1, 0, -2;
     0, 0, 0, 3, 0, -2, 0, -3;
     1, 0, 0, 1, 0, -1, 0, -1;
     1, -1, 1, 2, 0, -2, 0, -2;
     0, 0, 1, 3, 0, -3, 0, -3;
     0, 0, 1, 1, 0, -1, 0, -2]

/-- `C⁸`. -/
def pw8 : Matrix (Fin 8) (Fin 8) ℤ := !![-1, 0, 1, 0, -1, 0, 0, 0;
     -2, 0, 2, 0, -1, 1, -1, 0;
     -3, 0, 3, 0, 0, 0, -1, 0;
     -4, 0, 4, -1, 0, 0, -1, 1;
     -1, 0, 2, -1, 0, 0, 0, 0;
     -3, 0, 3, -1, 0, 0, 0, 0;
     -4, -1, 5, -1, 0, 0, -1, 1;
     -2, 0, 2, 0, 0, 0, -1, 1]

/-- `C¹⁰`. -/
def pw10 : Matrix (Fin 8) (Fin 8) ℤ := !![-1, 0, 0, 0, -1, 0, 1, -1;
     -1, -1, 1, -1, -1, 0, 2, -2;
     -1, -1, 0, -1, -1, 0, 3, -3;
     -2, 0, 0, -2, -1, 0, 4, -4;
     0, 0, 0, -1, -1, 0, 2, -2;
     -1, 0, 0, -1, -1, 0, 3, -4;
     -2, 0, 0, -2, -2, 1, 4, -5;
     -1, 0, 0, -1, -1, 1, 2, -3]

/-- `C¹²`. -/
def pw12 : Matrix (Fin 8) (Fin 8) ℤ := !![-1, 0, 0, 1, 0, -1, 0, 0;
     -1, 0, 0, 1, 0, -2, 0, 1;
     -1, 0, 0, 2, 1, -3, -1, 2;
     -1, 0, 0, 2, 2, -5, 0, 2;
     0, 0, 0, 1, 0, -2, 0, 1;
     0, -1, 0, 2, 1, -4, 0, 2;
     -1, -1, 1, 2, 2, -6, 0, 3;
     0, -1, 1, 1, 1, -3, 0, 1]

/-- `C²⁴`. -/
def pw24 : Matrix (Fin 8) (Fin 8) ℤ := !![0, 1, 0, -1, 1, 0, 0, 0;
     0, 1, 1, -2, 1, 1, 0, -1;
     0, 2, 1, -2, 1, 1, 0, -2;
     -1, 3, 2, -3, 1, 1, 0, -2;
     -1, 1, 1, -1, 1, 0, 0, -1;
     -1, 2, 2, -2, 2, 0, 0, -2;
     -1, 3, 3, -3, 2, 1, -1, -2;
     -1, 2, 1, -1, 1, 1, -1, -1]

/-- `G = C⁶ + C²⁴` (`gold_eq`). -/
def gold : Matrix (Fin 8) (Fin 8) ℤ := !![0, 1, 0, -1, -1, 1, 0, 0;
     0, 1, 0, -1, -2, 3, -1, 0;
     -1, 3, -1, -1, -3, 4, -1, -1;
     -2, 4, 0, -2, -4, 5, -2, 0;
     -1, 2, 0, -1, -1, 2, -1, 0;
     -2, 4, 0, -1, -2, 3, -2, 0;
     -2, 5, 0, -1, -4, 6, -4, 0;
     -1, 3, -1, 0, -2, 3, -2, 0]

/-- `C² = pw2`. -/
theorem cox_pow_two : cox ^ 2 = pw2 := by rw [pow_two]; decide +kernel

/-- `C³ = pw3`. -/
theorem cox_pow_three : cox ^ 3 = pw3 := by rw [pow_succ, cox_pow_two]; decide +kernel

/-- `C⁴ = pw4`. -/
theorem cox_pow_four : cox ^ 4 = pw4 := by rw [pow_succ, cox_pow_three]; decide +kernel

/-- `C⁵ = pw5`. -/
theorem cox_pow_five : cox ^ 5 = pw5 := by rw [pow_succ, cox_pow_four]; decide +kernel

/-- `C⁶ = pw6`. -/
theorem cox_pow_six : cox ^ 6 = pw6 := by rw [pow_succ, cox_pow_five]; decide +kernel

/-- `C⁷ = pw7`. -/
theorem cox_pow_seven : cox ^ 7 = pw7 := by rw [pow_succ, cox_pow_six]; decide +kernel

/-- `C⁸ = pw8`. -/
theorem cox_pow_eight : cox ^ 8 = pw8 := by rw [pow_succ, cox_pow_seven]; decide +kernel

/-- `C¹⁰ = pw10`. -/
theorem cox_pow_ten : cox ^ 10 = pw10 := by
  rw [show cox ^ 10 = cox ^ 8 * cox ^ 2 by rw [← pow_add], cox_pow_eight, cox_pow_two]; decide +kernel

/-- `C¹² = pw12`. -/
theorem cox_pow_twelve : cox ^ 12 = pw12 := by
  rw [show cox ^ 12 = cox ^ 10 * cox ^ 2 by rw [← pow_add], cox_pow_ten, cox_pow_two]; decide +kernel

/-- **`C¹⁵ = −1`.** -/
theorem cox_pow_fifteen : cox ^ 15 = -1 := by
  rw [show cox ^ 15 = cox ^ 12 * cox ^ 3 by rw [← pow_add], cox_pow_twelve, cox_pow_three]; decide +kernel

/-- `C²⁴ = pw24`. -/
theorem cox_pow_twentyfour : cox ^ 24 = pw24 := by
  rw [show cox ^ 24 = cox ^ 12 * cox ^ 12 by rw [← pow_add], cox_pow_twelve]; decide +kernel

/-- **`C³⁰ = 1`.** -/
theorem cox_pow_thirty : cox ^ 30 = 1 := by
  rw [show cox ^ 30 = (cox ^ 15) ^ 2 by rw [← pow_mul], cox_pow_fifteen, neg_one_sq]

/-- **`C` has order exactly 30**: `C³⁰ = 1`, and `C¹⁵`, `C¹⁰`, `C⁶` are not `1`. -/
theorem orderOf_cox : orderOf cox = 30 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num) cox_pow_thirty ?_
  intro p hp hdvd
  have h30 : (30 : ℕ) = 2 * 3 * 5 := by norm_num
  have : p = 2 ∨ p = 3 ∨ p = 5 := by
    have hp' : p ∣ 2 * 3 * 5 := h30 ▸ hdvd
    rcases (Nat.Prime.dvd_mul hp).1 hp' with h | h
    · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
      · left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h
      · right; left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h
    · right; right; exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h
  rcases this with rfl | rfl | rfl
  · show cox ^ 15 ≠ 1; rw [cox_pow_fifteen]; decide +kernel
  · show cox ^ 10 ≠ 1; rw [cox_pow_ten]; decide +kernel
  · show cox ^ 6 ≠ 1; rw [cox_pow_six]; decide +kernel

/-- **The 30th cyclotomic polynomial kills `C`**: `C⁸ + C⁷ − C⁵ − C⁴ − C³ + C + 1 = 0`. -/
theorem cox_cyclotomic : cox ^ 8 + cox ^ 7 - cox ^ 5 - cox ^ 4 - cox ^ 3 + cox + 1 = 0 := by
  rw [cox_pow_eight, cox_pow_seven, cox_pow_five, cox_pow_four, cox_pow_three]; decide +kernel

/-- `Φ₃₀ = X⁸ + X⁷ − X⁵ − X⁴ − X³ + X + 1` (rh-lean `cyclotomic_thirty_vendored`). -/
theorem cyclotomic_thirty : cyclotomic 30 ℤ = X ^ 8 + X ^ 7 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1 := by
  have h := Polynomial.cyclotomic_expand_eq_cyclotomic_mul (p := 5) (n := 6) (by norm_num) (by norm_num) ℤ
  rw [Polynomial.cyclotomic_six] at h
  have h30 : cyclotomic (6 * 5) ℤ = cyclotomic 30 ℤ := rfl
  rw [h30] at h
  have hne : (X ^ 2 - X + 1 : ℤ[X]) ≠ 0 := by
    rw [← Polynomial.cyclotomic_six ℤ]; exact (cyclotomic.monic 6 ℤ).ne_zero
  apply mul_right_cancel₀ hne
  rw [← h]
  simp only [map_add, map_sub, map_pow, expand_X, map_one]
  ring

/-- **The characteristic polynomial of `C` is `Φ₃₀`** (the argument of rh-lean `coxE8_charpoly_vendored`): `Φ₃₀` is
irreducible over `ℚ` and kills `C`, so it is the minimal polynomial, which divides the characteristic polynomial; both
are monic of degree 8. -/
theorem cox_charpoly : cox.charpoly = cyclotomic 30 ℤ := by
  have hΦ : aeval (cox.map (Int.castRingHom ℚ)) (cyclotomic 30 ℚ) = 0 := by
    have h : cyclotomic 30 ℚ = (X ^ 8 + X ^ 7 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1 : ℚ[X]) := by
      have := congrArg (Polynomial.map (Int.castRingHom ℚ)) cyclotomic_thirty
      simpa [Polynomial.map_cyclotomic] using this
    rw [h]
    have hm := congrArg (Int.castRingHom ℚ).mapMatrix cox_cyclotomic
    simp only [map_add, map_sub, map_pow, map_one, map_zero, RingHom.mapMatrix_apply] at hm
    simp only [map_add, map_sub, map_pow, aeval_X, map_one]
    exact hm
  have hirr := cyclotomic.irreducible_rat (n := 30) (by norm_num)
  have hmin : cyclotomic 30 ℚ = minpoly ℚ (cox.map (Int.castRingHom ℚ)) :=
    minpoly.eq_of_irreducible_of_monic hirr hΦ (cyclotomic.monic 30 ℚ)
  have hdvd : cyclotomic 30 ℚ ∣ (cox.map (Int.castRingHom ℚ)).charpoly := by
    rw [hmin]; exact Matrix.minpoly_dvd_charpoly _
  have hdeg : (cox.map (Int.castRingHom ℚ)).charpoly.natDegree ≤ (cyclotomic 30 ℚ).natDegree := by
    rw [Matrix.charpoly_natDegree_eq_dim, Polynomial.natDegree_cyclotomic, Fintype.card_fin]
    have : Nat.totient 30 = 8 := by decide +kernel
    omega
  have heq := Polynomial.eq_of_monic_of_dvd_of_natDegree_le (cyclotomic.monic 30 ℚ)
    (Matrix.charpoly_monic _) hdvd hdeg
  rw [Matrix.charpoly_map] at heq
  apply Polynomial.map_injective (Int.castRingHom ℚ) (RingHom.injective_int _)
  rw [heq, Polynomial.map_cyclotomic]

/-- The doubled simple roots of eq. (7) (`E8Names.srm`) as the columns of a matrix: `S n` is the doubled vector of
the root with simple-root coordinates `n` (`srm_rt`). -/
def srmMat : Matrix (Fin 8) (Fin 8) ℤ := !![2, 0, 0, 0, -1, 0, 0, 0;
     -2, 2, 0, 0, -1, 0, 0, 0;
     0, -2, 2, 0, -1, 0, 0, 0;
     0, 0, -2, 2, -1, 0, 0, 0;
     0, 0, 0, -2, -1, 0, 2, 0;
     0, 0, 0, 0, -1, 2, -2, 2;
     0, 0, 0, 0, -1, 2, 0, -2;
     0, 0, 0, 0, -1, 0, 0, 0]

/-- The columns of `srmMat` are the simple roots of `E8Names.srm`. -/
theorem srmMat_cols : ∀ j : Fin 8, (fun i => srmMat i j) = toV (srm.getD j []) := by decide +kernel

/-- **`C` is an isometry of `E₈`**: it keeps the Gram matrix `Sᵀ S` of the doubled simple roots. -/
theorem cox_isometry : coxᵀ * (srmMatᵀ * srmMat) * cox = srmMatᵀ * srmMat := by decide +kernel

/-! ## The eight rings -/

/-- `C` on a list of eight integers (simple-root coordinates). -/
def act (v : List ℤ) : List ℤ := List.ofFn (cox *ᵥ toV v)

/-- `act` is `cox *ᵥ`. -/
theorem toV_act (v : List ℤ) : toV (act v) = cox *ᵥ toV v := by
  funext i
  simp [toV, act, List.getD_eq_getElem?_getD]
  fin_cases i <;> rfl

/-- The 240 roots, in simple-root coordinates, in eight rings: each ring lists `x, C x, C² x, …, C²⁹ x`. -/
def rings : List (List (List ℤ)) := [
  [[0, 0, 0, 0, 1, 0, 0, 0], [-1, -2, -3, -4, -1, -3, -5, -2], [-1, -1, -2, -2, 0, -1, -2, -1], [-1, -2, -2, -2, 0, -1, -2, -1], [-1, -1, -1, -1, 0, -1, -1, 0], [-1, -1, -1, -1, 0, -1, -2, -1], [-2, -3, -4, -5, -2, -4, -6, -3], [-1, -1, -1, 0, 0, 0, 0, 0], [-1, -1, 0, 0, 0, 0, 0, 0], [-1, -1, -1, -1, -1, -2, -2, -1], [-1, -1, -1, -1, -1, -1, -2, -1], [-1, -1, -1, -1, -1, -1, -1, -1], [0, 0, 1, 2, 0, 1, 2, 1], [0, 1, 2, 2, 0, 1, 2, 1], [0, 0, 0, 0, -1, -1, -1, -1], [0, 0, 0, 0, -1, 0, 0, 0], [1, 2, 3, 4, 1, 3, 5, 2], [1, 1, 2, 2, 0, 1, 2, 1], [1, 2, 2, 2, 0, 1, 2, 1], [1, 1, 1, 1, 0, 1, 1, 0], [1, 1, 1, 1, 0, 1, 2, 1], [2, 3, 4, 5, 2, 4, 6, 3], [1, 1, 1, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 2, 2, 1], [1, 1, 1, 1, 1, 1, 2, 1], [1, 1, 1, 1, 1, 1, 1, 1], [0, 0, -1, -2, 0, -1, -2, -1], [0, -1, -2, -2, 0, -1, -2, -1], [0, 0, 0, 0, 1, 1, 1, 1]],
  [[1, 2, 2, 2, 1, 1, 2, 1], [0, -1, -2, -3, -1, -2, -4, -2], [0, 0, -1, -1, 0, 0, 0, 0], [1, 1, 2, 3, 2, 3, 4, 2], [0, 0, 0, -1, 0, -1, -1, 0], [0, 0, -1, -1, 0, -1, -2, -1], [-1, -2, -3, -4, -1, -2, -4, -2], [0, 0, 0, 1, 1, 1, 2, 1], [0, 0, 1, 1, 1, 1, 1, 1], [-1, -1, -2, -3, -1, -3, -4, -2], [-1, -2, -3, -3, -1, -2, -4, -2], [-1, -1, -1, -1, 0, 0, 0, 0], [0, 0, 1, 2, 1, 1, 2, 1], [-1, -1, -1, -2, -1, -2, -3, -1], [-1, -1, -2, -2, -1, -2, -3, -2], [-1, -2, -2, -2, -1, -1, -2, -1], [0, 1, 2, 3, 1, 2, 4, 2], [0, 0, 1, 1, 0, 0, 0, 0], [-1, -1, -2, -3, -2, -3, -4, -2], [0, 0, 0, 1, 0, 1, 1, 0], [0, 0, 1, 1, 0, 1, 2, 1], [1, 2, 3, 4, 1, 2, 4, 2], [0, 0, 0, -1, -1, -1, -2, -1], [0, 0, -1, -1, -1, -1, -1, -1], [1, 1, 2, 3, 1, 3, 4, 2], [1, 2, 3, 3, 1, 2, 4, 2], [1, 1, 1, 1, 0, 0, 0, 0], [0, 0, -1, -2, -1, -1, -2, -1], [1, 1, 1, 2, 1, 2, 3, 1], [1, 1, 2, 2, 1, 2, 3, 2]],
  [[1, 1, 2, 2, 1, 1, 2, 1], [0, 0, -1, -2, -1, -2, -3, -1], [0, 0, -1, -1, 0, 0, -1, -1], [0, -1, -1, -1, 0, 0, 0, 0], [1, 2, 3, 4, 2, 3, 5, 3], [0, 0, 0, -1, 0, -1, -2, -1], [-1, -2, -4, -5, -2, -4, -6, -3], [0, 0, 0, 1, 1, 2, 2, 1], [0, 0, 1, 1, 1, 1, 2, 1], [0, 0, 0, 0, 0, -1, -1, 0], [-1, -1, -2, -3, -1, -2, -4, -2], [-1, -2, -3, -3, -1, -2, -3, -2], [0, 0, 1, 2, 1, 2, 3, 2], [0, 1, 2, 2, 1, 1, 2, 1], [-1, -2, -3, -4, -2, -4, -6, -3], [-1, -1, -2, -2, -1, -1, -2, -1], [0, 0, 1, 2, 1, 2, 3, 1], [0, 0, 1, 1, 0, 0, 1, 1], [0, 1, 1, 1, 0, 0, 0, 0], [-1, -2, -3, -4, -2, -3, -5, -3], [0, 0, 0, 1, 0, 1, 2, 1], [1, 2, 4, 5, 2, 4, 6, 3], [0, 0, 0, -1, -1, -2, -2, -1], [0, 0, -1, -1, -1, -1, -2, -1], [0, 0, 0, 0, 0, 1, 1, 0], [1, 1, 2, 3, 1, 2, 4, 2], [1, 2, 3, 3, 1, 2, 3, 2], [0, 0, -1, -2, -1, -2, -3, -2], [0, -1, -2, -2, -1, -1, -2, -1], [1, 2, 3, 4, 2, 4, 6, 3]],
  [[1, 1, 1, 2, 1, 1, 2, 1], [0, 0, 0, -1, 0, 0, -1, 0], [0, 0, -1, -1, 0, -1, -1, -1], [0, -1, -1, -1, 0, 0, -1, 0], [0, 1, 1, 1, 1, 1, 2, 1], [0, -1, -1, -1, 0, -1, -2, -1], [-1, -1, -2, -3, -1, -2, -3, -1], [0, 0, 0, 1, 1, 1, 1, 0], [-1, -2, -2, -3, -1, -2, -3, -1], [0, 1, 1, 2, 1, 1, 2, 1], [-1, -2, -2, -3, -1, -2, -4, -2], [-1, -1, -2, -2, -1, -2, -2, -1], [0, 0, 1, 2, 1, 2, 2, 1], [-1, -1, -1, -2, -1, -2, -2, -1], [0, 0, 0, 1, 0, 0, 0, 0], [-1, -1, -1, -2, -1, -1, -2, -1], [0, 0, 0, 1, 0, 0, 1, 0], [0, 0, 1, 1, 0, 1, 1, 1], [0, 1, 1, 1, 0, 0, 1, 0], [0, -1, -1, -1, -1, -1, -2, -1], [0, 1, 1, 1, 0, 1, 2, 1], [1, 1, 2, 3, 1, 2, 3, 1], [0, 0, 0, -1, -1, -1, -1, 0], [1, 2, 2, 3, 1, 2, 3, 1], [0, -1, -1, -2, -1, -1, -2, -1], [1, 2, 2, 3, 1, 2, 4, 2], [1, 1, 2, 2, 1, 2, 2, 1], [0, 0, -1, -2, -1, -2, -2, -1], [1, 1, 1, 2, 1, 2, 2, 1], [0, 0, 0, -1, 0, 0, 0, 0]],
  [[1, 1, 1, 1, 1, 1, 1, 0], [0, -1, -2, -3, -1, -2, -3, -1], [1, 2, 2, 3, 2, 3, 4, 2], [0, -1, -1, -2, 0, -1, -2, -1], [0, 0, -1, -1, 0, -1, -1, 0], [0, 0, 0, 0, 1, 1, 0, 0], [-1, -2, -3, -4, -1, -3, -4, -2], [0, 0, 0, 1, 1, 1, 1, 1], [-1, -1, -1, -2, 0, -1, -2, -1], [-1, -2, -3, -3, -1, -3, -4, -2], [-1, -1, -1, -1, 0, 0, -1, 0], [-1, -1, -1, -1, 0, -1, -1, -1], [-1, -2, -2, -2, -1, -2, -3, -1], [-1, 0, 0, 0, 0, 0, 0, 0], [-1, -2, -2, -2, -1, -2, -3, -2], [-1, -1, -1, -1, -1, -1, -1, 0], [0, 1, 2, 3, 1, 2, 3, 1], [-1, -2, -2, -3, -2, -3, -4, -2], [0, 1, 1, 2, 0, 1, 2, 1], [0, 0, 1, 1, 0, 1, 1, 0], [0, 0, 0, 0, -1, -1, 0, 0], [1, 2, 3, 4, 1, 3, 4, 2], [0, 0, 0, -1, -1, -1, -1, -1], [1, 1, 1, 2, 0, 1, 2, 1], [1, 2, 3, 3, 1, 3, 4, 2], [1, 1, 1, 1, 0, 0, 1, 0], [1, 1, 1, 1, 0, 1, 1, 1], [1, 2, 2, 2, 1, 2, 3, 1], [1, 0, 0, 0, 0, 0, 0, 0], [1, 2, 2, 2, 1, 2, 3, 2]],
  [[0, -1, -2, -3, -1, -3, -4, -2], [0, 0, -1, -1, 0, 0, -1, 0], [0, 0, 0, 0, 1, 1, 1, 0], [0, -1, -1, -1, 0, -1, -1, 0], [0, 1, 1, 1, 1, 1, 1, 1], [-1, -2, -3, -4, -1, -3, -5, -3], [-1, -2, -3, -3, -1, -2, -3, -1], [0, 1, 2, 3, 2, 3, 4, 2], [-1, -2, -2, -3, -1, -3, -4, -2], [-1, -1, -2, -2, -1, -2, -3, -1], [-1, -1, -1, -1, 0, 0, -1, -1], [-1, -2, -2, -2, -1, -2, -2, -1], [0, 1, 2, 3, 1, 2, 3, 2], [-1, -1, -1, -2, -1, -2, -3, -2], [-1, -2, -3, -3, -2, -3, -4, -2], [0, 1, 2, 3, 1, 3, 4, 2], [0, 0, 1, 1, 0, 0, 1, 0], [0, 0, 0, 0, -1, -1, -1, 0], [0, 1, 1, 1, 0, 1, 1, 0], [0, -1, -1, -1, -1, -1, -1, -1], [1, 2, 3, 4, 1, 3, 5, 3], [1, 2, 3, 3, 1, 2, 3, 1], [0, -1, -2, -3, -2, -3, -4, -2], [1, 2, 2, 3, 1, 3, 4, 2], [1, 1, 2, 2, 1, 2, 3, 1], [1, 1, 1, 1, 0, 0, 1, 1], [1, 2, 2, 2, 1, 2, 2, 1], [0, -1, -2, -3, -1, -2, -3, -2], [1, 1, 1, 2, 1, 2, 3, 2], [1, 2, 3, 3, 2, 3, 4, 2]],
  [[0, 1, 1, 1, 1, 1, 1, 0], [-1, -3, -4, -5, -2, -4, -6, -3], [0, 1, 1, 2, 1, 2, 3, 2], [0, 0, 1, 1, 1, 1, 1, 0], [-1, -2, -3, -4, -2, -4, -5, -2], [0, 1, 1, 2, 1, 2, 2, 1], [-1, -2, -2, -3, -1, -2, -3, -2], [0, 0, 0, 1, 0, 0, 1, 1], [0, 1, 2, 2, 1, 2, 2, 1], [-1, -2, -3, -4, -2, -4, -5, -3], [0, 0, 0, 1, 0, 1, 1, 1], [0, 1, 2, 2, 1, 2, 3, 1], [0, -1, -1, -1, -1, -2, -2, -1], [0, 1, 1, 1, 0, 1, 1, 1], [0, 0, 0, 0, 0, 0, 0, -1], [0, -1, -1, -1, -1, -1, -1, 0], [1, 3, 4, 5, 2, 4, 6, 3], [0, -1, -1, -2, -1, -2, -3, -2], [0, 0, -1, -1, -1, -1, -1, 0], [1, 2, 3, 4, 2, 4, 5, 2], [0, -1, -1, -2, -1, -2, -2, -1], [1, 2, 2, 3, 1, 2, 3, 2], [0, 0, 0, -1, 0, 0, -1, -1], [0, -1, -2, -2, -1, -2, -2, -1], [1, 2, 3, 4, 2, 4, 5, 3], [0, 0, 0, -1, 0, -1, -1, -1], [0, -1, -2, -2, -1, -2, -3, -1], [0, 1, 1, 1, 1, 2, 2, 1], [0, -1, -1, -1, 0, -1, -1, -1], [0, 0, 0, 0, 0, 0, 0, 1]],
  [[0, -1, -1, -1, 0, 0, -1, -1], [0, 0, 0, 0, 0, 0, 1, 1], [1, 2, 3, 4, 2, 3, 4, 2], [-1, -2, -3, -5, -2, -4, -6, -3], [0, 0, -1, 0, 0, 0, 0, 0], [0, 0, 1, 1, 1, 2, 2, 1], [0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 0, 0, -1, 0], [-1, -1, -2, -3, -1, -2, -3, -2], [0, -1, -1, 0, 0, 0, 0, 0], [0, 1, 2, 2, 1, 2, 3, 2], [0, 0, 0, 0, 0, -1, -1, -1], [-1, -2, -3, -4, -2, -3, -5, -2], [0, 1, 1, 2, 1, 2, 3, 1], [0, -1, 0, 0, 0, 0, 0, 0], [0, 1, 1, 1, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, -1, -1], [-1, -2, -3, -4, -2, -3, -4, -2], [1, 2, 3, 5, 2, 4, 6, 3], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, -1, -1, -1, -2, -2, -1], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [1, 1, 2, 3, 1, 2, 3, 2], [0, 1, 1, 0, 0, 0, 0, 0], [0, -1, -2, -2, -1, -2, -3, -2], [0, 0, 0, 0, 0, 1, 1, 1], [1, 2, 3, 4, 2, 3, 5, 2], [0, -1, -1, -2, -1, -2, -3, -1], [0, 1, 0, 0, 0, 0, 0, 0]]]

/-- **The simple-root coordinates of the rows are those of `srm`**: for each of the 240 roots, `v = S · rt`. -/
theorem srm_rt : ∀ r ∈ rootRows, toV r.v = srmMat *ᵥ toV r.rt := by decide +kernel

/-- **`C` maps the 240 roots to roots.** -/
theorem act_roots : ∀ r ∈ rootRows, act r.rt ∈ rootRows.map Row.rt := by decide +kernel

/-- **`C` moves each entry of a ring to the next**, the last to the first. -/
theorem ring_step : ∀ R ∈ rings, ∀ k < 30, act (R.getD k []) = R.getD ((k + 1) % 30) [] := by decide +kernel

/-- Eight rings of thirty, with no entry twice. -/
theorem rings_shape : rings.length = 8 ∧ (∀ R ∈ rings, R.length = 30) ∧ rings.flatten.Nodup := by decide +kernel

/-- Every entry of a ring is one of the 240 roots, -/
theorem rings_roots : ∀ R ∈ rings, ∀ x ∈ R, x ∈ rootRows.map Row.rt := by decide +kernel

/-- and every one of the 240 roots is in exactly one ring. -/
theorem roots_rings :
    ∀ r ∈ rootRows, ((List.range 8).filter fun i => (rings.getD i []).contains r.rt).length = 1 := by
  decide +kernel

/-- **The eight rings**: eight lists of thirty, no root twice, every root of `rootRows` in exactly one ring, every
entry a root. -/
theorem eight_rings :
    rings.length = 8 ∧ (∀ R ∈ rings, R.length = 30) ∧ rings.flatten.Nodup ∧
      (∀ r ∈ rootRows, ((List.range 8).filter fun i => (rings.getD i []).contains r.rt).length = 1) ∧
      ∀ R ∈ rings, ∀ x ∈ R, x ∈ rootRows.map Row.rt :=
  ⟨rings_shape.1, rings_shape.2.1, rings_shape.2.2, roots_rings, rings_roots⟩

/-- `n` steps of `C` along a ring. -/
theorem ring_iterate {R : List (List ℤ)} (hR : R ∈ rings) {k : ℕ} (hk : k < 30) (n : ℕ) :
    act^[n] (R.getD k []) = R.getD ((k + n) % 30) [] := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt hk]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ring_step R hR ((k + n) % 30) (Nat.mod_lt _ (by norm_num))]
    congr 1
    omega

/-- A ring has no entry twice. -/
theorem ring_nodup {R : List (List ℤ)} (hR : R ∈ rings) : R.Nodup :=
  (List.nodup_flatten.1 rings_shape.2.2).1 R hR

/-- **Each ring is an orbit of `C`.** -/
theorem ring_orbit {R : List (List ℤ)} (hR : R ∈ rings) {k : ℕ} (hk : k < 30) (y : List ℤ) :
    (∃ n, act^[n] (R.getD k []) = y) ↔ y ∈ R := by
  have hl : R.length = 30 := rings_shape.2.1 R hR
  constructor
  · rintro ⟨n, rfl⟩
    rw [ring_iterate hR hk, List.getD_eq_getElem _ _ (by rw [hl]; exact Nat.mod_lt _ (by norm_num))]
    exact List.getElem_mem _
  · intro hy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    refine ⟨j + 30 - k, ?_⟩
    rw [ring_iterate hR hk, List.getD_eq_getElem _ _ (by rw [hl]; exact Nat.mod_lt _ (by norm_num))]
    congr 1
    omega

/-- **Every entry of a ring has minimal period exactly 30 under `C`.** -/
theorem ring_period {R : List (List ℤ)} (hR : R ∈ rings) {k : ℕ} (hk : k < 30) :
    Function.minimalPeriod act (R.getD k []) = 30 := by
  have hl : R.length = 30 := rings_shape.2.1 R hR
  have hper : Function.IsPeriodicPt act 30 (R.getD k []) := by
    show act^[30] _ = _
    rw [ring_iterate hR hk]
    congr 1
    omega
  obtain ⟨d, hd⟩ : ∃ d, Function.minimalPeriod act (R.getD k []) = d := ⟨_, rfl⟩
  have hpos := hper.minimalPeriod_pos (by norm_num)
  have hle : Function.minimalPeriod act (R.getD k []) ≤ 30 := Nat.le_of_dvd (by norm_num) hper.minimalPeriod_dvd
  have hfix := Function.iterate_minimalPeriod (f := act) (x := R.getD k [])
  rw [hd] at hpos hle hfix ⊢
  rw [ring_iterate hR hk, List.getD_eq_getElem _ _ (by rw [hl]; exact Nat.mod_lt _ (by norm_num)),
    List.getD_eq_getElem _ _ (by rw [hl]; exact hk)] at hfix
  have he := ((ring_nodup hR).getElem_inj_iff).1 hfix
  omega

/-- **Every one of the 240 roots has an orbit of exactly thirty points under `C`, and that orbit is one of the eight
rings.** -/
theorem root_orbit : ∀ r ∈ rootRows, ∃ R ∈ rings, (∀ y, (∃ n, act^[n] r.rt = y) ↔ y ∈ R) ∧
    Function.minimalPeriod act r.rt = 30 := by
  intro r hr
  have h1 := roots_rings r hr
  obtain ⟨i, hi⟩ : ∃ i, i ∈ (List.range 8).filter fun i => (rings.getD i []).contains r.rt :=
    List.exists_mem_of_length_pos (by omega)
  rw [List.mem_filter, List.mem_range] at hi
  have hmem : r.rt ∈ rings.getD i [] := by simpa using hi.2
  have hR : rings.getD i [] ∈ rings :=
    List.getD_eq_getElem _ _ (by rw [rings_shape.1]; exact hi.1) ▸ List.getElem_mem _
  obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hmem
  have hl : (rings.getD i []).length = 30 := rings_shape.2.1 _ hR
  have hx : r.rt = (rings.getD i []).getD k [] := by
    rw [List.getD_eq_getElem _ _ hk, hkx]
  refine ⟨_, hR, fun y => ?_, ?_⟩
  · rw [hx]; exact ring_orbit hR (hl ▸ hk) y
  · rw [hx]; exact ring_period hR (hl ▸ hk)

/-! ## The join with the fold -/

/-- The fold of the root with simple-root coordinates `n`: `foldIco (S n)`. -/
def foldS (n : Fin 8 → ℤ) : Ico := foldIco (srmMat *ᵥ n)

/-- On the 240 roots, `H4Fold.image` is `foldS` of the simple-root coordinates. -/
theorem image_eq_foldS : ∀ r ∈ rootRows, image r = foldS (toV r.rt) := by
  intro r hr
  rw [image, foldS, srm_rt r hr]

/-- `a`, doubled: a unit icosian of order 5 with `2 Re a = −1 + φ = ϕ`. -/
def aU : Ico := ⟨-1, 0, 0, -1, 1, -1, 0, 0⟩

/-- `b`, doubled: a unit icosian of order 3 with `2 Re b = −1`. -/
def bU : Ico := ⟨-1, -1, -1, -1, 0, 0, 0, 0⟩

/-- **`aU` and `bU` are on the big shell, halved** (`H4Fold.units600`, the 120 doubled unit icosians). -/
theorem units_ab : icoList aU ∈ units600.map icoList ∧ icoList bU ∈ units600.map icoList := by decide +kernel

/-- Twice the unit `1`. -/
def two : Ico := ⟨2, 0, 0, 0, 0, 0, 0, 0⟩

/-- **`a` has order 5**: `aU⁵ = 2⁵` and `aU ≠ 2`; as 5 is prime, `a = aU / 2` has order exactly 5. -/
theorem aU_order : icoList ((Ico.mul aU)^[4] aU) = [32, 0, 0, 0, 0, 0, 0, 0] ∧ icoList aU ≠ icoList two := by
  decide +kernel

/-- **`b` has order 3**: `bU³ = 2³` and `bU ≠ 2`. -/
theorem bU_order : icoList ((Ico.mul bU)^[2] bU) = [8, 0, 0, 0, 0, 0, 0, 0] ∧ icoList bU ≠ icoList two := by
  decide +kernel

/-- **Under the fold, `C` is `x ↦ −a x b`**: `aU · fold(n) · bU = −4 fold(C n)` for every `n` of `ℤ⁸`. -/
theorem fold_cox (n : Fin 8 → ℤ) : Ico.mul (Ico.mul aU (foldS n)) bU = Ico.gsmul (-4) 0 (foldS (cox *ᵥ n)) := by
  ext <;> simp [Ico.mul, Ico.gsmul, gA, gB, foldS, foldIco, aU, bU, cox, srmMat, mulVec, dotProduct,
    Fin.sum_univ_eight] <;> ring

/-- **`C⁶` is left multiplication by `a`**: `aU · fold(n) = 2 fold(C⁶ n)`. -/
theorem fold_cox_six (n : Fin 8 → ℤ) : Ico.mul aU (foldS n) = Ico.gsmul 2 0 (foldS ((cox ^ 6) *ᵥ n)) := by
  rw [cox_pow_six]
  ext <;> simp [Ico.mul, Ico.gsmul, gA, gB, foldS, foldIco, aU, pw6, srmMat, mulVec, dotProduct,
    Fin.sum_univ_eight] <;> ring

/-- **`C¹⁰` is right multiplication by `b`**: `fold(n) · bU = 2 fold(C¹⁰ n)`. -/
theorem fold_cox_ten (n : Fin 8 → ℤ) : Ico.mul (foldS n) bU = Ico.gsmul 2 0 (foldS ((cox ^ 10) *ᵥ n)) := by
  rw [cox_pow_ten]
  ext <;> simp [Ico.mul, Ico.gsmul, gA, gB, foldS, foldIco, bU, pw10, srmMat, mulVec, dotProduct,
    Fin.sum_univ_eight] <;> ring

/-- `G = C⁶ + C²⁴`. -/
theorem gold_eq : gold = cox ^ 6 + cox ^ 24 := by
  rw [cox_pow_six, cox_pow_twentyfour]; decide +kernel

/-- **`G² + G − 1 = 0`.** -/
theorem gold_golden : gold * gold + gold - 1 = 0 := by decide +kernel

/-- **`G = C⁶ + C²⁴` is the icosian step `Ico.down` under the fold**: multiplication by `a + ā = ϕ`. -/
theorem fold_gold (n : Fin 8 → ℤ) : foldS ((cox ^ 6 + cox ^ 24) *ᵥ n) = Ico.down (foldS n) := by
  rw [← gold_eq]
  ext <;> simp [Ico.down, foldS, foldIco, gold, srmMat, mulVec, dotProduct, Fin.sum_univ_eight] <;> ring

/-- **On the fold's coordinates `G` is multiplication by `ϕ`** (rows 1–4 of `H4Fold.fold`), -/
theorem gold_fold_coord (n : Fin 8 → ℤ) (i : Fin 4) :
    (fold *ᵥ fun j => ((srmMat *ᵥ ((cox ^ 6 + cox ^ 24) *ᵥ n)) j : ℝ)) (Fin.castAdd 4 i) =
      ϕ * (fold *ᵥ fun j => ((srmMat *ᵥ n) j : ℝ)) (Fin.castAdd 4 i) := by
  rw [fold_top, fold_top]
  exact (congrArg (fun x => icoCoord x i) (fold_gold n)).trans (icoCoord_down _ i)

/-- **and on the twin's by `−φ`**: the fold and the twin are the two eigenspaces of `G`, for the two roots of
`t² + t = 1`. -/
theorem gold_twin_coord (n : Fin 8 → ℤ) (i : Fin 4) :
    (twin *ᵥ fun j => ((srmMat *ᵥ ((cox ^ 6 + cox ^ 24) *ᵥ n)) j : ℝ)) i =
      -φ * (twin *ᵥ fun j => ((srmMat *ᵥ n) j : ℝ)) i := by
  rw [twin_coord, twin_coord]
  have h := (congrArg (fun x => icoConj x i) (fold_gold (n := n))).trans (icoConj_down _ i)
  simpa [icoConj, foldS] using h

/-! ## The exponents: which eigenlines of `C` are the fold and which the twin -/

/-- The rational parts of the fold's coordinates, as an integer matrix: `(foldS n).aᵢ = (foldA n)ᵢ`. -/
def foldA : Matrix (Fin 4) (Fin 8) ℤ := !![0, 0, 0, -4, -2, 0, 4, 0;
     2, -4, 2, 0, -2, 4, -2, 0;
     -2, 2, 2, -2, -2, 2, -2, 2;
     0, 2, -4, 2, -2, 2, 0, -2]

/-- The `φ` parts: `(foldS n).bᵢ = (foldB n)ᵢ`. So the fold's real coordinate `i` (`H4Fold.fold_top`) is
`(foldA n)ᵢ + (foldB n)ᵢ φ` and the twin's (`H4Fold.twin_coord`) is `(foldA n)ᵢ + (foldB n)ᵢ ψ`. -/
def foldB : Matrix (Fin 4) (Fin 8) ℤ := !![2, 0, 0, 2, 0, 0, -2, 0;
     -2, 2, 0, 0, 0, -2, 2, -2;
     0, 0, -2, 2, 0, 0, 0, 0;
     0, -2, 2, 0, 0, -2, 0, 2]

/-- `foldS` in terms of `foldA`, `foldB`. -/
theorem foldS_eq (n : Fin 8 → ℤ) :
    foldS n = ⟨(foldA *ᵥ n) 0, (foldA *ᵥ n) 1, (foldA *ᵥ n) 2, (foldA *ᵥ n) 3,
      (foldB *ᵥ n) 0, (foldB *ᵥ n) 1, (foldB *ᵥ n) 2, (foldB *ᵥ n) 3⟩ := by
  ext <;> simp [foldS, foldIco, foldA, foldB, srmMat, mulVec, dotProduct, Fin.sum_univ_eight] <;> ring

/-- **`fold_gold` as integer matrices**: `foldA G = foldB − foldA` and `foldB G = foldA` (`Ico.down`). -/
theorem foldAB_gold : foldA * gold = foldB - foldA ∧ foldB * gold = foldA := by decide +kernel

/-- **The two roots of `t² + t = 1` as cosines**: `2 cos(2π/5) = ϕ` and `2 cos(4π/5) = −φ`. -/
theorem two_cos_fifth : 2 * Real.cos (2 * Real.pi / 5) = ϕ ∧ 2 * Real.cos (4 * Real.pi / 5) = -φ := by
  have h5 := Real.cos_pi_div_five
  constructor
  · rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, h5]
    simp only [ϕ, Real.goldenRatio]
    linear_combination (1 / 4 : ℝ) * s5_sq
  · rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub, h5]
    simp only [Real.goldenRatio]
    ring

/-- `cos(2πm/5)` depends only on `m mod 5`. -/
theorem cos_fifth_mod (m : ℕ) :
    Real.cos (2 * Real.pi * m / 5) = Real.cos (2 * Real.pi * (m % 5 : ℕ) / 5) := by
  have h : (m : ℝ) = (m % 5 : ℕ) + 5 * (m / 5 : ℕ) := by exact_mod_cast (Nat.mod_add_div m 5).symm
  rw [h, show 2 * Real.pi * (((m % 5 : ℕ) : ℝ) + 5 * ((m / 5 : ℕ) : ℝ)) / 5 =
      2 * Real.pi * (m % 5 : ℕ) / 5 + (m / 5 : ℕ) * (2 * Real.pi) by ring]
  exact Real.cos_add_nat_mul_two_pi _ _

/-- **The quadratic character mod 5 picks the root**: `2 cos(2πm/5)` is `ϕ` for `m ≡ ±1 mod 5` and `−φ` for
`m ≡ ±2 mod 5`. -/
theorem exponent_split (m : ℕ) :
    ((m % 5 = 1 ∨ m % 5 = 4) → 2 * Real.cos (2 * Real.pi * m / 5) = ϕ) ∧
      ((m % 5 = 2 ∨ m % 5 = 3) → 2 * Real.cos (2 * Real.pi * m / 5) = -φ) := by
  rw [cos_fifth_mod]
  obtain ⟨h1, h2⟩ := two_cos_fifth
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> rcases h with h | h <;> rw [h] <;>
    simp only [Nat.cast_one, Nat.cast_ofNat]
  · rw [show 2 * Real.pi * 1 / 5 = 2 * Real.pi / 5 by ring]; exact h1
  · rw [show 2 * Real.pi * 4 / 5 = 2 * Real.pi - 2 * Real.pi / 5 by ring, Real.cos_two_pi_sub]; exact h1
  · rw [show 2 * Real.pi * 2 / 5 = 4 * Real.pi / 5 by ring]; exact h2
  · rw [show 2 * Real.pi * 3 / 5 = 2 * Real.pi - 4 * Real.pi / 5 by ring, Real.cos_two_pi_sub]; exact h2

/-- **The exponents of `E₈` and their classes mod 5**: the units mod 30 are `1, 7, 11, 13, 17, 19, 23, 29`;
`1, 11, 19, 29` are `±1 mod 5`, `7, 13, 17, 23` are `±2 mod 5`. -/
theorem exponent_classes :
    (List.range 30).filter (fun m => Nat.Coprime m 30) = [1, 7, 11, 13, 17, 19, 23, 29] ∧
      (∀ m ∈ [1, 11, 19, 29], m % 5 = 1 ∨ m % 5 = 4) ∧ ∀ m ∈ [7, 13, 17, 23], m % 5 = 2 ∨ m % 5 = 3 := by
  decide +kernel

/-- `ζ = e^{2πi/30}`. -/
noncomputable def ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 30)

/-- `C` over `ℂ`. -/
noncomputable def coxC : Matrix (Fin 8) (Fin 8) ℂ := (Int.castRingHom ℂ).mapMatrix cox

/-- On an eigenvector of `C` with eigenvalue `ζᵐ`, `Cᵏ` is `ζᵐᵏ`. -/
theorem coxC_pow_eigen {m : ℕ} {v : Fin 8 → ℂ} (hv : coxC *ᵥ v = ζ ^ m • v) (k : ℕ) :
    (coxC ^ k) *ᵥ v = ζ ^ (m * k) • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mulVec_mulVec, hv, mulVec_smul, ih, smul_smul, ← pow_add]
    congr 2
    ring

/-- `ζ⁶ᵐ + ζ²⁴ᵐ = 2 cos(2πm/5)`. -/
theorem zeta_gold (m : ℕ) :
    ζ ^ (m * 6) + ζ ^ (m * 24) = ((2 * Real.cos (2 * Real.pi * m / 5) : ℝ) : ℂ) := by
  have e1 : ζ ^ (m * 6) = Complex.exp (((2 * Real.pi * m / 5 : ℝ) : ℂ) * Complex.I) := by
    rw [ζ, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have e2 : ζ ^ (m * 24) = Complex.exp (-((2 * Real.pi * m / 5 : ℝ) : ℂ) * Complex.I) := by
    rw [ζ, ← Complex.exp_nat_mul,
      show ((m * 24 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 30) =
        -((2 * Real.pi * m / 5 : ℝ) : ℂ) * Complex.I + (m : ℕ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  rw [e1, e2, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.two_cos]

/-- **On an eigenline `ζᵐ` of `C`, `G = C⁶ + C²⁴` is `2 cos(2πm/5)`.** -/
theorem gold_eigen {m : ℕ} {v : Fin 8 → ℂ} (hv : coxC *ᵥ v = ζ ^ m • v) :
    (Int.castRingHom ℂ).mapMatrix gold *ᵥ v = ((2 * Real.cos (2 * Real.pi * m / 5) : ℝ) : ℂ) • v := by
  rw [gold_eq, map_add, map_pow, map_pow, ← coxC, add_mulVec, coxC_pow_eigen hv, coxC_pow_eigen hv, ← add_smul,
    zeta_gold]

/-- **The eigenlines split into the fold and the twin by the residue of the exponent mod 5.** For a complex
eigenvector `v` of `C` with eigenvalue `ζᵐ`: if `m ≡ ±2 mod 5` the fold's coordinates `foldA v + φ foldB v` vanish
(`v` lies in the twin's space); if `m ≡ ±1 mod 5` the twin's coordinates `foldA v + ψ foldB v` vanish (`v` lies in the
fold's space). With `exponent_classes`: the fold is the sum of the eigenlines `m = 1, 11, 19, 29`, the twin of
`m = 7, 13, 17, 23`. -/
theorem eigen_split {m : ℕ} {v : Fin 8 → ℂ} (hv : coxC *ᵥ v = ζ ^ m • v) :
    ((m % 5 = 2 ∨ m % 5 = 3) →
        foldA.map (Int.castRingHom ℂ) *ᵥ v + (φ : ℂ) • (foldB.map (Int.castRingHom ℂ) *ᵥ v) = 0) ∧
      ((m % 5 = 1 ∨ m % 5 = 4) →
        foldA.map (Int.castRingHom ℂ) *ᵥ v + (ψ : ℂ) • (foldB.map (Int.castRingHom ℂ) *ᵥ v) = 0) := by
  have hB : foldB.map (Int.castRingHom ℂ) *ᵥ ((Int.castRingHom ℂ).mapMatrix gold *ᵥ v) =
      foldA.map (Int.castRingHom ℂ) *ᵥ v := by
    rw [mulVec_mulVec, RingHom.mapMatrix_apply, ← Matrix.map_mul, foldAB_gold.2]
  rw [gold_eigen hv, mulVec_smul] at hB
  obtain ⟨hc1, hc2⟩ := exponent_split m
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> funext i <;> have hi := congrFun hB i <;>
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.zero_apply] at hi ⊢ <;> rw [← hi]
  · rw [hc2 h]; push_cast; ring
  · rw [hc1 h, ϕ]; push_cast; ring

end YangMills.PetrieRings
