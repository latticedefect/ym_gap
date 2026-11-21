import YMGap.PetrieRings

/-!
# The braid ladder on `E₈`: `G^{2n} + G^{−2n}` is `2, 3, 7, 18, 47, …`, and `G⁴` is `φ⁻⁴` on the fold (2026-11-20)

## Where it comes from

Tom, 2026-11-20, on the time defect: "its just just pure phi^-4 it could within a certain window dimensions be Phi^n
its the identiyf we have a lean in RHclose"; "Yes, braid ladder". The identity is the thesis's braid ladder, rh-lean
`intake/raw/thesis_rh/lean_rh_final/RHClose/verification/September21BraidLadder.lean` (other pin, not imported):
`uₙ = φ^{2n} + φ^{−2n}` is `2, 3, 7, 18, 47, …`, with `uₙ₊₂ = 3 uₙ₊₁ − uₙ`; `3 = φ² + φ⁻²` and `7 = φ⁴ + φ⁻⁴`
(`braidRung_one`, `braidRung_two`, `braidRung_succ_succ`).

`YMGap/PetrieRings.lean` has the golden element `G = C⁶ + C²⁴` of the order-30 element `C` on the roots of `E₈`,
with `G² + G − 1 = 0` (`gold_golden`), multiplication by `ϕ = φ⁻¹` on the fold's coordinates and by `−φ` on the
twin's (`gold_fold_coord`, `gold_twin_coord`). This file puts the ladder there.

## What is here

* `braid`: the integers `2, 3, 7, 18, 47, …` (`braid_values`). **`pow_add_pow_eq_braid`**: in any ring, two elements
  with `a + b = 3`, `a b = b a = 1` have `aⁿ + bⁿ = braid n`. The recurrence with the step `3` is its proof.
* **On `E₈`.** `gold_mul_inv`, `inv_mul_gold`: `G (G + 1) = (G + 1) G = 1`, so `G⁻¹ = G + 1`.
  **`gold_ladder`**: `G^{2n} + (G + 1)^{2n} = braid n`, a scalar matrix, for every `n`. **`gold_two`**:
  `G² + G⁻² = 3`; **`gold_four`**: `G⁴ + G⁻⁴ = 7`.
* **On the numbers.** `phi_ladder`: `ϕ^{2n} + φ^{2n} = braid n`; **`phi_four`**: `ϕ⁴ + φ⁴ = 7`;
  `ϕ_pow_four`: `ϕ⁴ = (φ⁴)⁻¹`. This is the thesis's ladder on this pin.
* **Under the fold.** **`gold_pow_fold_coord`**, **`gold_pow_twin_coord`**: `Gᵏ` is multiplication by `ϕᵏ` on the
  fold's coordinates and by `(−φ)ᵏ` on the twin's, for every `k`. **`gold_four_fold_coord`**,
  **`gold_four_twin_coord`**: `G⁴` is `φ⁻⁴` on the fold and `φ⁴` on the twin; the two add to `7` (`phi_four`).

## What this settles and what it does not

Settled: the thesis's braid ladder is the ladder of the golden element of `E₈`: rung `n` is the scalar
`G^{2n} + G^{−2n}`, which on the fold and its twin is `φ^{−2n}` and `φ^{2n}`. Two rungs, `G⁴`, squeeze the fold by
`φ⁻⁴` and stretch the twin by `φ⁴`, and their sum is `7`.

Not settled. Nothing here says that the submission's time step, or the doubling of its time period, acts as a power
of `G`; the time defect of `SO(3) ⊕ 1₄` (`SO3Defect.SOTimeDefectAt`) is untouched. The `7` here and the seven
coordinates of `SO(3) × ℤ/2 ⊂ U(7)` (`TwoComponent`, `SheetBit`: `3 + 4`, the `4` of `4β/7`) are not joined by a
theorem. Not on a route to the terminal.
-/

set_option autoImplicit false

namespace YangMills.BraidLadder

open Matrix
open scoped goldenRatio
open YangMills.E8Block YangMills.E8Names YangMills.H4Fold YangMills.PetrieRings

/-! ## The ladder in any ring -/

/-- **The braid ladder**: `2, 3, 7, 18, 47, …`, `uₙ₊₂ = 3 uₙ₊₁ − uₙ`. -/
def braid : ℕ → ℤ
  | 0 => 2
  | 1 => 3
  | (n + 2) => 3 * braid (n + 1) - braid n

/-- The first rungs. -/
theorem braid_values : braid 0 = 2 ∧ braid 1 = 3 ∧ braid 2 = 7 ∧ braid 3 = 18 ∧ braid 4 = 47 := by decide

/-- **Two elements with sum `3` and product `1` climb the ladder**: `aⁿ + bⁿ = braid n`. The step of the ladder is
their sum. -/
theorem pow_add_pow_eq_braid {R : Type*} [Ring R] {a b : R} (hs : a + b = 3) (hab : a * b = 1) (hba : b * a = 1)
    (n : ℕ) : a ^ n + b ^ n = (braid n : R) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [pow_zero, pow_zero, show braid 0 = 2 from rfl, Int.cast_ofNat]
    exact one_add_one_eq_two
  | one => rw [pow_one, pow_one, hs, show braid 1 = 3 from rfl, Int.cast_ofNat]
  | more n ih0 ih1 =>
    have e1 : a * b ^ (n + 1) = b ^ n := by rw [pow_succ', ← mul_assoc, hab, one_mul]
    have e2 : b * a ^ (n + 1) = a ^ n := by rw [pow_succ', ← mul_assoc, hba, one_mul]
    have e3 : a * a ^ (n + 1) = a ^ (n + 2) := (pow_succ' a (n + 1)).symm
    have e4 : b * b ^ (n + 1) = b ^ (n + 2) := (pow_succ' b (n + 1)).symm
    have key : a ^ (n + 2) + b ^ (n + 2) = (a + b) * (a ^ (n + 1) + b ^ (n + 1)) - (a ^ n + b ^ n) := by
      rw [add_mul, mul_add, mul_add, e1, e2, e3, e4]; abel
    have hb : braid (n + 2) = 3 * braid (n + 1) - braid n := by rw [braid]
    rw [key, hs, ih0, ih1, hb, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]

/-! ## On `E₈`: the golden element -/

/-- `G² = 1 − G`. -/
lemma gold_sq : gold * gold = 1 - gold := eq_sub_of_add_eq (sub_eq_zero.mp gold_golden)

/-- **`G (G + 1) = 1`**: the inverse of the golden element is `G + 1`. -/
theorem gold_mul_inv : gold * (gold + 1) = 1 := by rw [mul_add, mul_one, gold_sq, sub_add_cancel]

/-- `(G + 1) G = 1`. -/
theorem inv_mul_gold : (gold + 1) * gold = 1 := by rw [add_mul, one_mul, gold_sq, sub_add_cancel]

/-- `(G + 1)² = G + 2`. -/
lemma inv_sq : (gold + 1) * (gold + 1) = gold + 1 + 1 := by
  rw [add_mul, one_mul, gold_mul_inv]; abel

/-- **`G² + G⁻² = 3`**: the photon is the trace of the golden pair, as a matrix identity on `E₈`. -/
theorem gold_two : gold ^ 2 + (gold + 1) ^ 2 = 3 := by
  rw [pow_two, pow_two, gold_sq, inv_sq]
  have e : (1 - gold) + (gold + 1 + 1) = (1 + 1 + 1 : Matrix (Fin 8) (Fin 8) ℤ) := by abel
  rw [e, one_add_one_eq_two, two_add_one_eq_three]

lemma gold_sq_mul_inv_sq : gold ^ 2 * (gold + 1) ^ 2 = 1 := by
  rw [pow_two, pow_two, mul_assoc, ← mul_assoc gold (gold + 1) (gold + 1), gold_mul_inv, one_mul, gold_mul_inv]

lemma inv_sq_mul_gold_sq : (gold + 1) ^ 2 * gold ^ 2 = 1 := by
  rw [pow_two, pow_two, mul_assoc, ← mul_assoc (gold + 1) gold gold, inv_mul_gold, one_mul, inv_mul_gold]

/-- **The braid ladder on `E₈`**: `G^{2n} + G^{−2n}` is the scalar `braid n`, for every `n`. -/
theorem gold_ladder (n : ℕ) :
    gold ^ (2 * n) + (gold + 1) ^ (2 * n) = (braid n : Matrix (Fin 8) (Fin 8) ℤ) := by
  rw [pow_mul, pow_mul]
  exact pow_add_pow_eq_braid gold_two gold_sq_mul_inv_sq inv_sq_mul_gold_sq n

/-- **`G⁴ + G⁻⁴ = 7`**: the second rung, on `E₈`. -/
theorem gold_four : gold ^ 4 + (gold + 1) ^ 4 = 7 := by
  have h := gold_ladder 2
  rw [braid_values.2.2.1] at h
  simpa using h

/-! ## On the numbers: the thesis's ladder -/

lemma φ_eq : φ = ϕ + 1 := by unfold ϕ; ring

lemma phi_sum : ϕ ^ 2 + φ ^ 2 = 3 := by
  rw [φ_eq]; linear_combination 2 * ϕ_sq

lemma phi_ab : ϕ ^ 2 * φ ^ 2 = 1 := by rw [← mul_pow, ϕ_mul_φ, one_pow]

lemma phi_ba : φ ^ 2 * ϕ ^ 2 = 1 := by rw [← mul_pow, mul_comm φ ϕ, ϕ_mul_φ, one_pow]

/-- **The braid ladder**: `φ^{−2n} + φ^{2n} = braid n`, with `ϕ = φ⁻¹`. -/
theorem phi_ladder (n : ℕ) : ϕ ^ (2 * n) + φ ^ (2 * n) = (braid n : ℝ) := by
  rw [pow_mul, pow_mul]
  exact pow_add_pow_eq_braid phi_sum phi_ab phi_ba n

/-- **`φ⁻⁴ + φ⁴ = 7`.** -/
theorem phi_four : ϕ ^ 4 + φ ^ 4 = 7 := by
  have h := phi_ladder 2
  rw [braid_values.2.2.1] at h
  norm_num at h
  exact h

/-- `ϕ⁴ = (φ⁴)⁻¹`. -/
theorem ϕ_pow_four : ϕ ^ 4 = (φ ^ 4)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← mul_pow, ϕ_mul_φ, one_pow])

/-! ## Under the fold -/

/-- **`Gᵏ` is multiplication by `ϕᵏ` on the fold's coordinates**, for every `k`. -/
theorem gold_pow_fold_coord (k : ℕ) (n : Fin 8 → ℤ) (i : Fin 4) :
    (fold *ᵥ fun j => ((srmMat *ᵥ ((gold ^ k) *ᵥ n)) j : ℝ)) (Fin.castAdd 4 i) =
      ϕ ^ k * (fold *ᵥ fun j => ((srmMat *ᵥ n) j : ℝ)) (Fin.castAdd 4 i) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have h := gold_fold_coord ((gold ^ k) *ᵥ n) i
    have e : gold *ᵥ ((gold ^ k) *ᵥ n) = (gold ^ (k + 1)) *ᵥ n := by rw [mulVec_mulVec, ← pow_succ']
    rw [← gold_eq, e] at h
    rw [h, ih]
    ring

/-- **`Gᵏ` is multiplication by `(−φ)ᵏ` on the twin's coordinates**, for every `k`. -/
theorem gold_pow_twin_coord (k : ℕ) (n : Fin 8 → ℤ) (i : Fin 4) :
    (twin *ᵥ fun j => ((srmMat *ᵥ ((gold ^ k) *ᵥ n)) j : ℝ)) i =
      (-φ) ^ k * (twin *ᵥ fun j => ((srmMat *ᵥ n) j : ℝ)) i := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have h := gold_twin_coord ((gold ^ k) *ᵥ n) i
    have e : gold *ᵥ ((gold ^ k) *ᵥ n) = (gold ^ (k + 1)) *ᵥ n := by rw [mulVec_mulVec, ← pow_succ']
    rw [← gold_eq, e] at h
    rw [h, ih]
    ring

/-- **Two rungs squeeze the fold by `φ⁻⁴`**: `G⁴` is multiplication by `(φ⁴)⁻¹` on the fold's coordinates. -/
theorem gold_four_fold_coord (n : Fin 8 → ℤ) (i : Fin 4) :
    (fold *ᵥ fun j => ((srmMat *ᵥ ((gold ^ 4) *ᵥ n)) j : ℝ)) (Fin.castAdd 4 i) =
      (φ ^ 4)⁻¹ * (fold *ᵥ fun j => ((srmMat *ᵥ n) j : ℝ)) (Fin.castAdd 4 i) := by
  rw [gold_pow_fold_coord, ϕ_pow_four]

/-- **and stretch the twin by `φ⁴`.** -/
theorem gold_four_twin_coord (n : Fin 8 → ℤ) (i : Fin 4) :
    (twin *ᵥ fun j => ((srmMat *ᵥ ((gold ^ 4) *ᵥ n)) j : ℝ)) i =
      φ ^ 4 * (twin *ᵥ fun j => ((srmMat *ᵥ n) j : ℝ)) i := by
  rw [gold_pow_twin_coord]
  ring

end YangMills.BraidLadder
