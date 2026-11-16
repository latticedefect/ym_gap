import Mathlib
import YMGap.HalfBlock
import YMGap.E8Block
import YMGap.PlaquetteCell

/-!
# The half-step of norm two: three planes, the `D₄` roots and the octonion product (2026-11-16)

`YMGap/HalfBlock.lean` reads `ℤ⁴` as the integer quaternions and counts those of norm `3`, `5`, `7`, the block
sides the submission allows; it names the half-step of norm two, `1 + i`, and does not count it.
`YMGap/E8Block.lean` has the octonion product. `YMGap/PlaquetteCell.lean` has the three planes of a plaquette and
the Fano plane on the seven links of two glued plaquettes as the index pattern of the doubling `𝕆 = ℍ ⊕ ℍℓ`.

This file is the norm-two case, where the three meet. A half-step of norm two is a similarity of scale `√2` whose
square is the scalar `2` (`HalfBlock.normSq_mul`, `conj_mul_mul`, for every norm): the "twist of norm `√2`".

## What is here

**Quaternions of norm two.**

* `mem_ofNorm`: for `q ≤ 7`, `HalfBlock.ofNorm q` is the list of all integer quaternions of norm `q`.
* `count_zero`, `count_one`, **`count_two`**: one of norm `0`, the `8` units of norm `1`, and `24` of norm `2`: the
  roots of `D₄`.
* `classOf r`: the multiples `u r` of `r` by the eight units. **`three_classes`**: the `24` are three classes of
  eight, those of `1 + i`, `1 + j`, `1 + k`: `24 = 8 · (2 + 1)`, the degree `q + 1` of the Hecke operator at
  `q = 2` (the row sum `3` of the thesis's `B₂`).
* **`class_planes`**: the class of `1 + i` is the points in the plane of `1, i` or in the plane of `j, k`, and
  likewise for `j` and `k`: one class for each of the three ways to split the four coordinates into two planes.
  Three half-steps of norm two, one per plane.

**The octonion product is the doubling of `PlaquetteCell`.**

* `unitO`: the seven imaginary units of `E8Block.Oct ℤ`, indexed by the seven links of `PlaquetteCell` (the shared
  link `0 ↦ e₄ = ℓ`; the first plaquette `1, 2, 4 ↦ e₁, e₂, e₃`; the second `3, 6, 5 ↦ e₅, e₆, e₇`).
* **`unit_product`**: for two different links, the product of their units is, up to sign, the unit of the link whose
  index is the sum (`PlaquetteCell.code`). With `PlaquetteCell.line_iff_sum`: the Fano lines of the seven links are
  the products in the octonion algebra of `E8Block.lean`.
* `unit_sq`, `unit_anticomm`: each unit squares to `−1`, and different units anticommute.
* `first_plaquette_ofQ4`: the first plaquette is the quaternion line of `E8Block.ofQ4`.
  `mul_ell`: the second is the first times `ℓ`, up to sign.

**Norm two in the integer octonions.**

* `join a b`, `normSq_join`: an integer octonion is a pair of quaternions, and its norm is the sum of theirs.
* **`norm_two_split`**: norm two is `(2, 0)`, `(0, 2)` or `(1, 1)`. **`count_oct_two`**: `24 + 24 + 8 · 8 = 112`:
  `48` inside one of the two quaternion halves (two copies of the `D₄` roots) and `64` with a unit in each.

## What is not here

* `E₈` itself and its `240 = 48 + 192`: the other `128` roots have half-integer coordinates, and
  `E8Block.lean` has only the ambient rings. Barnes–Wall and any theta series.
* Any statement about gauge fields. `HalfBlockKernel.lean` has a deterministic half-step block map; the
  submission's blocks have odd side, so the norm-two step is not one of its levels.
-/

set_option autoImplicit false

namespace YangMills.NormTwo

open YangMills.HalfBlock YangMills.E8Block YangMills.PlaquetteCell

/-! ### Quaternions of norm two -/

lemma normSq_nonneg (x : Q4) : 0 ≤ normSq x := by
  unfold normSq
  positivity

/-- For `q ≤ 7`, `ofNorm q` lists all integer quaternions of norm `q`. -/
theorem mem_ofNorm {q : ℤ} (hq : q ≤ 7) (x : Q4) : x ∈ ofNorm q ↔ normSq x = q := by
  unfold ofNorm
  rw [List.mem_filter]
  simp only [decide_eq_true_eq]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hb := coord_bound x (h ▸ hq)
  obtain ⟨a, b, c, d⟩ := x
  simp only at hb
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := hb
  simp only [List.mem_flatMap, List.mem_map, range2, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq]
  refine ⟨a, ?_, b, ?_, c, ?_, d, ?_, rfl, rfl, rfl, rfl⟩ <;> omega

set_option maxRecDepth 100000 in
theorem count_zero : (ofNorm 0).length = 1 := by decide

set_option maxRecDepth 100000 in
/-- The eight units `±1, ±i, ±j, ±k`. -/
theorem count_one : (ofNorm 1).length = 8 := by decide

set_option maxRecDepth 100000 in
/-- **`24` integer quaternions of norm two**: the roots of `D₄`. -/
theorem count_two : (ofNorm 2).length = 24 := by decide

/-- The multiples of `r` by the eight units. -/
def classOf (r : Q4) : List Q4 := (ofNorm 1).map fun u => mul u r

/-- `1 + i`, `1 + j`, `1 + k`. -/
def r₁ : Q4 := (1, 1, 0, 0)
def r₂ : Q4 := (1, 0, 1, 0)
def r₃ : Q4 := (1, 0, 0, 1)

set_option maxRecDepth 100000 in
/-- **The `24` are three classes of eight**: those of `1 + i`, `1 + j`, `1 + k`. `24 = 8 · (2 + 1)`. -/
theorem three_classes :
    (classOf r₁ ++ classOf r₂ ++ classOf r₃).Nodup ∧ (classOf r₁ ++ classOf r₂ ++ classOf r₃).length = 24 ∧
      ∀ x ∈ ofNorm 2, x ∈ classOf r₁ ++ classOf r₂ ++ classOf r₃ := by
  decide

set_option maxRecDepth 100000 in
/-- **One class per splitting of the four coordinates into two planes.** The class of `1 + i` is in the plane of
`1, i` or the plane of `j, k`; that of `1 + j` in the plane of `1, j` or of `i, k`; that of `1 + k` in the plane of
`1, k` or of `i, j`. -/
theorem class_planes :
    (∀ x ∈ classOf r₁, (x.2.2.1 = 0 ∧ x.2.2.2 = 0) ∨ (x.1 = 0 ∧ x.2.1 = 0)) ∧
      (∀ x ∈ classOf r₂, (x.2.1 = 0 ∧ x.2.2.2 = 0) ∨ (x.1 = 0 ∧ x.2.2.1 = 0)) ∧
      (∀ x ∈ classOf r₃, (x.2.1 = 0 ∧ x.2.2.1 = 0) ∨ (x.1 = 0 ∧ x.2.2.2 = 0)) := by
  decide

/-! ### The octonion product is the doubling -/

instance : DecidableEq (Oct ℤ) := fun a b => decidable_of_iff _ (Oct.ext_iff (x := a) (y := b)).symm

/-- The seven imaginary units of the octonions, indexed by the seven links of two glued plaquettes:
`0 ↦ e₄ = ℓ`; `1, 2, 4 ↦ e₁, e₂, e₃` (the first plaquette); `3, 6, 5 ↦ e₅, e₆, e₇` (the second). -/
def unitO : Fin 7 → Oct ℤ :=
  ![⟨0, 0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0, 0⟩,
    ⟨0, 0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 0, 0, 0, 1, 0⟩]

/-- **The Fano lines are the products in the octonion algebra.** For two different links, the product of their
units is, up to sign, the unit of the link whose index is the sum of theirs. -/
theorem unit_product : ∀ p q r : Fin 7, p ≠ q → code p + code q = code r →
    Oct.mul (unitO p) (unitO q) = unitO r ∨ Oct.mul (unitO p) (unitO q) = Oct.smul (-1) (unitO r) := by
  decide

/-- Each unit squares to `−1`. -/
theorem unit_sq : ∀ p : Fin 7, Oct.mul (unitO p) (unitO p) = ⟨-1, 0, 0, 0, 0, 0, 0, 0⟩ := by decide

/-- Different units anticommute. -/
theorem unit_anticomm : ∀ p q : Fin 7, p ≠ q →
    Oct.mul (unitO p) (unitO q) = Oct.smul (-1) (Oct.mul (unitO q) (unitO p)) := by
  decide

/-- The first plaquette is the quaternion line of `E8Block.ofQ4`. -/
theorem first_plaquette_ofQ4 :
    unitO 1 = ofQ4 (0, 1, 0, 0) ∧ unitO 2 = ofQ4 (0, 0, 1, 0) ∧ unitO 4 = ofQ4 (0, 0, 0, 1) := by
  decide

/-- The second plaquette is the first times `ℓ`, up to sign. -/
theorem mul_ell : ∀ p : Fin 7, p ≠ 0 →
    Oct.mul (unitO p) (unitO 0) = unitO (mirror p) ∨
      Oct.mul (unitO p) (unitO 0) = Oct.smul (-1) (unitO (mirror p)) := by
  decide

/-! ### Norm two in the integer octonions -/

/-- An integer octonion as a pair of quaternions, `a + b ℓ`. -/
def join (a b : Q4) : Oct ℤ := ⟨a.1, a.2.1, a.2.2.1, a.2.2.2, b.1, b.2.1, b.2.2.1, b.2.2.2⟩

/-- Every integer octonion is such a pair. -/
theorem join_eta (x : Oct ℤ) : join (x.x0, x.x1, x.x2, x.x3) (x.x4, x.x5, x.x6, x.x7) = x := rfl

theorem normSq_join (a b : Q4) : Oct.normSq (join a b) = normSq a + normSq b := by
  simp only [join, Oct.normSq, normSq]
  ring

/-- **Norm two is `(2, 0)`, `(0, 2)` or `(1, 1)`.** -/
theorem norm_two_split (a b : Q4) (h : Oct.normSq (join a b) = 2) :
    (normSq a = 2 ∧ normSq b = 0) ∨ (normSq a = 0 ∧ normSq b = 2) ∨ (normSq a = 1 ∧ normSq b = 1) := by
  rw [normSq_join] at h
  have ha := normSq_nonneg a
  have hb := normSq_nonneg b
  omega

/-- **`112 = 48 + 64` integer octonions of norm two**: the `D₄` roots in each quaternion half, and a unit in
each. -/
theorem count_oct_two :
    (ofNorm 2).length * (ofNorm 0).length + (ofNorm 0).length * (ofNorm 2).length +
      (ofNorm 1).length * (ofNorm 1).length = 48 + 64 := by
  rw [count_two, count_zero, count_one]

end YangMills.NormTwo
