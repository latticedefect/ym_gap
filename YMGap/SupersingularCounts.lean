import Mathlib
import YMGap.FrobeniusPoints

/-!
# The two curves with trace zero, over every field of the right size (2026-11-17)

Tom, on `FrobeniusPoints.lean` and `GoldenCurve.lean`, where the numbers of points are counted by the kernel one
field at a time: "so why aren't you proving the rest in lean". For the two curves of `FrobeniusPoints.lean` over
`𝔽₁₆₇` the count is a theorem about every finite field of the right size, with a proof and no enumeration.

## What is here

`F` is any finite field with `q` elements.

* **`card_j1728`**: if `q ≡ 3 (mod 4)`, the equation `y² = x³ + a x` has exactly `q` solutions, for every `a`.
  The proof: the number of square roots of `c` is `χ(c) + 1` for the quadratic character `χ`
  (`quadraticChar_card_sqrts`); `x ↦ −x` changes the sign of `x³ + a x`, and `χ(−1) = −1` when `q ≡ 3 (mod 4)`,
  so the sum of `χ(x³ + a x)` over `x` is its own negative.
* **`cube_bijective`**: if `q ≡ 2 (mod 3)`, cubing is a bijection of `F` (its inverse is the power
  `(2q − 1)/3`). **`card_j0`**: then `y² + y = x³` has exactly `q` solutions: for each `y` there is one `x`.
* **`points_ofJ1728`**, **`points_ofJ0`**: so Mathlib's curves `ofJ1728 F` (`q ≡ 3 mod 4`) and `ofJ0 F`
  (`q ≡ 2 mod 3`) have `q + 1` points, in the sense of `FrobeniusPoints.points`. **`trace_zero`**: the trace
  `q + 1 − points` is zero: the ladder value of the Frobenius is `0`, the corner `i` of `(2,3,∞)`, for every such
  field.
* `points_1728_167`, `points_0_167`: at `q = 167` (which is `3 mod 4` and `2 mod 3`) these are the two counts of
  `FrobeniusPoints.lean`, now without the enumeration of 27 889 pairs. `points_0_two`: at `q = 2`, the three
  points of `E3`.

## What this is and is not

It is the elementary proof that these two curves have trace zero at these primes. In the language of the ladder:
at every prime `q ≡ 3 (mod 4)` the curve with invariant `1728`, and at every `q ≡ 2 (mod 3)` the curve with
invariant `0`, sits at the corner `i`.

It is not Hasse's theorem for a general curve, nor Weil's for the curve of genus two, nor the statement that the
number of points is `N(π − 1)` for a Frobenius in an endomorphism ring: Mathlib at this pin has the group law of
an elliptic curve and no Frobenius endomorphism, no degree of an isogeny and no zeta function of a curve, and none
is built here. Not on a route.
-/

set_option autoImplicit false

namespace YangMills.SupersingularCounts

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The number of solutions of `y² = g(x)` is the sum over `x` of the number of square roots of `g(x)`. -/
lemma card_sq_eq (g : F → F) :
    ((univ : Finset (F × F)).filter fun p => p.2 ^ 2 = g p.1).card
      = ∑ x : F, ((univ : Finset F).filter fun y => y ^ 2 = g x).card := by
  rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.card_filter]

/-- The number of square roots of `a` is `χ(a) + 1`. -/
lemma card_sqrts (hF : ringChar F ≠ 2) (a : F) :
    (((univ : Finset F).filter fun y => y ^ 2 = a).card : ℤ) = quadraticChar F a + 1 := by
  rw [← quadraticChar_card_sqrts hF a]
  congr 2
  ext y
  simp

/-- **For a field of `q ≡ 3 (mod 4)` elements, `y² = x³ + a x` has exactly `q` solutions.** -/
theorem card_j1728 (hq : Fintype.card F % 4 = 3) (a : F) :
    ((univ : Finset (F × F)).filter fun p => p.2 ^ 2 = p.1 ^ 3 + a * p.1).card = Fintype.card F := by
  have hF : ringChar F ≠ 2 := by
    intro h
    have h2 := FiniteField.even_card_iff_char_two.mp h
    omega
  have hneg : quadraticChar F (-1) = -1 := by
    rw [quadraticChar_neg_one hF, ZMod.χ₄_nat_three_mod_four hq]
  have hchi : ∀ x : F, quadraticChar F ((-x) ^ 3 + a * (-x)) = -quadraticChar F (x ^ 3 + a * x) := by
    intro x
    rw [show (-x) ^ 3 + a * (-x) = -1 * (x ^ 3 + a * x) by ring, map_mul, hneg]
    ring
  have hsum : ∑ x : F, quadraticChar F (x ^ 3 + a * x) = 0 := by
    have h := Equiv.sum_comp (Equiv.neg F) (fun x => quadraticChar F (x ^ 3 + a * x))
    simp only [Equiv.neg_apply, hchi, Finset.sum_neg_distrib] at h
    linarith
  have hcount := card_sq_eq (fun x : F => x ^ 3 + a * x)
  have hZ : (((univ : Finset (F × F)).filter fun p => p.2 ^ 2 = p.1 ^ 3 + a * p.1).card : ℤ) =
      (Fintype.card F : ℤ) := by
    rw [hcount]
    push_cast
    simp only [card_sqrts hF, Finset.sum_add_distrib, hsum, zero_add, Finset.sum_const, Finset.card_univ]
    simp
  exact_mod_cast hZ

/-- **If `q ≡ 2 (mod 3)`, cubing is a bijection of the field.** -/
theorem cube_bijective (hq : Fintype.card F % 3 = 2) : Function.Bijective fun x : F => x ^ 3 := by
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  obtain ⟨e, he⟩ : ∃ e, 3 * e = 1 + 2 * (Fintype.card F - 1) := ⟨(2 * Fintype.card F - 1) / 3, by omega⟩
  have hinj : Function.Injective fun x : F => x ^ 3 := by
    apply Function.LeftInverse.injective (g := fun x : F => x ^ e)
    intro x
    show (x ^ 3) ^ e = x
    rw [← pow_mul, he, pow_add, pow_one, pow_mul']
    by_cases hx : x = 0
    · subst hx
      simp
    · rw [FiniteField.pow_card_sub_one_eq_one x hx]
      simp
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

/-- **If cubing is a bijection of the field, `y² + y = x³` has as many solutions as the field has elements.** -/
theorem card_j0 (hcube : Function.Bijective fun x : F => x ^ 3) :
    ((univ : Finset (F × F)).filter fun p => p.2 ^ 2 + p.2 = p.1 ^ 3).card = Fintype.card F := by
  rw [← Finset.card_univ (α := F)]
  refine Finset.card_bij (fun p _ => p.2) (fun _ _ => Finset.mem_univ _) ?_ ?_
  · rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    simp only at hy
    subst hy
    have hx : x₁ = x₂ :=
      hcube.1 (show (fun x : F => x ^ 3) x₁ = (fun x : F => x ^ 3) x₂ by
        show x₁ ^ 3 = x₂ ^ 3
        rw [← h₁, ← h₂])
    rw [hx]
  · intro y _
    obtain ⟨x, hx⟩ := hcube.2 (y ^ 2 + y)
    have hx' : x ^ 3 = y ^ 2 + y := hx
    exact ⟨(x, y), by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hx'.symm, rfl⟩

/-- **Mathlib's curve with invariant `1728` has `q + 1` points over every field of `q ≡ 3 (mod 4)` elements.** -/
theorem points_ofJ1728 (hq : Fintype.card F % 4 = 3) :
    FrobeniusPoints.points (WeierstrassCurve.ofJ1728 F) = Fintype.card F + 1 := by
  unfold FrobeniusPoints.points
  rw [← card_j1728 hq (1 : F)]
  congr 2
  ext p
  simp [WeierstrassCurve.ofJ1728]

/-- **Mathlib's curve with invariant `0` has `q + 1` points over every field of `q ≡ 2 (mod 3)` elements.** -/
theorem points_ofJ0 (hq : Fintype.card F % 3 = 2) :
    FrobeniusPoints.points (WeierstrassCurve.ofJ0 F) = Fintype.card F + 1 := by
  unfold FrobeniusPoints.points
  rw [← card_j0 (cube_bijective hq)]
  congr 2
  ext p
  simp [WeierstrassCurve.ofJ0]

/-- **The trace `q + 1 − points` is zero for both**, over every such field: the corner `i`. -/
theorem trace_zero :
    (Fintype.card F % 4 = 3 →
      (Fintype.card F : ℤ) + 1 - (FrobeniusPoints.points (WeierstrassCurve.ofJ1728 F) : ℤ) = 0) ∧
    (Fintype.card F % 3 = 2 →
      (Fintype.card F : ℤ) + 1 - (FrobeniusPoints.points (WeierstrassCurve.ofJ0 F) : ℤ) = 0) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [points_ofJ1728 h]
    push_cast
    ring
  · rw [points_ofJ0 h]
    push_cast
    ring

/-- At `167`: the count of `FrobeniusPoints.points_1728`, with no enumeration. -/
theorem points_1728_167 : FrobeniusPoints.points (WeierstrassCurve.ofJ1728 (ZMod 167)) = 167 + 1 := by
  have h := points_ofJ1728 (F := ZMod 167) (by rw [ZMod.card])
  rwa [ZMod.card] at h

/-- At `167`: the count of `FrobeniusPoints.points_0`, with no enumeration. -/
theorem points_0_167 : FrobeniusPoints.points (WeierstrassCurve.ofJ0 (ZMod 167)) = 167 + 1 := by
  have h := points_ofJ0 (F := ZMod 167) (by rw [ZMod.card])
  rwa [ZMod.card] at h

/-- At `2`: the three points of `y² + y = x³`. -/
theorem points_0_two : FrobeniusPoints.points (WeierstrassCurve.ofJ0 (ZMod 2)) = 2 + 1 := by
  have h := points_ofJ0 (F := ZMod 2) (by rw [ZMod.card])
  rwa [ZMod.card] at h

end YangMills.SupersingularCounts

#print axioms YangMills.SupersingularCounts.card_j1728
#print axioms YangMills.SupersingularCounts.cube_bijective
#print axioms YangMills.SupersingularCounts.card_j0
#print axioms YangMills.SupersingularCounts.points_ofJ1728
#print axioms YangMills.SupersingularCounts.points_ofJ0
#print axioms YangMills.SupersingularCounts.points_1728_167
