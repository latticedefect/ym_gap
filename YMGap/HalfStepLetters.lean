import Mathlib
import YMGap.HurwitzOrder

/-!
# The half-steps on the gauge group, by spin: the letters of the half-step weight (2026-11-17)

Tom, on what `HurwitzOrder.lean` left open (for the Hurwitz order the walk on classes has one class, so its bound
of Ramanujan is empty): "or doesn't the proof have anything else to wire that to"; "Yes, write both". This is the
second of the two; the first is `GoldenCurve.lean`.

## What it is wired to

In the submission's transfer kernel `heat = D · kin · D` the one-link step `kin` is a convolution on the gauge
group by the one-link weight. `RepLetter.lean`: its eigenvalue on an irreducible representation `R` is the
weighted normalised character `numC R β`, the letter of `R` (`kinetic_rep_entry`); at `β = 0` every nontrivial
letter is zero (`numC_zero_of_nontrivial`); `KineticSlice.lean` and `FiniteVolumeGap.lean` bound the slice by the
letter. For `SU(2)` the irreducible representations are the symmetric powers of the defining one, of spin `n/2`.

A Hurwitz quaternion `α` of norm `p`, divided by `√p`, is a unit quaternion, an element of `SU(2)`. So the
half-steps of norm `p` are a finite set of group elements, and the uniform measure on them is a one-link weight.
This file computes its letters: the sums of the characters of the symmetric powers over the half-steps.

## What is here

**The character.** `symTr n T p`: the trace on the `n`-th symmetric power of a `2 × 2` matrix with trace `T` and
determinant `p` (`1`, `T`, then `T·S_{n+1} − p·S_n`). **`symTr_eq_hsum`**: with eigenvalues `x, y` it is
`Σ_{i ≤ n} xⁱ y^{n−i}`. `symTr_scale`: it is homogeneous of degree `n`, so `p^{−n/2}·symTr n (tr α) p` is the
character of spin `n/2` at the unit quaternion `α/√p`. `symTr_two`: at `n = 2` it is `T² − p`, the even trace of
`LadderBridge.even_eq`: the adjoint representation.

**The sums.** `heckeTr n p`: the sum of `symTr n (tr α) p` over the Hurwitz quaternions of norm `p`
(`p = 1, 2, 3`). By the kernel:

| `n` (spin `n/2`) | norm 1 | norm 2 | norm 3 | |
|---|---|---|---|---|
| 0 | 24 | 24 | 96 | the counts (`counts`) |
| 1, 2, 3, 4, 5 | 0 | 0 | 0 | `low_spins` |
| 6 | 24·1 | 24·(−8) | 24·12 | `spin_three` |
| 8 | 24·1 | 24·16 | 24·(−156) | `spin_four` |
| 10 | 0 | 0 | 0 | `spin_five` |
| 12 | 24·2 | 24·0 | 24·(−600) | `spin_six` |
| 14 | 24·1 | 24·(−128) | 24·6252 | `spin_seven` |
| 7, 9, 11, 13 | 0 | 0 | 0 | `odd_spins` |

**Against LMFDB** (`scratch_half_step_letters/`: the rows read through the connector on 2026-11-17, and a script
that recomputes these sums; all checks pass). The newforms of level 2: weight 8, `2.8.a.a` with
`a₁, a₂, a₃ = 1, −8, 12`; weight 10, `2.10.a.a` with `1, 16, −156`; weight 14, two forms with `a₂ = −64, 64` and
`a₃ = −1836, 1236` (sums `2, 0, −600`); weight 16, `2.16.a.a` with `1, −128, 6252`; none at the weights 4, 6, 12.
In every row above, `heckeTr n p` is `24` times the sum of `a_p` over the newforms of level 2 and weight `n + 2`.

**The letters.** `letter n p`: the sum divided by `(n + 1)`, by the number of half-steps and by `p^{n/2}`: the
mean over the half-steps of the normalised character of spin `n/2`. `letter_values`: at spin 3, `1/63` at norm 3
and `−1/7` at norm 2; at spin 4, `−13/243` at norm 3 and `1/9` at norm 2. `sum_zero`: the half-steps of each
norm add up to zero, so on the defining representation the half-step average is the zero matrix.
`ramanujan_checked`: the three values at `p = 3` from one-dimensional spaces satisfy `a_p² ≤ 4p^{n+1}`.

## The reading, and what is and is not established

Exact: the table, the letters, the comparison of numbers with LMFDB's.

Put together. The walk on the classes of the Hurwitz order has one class and nothing to bound
(`Hur.halfSteps_three_oneClass`). The same half-steps acting on the gauge group of a link do have a spectrum: on
the representation of spin `n/2` their sum has trace `24` times the trace of the Hecke operator at `p` on the
forms of level 2 and weight `n + 2`. Up to spin `5/2`, and at spin 5, that trace is zero, as it is for the Haar
measure; the first representation the half-step weight sees is spin 3, with letter `1/63` at norm 3. For Wilson's
weight the letter of the defining representation is positive at every `β > 0` and tends to one
(`LetterCoupling.lean`).

Classical and not proved here. That these sums are Hecke traces (Eichler; Jacquet and Langlands): here the
numbers agree in every case computed. The bound of Ramanujan and Deligne on each eigenvalue: `ramanujan_checked`
is three inequalities between numbers. That on spins up to `5/2` the half-step average is the zero operator, not
only of trace zero (the half-steps of a norm are a design of strength five): proved here for the defining
representation only; for every spin up to `5/2`, and the eigenvalues as operators, in `HalfStepOperators.lean`.

Not established. The half-step weight is not Wilson's weight, and it is invariant under the twenty-four units
only, not under the whole group: `RepLetter.repMatrix_eq` (a scalar on each irreducible representation) does not
apply to it, and no kinetic step with this weight is built on the submission's objects. Norms above three.
Not on a route.
-/

set_option autoImplicit false

namespace YangMills.HalfStepLetters

open Finset YangMills.HurwitzOrder

/-! ## The character of a symmetric power -/

/-- The trace on the `n`-th symmetric power of a `2 × 2` matrix with trace `T` and determinant `p`. -/
def symTr {R : Type*} [CommRing R] : ℕ → R → R → R
  | 0, _, _ => 1
  | 1, T, _ => T
  | (n + 2), T, p => T * symTr (n + 1) T p - p * symTr n T p

/-- The sum `Σ_{i ≤ n} xⁱ y^{n−i}`. -/
def hsum {R : Type*} [CommRing R] (x y : R) (n : ℕ) : R := ∑ i ∈ range (n + 1), x ^ i * y ^ (n - i)

lemma hsum_succ {R : Type*} [CommRing R] (x y : R) (n : ℕ) :
    hsum x y (n + 1) = y * hsum x y n + x ^ (n + 1) := by
  unfold hsum
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.sub_add_comm hi', pow_succ]
  ring

/-- **The trace on the symmetric power, by the eigenvalues**: `symTr n (x + y) (xy) = Σ_{i ≤ n} xⁱ y^{n−i}`. -/
theorem symTr_eq_hsum {R : Type*} [CommRing R] (x y : R) (n : ℕ) :
    symTr n (x + y) (x * y) = hsum x y n := by
  have key : ∀ m, symTr m (x + y) (x * y) = hsum x y m ∧
      symTr (m + 1) (x + y) (x * y) = hsum x y (m + 1) := by
    intro m
    induction m with
    | zero =>
      refine ⟨by simp [symTr, hsum], ?_⟩
      simp [symTr, hsum, Finset.sum_range_succ, add_comm]
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have h0 := hsum_succ x y m
      have h1 := hsum_succ x y (m + 1)
      show (x + y) * symTr (m + 1) (x + y) (x * y) - x * y * symTr m (x + y) (x * y) = hsum x y (m + 1 + 1)
      rw [ih.1, ih.2]
      linear_combination x * h0 - h1
  exact (key n).1

/-- It is homogeneous of degree `n`. -/
theorem symTr_scale {R : Type*} [CommRing R] (c T p : R) (n : ℕ) :
    symTr n (c * T) (c ^ 2 * p) = c ^ n * symTr n T p := by
  have key : ∀ m, symTr m (c * T) (c ^ 2 * p) = c ^ m * symTr m T p ∧
      symTr (m + 1) (c * T) (c ^ 2 * p) = c ^ (m + 1) * symTr (m + 1) T p := by
    intro m
    induction m with
    | zero => exact ⟨by simp [symTr], by simp [symTr]⟩
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      show c * T * symTr (m + 1) (c * T) (c ^ 2 * p) - c ^ 2 * p * symTr m (c * T) (c ^ 2 * p) =
        c ^ (m + 1 + 1) * (T * symTr (m + 1) T p - p * symTr m T p)
      rw [ih.1, ih.2]
      ring
  exact (key n).1

/-- On the second symmetric power (the adjoint representation) the trace is `T² − p`, the even trace. -/
theorem symTr_two {R : Type*} [CommRing R] (T p : R) : symTr 2 T p = T ^ 2 - p := by
  show T * T - p * 1 = T ^ 2 - p
  ring

/-! ## The sums over the half-steps -/

/-- The sum over the Hurwitz quaternions of norm `p` of their traces on the `n`-th symmetric power. -/
def heckeTr (n : ℕ) (p : ℤ) : ℤ := ((Hur.halfSteps p).map fun α => symTr n (Hur.tr α) p).sum

/-- At `n = 0`: the numbers of half-steps. -/
theorem counts : heckeTr 0 1 = 24 ∧ heckeTr 0 2 = 24 ∧ heckeTr 0 3 = 96 := by decide +kernel

/-- **Up to spin `5/2` the sums vanish**, at the norms 1, 2 and 3. -/
theorem low_spins : ∀ n ∈ [1, 2, 3, 4, 5], heckeTr n 1 = 0 ∧ heckeTr n 2 = 0 ∧ heckeTr n 3 = 0 := by
  decide +kernel

/-- **Spin 3 (weight 8)**: `24` times `1, −8, 12`, the coefficients `a₁, a₂, a₃` of `2.8.a.a`. -/
theorem spin_three : heckeTr 6 1 = 24 * 1 ∧ heckeTr 6 2 = 24 * (-8) ∧ heckeTr 6 3 = 24 * 12 := by
  decide +kernel

/-- **Spin 4 (weight 10)**: `24` times `1, 16, −156`, the coefficients of `2.10.a.a`. -/
theorem spin_four : heckeTr 8 1 = 24 * 1 ∧ heckeTr 8 2 = 24 * 16 ∧ heckeTr 8 3 = 24 * (-156) := by
  decide +kernel

/-- **Spin 5 (weight 12)**: zero; there is no newform of level 2 and weight 12. -/
theorem spin_five : heckeTr 10 1 = 0 ∧ heckeTr 10 2 = 0 ∧ heckeTr 10 3 = 0 := by decide +kernel

/-- **Spin 6 (weight 14)**: `24` times the sums over the two newforms `2.14.a.a`, `2.14.a.b`. -/
theorem spin_six :
    heckeTr 12 1 = 24 * (1 + 1) ∧ heckeTr 12 2 = 24 * (-64 + 64) ∧ heckeTr 12 3 = 24 * (-1836 + 1236) := by
  decide +kernel

/-- **Spin 7 (weight 16)**: `24` times `1, −128, 6252`, the coefficients of `2.16.a.a`. -/
theorem spin_seven : heckeTr 14 1 = 24 * 1 ∧ heckeTr 14 2 = 24 * (-128) ∧ heckeTr 14 3 = 24 * 6252 := by
  decide +kernel

/-- The half-integer spins up to `13/2` vanish. -/
theorem odd_spins : ∀ n ∈ [7, 9, 11, 13], heckeTr n 1 = 0 ∧ heckeTr n 2 = 0 ∧ heckeTr n 3 = 0 := by
  decide +kernel

/-- **The half-steps of each norm add up to zero**: on the defining representation their average is the zero
matrix. -/
theorem sum_zero : ∀ p ∈ [(1 : ℤ), 2, 3],
    ((Hur.halfSteps p).map Hur.a).sum = 0 ∧ ((Hur.halfSteps p).map Hur.b).sum = 0 ∧
    ((Hur.halfSteps p).map Hur.c).sum = 0 ∧ ((Hur.halfSteps p).map Hur.d).sum = 0 := by
  decide +kernel

/-! ## The letters -/

/-- The letter of the half-step weight of norm `p` on the representation of spin `n/2` (`n` even): the mean
over the half-steps of the normalised character. -/
def letter (n : ℕ) (p : ℤ) : ℚ :=
  (heckeTr n p : ℚ) / (((n : ℚ) + 1) * ((Hur.halfSteps p).length : ℚ) * (p : ℚ) ^ (n / 2))

/-- **The first letters**: `1/63` and `−1/7` at spin 3 (norms 3 and 2); `−13/243` and `1/9` at spin 4. -/
theorem letter_values :
    letter 6 3 = 1 / 63 ∧ letter 6 2 = -1 / 7 ∧ letter 8 3 = -13 / 243 ∧ letter 8 2 = 1 / 9 := by
  unfold letter
  rw [spin_three.2.2, spin_three.2.1, spin_four.2.2, spin_four.2.1, Hur.length_three, Hur.length_two]
  norm_num

/-- The three values at `p = 3` that come from one newform satisfy `a_p² ≤ 4p^{n+1}`. -/
theorem ramanujan_checked :
    (heckeTr 6 3 / 24) ^ 2 ≤ 4 * 3 ^ 7 ∧ (heckeTr 8 3 / 24) ^ 2 ≤ 4 * 3 ^ 9 ∧
    (heckeTr 14 3 / 24) ^ 2 ≤ 4 * 3 ^ 15 := by
  decide +kernel

end YangMills.HalfStepLetters

#print axioms YangMills.HalfStepLetters.symTr_eq_hsum
#print axioms YangMills.HalfStepLetters.symTr_scale
#print axioms YangMills.HalfStepLetters.low_spins
#print axioms YangMills.HalfStepLetters.spin_three
#print axioms YangMills.HalfStepLetters.spin_six
#print axioms YangMills.HalfStepLetters.spin_seven
#print axioms YangMills.HalfStepLetters.sum_zero
#print axioms YangMills.HalfStepLetters.letter_values
#print axioms YangMills.HalfStepLetters.ramanujan_checked
