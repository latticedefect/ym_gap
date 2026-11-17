import Mathlib
import YMGap.TraceConcentration

/-!
# Copies, winding, and why a prime cannot be folded (2026-11-16)

## Where this comes from

Tom, 2026-11-16: "could the increase in dimensions be the winding number around the torus"; "and primes you can't
fold and flip them".

For a transfer step with eigenvalues `λ_i`, `Z n = Σ_i λ_iⁿ` is the partition function with time period `n`
(`YMGap/TraceConcentration.lean`). `k` copies of the theory have `k` times the dimension and partition function
`(Z n)^k`: a sum over configurations of the `k` copies, each copy in one eigenstate. Inserting the cyclic swap of
the copies into the trace keeps only the configurations it fixes, and those are the constant ones: the result is
`Z (k n)`, one copy wound `k` times round the time circle. The case `k = 2` is the swap of two copies
(`Spectrum.Z_sq_sub_Z_two_mul`, the area form of `YMGap/KreinPencil.lean`, the doubling defect).

## What is here

**Copies and winding** (configurations `x : ZMod k → ι`).

* `weight S n x = Π_j λ_{x j}ⁿ`, `turn m x` (the swap applied `m` times), `weight_turn`.
* **`copies_trace`**: `Σ_x weight = (Z n)^k`: `k` copies.
* **`winding_trace`**: `Σ_{x fixed by the swap} weight = Z (k n)`: `k` copies with the cyclic swap are one copy
  with winding number `k`.
* `copies_sub_winding`, **`winding_le_copies`**: the difference is the sum over the configurations the swap moves,
  so `Z (k n) ≤ (Z n)^k` (for `k = 2`, `Spectrum.Z_two_mul_le_sq`).

**Folds.** A fold is a configuration fixed by a nontrivial power of the swap: it repeats with a shorter period.

* **`prime_no_fold`**: for prime `k`, a configuration fixed by any nontrivial power of the swap is constant. A
  prime winding has no folds.
* `composite_fold`: for `k = 4` the configuration `(a, b, a, b)` is fixed by two steps and is not constant.

**Flips** (the reversal of the order of the copies; `k = 2, 3, 4` as pairs, triples and quadruples).

* **`flip_two`**: `Z (2n)`. **`flip_three`**: `Z n · Z (2n)`. **`flip_four`**: `Z (2n)²`.
  An even number of copies folds completely under the flip; an odd number leaves the middle copy alone. The only
  prime that folds and flips completely is `2`.

## The same statements in rh-lean

rh-lean (`intake/raw/plans_2026-11-16/modular_bootstrap/Winding.lean`, namespace `RH.Bootstrap.Winding`, read on
2026-11-16) has the winding statements for the prime loops of its kernel. This file cannot import them; it proves
the corresponding identities for the finite spectrum of a transfer step.

| rh-lean | what it says there | here |
|---|---|---|
| `winding_mul` | `k` windings on rung `D` are one winding on rung `kD` | `winding_trace`: `k` copies with the cyclic swap are `Z (k n)` |
| `winding_rung`, `loop_boltzmann` | the `k`-th winding of a prime's loop is `p^{−k/2} cos(kτ log p)`, weight `e^{−½ k log p}`: energy `k log p` at inverse temperature `½` | `weight`: `Π_j λ_{x j}ⁿ`, with `λ = e^{−E}` and `n` the time period |
| `prime_not_winding` | a prime is not a `k`-th power for `k ≥ 2` | `prime_no_fold`: for prime `k` a configuration fixed by a nontrivial power of the swap is constant |
| `kerrRung_winding`, `kerrRung_pow` | the rung of `p` at winding `k` is `p^k + 1` | (no counterpart; the dimension here is the number of copies) |

The two are not the same statement: rh-lean winds a prime's loop and the winding multiplies the rung; here the
winding multiplies the time period of a trace and is compared with copies of the theory. They share the identity
`(x^n)^k = x^{kn}` and the role of primes as the windings with no shorter period.

## What is not here

* The flipped trace for general `k` (`Z (2n)^{k/2}` for even `k`, `Z n · Z (2n)^{(k−1)/2}` for odd `k`).
* For prime `k`, that `(Z n)^k − Z (k n)` is `k` times a sum over orbits (for integer traces, Fermat's little
  theorem `Tr(A)^p ≡ Tr(A^p) mod p`). `copies_sub_winding` and `prime_no_fold` are its two ingredients.
* Any statement that the dimensions `8, 16, 24` of the thesis's cascade are winding numbers. That reading is Tom's
  proposal; this file proves the identity it rests on, for a finite spectrum.
-/

set_option autoImplicit false

namespace YangMills.WindingCopies

open YangMills.TraceConcentration Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Spectrum ι)

/-! ### Copies and winding -/

section Cyclic

variable {k : ℕ} [NeZero k]

/-- The weight of a configuration of `k` copies at time period `n`: copy `j` is in the eigenstate `x j`. -/
noncomputable def weight (n : ℕ) (x : ZMod k → ι) : ℝ := ∏ j, S.lam (x j) ^ n

/-- The cyclic swap of the copies, applied `m` times. -/
def turn (m : ZMod k) (x : ZMod k → ι) : ZMod k → ι := fun j => x (j + m)

omit [DecidableEq ι] in
lemma weight_nonneg (n : ℕ) (x : ZMod k → ι) : 0 ≤ weight S n x :=
  Finset.prod_nonneg fun _ _ => pow_nonneg (S.nonneg _) n

omit [DecidableEq ι] in
/-- The weight does not change under the swap. -/
lemma weight_turn (n : ℕ) (m : ZMod k) (x : ZMod k → ι) : weight S n (turn m x) = weight S n x :=
  Fintype.prod_equiv (Equiv.addRight m) _ _ fun _ => rfl

omit [DecidableEq ι] in
/-- **`k` copies**: the sum over all configurations is `(Z n)^k`. -/
theorem copies_trace (n : ℕ) : ∑ x : ZMod k → ι, weight S n x = S.Z n ^ k := by
  unfold weight Spectrum.Z
  rw [← Fintype.prod_sum (fun (_ : ZMod k) (i : ι) => S.lam i ^ n), Finset.prod_const, Finset.card_univ,
    ZMod.card]

omit [Fintype ι] [DecidableEq ι] [NeZero k] in
lemma turn_fixed_mul (m : ZMod k) (x : ZMod k → ι) (h : turn m x = x) (a : ZMod k) (c : ℕ) :
    x (a + c * m) = x a := by
  induction c with
  | zero => simp
  | succ c ih =>
    have h1 := congrFun h (a + c * m)
    simp only [turn] at h1
    rw [show a + ((c + 1 : ℕ) : ZMod k) * m = a + c * m + m by push_cast; ring, h1, ih]

omit [Fintype ι] [DecidableEq ι] in
/-- The swap fixes exactly the constant configurations. -/
theorem turn_one_fixed_iff (x : ZMod k → ι) : turn 1 x = x ↔ ∀ j, x j = x 0 := by
  constructor
  · intro h j
    have h1 := turn_fixed_mul 1 x h 0 j.val
    rwa [ZMod.natCast_zmod_val, mul_one, zero_add] at h1
  · intro h
    funext j
    simp only [turn]
    rw [h (j + 1), h j]

/-- **`k` copies with the cyclic swap are one copy with winding number `k`**: the sum over the configurations
fixed by the swap is `Z (k n)`. -/
theorem winding_trace (n : ℕ) :
    ∑ x : ZMod k → ι, (if turn (1 : ZMod k) x = x then weight S n x else 0) = S.Z (k * n) := by
  rw [← Finset.sum_filter]
  have hf : (univ.filter fun x : ZMod k → ι => turn 1 x = x) =
      univ.image (fun i : ι => fun _ : ZMod k => i) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image, turn_one_fixed_iff]
    constructor
    · intro h
      exact ⟨x 0, funext fun j => (h j).symm⟩
    · rintro ⟨i, rfl⟩ j
      rfl
  rw [hf, Finset.sum_image (fun i _ i' _ h => congrFun h 0)]
  unfold weight Spectrum.Z
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.prod_const, Finset.card_univ, ZMod.card, ← pow_mul, mul_comm]

/-- The difference between `k` copies and winding `k` is the sum over the configurations the swap moves. -/
theorem copies_sub_winding (n : ℕ) :
    S.Z n ^ k - S.Z (k * n) =
      ∑ x : ZMod k → ι, (if turn (1 : ZMod k) x = x then 0 else weight S n x) := by
  rw [← copies_trace S n (k := k), ← winding_trace S n (k := k), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- **Winding `k` is at most `k` copies**: `Z (k n) ≤ (Z n)^k`. -/
theorem winding_le_copies (n : ℕ) : S.Z (k * n) ≤ S.Z n ^ k := by
  have h := copies_sub_winding S n (k := k)
  have h0 : 0 ≤ ∑ x : ZMod k → ι, (if turn (1 : ZMod k) x = x then 0 else weight S n x) :=
    Finset.sum_nonneg fun x _ => by
      split_ifs
      · exact le_refl _
      · exact weight_nonneg S n x
  linarith

/-! ### Folds -/

omit [Fintype ι] [DecidableEq ι] in
/-- **A prime winding has no folds**: for prime `k`, a configuration fixed by a nontrivial power of the swap is
constant. -/
theorem prime_no_fold (hk : k.Prime) (m : ZMod k) (hm : m ≠ 0) (x : ZMod k → ι) (h : turn m x = x) :
    ∀ j, x j = x 0 := by
  haveI : Fact k.Prime := ⟨hk⟩
  intro j
  have h1 := turn_fixed_mul m x h 0 (j * m⁻¹).val
  rwa [ZMod.natCast_zmod_val, zero_add, mul_assoc, inv_mul_cancel₀ hm, mul_one] at h1

end Cyclic

/-- A composite winding has folds: for `k = 4` the configuration `(a, b, a, b)` is fixed by two steps of the swap
and is not constant. -/
theorem composite_fold :
    ∃ x : ZMod 4 → Bool, turn (2 : ZMod 4) x = x ∧ x 0 ≠ x 1 :=
  ⟨fun j => decide (j = 0 ∨ j = 2), by decide, by decide⟩

/-! ### Flips -/

/-- **Two copies, flipped**: `Z (2n)`. The flip of two copies is the swap. -/
theorem flip_two (n : ℕ) :
    ∑ p : ι × ι, (if p.1 = p.2 then S.lam p.1 ^ n * S.lam p.2 ^ n else 0) = S.Z (2 * n) := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Spectrum.Z]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- **Three copies, flipped**: `Z n · Z (2n)`. The middle copy is left alone. -/
theorem flip_three (n : ℕ) :
    ∑ p : ι × ι × ι, (if p.1 = p.2.2 then S.lam p.1 ^ n * S.lam p.2.1 ^ n * S.lam p.2.2 ^ n else 0) =
      S.Z n * S.Z (2 * n) := by
  simp only [Fintype.sum_prod_type, Finset.sum_ite_eq, Finset.mem_univ, if_true, Spectrum.Z]
  rw [mul_comm, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- **Four copies, flipped**: `Z (2n)²`. Every copy has a partner. -/
theorem flip_four (n : ℕ) :
    ∑ p : ι × ι × ι × ι, (if p.1 = p.2.2.2 then
        (if p.2.1 = p.2.2.1 then
          S.lam p.1 ^ n * S.lam p.2.1 ^ n * S.lam p.2.2.1 ^ n * S.lam p.2.2.2 ^ n else 0) else 0) =
      S.Z (2 * n) ^ 2 := by
  simp only [Fintype.sum_prod_type, Finset.sum_ite_eq, Finset.mem_univ, if_true, Spectrum.Z]
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

end YangMills.WindingCopies
