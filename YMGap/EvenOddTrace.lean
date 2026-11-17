import Mathlib
import YMGap.HolonomyTrace

/-!
# The even and the odd trace: sign, count, magnitude (2026-11-17)

## Where this comes from

Tom, 2026-11-17: "didn't we have the mass gap as a 2nd or 1st eigenvalue"; "it will be even odd trace and some
weight count sign magnitude that ensures it's positive"; "write it in".

The pieces were in three files (`TraceConcentration.lean`: `Z_sq_sub_Z_two_mul`, `exp_p_sub_one`;
`KreinPencil.lean`: the index and the swap; `HolonomyTrace.lean`, which lists the statistics sign of a letter as
missing) and in the mechanisms note §3.23(f). This file states them as one account, in two places where a trace
splits into an even and an odd part.

## 1. The swap of two copies

For a transfer step with eigenvalues `λ_i ≥ 0` and `Z n = Σ_i λ_iⁿ`: two copies of the system have partition
function `Z n ²`, and with the swap of the copies inserted the trace is `Z (2n)` (two sheets of period `n` joined
crosswise are one sheet of period `2n`). The trace on the swap-even part of two copies is `E`, on the swap-odd part
`O`:

  `Z n ² = E + O`,   `Z (2n) = E − O`.

* `evenTr`, `oddTr`, `even_add_odd`, `even_sub_odd`.
* **Sign.** `oddTr_eq`: `O = ½ Σ_{i ≠ j} λ_iⁿ λ_jⁿ`, a sum of products of eigenvalues, and every eigenvalue is
  nonnegative (for the Wilson theory that is reflection positivity). **`oddTr_nonneg`**: `0 ≤ O`.
  **`oddTr_lt_evenTr`**: `O < E`, because `E − O = Z (2n) > 0`.
* **Count.** The pair (vacuum, vacuum) is in the even part and in no term of the odd part.
  `top_le_even_sub_odd`: `λ₁^{2n} ≤ E − O`. `oddTr_le`: `O ≤ ½ (Z n ² − λ₁^{2n})`: the odd trace is at most half the
  trace of two copies with the vacuum pair removed. **`oddTr_ge`**: `λ₁^{2n} · s n ≤ O`, with `s n` the excited
  trace relative to the vacuum: the odd trace is at least the pairs (vacuum, excited state).
* **Magnitude.** `exp_p_eq`: `e^{p n} = (E + O)/(E − O)`; `exp_p_sub_one`: `e^{p n} − 1 = 2 O/(E − O)`;
  **`odd_div_even`**: `O / E = tanh (p n / 2)`, with `p n = 2 log Z n − log Z (2n)` the defect of doubling.
  `odd_div_even_nonneg`, `odd_div_even_lt_one`. So "the doubling defect is small" is "the odd trace is a small
  fraction of the even trace", exactly; and by `Spectrum.p_double_le` that fraction squares when the period is
  doubled.

## 2. The winding of a letter and its statistics

In the holonomy integral (`HolonomyTrace.lean`; hexagon:2611.00175, eq. (11)) a letter contributes to the winding
`n` with its weight raised to the power `n`, and with a sign: `+` for a bosonic letter at every winding, and
`(−1)^{n+1}` for a fermionic letter. So the letter function is

  `z n = z_B n − (−1)ⁿ z_F n`:   bosons plus fermions on the odd windings, bosons minus fermions on the even ones.

* `zs`, `zs_eq`, `zs_odd`, `zs_even`. **`zs_even_le`**: on an even winding the fermionic letters lower the letter
  function. `both`: all the letters counted as bosonic; `both_z`.
* **Magnitude.** **`abs_zs_le`**: `|z n| ≤ z_B n + z_F n` at every winding.
* **Sign.** **`one_sub_zs_pos`**: below the Hagedorn point of the bosonic count (`z_B n + z_F n < 1`) the factor
  `1 − z n` of the winding is positive, whatever the statistics. `confinedS`: the confined partition function with
  the signs; **`confinedS_pos`**, **`confinedS_le`**: it is positive, and at most the one with every letter counted
  as bosonic.
* **`dominated_of_dominatedS`**, `p_le_of_dominatedS`: a trace dominated by the confined holonomy integral with the
  signs is dominated by the bosonic one, so every statement of `HolonomyTrace.lean` holds for it (the doubling
  defect is at most `2B`).

## What this is not

* A bound on the magnitude. That the odd trace is a small fraction of the even one at one box is the input T8 of
  `PLAN.md`; nothing here proves it. The sign and the count are proved; the magnitude is the open statement.
* The Wilson partition functions as these traces in four directions (T6), or a swap of the chamber itself
  (`ChargeConjugation.lean` has the lattice half).
* Pure Yang–Mills has no fermionic letters; part 2 is stated for both statistics because the source is.
-/

set_option autoImplicit false

namespace YangMills.EvenOddTrace

open Finset YangMills.TraceConcentration YangMills.HolonomyTrace

/-! ## 1. The swap of two copies -/

section Swap

variable {ι : Type*} [Fintype ι] (S : Spectrum ι)

/-- The trace of the `n`-th power on the swap-even part of two copies. -/
noncomputable def evenTr (n : ℕ) : ℝ := (S.Z n ^ 2 + S.Z (2 * n)) / 2

/-- The trace of the `n`-th power on the swap-odd part of two copies. -/
noncomputable def oddTr (n : ℕ) : ℝ := (S.Z n ^ 2 - S.Z (2 * n)) / 2

/-- Two copies: the even trace plus the odd trace. -/
lemma even_add_odd (n : ℕ) : evenTr S n + oddTr S n = S.Z n ^ 2 := by
  unfold evenTr oddTr; ring

/-- Two copies with the swap inserted, one copy of twice the period: the even trace minus the odd trace. -/
lemma even_sub_odd (n : ℕ) : evenTr S n - oddTr S n = S.Z (2 * n) := by
  unfold evenTr oddTr; ring

/-- **Sign.** The odd trace is half the sum of `λ_iⁿ λ_jⁿ` over ordered pairs `i ≠ j`. -/
theorem oddTr_eq [DecidableEq ι] (n : ℕ) :
    oddTr S n = (∑ i, ∑ j ∈ univ.erase i, S.lam i ^ n * S.lam j ^ n) / 2 := by
  unfold oddTr; rw [S.Z_sq_sub_Z_two_mul]

/-- **Sign.** The odd trace is nonnegative. -/
theorem oddTr_nonneg (n : ℕ) : 0 ≤ oddTr S n := by
  have h := S.Z_sq_sub_Z_two_mul_nonneg n
  unfold oddTr; linarith

/-- The odd trace is strictly below the even trace: their difference is a partition function. -/
theorem oddTr_lt_evenTr (n : ℕ) : oddTr S n < evenTr S n := by
  have h := S.Z_pos (2 * n)
  have h' := even_sub_odd S n
  linarith

/-- The even trace is positive. -/
theorem evenTr_pos (n : ℕ) : 0 < evenTr S n :=
  lt_of_le_of_lt (oddTr_nonneg S n) (oddTr_lt_evenTr S n)

/-- **Count.** The vacuum pair is in the even part: `λ₁^{2n} ≤ E − O`. -/
theorem top_le_even_sub_odd (n : ℕ) : S.lam S.top ^ (2 * n) ≤ evenTr S n - oddTr S n := by
  rw [even_sub_odd]; exact S.top_pow_le_Z (2 * n)

/-- **Count.** The odd trace is at most half the trace of two copies with the vacuum pair removed. -/
theorem oddTr_le (n : ℕ) : oddTr S n ≤ (S.Z n ^ 2 - S.lam S.top ^ (2 * n)) / 2 := by
  have h := S.top_pow_le_Z (2 * n)
  unfold oddTr; linarith

/-- **Count.** The odd trace is at least the pairs (vacuum, excited state): `λ₁^{2n} · s n ≤ O`. -/
theorem oddTr_ge (n : ℕ) : S.lam S.top ^ (2 * n) * S.s n ≤ oddTr S n := by
  classical
  have hs := S.s_two_mul_le n
  have hpos : 0 < S.lam S.top ^ (2 * n) := pow_pos S.top_pos _
  have e1 : S.Z n ^ 2 = S.lam S.top ^ (2 * n) * (1 + S.s n) ^ 2 := by
    rw [S.Z_eq n, mul_pow, ← pow_mul, mul_comm n 2]
  have e2 : S.Z (2 * n) = S.lam S.top ^ (2 * n) * (1 + S.s (2 * n)) := S.Z_eq (2 * n)
  unfold oddTr
  rw [e1, e2]
  nlinarith [mul_le_mul_of_nonneg_left hs hpos.le]

/-- **Magnitude.** The exponential of the doubling defect is `(E + O)/(E − O)`. -/
theorem exp_p_eq (n : ℕ) :
    Real.exp (S.p n) = (evenTr S n + oddTr S n) / (evenTr S n - oddTr S n) := by
  rw [even_add_odd, even_sub_odd, S.exp_p]

/-- **Magnitude.** `e^{p n} − 1 = 2 O / (E − O)`: the odd trace over the swap-twisted trace. -/
theorem exp_p_sub_one (n : ℕ) :
    Real.exp (S.p n) - 1 = 2 * oddTr S n / (evenTr S n - oddTr S n) := by
  have hD : 0 < evenTr S n - oddTr S n := by rw [even_sub_odd]; exact S.Z_pos _
  rw [exp_p_eq, div_sub_one hD.ne']
  congr 1; ring

/-- **Magnitude.** The odd trace as a fraction of the even trace is `tanh` of half the doubling defect. -/
theorem odd_div_even (n : ℕ) : oddTr S n / evenTr S n = Real.tanh (S.p n / 2) := by
  have hD : 0 < evenTr S n - oddTr S n := by rw [even_sub_odd]; exact S.Z_pos _
  have hE : 0 < evenTr S n := evenTr_pos S n
  have ha0 : 0 < Real.exp (S.p n / 2) := Real.exp_pos _
  have hsq : Real.exp (S.p n / 2) ^ 2 = (evenTr S n + oddTr S n) / (evenTr S n - oddTr S n) := by
    rw [← exp_p_eq, sq, ← Real.exp_add]; congr 1; ring
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  generalize Real.exp (S.p n / 2) = a at ha0 hsq
  have h1 : (a - a⁻¹) / 2 / ((a + a⁻¹) / 2) = (a ^ 2 - 1) / (a ^ 2 + 1) := by
    field_simp
  rw [h1, hsq]
  have hne : evenTr S n - oddTr S n ≠ 0 := hD.ne'
  rw [div_sub_one hne, div_add_one hne, div_div_div_cancel_right₀ hne]
  rw [div_eq_div_iff hE.ne' (by linarith)]
  ring

/-- The fraction is nonnegative. -/
theorem odd_div_even_nonneg (n : ℕ) : 0 ≤ oddTr S n / evenTr S n :=
  div_nonneg (oddTr_nonneg S n) (evenTr_pos S n).le

/-- The fraction is below one. -/
theorem odd_div_even_lt_one (n : ℕ) : oddTr S n / evenTr S n < 1 :=
  (div_lt_one (evenTr_pos S n)).mpr (oddTr_lt_evenTr S n)

end Swap

/-! ## 2. The winding of a letter and its statistics -/

section Statistics

variable {α β : Type*} [Fintype α] [Fintype β] (LB : Letters α) (LF : Letters β)

/-- The letter function with statistics: bosonic letters at every winding, fermionic letters with the sign
`(−1)^{n+1}`. -/
def zs (n : ℕ) : ℝ := LB.z n - (-1) ^ n * LF.z n

/-- The sign of a fermionic letter at the winding `n` is `(−1)^{n+1}`. -/
lemma zs_eq (n : ℕ) : zs LB LF n = LB.z n + (-1) ^ (n + 1) * LF.z n := by
  unfold zs; rw [pow_succ]; ring

/-- On an odd winding the two statistics add. -/
lemma zs_odd {n : ℕ} (hn : Odd n) : zs LB LF n = LB.z n + LF.z n := by
  unfold zs; rw [hn.neg_one_pow]; ring

/-- On an even winding the fermionic letters are subtracted. -/
lemma zs_even {n : ℕ} (hn : Even n) : zs LB LF n = LB.z n - LF.z n := by
  unfold zs; rw [hn.neg_one_pow]; ring

/-- On an even winding the fermionic letters lower the letter function. -/
theorem zs_even_le {n : ℕ} (hn : Even n) : zs LB LF n ≤ LB.z n := by
  rw [zs_even LB LF hn]; linarith [LF.z_nonneg n]

/-- All the letters counted as bosonic. -/
def both : Letters (α ⊕ β) where
  x := Sum.elim LB.x LF.x
  nonneg := by
    rintro (a | b)
    · exact LB.nonneg a
    · exact LF.nonneg b

lemma both_z (n : ℕ) : (both LB LF).z n = LB.z n + LF.z n := by
  unfold Letters.z both
  rw [Fintype.sum_sum_type]
  simp

/-- **Magnitude.** At every winding the letter function with statistics is at most the bosonic count, in absolute
value. -/
theorem abs_zs_le (n : ℕ) : |zs LB LF n| ≤ (both LB LF).z n := by
  rw [both_z, abs_le]
  rcases Nat.even_or_odd n with hn | hn
  · rw [zs_even LB LF hn]; constructor <;> linarith [LB.z_nonneg n, LF.z_nonneg n]
  · rw [zs_odd LB LF hn]; constructor <;> linarith [LB.z_nonneg n, LF.z_nonneg n]

/-- **Sign.** Below the Hagedorn point of the bosonic count the factor of the winding is positive. -/
theorem one_sub_zs_pos {n : ℕ} (hz : (both LB LF).z n < 1) : 0 < 1 - zs LB LF n := by
  have h := (abs_le.mp (abs_zs_le LB LF n)).2
  linarith

/-- The confined partition function with the statistics signs, at time period `n`, with the first `K` windings. -/
noncomputable def confinedS (K n : ℕ) : ℝ := ∏ k ∈ range K, (1 - zs LB LF ((k + 1) * n))⁻¹

/-- **Sign.** The confined partition function with the signs is positive. -/
theorem confinedS_pos (K n : ℕ) (hz : (both LB LF).z n < 1) : 0 < confinedS LB LF K n :=
  Finset.prod_pos fun k _ =>
    inv_pos.mpr (one_sub_zs_pos LB LF ((both LB LF).z_winding_le n k hz).2)

/-- It is at most the confined partition function with every letter counted as bosonic. -/
theorem confinedS_le (K n : ℕ) (hz : (both LB LF).z n < 1) :
    confinedS LB LF K n ≤ (both LB LF).confined K n := by
  unfold confinedS Letters.confined
  refine Finset.prod_le_prod (fun k _ => ?_) (fun k _ => ?_)
  · exact (inv_pos.mpr (one_sub_zs_pos LB LF ((both LB LF).z_winding_le n k hz).2)).le
  · have h1 := ((both LB LF).z_winding_le n k hz).2
    have h2 := (abs_le.mp (abs_zs_le LB LF ((k + 1) * n))).2
    exact inv_anti₀ (by linarith) (by linarith)

variable {ι : Type*} [Fintype ι] (S : Spectrum ι)

/-- The trace of a spectrum is dominated by the confined holonomy integral with the statistics signs. -/
def DominatedS (n K : ℕ) : Prop := S.Z n ≤ S.lam S.top ^ n * confinedS LB LF K n

/-- A trace dominated with the signs is dominated with every letter counted as bosonic. -/
theorem dominated_of_dominatedS {n K : ℕ} (hz : (both LB LF).z n < 1) (h : DominatedS LB LF S n K) :
    Dominated (both LB LF) S n K :=
  le_trans h (mul_le_mul_of_nonneg_left (confinedS_le LB LF K n hz) (pow_pos S.top_pos n).le)

/-- So the doubling defect is at most `2B`, with `B` of the bosonic count. -/
theorem p_le_of_dominatedS {n K : ℕ} (hz : (both LB LF).z n < 1) (h : DominatedS LB LF S n K) :
    S.p n ≤ 2 * (both LB LF).B n :=
  p_le_of_dominated (both LB LF) S hz (dominated_of_dominatedS LB LF S hz h)

end Statistics

end YangMills.EvenOddTrace

#print axioms YangMills.EvenOddTrace.oddTr_nonneg
#print axioms YangMills.EvenOddTrace.oddTr_ge
#print axioms YangMills.EvenOddTrace.odd_div_even
#print axioms YangMills.EvenOddTrace.abs_zs_le
#print axioms YangMills.EvenOddTrace.confinedS_le
#print axioms YangMills.EvenOddTrace.p_le_of_dominatedS
