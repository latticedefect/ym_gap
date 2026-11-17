import Mathlib
import YMGap.TraceFamily

/-!
# Concentration of a trace with countably many eigenvalues (2026-11-17)

`YMGap/TraceConcentration.lean` for a spectrum that need not be finite (plan step T4). A transfer operator of a
lattice theory with continuous spins is positive and trace class, with countably many eigenvalues; here they are
any nonnegative family `λ : ι → ℝ` with a largest element `λ_top > 0` and `Σ λ_i < ∞` (`Summable λ`, the trace
class condition). Then `λ_i ^ n` is summable for every `n ≥ 1` (`summable_pow`), and

  `Z n = Σ' i, λ_i ^ n`,   `p n = 2 log Z n − log Z (2n)`,   `s n = Z n / λ_top ^ n − 1`.

## What is here

* `CSpectrum.summable_pow`: summability of `λ ^ n` for `n ≥ 1`, from summability of `λ`.
* **`CSpectrum.p_nonneg`**, **`CSpectrum.p_double_le`**: for every `n`, `p n ≥ 0`, and `p n ≤ 1/4` gives
  `p (2n) ≤ 4 (p n)²`. For `n ≥ 1` these are the proofs of `TraceConcentration.lean` with `tsum` in place of the
  finite sum. At `n = 0`, `Z 0 = Σ' i, 1` is the number of eigenvalues if there are finitely many and `0` (the
  junk value of a divergent `tsum`) otherwise, `p 0 = log Z 0`, and the statements hold because `Z 0` is `0`, `1`
  or at least `2` and `log 2 > 1/4` (`Z_zero_cases`).
* **`CSpectrum.ratio_pow_le`**: for `n ≥ 1` and `p n ≤ 1/4`, every other eigenvalue has `(λ_j / λ_top) ^ n ≤ 2 p n`.
  The condition `n ≥ 1` cannot be dropped: with infinitely many eigenvalues `p 0 = 0`.
* `CSpectrum.one_add_s_le_exp`, `CSpectrum.s_two_mul_le`: the intermediate inequalities, for `n ≥ 1`.
* `CSpectrum.concentrates`: the interface `TraceFamily.Concentrates`.
* **`positivity_of_ctraces`**, **`gap_of_ctraces`**: `YMGap/TraceFamily.lean`'s `positivity_of_traces` and
  `gap_of_traces` for two families of countable spectra.

## What this is not

The eigenvalues are given as numbers. No operator appears: that a positive trace-class operator has such a
spectrum, with `Tr Kⁿ = Σ' λ_iⁿ`, and that the Wilson tori are traces of transfer operators in two directions
(plan steps T5, T6), are not here.
-/

set_option autoImplicit false

namespace YangMills.TraceCountable

open YangMills.TraceDoubling YangMills.TraceFamily

/-- `Σ' c_i² ≤ (Σ' c_i)²` for a nonnegative summable family. -/
lemma tsum_sq_le_sq_tsum {ι : Type*} (c : ι → ℝ) (h0 : ∀ i, 0 ≤ c i) (hc : Summable c)
    (hc2 : Summable fun i => c i ^ 2) : ∑' i, c i ^ 2 ≤ (∑' i, c i) ^ 2 := by
  have hle : ∀ i, c i ≤ ∑' j, c j := fun i => hc.le_tsum i (fun j _ => h0 j)
  calc ∑' i, c i ^ 2 ≤ ∑' i, c i * ∑' j, c j :=
        hc2.tsum_le_tsum (fun i => by rw [sq]; exact mul_le_mul_of_nonneg_left (hle i) (h0 i))
          (hc.mul_right _)
    _ = (∑' i, c i) ^ 2 := by rw [tsum_mul_right, sq]

/-- A summable nonnegative spectrum with a largest positive element. -/
structure CSpectrum (ι : Type*) where
  lam : ι → ℝ
  nonneg : ∀ i, 0 ≤ lam i
  top : ι
  top_pos : 0 < lam top
  le_top : ∀ i, lam i ≤ lam top
  summable : Summable lam

namespace CSpectrum

variable {ι : Type*} (S : CSpectrum ι)

/-- The partition function with time period `n`: the trace of the `n`-th power. -/
noncomputable def Z (n : ℕ) : ℝ := ∑' i, S.lam i ^ n

/-- The defect of doubling the period. -/
noncomputable def p (n : ℕ) : ℝ := 2 * Real.log (S.Z n) - Real.log (S.Z (2 * n))

/-- The excited trace relative to the largest eigenvalue. -/
noncomputable def s (n : ℕ) : ℝ := S.Z n / S.lam S.top ^ n - 1

/-- `λ ^ n` is summable for `n ≥ 1`. -/
lemma summable_pow {n : ℕ} (hn : 1 ≤ n) : Summable fun i => S.lam i ^ n := by
  refine Summable.of_nonneg_of_le (fun i => pow_nonneg (S.nonneg i) n) (fun i => ?_)
    (S.summable.mul_left (S.lam S.top ^ (n - 1)))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ, Nat.add_sub_cancel]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (S.nonneg i) (S.le_top i) m) (S.nonneg i)

lemma summable_sq {n : ℕ} (hn : 1 ≤ n) : Summable fun i => (S.lam i ^ n) ^ 2 :=
  (S.summable_pow (n := 2 * n) (by omega)).congr fun i => by rw [← pow_mul, mul_comm]

lemma top_pow_le_Z {n : ℕ} (hn : 1 ≤ n) : S.lam S.top ^ n ≤ S.Z n :=
  (S.summable_pow hn).le_tsum S.top (fun j _ => pow_nonneg (S.nonneg j) n)

lemma Z_pos {n : ℕ} (hn : 1 ≤ n) : 0 < S.Z n :=
  lt_of_lt_of_le (pow_pos S.top_pos n) (S.top_pow_le_Z hn)

lemma Z_two_mul (n : ℕ) : S.Z (2 * n) = ∑' i, (S.lam i ^ n) ^ 2 := by
  unfold Z
  exact tsum_congr fun i => by rw [← pow_mul, mul_comm]

lemma Z_two_mul_le_sq {n : ℕ} (hn : 1 ≤ n) : S.Z (2 * n) ≤ S.Z n ^ 2 := by
  rw [S.Z_two_mul]
  exact tsum_sq_le_sq_tsum _ (fun i => pow_nonneg (S.nonneg i) n) (S.summable_pow hn) (S.summable_sq hn)

lemma Z_two_mul_le_top {n : ℕ} (hn : 1 ≤ n) : S.Z (2 * n) ≤ S.lam S.top ^ n * S.Z n := by
  rw [S.Z_two_mul]
  unfold Z
  rw [← tsum_mul_left]
  refine (S.summable_sq hn).tsum_le_tsum (fun i => ?_) ((S.summable_pow hn).mul_left _)
  rw [sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (S.nonneg i) (S.le_top i) n) (pow_nonneg (S.nonneg i) n)

lemma exp_p {n : ℕ} (hn : 1 ≤ n) : Real.exp (S.p n) = S.Z n ^ 2 / S.Z (2 * n) := by
  unfold p
  rw [Real.exp_sub, Real.exp_log (S.Z_pos (by omega)), two_mul, Real.exp_add, Real.exp_log (S.Z_pos hn), sq]

lemma p_nonneg_of_one_le {n : ℕ} (hn : 1 ≤ n) : 0 ≤ S.p n := by
  have h : 1 ≤ Real.exp (S.p n) := by
    rw [S.exp_p hn, le_div_iff₀ (S.Z_pos (by omega)), one_mul]
    exact S.Z_two_mul_le_sq hn
  by_contra hneg
  rw [not_le] at hneg
  have h2 := Real.exp_lt_exp.mpr hneg
  rw [Real.exp_zero] at h2
  linarith

lemma s_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ S.s n := by
  unfold s
  rw [sub_nonneg, le_div_iff₀ (pow_pos S.top_pos n), one_mul]
  exact S.top_pow_le_Z hn

/-- **The defect bounds the excited trace**: `1 + s n ≤ exp (p n)`, for `n ≥ 1`. -/
theorem one_add_s_le_exp {n : ℕ} (hn : 1 ≤ n) : 1 + S.s n ≤ Real.exp (S.p n) := by
  have ha := pow_pos S.top_pos n
  have hZ := S.Z_pos hn
  have hZ2 := S.Z_pos (n := 2 * n) (by omega)
  unfold s
  rw [S.exp_p hn, add_sub_cancel, div_le_div_iff₀ ha hZ2]
  have h := S.Z_two_mul_le_top hn
  nlinarith [mul_le_mul_of_nonneg_left h hZ.le]

lemma s_le {n : ℕ} (hn : 1 ≤ n) : S.s n ≤ S.p n * Real.exp (S.p n) := by
  have h1 := S.one_add_s_le_exp hn
  have h2 := TraceConcentration.exp_sub_one_le (S.p n)
  linarith

lemma Z_eq (n : ℕ) : S.Z n = S.lam S.top ^ n * (1 + S.s n) := by
  have ha := pow_pos S.top_pos n
  unfold s
  field_simp
  ring

/-- **Every other eigenvalue is small relative to the largest**, when the defect at a period `n ≥ 1` is small. -/
theorem ratio_pow_le {n : ℕ} (hn : 1 ≤ n) (hp : S.p n ≤ 1 / 4) (j : ι) (hj : j ≠ S.top) :
    (S.lam j / S.lam S.top) ^ n ≤ 2 * S.p n := by
  classical
  have ha := pow_pos S.top_pos n
  have hpair : S.lam S.top ^ n + S.lam j ^ n ≤ S.Z n := by
    have h := (S.summable_pow hn).sum_le_tsum ({S.top, j} : Finset ι)
      (fun i _ => pow_nonneg (S.nonneg i) n)
    rw [Finset.sum_pair (Ne.symm hj)] at h
    exact h
  have h1 : (S.lam j / S.lam S.top) ^ n ≤ S.s n := by
    unfold s
    rw [div_pow, le_sub_iff_add_le, div_add_one ha.ne', div_le_div_iff_of_pos_right ha]
    linarith
  have h2 := S.s_le hn
  have h3 := TraceConcentration.Spectrum.mul_exp_le_two_mul (S.p_nonneg_of_one_le hn) hp
  linarith

/-- The excited trace squares (at least) when the period is doubled, for `n ≥ 1`. -/
theorem s_two_mul_le {n : ℕ} (hn : 1 ≤ n) : S.s (2 * n) ≤ S.s n ^ 2 := by
  classical
  have ha := pow_pos S.top_pos n
  have ha2 : S.lam S.top ^ (2 * n) = (S.lam S.top ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
  set c : ι → ℝ := fun i => if i = S.top then 0 else S.lam i ^ n with hc_def
  have hc0 : ∀ i, 0 ≤ c i := fun i => by
    simp only [hc_def]; split_ifs
    · exact le_rfl
    · exact pow_nonneg (S.nonneg i) n
  have hcb : ∀ i, c i ≤ S.lam i ^ n := fun i => by
    simp only [hc_def]; split_ifs
    · exact pow_nonneg (S.nonneg i) n
    · exact le_rfl
  have hc : Summable c := Summable.of_nonneg_of_le hc0 hcb (S.summable_pow hn)
  have hc2 : Summable fun i => c i ^ 2 :=
    Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => pow_le_pow_left₀ (hc0 i) (hcb i) 2)
      (S.summable_sq hn)
  have hsplit1 : S.Z n = S.lam S.top ^ n + ∑' i, c i := by
    unfold Z
    exact (S.summable_pow hn).tsum_eq_add_tsum_ite S.top
  have hsplit2 : S.Z (2 * n) = (S.lam S.top ^ n) ^ 2 + ∑' i, c i ^ 2 := by
    rw [S.Z_two_mul, (S.summable_sq hn).tsum_eq_add_tsum_ite S.top]
    congr 1
    refine tsum_congr fun i => ?_
    simp only [hc_def]
    split_ifs <;> simp
  have hsq := tsum_sq_le_sq_tsum c hc0 hc hc2
  have h1 : S.s (2 * n) = (∑' i, c i ^ 2) / (S.lam S.top ^ n) ^ 2 := by
    unfold s
    rw [hsplit2, ha2]
    field_simp
    ring
  have h2 : S.s n = (∑' i, c i) / S.lam S.top ^ n := by
    unfold s
    rw [hsplit1]
    field_simp
    ring
  rw [h1, h2, div_pow]
  exact div_le_div_of_nonneg_right hsq (sq_nonneg _)

lemma p_double_le_of_one_le {n : ℕ} (hn : 1 ≤ n) (hp : S.p n ≤ 1 / 4) : S.p (2 * n) ≤ 4 * S.p n ^ 2 := by
  have hp0 := S.p_nonneg_of_one_le hn
  have hs0 := S.s_nonneg (n := 2 * n) (by omega)
  have h1 : Real.exp (S.p (2 * n)) ≤ (1 + S.s (2 * n)) ^ 2 := by
    rw [S.exp_p (by omega), S.Z_eq (2 * n), div_le_iff₀ (S.Z_pos (by omega))]
    have htop := S.top_pow_le_Z (n := 2 * (2 * n)) (by omega)
    have e : S.lam S.top ^ (2 * (2 * n)) = (S.lam S.top ^ (2 * n)) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [e] at htop
    have hnn : 0 ≤ (1 + S.s (2 * n)) ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left htop hnn]
  have h2 : S.p (2 * n) ≤ 2 * S.s (2 * n) := by
    have hlog := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp, Real.log_pow] at hlog
    have hl := Real.log_le_sub_one_of_pos (show 0 < 1 + S.s (2 * n) by linarith)
    push_cast at hlog
    linarith
  have h3 := S.s_two_mul_le hn
  have h4 := S.s_le hn
  have h5 := S.s_nonneg hn
  have hE : Real.exp (S.p n) ^ 2 ≤ 2 := by
    rw [sq, ← Real.exp_add]
    calc Real.exp (S.p n + S.p n) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 2 := TraceConcentration.exp_half_le_two
  have h6 : S.s n ^ 2 ≤ (S.p n * Real.exp (S.p n)) ^ 2 := pow_le_pow_left₀ h5 h4 2
  have h7 : (S.p n * Real.exp (S.p n)) ^ 2 ≤ 2 * S.p n ^ 2 := by
    rw [mul_pow]
    nlinarith [sq_nonneg (S.p n)]
  linarith

/-! ### Period zero -/

/-- `Z 0 = Σ' i, 1` is `0` (infinitely many eigenvalues: the divergent `tsum`), `1` (one eigenvalue), or at least
`2`. -/
lemma Z_zero_cases : S.Z 0 = 0 ∨ S.Z 0 = 1 ∨ 2 ≤ S.Z 0 := by
  classical
  have e : S.Z 0 = ∑' _ : ι, (1 : ℝ) := by unfold Z; simp only [pow_zero]
  rw [e]
  by_cases hu : ∃ j, j ≠ S.top
  · obtain ⟨j, hj⟩ := hu
    by_cases hs : Summable fun _ : ι => (1 : ℝ)
    · right; right
      have h := hs.sum_le_tsum ({S.top, j} : Finset ι) (fun _ _ => zero_le_one)
      rw [Finset.sum_pair (Ne.symm hj)] at h
      linarith
    · left; exact tsum_eq_zero_of_not_summable hs
  · right; left
    simp only [ne_eq, not_exists, not_not] at hu
    rw [tsum_eq_single S.top (fun b hb => absurd (hu b) hb)]

lemma p_zero : S.p 0 = Real.log (S.Z 0) := by
  unfold p; rw [mul_zero]; ring

lemma p_zero_nonneg : 0 ≤ S.p 0 := by
  rw [p_zero]
  rcases S.Z_zero_cases with h | h | h
  · rw [h, Real.log_zero]
  · rw [h, Real.log_one]
  · exact Real.log_nonneg (by linarith)

lemma p_zero_eq_zero (hp : S.p 0 ≤ 1 / 4) : S.p 0 = 0 := by
  rw [p_zero] at hp ⊢
  rcases S.Z_zero_cases with h | h | h
  · rw [h, Real.log_zero]
  · rw [h, Real.log_one]
  · have h2 : Real.log 2 ≤ Real.log (S.Z 0) := Real.log_le_log (by norm_num) h
    have := Real.log_two_gt_d9
    linarith

/-! ### Every period -/

/-- **The defect is nonnegative**, at every period. -/
theorem p_nonneg (n : ℕ) : 0 ≤ S.p n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; exact S.p_zero_nonneg
  · exact S.p_nonneg_of_one_le h

/-- **The defect squares when the period is doubled**, once it is at most `1/4`, at every period. -/
theorem p_double_le (n : ℕ) (hp : S.p n ≤ 1 / 4) : S.p (2 * n) ≤ 4 * S.p n ^ 2 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    rw [mul_zero, S.p_zero_eq_zero hp]
    norm_num
  · exact S.p_double_le_of_one_le h hp

/-- A countable spectrum feeds the interface of `YMGap/TraceFamily.lean`. -/
theorem concentrates : Concentrates S.Z :=
  ⟨S.p_nonneg, S.p_double_le⟩

end CSpectrum

/-- **A trace in both directions with countably many eigenvalues satisfies `Positivity`.** -/
theorem positivity_of_ctraces {ι ι' : ℕ → Type*} (S : ∀ w, CSpectrum (ι w)) (S' : ∀ n, CSpectrum (ι' n))
    (Z : ℕ → ℕ → ℝ) (hZ : ∀ n w, Z n w = (S w).Z n) (hZ' : ∀ n w, Z n w = (S' n).Z w) :
    Positivity (fun n w => Real.log (Z n w)) := by
  refine positivity_of_concentrates Z (fun w => ?_) (fun n => ?_)
  · have e : (fun n => Z n w) = (S w).Z := funext fun n => hZ n w
    rw [e]; exact (S w).concentrates
  · have e : (fun w => Z n w) = (S' n).Z := funext fun w => hZ' n w
    rw [e]; exact (S' n).concentrates

/-- **The gap at every larger square, countably many eigenvalues.** Let `Z n w = (S w).Z n = (S' n).Z w` for two
families of summable spectra. If the box defect of `log Z` at side `n > 0` is at most `2⁻¹⁰`, then for every `k`
every non-top eigenvalue of `S (2ᵏn)` is at most `exp(−log 2 / n)` times its top eigenvalue. -/
theorem gap_of_ctraces {ι ι' : ℕ → Type*} (S : ∀ w, CSpectrum (ι w)) (S' : ∀ n, CSpectrum (ι' n))
    (Z : ℕ → ℕ → ℝ) (hZ : ∀ n w, Z n w = (S w).Z n) (hZ' : ∀ n w, Z n w = (S' n).Z w) (n : ℕ) (hn : 0 < n)
    (hΔ : Δ (fun n w => Real.log (Z n w)) n n ≤ 1 / 1024) (k : ℕ) (j : ι (2 ^ k * n))
    (hj : j ≠ (S (2 ^ k * n)).top) :
    (S (2 ^ k * n)).lam j / (S (2 ^ k * n)).lam (S (2 ^ k * n)).top ≤ Real.exp (-Real.log 2 / n) := by
  set T := S (2 ^ k * n)
  have hx0 : 0 ≤ T.lam j / T.lam T.top := div_nonneg (T.nonneg j) T.top_pos.le
  have hm : 1 ≤ 2 ^ k * n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero _ two_ne_zero) hn.ne')
  refine ratio_le_of_delta (positivity_of_ctraces S S' Z hZ hZ') n hn hΔ k _ hx0 fun hp => ?_
  have e : p (fun n w => Real.log (Z n w)) (2 ^ k * n) (2 ^ k * n) = T.p (2 ^ k * n) := by
    show 2 * Real.log (Z _ _) - Real.log (Z _ _) = 2 * Real.log (T.Z _) - Real.log (T.Z _)
    rw [hZ, hZ]
  rw [e] at hp ⊢
  exact T.ratio_pow_le hm hp j hj

end YangMills.TraceCountable

#print axioms YangMills.TraceCountable.CSpectrum.p_nonneg
#print axioms YangMills.TraceCountable.CSpectrum.p_double_le
#print axioms YangMills.TraceCountable.CSpectrum.ratio_pow_le
#print axioms YangMills.TraceCountable.CSpectrum.one_add_s_le_exp
#print axioms YangMills.TraceCountable.CSpectrum.s_two_mul_le
#print axioms YangMills.TraceCountable.CSpectrum.concentrates
#print axioms YangMills.TraceCountable.positivity_of_ctraces
#print axioms YangMills.TraceCountable.gap_of_ctraces
