import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# The half-step for the Wilson weight's Bessel coefficients (2026-11-15)

Tom: "half step", "just search rh-lean, it has it". rh-lean's half-step chain (`RHClose/GammaHalfStep.lean`,
`BesselGamma.lean`, `BudgetQuadratic.lean`, `BudgetZeroFree.lean`; copied into `ym_gap/RHClose/` and compiling at
this pin) controls the Bessel-type integrals `J(a, ν) = ∫₀^∞ t^{ν−1} e^{−a(t+1/t)} dt` at half-integer shifts of
`ν`: `J(a, ν) = a^{−ν} Γ(ν) (1 − a² E)`, `|E| ≤ 1/(Re ν − 1)`, and consecutive half-steps differ by the Beta factor
`B(ν, ½)` (`J_shift`, `Bh_mul`, `ratio_le`). With `t = e^u` the kernel is `e^{−2a cosh u}`: the Wilson weight
`e^{β cos θ}` at `θ = π + iu`, `β = 2a`. That is the non-compact side.

This file is the compact side: the coefficients of the Wilson weight itself. In the expansion
`e^{(x/2)(z + 1/z)} = Σ_n I_n(x) zⁿ` the coefficient is the modified Bessel function

  `I_n(x) = Σ_k (x/2)^{2k+n} / (k! (k+n)!)`     (`besselI`; the expansion itself is standard and not proved here).

For the gauge group SU(2) and the weight `e^{(β/2) tr U}`, the kinetic step of the transfer operator acts on the
spin-`j` representation by `I_{2j+1}(β)/I_1(β)`, so going up one half-step in spin multiplies by `I_{n+1}/I_n`.

* `term_succ`: term by term, `I_{n+1}` is `I_n` times `(x/2)/(k + n + 1)`.
* **`besselI_succ_le`**: `I_{n+1}(x) ≤ x/(2(n+1)) · I_n(x)` for `x ≥ 0`. One half-step contracts by at most
  `x/(2(n+1))`. This is the mirror of the non-compact formula: there `Γ(ν) a^{−ν}`, here `(x/2)ⁿ/n!`.
* `besselI_pos`, `besselI_le`: `I_n(x) > 0` for `x > 0`, and `I_n(x) ≤ (x/2)ⁿ/n! · I_0(x)`.
* **`besselI_two_le_hecke`**: for `0 ≤ x ≤ 2√3`, `I_2(x) ≤ (√3/2) I_1(x)`: the first half-step of SU(2) is within the
  thesis's Hecke factor at `q = 3`, `2√3/4`, for couplings up to `2√3 ≈ 3.46`.

## What this is and is not

* Both sides are the regime of large order against the argument: `x < 2(n + 1)` here, `Re ν` large there. At large
  coupling `I_{n+1}(x)/I_n(x)` tends to one, and the bound says nothing; the rh-lean chain does not change that.
* It is a statement about one link. The transfer operator of the four-dimensional theory also has the plaquette
  term between links, and nothing here bounds it.
* The identification of `besselI` with the coefficients of the Wilson weight is not proved in Lean.
-/

set_option autoImplicit false

namespace YangMills.WilsonBessel

open scoped Nat

/-- The `k`-th term of the series of `I_n(x)`. -/
noncomputable def term (n : ℕ) (x : ℝ) (k : ℕ) : ℝ := (x / 2) ^ (2 * k + n) / ((k ! : ℝ) * ((k + n)! : ℝ))

/-- The modified Bessel function `I_n(x) = Σ_k (x/2)^{2k+n}/(k!(k+n)!)`. -/
noncomputable def besselI (n : ℕ) (x : ℝ) : ℝ := ∑' k, term n x k

lemma term_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : 0 ≤ term n x k := by
  unfold term
  positivity

lemma term_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    term n x k ≤ (x / 2) ^ n * (((x / 2) ^ 2) ^ k / (k ! : ℝ)) := by
  unfold term
  have h1 : (1 : ℝ) ≤ ((k + n)! : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk : (0 : ℝ) < (k ! : ℝ) := by positivity
  have hpow : (x / 2) ^ (2 * k + n) = (x / 2) ^ n * ((x / 2) ^ 2) ^ k := by
    rw [← pow_mul, ← pow_add]
    ring_nf
  rw [hpow, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply div_le_div_of_nonneg_left (by positivity) hk
  nlinarith

lemma summable_term (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : Summable (term n x) :=
  Summable.of_nonneg_of_le (term_nonneg n hx) (term_le n hx)
    ((Real.summable_pow_div_factorial ((x / 2) ^ 2)).mul_left _)

/-- Term by term, a half-step multiplies by `(x/2)/(k + n + 1)`. -/
lemma term_succ (n : ℕ) (x : ℝ) (k : ℕ) :
    term (n + 1) x k = term n x k * ((x / 2) / ((k : ℝ) + n + 1)) := by
  unfold term
  have h1 : (k + (n + 1))! = (k + n + 1) * (k + n)! := by rw [← Nat.add_assoc, Nat.factorial_succ]
  have hk : (k ! : ℝ) ≠ 0 := by positivity
  have hkn : ((k + n)! : ℝ) ≠ 0 := by positivity
  have hd : ((k : ℝ) + n + 1) ≠ 0 := by positivity
  rw [h1, show 2 * k + (n + 1) = (2 * k + n) + 1 by ring, pow_succ]
  push_cast
  field_simp

/-- **One half-step contracts by at most `x/(2(n+1))`.** -/
theorem besselI_succ_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    besselI (n + 1) x ≤ x / (2 * ((n : ℝ) + 1)) * besselI n x := by
  unfold besselI
  rw [← tsum_mul_left]
  refine (summable_term (n + 1) hx).tsum_le_tsum (fun k => ?_) ((summable_term n hx).mul_left _)
  rw [term_succ, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (term_nonneg n hx k)
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hkn : (n : ℝ) + 1 ≤ (k : ℝ) + n + 1 := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  rw [show x / (2 * ((n : ℝ) + 1)) = (x / 2) / ((n : ℝ) + 1) by field_simp]
  exact div_le_div_of_nonneg_left (by positivity) hn hkn

lemma besselI_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ besselI n x :=
  tsum_nonneg (term_nonneg n hx)

/-- `I_n(x) > 0` for `x > 0`. -/
theorem besselI_pos (n : ℕ) {x : ℝ} (hx : 0 < x) : 0 < besselI n x := by
  have h0 : 0 < term n x 0 := by
    unfold term
    positivity
  exact lt_of_lt_of_le h0 ((summable_term n hx.le).le_tsum 0 fun k _ => term_nonneg n hx.le k)

/-- `I_n(x) ≤ (x/2)ⁿ/n! · I_0(x)`: `n` half-steps. -/
theorem besselI_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : besselI n x ≤ (x / 2) ^ n / (n ! : ℝ) * besselI 0 x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := besselI_succ_le n hx
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hc : 0 ≤ x / (2 * ((n : ℝ) + 1)) := by positivity
    calc besselI (n + 1) x ≤ x / (2 * ((n : ℝ) + 1)) * besselI n x := h
      _ ≤ x / (2 * ((n : ℝ) + 1)) * ((x / 2) ^ n / (n ! : ℝ) * besselI 0 x) :=
          mul_le_mul_of_nonneg_left ih hc
      _ = (x / 2) ^ (n + 1) / ((n + 1)! : ℝ) * besselI 0 x := by
          rw [Nat.factorial_succ, pow_succ]
          push_cast
          field_simp

/-- **The first half-step of SU(2) is within the Hecke factor at `q = 3`** for `0 ≤ x ≤ 2√3`:
`I_2(x) ≤ (√3/2) I_1(x)`. -/
theorem besselI_two_le_hecke {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 2 * Real.sqrt 3) :
    besselI 2 x ≤ Real.sqrt 3 / 2 * besselI 1 x := by
  have h := besselI_succ_le 1 hx0
  have hI := besselI_nonneg 1 hx0
  have hc : x / (2 * (((1 : ℕ) : ℝ) + 1)) ≤ Real.sqrt 3 / 2 := by
    push_cast
    linarith
  exact h.trans (mul_le_mul_of_nonneg_right hc hI)

end YangMills.WilsonBessel
