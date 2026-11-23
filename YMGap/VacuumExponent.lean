import Mathlib

/-!
# Compression with vacuum corrections in the exponent (2026-11-23)

Tom, 2026-11-23: "so the renomarlizatin the phi^exponents will change from ideal and ew will add vaccume correction
in phi exponeents"; "Yes, write it".

**The ideal law.** One compression raises a small quantity to a fixed power `p`. Two cases are in the record:
* in two dimensions it is exact: four plaquettes glued into one, `a ↦ a⁴` (`TorusTwoD.compress`, `q_compressN`);
* in time, `s(2N) ≤ s(N)²` (`CSpectrum`, `ThermalWiring.P_sq`).

**With corrections.** Renormalisation moves each step off the ideal power by a factor:
`a_{j+1} ≤ e^{c_j} a_j^p`, where `c_j` is the step's vacuum correction. Unrolled:

  **`le_exp`**: `a_j ≤ exp(p^j · S_j)`, where `S_j = log a₀ + Σ_{i<j} c_i / p^{i+1}`.

So the corrections enter the exponent additively, each weighted by `p^{−(i+1)}`, and the decay stays a power-of-`p`
collapse with the corrected exponent `S_j`.

* **`le_exp_bounded`**: if every `c_i ≤ C`, then `S_j ≤ log a₀ + C/(p − 1)`.
* **`collapse`**: once `log a₀ + C/(p − 1) < 0`, `a_j ≤ exp(−δ p^j)` with `δ > 0`. The seed beats the summed
  corrections, and from there compression wins.
* `ideal`: with no corrections the exponent is `log a₀`: `a_j ≤ a₀^{p^j}`, the 2D law.

**What it says** (a reading, with the laboratory `scratch_mkflow/mk_exponent.out`). In the Migdal–Kadanoff flow for
SU(2) with `p = 4`, the correction per step is about `log 256` near Haar: bond moving multiplies a small coefficient
by four, and decimation raises that to the fourth power. It is much smaller at weak coupling, where the flow is
marginal. The collapse starts once the coefficient is below about `256^{−1/3}`. On their lattice the open question is
the same one in this language: whether an exact compression's corrections stay summable against the seed along the
descent (`CompressionDoor`). The `ThermalWiring` ladder is not of this form. Its vacuum term is of the order of the
seed, not of its square, so written as a correction it grows like `log(1/a_j)` and is not summable.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.VacuumExponent

open Finset

/-- **The corrected exponent** after `j` steps: `log a₀ + Σ_{i<j} c_i / p^{i+1}`. -/
def S (p : ℕ) (a0 : ℝ) (c : ℕ → ℝ) (j : ℕ) : ℝ := Real.log a0 + ∑ i ∈ range j, c i / (p : ℝ) ^ (i + 1)

/-- **Compression with vacuum corrections in the exponent**: `a_{j+1} ≤ e^{c_j} a_j^p` gives `a_j ≤ exp(p^j S_j)`. -/
theorem le_exp (p : ℕ) (hp : 1 ≤ p) {a c : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (ha0 : 0 < a 0)
    (h : ∀ j, a (j + 1) ≤ Real.exp (c j) * a j ^ p) (j : ℕ) :
    a j ≤ Real.exp ((p : ℝ) ^ j * S p (a 0) c j) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction j with
  | zero => simp [S, Real.exp_log ha0]
  | succ j ih =>
    calc a (j + 1) ≤ Real.exp (c j) * a j ^ p := h j
      _ ≤ Real.exp (c j) * Real.exp ((p : ℝ) ^ j * S p (a 0) c j) ^ p :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha j) ih p) (Real.exp_pos _).le
      _ = Real.exp ((p : ℝ) ^ (j + 1) * S p (a 0) c (j + 1)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          unfold S
          rw [sum_range_succ]
          field_simp
          ring

/-- **No corrections: the ideal law** `a_j ≤ a₀^{p^j}`. -/
theorem ideal (p : ℕ) (hp : 1 ≤ p) {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (ha0 : 0 < a 0)
    (h : ∀ j, a (j + 1) ≤ a j ^ p) (j : ℕ) : a j ≤ a 0 ^ (p ^ j) := by
  have := le_exp p hp (c := fun _ => 0) ha ha0 (fun j => by simpa using h j) j
  simp only [S, zero_div, sum_const_zero, add_zero] at this
  rw [mul_comm, Real.exp_mul, Real.exp_log ha0,
    show ((p : ℝ) ^ j) = ((p ^ j : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at this
  exact this

lemma geom_le (p : ℕ) (hp : 2 ≤ p) (j : ℕ) : ∑ i ∈ range j, 1 / (p : ℝ) ^ (i + 1) ≤ 1 / ((p : ℝ) - 1) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have h : ∑ i ∈ range j, 1 / (p : ℝ) ^ (i + 1) = (1 - 1 / (p : ℝ) ^ j) / ((p : ℝ) - 1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ, ih]
      have hpj : (0 : ℝ) < (p : ℝ) ^ j := by positivity
      have hsub : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      field_simp
      ring
  rw [h]
  have hsub : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have : 0 ≤ 1 / (p : ℝ) ^ j := by positivity
  exact div_le_div_of_nonneg_right (by linarith) hsub.le

/-- **Bounded corrections**: if every `c_i ≤ C` with `C ≥ 0`, the exponent is at most `log a₀ + C/(p − 1)`. -/
theorem le_exp_bounded (p : ℕ) (hp : 2 ≤ p) {a c : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hc : ∀ i, c i ≤ C)
    (ha : ∀ j, 0 ≤ a j) (ha0 : 0 < a 0) (h : ∀ j, a (j + 1) ≤ Real.exp (c j) * a j ^ p) (j : ℕ) :
    a j ≤ Real.exp ((p : ℝ) ^ j * (Real.log (a 0) + C / ((p : ℝ) - 1))) := by
  refine (le_exp p (by omega) ha ha0 h j).trans (Real.exp_le_exp.mpr ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold S
  have hsum : ∑ i ∈ range j, c i / (p : ℝ) ^ (i + 1) ≤ ∑ i ∈ range j, C * (1 / (p : ℝ) ^ (i + 1)) :=
    sum_le_sum fun i _ => by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (hc i) (by positivity)
  rw [← mul_sum] at hsum
  have hg := geom_le p hp j
  have : C * ∑ i ∈ range j, 1 / (p : ℝ) ^ (i + 1) ≤ C / ((p : ℝ) - 1) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hg hC
  linarith

/-- **The collapse**: once the seed beats the summed corrections, `log a₀ + C/(p − 1) < 0`, the quantity falls like
`exp(−δ p^j)` with `δ > 0`. -/
theorem collapse (p : ℕ) (hp : 2 ≤ p) {a c : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hc : ∀ i, c i ≤ C)
    (ha : ∀ j, 0 ≤ a j) (ha0 : 0 < a 0) (h : ∀ j, a (j + 1) ≤ Real.exp (c j) * a j ^ p)
    (hseed : Real.log (a 0) + C / ((p : ℝ) - 1) < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j, a j ≤ Real.exp (-(δ * (p : ℝ) ^ j)) := by
  refine ⟨-(Real.log (a 0) + C / ((p : ℝ) - 1)), by linarith, fun j => ?_⟩
  refine (le_exp_bounded p hp hC hc ha ha0 h j).trans (le_of_eq ?_)
  congr 1
  ring

end YangMills.VacuumExponent
