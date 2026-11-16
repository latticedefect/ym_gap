import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.ComputeDegree

/-!
# RHClose.BudgetQuadratic — de Bruijn's product lower bound in a sector

Stage (D), algebraic layer, of the analytic half of de Bruijn's Lemma 3 (`RHClose/BUDGET-INITIAL-STRIP.md`).
An admissible polynomial is `A ∏_{ν<m} (1 + c_ν X)` with `c_ν > 0` (`BudgetNormalization.exists_positive_normalization`),
and `1 + c cosh u = (e^u/2)(c + 2e^{−u} + c e^{−2u})`. So the budget kernel expands in powers of `e^{−u}`
with the coefficients `q_k` of `Q = ∏ (c_ν + 2X + c_ν X²)`, all nonnegative.

* `coeff_Q_nonneg`, `natDegree_Q_le`, `eval_Q_pos`, `aeval_Q`;
* `norm_factor_ge` — for `|ρ| ≤ 2 Re ρ` and `|ρ| ≤ ½`: `|c + 2ρ + cρ²| ≥ (c + 2|ρ| + c|ρ|²)/2`;
* `norm_aeval_Q_ge` — `|Q(ρ)| ≥ 2^{−m} Q(|ρ|)`, **uniformly in the `c_ν > 0`**;
* `sum_perturbed_ne_zero` — if `|ε_k| ≤ ε₀ < 2^{−m}` for `k ≤ 2m`, then `Σ_k q_k ρ^k (1 + ε_k) ≠ 0`;
* `norm_prod_sub_one_le` — `|∏(1 + f_i) − 1| ≤ 2 Σ|f_i|` when `Σ|f_i| ≤ 1`.

This is the "lower bound for a product of linear factors" in de Bruijn's proof of Theorem 25, which the
paper cites for Lemma 3. Corpus: Mathlib `Analysis/SpecialFunctions/Log/Summable.lean`
(`Finset.norm_prod_one_add_sub_one_le`), `Analysis/Complex/Exponential.lean` (`Real.abs_exp_sub_one_le`),
`Algebra/Polynomial/AlgebraMap.lean` (`aeval_eq_sum_range'`), `Eval/Degree.lean` (`eval_eq_sum_range'`);
`RHClose/BudgetNormalization.lean` for the factor form. No product-in-a-sector bound in the sibling trees:
searched `sector`, `norm_prod`, `quadratic`, `prod_le_prod` under `ClassicalRH`, `RiemannHypothesis`,
`PrimeNumberTheoremAnd`, `RHClose`. The hits are physics "sectors" (`ClassicalRH/CascadeHecke`,
`WeilFromPhysics`, `Confluence/Transport`), canonical-factor bounds (`RiemannHypothesis/Hadamard.lean`), and
Theorem 27's infinite products (`RHClose/BudgetProductLimit.lean`).
-/

namespace RHClose.BudgetQuadratic

open Polynomial Finset

noncomputable section

/-- de Bruijn's factor `1 + c cosh u = (e^u/2)(c + 2e^{−u} + c e^{−2u})`, as a polynomial in `e^{−u}`. -/
def factor (c : ℝ) : ℝ[X] := C c + C 2 * X + C c * X ^ 2

/-- The product of the factors. -/
def Q (c : ℕ → ℝ) (m : ℕ) : ℝ[X] := ∏ ν ∈ range m, factor (c ν)

theorem coeff_factor_nonneg {c : ℝ} (hc : 0 ≤ c) (k : ℕ) : 0 ≤ (factor c).coeff k := by
  unfold factor
  simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow]
  split_ifs <;> nlinarith

theorem coeff_mul_nonneg {p q : ℝ[X]} (hp : ∀ k, 0 ≤ p.coeff k) (hq : ∀ k, 0 ≤ q.coeff k)
    (k : ℕ) : 0 ≤ (p * q).coeff k := by
  rw [coeff_mul]; exact Finset.sum_nonneg (fun x _ => mul_nonneg (hp _) (hq _))

theorem coeff_Q_nonneg {c : ℕ → ℝ} (hc : ∀ ν, 0 ≤ c ν) (m k : ℕ) : 0 ≤ (Q c m).coeff k := by
  induction m generalizing k with
  | zero => simp only [Q, range_zero, prod_empty, coeff_one]; split_ifs <;> norm_num
  | succ m ih =>
    rw [Q, prod_range_succ]
    exact coeff_mul_nonneg ih (coeff_factor_nonneg (hc m)) k

theorem natDegree_factor_le (c : ℝ) : (factor c).natDegree ≤ 2 := by
  unfold factor; compute_degree!

theorem natDegree_Q_le (c : ℕ → ℝ) (m : ℕ) : (Q c m).natDegree ≤ 2 * m := by
  induction m with
  | zero => simp [Q]
  | succ m ih =>
    rw [Q, prod_range_succ]
    calc _ ≤ (∏ ν ∈ range m, factor (c ν)).natDegree + (factor (c m)).natDegree := natDegree_mul_le
      _ ≤ 2 * m + 2 := add_le_add ih (natDegree_factor_le _)
      _ = 2 * (m + 1) := by ring

theorem eval_Q (c : ℕ → ℝ) (m : ℕ) (x : ℝ) :
    (Q c m).eval x = ∏ ν ∈ range m, (c ν + 2 * x + c ν * x ^ 2) := by
  simp [Q, eval_prod, factor]

theorem aeval_Q (c : ℕ → ℝ) (m : ℕ) (ρ : ℂ) :
    aeval ρ (Q c m) = ∏ ν ∈ range m, ((c ν : ℂ) + 2 * ρ + c ν * ρ ^ 2) := by
  simp [Q, factor, map_prod]

theorem eval_Q_pos {c : ℕ → ℝ} (hc : ∀ ν, 0 < c ν) (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 < (Q c m).eval x := by
  rw [eval_Q]
  exact Finset.prod_pos (fun ν _ => by have := hc ν; positivity)

/-- **One factor in the sector.** If `|ρ| ≤ 2 Re ρ` and `|ρ| ≤ ½`, then
`|c + 2ρ + cρ²| ≥ (c + 2|ρ| + c|ρ|²)/2`. -/
theorem norm_factor_ge {c : ℝ} (hc : 0 < c) {ρ : ℂ} (hsec : ‖ρ‖ ≤ 2 * ρ.re)
    (hsmall : ‖ρ‖ ≤ 1 / 2) :
    (c + 2 * ‖ρ‖ + c * ‖ρ‖ ^ 2) / 2 ≤ ‖(c : ℂ) + 2 * ρ + c * ρ ^ 2‖ := by
  have hre : ((c : ℂ) + 2 * ρ + c * ρ ^ 2).re = c + 2 * ρ.re + c * (ρ ^ 2).re := by simp
  have hsq : -(‖ρ‖ ^ 2) ≤ (ρ ^ 2).re := by
    have h := Complex.abs_re_le_norm (ρ ^ 2)
    rw [norm_pow] at h
    linarith [neg_abs_le (ρ ^ 2).re]
  have h1 := Complex.re_le_norm ((c : ℂ) + 2 * ρ + c * ρ ^ 2)
  have hn0 : 0 ≤ ‖ρ‖ := norm_nonneg _
  have hr2 : ‖ρ‖ ^ 2 ≤ 1 / 4 := by nlinarith
  have hcs := mul_le_mul_of_nonneg_left hsq hc.le
  have hcr := mul_le_mul_of_nonneg_left hr2 hc.le
  rw [hre] at h1
  nlinarith

/-- **The product in the sector.** `|Q(ρ)| ≥ 2^{−m} Q(|ρ|)`. -/
theorem norm_aeval_Q_ge {c : ℕ → ℝ} (hc : ∀ ν, 0 < c ν) (m : ℕ) {ρ : ℂ}
    (hsec : ‖ρ‖ ≤ 2 * ρ.re) (hsmall : ‖ρ‖ ≤ 1 / 2) :
    (1 / 2) ^ m * (Q c m).eval ‖ρ‖ ≤ ‖aeval ρ (Q c m)‖ := by
  rw [aeval_Q, norm_prod, eval_Q]
  have h : (1 / 2 : ℝ) ^ m * ∏ ν ∈ range m, (c ν + 2 * ‖ρ‖ + c ν * ‖ρ‖ ^ 2) =
      ∏ ν ∈ range m, ((c ν + 2 * ‖ρ‖ + c ν * ‖ρ‖ ^ 2) / 2) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, card_range, one_div_pow, one_div_mul_eq_div]
  rw [h]
  refine Finset.prod_le_prod (fun ν _ => ?_) (fun ν _ => norm_factor_ge (hc ν) hsec hsmall)
  have := hc ν
  have := norm_nonneg ρ
  positivity

/-- **The perturbed sum does not vanish.** If every relative error is below `2^{−m}`, the sum
`Σ_k q_k ρ^k (1 + ε_k)` is nonzero, for every choice of the positive `c_ν`. -/
theorem sum_perturbed_ne_zero {c : ℕ → ℝ} (hc : ∀ ν, 0 < c ν) (m : ℕ) {ρ : ℂ}
    (hsec : ‖ρ‖ ≤ 2 * ρ.re) (hsmall : ‖ρ‖ ≤ 1 / 2) (ε : ℕ → ℂ) {ε₀ : ℝ}
    (hε₀ : ε₀ < (1 / 2) ^ m) (hε : ∀ k ∈ range (2 * m + 1), ‖ε k‖ ≤ ε₀) :
    ∑ k ∈ range (2 * m + 1), ((Q c m).coeff k : ℂ) * ρ ^ k * (1 + ε k) ≠ 0 := by
  have hc0 : ∀ ν, 0 ≤ c ν := fun ν => (hc ν).le
  have hdeg : (Q c m).natDegree < 2 * m + 1 := Nat.lt_succ_of_le (natDegree_Q_le c m)
  have hmain : aeval ρ (Q c m) = ∑ k ∈ range (2 * m + 1), ((Q c m).coeff k : ℂ) * ρ ^ k := by
    rw [aeval_eq_sum_range' hdeg]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Algebra.smul_def]; rfl
  have hevalr : (Q c m).eval ‖ρ‖ = ∑ k ∈ range (2 * m + 1), (Q c m).coeff k * ‖ρ‖ ^ k :=
    eval_eq_sum_range' hdeg _
  have hpos : 0 < (Q c m).eval ‖ρ‖ := eval_Q_pos hc m (norm_nonneg _)
  have herr : ‖∑ k ∈ range (2 * m + 1), ((Q c m).coeff k : ℂ) * ρ ^ k * ε k‖ ≤
      ε₀ * (Q c m).eval ‖ρ‖ := by
    rw [hevalr, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k hk => ?_))
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (coeff_Q_nonneg hc0 m k)]
    have h1 := hε k hk
    have h2 := mul_nonneg (coeff_Q_nonneg hc0 m k) (pow_nonneg (norm_nonneg ρ) k)
    nlinarith
  intro h0
  have hsplit : ∑ k ∈ range (2 * m + 1), ((Q c m).coeff k : ℂ) * ρ ^ k * (1 + ε k) =
      aeval ρ (Q c m) + ∑ k ∈ range (2 * m + 1), ((Q c m).coeff k : ℂ) * ρ ^ k * ε k := by
    rw [hmain, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  rw [hsplit] at h0
  have hlow := norm_aeval_Q_ge hc m hsec hsmall
  have heq : ‖aeval ρ (Q c m)‖ =
      ‖∑ k ∈ range (2 * m + 1), ((Q c m).coeff k : ℂ) * ρ ^ k * ε k‖ := by
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
  have := mul_lt_mul_of_pos_right hε₀ hpos
  linarith

/-- **Product perturbation, linear form.** -/
theorem norm_prod_sub_one_le {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (h : ∑ i ∈ s, ‖f i‖ ≤ 1) : ‖∏ i ∈ s, (1 + f i) - 1‖ ≤ 2 * ∑ i ∈ s, ‖f i‖ := by
  refine (s.norm_prod_one_add_sub_one_le f).trans ?_
  have h0 : 0 ≤ ∑ i ∈ s, ‖f i‖ := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  have h2 := Real.abs_exp_sub_one_le (x := ∑ i ∈ s, ‖f i‖) (by rw [abs_of_nonneg h0]; exact h)
  rw [abs_of_nonneg h0] at h2
  exact (le_abs_self _).trans h2

end

end RHClose.BudgetQuadratic
