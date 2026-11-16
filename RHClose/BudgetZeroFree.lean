import RHClose.GammaHalfStep
import RHClose.BesselGamma
import RHClose.BudgetQuadratic

/-!
# RHClose.BudgetZeroFree — shifted Bessel-type sums have no zero far to the right

Stage (D), analytic layer, of de Bruijn's Lemma 3 (`RHClose/BUDGET-INITIAL-STRIP.md`). With
`J(ν) = ∫₀^∞ t^{ν−1}e^{−a(t+1/t)}dt` and the coefficients `q_k ≥ 0` of `Q = ∏_{ν<m}(c_ν + 2X + c_νX²)`:

* `Gamma_shift` — `Γ(ν − k/2) = Γ(ν) ∏_{i<k} B(ν − (i+1)/2, ½)/√π`;
* `J_shift` — `J(ν − k/2) = a^{−ν}Γ(ν) ∏_{i<k} x_i (1 − a²E(ν − k/2))`, `x_i = (√a/√π) B(ν − (i+1)/2, ½)`
  (from `BesselGamma.J_eq`);
* `inv_ratio_le`, `tele_bound`, `prod_ratio_bound` — the half-steps telescoped: `∏_{i<k} x_i = ρ^k(1 + O(m²/Re ν))`,
  `ρ = x_0`, uniformly in `Im ν` (from `GammaHalfStep.ratio_le`);
* **`sum_J_ne_zero`** — for `Re ν ≥ A₀(a, m) = m + 9 + 6a + 2^m(64m² + 2a² + 1)`,
  `Σ_{k≤2m} q_k J(ν − k/2) ≠ 0`, **for every choice of the `c_ν > 0`**. The sum is
  `a^{−ν}Γ(ν) Σ_k q_k ρ^k(1 + ε_k)` with `|ε_k| ≤ (64m² + 2a²)/(Re ν − m − 1) < 2^{−m}`, `ρ` lies in the sector
  `|ρ| ≤ 2 Re ρ` (`GammaHalfStep.norm_le_two_re`) with `|ρ| ≤ ½` (`norm_sq_le`), and
  `BudgetQuadratic.sum_perturbed_ne_zero` applies.

The threshold depends on `a` and `m` only. This is the uniformity de Bruijn's Lemma 3 asserts (at fixed `λ` and
degree, over all negative roots), obtained by the method he cites (Theorem 25: a Gamma-relative asymptotic and a
product lower bound). Stands on `RHClose/GammaHalfStep.lean`, `RHClose/BesselGamma.lean`,
`RHClose/BudgetQuadratic.lean`; Mathlib `Gamma/Beta.lean` (`Gamma_mul_Gamma_eq_betaIntegral`),
`Gamma/Basic.lean` (`Real.Gamma_one_half_eq`), `Pow/Complex.lean` (`cpow_sub`, `ofReal_cpow`).
-/

namespace RHClose.BudgetZeroFree

open Complex Finset
open RHClose.GammaHalfStep RHClose.BesselGamma RHClose.BudgetQuadratic

noncomputable section

theorem Gamma_half : Complex.Gamma (1 / 2) = ((Real.sqrt Real.pi : ℝ) : ℂ) := by
  rw [← Real.Gamma_one_half_eq, ← Complex.Gamma_ofReal]; push_cast; rfl

theorem sqrt_pi_ne : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'

/-- One half-step of Gamma: `Γ(μ) = Γ(μ+½) B(μ,½)/√π`. -/
theorem Gamma_eq_mul_Bh {μ : ℂ} (hμ : 0 < μ.re) :
    Complex.Gamma μ = Complex.Gamma (μ + 1 / 2) * Bh μ / ((Real.sqrt Real.pi : ℝ) : ℂ) := by
  have hhalf : (0 : ℝ) < (1 / 2 : ℂ).re := by norm_num
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral hμ hhalf
  rw [Gamma_half] at h
  rw [eq_div_iff sqrt_pi_ne, h]

/-- **Gamma at half-integer shifts.** `Γ(ν − k/2) = Γ(ν) ∏_{i<k} B(ν − (i+1)/2, ½)/√π`. -/
theorem Gamma_shift (ν : ℂ) (k : ℕ) (hk : (k : ℝ) / 2 < ν.re) :
    Complex.Gamma (ν - k / 2) = Complex.Gamma ν *
      ∏ i ∈ range k, (Bh (ν - ((i : ℂ) + 1) / 2) / ((Real.sqrt Real.pi : ℝ) : ℂ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : (k : ℝ) / 2 < ν.re := by push_cast at hk; linarith
    have hre : 0 < (ν - ((k : ℂ) + 1) / 2).re := by
      simp; push_cast at hk; linarith
    rw [prod_range_succ, ← mul_assoc, ← ih hk']
    have h := Gamma_eq_mul_Bh hre
    rw [show ν - ((k : ℂ) + 1) / 2 + 1 / 2 = ν - (k : ℂ) / 2 by ring] at h
    rw [show ν - ((k + 1 : ℕ) : ℂ) / 2 = ν - ((k : ℂ) + 1) / 2 by push_cast; ring, h]
    ring

/-- The power `a^{−(ν − k/2)} = a^{−ν} (√a)^k`. -/
theorem cpow_shift {a : ℝ} (ha : 0 < a) (ν : ℂ) (k : ℕ) :
    ((a⁻¹ : ℝ) : ℂ) ^ (ν - (k : ℂ) / 2) = ((a⁻¹ : ℝ) : ℂ) ^ ν * ((Real.sqrt a : ℝ) : ℂ) ^ k := by
  have hne : ((a⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero ha.ne')
  rw [Complex.cpow_sub _ _ hne]
  have h : ((a⁻¹ : ℝ) : ℂ) ^ ((k : ℂ) / 2) = ((((Real.sqrt a)⁻¹) ^ k : ℝ) : ℂ) := by
    rw [show ((k : ℂ) / 2) = (((k : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.inv_rpow ha.le, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    ring_nf
  rw [h, Complex.ofReal_pow, Complex.ofReal_inv (Real.sqrt a), inv_pow, div_inv_eq_mul]

/-- **`J` at half-integer shifts.** With `x_i = (√a/√π) B(ν − (i+1)/2, ½)`:
`J(ν − k/2) = a^{−ν} Γ(ν) ∏_{i<k} x_i (1 − a² E(ν − k/2))`. -/
theorem J_shift {a : ℝ} (ha : 0 < a) {ν : ℂ} (k : ℕ) (hk : (k : ℝ) / 2 + 1 < ν.re) :
    J a (ν - k / 2) = ((a⁻¹ : ℝ) : ℂ) ^ ν * Complex.Gamma ν *
      (∏ i ∈ range k, (((Real.sqrt a / Real.sqrt Real.pi : ℝ) : ℂ) * Bh (ν - ((i : ℂ) + 1) / 2))) *
      (1 - (a : ℂ) ^ 2 * E a (ν - k / 2)) := by
  have hre : 1 < (ν - (k : ℂ) / 2).re := by
    simp; linarith
  rw [J_eq ha hre, cpow_shift ha, Gamma_shift ν k (by linarith), prod_mul_distrib, prod_const,
    card_range]
  have hs : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne
  have hdiv : ∀ i ∈ range k, Bh (ν - ((i : ℂ) + 1) / 2) / ((Real.sqrt Real.pi : ℝ) : ℂ) =
      ((1 / Real.sqrt Real.pi : ℝ) : ℂ) * Bh (ν - ((i : ℂ) + 1) / 2) := by
    intro i _; push_cast; field_simp
  rw [prod_congr rfl hdiv, prod_mul_distrib, prod_const, card_range]
  rw [show ((Real.sqrt a / Real.sqrt Real.pi : ℝ) : ℂ) =
    ((Real.sqrt a : ℝ) : ℂ) * ((1 / Real.sqrt Real.pi : ℝ) : ℂ) by push_cast; ring, mul_pow]
  ring

/-! ## Telescoping the half-steps -/

/-- One inverse half-step: `|B(μ,½)/B(μ+½,½) − 1| ≤ 4/Re μ` for `Re μ ≥ 4`. -/
theorem inv_ratio_le {μ : ℂ} (hμ : 4 ≤ μ.re) : ‖Bh μ / Bh (μ + 1 / 2) - 1‖ ≤ 4 / μ.re := by
  have hσ : 0 < μ.re := by linarith
  have hr := ratio_le (by linarith : 1 ≤ μ.re)
  have hB := Bh_ne_zero hσ
  have hB' := Bh_ne_zero (by simp; linarith : 0 < (μ + 1 / 2).re)
  set r := Bh (μ + 1 / 2) / Bh μ with hrdef
  have hr_le : ‖r - 1‖ ≤ 1 / 2 := hr.trans (by rw [div_le_iff₀ hσ]; linarith)
  have hrn : 1 / 2 ≤ ‖r‖ := by
    have h := norm_sub_norm_le (1 : ℂ) r
    rw [norm_one, norm_sub_rev] at h
    linarith
  have hr0 : r ≠ 0 := by intro h; rw [h, norm_zero] at hrn; norm_num at hrn
  have heq : Bh μ / Bh (μ + 1 / 2) - 1 = -(r - 1) / r := by
    rw [neg_sub, sub_div, div_self hr0, hrdef, one_div_div]
  rw [heq, norm_div, norm_neg, div_le_iff₀ (by linarith)]
  calc ‖r - 1‖ ≤ 2 / μ.re := hr
    _ = 4 / μ.re * (1 / 2) := by ring
    _ ≤ 4 / μ.re * ‖r‖ := mul_le_mul_of_nonneg_left hrn (by positivity)

theorem div_eq_prod_steps (x : ℕ → ℂ) (n : ℕ) (hx : ∀ i ≤ n, x i ≠ 0) :
    ∀ i ≤ n, x i / x 0 = ∏ j ∈ range i, (1 + (x (j + 1) / x j - 1)) := by
  intro i hi
  induction i with
  | zero => simp [div_self (hx 0 (Nat.zero_le _))]
  | succ i ih =>
    rw [prod_range_succ, ← ih (by omega), add_sub_cancel]
    have h1 := hx i (by omega)
    have h0 := hx 0 (Nat.zero_le _)
    field_simp

/-- **Telescoped half-steps.** -/
theorem tele_bound (x : ℕ → ℂ) (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hx : ∀ i ≤ n, x i ≠ 0)
    (hstep : ∀ j < n, ‖x (j + 1) / x j - 1‖ ≤ δ) (hsmall : n * δ ≤ 1) :
    ∀ i ≤ n, ‖x i / x 0 - 1‖ ≤ 2 * n * δ := by
  intro i hi
  rw [div_eq_prod_steps x n hx i hi]
  have hsum : ∑ j ∈ range i, ‖x (j + 1) / x j - 1‖ ≤ i * δ := by
    calc _ ≤ ∑ j ∈ range i, δ := Finset.sum_le_sum (fun j hj => hstep j (by
          have := Finset.mem_range.mp hj; omega))
      _ = i * δ := by rw [sum_const, card_range, nsmul_eq_mul]
  have hin : (i : ℝ) * δ ≤ n * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hδ
  refine (norm_prod_sub_one_le _ _ (hsum.trans (hin.trans hsmall))).trans ?_
  linarith

theorem prod_eq_pow_mul (x : ℕ → ℂ) (k : ℕ) (hx0 : x 0 ≠ 0) :
    ∏ i ∈ range k, x i = x 0 ^ k * ∏ i ∈ range k, (x i / x 0) := by
  have h : x 0 ^ k = ∏ _i ∈ range k, x 0 := by rw [prod_const, card_range]
  rw [h, ← prod_mul_distrib]
  refine prod_congr rfl (fun i _ => ?_)
  field_simp

theorem prod_ratio_bound (x : ℕ → ℂ) (n : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (hxi : ∀ i ≤ n, ‖x i / x 0 - 1‖ ≤ η) (hsmall : n * η ≤ 1) :
    ∀ k ≤ n, ‖∏ i ∈ range k, (x i / x 0) - 1‖ ≤ 2 * n * η := by
  intro k hk
  have h : ∏ i ∈ range k, (x i / x 0) = ∏ i ∈ range k, (1 + (x i / x 0 - 1)) := by
    refine prod_congr rfl (fun i _ => ?_); ring
  rw [h]
  have hsum : ∑ i ∈ range k, ‖x i / x 0 - 1‖ ≤ k * η := by
    calc _ ≤ ∑ i ∈ range k, η := Finset.sum_le_sum (fun i hi => hxi i (by
          have := Finset.mem_range.mp hi; omega))
      _ = k * η := by rw [sum_const, card_range, nsmul_eq_mul]
  have hkn : (k : ℝ) * η ≤ n * η := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hη
  refine (norm_prod_sub_one_le _ _ (hsum.trans (hkn.trans hsmall))).trans ?_
  linarith

theorem norm_mul_one_sub_sub_one_le (P e : ℂ) (b : ℝ) (hb : 0 ≤ b) :
    ‖P * (1 - b * e) - 1‖ ≤ ‖P - 1‖ + b * ‖e‖ * (1 + ‖P - 1‖) := by
  have h : P * (1 - b * e) - 1 = (P - 1) - b * e * P := by ring
  rw [h]
  have hP : ‖P‖ ≤ 1 + ‖P - 1‖ := by
    have := norm_add_le (P - 1) 1; rw [sub_add_cancel, norm_one] at this; linarith
  calc ‖(P - 1) - b * e * P‖ ≤ ‖P - 1‖ + ‖(b : ℂ) * e * P‖ := norm_sub_le _ _
    _ = ‖P - 1‖ + b * ‖e‖ * ‖P‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb]
    _ ≤ ‖P - 1‖ + b * ‖e‖ * (1 + ‖P - 1‖) := by gcongr

/-! ## The zero-free half-plane -/

/-- The threshold `A₀(a, m)`. -/
def A0 (a : ℝ) (m : ℕ) : ℝ := m + 9 + 6 * a + 2 ^ m * (64 * (m : ℝ) ^ 2 + 2 * a ^ 2 + 1)

/-- **The sum of shifted Bessel-type integrals has no zero far to the right**, for every choice
of the positive `c_ν`: for `Re ν ≥ A₀(a, m)`, `Σ_{k ≤ 2m} q_k J(ν − k/2) ≠ 0`. -/
theorem sum_J_ne_zero {a : ℝ} (ha : 0 < a) {c : ℕ → ℝ} (hc : ∀ ν, 0 < c ν) (m : ℕ) {ν : ℂ}
    (hν : A0 a m ≤ ν.re) :
    ∑ k ∈ range (2 * m + 1), ((Q c m).coeff k : ℂ) * J a (ν - k / 2) ≠ 0 := by
  have hA : (m : ℝ) + 9 + 6 * a + 2 ^ m * (64 * (m : ℝ) ^ 2 + 2 * a ^ 2 + 1) ≤ ν.re := hν
  set σ := ν.re with hσdef
  set D : ℝ := σ - m - 1 with hDdef
  have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hKpos : 0 < 64 * (m : ℝ) ^ 2 + 2 * a ^ 2 + 1 := by positivity
  have hDbig : 2 ^ m * (64 * (m : ℝ) ^ 2 + 2 * a ^ 2 + 1) + 8 ≤ D := by
    have : 0 ≤ 6 * a := by positivity
    linarith
  have hK1 : 64 * (m : ℝ) ^ 2 + 2 * a ^ 2 + 1 ≤ 2 ^ m * (64 * (m : ℝ) ^ 2 + 2 * a ^ 2 + 1) :=
    le_mul_of_one_le_left hKpos.le h2m
  have hD8 : 8 ≤ D := by nlinarith [sq_nonneg a, sq_nonneg (m : ℝ)]
  have hDpos : 0 < D := by linarith
  have hDm : 64 * (m : ℝ) ^ 2 + 1 ≤ D := by nlinarith [sq_nonneg a]
  set t : ℝ := 1 / D with htdef
  have ht0 : 0 < t := by positivity
  have hmt : 64 * (m : ℝ) ^ 2 * t ≤ 1 := by
    rw [htdef, mul_one_div, div_le_one hDpos]; linarith
  have h8mt : 8 * (m : ℝ) * t ≤ 1 := by
    have : 8 * (m : ℝ) ≤ 64 * (m : ℝ) ^ 2 + 1 := by nlinarith [sq_nonneg (8 * (m : ℝ) - 1)]
    rw [htdef, mul_one_div, div_le_one hDpos]; linarith
  -- the half-step points
  set c0 : ℝ := Real.sqrt a / Real.sqrt Real.pi with hc0def
  have hc0 : 0 < c0 := div_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr Real.pi_pos)
  set x : ℕ → ℂ := fun i => (c0 : ℂ) * Bh (ν - ((i : ℂ) + 1) / 2) with hxdef
  have hxre : ∀ i ≤ 2 * m, D ≤ (ν - ((i : ℂ) + 1) / 2).re := by
    intro i hi
    have : (i : ℝ) ≤ 2 * m := by exact_mod_cast hi
    simp only [Complex.sub_re, Complex.div_re, Complex.add_re, Complex.natCast_re, Complex.one_re,
      Complex.normSq_ofNat]
    norm_num
    rw [hDdef, ← hσdef]; linarith
  have hx : ∀ i ≤ 2 * m, x i ≠ 0 := by
    intro i hi
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hc0.ne') (Bh_ne_zero (by linarith [hxre i hi]))
  -- step ratios
  have hstep : ∀ j < 2 * m, ‖x (j + 1) / x j - 1‖ ≤ 4 * t := by
    intro j hj
    set μ := ν - ((j : ℂ) + 2) / 2 with hμ
    have hμre : D ≤ μ.re := by
      have := hxre (j + 1) (by omega)
      rw [hμ]; convert this using 3; push_cast; ring
    have hxj1 : x (j + 1) = (c0 : ℂ) * Bh μ := by
      simp only [hxdef, hμ]; congr 3; push_cast; ring
    have hxj : x j = (c0 : ℂ) * Bh (μ + 1 / 2) := by
      simp only [hxdef, hμ]; congr 2; ring
    rw [hxj1, hxj, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hc0.ne')]
    refine (inv_ratio_le (by linarith)).trans ?_
    rw [htdef, mul_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) hDpos hμre
  have hxi := tele_bound x (2 * m) (by positivity) hx hstep (by push_cast; linarith)
  have hPi := prod_ratio_bound x (2 * m) (η := 2 * ((2 * m : ℕ) : ℝ) * (4 * t)) (by positivity) hxi
    (by push_cast; nlinarith)
  -- the main variable
  set ρ := x 0 with hρdef
  have hx0 : ρ ≠ 0 := hx 0 (Nat.zero_le _)
  have hBre : 6 ≤ (ν - 1 / 2).re := by
    have := hxre 0 (Nat.zero_le _); simp at this ⊢; linarith
  have hρeq : ρ = (c0 : ℂ) * Bh (ν - 1 / 2) := by simp [hρdef, hxdef]
  have hsec : ‖ρ‖ ≤ 2 * ρ.re := by
    rw [hρeq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0, Complex.re_ofReal_mul]
    have := norm_le_two_re hBre
    nlinarith
  have hsmall : ‖ρ‖ ≤ 1 / 2 := by
    have hsq := norm_sq_le hBre
    have hre' : (ν - 1 / 2).re = σ - 1 / 2 := by simp [hσdef]
    rw [hre'] at hsq
    have hc0sq : c0 ^ 2 = a / Real.pi := by
      rw [hc0def, div_pow, Real.sq_sqrt ha.le, Real.sq_sqrt Real.pi_pos.le]
    have hρsq : ‖ρ‖ ^ 2 ≤ 1 / 4 := by
      rw [hρeq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0, mul_pow, hc0sq]
      have hσ6 : 6 * a ≤ σ - 1 / 2 := by linarith
      have hpos : 0 < σ - 1 / 2 := by linarith
      calc a / Real.pi * ‖Bh (ν - 1 / 2)‖ ^ 2 ≤ a / Real.pi * (3 * Real.pi / (2 * (σ - 1 / 2))) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 3 * a / (2 * (σ - 1 / 2)) := by field_simp
        _ ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith [norm_nonneg ρ]
  -- the errors
  set ε : ℕ → ℂ := fun k => (∏ i ∈ range k, (x i / x 0)) * (1 - (a : ℂ) ^ 2 * E a (ν - k / 2)) - 1
    with hεdef
  have hε : ∀ k ∈ range (2 * m + 1), ‖ε k‖ ≤ (64 * (m : ℝ) ^ 2 + 2 * a ^ 2) * t := by
    intro k hk
    have hk' : k ≤ 2 * m := by have := Finset.mem_range.mp hk; omega
    have hkr : (k : ℝ) ≤ 2 * m := by exact_mod_cast hk'
    have hP := hPi k hk'
    have hE : ‖E a (ν - k / 2)‖ ≤ t := by
      have hre : 1 < (ν - (k : ℂ) / 2).re := by simp; linarith
      refine (norm_E_le a hre).trans ?_
      rw [htdef]
      apply div_le_div_of_nonneg_left (by norm_num) hDpos
      simp; linarith
    have h := norm_mul_one_sub_sub_one_le (∏ i ∈ range k, (x i / x 0)) (E a (ν - k / 2)) (a ^ 2)
      (by positivity)
    simp only [hεdef]
    push_cast at h ⊢
    have hP' : ‖∏ i ∈ range k, (x i / x 0) - 1‖ ≤ 64 * (m : ℝ) ^ 2 * t := by
      refine hP.trans (le_of_eq ?_); push_cast; ring
    calc _ ≤ _ := h
      _ ≤ 64 * (m : ℝ) ^ 2 * t + a ^ 2 * t * (1 + 1) := by
          gcongr
          exact hP'.trans hmt
      _ = (64 * (m : ℝ) ^ 2 + 2 * a ^ 2) * t := by ring
  have hε₀ : (64 * (m : ℝ) ^ 2 + 2 * a ^ 2) * t < (1 / 2) ^ m := by
    rw [htdef, mul_one_div, div_lt_iff₀ hDpos, one_div_pow, div_mul_eq_mul_div, one_mul,
      lt_div_iff₀ (by positivity)]
    nlinarith
  have hne := sum_perturbed_ne_zero hc m hsec hsmall ε hε₀ hε
  -- assemble
  have hW : ((a⁻¹ : ℝ) : ℂ) ^ ν * Complex.Gamma ν ≠ 0 := by
    refine mul_ne_zero ?_ (Complex.Gamma_ne_zero_of_re_pos (by linarith))
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => (Complex.ofReal_ne_zero.mpr (inv_ne_zero ha.ne')) h.1
  have hterm : ∀ k ∈ range (2 * m + 1), ((Q c m).coeff k : ℂ) * J a (ν - k / 2) =
      ((a⁻¹ : ℝ) : ℂ) ^ ν * Complex.Gamma ν * (((Q c m).coeff k : ℂ) * ρ ^ k * (1 + ε k)) := by
    intro k hk
    have hk' : k ≤ 2 * m := by have := Finset.mem_range.mp hk; omega
    have hkr : (k : ℝ) ≤ 2 * m := by exact_mod_cast hk'
    rw [J_shift ha k (by linarith)]
    have hprod : ∏ i ∈ range k, (((Real.sqrt a / Real.sqrt Real.pi : ℝ) : ℂ) *
        Bh (ν - ((i : ℂ) + 1) / 2)) = ∏ i ∈ range k, x i := rfl
    rw [hprod, prod_eq_pow_mul x k hx0]
    simp only [hεdef]
    ring
  rw [sum_congr rfl hterm, ← mul_sum]
  exact mul_ne_zero hW hne

end

end RHClose.BudgetZeroFree
