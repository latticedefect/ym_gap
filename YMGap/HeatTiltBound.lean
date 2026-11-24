import YMGap.HeatTiltAway

/-!
# The tilt is bounded: `H_c⁴/(sin³θ H_{c/4}) ≤ 1024 π¹¹/c⁴` on `(0, π)`, and `≥ 0.9` on `(0, π/2]` (2026-11-24)

Tom, 2026-11-23: "please in order". The first open item of the `SO(3) × ℤ/2` line, step four: the bounds on the
bond-moving tilt that the heat measure's facts (integrability, a positive bond-moved mean) and the gain with an
exceptional set near `π` need, in place of a slope near `π`.

## What is here

* **Near `π`, below** (`imgSum_ge_near_pi`): `H_ε(θ) ≥ (π − θ)/2` on `[π/2, π)` for `ε ∈ (0, 1]`. The mirror pair `0`
  is `θ − (2π − θ) e^{−4π(π−θ)/ε} ≥ (π − θ)/2` (`pair0_lower`, from `e^{−x} ≤ 1/(1 + x)`), and every mirror pair is
  positive (`HeatImages.pair_pos`).
* **Near `π`, above** (`imgSum_le_near_pi`): `H_ε(θ) ≤ 8π²(π − θ)/ε`. The mirror pair `n` is
  `e^{θ²/ε}(F(a − φ) − F(a + φ))`, `a = (2n+1)π`, `φ = π − θ`, at most `(4a²φ/ε) e^{−4πn(θ+πn)/ε}` (`pair_upper`), and
  `(2n+1)² ≤ 9ⁿ`.
* **The ratio** `rhat c θ = H_c⁴/(sin³θ H_{c/4})`, with `tilt c = tiltConst c · rhat c` (`HeatJacobi.tilt_eq_img`):
  `rhat ≤ 1024π¹¹/c⁴` on `[π/2, π)` (`rhat_le_near_pi`), `0.9 ≤ rhat ≤ 5` on `(0, π/2]` (`rhat_bounds_away`), so
  `rhat ≤ 1024π¹¹/c⁴` on `(0, π)` (`rhat_le`).

These are inputs of the next step, the heat measure's facts and the gain with an exceptional set near `π`, where they
join the route. Standard axioms (checked 2026-11-24).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.HeatTiltBound

open Real Set YangMills.HeatJacobi YangMills.HeatImages YangMills.HeatTiltAway

/-! ## Near `π`, below -/

lemma exp_neg_le_inv {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  have h := Real.add_one_le_exp x
  have e : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  rw [le_div_iff₀ (by linarith)]
  nlinarith [Real.exp_pos (-x)]

/-- **The nearest mirror pair**: `θ − (2π − θ) e^{−4π(π−θ)/ε} ≥ (π − θ)/2` on `[π/2, π)`, `ε ≤ 1`. -/
lemma pair0_lower {ε θ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hθ1 : π / 2 ≤ θ) (hθ2 : θ < π) :
    (π - θ) / 2 ≤ imgTerm ε θ 0 + imgTerm ε θ (-((0 : ℤ) + 1)) := by
  unfold imgTerm
  push_cast
  have hπ := Real.pi_pos
  have h3 := Real.pi_gt_three
  set φ := π - θ with hφ
  have hφ0 : 0 < φ := by rw [hφ]; linarith
  have hφ2 : φ ≤ π / 2 := by rw [hφ]; linarith
  have e : -(4 * π * -(1 : ℝ) * (θ + π * -(1 : ℝ)) / ε) = -(4 * π * φ / ε) := by rw [hφ]; ring
  simp only [mul_zero, add_zero, zero_mul, neg_zero, zero_div, Real.exp_zero, mul_one]
  rw [e]
  have hx : 0 ≤ 4 * π * φ / ε := by positivity
  have hE := exp_neg_le_inv hx
  have hE0 := Real.exp_pos (-(4 * π * φ / ε))
  -- `(π + φ)/(1 + 4πφ/ε) ≤ π − 3φ/2`
  have key : (π + φ) / (1 + 4 * π * φ / ε) ≤ π - 3 * φ / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 4 * π * φ ≤ 4 * π * φ / ε := by
      rw [le_div_iff₀ hε]
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * π * φ) (by linarith : (0 : ℝ) ≤ 1 - ε)]
    set X := 4 * π * φ / ε with hX
    have hA : π / 4 ≤ π - 3 * φ / 2 := by linarith
    have hB : π / 4 * (4 * π * φ) ≤ (π - 3 * φ / 2) * X :=
      mul_le_mul hA h1 (by positivity) (by linarith)
    have hC : 5 * φ / 2 ≤ π / 4 * (4 * π * φ) := by
      have hp : (5 : ℝ) / 2 < π ^ 2 := by nlinarith
      have := mul_lt_mul_of_pos_right hp hφ0
      nlinarith
    nlinarith
  have hθφ : θ = π - φ := by rw [hφ]; ring
  rw [hθφ]
  have : (π + φ) * Real.exp (-(4 * π * φ / ε)) ≤ π - 3 * φ / 2 := by
    calc (π + φ) * Real.exp (-(4 * π * φ / ε)) ≤ (π + φ) * (1 / (1 + 4 * π * φ / ε)) :=
          mul_le_mul_of_nonneg_left hE (by linarith)
      _ = (π + φ) / (1 + 4 * π * φ / ε) := by ring
      _ ≤ π - 3 * φ / 2 := key
  nlinarith

/-- **Near `π` the images are at least `(π − θ)/2`.** -/
theorem imgSum_ge_near_pi {ε θ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hθ1 : π / 2 ≤ θ) (hθ2 : θ < π) :
    (π - θ) / 2 ≤ imgSum ε θ := by
  have hπ := Real.pi_pos
  have h3 := Real.pi_gt_three
  have hθ : θ ∈ Ioo 0 π := ⟨by linarith, hθ2⟩
  have hθε : ε ≤ 2 * θ ^ 2 := by nlinarith
  have hs1 := summable_pos hε hθ.1.le hθ.2.le
  have hs2 := summable_neg (θ := θ) hε hθ.1.le hθ.2.le
  rw [imgSum_eq_tsum, tsum_of_nat_of_neg_add_one hs1 hs2, ← hs1.tsum_add hs2]
  have h0 := pair0_lower hε hε1 hθ1 hθ2
  have hle := (hs1.add hs2).le_tsum 0 (fun n _ => (pair_pos hε hθ hθε n).le)
  exact h0.trans (by simpa using hle)

/-! ## Near `π`, above -/

lemma ez_sub_le {z : ℝ} (_hz : 0 ≤ z) : Real.exp z - Real.exp (-z) ≤ 2 * z * Real.exp z := by
  have h := Real.add_one_le_exp (-2 * z)
  have e : Real.exp (-2 * z) * Real.exp z = Real.exp (-z) := by rw [← Real.exp_add]; ring_nf
  nlinarith [Real.exp_pos z]

/-- **The mirror pair `n` is at most `(4a²φ/ε) e^{−4πn(θ+πn)/ε}`**, `a = (2n+1)π`, `φ = π − θ`. -/
lemma pair_upper {ε θ : ℝ} (hε : 0 < ε) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ π) (n : ℕ) :
    imgTerm ε θ n + imgTerm ε θ (-((n : ℤ) + 1))
      ≤ 4 * ((2 * (n : ℝ) + 1) * π) ^ 2 * (π - θ) / ε * Real.exp (-(4 * π ^ 2 / ε)) ^ n := by
  unfold imgTerm
  push_cast
  have hπ := Real.pi_pos
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set a := (2 * (n : ℝ) + 1) * π with ha
  set φ := π - θ with hφ
  have hφ0 : 0 ≤ φ := by rw [hφ]; linarith
  have ha0 : 0 < a := by rw [ha]; positivity
  set z := 2 * a * φ / ε with _hz
  have hz0 : 0 ≤ z := by rw [_hz]; positivity
  -- the two terms with the Gaussian of `θ` factored out
  have e1 : Real.exp (-(4 * π * n * (θ + π * n) / ε))
      = Real.exp ((θ ^ 2 - a ^ 2 - φ ^ 2) / ε) * Real.exp z := by
    rw [← Real.exp_add, ha, hφ, _hz]; congr 1; field_simp; ring
  have e2 : Real.exp (-(4 * π * -((n : ℝ) + 1) * (θ + π * -((n : ℝ) + 1)) / ε))
      = Real.exp ((θ ^ 2 - a ^ 2 - φ ^ 2) / ε) * Real.exp (-z) := by
    rw [← Real.exp_add, ha, hφ, _hz]; congr 1; field_simp; ring
  have x1 : θ + 2 * π * n = a - φ := by rw [ha, hφ]; ring
  have x2 : θ + 2 * π * -((n : ℝ) + 1) = -(a + φ) := by rw [ha, hφ]; ring
  rw [e1, e2, x1, x2]
  set P := Real.exp ((θ ^ 2 - a ^ 2 - φ ^ 2) / ε) with hP
  have hP0 : 0 < P := Real.exp_pos _
  have hez := ez_sub_le hz0
  have hepz := Real.exp_pos z
  have hemz := Real.exp_pos (-z)
  -- `(a − φ)e^z − (a + φ)e^{−z} ≤ a(e^z − e^{−z}) ≤ 2az e^z`
  have hb : (a - φ) * (P * Real.exp z) + -(a + φ) * (P * Real.exp (-z)) ≤ P * (2 * a * z * Real.exp z) := by
    have : (a - φ) * (P * Real.exp z) + -(a + φ) * (P * Real.exp (-z))
        = P * (a * (Real.exp z - Real.exp (-z))) - P * φ * (Real.exp z + Real.exp (-z)) := by ring
    rw [this]
    have h1 : 0 ≤ P * φ * (Real.exp z + Real.exp (-z)) := by positivity
    have h2 : P * (a * (Real.exp z - Real.exp (-z))) ≤ P * (a * (2 * z * Real.exp z)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hez ha0.le) hP0.le
    nlinarith
  refine hb.trans ?_
  -- `P · 2az e^z = (4a²φ/ε) e^{−4πn(θ+πn)/ε} ≤ (4a²φ/ε) rⁿ`
  have e3 : P * (2 * a * z * Real.exp z) = 4 * a ^ 2 * φ / ε * Real.exp (-(4 * π * n * (θ + π * n) / ε)) := by
    rw [e1, _hz]; ring
  rw [e3, r_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  rw [neg_le_neg_iff, div_le_div_iff_of_pos_right hε]
  have hsq := nat_sq_ge n
  have h1 : 0 ≤ 4 * π * n * θ := by positivity
  have h2 : 4 * π ^ 2 * n ≤ 4 * π ^ 2 * n ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
  have e4 : 4 * π * n * (θ + π * n) = 4 * π * n * θ + 4 * π ^ 2 * n ^ 2 := by ring
  rw [e4]
  linarith

lemma odd_sq_le (n : ℕ) : (2 * (n : ℝ) + 1) ^ 2 ≤ 9 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    push_cast
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : (2 * ((k : ℝ) + 1) + 1) ^ 2 ≤ 9 * (2 * (k : ℝ) + 1) ^ 2 := by nlinarith
    rw [show (9 : ℝ) ^ (k + 1) = 9 ^ k * 9 from pow_succ 9 k]
    nlinarith

/-- **Near `π` the images are at most `8π²(π − θ)/ε`.** -/
theorem imgSum_le_near_pi {ε θ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ π) :
    imgSum ε θ ≤ 8 * π ^ 2 * (π - θ) / ε := by
  have hπ := Real.pi_pos
  have h3 := Real.pi_gt_three
  have hs1 := summable_pos hε hθ0 hθ2
  have hs2 := summable_neg (θ := θ) hε hθ0 hθ2
  set r := Real.exp (-(4 * π ^ 2 / ε)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  -- `9r ≤ 1/2`
  have h9r : 9 * r ≤ 1 / 2 := by
    have h40 : 36 ≤ 4 * π ^ 2 / ε := by rw [le_div_iff₀ hε]; nlinarith
    have hexp : (18 : ℝ) < Real.exp 36 := by
      have := Real.pow_div_factorial_le_exp 36 (by norm_num) 1
      norm_num at this
      linarith
    have h1 : r ≤ Real.exp (-36) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-36) = 1 / Real.exp 36 := by rw [Real.exp_neg, one_div]
    rw [h2] at h1
    have : 1 / Real.exp 36 < 1 / 18 := by
      rw [div_lt_div_iff₀ (Real.exp_pos 36) (by norm_num)]; linarith
    linarith
  have hgeo : Summable fun n : ℕ => 4 * π ^ 2 * (π - θ) / ε * (9 * r) ^ n :=
    (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
  have hbound : ∀ n : ℕ, imgTerm ε θ n + imgTerm ε θ (-((n : ℤ) + 1))
      ≤ 4 * π ^ 2 * (π - θ) / ε * (9 * r) ^ n := by
    intro n
    refine (pair_upper hε hθ0 hθ2 n).trans ?_
    have hodd := odd_sq_le n
    have hφ : 0 ≤ π - θ := by linarith
    have e : 4 * ((2 * (n : ℝ) + 1) * π) ^ 2 * (π - θ) / ε * r ^ n
        = 4 * π ^ 2 * (π - θ) / ε * r ^ n * (2 * (n : ℝ) + 1) ^ 2 := by ring
    rw [e, mul_pow]
    have h0 : 0 ≤ 4 * π ^ 2 * (π - θ) / ε * r ^ n := by positivity
    calc 4 * π ^ 2 * (π - θ) / ε * r ^ n * (2 * (n : ℝ) + 1) ^ 2
        ≤ 4 * π ^ 2 * (π - θ) / ε * r ^ n * 9 ^ n := mul_le_mul_of_nonneg_left hodd h0
      _ = 4 * π ^ 2 * (π - θ) / ε * (9 ^ n * r ^ n) := by ring
  rw [imgSum_eq_tsum, tsum_of_nat_of_neg_add_one hs1 hs2, ← hs1.tsum_add hs2]
  refine ((hs1.add hs2).tsum_le_tsum hbound hgeo).trans ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)]
  have hφ : 0 ≤ π - θ := by linarith
  have h0 : 0 ≤ 4 * π ^ 2 * (π - θ) / ε := by positivity
  have hinv : (1 - 9 * r)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  calc 4 * π ^ 2 * (π - θ) / ε * (1 - 9 * r)⁻¹ ≤ 4 * π ^ 2 * (π - θ) / ε * 2 :=
        mul_le_mul_of_nonneg_left hinv h0
    _ = 8 * π ^ 2 * (π - θ) / ε := by ring

/-! ## The ratio -/

/-- `rhat c θ = H_c⁴/(sin³θ H_{c/4})`: the tilt over its constant (`HeatJacobi.tilt_eq_img`). -/
def rhat (c θ : ℝ) : ℝ := imgSum c θ ^ 4 / (Real.sin θ ^ 3 * imgSum (c / 4) θ)

lemma tilt_eq_rhat {c θ : ℝ} (hc : 0 < c) (hθ : θ ∈ Ioo 0 π) (hq : imgSum (c / 4) θ ≠ 0) :
    YangMills.HeatSlope.tilt c θ = tiltConst c * rhat c θ := tilt_eq_img hc hθ hq

/-- **Near `π` the ratio is at most `1024π¹¹/c⁴`.** -/
theorem rhat_le_near_pi {c θ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hθ1 : π / 2 ≤ θ) (hθ2 : θ < π) :
    rhat c θ ≤ 1024 * π ^ 11 / c ^ 4 := by
  have hπ := Real.pi_pos
  have hc4 : 0 < c / 4 := by positivity
  have hup := imgSum_le_near_pi hc hc1 (by linarith) hθ2.le
  have hlo := imgSum_ge_near_pi hc4 (by linarith) hθ1 hθ2
  have hlo' := imgSum_ge_near_pi hc hc1 hθ1 hθ2
  set φ := π - θ with hφ
  have hφ0 : 0 < φ := by rw [hφ]; linarith
  have hφ2 : φ ≤ π / 2 := by rw [hφ]; linarith
  have hsin : Real.sin θ = Real.sin φ := by rw [hφ, Real.sin_pi_sub]
  have hsφ : 2 / π * φ ≤ Real.sin φ := Real.mul_le_sin hφ0.le hφ2
  have hs0 : 0 < Real.sin φ := lt_of_lt_of_le (by positivity) hsφ
  have hH0 : 0 < imgSum c θ := lt_of_lt_of_le (by linarith) hlo'
  have hq0 : 0 < imgSum (c / 4) θ := lt_of_lt_of_le (by linarith) hlo
  unfold rhat
  rw [hsin, div_le_div_iff₀ (by positivity) (by positivity)]
  -- `H_c⁴ c⁴ ≤ (8π²φ)⁴`, `sin³φ H_{c/4} ≥ (2φ/π)³ φ/2`
  have h1 : imgSum c θ ^ 4 * c ^ 4 ≤ (8 * π ^ 2 * φ) ^ 4 := by
    have : imgSum c θ * c ≤ 8 * π ^ 2 * φ := by rw [le_div_iff₀ hc] at hup; linarith
    calc imgSum c θ ^ 4 * c ^ 4 = (imgSum c θ * c) ^ 4 := by ring
      _ ≤ (8 * π ^ 2 * φ) ^ 4 := pow_le_pow_left₀ (by positivity) this 4
  have h2 : (2 / π * φ) ^ 3 * (φ / 2) ≤ Real.sin φ ^ 3 * imgSum (c / 4) θ :=
    mul_le_mul (pow_le_pow_left₀ (by positivity) hsφ 3) hlo (by positivity) (by positivity)
  have e : 1024 * π ^ 11 * ((2 / π * φ) ^ 3 * (φ / 2)) = (8 * π ^ 2 * φ) ^ 4 := by
    field_simp; ring
  calc imgSum c θ ^ 4 * c ^ 4 ≤ (8 * π ^ 2 * φ) ^ 4 := h1
    _ = 1024 * π ^ 11 * ((2 / π * φ) ^ 3 * (φ / 2)) := e.symm
    _ ≤ 1024 * π ^ 11 * (Real.sin φ ^ 3 * imgSum (c / 4) θ) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **Away from `π`, `0.9 ≤ rhat ≤ 5`**, for `c ≤ 1`. -/
theorem rhat_bounds_away {c θ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hθ0 : 0 < θ) (hθ2 : θ ≤ π / 2) :
    9 / 10 ≤ rhat c θ ∧ rhat c θ ≤ 5 := by
  have hπ := Real.pi_pos
  have hc4 : 0 < c / 4 := by positivity
  have hc41 : c / 4 ≤ 1 := by linarith
  have hσ1 := sNear_lt_thousandth hc hc1
  have hσ2 := sNear_lt_thousandth hc4 hc41
  have hs01 : 0 ≤ sNear c := (Real.exp_pos _).le
  have hs02 : 0 ≤ sNear (c / 4) := (Real.exp_pos _).le
  have hQ1 := Q_abs_le hc hc1 hθ0 hθ2
  have hQ2 := Q_abs_le hc4 hc41 hθ0 hθ2
  have hδ1 : 18 * sNear c / (1 - sNear c) ≤ 1 / 50 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hδ2 : 18 * sNear (c / 4) / (1 - sNear (c / 4)) ≤ 1 / 50 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have q1 := abs_le.mp (hQ1.trans hδ1)
  have q2 := abs_le.mp (hQ2.trans hδ2)
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hsl : Real.sin θ ≤ θ := Real.sin_le hθ0.le
  have hsj : 2 / π * θ ≤ Real.sin θ := Real.mul_le_sin hθ0.le hθ2
  unfold rhat
  rw [imgSum_eq_Q hc hc1 hθ0 hθ2, imgSum_eq_Q hc4 hc41 hθ0 hθ2]
  set u := Qsum c θ
  set v := Qsum (c / 4) θ
  have hv : 0 < 1 + v := by linarith
  have hden : 0 < Real.sin θ ^ 3 * (θ * (1 + v)) := by positivity
  have e : (θ * (1 + u)) ^ 4 = θ ^ 3 * (θ * (1 + u) ^ 4) := by ring
  constructor
  · rw [le_div_iff₀ hden]
    -- `0.9 sin³θ θ(1+v) ≤ θ⁴(1+u)⁴`
    have hs3 : Real.sin θ ^ 3 ≤ θ ^ 3 := pow_le_pow_left₀ hs.le hsl 3
    have hu4 : (49 / 50 : ℝ) ^ 4 ≤ (1 + u) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    have hθ3 : 0 ≤ θ ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hs3 (by positivity : (0 : ℝ) ≤ θ * (1 + v)),
      mul_le_mul_of_nonneg_left hu4 (by positivity : (0 : ℝ) ≤ θ ^ 3 * θ)]
  · rw [div_le_iff₀ hden]
    -- `θ⁴(1+u)⁴ ≤ 5 sin³θ θ(1+v)`: `θ ≤ (π/2) sin θ`
    have hθs : θ ≤ π / 2 * Real.sin θ := by
      have := mul_le_mul_of_nonneg_left hsj (by positivity : (0 : ℝ) ≤ π / 2)
      have e2 : π / 2 * (2 / π * θ) = θ := by field_simp
      linarith
    have hθ3 : θ ^ 3 ≤ (π / 2) ^ 3 * Real.sin θ ^ 3 := by
      have := pow_le_pow_left₀ hθ0.le hθs 3
      rw [mul_pow] at this; exact this
    have hu4 : (1 + u) ^ 4 ≤ (51 / 50 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have hπ3 : (π / 2) ^ 3 < 3.91 := by
      have := Real.pi_lt_d2
      have h0 : 0 < π / 2 := by positivity
      have h1 : π / 2 < 1.575 := by linarith
      calc (π / 2) ^ 3 < 1.575 ^ 3 := pow_lt_pow_left₀ h1 h0.le (by norm_num)
        _ < 3.91 := by norm_num
    have hS : 0 ≤ Real.sin θ ^ 3 := by positivity
    have hSθ : 0 ≤ Real.sin θ ^ 3 * θ := by positivity
    have hu0 : 0 ≤ (1 + u) ^ 4 := by positivity
    calc (θ * (1 + u)) ^ 4 = θ ^ 3 * (θ * (1 + u) ^ 4) := e
      _ ≤ (π / 2) ^ 3 * Real.sin θ ^ 3 * (θ * (1 + u) ^ 4) :=
          mul_le_mul_of_nonneg_right hθ3 (by positivity)
      _ = (π / 2) ^ 3 * (Real.sin θ ^ 3 * θ) * (1 + u) ^ 4 := by ring
      _ ≤ 3.91 * (Real.sin θ ^ 3 * θ) * (51 / 50 : ℝ) ^ 4 := by
          apply mul_le_mul _ hu4 hu0 (by positivity)
          exact mul_le_mul_of_nonneg_right hπ3.le hSθ
      _ ≤ 5 * (Real.sin θ ^ 3 * θ) * (49 / 50) := by nlinarith
      _ ≤ 5 * (Real.sin θ ^ 3 * (θ * (1 + v))) := by nlinarith

/-- **The ratio is at most `1024π¹¹/c⁴` on `(0, π)`**, for `c ≤ 1`. -/
theorem rhat_le {c θ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hθ : θ ∈ Ioo 0 π) : rhat c θ ≤ 1024 * π ^ 11 / c ^ 4 := by
  rcases le_or_gt θ (π / 2) with h | h
  · refine (rhat_bounds_away hc hc1 hθ.1 h).2.trans ?_
    have hπ := Real.pi_gt_three
    have hc4 : c ^ 4 ≤ 1 := pow_le_one₀ hc.le hc1
    rw [le_div_iff₀ (by positivity)]
    have : (3 : ℝ) ^ 11 ≤ π ^ 11 := pow_le_pow_left₀ (by norm_num) hπ.le 11
    nlinarith [pow_pos hc 4]
  · exact rhat_le_near_pi hc hc1 h.le hθ.2

end YangMills.HeatTiltBound
