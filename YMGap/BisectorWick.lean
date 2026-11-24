import YMGap.DiagonalBisector
import YMGap.WickAngle
import YMGap.GoldenArithmetic

/-!
# The gap between the diagonal's angle and the Wick angle (2026-11-24)

## Where this comes from

Tom, 2026-11-24: "its the mass gap between the 111 and the wick". `DiagonalBisector`: the duality on `ℤ_N` exchanges
the diagonal `[1, …, 1]/√N` and the axis, at the angle `θ_N = arccos(1/√N)` (for `N = 3` the magic angle `arctan √2`
between `[111]` and `[100]`, `WickAngle.magicAngle`), and the self-dual weight is the bisector, with half-angle
`x_N = tan²(θ_N/2)`. `WickAngle`: a step `q` is the hyperbolic angle `½ log q`, and its Wick angle is
`gd(½ log q)`, with `sin = (q − 1)/(q + 1)`.

## What is here

* `qN`, `mN`: the bisector's step `q_N = (√N + 1)/(√N − 1) = 1/x_N` and its gap `m_N = log q_N = −log x_N`
  (`qN_mul_xN`, `exp_mN`, `mN_eq_neg_log_xN`, `qN_ratio`).
* **`tanh_half_gap`**: `tanh(m_N/2) = 1/√N = cos θ_N`.
* **`wickAngle_qN`**: the Wick angle of `q_N` is `arcsin(1/√N)`; **`wick_complement`**: it and `θ_N` add up to a right
  angle. The gap `m_N` is the hyperbolic angle whose Wick rotation is the complement of the diagonal's angle.
* **`case_two`**: `q₂ = (1 + √2)²`, `m₂ = 4K` at the Kramers–Wannier point `K = ½ log(1 + √2)` (`ZNDuality.wilson_two_selfDual`),
  `sinh(m₂/2) = 1`, Wick angle `π/4`.
* **`case_three`**: `q₃ = 2 + √3` (the `[111]` odds), `m₃ = log(2 + √3)`, and the Wick angle is the complement of the
  magic angle.
* **`case_five`**: `q₅ = φ²`, `m₅ = 2 log φ = −log GoldenTree.goldenWeight`, the golden tree kernel's gap;
  `tanh(m₅/2) = 1/√5`, its amplitude; and `tanh(m₅/2) · m₅ = L(1, χ₅)` (`GoldenTree.golden_residue_eq_LFunction`).
* **`dvd_four_iff`**: `q_N = (A + B√N)/2` with `B = 4/(N − 1)`, and `(N − 1) ∣ 4` exactly for `N = 2, 3, 5`. There `q_N`
  is the unit `3 + 2√2`, `2 + √3`, `φ²` of `ℤ[√2]`, `ℤ[√3]`, `ℤ[φ]` (norm `q_N x_N = 1`), and `m_N` is twice the
  regulator of `ℚ(√2)`, the regulator of `ℚ(√3)`, and twice the regulator of `ℚ(√5)`. That is why the record's cases
  are `N = 2, 3, 5`.

## What it does not

* `m_N` is the gap of the bisector: at `N = 5` the golden tree kernel's gap, at `N = 3` the gauge field's Hagedorn
  `β` (`x = e^{−β}`), at `N = 2` four times the Kramers–Wannier coupling. It is not the mass gap of their theory, and
  nothing here bounds that.
* The unit statements are read off `dvd_four_iff` and the three explicit values; the ring of integers of `ℚ(√N)` is not
  used, and the regulators are named, not computed, except for `ℚ(√5)` (`GoldenArithmetic`).
* On no route.

Standard axioms (checked 2026-11-24).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.BisectorWick

open Real
open scoped goldenRatio
open YangMills.DiagonalBisector

/-- **The bisector's step** `q_N = (√N + 1)/(√N − 1) = 1/x_N`. -/
def qN (N : ℕ) : ℝ := (Real.sqrt N + 1) / (Real.sqrt N - 1)

/-- **The bisector's gap** `m_N = log q_N = −log x_N`. -/
def mN (N : ℕ) : ℝ := Real.log (qN N)

lemma sqrt_gt_one {N : ℕ} (hN : 2 ≤ N) : 1 < Real.sqrt N := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast (show 1 < N by omega))

lemma qN_pos {N : ℕ} (hN : 2 ≤ N) : 0 < qN N := by
  have := sqrt_gt_one hN; unfold qN; apply div_pos <;> linarith

lemma qN_mul_xN {N : ℕ} (hN : 2 ≤ N) : qN N * xN N = 1 := by
  have := sqrt_gt_one hN
  have h1 : Real.sqrt N - 1 ≠ 0 := (sub_pos.2 this).ne'
  have h2 : Real.sqrt N + 1 ≠ 0 := by positivity
  unfold qN xN
  field_simp

lemma exp_mN {N : ℕ} (hN : 2 ≤ N) : Real.exp (mN N) = qN N := Real.exp_log (qN_pos hN)

lemma mN_eq_neg_log_xN {N : ℕ} (hN : 2 ≤ N) : mN N = -Real.log (xN N) := by
  have h := qN_mul_xN hN
  unfold mN
  rw [eq_neg_iff_add_eq_zero, ← Real.log_mul (qN_pos hN).ne' (by intro h0; rw [h0, mul_zero] at h; norm_num at h), h,
    Real.log_one]

lemma qN_ratio {N : ℕ} (hN : 2 ≤ N) : (qN N - 1) / (qN N + 1) = 1 / Real.sqrt N := by
  have := sqrt_gt_one hN
  have h1 : Real.sqrt N - 1 ≠ 0 := (sub_pos.2 this).ne'
  have h0 : Real.sqrt N ≠ 0 := by positivity
  have h2 : Real.sqrt N + 1 + (Real.sqrt N - 1) ≠ 0 := by nlinarith
  unfold qN
  rw [div_sub_one h1, div_add_one h1, div_div_div_cancel_right₀ h1]
  field_simp
  ring

/-- **`tanh(m_N/2) = 1/√N`**: half the gap is the hyperbolic angle whose tanh is the cosine of the angle between the
diagonal and the axis. -/
theorem tanh_half_gap {N : ℕ} (hN : 2 ≤ N) : Real.tanh (mN N / 2) = 1 / Real.sqrt N := by
  rw [← qN_ratio hN, ← exp_mN hN]
  set m := mN N
  have hs : Real.exp (m / 2) ^ 2 = Real.exp m := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, ← hs]
  have hp := Real.exp_pos (m / 2)
  field_simp

/-- **The Wick angle of the bisector's step is `arcsin(1/√N)`.** -/
theorem wickAngle_qN {N : ℕ} (hN : 2 ≤ N) : WickAngle.wickAngle (qN N) = Real.arcsin (1 / Real.sqrt N) := by
  rw [WickAngle.wickAngle_eq_arcsin (qN_pos hN), qN_ratio hN]

/-- **The gap between the diagonal's angle and the Wick angle**: the Wick angle of `q_N = e^{m_N}` and the angle
`θ_N = arccos(1/√N)` between the diagonal and the axis add up to a right angle. -/
theorem wick_complement {N : ℕ} (hN : 2 ≤ N) :
    WickAngle.wickAngle (qN N) + Real.arccos (1 / Real.sqrt N) = π / 2 := by
  rw [wickAngle_qN hN, Real.arcsin_eq_pi_div_two_sub_arccos]; ring

/-! ## The three cases -/

/-- **`N = 2`**: `q₂ = (1 + √2)²`, the gap `m₂ = 4K` at the Kramers–Wannier point `K = ½ log(1 + √2)`, where
`sinh(m₂/4·2) = sinh 2K = 1`; the Wick angle is `π/4`. -/
theorem case_two : qN 2 = (1 + Real.sqrt 2) ^ 2 ∧ mN 2 = 4 * (Real.log (1 + Real.sqrt 2) / 2) ∧
    Real.sinh (mN 2 / 2) = 1 ∧ WickAngle.wickAngle (qN 2) = π / 4 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 1 < Real.sqrt 2 := sqrt_gt_one (N := 2) (by norm_num) |>.trans_eq' (by norm_num)
  have hq : qN 2 = (1 + Real.sqrt 2) ^ 2 := by
    unfold qN; push_cast
    rw [div_eq_iff (by linarith)]
    nlinarith [h2]
  have hm : mN 2 = 4 * (Real.log (1 + Real.sqrt 2) / 2) := by
    unfold mN; rw [hq, Real.log_pow]; push_cast; ring
  refine ⟨hq, hm, ?_, ?_⟩
  · rw [hm, show 4 * (Real.log (1 + Real.sqrt 2) / 2) / 2 = Real.log (1 + Real.sqrt 2) by ring, Real.sinh_eq,
      Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
    nlinarith [h2]
  · rw [wickAngle_qN (by norm_num)]
    push_cast
    rw [show (1 : ℝ) / Real.sqrt 2 = Real.sin (π / 4) by rw [Real.sin_pi_div_four]; field_simp; nlinarith [h2]]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

/-- **`N = 3`, the `[111]` axis**: `q₃ = 2 + √3` (the `[111]` odds), the gap `m₃ = log(2 + √3)`, and the Wick angle
is the complement of the magic angle `arctan √2`, the angle between `[111]` and `[100]`. -/
theorem case_three : qN 3 = 2 + Real.sqrt 3 ∧ mN 3 = Real.log (2 + Real.sqrt 3) ∧
    WickAngle.wickAngle (qN 3) + WickAngle.magicAngle = π / 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 1 < Real.sqrt 3 := sqrt_gt_one (N := 3) (by norm_num) |>.trans_eq' (by norm_num)
  have hq : qN 3 = 2 + Real.sqrt 3 := by
    unfold qN; push_cast
    rw [div_eq_iff (by linarith)]
    nlinarith [h3]
  have hmagic : Real.arccos (1 / Real.sqrt ((3 : ℕ) : ℝ)) = WickAngle.magicAngle := by
    have hc : Real.cos WickAngle.magicAngle = 1 / Real.sqrt 3 := by
      rw [WickAngle.magicAngle, Real.cos_arctan, Real.sq_sqrt (by norm_num)]; norm_num
    push_cast
    rw [← hc, Real.arccos_cos]
    · exact (Real.arctan_nonneg.2 (Real.sqrt_nonneg _))
    · exact (Real.arctan_lt_pi_div_two _).le.trans (by linarith [Real.pi_pos])
  refine ⟨hq, by unfold mN; rw [hq], ?_⟩
  rw [← hmagic]; exact wick_complement (by norm_num)

/-- **`N = 5`, the golden case**: `q₅ = φ²`, the gap `m₅ = 2 log φ` is the golden tree kernel's gap
(`GoldenTree.goldenWeight = φ⁻²`), `tanh(m₅/2) = 1/√5` its amplitude, and amplitude × gap is `L(1, χ₅)`. -/
theorem case_five : qN 5 = φ ^ 2 ∧ mN 5 = -Real.log GoldenTree.goldenWeight ∧
    Real.tanh (mN 5 / 2) = 1 / √5 ∧
    ((Real.tanh (mN 5 / 2) * mN 5 : ℝ) : ℂ) = DirichletCharacter.LFunction RH.Golden.chi5 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : 1 < Real.sqrt 5 := sqrt_gt_one (N := 5) (by norm_num) |>.trans_eq' (by norm_num)
  have hq : qN 5 = φ ^ 2 := by
    unfold qN; push_cast
    rw [div_eq_iff (by linarith), Real.goldenRatio]
    nlinarith [h5]
  have hm : mN 5 = -Real.log GoldenTree.goldenWeight := by
    unfold mN GoldenTree.goldenWeight; rw [hq, Real.log_inv, neg_neg]
  have ht : Real.tanh (mN 5 / 2) = 1 / √5 := by
    have := tanh_half_gap (N := 5) (by norm_num); push_cast at this; exact this
  refine ⟨hq, hm, ht, ?_⟩
  rw [ht, hm, ← GoldenTree.golden_residue_eq_LFunction]

/-- **Why `N = 2, 3, 5`**: `q_N = (A + B√N)/2` with `B = 4/(N − 1)`, an integer exactly when `N ∈ {2, 3, 5}`; there
`q_N` is the unit `3 + 2√2`, `2 + √3`, `φ²` of `ℤ[√2]`, `ℤ[√3]`, `ℤ[φ]`, of norm `q_N · x_N = 1`. -/
theorem dvd_four_iff {N : ℕ} (hN : 2 ≤ N) : (N - 1) ∣ 4 ↔ N = 2 ∨ N = 3 ∨ N = 5 := by
  constructor
  · intro h
    have hle : N - 1 ≤ 4 := Nat.le_of_dvd (by norm_num) h
    have h5 : N ≤ 5 := by omega
    interval_cases N <;> simp_all <;> omega
  · rintro (rfl | rfl | rfl) <;> norm_num

end YangMills.BisectorWick
