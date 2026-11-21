theorem dk_cos_aux (s θ : ℝ) (x : ℕ) :
    dk (2 * s * Real.cos θ) (s ^ 2) x = 2 * s ^ x * Real.cos (x * θ) ∧
      dk (2 * s * Real.cos θ) (s ^ 2) (x + 1) = 2 * s ^ (x + 1) * Real.cos ((x + 1 : ℕ) * θ) := by
  induction x with
  | zero => exact ⟨by simp [dk], by simp [dk]⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [dk_succ_succ, ih.1, ih.2]
    have hc : Real.cos ((n + 1 + 1 : ℕ) * θ) =
        2 * Real.cos θ * Real.cos ((n + 1 : ℕ) * θ) - Real.cos (n * θ) := by
      have e1 : ((n + 1 + 1 : ℕ) : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
      have e2 : (n : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
      rw [e1, e2, Real.cos_add, Real.cos_sub]
      ring
    rw [hc]
    ring

/-- **A rung multiplies the angle.** With `λ = 2s cos θ` and `q = s²`, the rung `x` is `2 s^x cos(xθ)`. -/
theorem dk_cos (s θ : ℝ) (x : ℕ) : dk (2 * s * Real.cos θ) (s ^ 2) x = 2 * s ^ x * Real.cos (x * θ) :=
  (dk_cos_aux s θ x).1

/-- **Every rung from the first.** If `λ² ≤ 4q` (`q > 0`) there is an angle `θ` with `λ = 2√q cos θ`; every rung is
`2 q^{x/2} cos(xθ)` and its deficit is `4q^x − (rung)² = 4q^x sin²(xθ)`. -/
theorem rung_angle (lam q : ℝ) (hq : 0 < q) (h : lam ^ 2 ≤ 4 * q) :
    ∃ θ : ℝ, lam = 2 * Real.sqrt q * Real.cos θ ∧
      ∀ x : ℕ, dk lam q x = 2 * Real.sqrt q ^ x * Real.cos (x * θ) ∧
        4 * q ^ x - dk lam q x ^ 2 = 4 * q ^ x * Real.sin (x * θ) ^ 2 := by
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hs2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
  have ht2 : (lam / (2 * Real.sqrt q)) ^ 2 ≤ 1 := by
    rw [div_pow, mul_pow, hs2, div_le_one (by positivity)]
    linarith
  obtain ⟨h1, h2⟩ := abs_le.mp (sq_le_one_iff_abs_le_one _ |>.mp ht2)
  have hl : lam = 2 * Real.sqrt q * Real.cos (Real.arccos (lam / (2 * Real.sqrt q))) := by
    rw [Real.cos_arccos h1 h2]
    field_simp
  refine ⟨Real.arccos (lam / (2 * Real.sqrt q)), hl, fun x => ?_⟩
  have hd : dk lam q x = 2 * Real.sqrt q ^ x * Real.cos (x * Real.arccos (lam / (2 * Real.sqrt q))) := by
    have := dk_cos (Real.sqrt q) (Real.arccos (lam / (2 * Real.sqrt q))) x
    rw [← hl, hs2] at this
    exact this
  refine ⟨hd, ?_⟩
  have hpow : (Real.sqrt q ^ x) ^ 2 = q ^ x := by rw [← pow_mul, mul_comm, pow_mul, hs2]
  rw [hd, mul_pow, mul_pow, hpow, Real.sin_sq]
  ring

/-- Under `λ² ≤ 4q` every rung is under its bound: `(rung x)² ≤ 4q^x`. -/
theorem dk_sq_le (lam q : ℝ) (hq : 0 < q) (h : lam ^ 2 ≤ 4 * q) (x : ℕ) : dk lam q x ^ 2 ≤ 4 * q ^ x := by
  obtain ⟨θ, -, hθ⟩ := rung_angle lam q hq h
  have h1 := (hθ x).2
  have h2 : 0 ≤ 4 * q ^ x * Real.sin (x * θ) ^ 2 := by positivity
  linarith
