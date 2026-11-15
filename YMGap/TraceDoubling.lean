import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The doubling criterion for torus partition functions (2026-11-15)

OpenAI's proofs of a mass gap for the two-dimensional `O(3)` and `O(4)` models
(`openai-math/preprints/The-canonical-massive-continuum-limit-of-the-two-dimensional-O3-model-October-4-2026`,
section "Trace estimates uniform in the cutoff"; `Sharp-mass-bounds-for-the-two-dimensional-O4-model-September-23-2026`,
section "finite-volume") reduce a gap that is uniform in the volume to one inequality between partition functions
of tori at one box size. This file is the part of that argument that uses no measure and no operator: the
recursion.

Let `L n w` be the logarithm of the partition function of the torus with time period `n` and spatial period `w`.

* `p L n w = 2 L n w − L (2n) w`, `q L n w = 2 L n w − L n (2w)`: the defects of doubling one direction. With
  `Z(n, w) = Tr K_w^n = Σ λ_i^n` for a positive transfer operator, `e^{−p} = Σ t_i²` for the weights
  `t_i = λ_i^n / Σ λ_j^n`, so `p ≥ 0`, and `p` measures the weight of the excited states in the trace.
* `Δ L n w = 4 L n w − L (2n) (2w)`: the defect of doubling both directions. Every contribution to `L`
  proportional to the area `n w` cancels in it.
* `delta_eq_p`, `delta_eq_q`, `q_double`: the identities between them.
* `Positivity L`: the two defects are nonnegative, and each squares when its own direction is doubled
  (`p (2n) w ≤ 4 (p n w)²` when `p n w ≤ 1/4`). For a positive transfer operator this is the concentration of the
  trace on the largest eigenvalue; it is a hypothesis here.
* **`delta_double`**: if `Δ L n w ≤ 2⁻¹⁰` then `Δ L (2n) (2w) ≤ 64 (Δ L n w)²`.
* **`delta_iterate`**: if `Δ L n w ≤ 2⁻¹⁰` then `Δ L (2ᵏn) (2ᵏw) ≤ (1/64) (1/2)^(2ᵏ)` for every `k`.
* **`gap_of_delta`**: if moreover the ratio `r w` of the second to the first eigenvalue at spatial period `w`
  satisfies `r w ^ n ≤ 2 p L n w` whenever `p L n w ≤ 1/4`, then on squares
  `r (2ᵏn) ≤ exp(−log 2 / n)` for every `k`: a gap of `log 2 / n` per step at every larger volume.

So one number at one box, `Δ L n n ≤ 2⁻¹⁰`, gives a gap at all larger volumes. No observable and no vacuum
subtraction enters the hypothesis.

## What is not here

The hypotheses `Positivity L` and the eigenvalue bound for a transfer operator (the "concentration of the transfer
trace", an inequality between finitely or countably many nonnegative numbers), and their verification for the
Wilson lattice measure. The lattice of the submission has one side length in all four directions, so tori with
different periods, and the transfer operators in the four directions, are not among its public objects. In four
dimensions the recursion has four directions in place of two. None of that is done.
-/

set_option autoImplicit false

namespace YangMills.TraceDoubling

variable (L : ℕ → ℕ → ℝ)

/-- The defect of doubling the time period. -/
def p (n w : ℕ) : ℝ := 2 * L n w - L (2 * n) w

/-- The defect of doubling the spatial period. -/
def q (n w : ℕ) : ℝ := 2 * L n w - L n (2 * w)

/-- The defect of doubling both periods. Contributions to `L` proportional to the area cancel. -/
def Δ (n w : ℕ) : ℝ := 4 * L n w - L (2 * n) (2 * w)

lemma delta_eq_p (n w : ℕ) : Δ L n w = 2 * p L n w + q L (2 * n) w := by
  unfold Δ p q; ring

lemma delta_eq_q (n w : ℕ) : Δ L n w = 2 * q L n w + p L n (2 * w) := by
  unfold Δ p q; ring

lemma q_double (n w : ℕ) :
    q L (2 * (2 * n)) w = 2 * q L (2 * n) w - 2 * p L (2 * n) w + p L (2 * n) (2 * w) := by
  unfold p q; ring

/-- An area term cancels in `Δ`: adding `c · n · w` to `L` does not change it. -/
lemma delta_add_area (c : ℝ) (n w : ℕ) :
    Δ (fun n w => L n w + c * (n : ℝ) * (w : ℝ)) n w = Δ L n w := by
  unfold Δ
  push_cast
  ring

/-- **The positivity input.** Both one-direction defects are nonnegative, and each squares when its own direction
is doubled. -/
structure Positivity : Prop where
  p_nonneg : ∀ n w, 0 ≤ p L n w
  q_nonneg : ∀ n w, 0 ≤ q L n w
  p_sq : ∀ n w, p L n w ≤ 1 / 4 → p L (2 * n) w ≤ 4 * p L n w ^ 2
  q_sq : ∀ n w, q L n w ≤ 1 / 4 → q L n (2 * w) ≤ 4 * q L n w ^ 2

variable {L}

lemma delta_nonneg (h : Positivity L) (n w : ℕ) : 0 ≤ Δ L n w := by
  rw [delta_eq_p]
  have h1 := h.p_nonneg n w
  have h2 := h.q_nonneg (2 * n) w
  linarith

/-- **One doubling.** A small defect squares, up to the factor 64. -/
theorem delta_double (h : Positivity L) (n w : ℕ) (hΔ : Δ L n w ≤ 1 / 1024) :
    Δ L (2 * n) (2 * w) ≤ 64 * Δ L n w ^ 2 := by
  have hD0 := delta_nonneg h n w
  -- the two one-direction defects at the doubled periods are at most the defect
  have hq1 : q L (2 * n) w ≤ Δ L n w := by
    have := delta_eq_p L n w
    have := h.p_nonneg n w
    linarith
  have hp1 : p L n (2 * w) ≤ Δ L n w := by
    have := delta_eq_q L n w
    have := h.q_nonneg n w
    linarith
  have hp1' : 0 ≤ p L n (2 * w) := h.p_nonneg _ _
  have hq1' : 0 ≤ q L (2 * n) w := h.q_nonneg _ _
  -- double time at width `2w`
  have hp2 : p L (2 * n) (2 * w) ≤ 4 * Δ L n w ^ 2 := by
    have h1 := h.p_sq n (2 * w) (by linarith)
    have h2 : p L n (2 * w) ^ 2 ≤ Δ L n w ^ 2 := pow_le_pow_left₀ hp1' hp1 2
    linarith
  -- the interchanged identity
  have hq2 : q L (2 * (2 * n)) w ≤ 3 * Δ L n w := by
    rw [q_double]
    have h1 := h.p_nonneg (2 * n) w
    have h2 : 4 * Δ L n w ^ 2 ≤ Δ L n w := by nlinarith
    linarith
  have hq2' : 0 ≤ q L (2 * (2 * n)) w := h.q_nonneg _ _
  -- double space at time `4n`
  have hq3 : q L (2 * (2 * n)) (2 * w) ≤ 36 * Δ L n w ^ 2 := by
    have h1 := h.q_sq (2 * (2 * n)) w (by linarith)
    have h2 : q L (2 * (2 * n)) w ^ 2 ≤ (3 * Δ L n w) ^ 2 := pow_le_pow_left₀ hq2' hq2 2
    nlinarith
  rw [delta_eq_p L (2 * n) (2 * w)]
  nlinarith [sq_nonneg (Δ L n w)]

/-- **Repeated doubling.** If the defect at one box is at most `2⁻¹⁰`, it decreases doubly exponentially along the
doublings of the box. -/
theorem delta_iterate (h : Positivity L) (n w : ℕ) (hΔ : Δ L n w ≤ 1 / 1024) (k : ℕ) :
    Δ L (2 ^ k * n) (2 ^ k * w) ≤ 1 / 64 * (1 / 2 : ℝ) ^ (2 ^ k) := by
  have hD0 := delta_nonneg h n w
  -- the stronger statement that iterates
  have key : ∀ k : ℕ, 64 * Δ L (2 ^ k * n) (2 ^ k * w) ≤ (1 / 16 : ℝ) ^ (2 ^ k) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, one_mul, pow_one]
      linarith
    | succ k ih =>
      have hk0 := delta_nonneg h (2 ^ k * n) (2 ^ k * w)
      have hsmall : Δ L (2 ^ k * n) (2 ^ k * w) ≤ 1 / 1024 := by
        have h16 : (1 / 16 : ℝ) ^ (2 ^ k) ≤ 1 / 16 := by
          calc (1 / 16 : ℝ) ^ (2 ^ k) ≤ (1 / 16 : ℝ) ^ 1 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.one_le_two_pow)
            _ = 1 / 16 := pow_one _
        linarith
      have hstep := delta_double h (2 ^ k * n) (2 ^ k * w) hsmall
      have e1 : 2 ^ (k + 1) * n = 2 * (2 ^ k * n) := by ring
      have e2 : 2 ^ (k + 1) * w = 2 * (2 ^ k * w) := by ring
      rw [e1, e2]
      have hsq : (64 * Δ L (2 ^ k * n) (2 ^ k * w)) ^ 2 ≤ ((1 / 16 : ℝ) ^ (2 ^ k)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) ih 2
      have hpow : ((1 / 16 : ℝ) ^ (2 ^ k)) ^ 2 = (1 / 16 : ℝ) ^ (2 ^ (k + 1)) := by
        rw [← pow_mul, pow_succ]
      rw [hpow] at hsq
      nlinarith
  have h2 : (1 / 16 : ℝ) ^ (2 ^ k) ≤ (1 / 2 : ℝ) ^ (2 ^ k) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have := key k
  linarith

/-- **The gap at every larger volume.** Let `r w` be the ratio of the second to the first eigenvalue of the
transfer operator at spatial period `w`, with `r w ^ n ≤ 2 p L n w` whenever `p L n w ≤ 1/4`. If the defect of the
square box of side `n` is at most `2⁻¹⁰`, then `r (2ᵏn) ≤ exp(−log 2 / n)` for every `k`. -/
theorem gap_of_delta (h : Positivity L) (r : ℕ → ℝ) (hr0 : ∀ w, 0 ≤ r w)
    (hr : ∀ n w, p L n w ≤ 1 / 4 → r w ^ n ≤ 2 * p L n w) (n : ℕ) (hn : 0 < n)
    (hΔ : Δ L n n ≤ 1 / 1024) (k : ℕ) :
    r (2 ^ k * n) ≤ Real.exp (-Real.log 2 / n) := by
  have hit := delta_iterate h n n hΔ k
  have hD0 := delta_nonneg h (2 ^ k * n) (2 ^ k * n)
  have hhalf : (1 / 2 : ℝ) ^ (2 ^ k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  -- the time defect of the square is at most half its doubling defect
  have hp : 2 * p L (2 ^ k * n) (2 ^ k * n) ≤ Δ L (2 ^ k * n) (2 ^ k * n) := by
    rw [delta_eq_p]
    have := h.q_nonneg (2 * (2 ^ k * n)) (2 ^ k * n)
    linarith
  have hp4 : p L (2 ^ k * n) (2 ^ k * n) ≤ 1 / 4 := by linarith
  have h1 : r (2 ^ k * n) ^ (2 ^ k * n) ≤ (1 / 2 : ℝ) ^ (2 ^ k) := by
    have := hr (2 ^ k * n) (2 ^ k * n) hp4
    linarith
  -- `exp(−log 2 / n) ^ (2ᵏ n) = (1/2)^(2ᵏ)`
  have hexp : Real.exp (-Real.log 2 / n) ^ (2 ^ k * n) = (1 / 2 : ℝ) ^ (2 ^ k) := by
    rw [← Real.exp_nat_mul]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have e : ((2 ^ k * n : ℕ) : ℝ) * (-Real.log 2 / n) = (2 ^ k : ℕ) * Real.log (1 / 2) := by
      rw [one_div, Real.log_inv]
      push_cast
      field_simp
    rw [e, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [← hexp] at h1
  have hm : 2 ^ k * n ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ two_ne_zero) hn.ne'
  exact (pow_le_pow_iff_left₀ (hr0 _) (Real.exp_pos _).le hm).mp h1

end YangMills.TraceDoubling
