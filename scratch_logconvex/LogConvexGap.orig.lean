import Mathlib

/-!
# Log-convexity converter (`YMCentre/LogConvexGap.lean`)

PATH_PLAN (`coordination/notes/PATH_PLAN.md`) task T2, Lemmas C1/C2 of §1.4: the YM analog of
Landau's lemma. A one-sided Gram bound along arbitrarily large times on a set whose closure
contains the vacuum complement forces the contraction bound everywhere on that complement.

* `seq_ratio_le`: a nonnegative log-convex sequence bounded by `K c^{2s}` along arbitrarily
  large `s` has first ratio at most `c`.
* `norm_le_of_gram_windows` (C1): `‖S ψ‖ ≤ e^{-m} ‖ψ‖` for a symmetric bounded `S`.
* `discrete_gap_of_windows`: the discrete-time (transfer-matrix) form on the vacuum complement.
  It needs the window bound for EVERY element of `D` and `Ω^⊥ ⊆ closure D`; it does not pass
  from generators to their span. The continuous-time C2, which does (generator-only
  hypotheses), is `semigroup_gap_of_windows` in `YMCentre/LogConvexSemigroup.lean`.

Mathlib only; real inner-product spaces (the OS reconstruction uses `InnerProductSpace ℝ`);
no spectral theorem, no completeness, no positivity of `T`. Nothing here is about Yang–Mills.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.LogConvexGap

/-- Real-sequence core of the converter. If `n ≥ 0`, `n (k+1)^2 ≤ n k * n (k+2)` (log-convexity)
and `n s ^ 2 ≤ K (c^2)^s` for arbitrarily large `s`, then `n 1 ≤ c * n 0`. -/
theorem seq_ratio_le {n : ℕ → ℝ} (hn : ∀ k, 0 ≤ n k)
    (hlc : ∀ k, n (k + 1) ^ 2 ≤ n k * n (k + 2)) {c K : ℝ} (hc : 0 < c)
    (hwin : ∀ s₀ : ℕ, ∃ s ≥ s₀, n s ^ 2 ≤ K * (c ^ 2) ^ s) :
    n 1 ≤ c * n 0 := by
  by_contra hcon
  have hcon : c * n 0 < n 1 := not_le.mp hcon
  have h0 : 0 < n 0 := by
    rcases (hn 0).lt_or_eq with h | h
    · exact h
    · exfalso
      have h1 : n 1 ^ 2 ≤ 0 := by simpa [← h] using hlc 0
      have h1' : n 1 = 0 := by nlinarith [hn 1, sq_nonneg (n 1)]
      rw [← h, h1', mul_zero] at hcon
      exact lt_irrefl 0 hcon
  set r := n 1 / n 0 with hr
  have hcr : c < r := by rw [hr, lt_div_iff₀ h0]; exact hcon
  have hr0 : 0 < r := hc.trans hcr
  have key : ∀ k, 0 < n k ∧ r * n k ≤ n (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨h0, by rw [hr, div_mul_cancel₀ _ h0.ne']⟩
    | succ k ih =>
      obtain ⟨hk, hk1⟩ := ih
      have hpos : 0 < n (k + 1) := lt_of_lt_of_le (mul_pos hr0 hk) hk1
      refine ⟨hpos, ?_⟩
      have h2 : r * n (k + 1) * n k ≤ n (k + 1 + 1) * n k := by
        calc r * n (k + 1) * n k = (r * n k) * n (k + 1) := by ring
          _ ≤ n (k + 1) * n (k + 1) := mul_le_mul_of_nonneg_right hk1 hpos.le
          _ = n (k + 1) ^ 2 := by ring
          _ ≤ n k * n (k + 2) := hlc k
          _ = n (k + 1 + 1) * n k := by ring
      exact le_of_mul_le_mul_right h2 hk
  have geom : ∀ k, r ^ k * n 0 ≤ n k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc r ^ (k + 1) * n 0 = r * (r ^ k * n 0) := by ring
        _ ≤ r * n k := mul_le_mul_of_nonneg_left ih hr0.le
        _ ≤ n (k + 1) := (key k).2
  set q := (r / c) ^ 2 with hq
  have hq1 : 1 < q := by
    have h1 : 1 < r / c := (one_lt_div hc).mpr hcr
    rw [hq]; nlinarith
  obtain ⟨s₁, hs₁⟩ := pow_unbounded_of_one_lt (K / n 0 ^ 2) hq1
  obtain ⟨s, hs, hbound⟩ := hwin s₁
  have hqs : K / n 0 ^ 2 < q ^ s := lt_of_lt_of_le hs₁ (pow_le_pow_right₀ hq1.le hs)
  have hlow : (r ^ s * n 0) ^ 2 ≤ n s ^ 2 :=
    pow_le_pow_left₀ (by positivity) (geom s) 2
  have hrc : (r / c) ^ 2 * c ^ 2 = r ^ 2 := by
    rw [div_pow, div_mul_cancel₀ _ (by positivity)]
  have heq : (r ^ s * n 0) ^ 2 = (q ^ s * n 0 ^ 2) * (c ^ 2) ^ s := by
    rw [hq, mul_comm (((r / c) ^ 2) ^ s) _, mul_assoc, ← mul_pow, hrc]
    ring
  have hc2 : 0 < (c ^ 2) ^ s := by positivity
  have hfin : q ^ s * n 0 ^ 2 ≤ K := by
    have h := hlow.trans hbound
    rw [heq] at h
    exact le_of_mul_le_mul_right h hc2
  rw [div_lt_iff₀ (by positivity)] at hqs
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Log-convexity of `k ↦ ‖S^[k] ψ‖` for a symmetric `S`: Cauchy–Schwarz on
`‖S^{k+1}ψ‖² = ⟨S^k ψ, S^{k+2} ψ⟩`. -/
theorem norm_iterate_sq_le {S : H →L[ℝ] H}
    (hS : ∀ x y : H, inner ℝ (S x) y = inner ℝ x (S y)) (ψ : H) (k : ℕ) :
    ‖S^[k + 1] ψ‖ ^ 2 ≤ ‖S^[k] ψ‖ * ‖S^[k + 2] ψ‖ := by
  have e1 : S^[k + 1] ψ = S (S^[k] ψ) := Function.iterate_succ_apply' _ _ _
  have e2 : S^[k + 2] ψ = S (S^[k + 1] ψ) := Function.iterate_succ_apply' _ _ _
  rw [← real_inner_self_eq_norm_sq]
  calc inner ℝ (S^[k + 1] ψ) (S^[k + 1] ψ)
      = inner ℝ (S (S^[k] ψ)) (S^[k + 1] ψ) := by rw [← e1]
    _ = inner ℝ (S^[k] ψ) (S (S^[k + 1] ψ)) := hS _ _
    _ = inner ℝ (S^[k] ψ) (S^[k + 2] ψ) := by rw [← e2]
    _ ≤ ‖S^[k] ψ‖ * ‖S^[k + 2] ψ‖ := real_inner_le_norm _ _

/-- **Lemma C1 (discrete converter).** A symmetric bounded `S` with
`‖S^s ψ‖² ≤ K e^{-2ms}` for arbitrarily large `s` satisfies `‖S ψ‖ ≤ e^{-m} ‖ψ‖`. -/
theorem norm_le_of_gram_windows {S : H →L[ℝ] H}
    (hS : ∀ x y : H, inner ℝ (S x) y = inner ℝ x (S y)) (ψ : H) {m K : ℝ}
    (hwin : ∀ s₀ : ℕ, ∃ s ≥ s₀, ‖S^[s] ψ‖ ^ 2 ≤ K * Real.exp (-(2 * m * s))) :
    ‖S ψ‖ ≤ Real.exp (-m) * ‖ψ‖ := by
  have hexp : ∀ s : ℕ, Real.exp (-(2 * m * s)) = (Real.exp (-m) ^ 2) ^ s := by
    intro s
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h := seq_ratio_le (n := fun k => ‖S^[k] ψ‖) (fun k => norm_nonneg _)
    (fun k => norm_iterate_sq_le hS ψ k) (c := Real.exp (-m)) (K := K) (Real.exp_pos _)
    (fun s₀ => by
      obtain ⟨s, hs, hb⟩ := hwin s₀
      exact ⟨s, hs, by rw [← hexp]; exact hb⟩)
  simpa using h

/-- **Discrete-time converter on the vacuum complement** (lattice transfer-matrix form). If `S` is
symmetric, fixes `Ω`, and every `ψ` in a set `D` whose closure contains `Ω^⊥` has
`‖S^s ψ‖² ≤ K_ψ e^{-2ms}` for arbitrarily large `s`, then `‖S^n φ‖ ≤ e^{-mn} ‖φ‖` on `Ω^⊥`. -/
theorem discrete_gap_of_windows (Ω : H) {S : H →L[ℝ] H}
    (hS : ∀ x y : H, inner ℝ (S x) y = inner ℝ x (S y)) (hSΩ : S Ω = Ω)
    (D : Set H) (hDdense : ∀ φ, inner ℝ Ω φ = 0 → φ ∈ closure D) {m : ℝ}
    (hwin : ∀ ψ ∈ D, ∃ K : ℝ, ∀ s₀ : ℕ, ∃ s ≥ s₀,
      ‖S^[s] ψ‖ ^ 2 ≤ K * Real.exp (-(2 * m * s))) :
    ∀ (n : ℕ) (φ : H), inner ℝ Ω φ = 0 → ‖S^[n] φ‖ ≤ Real.exp (-m * n) * ‖φ‖ := by
  have hclosed : IsClosed {φ : H | ‖S φ‖ ≤ Real.exp (-m) * ‖φ‖} :=
    isClosed_le (continuous_norm.comp S.continuous) (continuous_const.mul continuous_norm)
  have hD : D ⊆ {φ : H | ‖S φ‖ ≤ Real.exp (-m) * ‖φ‖} := by
    intro ψ hψ
    obtain ⟨K, hK⟩ := hwin ψ hψ
    exact norm_le_of_gram_windows hS ψ hK
  have hstep : ∀ φ : H, inner ℝ Ω φ = 0 → ‖S φ‖ ≤ Real.exp (-m) * ‖φ‖ :=
    fun φ hφ => closure_minimal hD hclosed (hDdense φ hφ)
  have hperp : ∀ φ : H, inner ℝ Ω φ = 0 → inner ℝ Ω (S φ) = 0 := by
    intro φ hφ
    rw [← hS, hSΩ, hφ]
  intro n
  induction n with
  | zero => intro φ _; simp
  | succ n ih =>
    intro φ hφ
    have hperpn : ∀ j : ℕ, inner ℝ Ω (S^[j] φ) = 0 := by
      intro j
      induction j with
      | zero => simpa using hφ
      | succ j ihj => rw [Function.iterate_succ_apply']; exact hperp _ ihj
    rw [Function.iterate_succ_apply']
    calc ‖S (S^[n] φ)‖ ≤ Real.exp (-m) * ‖S^[n] φ‖ := hstep _ (hperpn n)
      _ ≤ Real.exp (-m) * (Real.exp (-m * n) * ‖φ‖) :=
          mul_le_mul_of_nonneg_left (ih φ hφ) (Real.exp_pos _).le
      _ = Real.exp (-m * ↑(n + 1)) * ‖φ‖ := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring

end YMCentre.LogConvexGap
