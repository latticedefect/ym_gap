import YMGap.TraceConcentration

/-!
# A partition function that is a trace in both directions (2026-11-17)

`YMGap/TraceDoubling.lean` proves the doubling criterion for an abstract `L n w` under the hypothesis
`Positivity L`; `YMGap/TraceConcentration.lean` proves, for one finite spectrum, the inequalities that make up that
hypothesis in one direction. This file joins them (plan step T3; `trace.tex`, Lemma "Concentration of the transfer
trace" and Proposition "Rectangular doubling criterion").

## What is here

* `defect Z n = 2 log Z n − log Z (2n)` for a function of one period, and `Concentrates Z`: the defect is
  nonnegative and squares when the period is doubled, once it is at most `1/4`. This is the small interface that
  both the finite spectrum (`Spectrum.concentrates`, here) and the countable spectrum
  (`YMGap/TraceCountable.lean`) feed.
* **`positivity_of_concentrates`**: if `Z n w` concentrates in `n` at every `w` and in `w` at every `n`, then
  `L n w = log Z n w` satisfies `TraceDoubling.Positivity L`.
* **`positivity_of_traces`**: the same when `Z n w = (S w).Z n` and `Z n w = (S' n).Z w` for two families of finite
  spectra, the index types depending on the period (`ι w`, `ι' n`).
* **`ratio_le_of_delta`**: the gap step of `TraceDoubling.gap_of_delta`, with the eigenvalue bound required only at
  the square boxes `2ᵏn` where it is used.
* **`gap_of_concentrates`**, **`gap_of_traces`**: if the box defect at side `n` is at most `2⁻¹⁰`, every non-top
  eigenvalue of `S (2ᵏn)` is at most `exp(−log 2 / n)` times the top one, for every `k`.

## Why not `gap_of_delta` itself

Its hypothesis `hr : ∀ n w, p L n w ≤ 1/4 → r w ^ n ≤ 2 p L n w` quantifies over the time period `n = 0` as well.
There `r w ^ 0 = 1` and `p L 0 w = log Z(0, w) = log (card (ι w))`, so `hr` fails at every `w` whose spectrum has a
single element, whatever `r` is. `ratio_le_of_delta` is proved from `delta_iterate` and `delta_eq_p` exactly as
`gap_of_delta` is, but asks for the bound only at the period it uses. No constant changes: the conclusion is the
one of `gap_of_delta` and of `trace.tex` (eq. `trace-width-gap`).

## What this is not

The two representations of `Z` are hypotheses. For the Wilson tori, the transfer operators in two directions,
and the equality of their traces (plan steps T5, T6), are not constructed here. `trace.tex` assumes `n, w ≥ 4`;
nothing here needs it.
-/

set_option autoImplicit false

namespace YangMills.TraceFamily

open YangMills.TraceDoubling YangMills.TraceConcentration

/-- The defect of doubling the period of a function of one period. -/
noncomputable def defect (Z : ℕ → ℝ) (n : ℕ) : ℝ := 2 * Real.log (Z n) - Real.log (Z (2 * n))

/-- **The interface.** The defect of doubling is nonnegative, and squares when the period is doubled once it is at
most `1/4`. -/
structure Concentrates (Z : ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ defect Z n
  double : ∀ n, defect Z n ≤ 1 / 4 → defect Z (2 * n) ≤ 4 * defect Z n ^ 2

lemma p_log_eq (Z : ℕ → ℕ → ℝ) (n w : ℕ) :
    p (fun n w => Real.log (Z n w)) n w = defect (fun n => Z n w) n := rfl

lemma q_log_eq (Z : ℕ → ℕ → ℝ) (n w : ℕ) :
    q (fun n w => Real.log (Z n w)) n w = defect (fun w => Z n w) w := rfl

/-- **Concentration in both directions is the positivity input.** If `Z n w` concentrates in the time period at
every spatial period and in the spatial period at every time period, then `log Z` satisfies `Positivity`. -/
theorem positivity_of_concentrates (Z : ℕ → ℕ → ℝ) (h₁ : ∀ w, Concentrates (fun n => Z n w))
    (h₂ : ∀ n, Concentrates (fun w => Z n w)) : Positivity (fun n w => Real.log (Z n w)) where
  p_nonneg n w := (h₁ w).nonneg n
  q_nonneg n w := (h₂ n).nonneg w
  p_sq n w h := (h₁ w).double n h
  q_sq n w h := (h₂ n).double w h

/-- A finite spectrum concentrates (`Spectrum.p_nonneg`, `Spectrum.p_double_le`). -/
theorem _root_.YangMills.TraceConcentration.Spectrum.concentrates {ι : Type*} [Fintype ι] (S : Spectrum ι) :
    Concentrates S.Z := by
  classical
  exact ⟨S.p_nonneg, S.p_double_le⟩

/-- **A trace in both directions satisfies `Positivity`.** Let `Z n w = (S w).Z n` for a family of finite spectra
indexed by the spatial period, and `Z n w = (S' n).Z w` for a family indexed by the time period. Then
`L n w = log Z n w` satisfies `TraceDoubling.Positivity L`. -/
theorem positivity_of_traces {ι ι' : ℕ → Type*} [∀ w, Fintype (ι w)] [∀ n, Fintype (ι' n)]
    (S : ∀ w, Spectrum (ι w)) (S' : ∀ n, Spectrum (ι' n)) (Z : ℕ → ℕ → ℝ)
    (hZ : ∀ n w, Z n w = (S w).Z n) (hZ' : ∀ n w, Z n w = (S' n).Z w) :
    Positivity (fun n w => Real.log (Z n w)) := by
  refine positivity_of_concentrates Z (fun w => ?_) (fun n => ?_)
  · have e : (fun n => Z n w) = (S w).Z := funext fun n => hZ n w
    rw [e]; exact (S w).concentrates
  · have e : (fun w => Z n w) = (S' n).Z := funext fun w => hZ' n w
    rw [e]; exact (S' n).concentrates

/-- **The gap step.** Under `Positivity L`, if the box defect at side `n > 0` is at most `2⁻¹⁰`, then every
`x ≥ 0` with `x ^ m ≤ 2 p L m m` (whenever `p L m m ≤ 1/4`), at the side `m = 2ᵏn`, is at most `exp(−log 2 / n)`.
This is `TraceDoubling.gap_of_delta` with its eigenvalue hypothesis asked only at the one period it uses. -/
theorem ratio_le_of_delta {L : ℕ → ℕ → ℝ} (h : Positivity L) (n : ℕ) (hn : 0 < n)
    (hΔ : Δ L n n ≤ 1 / 1024) (k : ℕ) (x : ℝ) (hx0 : 0 ≤ x)
    (hx : p L (2 ^ k * n) (2 ^ k * n) ≤ 1 / 4 →
      x ^ (2 ^ k * n) ≤ 2 * p L (2 ^ k * n) (2 ^ k * n)) :
    x ≤ Real.exp (-Real.log 2 / n) := by
  have hit := delta_iterate h n n hΔ k
  have hhalf : (1 / 2 : ℝ) ^ (2 ^ k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hhalf0 : 0 ≤ (1 / 2 : ℝ) ^ (2 ^ k) := by positivity
  have hp : 2 * p L (2 ^ k * n) (2 ^ k * n) ≤ Δ L (2 ^ k * n) (2 ^ k * n) := by
    rw [delta_eq_p]
    have := h.q_nonneg (2 * (2 ^ k * n)) (2 ^ k * n)
    linarith
  have hp4 : p L (2 ^ k * n) (2 ^ k * n) ≤ 1 / 4 := by linarith
  have h1 : x ^ (2 ^ k * n) ≤ (1 / 2 : ℝ) ^ (2 ^ k) := by
    have := hx hp4
    linarith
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
  exact (pow_le_pow_iff_left₀ hx0 (Real.exp_pos _).le hm).mp h1

/-- **The gap at the interface.** If `Z n w` concentrates in both directions and the box defect of `log Z` at side
`n > 0` is at most `2⁻¹⁰`, then at the side `m = 2ᵏn` every `x ≥ 0` with `x ^ m ≤ 2 · defect (Z · m) m` (whenever
that defect is at most `1/4`) is at most `exp(−log 2 / n)`. -/
theorem gap_of_concentrates (Z : ℕ → ℕ → ℝ) (h₁ : ∀ w, Concentrates (fun n => Z n w))
    (h₂ : ∀ n, Concentrates (fun w => Z n w)) (n : ℕ) (hn : 0 < n)
    (hΔ : Δ (fun n w => Real.log (Z n w)) n n ≤ 1 / 1024) (k : ℕ) (x : ℝ) (hx0 : 0 ≤ x)
    (hx : defect (fun t => Z t (2 ^ k * n)) (2 ^ k * n) ≤ 1 / 4 →
      x ^ (2 ^ k * n) ≤ 2 * defect (fun t => Z t (2 ^ k * n)) (2 ^ k * n)) :
    x ≤ Real.exp (-Real.log 2 / n) :=
  ratio_le_of_delta (positivity_of_concentrates Z h₁ h₂) n hn hΔ k x hx0 hx

/-- **The gap at every larger square, for a trace in both directions.** Let `Z n w = (S w).Z n = (S' n).Z w` for
two families of finite spectra. If the box defect of `log Z` at side `n > 0` is at most `2⁻¹⁰`, then for every `k`
every non-top eigenvalue of `S (2ᵏn)` is at most `exp(−log 2 / n)` times its top eigenvalue. -/
theorem gap_of_traces {ι ι' : ℕ → Type*} [∀ w, Fintype (ι w)] [∀ n, Fintype (ι' n)]
    (S : ∀ w, Spectrum (ι w)) (S' : ∀ n, Spectrum (ι' n)) (Z : ℕ → ℕ → ℝ)
    (hZ : ∀ n w, Z n w = (S w).Z n) (hZ' : ∀ n w, Z n w = (S' n).Z w) (n : ℕ) (hn : 0 < n)
    (hΔ : Δ (fun n w => Real.log (Z n w)) n n ≤ 1 / 1024) (k : ℕ) (j : ι (2 ^ k * n))
    (hj : j ≠ (S (2 ^ k * n)).top) :
    (S (2 ^ k * n)).lam j / (S (2 ^ k * n)).lam (S (2 ^ k * n)).top ≤ Real.exp (-Real.log 2 / n) := by
  classical
  set T := S (2 ^ k * n)
  have hx0 : 0 ≤ T.lam j / T.lam T.top := div_nonneg (T.nonneg j) T.top_pos.le
  refine ratio_le_of_delta (positivity_of_traces S S' Z hZ hZ') n hn hΔ k _ hx0 fun hp => ?_
  have e : p (fun n w => Real.log (Z n w)) (2 ^ k * n) (2 ^ k * n) = T.p (2 ^ k * n) := by
    show 2 * Real.log (Z _ _) - Real.log (Z _ _) = 2 * Real.log (T.Z _) - Real.log (T.Z _)
    rw [hZ, hZ]
  rw [e] at hp ⊢
  exact T.ratio_pow_le _ hp j hj

end YangMills.TraceFamily

#print axioms YangMills.TraceFamily.positivity_of_concentrates
#print axioms YangMills.TraceFamily.positivity_of_traces
#print axioms YangMills.TraceFamily.ratio_le_of_delta
#print axioms YangMills.TraceFamily.gap_of_concentrates
#print axioms YangMills.TraceFamily.gap_of_traces
