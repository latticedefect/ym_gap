import YMGap.TraceCountable

/-!
# Compression squares the thermal defect, up to the vacuum's finite-size term (2026-11-22)

Tom, 2026-11-22: "Back to the crossover". The SU(2) laboratory (`scratch_crossover/RESULTS.md`) saw one doubling of
the torus crush the defect once the doubled torus is past the crossover (`D(4)/D(2)² ≈ 0.01–0.1`). This file proves
the law behind it, on time-transfer spectra.

**Setting.** For a spatial side `L`, the time transfer has a countable spectrum `S` (`CSpectrum`), and the torus of
spatial side `L` and time period `M` has `Z_L(M) = Σ λᵢᴹ`. Write `s_L(M) = Z_L(M)/λ_top^M − 1`, the excited weight,
and `T` for the spectrum at side `2L`. The one hypothesis is the chessboard bound in the three spatial directions,
`Z_{2L}(M) ≤ Z_L(M)⁸` for every `M ≥ 1` (`Chess`): the reflection positivity of their tori in space
(`TorusExtension.torus_positivity`, not wired here).

**What is proved.**
* `vacDefect S T = 8 log λ_L − log λ_{2L}`: **the vacuum energy's spatial doubling defect**, a statement about the
  top eigenvalues only (the vacuum, not the excitations). **`vacDefect_nonneg`**: it is `≥ 0` under `Chess` (take
  `M → ∞`).
* **`log_one_add_s_le`**: `log(1 + s_{2L}(M)) ≤ 8 log(1 + s_L(M)) + M · g`, `g = vacDefect`: the excited weight is
  extensive in space up to the vacuum term.
* **`one_doubling`**: `log(1 + s_{2L}(2N)) ≤ 8 s_L(N)² + 2N g`, with the proved time contraction
  `CSpectrum.s_two_mul_le` (`s(2N) ≤ s(N)²`). **Compression squares the thermal defect, up to the vacuum's
  finite-size term.** At the torus's own period (`N = L`) this is one doubling of the whole torus.
* **`defect_split`**: the exact split of the 4D doubling defect `D(L) = log Z_L(L) − log Z_{2L}(2L)/16` into
  `(L/8) g + log(1 + s_L(L)) − log(1 + s_{2L}(2L))/16`: a vacuum part and a thermal part.
* **`stays_small`**, **`collapses`**: along a ladder of sides `2^k L₀` with the chessboard at each step, a small seed
  stays small while the vacuum terms stay below half the seed, and with no vacuum term the defect falls doubly
  exponentially, `a_k ≤ (16 a₀)^{2^k}/16`.

**What it says for the crossover.** The open statement (`PeriodRateConnected`) splits in two:
* **a seed**: the thermal defect small at one physical scale;
* **the vacuum term** `2L · g(L)` small at every larger scale: the vacuum energy on the spatial torus stops feeling
  the torus.

In a theory with a gap the finite-size correction of the vacuum energy is exponentially small in `mL`, and the
recursion runs. At weak coupling on a physically small torus it is a Casimir term of order `1/L` in physical units,
so `2L · g` is of order one, and nothing contracts. That is the deconfined side the laboratory saw. So the crossover
is the vacuum's finite-size energy turning from a power law to an exponential: a statement about the ground state
alone. Not proved, along the family or anywhere off strong coupling.

**Corrected the same day** (`ThermalWiring.wilsonVac_split`): on their tori the vacuum term is a sum of time defects
along the spatial axes, so in a gapped theory it is of the order of the seed, not of its square. The recursion keeps
the defect small at the rate of the vacuum term; `collapses` (no vacuum term) is not the gapped case.

**What is not here.** The link to their lattice: that their `periodZ` at spatial side `L` is the trace of a countable
spectrum (plan steps T5, T6, as in `TraceCountable`), and the chessboard bound at fixed period from
`TorusExtension.torus_positivity`. The second and the law without the spectrum: `ThermalWiring`, the same day.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.ThermalContraction

open YangMills.TraceCountable

variable {ι κ : Type*} (S : CSpectrum ι) (T : CSpectrum κ)

/-- **The chessboard bound in space**: `Z_{2L}(M) ≤ Z_L(M)⁸` at every period `M ≥ 1`. -/
def Chess : Prop := ∀ M : ℕ, 1 ≤ M → T.Z M ≤ S.Z M ^ 8

/-- **The vacuum energy's spatial doubling defect**: `8 log λ_L − log λ_{2L}`. -/
def vacDefect : ℝ := 8 * Real.log (S.lam S.top) - Real.log (T.lam T.top)

lemma log_Z_eq (S : CSpectrum ι) {M : ℕ} (hM : 1 ≤ M) :
    Real.log (S.Z M) = M * Real.log (S.lam S.top) + Real.log (1 + S.s M) := by
  have h1 : 0 < 1 + S.s M := by linarith [S.s_nonneg hM]
  rw [S.Z_eq, Real.log_mul (pow_pos S.top_pos M).ne' h1.ne', Real.log_pow]

/-- **The excited weight is extensive in space up to the vacuum term**:
`log(1 + s_{2L}(M)) ≤ 8 log(1 + s_L(M)) + M · g`. -/
theorem log_one_add_s_le (h : Chess S T) {M : ℕ} (hM : 1 ≤ M) :
    Real.log (1 + T.s M) ≤ 8 * Real.log (1 + S.s M) + M * vacDefect S T := by
  have hZ := h M hM
  have hl := Real.log_le_log (T.Z_pos hM) hZ
  rw [Real.log_pow, log_Z_eq T hM, log_Z_eq S hM] at hl
  unfold vacDefect
  push_cast at hl ⊢
  linarith

lemma Z_le_top (S : CSpectrum ι) {M : ℕ} (hM : 1 ≤ M) :
    S.Z M ≤ S.lam S.top ^ (M - 1) * S.Z 1 := by
  unfold CSpectrum.Z
  simp only [pow_one]
  rw [← tsum_mul_left]
  refine (S.summable_pow hM).tsum_le_tsum (fun i => ?_) (S.summable.mul_left _)
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  rw [pow_succ, Nat.add_sub_cancel]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (S.nonneg i) (S.le_top i) k) (S.nonneg i)

/-- **The vacuum defect is nonnegative** under the chessboard bound: `λ_{2L} ≤ λ_L⁸`. -/
theorem vacDefect_nonneg (h : Chess S T) : 0 ≤ vacDefect S T := by
  unfold vacDefect
  set c : ℝ := 8 * (Real.log (S.Z 1) - Real.log (S.lam S.top)) with hc
  have hbound : ∀ M : ℕ, 1 ≤ M →
      (M : ℝ) * (Real.log (T.lam T.top) - 8 * Real.log (S.lam S.top)) ≤ c := by
    intro M hM
    have h1 : T.lam T.top ^ M ≤ T.Z M := T.top_pow_le_Z hM
    have h2 := h M hM
    have h3 : S.Z M ^ 8 ≤ (S.lam S.top ^ (M - 1) * S.Z 1) ^ 8 :=
      pow_le_pow_left₀ (S.Z_pos hM).le (Z_le_top S hM) 8
    have h4 := Real.log_le_log (pow_pos T.top_pos M) ((h1.trans h2).trans h3)
    rw [Real.log_pow, Real.log_pow, Real.log_mul (pow_pos S.top_pos _).ne' (S.Z_pos le_rfl).ne',
      Real.log_pow] at h4
    have hM1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      rw [Nat.cast_sub hM]; norm_num
    rw [hM1] at h4
    rw [hc]
    push_cast at h4 ⊢
    nlinarith
  by_contra hneg
  push Not at hneg
  set x := Real.log (T.lam T.top) - 8 * Real.log (S.lam S.top) with hx
  have hx0 : 0 < x := by linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (c / x)
  have hM1 : 1 ≤ M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · subst h0
      have hc0 : 0 ≤ c := by
        have := hbound 1 le_rfl
        simp only [Nat.cast_one, one_mul] at this
        linarith
      have : c / x < 0 := by exact_mod_cast hM
      have : 0 ≤ c / x := div_nonneg hc0 hx0.le
      linarith
    · exact h0
  have := hbound M hM1
  have h5 : c < M * x := by
    have := (div_lt_iff₀ hx0).mp hM
    linarith
  linarith

/-- **One doubling**: `log(1 + s_{2L}(2N)) ≤ 8 s_L(N)² + 2N · g`. Compression squares the thermal defect, up to the
vacuum's finite-size term. -/
theorem one_doubling (h : Chess S T) {N : ℕ} (hN : 1 ≤ N) :
    Real.log (1 + T.s (2 * N)) ≤ 8 * S.s N ^ 2 + 2 * N * vacDefect S T := by
  have h2N : 1 ≤ 2 * N := by omega
  have h1 := log_one_add_s_le S T h h2N
  have hs := S.s_two_mul_le hN
  have hs0 := S.s_nonneg h2N
  have hlog : Real.log (1 + S.s (2 * N)) ≤ S.s (2 * N) := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + S.s (2 * N))
    linarith
  push_cast at h1
  nlinarith

/-- **The 4D doubling defect splits** into the vacuum part and the thermal parts:
`log Z_L(L) − log Z_{2L}(2L)/16 = (L/8) g + log(1 + s_L(L)) − log(1 + s_{2L}(2L))/16`. -/
theorem defect_split {L : ℕ} (hL : 1 ≤ L) :
    Real.log (S.Z L) - Real.log (T.Z (2 * L)) / 16
      = L / 8 * vacDefect S T + Real.log (1 + S.s L) - Real.log (1 + T.s (2 * L)) / 16 := by
  rw [log_Z_eq S hL, log_Z_eq T (by omega : 1 ≤ 2 * L)]
  unfold vacDefect
  push_cast
  ring

/-! ## The ladder -/

/-- **A small seed stays small** along a ladder of spectra with the chessboard at every step, while the vacuum terms
stay below half the seed: with `a_k = s_k(2^k N₀)`, `a₀ ≤ η ≤ 1/32` and `2^{k+1} N₀ g_k ≤ η/2` give `a_k ≤ η`. -/
theorem stays_small {ι : ℕ → Type*} (S : ∀ k, CSpectrum (ι k)) (hC : ∀ k, Chess (S k) (S (k + 1)))
    {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 32) (h0 : (S 0).s N₀ ≤ η)
    (hg : ∀ k, 2 * (2 ^ k * N₀ : ℕ) * vacDefect (S k) (S (k + 1)) ≤ η / 2) :
    ∀ k, (S k).s (2 ^ k * N₀) ≤ η := by
  intro k
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have hN : 1 ≤ 2 ^ k * N₀ := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h1 := one_doubling (S k) (S (k + 1)) (hC k) hN
    have hs0 := (S k).s_nonneg hN
    have he : 2 * (2 ^ k * N₀) = 2 ^ (k + 1) * N₀ := by ring
    rw [he] at h1
    have hsq : 8 * (S k).s (2 ^ k * N₀) ^ 2 ≤ η / 4 := by nlinarith
    have hgk := hg k
    push_cast at hgk h1
    have hlog : Real.log (1 + (S (k + 1)).s (2 ^ (k + 1) * N₀)) ≤ 3 * η / 4 := by linarith
    have hpos : 0 < 1 + (S (k + 1)).s (2 ^ (k + 1) * N₀) := by
      have := (S (k + 1)).s_nonneg (Nat.one_le_iff_ne_zero.mpr (by positivity) : 1 ≤ 2 ^ (k + 1) * N₀)
      linarith
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log hpos] at hexp
    have hbound : Real.exp (3 * η / 4) ≤ 1 + η := by
      have := Real.exp_bound' (x := 3 * η / 4) (by positivity) (by linarith) (n := 2) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      nlinarith
    linarith

/-- **With no vacuum term the defect collapses doubly exponentially**: if `g_k ≤ 0` at every step and
`a₀ ≤ 1/32`, then `a_k ≤ (16 a₀)^{2^k}/16`. -/
theorem collapses {ι : ℕ → Type*} (S : ∀ k, CSpectrum (ι k)) (hC : ∀ k, Chess (S k) (S (k + 1)))
    {N₀ : ℕ} (hN₀ : 1 ≤ N₀) (h0 : (S 0).s N₀ ≤ 1 / 32) (hg : ∀ k, vacDefect (S k) (S (k + 1)) ≤ 0) :
    ∀ k, (S k).s (2 ^ k * N₀) ≤ (16 * (S 0).s N₀) ^ (2 ^ k) / 16 := by
  have ha0 := (S 0).s_nonneg hN₀
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hN : 1 ≤ 2 ^ k * N₀ := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h1 := one_doubling (S k) (S (k + 1)) (hC k) hN
    have hs0 := (S k).s_nonneg hN
    have he : 2 * (2 ^ k * N₀) = 2 ^ (k + 1) * N₀ := by ring
    rw [he] at h1
    have hgk := hg k
    have hNk : (0 : ℝ) ≤ 2 * ((2 ^ k * N₀ : ℕ) : ℝ) := by positivity
    have hvac : 2 * ((2 ^ k * N₀ : ℕ) : ℝ) * vacDefect (S k) (S (k + 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hNk hgk
    push_cast at h1 hvac
    -- the seed bound keeps every term at most 1/32
    have hq : (16 * (S 0).s N₀) ≤ 1 / 2 := by linarith
    have hq0 : 0 ≤ 16 * (S 0).s N₀ := by linarith
    have hak : (S k).s (2 ^ k * N₀) ≤ 1 / 32 := by
      refine ih.trans ?_
      have hp : (16 * (S 0).s N₀) ^ (2 ^ k) ≤ 16 * (S 0).s N₀ :=
        pow_le_of_le_one hq0 (by linarith) (by positivity)
      linarith
    have hlog : Real.log (1 + (S (k + 1)).s (2 ^ (k + 1) * N₀)) ≤ 8 * (S k).s (2 ^ k * N₀) ^ 2 := by linarith
    have hpos : 0 < 1 + (S (k + 1)).s (2 ^ (k + 1) * N₀) := by
      have := (S (k + 1)).s_nonneg (Nat.one_le_iff_ne_zero.mpr (by positivity) : 1 ≤ 2 ^ (k + 1) * N₀)
      linarith
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log hpos] at hexp
    set a := (S k).s (2 ^ k * N₀) with ha
    have hx : 8 * a ^ 2 ≤ 1 := by nlinarith
    have hb : Real.exp (8 * a ^ 2) ≤ 1 + 2 * (8 * a ^ 2) := by
      have := Real.exp_bound' (x := 8 * a ^ 2) (by positivity) hx (n := 1) (by norm_num)
      norm_num [Finset.sum_range_succ] at this
      nlinarith [sq_nonneg a]
    have h16 : (S (k + 1)).s (2 ^ (k + 1) * N₀) ≤ 16 * a ^ 2 := by linarith
    calc (S (k + 1)).s (2 ^ (k + 1) * N₀) ≤ 16 * a ^ 2 := h16
      _ ≤ 16 * ((16 * (S 0).s N₀) ^ (2 ^ k) / 16) ^ 2 := by
          gcongr
      _ = (16 * (S 0).s N₀) ^ (2 ^ (k + 1)) / 16 := by
          rw [show 2 ^ (k + 1) = 2 ^ k * 2 from pow_succ 2 k, pow_mul]; ring

end YangMills.ThermalContraction
