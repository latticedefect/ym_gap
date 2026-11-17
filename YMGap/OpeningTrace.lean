import Mathlib.Analysis.SpecialFunctions.Pow.Real
import YMGap.TraceDoublingFour

/-!
# The trace route opened by one direction: the time defect on the diagonal (2026-11-17)

## Where this comes from

The trace route (`PLAN.md` §1, line A of "The attack") reduces a volume-uniform gap to one inequality, T8: the
box defect `Δ = 2^d log Z(x) − log Z(2x)` below `θ_d = 4^{−(d+3)}` (`2⁻¹⁴` in four directions) at one box
(`TraceDoublingFour.delta_double`, `gap_of_delta`). Its proof needs `Positivity` in **every** direction, so on the
Wilson side it waits for tori with four unequal periods and a transfer operator in each direction (T6, not built).

Two observations, both read off `TraceDoublingFour`:

1. Its conclusion uses one direction only (`gap_of_delta`: the ratio of the time transfer operator is bounded by the
   time defect `D L i₀`). The box defect is a device to carry the time defect through the doublings of the
   *other* directions, about which the time-direction positivity says nothing.
2. What it has to carry is how the time defect grows when the transverse periods are doubled. That growth is
   the mixed second difference: `D_i(x with j doubled) − 2 D_i(x) = D_j(x with i doubled) − 2 D_j(x)`
   (`mixed_symm` below). An extensive time defect (the free and the massive regimes) doubles with each transverse
   direction; the box defect pays for not knowing this a factor `4` per direction in the threshold.

So: track the time defect alone along the diagonal `(2ᵏN₀, 2ᵏn₀)`, and make the transverse growth a named input.

## What is here

Part 1, a function `D N n` (time period `N`, transverse side `n`):

* `TimeConcentrates D`: `D ≥ 0` and `D (2N) n ≤ 4 (D N n)²` once `D N n < 1/4`. On their Wilson kernel this is
  **proved** (`OpeningTraceWilson.timeConcentrates`, from `SliceDoubling.defect_nonneg`, `defect_double_le`).
* The open inputs: **`DiagonalGrowth D c N₀ n₀`** (doubling the transverse side multiplies the time defect by at
  most `c`, asked only at the boxes `(2ᵏ⁺¹N₀, 2ᵏn₀)` of one diagonal) and **`TimeDefectSmall D c ρ N₀ n₀`**
  (`4c · D N₀ n₀ ≤ ρ`, one number at one box). `TransverseGrowth D c` (the growth bound at every box) implies
  `DiagonalGrowth` (`diagonalGrowth_of_transverse`).
* **`diag_iterate`**: under the two inputs, `4c · D (2ᵏN₀) (2ᵏn₀) ≤ ρ^{2ᵏ}` for every `k`.
* **`gap_of_timeDefect`**: then every ratio `r` with `r n ^ N ≤ 2 D N n` (the form `Spectrum.ratio_pow_le` gives)
  has `r (2ᵏn₀) ≤ exp(log ρ / N₀)` for every `k`: a volume-uniform gap along the doublings.

Part 2, comparison with T8 in the `d`-direction setting of `TraceDoublingFour`:

* `mixed_symm`: the symmetry of the mixed second difference.
* `PairGrowth L`: `D_i(x with j doubled) ≤ 2 D_i(x)` for `i ≠ j` (transverse subadditivity of every defect).
* **`two_mul_B_le_sum`**, **`delta_le_sum`**: under `PairGrowth`, with no positivity,
  `Δ L x ≤ 2^{d−1} Σᵢ D_i(x)`. With `D_le_delta` (`D_i ≤ Δ`, under `Positivity`), the box defect and the
  one-direction defects then agree up to the factor `d · 2^{d−1}` (`32` in four directions).
* `timeD L i₀ N n`: the time defect at the box with time period `N` and every other period `n`;
  `timeConcentrates_of_positivity` (only the time half of `Positivity` is used);
  **`transverseGrowth_of_pairGrowth`** (`c = 2^{d−1}`, so `8` in four directions);
  **`timeDefectSmall_of_delta`**: T8's input at the cube of side `n₀` implies `TimeDefectSmall` at `(n₀, n₀)` with
  `c = 2^{d−1}`, `ρ = 2^{d+1} θ_d`, which is `2⁻⁹` in four directions.

## The thresholds

With `c = 2^{d−1}` (an extensive time defect), the input is `D_t < 1/(4c) = 2^{−(d+1)}`, i.e. `1/32` in four
directions (any `ρ < 1`), against `2⁻¹⁴` for the box defect: a factor `512`, and one direction instead of four. On
the exact `ℤ₂` tori of `scratch_small_torus` (three dimensions, threshold `1/16`), the time defect at the smallest
box `2³` is `p(2) = 4.98·10⁻⁵, …, 3.04·10⁻², 6.42·10⁻²` at `β = 0.05, …, 0.25, 0.30`: below `1/16` up to about
`β = 0.29`, where the box defect failed `2⁻¹²` at every coupling of the table (`scratch_opening_trace/`).

## What is open

`DiagonalGrowth` and `TimeDefectSmall` (and, on the Wilson side, nothing else for the volume-uniform ratio of the
time-slice spectra: `OpeningTraceWilson.lean`). Neither is proved for the Wilson theory at the couplings of their
construction. `TimeDefectSmall` is proved at strong coupling of the smallest box
(`OpeningTraceWilson.timeDefectSmall_of_strong`).

## What this is not

Not equivalent to T8 and not weaker in every respect: `TimeDefectSmall` is implied by T8's input
(`timeDefectSmall_of_delta`) with a margin of `2⁹`, but `DiagonalGrowth` is a statement at every scale along a
diagonal, which T8 does not need (T8 needs `Positivity` in every direction at every box instead, which is
construction, T6). `DiagonalGrowth` alone gives nothing: a theory with `k` degenerate vacua has time defect near
`log k` at every box and satisfies it with `c = 1`; `TimeDefectSmall` is what excludes it.
`TransverseGrowth` at **every** box is false in general: for the two-dimensional Ising model in its massive phase
the ratio `D(N, 2w) / D(N, w)` is unbounded as `N → ∞` at fixed `w` (`β = 0.3`, `w = 2`: `188` at `N = 32`),
because the finite-size gap at side `2w` is below the one at `w` and the time defect is
`≈ e^{−N·gap}`. Along a fixed aspect ratio `N = t·w` (`t ≤ 4`, `w ≤ 6`) the ratio over its extensive value `2`
is at most `1.86` at `β = 0.2, 0.3` and falls below `1` once `w ≥ 4`, and is at most `2.84` at `β = 0.40, 0.44`
(`scratch_opening_trace/_out_transverse_growth.txt`; finite sizes only, not a proof of anything). That is
why the input here is asked on one diagonal only. Nothing here touches `wordLossContraction`; the passage from the
volume-uniform ratio of the slice spectra to the terminal is T7, not done.
-/

set_option autoImplicit false

namespace YangMills.OpeningTrace

open Finset

/-! ### Part 1: the time defect on the diagonal -/

section Diagonal

variable (D : ℕ → ℕ → ℝ)

/-- **Concentration in the time direction.** The time defect `D N n` (time period `N`, transverse side `n`) is
nonnegative and squares when the time period is doubled, once it is below `1/4`. -/
structure TimeConcentrates : Prop where
  nonneg : ∀ N n, 0 < N → 0 ≤ D N n
  double : ∀ N n, 0 < N → D N n < 1 / 4 → D (2 * N) n ≤ 4 * D N n ^ 2

/-- **Open input (a): transverse growth on one diagonal.** At the boxes `(2ᵏ⁺¹N₀, 2ᵏn₀)`, doubling the transverse
side multiplies the time defect by at most `c`. (`c = 2^{d−1}` is the value of an extensive defect.) -/
def DiagonalGrowth (c : ℝ) (N₀ n₀ : ℕ) : Prop :=
  ∀ k : ℕ, D (2 * (2 ^ k * N₀)) (2 * (2 ^ k * n₀)) ≤ c * D (2 * (2 ^ k * N₀)) (2 ^ k * n₀)

/-- Transverse growth at every box. Sufficient for `DiagonalGrowth`; false in general at fixed transverse side and
large time period (see the module docstring). -/
def TransverseGrowth (c : ℝ) : Prop := ∀ N n, 0 < N → D N (2 * n) ≤ c * D N n

/-- **Open input (b): the time defect at one box.** `4c · D N₀ n₀ ≤ ρ`. -/
def TimeDefectSmall (c ρ : ℝ) (N₀ n₀ : ℕ) : Prop := 4 * c * D N₀ n₀ ≤ ρ

variable {D}

lemma diagonalGrowth_of_transverse {c : ℝ} {N₀ n₀ : ℕ} (hN₀ : 0 < N₀) (h : TransverseGrowth D c) :
    DiagonalGrowth D c N₀ n₀ :=
  fun k => h _ _ (by positivity)

lemma two_pow_succ_mul (k m : ℕ) : 2 ^ (k + 1) * m = 2 * (2 ^ k * m) := by ring

/-- **The diagonal recursion.** Under `TimeConcentrates`, `DiagonalGrowth` and `TimeDefectSmall` (with `1 ≤ c`,
`0 ≤ ρ < 1`), `4c · D (2ᵏN₀) (2ᵏn₀) ≤ ρ^{2ᵏ}` for every `k`.

Step: with `M = 2ᵏN₀`, `n = 2ᵏn₀`, `u = 4c · D M n ≤ ρ^{2ᵏ} < 1`, so `D M n < 1/(4c) ≤ 1/4`; doubling time gives
`D (2M) n ≤ 4 (D M n)²`; doubling the side gives `D (2M) (2n) ≤ 4c (D M n)²`; so `4c · D (2M) (2n) ≤ u²`. -/
theorem diag_iterate (h : TimeConcentrates D) {c ρ : ℝ} (hc : 1 ≤ c) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    {N₀ n₀ : ℕ} (hN₀ : 0 < N₀) (hg : DiagonalGrowth D c N₀ n₀) (hs : TimeDefectSmall D c ρ N₀ n₀) :
    ∀ k : ℕ, 4 * c * D (2 ^ k * N₀) (2 ^ k * n₀) ≤ ρ ^ (2 ^ k) := by
  intro k
  induction k with
  | zero => simpa [TimeDefectSmall] using hs
  | succ k ih =>
    rw [two_pow_succ_mul, two_pow_succ_mul]
    set M := 2 ^ k * N₀ with hM
    set n := 2 ^ k * n₀ with hn
    have hM0 : 0 < M := by positivity
    have hD0 : 0 ≤ D M n := h.nonneg M n hM0
    have hlt : ρ ^ (2 ^ k) < 1 := pow_lt_one₀ hρ0 hρ (by positivity)
    have hsmall : D M n < 1 / 4 := by
      have : 4 * D M n ≤ 4 * c * D M n := by nlinarith
      linarith
    have ht := h.double M n hM0 hsmall
    have hgk := hg k
    have hc0 : 0 ≤ c := by linarith
    have h1 : D (2 * M) (2 * n) ≤ c * (4 * D M n ^ 2) :=
      le_trans hgk (mul_le_mul_of_nonneg_left ht hc0)
    have hu : 0 ≤ 4 * c * D M n := by positivity
    have hsq : (4 * c * D M n) ^ 2 ≤ (ρ ^ (2 ^ k)) ^ 2 := pow_le_pow_left₀ hu ih 2
    have hpow : (ρ ^ (2 ^ k)) ^ 2 = ρ ^ (2 ^ (k + 1)) := by rw [← pow_mul, pow_succ]
    rw [hpow] at hsq
    have : 4 * c * D (2 * M) (2 * n) ≤ (4 * c * D M n) ^ 2 := by
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * c by linarith)
      nlinarith
    linarith

/-- **The gap along the doublings.** Let `r n ≥ 0` (the ratio of the second to the first eigenvalue of the time
transfer operator at transverse side `n`) satisfy `r n ^ N ≤ 2 D N n` whenever `D N n ≤ 1/4`. Under the
hypotheses of `diag_iterate` with `0 < ρ`, `r (2ᵏn₀) ≤ exp(log ρ / N₀)` for every `k`. -/
theorem gap_of_timeDefect (h : TimeConcentrates D) {c ρ : ℝ} (hc : 1 ≤ c) (hρ0 : 0 < ρ) (hρ : ρ < 1)
    {N₀ n₀ : ℕ} (hN₀ : 0 < N₀) (hg : DiagonalGrowth D c N₀ n₀) (hs : TimeDefectSmall D c ρ N₀ n₀)
    (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n) (hr : ∀ N n, 0 < N → D N n ≤ 1 / 4 → r n ^ N ≤ 2 * D N n)
    (k : ℕ) : r (2 ^ k * n₀) ≤ Real.exp (Real.log ρ / N₀) := by
  have hit := diag_iterate h hc hρ0.le hρ hN₀ hg hs k
  set M := 2 ^ k * N₀ with hM
  have hM0 : 0 < M := by positivity
  have hD0 : 0 ≤ D M (2 ^ k * n₀) := h.nonneg _ _ hM0
  have hlt : ρ ^ (2 ^ k) < 1 := pow_lt_one₀ hρ0.le hρ (by positivity)
  have h4 : D M (2 ^ k * n₀) ≤ 1 / 4 := by
    have : 4 * D M (2 ^ k * n₀) ≤ 4 * c * D M (2 ^ k * n₀) := by nlinarith
    linarith
  have h1 : r (2 ^ k * n₀) ^ M ≤ ρ ^ (2 ^ k) := by
    have := hr M _ hM0 h4
    have : 2 * D M (2 ^ k * n₀) ≤ 4 * c * D M (2 ^ k * n₀) := by nlinarith
    linarith
  have hexp : Real.exp (Real.log ρ / N₀) ^ M = ρ ^ (2 ^ k) := by
    rw [← Real.exp_nat_mul]
    have hN' : (N₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₀.ne'
    have e : (M : ℝ) * (Real.log ρ / N₀) = ((2 ^ k : ℕ) : ℝ) * Real.log ρ := by
      rw [hM]; push_cast; field_simp
    rw [e, Real.exp_nat_mul, Real.exp_log hρ0]
  rw [← hexp] at h1
  exact (pow_le_pow_iff_left₀ (hr0 _) (Real.exp_pos _).le hM0.ne').mp h1

end Diagonal

/-! ### Part 2: comparison with the box defect in `d` directions -/

section Directions

open YangMills.TraceDoublingFour

variable {ι : Type*} [DecidableEq ι] (L : (ι → ℕ) → ℝ)

/-- **The mixed second difference is symmetric.** How the defect in `i` grows when `j` is doubled equals how the
defect in `j` grows when `i` is doubled. -/
lemma mixed_symm (i j : ι) (hij : i ≠ j) (x : ι → ℕ) :
    D L i (Function.update x j (2 * x j)) - 2 * D L i x =
      D L j (Function.update x i (2 * x i)) - 2 * D L j x := by
  unfold D
  have h1 : (Function.update x j (2 * x j)) i = x i := Function.update_of_ne hij _ _
  have h2 : (Function.update x i (2 * x i)) j = x j := Function.update_of_ne hij.symm _ _
  rw [h1, h2, Function.update_comm hij]
  ring

/-- **Transverse subadditivity of every one-direction defect.** -/
def PairGrowth : Prop :=
  ∀ i j : ι, i ≠ j → ∀ x, D L i (Function.update x j (2 * x j)) ≤ 2 * D L i x

variable {L}

/-- Under `PairGrowth`, doubling a set `R` of other directions multiplies the defect in `i` by at most `2^{|R|}`. -/
lemma D_dbl_le (hs : PairGrowth L) (i : ι) (R : Finset ι) (hi : i ∉ R) :
    ∀ x, D L i (dbl R x) ≤ 2 ^ R.card * D L i x := by
  induction R using Finset.induction_on with
  | empty => intro x; simp [dbl_empty]
  | insert j R hj ih =>
    intro x
    have hiR : i ∉ R := fun h => hi (mem_insert_of_mem h)
    have hij : i ≠ j := fun h => hi (h ▸ mem_insert_self j R)
    rw [dbl_insert hj, card_insert_of_notMem hj]
    have e : 2 * x j = 2 * dbl R x j := by rw [dbl_apply_of_not_mem hj]
    rw [e]
    have h1 := hs i j hij (dbl R x)
    have h2 := ih hiR x
    rw [pow_succ]
    nlinarith

/-- **The box defect is controlled by the one-direction defects** under `PairGrowth` (no positivity needed):
`2 B L S x ≤ 2^{|S|} Σ_{i∈S} D_i(x)`. -/
theorem two_mul_B_le_sum (hs : PairGrowth L) (S : Finset ι) :
    ∀ x, 2 * B L S x ≤ 2 ^ S.card * ∑ i ∈ S, D L i x := by
  induction S using Finset.induction_on with
  | empty => intro x; simp [B_empty]
  | insert i R hi ih =>
    intro x
    rw [B_insert_last L hi, card_insert_of_notMem hi, sum_insert hi, pow_succ]
    have h1 := ih x
    have h2 := D_dbl_le hs i R hi x
    nlinarith

/-- `Δ L x ≤ 2^{d−1} Σᵢ D_i(x)` under `PairGrowth` (stated as `2Δ ≤ 2^d Σ`). -/
theorem delta_le_sum [Fintype ι] (hs : PairGrowth L) (x : ι → ℕ) :
    2 * Δ L x ≤ 2 ^ Fintype.card ι * ∑ i, D L i x := by
  have := two_mul_B_le_sum hs univ x
  rwa [card_univ] at this

variable (L)

/-- The box with time period `N` in direction `i₀` and period `n` in every other direction. -/
def box (i₀ : ι) (N n : ℕ) : ι → ℕ := fun j => if j = i₀ then N else n

/-- The time defect at that box. -/
noncomputable def timeD (i₀ : ι) (N n : ℕ) : ℝ := D L i₀ (box i₀ N n)

variable {L}

lemma box_update (i₀ : ι) (N n : ℕ) :
    Function.update (box i₀ N n) i₀ (2 * box i₀ N n i₀) = box i₀ (2 * N) n := by
  funext j
  by_cases hj : j = i₀
  · subst hj; simp [box]
  · simp [box, hj]

lemma dbl_box (i₀ : ι) [Fintype ι] (N n : ℕ) :
    dbl (univ.erase i₀) (box i₀ N n) = box i₀ N (2 * n) := by
  funext j
  by_cases hj : j = i₀
  · subst hj; simp [dbl, box]
  · simp [dbl, box, hj]

/-- Only the time half of `Positivity` is used. -/
theorem timeConcentrates_of_positivity (h : Positivity L) (i₀ : ι) : TimeConcentrates (timeD L i₀) where
  nonneg N n _ := h.nonneg i₀ _
  double N n _ hlt := by
    have := h.sq i₀ (box i₀ N n) hlt.le
    rw [box_update] at this
    exact this

/-- **`PairGrowth` gives the transverse growth of the time defect with `c = 2^{d−1}`.** -/
theorem transverseGrowth_of_pairGrowth [Fintype ι] (hs : PairGrowth L) (i₀ : ι) :
    TransverseGrowth (timeD L i₀) (2 ^ (Fintype.card ι - 1)) := by
  intro N n _
  have := D_dbl_le hs i₀ (univ.erase i₀) (notMem_erase i₀ univ) (box i₀ N n)
  rw [dbl_box, card_erase_of_mem (mem_univ i₀), card_univ] at this
  exact this

lemma box_self (i₀ : ι) (n : ℕ) : box i₀ n n = fun _ => n := by
  funext j; simp [box]

/-- **T8's input implies the time-defect input.** If the box defect at the cube of side `n₀` is at most `θ`, then
`TimeDefectSmall (timeD L i₀) c (4cθ) n₀ n₀` for every `c ≥ 0`. In four directions, with `θ = 2⁻¹⁴` and
`c = 8`, this is `ρ = 2⁻⁹`. -/
theorem timeDefectSmall_of_delta [Fintype ι] (h : Positivity L) (i₀ : ι) (n₀ : ℕ) {c θ : ℝ} (hc : 0 ≤ c)
    (hΔ : Δ L (fun _ => n₀) ≤ θ) : TimeDefectSmall (timeD L i₀) c (4 * c * θ) n₀ n₀ := by
  unfold TimeDefectSmall timeD
  rw [box_self]
  have := D_le_delta h i₀ (fun _ => n₀)
  have h4c : 0 ≤ 4 * c := by linarith
  have := mul_le_mul_of_nonneg_left (le_trans this hΔ) h4c
  linarith

/-- **In four directions.** Under the time half of `Positivity`, `PairGrowth`, and `D_t ≤ ρ/32` at the cube of side
`n₀ > 0` (`0 < ρ < 1`), every ratio `r` with `r n ^ N ≤ 2 D_t(N, n)` (when `D_t ≤ 1/4`) has
`r (2ᵏn₀) ≤ exp(log ρ / n₀)` for every `k`. The threshold is `1/32` against `2⁻¹⁴` for the box defect. -/
theorem gap_four (h : Positivity L) (hs : PairGrowth L) (i₀ : ι) [Fintype ι] (hd : Fintype.card ι = 4)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1) {n₀ : ℕ} (hn₀ : 0 < n₀) (hsmall : 32 * timeD L i₀ n₀ n₀ ≤ ρ)
    (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n)
    (hr : ∀ N n, 0 < N → timeD L i₀ N n ≤ 1 / 4 → r n ^ N ≤ 2 * timeD L i₀ N n) (k : ℕ) :
    r (2 ^ k * n₀) ≤ Real.exp (Real.log ρ / n₀) := by
  have hg := transverseGrowth_of_pairGrowth hs i₀
  rw [hd] at hg
  norm_num at hg
  refine gap_of_timeDefect (timeConcentrates_of_positivity h i₀) (c := 8) (by norm_num) hρ0 hρ hn₀
    (diagonalGrowth_of_transverse hn₀ hg) ?_ r hr0 hr k
  unfold TimeDefectSmall; linarith

end Directions

end YangMills.OpeningTrace

#print axioms YangMills.OpeningTrace.diag_iterate
#print axioms YangMills.OpeningTrace.gap_of_timeDefect
#print axioms YangMills.OpeningTrace.mixed_symm
#print axioms YangMills.OpeningTrace.two_mul_B_le_sum
#print axioms YangMills.OpeningTrace.delta_le_sum
#print axioms YangMills.OpeningTrace.transverseGrowth_of_pairGrowth
#print axioms YangMills.OpeningTrace.timeDefectSmall_of_delta
#print axioms YangMills.OpeningTrace.gap_four
