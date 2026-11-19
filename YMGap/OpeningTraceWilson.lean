import Mathlib
import YMGap.OpeningTrace
import YMGap.SliceDoubling

/-!
# The time-defect route on their Wilson kernel (2026-11-17)

## Where this comes from

`YMGap/OpeningTrace.lean` reduces a volume-uniform ratio of the time transfer spectra to two inputs on the time
defect alone, `DiagonalGrowth` and `TimeDefectSmall`, plus `TimeConcentrates` (the time defect is nonnegative and
squares when the time period is doubled). On the submission's own transfer kernel `heat` (`YM/Slice/`), the
partition function with time period `N` over the spatial torus of side `n` is `SliceGaussLaw.periodZ a β N`
(`periodZ_side`: at `N = n` it is their `partition G n β`), and its time defect `SliceDoubling.defect` is already
shown nonnegative (`defect_nonneg`) and to square (`defect_double_le`). So the route of `OpeningTrace` runs on
their Wilson measure now, with no tori of unequal spatial periods and no transfer operator in a spatial direction
(plan step T6 is not needed for it). The only change of the box is the one their lattice already has: the time
period `N` is free, and the spatial side `n` is the side of their torus.

## What is here

* `wilsonD a β N n`: the time defect of their Wilson partition functions, time period `N`, spatial side `n`
  (`0` at `n = 0`, where there is no torus).
* **`timeConcentrates`**: `TimeConcentrates (wilsonD a β)` for `β ≥ 0`. Proved, no hypothesis.
* The open inputs on their theory: **`WilsonDiagonalGrowth a β c N₀ n₀`** (at the boxes `(2ᵏ⁺¹N₀, 2ᵏn₀)`,
  doubling the spatial side multiplies the time defect by at most `c`; the extensive value is `c = 8`, three
  spatial directions) and **`WilsonTimeDefectSmall a β c ρ N₀ n₀`** (`4c · defect ≤ ρ` at the one box `(N₀, n₀)`).
* **`wilson_defect_iterate`**: under both, `4c · defect(2ᵏN₀; side 2ᵏn₀) ≤ ρ^{2ᵏ}` for every `k`.
* **`wilson_gap`**: under both (`1 ≤ c`, `0 < ρ < 1`), for every `k` the Wilson partition functions over the spatial
  torus of side `2ᵏn₀` are limits of the traces of finite spectra (the quadrature spectra of `heat`,
  `SliceGaussLaw.slice_spectrum`) whose every non-top eigenvalue is eventually at most `exp(log ρ / N₀)` times the
  top one. The constant does not depend on `k`: a gap of the time transfer spectra uniform along the spatial
  doublings.
* **`timeDefectSmall_of_strong`**: `8cβE ≤ ρ` at the side `n₀` (`E = SliceGap.stepEnergy`) gives
  `WilsonTimeDefectSmall` at `(1, n₀)` (from `SliceDoubling.defect_one_le`), and **`wilson_gap_strong`**: at that
  coupling `WilsonDiagonalGrowth` alone gives the uniform ratio `≤ ρ`. So the one-box input is not empty: it holds at
  the strong coupling of one small box (`β` of order `ρ / (64 E)`, the window of the cluster bound, nothing new
  physically). It shows the shape of the route, not a new regime.

## What is open

`WilsonDiagonalGrowth` (at every `β` of interest) and `WilsonTimeDefectSmall` (beyond strong coupling of one box).
No `sorry` in this file: both are hypotheses of the theorems, named here.

## What this is not

Not a proof of either input, and not on a route to `JointExistenceWithGap` (since: by `dag/graph.jsonl`
`timeConcentrates`, `wilson_defect_iterate` and `side_pos` are used by twelve doors, among them
`jointExistenceWithGap_of_timeDefect` of `TimeDefectRoute` and `jointExistenceWithGap_of_blockDefect` of
`BlockRoute`): from a uniform ratio of the time
transfer spectra at fixed `β` to `LatticeGapAbove` for their family (whose `β` runs with the cutoff) is T7 and the
choice of a box of fixed physical size, as for T8. The ratio is that of the quadrature spectra, the form
`SliceGap.slice_spectrum_gap` uses; that these are the eigenvalues of `heat` as an operator is not shown here.
The spatial side is doubled in all three spatial directions at once, so no torus of unequal spatial periods is used.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.OpeningTraceWilson

open MeasureTheory Filter
open YM YM.Lattice YM.Wilson YM.Slice YM.TimeKernel
open YangMills.SliceGaussLaw YangMills.SliceGap YangMills.SliceDoubling YangMills.TraceConcentration
open YangMills.OpeningTrace
open scoped Topology

variable {G : Gauge} (a : Axis)

/-- The time defect of the Wilson partition functions with time period `N` over the spatial torus of side `n`. -/
def wilsonD (β : ℝ) (N n : ℕ) : ℝ :=
  if h : 0 < n then SliceDoubling.defect (G := G) (n := ⟨n, h⟩) a β N else 0

/-- **Their time defect concentrates**, at every `β ≥ 0` and every spatial side. -/
theorem timeConcentrates (β : ℝ) (hβ : 0 ≤ β) : TimeConcentrates (wilsonD (G := G) a β) where
  nonneg N n hN := by
    unfold wilsonD
    split_ifs with h
    · exact defect_nonneg a β hβ hN
    · exact le_rfl
  double N n hN hlt := by
    unfold wilsonD at hlt ⊢
    split_ifs with h
    · rw [dif_pos h] at hlt
      exact defect_double_le a β hβ hN hlt
    · simp

/-- **Open input (a), on their theory.** -/
def WilsonDiagonalGrowth (β c : ℝ) (N₀ n₀ : ℕ) : Prop := DiagonalGrowth (wilsonD (G := G) a β) c N₀ n₀

/-- **Open input (b), on their theory.** -/
def WilsonTimeDefectSmall (β c ρ : ℝ) (N₀ n₀ : ℕ) : Prop := TimeDefectSmall (wilsonD (G := G) a β) c ρ N₀ n₀

lemma side_pos (k n₀ : ℕ) (hn₀ : 0 < n₀) : 0 < 2 ^ k * n₀ := Nat.mul_pos (pow_pos two_pos k) hn₀

/-- **The diagonal recursion on their theory.** -/
theorem wilson_defect_iterate (β : ℝ) (hβ : 0 ≤ β) {c ρ : ℝ} (hc : 1 ≤ c) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    {N₀ n₀ : ℕ} (hN₀ : 0 < N₀) (hn₀ : 0 < n₀) (hg : WilsonDiagonalGrowth (G := G) a β c N₀ n₀)
    (hs : WilsonTimeDefectSmall (G := G) a β c ρ N₀ n₀) (k : ℕ) :
    4 * c * SliceDoubling.defect (G := G) (n := ⟨2 ^ k * n₀, side_pos k n₀ hn₀⟩) a β (2 ^ k * N₀) ≤
      ρ ^ (2 ^ k) := by
  have := diag_iterate (timeConcentrates (G := G) a β hβ) hc hρ0 hρ hN₀ hg hs k
  unfold wilsonD at this
  rwa [dif_pos (side_pos k n₀ hn₀)] at this

/-- **A gap of the time transfer spectra, uniform along the spatial doublings.** Under `WilsonDiagonalGrowth` and
`WilsonTimeDefectSmall` (`1 ≤ c`, `0 < ρ < 1`, `β ≥ 0`), for every `k` there are finite spectra whose traces
converge to the Wilson partition functions over the spatial torus of side `2ᵏn₀` at every time period, and whose
every non-top eigenvalue is eventually at most `exp(log ρ / N₀)` times the top one. -/
theorem wilson_gap (β : ℝ) (hβ : 0 ≤ β) {c ρ : ℝ} (hc : 1 ≤ c) (hρ0 : 0 < ρ) (hρ : ρ < 1)
    {N₀ n₀ : ℕ} (hN₀ : 0 < N₀) (hn₀ : 0 < n₀) (hg : WilsonDiagonalGrowth (G := G) a β c N₀ n₀)
    (hs : WilsonTimeDefectSmall (G := G) a β c ρ N₀ n₀) (k : ℕ) :
    ∃ (d : ℕ → ℕ) (S : ∀ j, Spectrum (Fin (d j))),
      (∀ N, 0 < N → Tendsto (fun j => (S j).Z N) atTop
        (𝓝 (periodZ (G := G) (n := ⟨2 ^ k * n₀, side_pos k n₀ hn₀⟩) a β N).re)) ∧
      ∀ᶠ j in atTop, ∀ i : Fin (d j), i ≠ (S j).top →
        (S j).lam i / (S j).lam (S j).top ≤ Real.exp (Real.log ρ / N₀) := by
  classical
  set m : Side := ⟨2 ^ k * n₀, side_pos k n₀ hn₀⟩ with hm
  set M := 2 ^ k * N₀ with hM
  have hM0 : 0 < M := by positivity
  have hit := wilson_defect_iterate (G := G) a β hβ hc hρ0.le hρ hN₀ hn₀ hg hs k
  rw [← hm, ← hM] at hit
  set δ := SliceDoubling.defect (G := G) (n := m) a β M with hδ
  set ε := ρ ^ (2 ^ k) with hε
  have hε0 : 0 < ε := pow_pos hρ0 _
  have hε1 : ε < 1 := pow_lt_one₀ hρ0.le hρ (by positivity)
  have hδ0 : 0 ≤ δ := defect_nonneg a β hβ hM0
  have hδε : δ ≤ ε / 4 := by
    have : 4 * δ ≤ 4 * c * δ := by nlinarith
    linarith
  obtain ⟨d, S, hS⟩ := slice_spectrum (G := G) (n := m) a β hβ
  refine ⟨d, S, hS, ?_⟩
  -- the defects of the spectra converge to `δ`
  have hpos1 := periodZ_pos (G := G) (n := m) a β hβ hM0
  have hpos2 := periodZ_pos (G := G) (n := m) a β hβ (show 0 < 2 * M by omega)
  have hl1 := (hS M hM0).log hpos1.ne'
  have hl2 := (hS (2 * M) (by omega)).log hpos2.ne'
  have hp : Tendsto (fun j => (S j).p M) atTop (𝓝 δ) := by
    have := (hl1.const_mul 2).sub hl2
    simpa [Spectrum.p, hδ, SliceDoubling.defect] using this
  have hlim : δ < min (1 / 4) (ε / 2) := lt_min (by linarith) (by linarith)
  filter_upwards [hp.eventually (gt_mem_nhds hlim)] with j hj i hi
  have hj4 : (S j).p M ≤ 1 / 4 := le_trans hj.le (min_le_left _ _)
  have hj2 : (S j).p M < ε / 2 := lt_of_lt_of_le hj (min_le_right _ _)
  have hr := (S j).ratio_pow_le M hj4 i hi
  have hx0 : 0 ≤ (S j).lam i / (S j).lam (S j).top := div_nonneg ((S j).nonneg i) (S j).top_pos.le
  have h1 : ((S j).lam i / (S j).lam (S j).top) ^ M ≤ ε := by linarith
  have hexp : Real.exp (Real.log ρ / N₀) ^ M = ε := by
    rw [← Real.exp_nat_mul]
    have hN' : (N₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₀.ne'
    have e : (M : ℝ) * (Real.log ρ / N₀) = ((2 ^ k : ℕ) : ℝ) * Real.log ρ := by
      rw [hM]; push_cast; field_simp
    rw [e, Real.exp_nat_mul, Real.exp_log hρ0]
  rw [← hexp] at h1
  exact (pow_le_pow_iff_left₀ hx0 (Real.exp_pos _).le hM0.ne').mp h1

/-- **The one-box input holds at the strong coupling of that box**: `8cβE ≤ ρ` at the side `n₀` gives
`WilsonTimeDefectSmall` at time period one. -/
theorem timeDefectSmall_of_strong (β : ℝ) (hβ : 0 ≤ β) {c ρ : ℝ} (hc : 0 ≤ c) {n₀ : ℕ} (hn₀ : 0 < n₀)
    (h : 8 * c * β * stepEnergy a ⟨n₀, hn₀⟩ ≤ ρ) : WilsonTimeDefectSmall (G := G) a β c ρ 1 n₀ := by
  unfold WilsonTimeDefectSmall TimeDefectSmall wilsonD
  rw [dif_pos hn₀]
  have := defect_one_le (G := G) (n := ⟨n₀, hn₀⟩) a β hβ
  have h4c : 0 ≤ 4 * c := by linarith
  have := mul_le_mul_of_nonneg_left this h4c
  linarith

/-- **At the strong coupling of one box, the growth input alone gives the uniform ratio.** If `8cβE ≤ ρ` at the side
`n₀` (`1 ≤ c`, `0 < ρ < 1`) and `WilsonDiagonalGrowth a β c 1 n₀`, then for every `k` the time transfer spectra at
the spatial side `2ᵏn₀` have every non-top eigenvalue eventually at most `ρ` times the top one. -/
theorem wilson_gap_strong (β : ℝ) (hβ : 0 ≤ β) {c ρ : ℝ} (hc : 1 ≤ c) (hρ0 : 0 < ρ) (hρ : ρ < 1)
    {n₀ : ℕ} (hn₀ : 0 < n₀) (h : 8 * c * β * stepEnergy a ⟨n₀, hn₀⟩ ≤ ρ)
    (hg : WilsonDiagonalGrowth (G := G) a β c 1 n₀) (k : ℕ) :
    ∃ (d : ℕ → ℕ) (S : ∀ j, Spectrum (Fin (d j))),
      (∀ N, 0 < N → Tendsto (fun j => (S j).Z N) atTop
        (𝓝 (periodZ (G := G) (n := ⟨2 ^ k * n₀, side_pos k n₀ hn₀⟩) a β N).re)) ∧
      ∀ᶠ j in atTop, ∀ i : Fin (d j), i ≠ (S j).top → (S j).lam i / (S j).lam (S j).top ≤ ρ := by
  obtain ⟨d, S, hS, hev⟩ := wilson_gap (G := G) a β hβ hc hρ0 hρ one_pos hn₀ hg
    (timeDefectSmall_of_strong (G := G) a β hβ (by linarith) hn₀ h) k
  refine ⟨d, S, hS, ?_⟩
  simpa [Real.exp_log hρ0] using hev

end YangMills.OpeningTraceWilson

#print axioms YangMills.OpeningTraceWilson.timeConcentrates
#print axioms YangMills.OpeningTraceWilson.wilson_defect_iterate
#print axioms YangMills.OpeningTraceWilson.wilson_gap
#print axioms YangMills.OpeningTraceWilson.timeDefectSmall_of_strong
#print axioms YangMills.OpeningTraceWilson.wilson_gap_strong
