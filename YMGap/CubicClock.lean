import Mathlib
import YMGap.TraceDoublingFour
import YMGap.TraceLadder
import YMGap.WilsonPencil

/-!
# The clock from a cubic start, and the pole as its threshold (2026-11-17)

`HalfStepClock.lean` ends on a test (`scratch_half_step_clock/`): on exact `ℤ₂` gauge tori in three dimensions a
cubic box on the confined side has a ladder value that runs away in every direction, a tall box runs away in time
only, and the partition function does not change when time is exchanged with a space direction. This file is that
result as theorems about a function `L` of the periods: `L x` is the logarithm of the partition function of the
torus with periods `x : ι → ℕ`, as in `TraceDoublingFour.lean`. The door from it to the terminal is
`CubicRoute.lean`.

## What is restated here, and from where

Part 3 (the cubic start) is `TraceDoublingFour.delta_iterate` and `gap_of_delta` with the positivity derived
instead of assumed; in two directions, with the spectra, it is `TraceFamily.gap_of_traces`. On the submission's own
kernel the time direction is proved (`OpeningTraceWilson.timeConcentrates`), a start at a tall box holds at every
coupling (`OpeningSize.exists_tall`), and the doors of that route are in `TimeDefectRoute`. For two eigenvalues the
rapidity statement is exact in `SurfaceGravity` (`gap_eq_log_dilation`). The pencil's `2 × 2` step and its metric
are `WilsonPencil.lean`.

Of the statements on the pole below, these restate the record in the ladder variable (read 2026-11-17, after
Tom: "why dont you look more around you're being too quick"):

* `four_lt_pole` is `LadderBridge.four_lt_ladder` at the pair `(q, 1)`; `poleSpectrum_tick` is
  `TraceLadder.ladder_sq` for that pair; `det_metric_ladder` is `WilsonPencil.det_metric` with
  `LadderBridge.disc_eq` (the discriminant of a pair is `(s − 4)` times its determinant).
* The two roots `1/q` and `1` of the vacuum's pencil are the two horizons of `HorizonFlip` (`two_mul_horizon`,
  `foldHorizon_factor`), and the gap inequality at `κ = 1/q` is "no state between the horizons"
  (`HorizonFlip.gapAbove_iff_foldHorizon`). The pair `(q, 1)` is `ZeroPair.velocity_pole` and the fold rung of
  `SurfaceGravity.fold_velocity_q`; a bound on every pair (vacuum, other eigenvalue) by the pole's is the velocity
  floor of `SurfaceGravity.sliceRatio_iff_sliceVelocity`, which has its own door.
* The odd trace `O(n)` is the trace on the antisymmetric part of two copies (`EvenOddTrace`,
  `contractsAt_iff_area`: the one-scale inequality is the contraction of areas). So `oddTr_double_le`
  is the doubling inequality of a trace on areas, and `ladderOfDefect p = 1 + coth(p/2)`
  (`EvenOddTrace.odd_div_even`).

Two facts of the record that sit beside the threshold used here. The thesis's identification asks for less than
"no state between the horizons": a Hecke step at `q` contracts by `2√q/(q + 1)`, the spin of the pole's hole
(`HeckeStep`, `HorizonFlip.gapAbove_of_heckeStep`, `inv_le_spin_sq`: `1/q ≤ 4q/(q + 1)²`); in the ladder variable
`4q/(q + 1)²` is `4` over the pole's ladder value. And the pole's ratio is realised on their kernel: for `SU(d)`
and every `q > 1` there is a coupling at which the plaquette decays by exactly `1/q` per step against the vacuum
(`LetterCoupling.plaquette_decay_flip_su`, zero spatial coupling; with the plaquettes on,
`LetterFlip.heat_dressed_plaquette`).

## What is new here

**1. One direction: the tick is a lower bound for every spectrum.** A transfer step with eigenvalues `λᵢ ≥ 0`
(`TraceConcentration.Spectrum`), `Z(n) = Σ λᵢⁿ`, ladder value `s(n) = Z(n)²/O(n)` with
`O(n) = (Z(n)² − Z(2n))/2` (`TraceLadder.traceLadder`).

* `oddTr_double_le`: `O(2n) ≤ O(n)²`.
* **`tick_le`**: `s(2n) ≥ (s(n) − 2)²`. For two states this is an equality (`TraceLadder.ladder_sq`), the tick
  `s ↦ (s − 2)²` of `HalfStepClock.ladder_tick`: among all spectra with one ladder value, two states tick slowest.
  No threshold: `TraceConcentration.Spectrum.p_double_le` needs a defect `p ≤ 1/4` (`s ≥ 9.04`); this needs none.
* `ladder_grows`: past the cusp, `s(n) > 4`, the ladder value increases at every doubling of the period.
* `tick_iterate`: if `w + 1/w ≤ s(n) − 2` then `w^{2ᵏ} + w^{−2ᵏ} ≤ s(2ᵏn) − 2` (the doubling `t ↦ t² − 2` of
  rh-lean's clock, here an inequality).
* **`ratio_pow_mul_le`**, **`ratio_pow_le_exp`**: the gap from one ladder value. If `s(n) ≥ 4cosh²τ`, every other
  eigenvalue has `(λⱼ/λ_top)ⁿ ≤ e^{−2τ}`: the mass times the period is at least twice the rapidity of the ladder
  value (`KerrOrbits.ladder`, `s = 4cosh²τ`). Equality for two states. At the cusp it says nothing; past it, a gap.
* `ladderOfDefect p = 2/(1 − e^{−p})`: the ladder value as a function of the doubling defect
  (`traceLadder_eq_ladderOfDefect`); past the cusp exactly when `p < log 2` (`four_lt_ladderOfDefect_iff`);
  `2/p ≤ ladderOfDefect p`.

**The pole** (Tom, 2026-11-17: "we alos have the 2x2 at the pole"). The pencil `1 − λz + qz²` of `WilsonPencil` has
the step `T = [[λ, −q], [1, 0]]` and the metric `M` with `Tᵀ M T = q M`. The first three items restate the record
(see above); what is new is the step from one value of the trace to every pair: `ratio_pow_le_pole`,
`gapForm_nonneg_of_ladder`, `cube_above_pole`.

* `pencil_trace_det`: `T` has trace `λ` and determinant `q`, so its ladder value is `λ²/q`.
  **`det_metric_ladder`**: `det M = q (4 − s)/4`. **The sign of the pencil's metric is the cusp**:
  `metric_nonneg_iff_ladder`, positive semidefinite exactly on the rotation side `s ≤ 4` (the Ramanujan range).
* `pole_ladder`, **`four_lt_pole`**: at the vacuum's eigenvalue `λ = q + 1` the ladder value is
  `(q + 1)²/q = 2 + q + 1/q > 4`; the vacuum is the one eigenvalue past the cusp (`WilsonPencil.vacuum_metric`:
  `det M = −(q − 1)²/4`). `pole_roots`: there the step has the eigenvalues `q` and `1`.
* `poleSpectrum q`: those two eigenvalues as a spectrum. `poleSpectrum_ladder`: its ladder value at the period `n`
  is `(qⁿ + 1)²/qⁿ`. **`poleSpectrum_tick`**: it ticks exactly, `s(2n) = (s(n) − 2)²`: the pole is the equality
  case of `tick_le`.
* **`ratio_pow_le_pole`**: a spectrum whose ladder value at the period `n` is at least the pole's, `(q + 1)²/q`,
  has `(λⱼ/λ_top)ⁿ ≤ 1/q`, the pole's own ratio. **`gapForm_nonneg_of_ladder`**: then every excited state
  `t = (λⱼ/λ_top)ⁿ` satisfies the gap form `κ − (1 + κ)t + t² ≥ 0` at `κ = 1/q`
  (`WilsonPencil.second_difference_eq`: no spectrum between the two roots of the vacuum's own pencil). This is the
  hypothesis of `TimeDefectRoute.gap_form_ge`. **The pole is the threshold: what the terminal's gap form needs from
  a box is a ladder value at least the pole's.**

**2. The turned torus.**

* `PeriodSymmetric L`: `L (x ∘ σ) = L x` for every permutation `σ` of the directions.
* `HasTransfer L i₀`: along every line of time periods, `L` is the logarithm of the trace of the powers of one
  finite spectrum of nonnegative eigenvalues. `TimePositive L i₀`: the defect of doubling time is nonnegative and
  squares; `timePositive_of_transfer`.
* **`positivity_of_time`**: the symmetry and the time direction give `TraceDoublingFour.Positivity L`, the same
  structure in every direction (`TraceFamily.positivity_of_traces` asks for a second family of spectra instead).
  The space directions then need no transfer operator of their own: what is needed is tori with unequal periods,
  the symmetry, and the time direction at arbitrary transverse periods.
* `D_cube_eq`: at a cube every direction has the same defect.

**3. The cubic start** (restated, see above). `CubicStart L n`: the box defect
`Δ L (n, …, n) = 2^d L(n, …, n) − L(2n, …, 2n)` is at most `4^{−(d+3)}`. It uses the cube of side `n` and the cube
of side `2n` only.

* `clock_of_positivity`, `clock_every_direction`: from a cubic start, at the cube of side `2ᵏn` the defect of every
  direction is at most `4^{−(d+1)} (1/16)^{2ᵏ}`.
* `ladder_every_direction`, `past_cusp_every_direction`: there the ladder value of every direction is at least
  `2 · 4^{d+1} · 16^{2ᵏ}`. **`cube_above_pole`**: so it is at least the pole's at `q = 16^{2ᵏ}`.
* `gap_every_cube`: the transfer operator of the cube of side `2ᵏn` has every eigenvalue ratio at most
  `exp(−log 16 / n)`, for every `k`.

## Against the receipt

`scratch_half_step_clock/_out_turned_direction.txt`. Test (1) is `PeriodSymmetric` (seven tori, four couplings,
`1.8·10⁻¹⁴`). The time column of test (2), the box `(N; 2, 2)` with `N = 2, 4, 8, 16, 32`, obeys `tick_le` at
every coupling; at `β = 0.50`: `4.726, 29.994, 1749.4, 6.14·10⁶, 7.04·10¹³` against the squares
`7.43, 783.7, 3.05·10⁶, 3.77·10¹³`. Its space column falls to `2`: there the doubled period is not the period of
the ladder value, and no statement here applies. Test (3), the cubes: `β = 0.50` gives `4.73, 51.8, 2978` at
sides `2, 3, 4`. For scale: the pole at `q = 2` has ladder value `4.5`; the cube of side `2` has `4.73` at
`β = 0.50` and `2.75` at the critical coupling. The box defect itself is on record at the smallest cube only
(`scratch_small_torus/RESULTS.md`, second part): `2.99·10⁻⁴` at `β = 0.05`, above the three-direction threshold
`2.4·10⁻⁴`, then `0.183` at `0.25` and `3.49` at `0.50`. The two receipts agree through the telescoping of the box
defect: at `β = 0.25`, `4·0.0304 + 2·0.0301 + 0.0006 = 0.183` (the cube's one-direction defect, the space defect of
the box `(4; 2, 2)`, the time defect of the `4 × 4` slice at period `2`; arithmetic on the receipts, no new run).
The record's reading there: the defect at a small box is carried by the flux states round a period, so the box has
to be large in units of the string tension, not of the correlation length. This test printed the one-direction
defect at the sides `2, 3, 4`; the box defect at the side `4` needs the torus `8³`. So `CubicStart` is not checked at
any cube where it could hold.

## What this is not

`L` is a hypothesis. On the submission's kernel the time direction over a cubic spatial torus is proved
(`OpeningTraceWilson.timeConcentrates`); tori with unequal spatial periods are not in their library, so
`PeriodSymmetric` and the positivity at the boxes between two cubes are not proved for the Wilson theory
(`CubicRoute.CubicExtension`) (since: `TorusExtension`: the tori are built, `TorusExtension.torusL`, with the
positivity at every box, `TorusExtension.torus_positivity`, and `TorusExtension.torus_cubicExtension`;
`PeriodSymmetric` is not used there and is still not proved). `HasTransfer` is stated for a finite spectrum.
`CubicStart` is not proved at any box
of the Wilson family. Its threshold `4^{−(d+3)}` is sufficient and not sharp. The statements on the pole are
identities for one eigenvalue: they place the threshold and do not show that a box is past it. Part 1 is at fixed
transverse periods: it bounds the gap of one transfer operator and is not uniform in the volume. The route's other
open input, `OpeningTraceWilson.WilsonDiagonalGrowth`, is not touched here; the cubic start is an alternative to it,
not a proof of it.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.CubicClock

open Finset YangMills.TraceConcentration YangMills.EvenOddTrace YangMills.TraceLadder
  YangMills.TraceDoublingFour

/-! ## 1. One direction: the tick is a lower bound for every spectrum -/

/-- Power sums of nonnegative numbers: with `P₁ = Σ a`, `P₂ = Σ a²`,
`P₂² − Σ a⁴ ≤ (P₁² − P₂)²/2`. In elementary symmetric functions: `e₂(a²) ≤ e₂(a)²`. -/
lemma pair_sq_le {κ : Type*} [Fintype κ] (a : κ → ℝ) (ha : ∀ i, 0 ≤ a i) (P1 P2 : ℝ)
    (hP1 : ∑ i, a i = P1) (hP2 : ∑ i, a i ^ 2 = P2) :
    P2 ^ 2 - ∑ i, (a i ^ 2) ^ 2 ≤ (P1 ^ 2 - P2) ^ 2 / 2 := by
  classical
  have hrest1 : ∀ i, ∑ j ∈ univ.erase i, a j = P1 - a i := fun i => by
    rw [Finset.sum_erase_eq_sub (mem_univ i), hP1]
  have hrest2 : ∀ i, ∑ j ∈ univ.erase i, a j ^ 2 = P2 - a i ^ 2 := fun i => by
    rw [Finset.sum_erase_eq_sub (mem_univ i), hP2]
  have hle1 : ∀ i, a i ≤ P1 := fun i => by
    rw [← hP1]
    exact Finset.single_le_sum (fun j _ => ha j) (mem_univ i)
  -- each term of `P₂² − Σ a⁴` against the square of `cᵢ = aᵢ (P₁ − aᵢ)`
  have h1 : ∀ i, a i ^ 2 * (P2 - a i ^ 2) ≤ (a i * (P1 - a i)) ^ 2 := by
    intro i
    have h := sum_sq_le_sq_sum (univ.erase i) a (fun j _ => ha j)
    rw [hrest1, hrest2] at h
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have hC : ∑ i, a i * (P1 - a i) = P1 ^ 2 - P2 := by
    have e : ∀ i ∈ (univ : Finset κ), a i * (P1 - a i) = a i * P1 - a i ^ 2 := fun i _ => by ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.sum_mul, hP1, hP2]
    ring
  have hc0 : ∀ i, 0 ≤ a i * (P1 - a i) := fun i => mul_nonneg (ha i) (by linarith [hle1 i])
  -- each `cᵢ` is at most half the sum of all of them
  have h3 : ∀ i, 2 * (a i * (P1 - a i)) ≤ P1 ^ 2 - P2 := by
    intro i
    have hsplit : ∑ j ∈ univ.erase i, a j * (P1 - a j) = (P1 ^ 2 - P2) - a i * (P1 - a i) := by
      rw [Finset.sum_erase_eq_sub (mem_univ i), hC]
    have hge : ∑ j ∈ univ.erase i, a j * a i ≤ ∑ j ∈ univ.erase i, a j * (P1 - a j) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have hi : a i ≤ ∑ l ∈ univ.erase j, a l :=
        Finset.single_le_sum (fun l _ => ha l) (Finset.mem_erase.mpr ⟨hji.symm, mem_univ i⟩)
      rw [hrest1] at hi
      exact mul_le_mul_of_nonneg_left hi (ha j)
    rw [← Finset.sum_mul, hrest1, hsplit] at hge
    nlinarith [hge]
  have h4 : ∑ i, (a i * (P1 - a i)) ^ 2 ≤ (P1 ^ 2 - P2) ^ 2 / 2 := by
    have h : ∑ i, (a i * (P1 - a i)) ^ 2 ≤ ∑ i, a i * (P1 - a i) * ((P1 ^ 2 - P2) / 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left (by linarith [h3 i]) (hc0 i)
    rw [← Finset.sum_mul, hC] at h
    have e : (P1 ^ 2 - P2) * ((P1 ^ 2 - P2) / 2) = (P1 ^ 2 - P2) ^ 2 / 2 := by ring
    rw [e] at h
    exact h
  have h5 : P2 ^ 2 - ∑ i, (a i ^ 2) ^ 2 = ∑ i, a i ^ 2 * (P2 - a i ^ 2) := by
    have e : ∀ i ∈ (univ : Finset κ), a i ^ 2 * (P2 - a i ^ 2) = a i ^ 2 * P2 - (a i ^ 2) ^ 2 :=
      fun i _ => by ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.sum_mul, hP2]
    ring
  rw [h5]
  exact (Finset.sum_le_sum fun i _ => h1 i).trans h4

section Tick

variable {κ : Type*} [Fintype κ] (S : Spectrum κ)

/-- The odd trace of two copies at twice the period is at most the square of the odd trace. -/
theorem oddTr_double_le (n : ℕ) : oddTr S (2 * n) ≤ oddTr S n ^ 2 := by
  have h4 : S.Z (2 * (2 * n)) = ∑ i, ((S.lam i ^ n) ^ 2) ^ 2 := by
    rw [S.Z_two_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_mul']
  have h := pair_sq_le (fun i => S.lam i ^ n) (fun i => pow_nonneg (S.nonneg i) n) (S.Z n) (S.Z (2 * n))
    rfl (S.Z_two_mul n).symm
  beta_reduce at h
  rw [← h4] at h
  unfold oddTr
  have e : ((S.Z n ^ 2 - S.Z (2 * n)) / 2) ^ 2 = (S.Z n ^ 2 - S.Z (2 * n)) ^ 2 / 4 := by ring
  rw [e]
  linarith

/-- **The tick is a lower bound for every spectrum**: `s(2n) ≥ (s(n) − 2)²`. Equality for two states
(`TraceLadder.ladder_sq`). -/
theorem tick_le (n : ℕ) (hO : 0 < oddTr S (2 * n)) :
    (traceLadder S n - 2) ^ 2 ≤ traceLadder S (2 * n) := by
  have hle := oddTr_double_le S n
  have hOn : oddTr S n ≠ 0 := by
    intro h0
    rw [h0] at hle
    norm_num at hle
    linarith
  have hZ := Z_two_mul_eq S n hOn
  have key : (traceLadder S n - 2) ^ 2 * oddTr S (2 * n) ≤ S.Z (2 * n) ^ 2 := by
    rw [hZ, mul_pow]
    exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
  show (traceLadder S n - 2) ^ 2 ≤ S.Z (2 * n) ^ 2 / oddTr S (2 * n)
  rw [le_div_iff₀ hO]
  exact key

/-- **Past the cusp the clock runs, for every spectrum**: if `s(n) > 4` then `s(2n) > s(n)`. -/
theorem ladder_grows (n : ℕ) (hO : 0 < oddTr S (2 * n)) (h4 : 4 < traceLadder S n) :
    traceLadder S n < traceLadder S (2 * n) := by
  have h := tick_le S n hO
  nlinarith

/-- **The clock, iterated.** If `w + 1/w ≤ s(n) − 2` then `w^{2ᵏ} + w^{−2ᵏ} ≤ s(2ᵏn) − 2`: the doubling
`t ↦ t² − 2` as an inequality. -/
theorem tick_iterate (n : ℕ) {j : κ} (hj : j ≠ S.top) (hpos : 0 < S.lam j) {w : ℝ} (hw : 0 < w)
    (h : w + w⁻¹ ≤ traceLadder S n - 2) (k : ℕ) :
    w ^ 2 ^ k + w⁻¹ ^ 2 ^ k ≤ traceLadder S (2 ^ k * n) - 2 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hO := oddTr_pos S (2 * (2 ^ k * n)) hj hpos
    have ht := tick_le S (2 ^ k * n) hO
    have hv : 0 < w ^ 2 ^ k := pow_pos hw _
    have hvi0 : 0 < w⁻¹ ^ 2 ^ k := pow_pos (inv_pos.mpr hw) _
    have hvi : w ^ 2 ^ k * w⁻¹ ^ 2 ^ k = 1 := by rw [← mul_pow, mul_inv_cancel₀ hw.ne', one_pow]
    have e : 2 ^ (k + 1) * n = 2 * (2 ^ k * n) := by ring
    have e1 : w ^ 2 ^ (k + 1) = (w ^ 2 ^ k) ^ 2 := by rw [← pow_mul, pow_succ]
    have e2 : w⁻¹ ^ 2 ^ (k + 1) = (w⁻¹ ^ 2 ^ k) ^ 2 := by rw [← pow_mul, pow_succ]
    rw [e, e1, e2]
    have h2 := mul_self_le_mul_self (add_pos hv hvi0).le ih
    nlinarith [h2, hvi, ht]

/-- The ratio of an eigenvalue to the largest, to the power of the period, is at most the excited trace. -/
lemma ratio_pow_le_s (N : ℕ) {j : κ} (hj : j ≠ S.top) : (S.lam j / S.lam S.top) ^ N ≤ S.s N := by
  have ha := pow_pos S.top_pos N
  have hpair := top_add_le S N hj
  unfold Spectrum.s
  rw [div_pow, le_sub_iff_add_le, div_add_one ha.ne', div_le_div_iff_of_pos_right ha]
  linarith

/-- **The gap from one ladder value.** If `w + 1/w ≤ s(n) − 2`, every other positive eigenvalue has
`(λⱼ/λ_top)ⁿ · w ≤ 1`. -/
theorem ratio_pow_mul_le (n : ℕ) {j : κ} (hj : j ≠ S.top) (hpos : 0 < S.lam j) {w : ℝ} (hw : 0 < w)
    (h : w + w⁻¹ ≤ traceLadder S n - 2) :
    (S.lam j / S.lam S.top) ^ n * w ≤ 1 := by
  by_contra hc
  rw [not_le] at hc
  have hk : ∀ k : ℕ, ((S.lam j / S.lam S.top) ^ n * w) ^ 2 ^ k ≤ 2 := by
    intro k
    have hO := oddTr_pos S (2 ^ k * n) hj hpos
    have h1 := ratio_pow_le_s S (2 ^ k * n) hj
    have h2 := excited_le S (2 ^ k * n) hO
    have h3 := tick_iterate S n hj hpos hw h k
    have hwk : 0 < w ^ 2 ^ k := pow_pos hw _
    have hu : w ^ 2 ^ k ≤ traceLadder S (2 ^ k * n) - 2 := by
      have := pow_pos (inv_pos.mpr hw) (2 ^ k)
      linarith
    have h4 : (S.lam j / S.lam S.top) ^ (2 ^ k * n) ≤ 2 / w ^ 2 ^ k :=
      h1.trans (h2.trans (div_le_div_of_nonneg_left (by norm_num) hwk hu))
    rw [le_div_iff₀ hwk] at h4
    rw [mul_pow, ← pow_mul']
    exact h4
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt 2 hc
  have hmono : ((S.lam j / S.lam S.top) ^ n * w) ^ m ≤ ((S.lam j / S.lam S.top) ^ n * w) ^ 2 ^ m :=
    pow_le_pow_right₀ hc.le Nat.lt_two_pow_self.le
  linarith [hk m]

/-- **The rapidity of the ladder value bounds the gap.** If `s(n) ≥ 4cosh²τ`, every other positive eigenvalue
has `(λⱼ/λ_top)ⁿ ≤ e^{−2τ}`. -/
theorem ratio_pow_le_exp (n : ℕ) {j : κ} (hj : j ≠ S.top) (hpos : 0 < S.lam j) (τ : ℝ)
    (h : 4 * Real.cosh τ ^ 2 ≤ traceLadder S n) :
    (S.lam j / S.lam S.top) ^ n ≤ Real.exp (-(2 * τ)) := by
  have hw : 0 < Real.exp (2 * τ) := Real.exp_pos _
  have e : Real.exp (2 * τ) + (Real.exp (2 * τ))⁻¹ = 4 * Real.cosh τ ^ 2 - 2 := by
    have h1 : Real.exp (2 * τ) = Real.exp τ ^ 2 := by rw [sq, ← Real.exp_add, two_mul]
    have h2 : Real.exp (-(2 * τ)) = Real.exp (-τ) ^ 2 := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    have h3 : Real.exp τ * Real.exp (-τ) = 1 := by rw [← Real.exp_add]; simp
    rw [← Real.exp_neg, Real.cosh_eq, h1, h2]
    linear_combination (-2 : ℝ) * h3
  have hmul := ratio_pow_mul_le S n hj hpos hw (by rw [e]; linarith)
  rw [Real.exp_neg, ← one_div, le_div_iff₀ hw]
  exact hmul

/-! ### The ladder value of a doubling defect -/

/-- The ladder value of a doubling defect `p`: `2 / (1 − e^{−p})`, so that `e^p = s/(s − 2)`. -/
def ladderOfDefect (p : ℝ) : ℝ := 2 / (1 - Real.exp (-p))

lemma one_sub_exp_neg_pos {p : ℝ} (hp : 0 < p) : 0 < 1 - Real.exp (-p) := by
  have h : Real.exp (-p) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
  rw [Real.exp_zero] at h
  linarith

/-- The ladder value of a trace is the ladder value of its doubling defect. -/
theorem traceLadder_eq_ladderOfDefect (n : ℕ) (hO : 0 < oddTr S n) :
    traceLadder S n = ladderOfDefect (S.p n) := by
  have h2 := two_lt S n hO
  have he := exp_p_ladder S n hO
  have hs : traceLadder S n ≠ 0 := by
    have : (0 : ℝ) < traceLadder S n := by linarith
    exact this.ne'
  have e : 1 - (traceLadder S n - 2) / traceLadder S n = 2 / traceLadder S n := by
    rw [eq_div_iff hs, sub_mul, one_mul, div_mul_cancel₀ _ hs]
    ring
  unfold ladderOfDefect
  rw [Real.exp_neg, he, inv_div, e, div_div_eq_mul_div]
  ring

/-- **Past the cusp** exactly when the defect is below `log 2`. -/
theorem four_lt_ladderOfDefect_iff {p : ℝ} (hp : 0 < p) : 4 < ladderOfDefect p ↔ p < Real.log 2 := by
  unfold ladderOfDefect
  rw [lt_div_iff₀ (one_sub_exp_neg_pos hp)]
  have h2 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  constructor
  · intro h
    have hlt : Real.exp (-Real.log 2) < Real.exp (-p) := by rw [h2]; linarith
    have := Real.exp_lt_exp.mp hlt
    linarith
  · intro h
    have hlt : Real.exp (-Real.log 2) < Real.exp (-p) := Real.exp_lt_exp.mpr (by linarith)
    rw [h2] at hlt
    linarith

/-- A small defect is a large ladder value: `2/p ≤ ladderOfDefect p`. -/
theorem two_div_le_ladderOfDefect {p : ℝ} (hp : 0 < p) : 2 / p ≤ ladderOfDefect p := by
  unfold ladderOfDefect
  have h2 : 1 - Real.exp (-p) ≤ p := by linarith [Real.add_one_le_exp (-p)]
  exact div_le_div_of_nonneg_left (by norm_num) (one_sub_exp_neg_pos hp) h2

/-! ### The pole: the pencil's `2 × 2` step at the vacuum's eigenvalue -/

/-- The pencil's step `T = [[λ, −q], [1, 0]]` has trace `λ` and determinant `q`: its ladder value is `λ²/q`. -/
theorem pencil_trace_det (l q : ℝ) :
    (WilsonPencil.T l q).trace = l ∧ (WilsonPencil.T l q).det = q := by
  constructor
  · simp [WilsonPencil.T, Matrix.trace_fin_two]
  · simp [WilsonPencil.T, Matrix.det_fin_two]

/-- **The sign of the pencil's metric is the cusp**: `det M = q (4 − s)/4` with `s = λ²/q` the ladder value of
the pencil's step. -/
theorem det_metric_ladder (l q : ℝ) (hq : q ≠ 0) :
    (WilsonPencil.M l q).det = q * (4 - l ^ 2 / q) / 4 := by
  rw [WilsonPencil.det_metric]
  field_simp

/-- The pencil's metric is positive semidefinite exactly on the rotation side, `s ≤ 4`. -/
theorem metric_nonneg_iff_ladder (l : ℝ) {q : ℝ} (hq : 0 < q) :
    0 ≤ (WilsonPencil.M l q).det ↔ l ^ 2 / q ≤ 4 := by
  rw [WilsonPencil.det_metric_nonneg_iff, div_le_iff₀ hq]

/-- The ladder value at the pole, `λ = q + 1`: `(q + 1)²/q = 2 + q + 1/q`. -/
theorem pole_ladder {q : ℝ} (hq : q ≠ 0) : (q + 1) ^ 2 / q = 2 + (q + q⁻¹) := by
  field_simp
  ring

/-- **The vacuum is past the cusp**: for `q > 0`, `q ≠ 1`, the pole's ladder value is above `4`. -/
theorem four_lt_pole {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) : 4 < (q + 1) ^ 2 / q := by
  rw [lt_div_iff₀ hq]
  have h1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have h2 : 0 < (q - 1) ^ 2 := by positivity
  nlinarith

/-- At the pole the step has the eigenvalues `q` and `1`. -/
theorem pole_roots (q x : ℝ) : x ^ 2 - (q + 1) * x + q = (x - q) * (x - 1) := by ring

/-- The pole pair as a spectrum: the eigenvalues `q ≥ 1` and `1`. -/
def poleSpectrum (q : ℝ) (hq : 1 ≤ q) : Spectrum (Fin 2) where
  lam := ![q, 1]
  nonneg i := by
    fin_cases i
    · show (0 : ℝ) ≤ q
      linarith
    · show (0 : ℝ) ≤ 1
      norm_num
  top := 0
  top_pos := by
    show (0 : ℝ) < q
    linarith
  le_top i := by
    fin_cases i
    · show q ≤ q
      exact le_rfl
    · show (1 : ℝ) ≤ q
      exact hq

/-- The ladder value of the pole at the period `n`: `(qⁿ + 1)²/qⁿ`. -/
theorem poleSpectrum_ladder (q : ℝ) (hq : 1 ≤ q) (n : ℕ) :
    traceLadder (poleSpectrum q hq) n = (q ^ n + 1) ^ 2 / q ^ n := by
  have hq0 : (0 : ℝ) < q := by linarith
  have hqn : q ^ n ≠ 0 := (pow_pos hq0 n).ne'
  rw [traceLadder_pair]
  show KerrOrbits.ladder (q ^ n) (1 ^ n) = _
  unfold KerrOrbits.ladder
  rw [one_pow, mul_one]

/-- **The pole ticks exactly**: `s(2n) = (s(n) − 2)²`, the equality case of `tick_le`. -/
theorem poleSpectrum_tick (q : ℝ) (hq : 1 ≤ q) (n : ℕ) :
    traceLadder (poleSpectrum q hq) (2 * n) = (traceLadder (poleSpectrum q hq) n - 2) ^ 2 := by
  have hq0 : (0 : ℝ) < q := by linarith
  have hqn : q ^ n ≠ 0 := (pow_pos hq0 n).ne'
  rw [poleSpectrum_ladder, poleSpectrum_ladder, pow_mul']
  field_simp
  ring

/-- **At or above the pole's ladder value, at least the pole's gap.** If `s(n) ≥ (q + 1)²/q`, every other positive
eigenvalue has `(λⱼ/λ_top)ⁿ ≤ 1/q`. -/
theorem ratio_pow_le_pole (n : ℕ) {j : κ} (hj : j ≠ S.top) (hpos : 0 < S.lam j) {q : ℝ} (hq : 0 < q)
    (h : (q + 1) ^ 2 / q ≤ traceLadder S n) :
    (S.lam j / S.lam S.top) ^ n ≤ q⁻¹ := by
  have hr := ratio_pow_mul_le S n hj hpos hq (by rw [pole_ladder hq.ne'] at h; linarith)
  rw [← one_div, le_div_iff₀ hq]
  exact hr

/-- **The pole is the threshold of the gap form.** If the ladder value at the period `n` is at least the pole's,
`(q + 1)²/q` with `q ≥ 1`, every excited state `t = (λⱼ/λ_top)ⁿ` satisfies `κ − (1 + κ)t + t² ≥ 0` at `κ = 1/q`:
no spectrum between the two roots of the vacuum's own pencil (`WilsonPencil.second_difference_eq`). -/
theorem gapForm_nonneg_of_ladder (n : ℕ) {j : κ} (hj : j ≠ S.top) (hpos : 0 < S.lam j) {q : ℝ} (hq : 1 ≤ q)
    (h : (q + 1) ^ 2 / q ≤ traceLadder S n) :
    0 ≤ q⁻¹ - (1 + q⁻¹) * (S.lam j / S.lam S.top) ^ n + ((S.lam j / S.lam S.top) ^ n) ^ 2 := by
  have hq0 : 0 < q := by linarith
  have htk := ratio_pow_le_pole S n hj hpos hq0 h
  have hk1 : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq
  nlinarith [mul_nonneg (sub_nonneg.mpr htk) (sub_nonneg.mpr (htk.trans hk1))]

end Tick

/-! ## 2. The turned torus -/

variable {ι : Type*} [DecidableEq ι] {L : (ι → ℕ) → ℝ}

/-- The torus with its directions permuted is the same torus: `L (x ∘ σ) = L x`. -/
def PeriodSymmetric (L : (ι → ℕ) → ℝ) : Prop := ∀ (σ : Equiv.Perm ι) (x : ι → ℕ), L (x ∘ σ) = L x

/-- The transfer structure in the direction `i₀`: the defect of doubling its period is nonnegative, and it
squares when that period is doubled. -/
structure TimePositive (L : (ι → ℕ) → ℝ) (i₀ : ι) : Prop where
  nonneg : ∀ x, 0 ≤ D L i₀ x
  sq : ∀ x, D L i₀ x ≤ 1 / 4 → D L i₀ (Function.update x i₀ (2 * x i₀)) ≤ 4 * D L i₀ x ^ 2

/-- The direction `i₀` has a transfer operator: along every line of periods of `i₀`, `L` is the logarithm of the
trace of the powers of one finite spectrum of nonnegative eigenvalues. -/
def HasTransfer (L : (ι → ℕ) → ℝ) (i₀ : ι) : Prop :=
  ∀ x : ι → ℕ, ∃ (κ : Type) (_ : Fintype κ) (S : Spectrum κ),
    ∀ m : ℕ, L (Function.update x i₀ m) = Real.log (S.Z m)

/-- On a line of periods of `i₀` carried by a spectrum, the defect of `L` is the defect of the spectrum. -/
lemma D_line {i₀ : ι} {x : ι → ℕ} {κ : Type} [Fintype κ] (S : Spectrum κ)
    (hS : ∀ m : ℕ, L (Function.update x i₀ m) = Real.log (S.Z m)) (m : ℕ) :
    D L i₀ (Function.update x i₀ m) = S.p m := by
  unfold D Spectrum.p
  rw [Function.update_self, Function.update_idem, hS, hS]

lemma D_of_transfer {i₀ : ι} {x : ι → ℕ} {κ : Type} [Fintype κ] (S : Spectrum κ)
    (hS : ∀ m : ℕ, L (Function.update x i₀ m) = Real.log (S.Z m)) : D L i₀ x = S.p (x i₀) := by
  have h := D_line S hS (x i₀)
  rwa [Function.update_eq_self] at h

/-- A transfer operator in the direction `i₀` gives the transfer structure in that direction
(`Spectrum.p_nonneg`, `Spectrum.p_double_le`). -/
theorem timePositive_of_transfer {i₀ : ι} (h : HasTransfer L i₀) : TimePositive L i₀ where
  nonneg x := by
    obtain ⟨κ, _, S, hS⟩ := h x
    rw [D_of_transfer S hS]
    exact S.p_nonneg _
  sq x hx := by
    classical
    obtain ⟨κ, _, S, hS⟩ := h x
    rw [D_of_transfer S hS] at hx ⊢
    rw [D_line S hS]
    exact S.p_double_le _ hx

/-- Turning the torus carries the defect of one direction to the defect of another. -/
lemma D_comp (hs : PeriodSymmetric L) (σ : Equiv.Perm ι) (i : ι) (x : ι → ℕ) :
    D L (σ.symm i) (x ∘ σ) = D L i x := by
  have e : Function.update (x ∘ σ) (σ.symm i) (2 * (x ∘ σ) (σ.symm i)) =
      Function.update x i (2 * x i) ∘ σ := by
    rw [Function.update_comp_equiv, Function.comp_apply, Equiv.apply_symm_apply]
  unfold D
  rw [e, hs σ x, hs σ]

/-- **The time direction and the symmetry give every direction.** -/
theorem positivity_of_time (hs : PeriodSymmetric L) {i₀ : ι} (ht : TimePositive L i₀) : Positivity L where
  nonneg i x := by
    have h := D_comp hs (Equiv.swap i i₀) i x
    rw [Equiv.symm_swap, Equiv.swap_apply_left] at h
    rw [← h]
    exact ht.nonneg _
  sq i x hx := by
    have hσ : (Equiv.swap i i₀).symm i = i₀ := by rw [Equiv.symm_swap, Equiv.swap_apply_left]
    have h := D_comp hs (Equiv.swap i i₀) i x
    have h' := D_comp hs (Equiv.swap i i₀) i (Function.update x i (2 * x i))
    rw [hσ] at h h'
    have e : Function.update x i (2 * x i) ∘ (Equiv.swap i i₀) =
        Function.update (x ∘ Equiv.swap i i₀) i₀ (2 * (x ∘ Equiv.swap i i₀) i₀) := by
      rw [Function.update_comp_equiv, hσ, Function.comp_apply, Equiv.swap_apply_right]
    rw [e] at h'
    rw [← h, ← h']
    exact ht.sq _ (by rw [h]; exact hx)

/-- At a cube every direction has the same defect. -/
lemma D_cube_eq (hs : PeriodSymmetric L) (i j : ι) (n : ℕ) :
    D L i (fun _ => n) = D L j (fun _ => n) := by
  have h := D_comp hs (Equiv.swap i j) i (fun _ => n)
  rw [Equiv.symm_swap, Equiv.swap_apply_left] at h
  exact h.symm

/-! ## 3. The cubic start -/

variable [Fintype ι]

/-- **The cubic start**: the box defect of the cube of side `n` is at most `4^{−(d+3)}`. -/
def CubicStart (L : (ι → ℕ) → ℝ) (n : ℕ) : Prop :=
  Δ L (fun _ => n) ≤ (1 / 4 : ℝ) ^ (Fintype.card ι + 3)

/-- The clock from a cubic start, with the positivity as the hypothesis (`TraceDoublingFour.delta_iterate` and
`D_le_delta`). -/
theorem clock_of_positivity (hP : Positivity L) {n : ℕ} (h0 : CubicStart L n) (k : ℕ) (i : ι) :
    D L i (fun _ => 2 ^ k * n) ≤ (1 / 4 : ℝ) ^ (Fintype.card ι + 1) * (1 / 16 : ℝ) ^ (2 ^ k) := by
  have hit := delta_iterate hP (fun _ => n) h0 k
  exact le_trans (D_le_delta hP i _) hit

/-- **From a cubic start the clock runs in every direction.** At the cube of side `2ᵏn`, the defect of every
direction is at most `4^{−(d+1)} (1/16)^{2ᵏ}`. -/
theorem clock_every_direction (hs : PeriodSymmetric L) {i₀ : ι} (ht : TimePositive L i₀) {n : ℕ}
    (h0 : CubicStart L n) (k : ℕ) (i : ι) :
    D L i (fun _ => 2 ^ k * n) ≤ (1 / 4 : ℝ) ^ (Fintype.card ι + 1) * (1 / 16 : ℝ) ^ (2 ^ k) := by
  exact clock_of_positivity (positivity_of_time hs ht) h0 k i

/-- From a cubic start, the ladder value of every direction at the cube of side `2ᵏn` is at least
`2 · 4^{d+1} · 16^{2ᵏ}`. -/
theorem ladder_every_direction (hs : PeriodSymmetric L) {i₀ : ι} (ht : TimePositive L i₀) {n : ℕ}
    (h0 : CubicStart L n) (k : ℕ) (i : ι) (hpos : 0 < D L i (fun _ => 2 ^ k * n)) :
    2 * 4 ^ (Fintype.card ι + 1) * 16 ^ (2 ^ k) ≤ ladderOfDefect (D L i (fun _ => 2 ^ k * n)) := by
  have hD := clock_every_direction hs ht h0 k i
  have h1 := two_div_le_ladderOfDefect hpos
  have hδ : (1 / 4 : ℝ) ^ (Fintype.card ι + 1) * (1 / 16 : ℝ) ^ (2 ^ k) =
      ((4 : ℝ) ^ (Fintype.card ι + 1) * 16 ^ (2 ^ k))⁻¹ := by
    rw [one_div, one_div, inv_pow, inv_pow, mul_inv]
  have hA : (0 : ℝ) < 4 ^ (Fintype.card ι + 1) * 16 ^ (2 ^ k) := by positivity
  rw [hδ] at hD
  have hAD := mul_le_mul_of_nonneg_left hD hA.le
  rw [mul_inv_cancel₀ hA.ne'] at hAD
  have h2 : (2 : ℝ) * 4 ^ (Fintype.card ι + 1) * 16 ^ (2 ^ k) ≤ 2 / D L i (fun _ => 2 ^ k * n) := by
    rw [le_div_iff₀ hpos]
    nlinarith [hAD]
  exact h2.trans h1

/-- From a cubic start, every direction is past the cusp at every cube of side `2ᵏn`. -/
theorem past_cusp_every_direction (hs : PeriodSymmetric L) {i₀ : ι} (ht : TimePositive L i₀) {n : ℕ}
    (h0 : CubicStart L n) (k : ℕ) (i : ι) (hpos : 0 < D L i (fun _ => 2 ^ k * n)) :
    4 < ladderOfDefect (D L i (fun _ => 2 ^ k * n)) := by
  have h := ladder_every_direction hs ht h0 k i hpos
  have h4 : (4 : ℝ) ≤ 4 ^ (Fintype.card ι + 1) := by
    calc (4 : ℝ) = 4 ^ 1 := (pow_one _).symm
      _ ≤ 4 ^ (Fintype.card ι + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h16 : (1 : ℝ) ≤ 16 ^ (2 ^ k) := one_le_pow₀ (by norm_num)
  have hAB : (4 : ℝ) * 1 ≤ 4 ^ (Fintype.card ι + 1) * 16 ^ (2 ^ k) :=
    mul_le_mul h4 h16 (by norm_num) (by positivity)
  linarith

/-- **From a cubic start every direction is above the pole.** At the cube of side `2ᵏn` the ladder value of every
direction is at least the pole's at `q = 16^{2ᵏ}`. -/
theorem cube_above_pole (hs : PeriodSymmetric L) {i₀ : ι} (ht : TimePositive L i₀) {n : ℕ}
    (h0 : CubicStart L n) (k : ℕ) (i : ι) (hpos : 0 < D L i (fun _ => 2 ^ k * n)) :
    ((16 : ℝ) ^ (2 ^ k) + 1) ^ 2 / 16 ^ (2 ^ k) ≤ ladderOfDefect (D L i (fun _ => 2 ^ k * n)) := by
  have h := ladder_every_direction hs ht h0 k i hpos
  have hQ : (1 : ℝ) ≤ 16 ^ (2 ^ k) := one_le_pow₀ (by norm_num)
  have hQ0 : (0 : ℝ) < 16 ^ (2 ^ k) := by positivity
  have h4 : (4 : ℝ) ≤ 4 ^ (Fintype.card ι + 1) := by
    calc (4 : ℝ) = 4 ^ 1 := (pow_one _).symm
      _ ≤ 4 ^ (Fintype.card ι + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hinv : ((16 : ℝ) ^ (2 ^ k))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hQ
  have hAB : (4 : ℝ) * 16 ^ (2 ^ k) ≤ 4 ^ (Fintype.card ι + 1) * 16 ^ (2 ^ k) :=
    mul_le_mul_of_nonneg_right h4 hQ0.le
  rw [pole_ladder hQ0.ne']
  linarith

/-- **One cube gives the gap at every larger cube.** `L` symmetric under permutations of the directions, with a
transfer operator in the direction `i₀`, and a cubic start at side `n`. Then for every `k`, a spectrum that
carries `L` on the line of periods of `i₀` through the cube of side `2ᵏn` has every eigenvalue ratio at most
`exp(−log 16 / n)`. -/
theorem gap_every_cube (hs : PeriodSymmetric L) {i₀ : ι} (hT : HasTransfer L i₀) {n : ℕ} (hn : 0 < n)
    (h0 : CubicStart L n) (k : ℕ) {κ : Type} [Fintype κ] (S : Spectrum κ)
    (hS : ∀ m : ℕ, L (Function.update (fun _ : ι => 2 ^ k * n) i₀ m) = Real.log (S.Z m))
    (j : κ) (hj : j ≠ S.top) :
    S.lam j / S.lam S.top ≤ Real.exp (-Real.log 16 / n) := by
  classical
  have hD : D L i₀ (fun _ => 2 ^ k * n) = S.p (2 ^ k * n) := D_of_transfer S hS
  have hclock := clock_every_direction hs (timePositive_of_transfer hT) h0 k i₀
  rw [hD] at hclock
  have hq : (1 / 4 : ℝ) ^ (Fintype.card ι + 1) ≤ 1 / 4 := by
    calc (1 / 4 : ℝ) ^ (Fintype.card ι + 1) ≤ (1 / 4) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 4 := pow_one _
  have hs0 : (0 : ℝ) ≤ (1 / 16 : ℝ) ^ (2 ^ k) := by positivity
  have hs1 : (1 / 16 : ℝ) ^ (2 ^ k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hprod : (1 / 4 : ℝ) ^ (Fintype.card ι + 1) * (1 / 16 : ℝ) ^ (2 ^ k) ≤
      1 / 4 * (1 / 16 : ℝ) ^ (2 ^ k) := mul_le_mul_of_nonneg_right hq hs0
  have hp4 : S.p (2 ^ k * n) ≤ 1 / 4 := by linarith
  have h1 : (S.lam j / S.lam S.top) ^ (2 ^ k * n) ≤ (1 / 16 : ℝ) ^ (2 ^ k) := by
    have := S.ratio_pow_le (2 ^ k * n) hp4 j hj
    linarith
  have hexp : Real.exp (-Real.log 16 / n) ^ (2 ^ k * n) = (1 / 16 : ℝ) ^ (2 ^ k) := by
    rw [← Real.exp_nat_mul]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have e : ((2 ^ k * n : ℕ) : ℝ) * (-Real.log 16 / n) = (2 ^ k : ℕ) * Real.log (1 / 16) := by
      rw [one_div, Real.log_inv]
      push_cast
      field_simp
    rw [e, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [← hexp] at h1
  have hm : 2 ^ k * n ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ two_ne_zero) hn.ne'
  have hr0 : 0 ≤ S.lam j / S.lam S.top := div_nonneg (S.nonneg j) S.top_pos.le
  exact (pow_le_pow_iff_left₀ hr0 (Real.exp_pos _).le hm).mp h1

end YangMills.CubicClock

#print axioms YangMills.CubicClock.tick_le
#print axioms YangMills.CubicClock.ladder_grows
#print axioms YangMills.CubicClock.ratio_pow_le_exp
#print axioms YangMills.CubicClock.traceLadder_eq_ladderOfDefect
#print axioms YangMills.CubicClock.four_lt_ladderOfDefect_iff
#print axioms YangMills.CubicClock.positivity_of_time
#print axioms YangMills.CubicClock.timePositive_of_transfer
#print axioms YangMills.CubicClock.clock_every_direction
#print axioms YangMills.CubicClock.past_cusp_every_direction
#print axioms YangMills.CubicClock.gap_every_cube
#print axioms YangMills.CubicClock.det_metric_ladder
#print axioms YangMills.CubicClock.poleSpectrum_tick
#print axioms YangMills.CubicClock.gapForm_nonneg_of_ladder
#print axioms YangMills.CubicClock.cube_above_pole
