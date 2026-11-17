import Mathlib
import YMGap.LadderBridge

/-!
# The ladder value of a trace, and Hartnoll–Yang's table as three eigenvalues (2026-11-17)

Tom, on `LadderBridge`: "explore other areas in the ymproof where this could connect"; of the three places found
(the trace route, Hartnoll and Yang's whole table, the quaternion blocks): "Trace and table".

## Where this comes from

* `YMGap/LadderBridge.lean`: the ladder value `s = (x + y)²/(xy)` of a pair of eigenvalues
  (`KerrOrbits.ladder`), and Hartnoll and Yang's function `g` on the imaginary axis of their table, where `g²` is
  that ladder value (`hyG_axis_sq`).
* `YMGap/TraceConcentration.lean`, `YMGap/EvenOddTrace.lean`: for a finite spectrum, `Z n = Σ λ_iⁿ`, the doubling
  defect `p n = 2 log Z n − log Z (2n)`, the even and the odd trace of two copies, `Z n ² = E + O`,
  `Z (2n) = E − O`.
* The record of Hartnoll and Yang's paper: `thesis_final/Refs/papers/hartnoll2025_READ.md` §1 and
  `thesis_final/DERIVATION_FROM_HARTNOLL_PRIMON_2026-09-07.md` §C(i). Their eq. (2) is the constraint
  `Σπ_a² − ½(Σπ_a)² + Θ(β₁ − β₂) + Θ(β₂ − β₃) + Θ(−β₁) = 0` on the three scale factors `β_a`; their eq. (3) is
  `β_a = (e^τ/√2) f_a(x, y)`; their eq. (4) is `π_τ² = y²(π_x² + π_y²)` on `0 ≤ x ≤ ½`, `x² + y² ≥ 1`; and
  `Σ_a β_a = (e^τ/√2) g(x, y)`. **The three functions `f_a` of eq. (3) are an image missing from the text layer of
  the paper in this repository** (`thesis_final/Refs/papers/hartnoll2025.md`). The ones used here,
  `(x, 1 − x, x² + y² − x)/y`, are what the record determines: their sum is `g` (`beta_sum`); their pair sum is `1`
  (`beta_pair`), which is the normalisation of eq. (4) (the kinetic form of eq. (2) is the inverse of
  `Σdβ² − (Σdβ)²`, whose value on `β` is minus twice the pair sum); and the three walls of eq. (2) are the three
  sides of the table of eq. (4), with the chamber `0 ≤ β₁ ≤ β₂ ≤ β₃` equal to the table (`table_iff`). They have
  not been compared with the formula printed in the paper.

## What is here

**1. The ladder value of a trace.** For any finite spectrum, `traceLadder S n = Z n ² / O n`, the square of the
trace over the odd trace of two copies.

* `traceLadder_pair`: for two eigenvalues it is `KerrOrbits.ladder` of the pair. `traceLadder_three`.
* `evenTr_eq`, `Z_two_mul_eq`: `E = (s − 1) O` and `Z (2n) = (s − 2) O`, for any spectrum (for a pair these are
  `KerrOrbits.even_form`, `square_form`). `two_lt`: `s > 2`. **`exp_p_ladder`**: `e^{p} = s/(s − 2)`: the doubling
  defect of the trace route is a function of the ladder value, `p = log(s/(s − 2))` (`p_eq_log`).
* **`card_le`**: with `k` eigenvalues, `s ≥ 2k/(k − 1)` (Cauchy–Schwarz). **`le_of_top`**: if the top eigenvalue
  is attained `k` times, `s ≤ 2k/(k − 1)` at every period. `traceLadder_const`: `k` equal eigenvalues have
  `s = 2k/(k − 1)`: `4` for two, `3` for three, `8/3` for four, and `2` in the limit. So the edge of the ladder
  (the cusp, `s = 4`) is the trace of two equal states, the flat rung `s = 3` the trace of three, and the value
  `2` of the rung `(2,3,4)` the trace of infinitely many.
* **`top_gt_half`**, **`top_simple`**: if `s > 4` at one period, the top eigenvalue holds more than half of the
  trace and is simple. Two equal top eigenvalues sit on the edge, so the constant is sharp. `excited_le`: the
  excited trace relative to the vacuum is at most `2/(s − 2)`.
* `ladder_sq`, `ladder_cube`: for a pair, doubling the period sends `s` to `(s − 2)²` and tripling it to
  `s (s − 3)²`.

**2. Hartnoll and Yang's table as three numbers up to scale.** `beta1`, `beta2`, `beta3` are
`x/y`, `(1 − x)/y`, `(x² + y² − x)/y`.

* `beta_sum`, `beta_pair`, **`hyG_sq`**: their sum is `g`, their pair sum is `1`, so
  `g² = (β₁ + β₂ + β₃)²/(β₁β₂ + β₁β₃ + β₂β₃)`: `g²` is the ladder value of the trace of the three scale factors,
  at every point of the half-plane. `LadderBridge.hyG_axis_sq` is the case `β₁ = 0`.
* The walls: `beta1_eq_zero_iff` (`x = 0`: the smallest is absent), `beta1_eq_beta2_iff` (`x = ½`: the two
  smaller are equal), `beta2_eq_beta3_iff` (`x² + y² = 1`: the two larger are equal). `table_iff`: the table is
  the chamber `0 ≤ β₁ ≤ β₂ ≤ β₃`.
* The corners: `beta_rho` (at `ρ` the three are equal), `beta_i` (at `i` they are `0, 1, 1`), `beta_axis` (on the
  imaginary axis they are `0, 1/y, y`). With part 1: `ρ` is three equal states (`s = 3`), `i` two equal states
  (`s = 4`), and toward the cusp one state holds the trace.
* `beta3_div_beta2`, **`gap_level_iff`**: the ratio of the two largest is `(x² + y² − x)/(1 − x)`, and it has the
  value `c` exactly on the circle `(x − (1 − c)/2)² + y² = ((1 + c)/2)²`, which is centred on the real axis and
  passes through the boundary point `1`: a geodesic of the half-plane ending at `1`. At `c = 1` it is the lower
  side of the table. `share_eq`: the share of the second among the two largest is `(1 − x)/((1 − x)² + y²)`, the
  real part of `1/(1 − z)`.

**3. The join.** `pointX`, `pointY`: for three numbers `a, b, c` with `a + b > 0` and positive pair sum `P`, the
point `(a/(a + b), √P/(a + b))` of the half-plane has scale factors `(a, b, c)/√P` (`beta_point`), and `g²` there
is `(a + b + c)²/P` (`hyG_point_sq`). **`traceLadder_eq_hyG`**: for a spectrum of three eigenvalues the ladder
value of the trace at the period `n` is `g²` at the point of `(λ₀ⁿ, λ₁ⁿ, λ₂ⁿ)`. `three_le`: for three eigenvalues
`s ≥ 3`, which is Hartnoll and Yang's minimum `g ≥ √3` at `ρ` (`LadderBridge.hyG_ge`).

So the three largest eigenvalues of a transfer step, to the power of the period and ordered, are a point of the
table. The lower side of the table is where the vacuum is degenerate (no gap); the side `x = ½` where the two
excited states are degenerate; the side `x = 0` is the two-level system of `LadderBridge`. With the vacuum the
largest, the gap times the period is the logarithm of `(x² + y² − x)/(1 − x)`, constant on the geodesics ending
at `1`.

## On the exact `ℤ₂` tori

`scratch_trace_ladder/` (no new spectra: computed from the doubling defects of
`scratch_small_torus/_out/doubling_defect_z2.json`; controls pass). The ladder value of the trace at the periods
`1, 2, 4`, on the 3×3 slice:

| β | 1 | 2 | 4 |
|---|---|---|---|
| 0.50 | 2.15 | 7.74 | 320 |
| 0.76 | 2.07 | 2.55 | 2.83 |
| 1.00 | 2.20 | 2.64 | 2.669 |

For `β ≤ 0.50` the trace is beyond the edge by the period `2` on every slice (2×2, 3×3, 4×4) and runs away. At
the critical coupling of the three-dimensional theory (`0.76`) and above it, it is not beyond the edge at any
period computed. At `β = 1.00` it stands at `8/3 = 2.667` on the 3×3 slice, the value of four equal states; a
two-dimensional slice has four flux sectors, whose tops are close to one another on that side
(`scratch_small_torus/RESULTS.md`). On the 2×2 slice it is `2.71` at the period `4`.

## What is and is not established

Exact: every statement of parts 1–3. Put together with the trace route: its input T8, a small doubling defect at
one box, is a ladder value far beyond the edge (`p ≤ 1/4` is `s ≥ 2/(1 − e^{−1/4}) ≈ 9.04`), and by `le_of_top` a
vacuum of multiplicity `k` keeps the trace at or below `2k/(k − 1) ≤ 4` at every period.

Readings, not theorems. That the four flux sectors are what holds the trace at `8/3` on the deconfined side: the
tops are close, not equal, so `le_of_top` does not apply as stated; the number is read off the receipt. That the
eigenvalues of a transfer step are scale factors of a universe: the identification is of three nonnegative
numbers up to scale, and Hartnoll and Yang's motion on the table (a billiard) is not the flow in the period.

Not established. The three functions of eq. (3) against the paper (above). Nothing for the Wilson partition
functions: they are not yet these traces in four directions (T6). No bound on a gap. Not on a route.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TraceLadder

open Finset YangMills.TraceConcentration YangMills.EvenOddTrace

/-! ## 1. The ladder value of a trace -/

section Trace

variable {ι : Type*} [Fintype ι] (S : Spectrum ι)

/-- The ladder value of the trace at the period `n`: the square of the trace over the odd trace of two copies. -/
def traceLadder (n : ℕ) : ℝ := S.Z n ^ 2 / oddTr S n

lemma oddTr_def (n : ℕ) : oddTr S n = (S.Z n ^ 2 - S.Z (2 * n)) / 2 := rfl

/-- The vacuum and one other state are part of the trace. -/
lemma top_add_le (n : ℕ) {j : ι} (hj : j ≠ S.top) : S.lam S.top ^ n + S.lam j ^ n ≤ S.Z n := by
  classical
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => S.lam i ^ n)
    (Finset.subset_univ ({S.top, j} : Finset ι)) (fun i _ _ => pow_nonneg (S.nonneg i) n)
  rw [Finset.sum_pair (Ne.symm hj)] at h
  exact h

/-- The odd trace is positive as soon as a second eigenvalue is. -/
theorem oddTr_pos (n : ℕ) {j : ι} (hj : j ≠ S.top) (hpos : 0 < S.lam j) : 0 < oddTr S n := by
  have hZ := S.Z_pos n
  have h2 := S.Z_two_mul_le_top n
  have hsum := top_add_le S n hj
  have h3 : 0 < S.Z n * S.lam j ^ n := mul_pos hZ (pow_pos hpos n)
  rw [oddTr_def]
  linarith [mul_le_mul_of_nonneg_left hsum hZ.le]

/-- The even trace in units of the odd trace. -/
theorem evenTr_eq (n : ℕ) (hO : oddTr S n ≠ 0) : evenTr S n = (traceLadder S n - 1) * oddTr S n := by
  unfold traceLadder
  rw [sub_mul, div_mul_cancel₀ _ hO, one_mul]
  have := even_add_odd S n
  linarith

/-- The trace of the doubled period in units of the odd trace. -/
theorem Z_two_mul_eq (n : ℕ) (hO : oddTr S n ≠ 0) : S.Z (2 * n) = (traceLadder S n - 2) * oddTr S n := by
  unfold traceLadder
  rw [sub_mul, div_mul_cancel₀ _ hO]
  have := oddTr_def S n
  linarith

/-- The ladder value of a trace is above two. -/
theorem two_lt (n : ℕ) (hO : 0 < oddTr S n) : 2 < traceLadder S n := by
  unfold traceLadder
  rw [lt_div_iff₀ hO]
  have := oddTr_def S n
  have h2 := S.Z_pos (2 * n)
  linarith

/-- **The doubling defect is a function of the ladder value**: `e^{p} = s/(s − 2)`. -/
theorem exp_p_ladder (n : ℕ) (hO : 0 < oddTr S n) :
    Real.exp (S.p n) = traceLadder S n / (traceLadder S n - 2) := by
  have h1 : S.Z n ^ 2 = traceLadder S n * oddTr S n := by
    unfold traceLadder
    rw [div_mul_cancel₀ _ hO.ne']
  rw [S.exp_p, Z_two_mul_eq S n hO.ne', h1, mul_div_mul_right _ _ hO.ne']

/-- `p = log(s/(s − 2))`. -/
theorem p_eq_log (n : ℕ) (hO : 0 < oddTr S n) :
    S.p n = Real.log (traceLadder S n / (traceLadder S n - 2)) := by
  rw [← exp_p_ladder S n hO, Real.log_exp]

/-- Cauchy–Schwarz for the trace: `Z(n)² ≤ k · Z(2n)` for `k` eigenvalues. -/
lemma Z_sq_le_card (n : ℕ) : S.Z n ^ 2 ≤ (Fintype.card ι : ℝ) * S.Z (2 * n) := by
  rw [S.Z_two_mul]
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι)) (f := fun i => S.lam i ^ n)
  rw [card_univ] at h
  exact h

/-- **With `k` eigenvalues the ladder value of the trace is at least `2k/(k − 1)`.** -/
theorem card_le (n : ℕ) (hO : 0 < oddTr S n) (hk : 2 ≤ Fintype.card ι) :
    2 * (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) ≤ traceLadder S n := by
  have hk' : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by linarith
  have hcs := Z_sq_le_card S n
  unfold traceLadder
  rw [le_div_iff₀ hO, div_mul_eq_mul_div, div_le_iff₀ hk1, oddTr_def]
  linarith

/-- **A top eigenvalue attained `k` times keeps the ladder value of the trace at or below `2k/(k − 1)`**, at
every period. -/
theorem le_of_top (n : ℕ) (hO : 0 < oddTr S n) (T : Finset ι) (hT : ∀ i ∈ T, S.lam i = S.lam S.top)
    (hk : 2 ≤ T.card) : traceLadder S n ≤ 2 * (T.card : ℝ) / ((T.card : ℝ) - 1) := by
  have hk' : (2 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (T.card : ℝ) - 1 := by linarith
  have hk0 : (0 : ℝ) ≤ (T.card : ℝ) := by linarith
  have hZ := S.Z_pos n
  have htop : (T.card : ℝ) * S.lam S.top ^ n ≤ S.Z n := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => S.lam i ^ n)
      (Finset.subset_univ T) (fun i _ _ => pow_nonneg (S.nonneg i) n)
    have h3 : ∑ i ∈ T, S.lam i ^ n = ∑ _i ∈ T, S.lam S.top ^ n :=
      Finset.sum_congr rfl (fun i hi => by rw [hT i hi])
    rw [h3, Finset.sum_const, nsmul_eq_mul] at h
    exact h
  have h2 := S.Z_two_mul_le_top n
  unfold traceLadder
  rw [div_le_iff₀ hO, div_mul_eq_mul_div, le_div_iff₀ hk1, oddTr_def]
  linarith [mul_le_mul_of_nonneg_right htop hZ.le, mul_le_mul_of_nonneg_left h2 hk0]

/-- `k` equal eigenvalues have the ladder value `2k/(k − 1)`: `4` for two, `3` for three, `8/3` for four. -/
theorem traceLadder_const (n : ℕ) (hc : ∀ i, S.lam i = S.lam S.top) (hk : 2 ≤ Fintype.card ι) :
    traceLadder S n = 2 * (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) := by
  obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card ι) S.top
  have hO : 0 < oddTr S n := oddTr_pos S n hj (by rw [hc j]; exact S.top_pos)
  refine le_antisymm ?_ (card_le S n hO hk)
  have h := le_of_top S n hO univ (fun i _ => hc i) (by rw [card_univ]; exact hk)
  rw [card_univ] at h
  exact h

/-- **Beyond the edge of the ladder the top eigenvalue holds more than half of the trace.** -/
theorem top_gt_half (n : ℕ) (hO : 0 < oddTr S n) (h4 : 4 < traceLadder S n) :
    S.Z n / 2 < S.lam S.top ^ n := by
  have hZ := S.Z_pos n
  have h2 := S.Z_two_mul_le_top n
  unfold traceLadder at h4
  rw [lt_div_iff₀ hO, oddTr_def] at h4
  have h5 : S.Z n * S.Z n < S.Z n * (2 * S.lam S.top ^ n) := by linarith
  have := lt_of_mul_lt_mul_left h5 hZ.le
  linarith

/-- **Beyond the edge of the ladder the top eigenvalue is simple.** -/
theorem top_simple (n : ℕ) (hO : 0 < oddTr S n) (h4 : 4 < traceLadder S n) {j : ι} (hj : j ≠ S.top) :
    S.lam j < S.lam S.top := by
  have hhalf := top_gt_half S n hO h4
  have hsum := top_add_le S n hj
  by_contra hle
  rw [not_lt] at hle
  have := pow_le_pow_left₀ S.top_pos.le hle n
  linarith

/-- The excited trace, relative to the vacuum, is at most `2/(s − 2)`. -/
theorem excited_le (n : ℕ) (hO : 0 < oddTr S n) : S.s n ≤ 2 / (traceLadder S n - 2) := by
  have h := S.one_add_s_le_exp n
  have h2 : (0 : ℝ) < traceLadder S n - 2 := by linarith [two_lt S n hO]
  rw [exp_p_ladder S n hO] at h
  have h3 : traceLadder S n / (traceLadder S n - 2) = 1 + 2 / (traceLadder S n - 2) := by
    rw [one_add_div h2.ne']
    congr 1
    ring
  linarith

end Trace

/-- For two eigenvalues the ladder value of the trace is the ladder value of the pair. -/
theorem traceLadder_pair (S : Spectrum (Fin 2)) (n : ℕ) :
    traceLadder S n = KerrOrbits.ladder (S.lam 0 ^ n) (S.lam 1 ^ n) := by
  unfold traceLadder oddTr KerrOrbits.ladder Spectrum.Z
  simp only [Fin.sum_univ_two, pow_mul']
  congr 1
  ring

/-- For three eigenvalues: the square of the sum over the sum of the products of pairs. -/
theorem traceLadder_three (S : Spectrum (Fin 3)) (n : ℕ) :
    traceLadder S n = (S.lam 0 ^ n + S.lam 1 ^ n + S.lam 2 ^ n) ^ 2 /
      (S.lam 0 ^ n * S.lam 1 ^ n + S.lam 0 ^ n * S.lam 2 ^ n + S.lam 1 ^ n * S.lam 2 ^ n) := by
  unfold traceLadder oddTr Spectrum.Z
  simp only [Fin.sum_univ_three, pow_mul']
  congr 1
  ring

/-- For three eigenvalues the ladder value of the trace is at least three. -/
theorem three_le (S : Spectrum (Fin 3)) (n : ℕ) (hO : 0 < oddTr S n) : 3 ≤ traceLadder S n := by
  have h := card_le S n hO (by simp)
  simp only [Fintype.card_fin] at h
  norm_num at h
  exact h

/-- Doubling the period of a pair sends the ladder value `s` to `(s − 2)²`. -/
theorem ladder_sq {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    KerrOrbits.ladder (x ^ 2) (y ^ 2) = (KerrOrbits.ladder x y - 2) ^ 2 := by
  unfold KerrOrbits.ladder
  field_simp
  ring

/-- Tripling the period of a pair sends the ladder value `s` to `s (s − 3)²`. -/
theorem ladder_cube {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    KerrOrbits.ladder (x ^ 3) (y ^ 3) = KerrOrbits.ladder x y * (KerrOrbits.ladder x y - 3) ^ 2 := by
  unfold KerrOrbits.ladder
  field_simp
  ring

/-! ## 2. Hartnoll and Yang's table as three numbers up to scale -/

/-- The smallest of the three scale factors of a point of the half-plane, in units of `e^τ/√2`. -/
def beta1 (x y : ℝ) : ℝ := x / y

/-- The middle scale factor. -/
def beta2 (x y : ℝ) : ℝ := (1 - x) / y

/-- The largest scale factor. -/
def beta3 (x y : ℝ) : ℝ := (x ^ 2 + y ^ 2 - x) / y

variable {x y : ℝ}

/-- The sum of the three scale factors is Hartnoll and Yang's function. -/
theorem beta_sum (x y : ℝ) : beta1 x y + beta2 x y + beta3 x y = LadderBridge.hyG x y := by
  unfold beta1 beta2 beta3 LadderBridge.hyG
  rw [← add_div, ← add_div]
  congr 1
  ring

/-- The sum of the products of pairs is one: the normalisation of their eq. (4). -/
theorem beta_pair (hy : y ≠ 0) :
    beta1 x y * beta2 x y + beta1 x y * beta3 x y + beta2 x y * beta3 x y = 1 := by
  unfold beta1 beta2 beta3
  field_simp
  ring

/-- **The square of Hartnoll and Yang's function is the ladder value of the trace of the three scale
factors.** -/
theorem hyG_sq (hy : y ≠ 0) :
    LadderBridge.hyG x y ^ 2 = (beta1 x y + beta2 x y + beta3 x y) ^ 2 /
      (beta1 x y * beta2 x y + beta1 x y * beta3 x y + beta2 x y * beta3 x y) := by
  rw [beta_pair hy, div_one, beta_sum]

/-- The side `x = 0` of the table: the smallest scale factor is absent. -/
theorem beta1_eq_zero_iff (hy : y ≠ 0) : beta1 x y = 0 ↔ x = 0 := by
  unfold beta1
  rw [div_eq_zero_iff, or_iff_left hy]

/-- The side `x = ½`: the two smaller scale factors are equal. -/
theorem beta1_eq_beta2_iff (hy : y ≠ 0) : beta1 x y = beta2 x y ↔ x = 1 / 2 := by
  unfold beta1 beta2
  rw [div_left_inj' hy]
  constructor <;> intro h <;> linarith

/-- The lower side `x² + y² = 1`: the two larger scale factors are equal. -/
theorem beta2_eq_beta3_iff (hy : y ≠ 0) : beta2 x y = beta3 x y ↔ x ^ 2 + y ^ 2 = 1 := by
  unfold beta2 beta3
  rw [div_left_inj' hy]
  constructor <;> intro h <;> linarith

theorem beta1_nonneg_iff (hy : 0 < y) : 0 ≤ beta1 x y ↔ 0 ≤ x := by
  unfold beta1
  rw [le_div_iff₀ hy, zero_mul]

theorem beta1_le_beta2_iff (hy : 0 < y) : beta1 x y ≤ beta2 x y ↔ x ≤ 1 / 2 := by
  unfold beta1 beta2
  rw [div_le_div_iff₀ hy hy]
  constructor
  · intro h
    have := le_of_mul_le_mul_right h hy
    linarith
  · intro h
    exact mul_le_mul_of_nonneg_right (by linarith) hy.le

theorem beta2_le_beta3_iff (hy : 0 < y) : beta2 x y ≤ beta3 x y ↔ 1 ≤ x ^ 2 + y ^ 2 := by
  unfold beta2 beta3
  rw [div_le_div_iff₀ hy hy]
  constructor
  · intro h
    have := le_of_mul_le_mul_right h hy
    linarith
  · intro h
    exact mul_le_mul_of_nonneg_right (by linarith) hy.le

/-- **Hartnoll and Yang's table is the chamber `0 ≤ β₁ ≤ β₂ ≤ β₃`** of their eq. (2). -/
theorem table_iff (hy : 0 < y) : (0 ≤ x ∧ x ≤ 1 / 2 ∧ 1 ≤ x ^ 2 + y ^ 2) ↔
    (0 ≤ beta1 x y ∧ beta1 x y ≤ beta2 x y ∧ beta2 x y ≤ beta3 x y) := by
  rw [beta1_nonneg_iff hy, beta1_le_beta2_iff hy, beta2_le_beta3_iff hy]

/-- At the corner `ρ` the three scale factors are equal. -/
theorem beta_rho : beta1 (1 / 2) (√3 / 2) = beta2 (1 / 2) (√3 / 2) ∧
    beta2 (1 / 2) (√3 / 2) = beta3 (1 / 2) (√3 / 2) := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hy : (√3 / 2 : ℝ) ≠ 0 := by positivity
  refine ⟨(beta1_eq_beta2_iff hy).mpr rfl, (beta2_eq_beta3_iff hy).mpr ?_⟩
  rw [div_pow, div_pow, h3]
  norm_num

/-- At the corner `i` the scale factors are `0, 1, 1`. -/
theorem beta_i : beta1 0 1 = 0 ∧ beta2 0 1 = 1 ∧ beta3 0 1 = 1 := by
  unfold beta1 beta2 beta3
  norm_num

/-- On the imaginary axis the scale factors are `0, 1/y, y`: the pair of `LadderBridge`. -/
theorem beta_axis (hy : y ≠ 0) : beta1 0 y = 0 ∧ beta2 0 y = 1 / y ∧ beta3 0 y = y := by
  unfold beta1 beta2 beta3
  refine ⟨by simp, by simp, ?_⟩
  rw [div_eq_iff hy]
  ring

/-- The ratio of the two largest scale factors. -/
theorem beta3_div_beta2 (hy : y ≠ 0) : beta3 x y / beta2 x y = (x ^ 2 + y ^ 2 - x) / (1 - x) := by
  unfold beta3 beta2
  exact div_div_div_cancel_right₀ hy _ _

/-- **The ratio of the two largest is constant on a geodesic ending at the boundary point `1`**: it is `c`
exactly on the circle centred at `((1 − c)/2, 0)` of radius `(1 + c)/2`. -/
theorem gap_level_iff (hy : y ≠ 0) (c : ℝ) :
    beta3 x y = c * beta2 x y ↔ (x - (1 - c) / 2) ^ 2 + y ^ 2 = ((1 + c) / 2) ^ 2 := by
  unfold beta3 beta2
  rw [← mul_div_assoc, div_left_inj' hy]
  constructor <;> intro h <;> linear_combination h

/-- The share of the second among the two largest: the real part of `1/(1 − z)`. -/
theorem share_eq (hy : y ≠ 0) :
    beta2 x y / (beta2 x y + beta3 x y) = (1 - x) / ((1 - x) ^ 2 + y ^ 2) := by
  unfold beta2 beta3
  rw [← add_div, div_div_div_cancel_right₀ hy]
  congr 1
  ring

/-! ## 3. The join: three numbers as a point of the table -/

/-- The first coordinate of the point of three numbers. -/
def pointX (a b : ℝ) : ℝ := a / (a + b)

/-- The second coordinate of the point of three numbers. -/
def pointY (a b c : ℝ) : ℝ := √(a * b + a * c + b * c) / (a + b)

variable {a b c : ℝ}

theorem pointY_pos (hab : 0 < a + b) (hP : 0 < a * b + a * c + b * c) : 0 < pointY a b c :=
  div_pos (Real.sqrt_pos.mpr hP) hab

/-- The point of three numbers has those numbers as its scale factors, up to the scale `√P`. -/
theorem beta_point (hab : 0 < a + b) (hP : 0 < a * b + a * c + b * c) :
    beta1 (pointX a b) (pointY a b c) = a / √(a * b + a * c + b * c) ∧
    beta2 (pointX a b) (pointY a b c) = b / √(a * b + a * c + b * c) ∧
    beta3 (pointX a b) (pointY a b c) = c / √(a * b + a * c + b * c) := by
  have hr2 : √(a * b + a * c + b * c) ^ 2 = a * b + a * c + b * c := Real.sq_sqrt hP.le
  have hab' := hab.ne'
  refine ⟨?_, ?_, ?_⟩
  · unfold beta1 pointX pointY
    exact div_div_div_cancel_right₀ hab' _ _
  · have h1 : 1 - a / (a + b) = b / (a + b) := by
      rw [eq_div_iff hab', sub_mul, div_mul_cancel₀ _ hab']
      ring
    unfold beta2 pointX pointY
    rw [h1]
    exact div_div_div_cancel_right₀ hab' _ _
  · have hnum : (a / (a + b)) ^ 2 + (√(a * b + a * c + b * c) / (a + b)) ^ 2 - a / (a + b) = c / (a + b) := by
      rw [div_pow, div_pow, hr2]
      field_simp
      ring
    unfold beta3 pointX pointY
    rw [hnum]
    exact div_div_div_cancel_right₀ hab' _ _

/-- At the point of three numbers the square of Hartnoll and Yang's function is their ladder value. -/
theorem hyG_point_sq (hab : 0 < a + b) (hP : 0 < a * b + a * c + b * c) :
    LadderBridge.hyG (pointX a b) (pointY a b c) ^ 2 = (a + b + c) ^ 2 / (a * b + a * c + b * c) := by
  obtain ⟨h1, h2, h3⟩ := beta_point hab hP
  rw [← beta_sum, h1, h2, h3, ← add_div, ← add_div, div_pow, Real.sq_sqrt hP.le]

/-- **For three eigenvalues the ladder value of the trace is the square of Hartnoll and Yang's function at the
point of the three eigenvalues to the power of the period.** -/
theorem traceLadder_eq_hyG (S : Spectrum (Fin 3)) (n : ℕ)
    (hab : 0 < S.lam 0 ^ n + S.lam 1 ^ n)
    (hP : 0 < S.lam 0 ^ n * S.lam 1 ^ n + S.lam 0 ^ n * S.lam 2 ^ n + S.lam 1 ^ n * S.lam 2 ^ n) :
    traceLadder S n = LadderBridge.hyG (pointX (S.lam 0 ^ n) (S.lam 1 ^ n))
      (pointY (S.lam 0 ^ n) (S.lam 1 ^ n) (S.lam 2 ^ n)) ^ 2 := by
  rw [traceLadder_three, hyG_point_sq hab hP]

end YangMills.TraceLadder

#print axioms YangMills.TraceLadder.exp_p_ladder
#print axioms YangMills.TraceLadder.card_le
#print axioms YangMills.TraceLadder.le_of_top
#print axioms YangMills.TraceLadder.traceLadder_const
#print axioms YangMills.TraceLadder.top_simple
#print axioms YangMills.TraceLadder.traceLadder_pair
#print axioms YangMills.TraceLadder.ladder_cube
#print axioms YangMills.TraceLadder.hyG_sq
#print axioms YangMills.TraceLadder.table_iff
#print axioms YangMills.TraceLadder.gap_level_iff
#print axioms YangMills.TraceLadder.traceLadder_eq_hyG
