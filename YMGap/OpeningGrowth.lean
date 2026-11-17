import Mathlib
import YMGap.OpeningTraceWilson

/-!
# Input (a) of the time-defect route, the shape: reductions and a model class (2026-11-17)

## Where this comes from

`YMGap/OpeningTrace.lean` and `YMGap/OpeningTraceWilson.lean` reduce a volume-uniform ratio of the time transfer
spectra to two inputs on the time defect `D(N, n) = 2 log Z(N; n) − log Z(2N; n)`: (b) its size at one box
(`TimeDefectSmall`, worked on elsewhere) and (a) its shape, `DiagonalGrowth D c N₀ n₀`: at the boxes
`(2M, n)`, `M = 2ᵏN₀`, `n = 2ᵏn₀`, doubling the spatial side multiplies the time defect by at most `c`. This file
is about (a) only.

## What is here

Part 1, algebra (`F` any log-partition function, `D = timeDefect F`, `S = spaceDefect F s` with `s` copies):

* `mixed_time_space`: `D(N; 2n) − s·D(N; n) = S(2N; n) − 2·S(N; n)`.
* **`diagonalGrowth_iff_space`**: (a) holds iff `S(4M; n) − 2 S(2M; n) ≤ (c − s)·D(2M; n)` on the same boxes;
  **`diagonalGrowth_extensive_iff`**: at the extensive value `c = s`, (a) is "doubling the time period at most doubles
  the space defect". On their kernel: **`wilsonDiagonalGrowth_iff_space`** (`s = 8`, all three spatial directions at
  once), with `wilsonD_eq_timeDefect`.
* `timeDefect_add` (the time defect of independent systems adds), `timeDefect_add_linear` (a vacuum energy drops out).

Part 2, the hypothesis the recursion actually uses:

* **`DiagonalSquare D K N₀ n₀`**: on the diagonal boxes themselves, once `K·D(M, n) < 1`,
  `D(2M, 2n) ≤ K·D(M, n)²` (the whole box doubled, time and space together).
* **`diagonalSquare_of_growth`**: (a) with `c ≥ 1`, and the proved time concentration, give `DiagonalSquare` with
  `K = 4c`. So `DiagonalSquare` is implied by (a); the converse is not claimed.
* **`square_iterate`**, **`gap_of_square`**: `DiagonalSquare K` (`K ≥ 4`) and `K·D(N₀, n₀) ≤ ρ < 1` give
  `K·D(2ᵏN₀, 2ᵏn₀) ≤ ρ^{2ᵏ}` and the ratio bound `r(2ᵏn₀) ≤ exp(log ρ / N₀)`, exactly as `diag_iterate`,
  `gap_of_timeDefect`. On their kernel: `WilsonDiagonalSquare`, `wilsonDiagonalSquare_of_growth`,
  **`wilson_gap_of_square`** (the statement of `OpeningTraceWilson.wilson_gap` with (a) and (b) replaced by
  `WilsonDiagonalSquare a β K` and `K·defect ≤ ρ`). The boxes used are `(M, n)`, `(2M, n)`, `(2M, 2n)`, `(4M, 2n)`;
  (a) uses `(4M, n)` instead of `(M, n)`.

Part 3, a model class where (a) holds at every box with the extensive constant:

* **`ImageSum D d κ`**: `D(N, n) = n^d Σ_{x ∈ ℤ^d} κ_N(n x)` with `κ_N ≥ 0` summable, independent of `n`.
  **`growth_of_imageSum`**: then `D(N, 2n) ≤ 2^d D(N, n)` for every `N` and every `n > 0` (the period lattice
  `2nℤ^d` is a sublattice of `nℤ^d`); `diagonalGrowth_of_imageSum`.
* **`fock_timeDefect`**: for independent bosonic modes of energies `ω_p > 0`,
  `D(N) = Σ_p log((1 + e^{−Nω_p})/(1 − e^{−Nω_p}))` (`= Σ_p log coth(Nω_p/2)`), each term `≥ 0`.
* **`charSum`**, **`torus_sum_cosSeries`** (Poisson summation on the torus of side `n`, proved): a cosine series with
  summable coefficients, summed over the momenta `j/n`, is `n^d` times the sum of its coefficients over `nℤ^d`.
  **`imageSum_of_modes`** and **`fock_growth`**: independent bosonic modes on the torus of side `n` with energies
  `E(j/n)`, such that every mode function `θ ↦ log coth(N E(θ)/2)` is a cosine series with nonnegative summable
  coefficients, satisfy `D(N, 2n) ≤ 2^d D(N, n)` at every box.

## The model class, and what is not proved about it

For the free lattice scalar (`cosh E = 1 + (m² + Σᵢ 4 sin²(θᵢ/2))/2`, the transfer matrix of the Gaussian chain) the
hypothesis of `fock_growth` (nonnegative Fourier coefficients of `log coth(N E/2)`) follows from a standard argument
that is **not formalised here**: `log coth(y/2) = 2 Σ_{k odd} e^{−ky}/k`; `Σᵢ 4 sin²(θᵢ/2)` is conditionally negative
definite; `s ↦ 2 arcsinh(√s/2)` is a Bernstein function (its derivative `1/√(s(4+s))` is completely monotone); so `E`
is conditionally negative definite and every `e^{−tE}` is positive definite (Schoenberg). The receipt confirms it
numerically (below). In the position picture `κ_N(x)` is a sum over random-walk loops that wind an odd number of
times in time and end at displacement `x`, with positive weights; that is why the class is bosonic and free. It does
not contain the Wilson theory, and nothing here says the Wilson time defect is of this form. A model with fermionic
signs is outside it: the two-dimensional Ising time defect has no nonnegative image kernel, since otherwise
`growth_of_imageSum` would give `D(N, 2w) ≤ 2 D(N, w)` at every box, against the ratio `188` of
`scratch_opening_trace/_out_transverse_growth.txt` (a deduction from that receipt, not a separate computation).

## Numerical receipt

`scratch_opening_growth/opening_growth_2026_11_17.py`, output `_out_opening_growth.txt` (finite sizes; no statement
about larger `k` follows). Route values: `4·max(1,c)·D(N₀,n₀)` for (a) with the time concentration, and
`max(4,K)·D(N₀,n₀)` for `DiagonalSquare`, with `c`, `K` the largest ratios over the computed `k`; each route needs
its value `< 1`.

* Two-dimensional Ising, exact (Kaufman's formula, checked against the transfer matrix to `1.5·10⁻¹⁶`), 1600 digits,
  seven couplings × ten diagonals, `k ≤ 5` (`k ≤ 4` for `n₀ = 4`): the (a)-route value is below one at 16 of the 70,
  the `DiagonalSquare` value at 33, never the first without the second. Example `β = 0.40`, `(N₀, n₀) = (4, 2)`:
  (a) needs `c = 5.67`, value `4.91`; `DiagonalSquare` needs `K = 3.57`, value `0.866`. The growth constant (a) needs
  is set by the smallest boxes and by the aspect ratio of the diagonal (`β = 0.40`, `n₀ = 2`: `c = 2.1, 5.7, 37` for
  `N₀ = 2, 4, 8`), and falls to the extensive value along the diagonal (`β = 0.30`, `(2, 2)`:
  `g_k = 2.03, 1.46, 1.42, 1.77, 1.98, 2.00`); the square ratios fall too (`1.19, 0.70, …, 0.27`). At `β = 0.44` (critical)
  the defect is flat along the diagonal (`≈ 0.3`) and both routes fail, as they must at a scale-invariant point:
  `D(2M, 2n) = D(M, n) > 0` contradicts `D(2M, 2n) ≤ K D(M, n)²` with `K D(M, n) < 1`.
* Free lattice scalar, `m = 0.25 … 2`: the largest `D(N, 2n)/D(N, n)` over `N ≤ 128, n ≤ 64` (`d = 1`) and
  `N ≤ 64, n ≤ 16` (`d = 3`) is at most `2.000000` and `8.000000` (six decimals), never above `2^d`; the Fourier coefficients of
  `log coth(N E/2)` are nonnegative to rounding (`min/max ≥ −4·10⁻¹⁶`).
* Exact `ℤ₂` gauge tori (`scratch_small_torus`, two spatial directions): only the first step `(1, 2×2) → (2, 4×4)` is
  computable there; at it both routes give the same value (`0.080, 0.33, 0.75` at `β = 0.05, 0.10, 0.15`, above one
  from `β = 0.20`). Nothing about later steps.

## What is open

(a) itself on their theory, and `WilsonDiagonalSquare` (weaker, and what the recursion uses), at any `β` beyond what
(b)-type strong-coupling bounds give. Neither is proved here. Two observations on why the obvious tools do not reach
it. Reflection positivity (spatial or temporal) gives Cauchy–Schwarz/chessboard inequalities `Z(2N) ≤ Z(N)²`,
`Z(M; 2n) ≤ Z(M; n)^8`: lower bounds on defects (`D ≥ 0`, `S ≥ 0`) and, in time, the concentration
`D(2N) ≤ 4D(N)²`. (a) and `DiagonalSquare` ask for an **upper** bound on the defect of the larger box, i.e. a lower
bound on a glued partition function; reflection positivity gives the other direction. The symmetry exchanging time
with a spatial direction (their torus at `N = n`, `periodZ_side`) exchanges the time defect with a one-direction
spatial defect at a box with unequal spatial periods, not with the three-direction space defect of Part 1, and no box
of (a) is cubic together with its partners; so no closed recursion on the diagonal from positivity and that symmetry
was found. Positivity and symmetry alone cannot give (a) with one `c` for every diagonal: the two-dimensional Ising
model has both, and at `(N₀, n₀) = (16, 2)`, `β = 0.3` (a) needs `c ≥ 188` (the receipt of `OpeningTrace`).

## What this is not

Not a proof of (a) for the Wilson theory in any regime, and not a step on `wordLossContraction`. The model class of
Part 3 is free and bosonic; it shows the shape of (a) is right for such theories (extensive constant, every box), not
that their theory has it. `DiagonalSquare` does not replace (b): its size condition `K·D(N₀, n₀) ≤ ρ` is (b) with
`K` for `4c`, and at a scale-invariant point it fails. No `sorry`; the open statements are the hypotheses named here.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.OpeningGrowth

open Filter
open YangMills.OpeningTrace
open scoped Topology Real

/-! ### Part 1: the time defect and the space defect of one log-partition function -/

section Algebra

variable (F : ℕ → ℕ → ℝ)

/-- The time defect of a log-partition function `F N n` (time period `N`, spatial side `n`). -/
def timeDefect (N n : ℕ) : ℝ := 2 * F N n - F (2 * N) n

/-- The space defect: `s` copies of the box against the box with every spatial side doubled (`s = 2^d` in `d`
spatial directions; `8` for their lattice). -/
def spaceDefect (s : ℝ) (M n : ℕ) : ℝ := s * F M n - F M (2 * n)

/-- **The mixed second difference, time against all spatial directions.** How the time defect grows when the space
is doubled, measured against `s` copies, equals how the space defect grows when the time is doubled, measured
against two copies. -/
lemma mixed_time_space (s : ℝ) (N n : ℕ) :
    timeDefect F N (2 * n) - s * timeDefect F N n =
      spaceDefect F s (2 * N) n - 2 * spaceDefect F s N n := by
  unfold timeDefect spaceDefect; ring

/-- **Input (a) is a statement about the space defect.** For every `c` and `s`, `DiagonalGrowth` of the time defect
is the inequality `S(4M; n) − 2 S(2M; n) ≤ (c − s) · D(2M; n)` on the same boxes (`M = 2ᵏN₀`, `n = 2ᵏn₀`, `S` the
space defect with `s` copies). At the extensive value `c = s` it reads: doubling the time period at most doubles the
space defect. -/
theorem diagonalGrowth_iff_space (c s : ℝ) (N₀ n₀ : ℕ) :
    DiagonalGrowth (timeDefect F) c N₀ n₀ ↔
      ∀ k : ℕ, spaceDefect F s (2 * (2 * (2 ^ k * N₀))) (2 ^ k * n₀) -
          2 * spaceDefect F s (2 * (2 ^ k * N₀)) (2 ^ k * n₀) ≤
        (c - s) * timeDefect F (2 * (2 ^ k * N₀)) (2 ^ k * n₀) := by
  constructor
  · intro h k
    have e := mixed_time_space F s (2 * (2 ^ k * N₀)) (2 ^ k * n₀)
    have := h k
    nlinarith
  · intro h k
    have e := mixed_time_space F s (2 * (2 ^ k * N₀)) (2 ^ k * n₀)
    have := h k
    nlinarith

/-- At the extensive value `c = s`. -/
theorem diagonalGrowth_extensive_iff (s : ℝ) (N₀ n₀ : ℕ) :
    DiagonalGrowth (timeDefect F) s N₀ n₀ ↔
      ∀ k : ℕ, spaceDefect F s (2 * (2 * (2 ^ k * N₀))) (2 ^ k * n₀) ≤
        2 * spaceDefect F s (2 * (2 ^ k * N₀)) (2 ^ k * n₀) := by
  rw [diagonalGrowth_iff_space F s s]
  refine forall_congr' fun k => ?_
  constructor <;> intro h <;> nlinarith

/-- The time defect is additive: the time defect of a product of independent systems is the sum. -/
lemma timeDefect_add (F₁ F₂ : ℕ → ℕ → ℝ) (N n : ℕ) :
    timeDefect (F₁ + F₂) N n = timeDefect F₁ N n + timeDefect F₂ N n := by
  simp only [timeDefect, Pi.add_apply]; ring

/-- A vacuum energy (a term linear in the time period, any function of the side) drops out of the time defect. -/
lemma timeDefect_add_linear (e : ℕ → ℝ) (N n : ℕ) :
    timeDefect (fun N n => F N n - N * e n) N n = timeDefect F N n := by
  simp only [timeDefect]; push_cast; ring

end Algebra

/-! ### Part 2: the hypothesis the diagonal recursion uses -/

section Square

variable {D : ℕ → ℕ → ℝ}

variable (D) in
/-- **The defect squares when the whole box is doubled, along one diagonal.** At the boxes `(2ᵏN₀, 2ᵏn₀)`: once
`K · D < 1`, doubling the time period and the spatial side together gives `D' ≤ K · D²`. -/
def DiagonalSquare (K : ℝ) (N₀ n₀ : ℕ) : Prop :=
  ∀ k : ℕ, K * D (2 ^ k * N₀) (2 ^ k * n₀) < 1 →
    D (2 * (2 ^ k * N₀)) (2 * (2 ^ k * n₀)) ≤ K * D (2 ^ k * N₀) (2 ^ k * n₀) ^ 2

/-- **Input (a) and the proved time concentration give `DiagonalSquare` with `K = 4c`.** -/
theorem diagonalSquare_of_growth (h : TimeConcentrates D) {c : ℝ} (hc : 1 ≤ c) {N₀ n₀ : ℕ} (hN₀ : 0 < N₀)
    (hg : DiagonalGrowth D c N₀ n₀) : DiagonalSquare D (4 * c) N₀ n₀ := by
  intro k hk
  set M := 2 ^ k * N₀ with hM
  set n := 2 ^ k * n₀ with hn
  have hM0 : 0 < M := by positivity
  have hD0 : 0 ≤ D M n := h.nonneg M n hM0
  have hsmall : D M n < 1 / 4 := by
    have : 4 * D M n ≤ 4 * c * D M n := by nlinarith
    linarith
  have ht := h.double M n hM0 hsmall
  have hgk := hg k
  have hc0 : 0 ≤ c := by linarith
  have := mul_le_mul_of_nonneg_left ht hc0
  nlinarith

/-- **The diagonal recursion from `DiagonalSquare` alone.** With `D ≥ 0` on the diagonal, `0 < K`, `0 ≤ ρ < 1` and
`K · D(N₀, n₀) ≤ ρ`: `K · D(2ᵏN₀, 2ᵏn₀) ≤ ρ^{2ᵏ}` for every `k`. -/
theorem square_iterate {K ρ : ℝ} (hK : 0 < K) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) {N₀ n₀ : ℕ}
    (hD0 : ∀ k : ℕ, 0 ≤ D (2 ^ k * N₀) (2 ^ k * n₀)) (hsq : DiagonalSquare D K N₀ n₀)
    (hs : K * D N₀ n₀ ≤ ρ) : ∀ k : ℕ, K * D (2 ^ k * N₀) (2 ^ k * n₀) ≤ ρ ^ (2 ^ k) := by
  intro k
  induction k with
  | zero => simpa using hs
  | succ k ih =>
    have hlt : ρ ^ (2 ^ k) < 1 := pow_lt_one₀ hρ0 hρ (by positivity)
    have h1 := hsq k (lt_of_le_of_lt ih hlt)
    rw [two_pow_succ_mul, two_pow_succ_mul]
    set u := D (2 ^ k * N₀) (2 ^ k * n₀) with hu
    have hu0 : 0 ≤ K * u := mul_nonneg hK.le (hD0 k)
    have hsq' : (K * u) ^ 2 ≤ (ρ ^ (2 ^ k)) ^ 2 := pow_le_pow_left₀ hu0 ih 2
    have hpow : (ρ ^ (2 ^ k)) ^ 2 = ρ ^ (2 ^ (k + 1)) := by rw [← pow_mul, pow_succ]
    have : K * D (2 * (2 ^ k * N₀)) (2 * (2 ^ k * n₀)) ≤ (K * u) ^ 2 := by
      have := mul_le_mul_of_nonneg_left h1 hK.le
      nlinarith
    linarith

/-- **The gap along the doublings from `DiagonalSquare`.** As `OpeningTrace.gap_of_timeDefect`, with `K ≥ 4` in
place of `4c` and `DiagonalSquare` in place of `DiagonalGrowth` (no time concentration is asked separately). -/
theorem gap_of_square {K ρ : ℝ} (hK : 4 ≤ K) (hρ0 : 0 < ρ) (hρ : ρ < 1) {N₀ n₀ : ℕ} (hN₀ : 0 < N₀)
    (hD0 : ∀ N n, 0 < N → 0 ≤ D N n) (hsq : DiagonalSquare D K N₀ n₀) (hs : K * D N₀ n₀ ≤ ρ)
    (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n) (hr : ∀ N n, 0 < N → D N n ≤ 1 / 4 → r n ^ N ≤ 2 * D N n)
    (k : ℕ) : r (2 ^ k * n₀) ≤ Real.exp (Real.log ρ / N₀) := by
  have hit := square_iterate (by linarith) hρ0.le hρ (fun k => hD0 _ _ (by positivity)) hsq hs k
  set M := 2 ^ k * N₀ with hM
  have hM0 : 0 < M := by positivity
  have hD := hD0 M (2 ^ k * n₀) hM0
  have hlt : ρ ^ (2 ^ k) < 1 := pow_lt_one₀ hρ0.le hρ (by positivity)
  have h4 : D M (2 ^ k * n₀) ≤ 1 / 4 := by
    have : 4 * D M (2 ^ k * n₀) ≤ K * D M (2 ^ k * n₀) := by nlinarith
    linarith
  have h1 : r (2 ^ k * n₀) ^ M ≤ ρ ^ (2 ^ k) := by
    have := hr M _ hM0 h4
    have : 2 * D M (2 ^ k * n₀) ≤ K * D M (2 ^ k * n₀) := by nlinarith
    linarith
  have hexp : Real.exp (Real.log ρ / N₀) ^ M = ρ ^ (2 ^ k) := by
    rw [← Real.exp_nat_mul]
    have hN' : (N₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₀.ne'
    have e : (M : ℝ) * (Real.log ρ / N₀) = ((2 ^ k : ℕ) : ℝ) * Real.log ρ := by
      rw [hM]; push_cast; field_simp
    rw [e, Real.exp_nat_mul, Real.exp_log hρ0]
  rw [← hexp] at h1
  exact (pow_le_pow_iff_left₀ (hr0 _) (Real.exp_pos _).le hM0.ne').mp h1

end Square

/-! ### Part 3: a model class where input (a) holds at every box: image sums of a nonnegative kernel -/

section Image

variable {d : ℕ}

/-- **The image-sum form.** The time defect at side `n` is `n^d` times the sum of a nonnegative kernel `κ N`
(independent of the side) over the period lattice `n ℤ^d`. For a free field (independent modes, Part 3b) this is the
Poisson summation of the mode sum, and `κ N ≥ 0` is positive definiteness of the mode function; see the module
docstring for what is and is not proved about that. -/
structure ImageSum (D : ℕ → ℕ → ℝ) (d : ℕ) (κ : ℕ → (Fin d → ℤ) → ℝ) : Prop where
  nonneg : ∀ N x, 0 ≤ κ N x
  summable : ∀ (N n : ℕ), 0 < n → Summable (fun x => κ N ((n : ℤ) • x))
  eq : ∀ (N n : ℕ), 0 < n → D N n = (n : ℝ) ^ d * ∑' x, κ N ((n : ℤ) • x)

/-- **Under the image-sum form, doubling the side multiplies the time defect by at most `2^d`, at every box.**
The period lattice `2n ℤ^d` is a sublattice of `n ℤ^d`, and the kernel is nonnegative. -/
theorem growth_of_imageSum {D : ℕ → ℕ → ℝ} {κ : ℕ → (Fin d → ℤ) → ℝ} (h : ImageSum D d κ) (N : ℕ) {n : ℕ}
    (hn : 0 < n) : D N (2 * n) ≤ 2 ^ d * D N n := by
  rw [h.eq N (2 * n) (by omega), h.eq N n hn]
  have hsub : (fun x : Fin d → ℤ => κ N (((2 * n : ℕ) : ℤ) • x)) =
      (fun x => κ N ((n : ℤ) • x)) ∘ (fun x : Fin d → ℤ => (2 : ℤ) • x) := by
    funext x; simp only [Function.comp]; push_cast; congr 1; ring
  have hinj : Function.Injective (fun x : Fin d → ℤ => (2 : ℤ) • x) :=
    smul_right_injective _ (by norm_num)
  have hle : ∑' x, κ N (((2 * n : ℕ) : ℤ) • x) ≤ ∑' x, κ N ((n : ℤ) • x) := by
    rw [hsub]
    exact tsum_comp_le_tsum_of_inj (h.summable N n hn) (fun x => h.nonneg _ _) hinj
  have hpow : ((2 * n : ℕ) : ℝ) ^ d = 2 ^ d * (n : ℝ) ^ d := by push_cast; rw [mul_pow]
  rw [hpow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity)) (by positivity)

/-- Hence `DiagonalGrowth` with `c = 2^d` on every diagonal with `n₀ > 0`. -/
theorem diagonalGrowth_of_imageSum {D : ℕ → ℕ → ℝ} {κ : ℕ → (Fin d → ℤ) → ℝ} (h : ImageSum D d κ)
    (N₀ : ℕ) {n₀ : ℕ} (hn₀ : 0 < n₀) : DiagonalGrowth D (2 ^ d) N₀ n₀ :=
  fun k => growth_of_imageSum h _ (by positivity)

/-! #### Part 3b: the time defect of independent bosonic modes -/

/-- The log-partition function of independent bosonic modes of energies `ω p` (ground energy `E₀`), time period `N`:
`log Z(N) = −N E₀ − Σ_p log(1 − e^{−N ω_p})`. -/
def fockLogZ {ι : Type*} (T : Finset ι) (E₀ : ℝ) (ω : ι → ℝ) (N : ℕ) : ℝ :=
  -(N * E₀) - ∑ p ∈ T, Real.log (1 - Real.exp (-(N * ω p)))

/-- **The time defect of independent modes is a sum over modes of `log coth(N ω / 2)`**, written as
`log((1 + e^{−Nω}) / (1 − e^{−Nω}))`. Each term is positive. -/
theorem fock_timeDefect {ι : Type*} (T : Finset ι) (E₀ : ℝ) (ω : ι → ℝ) (hω : ∀ p ∈ T, 0 < ω p) {N : ℕ}
    (hN : 0 < N) :
    2 * fockLogZ T E₀ ω N - fockLogZ T E₀ ω (2 * N) =
      ∑ p ∈ T, Real.log ((1 + Real.exp (-(N * ω p))) / (1 - Real.exp (-(N * ω p)))) := by
  unfold fockLogZ
  have key : ∀ p ∈ T, -(2 * Real.log (1 - Real.exp (-(N * ω p)))) +
      Real.log (1 - Real.exp (-(((2 * N : ℕ) : ℝ) * ω p))) =
      Real.log ((1 + Real.exp (-(N * ω p))) / (1 - Real.exp (-(N * ω p)))) := by
    intro p hp
    set q := Real.exp (-(N * ω p)) with hq
    have hq0 : 0 < q := Real.exp_pos _
    have hNω : 0 < (N : ℝ) * ω p := mul_pos (by exact_mod_cast hN) (hω p hp)
    have hq1 : q < 1 := by rw [hq]; exact Real.exp_lt_one_iff.mpr (by linarith)
    have hq2 : Real.exp (-(((2 * N : ℕ) : ℝ) * ω p)) = q ^ 2 := by
      rw [hq, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hq2]
    have h1 : 0 < 1 - q := by linarith
    have h2 : 0 < 1 + q := by linarith
    have e : 1 - q ^ 2 = (1 + q) * (1 - q) := by ring
    rw [e, Real.log_mul h2.ne' h1.ne', Real.log_div h2.ne' h1.ne']
    ring
  rw [← Finset.sum_congr rfl key, Finset.sum_add_distrib]
  push_cast
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

/-- Each mode's term is nonnegative, so the time defect of independent modes is nonnegative. -/
lemma fock_term_nonneg (x : ℝ) (hx : 0 < x) :
    0 ≤ Real.log ((1 + Real.exp (-x)) / (1 - Real.exp (-x))) := by
  have hq0 : 0 < Real.exp (-x) := Real.exp_pos _
  have hq1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  apply Real.log_nonneg
  rw [le_div_iff₀ (by linarith)]
  linarith

/-! #### Part 3c: Poisson summation on the torus of side `n` -/

open Complex in
/-- The character sum of `ℤ/n` in one direction: `Σ_{j<n} e^{2πi x j / n} = n` if `n ∣ x`, else `0`. -/
lemma charSum_one {n : ℕ} (hn : 0 < n) (x : ℤ) :
    ∑ j : Fin n, Complex.exp (2 * π * I * ((x : ℂ) * ((j : ℕ) : ℂ) / n)) =
      if (n : ℤ) ∣ x then (n : ℂ) else 0 := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  set w := Complex.exp (2 * π * I * ((x : ℂ) / n)) with hw
  have hpow : ∀ j : ℕ, Complex.exp (2 * π * I * ((x : ℂ) * (j : ℂ) / n)) = w ^ j := by
    intro j; rw [hw, ← Complex.exp_nat_mul]; congr 1; ring
  rw [Fin.sum_univ_eq_sum_range (fun j => Complex.exp (2 * π * I * ((x : ℂ) * (j : ℂ) / n))) n]
  simp_rw [hpow]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    have hw1 : w = 1 := by
      rw [hw]
      have e : 2 * π * I * ((((n : ℤ) * k : ℤ) : ℂ) / n) = (k : ℂ) * (2 * π * I) := by
        push_cast; field_simp
      rw [e]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [hw1]
  · have hw1 : w ≠ 1 := by
      intro h1
      rw [hw, Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      apply h
      refine ⟨k, ?_⟩
      have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      have e : (x : ℂ) = n * k := by
        have h3 : (x : ℂ) / n = k := by
          apply mul_left_cancel₀ h2
          linear_combination hk
        rw [div_eq_iff hn'] at h3
        linear_combination h3
      exact_mod_cast e
    have hwn : w ^ n = 1 := by
      rw [hw, ← Complex.exp_nat_mul]
      rw [show (n : ℂ) * (2 * π * I * ((x : ℂ) / n)) = (x : ℂ) * (2 * π * I) by field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I x
    rw [geom_sum_eq hw1, hwn, sub_self, zero_div]

/-- The character sum of `(ℤ/n)^d`: `Σ_j cos(2π x·j / n) = n^d` if `n` divides every `x i`, else `0`. -/
lemma charSum {d n : ℕ} (hn : 0 < n) (x : Fin d → ℤ) :
    ∑ j : Fin d → Fin n, Real.cos (2 * π * ∑ i, (x i : ℝ) * ((j i : ℕ) : ℝ) / n) =
      if ∀ i, (n : ℤ) ∣ x i then (n : ℝ) ^ d else 0 := by
  have hC : ∀ j : Fin d → Fin n, Real.cos (2 * π * ∑ i, (x i : ℝ) * ((j i : ℕ) : ℝ) / n) =
      (∏ i, Complex.exp (2 * π * Complex.I * ((x i : ℂ) * ((j i : ℕ) : ℂ) / n))).re := by
    intro j
    rw [← Complex.exp_sum, ← Complex.exp_ofReal_mul_I_re]
    congr 2
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [hC]
  rw [← Complex.re_sum, ← Fintype.prod_sum (fun i (j : Fin n) =>
    Complex.exp (2 * π * Complex.I * ((x i : ℂ) * ((j : ℕ) : ℂ) / n)))]
  simp_rw [charSum_one hn]
  rw [Finset.prod_ite_zero]
  simp only [Finset.mem_univ, forall_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  split_ifs
  · rw [show ((n : ℂ)) ^ d = (((n : ℝ) ^ d : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  · simp

/-- A mode function given by a cosine series with coefficients `κ` (`θ` in units of `2π`). -/
def cosSeries {d : ℕ} (κ : (Fin d → ℤ) → ℝ) (θ : Fin d → ℝ) : ℝ :=
  ∑' x, κ x * Real.cos (2 * π * ∑ i, (x i : ℝ) * θ i)

/-- **Poisson summation on the torus.** The sum of a cosine series with summable coefficients over the momenta
`j / n` of the torus of side `n` is `n^d` times the sum of the coefficients over the period lattice `n ℤ^d`. -/
theorem torus_sum_cosSeries {d n : ℕ} (hn : 0 < n) (κ : (Fin d → ℤ) → ℝ) (hκ : Summable κ) :
    ∑ j : Fin d → Fin n, cosSeries κ (fun i => ((j i : ℕ) : ℝ) / n) =
      (n : ℝ) ^ d * ∑' y, κ ((n : ℤ) • y) := by
  unfold cosSeries
  have hsum : ∀ j : Fin d → Fin n, Summable (fun x : Fin d → ℤ =>
      κ x * Real.cos (2 * π * ∑ i, (x i : ℝ) * (((j i : ℕ) : ℝ) / n))) := by
    intro j
    refine Summable.of_norm_bounded hκ.norm fun x => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using Real.abs_cos_le_one _)
  rw [← Summable.tsum_finsetSum (fun j _ => hsum j)]
  have e : ∀ x : Fin d → ℤ, ∑ j : Fin d → Fin n,
      κ x * Real.cos (2 * π * ∑ i, (x i : ℝ) * (((j i : ℕ) : ℝ) / n)) =
      if ∀ i, (n : ℤ) ∣ x i then (n : ℝ) ^ d * κ x else 0 := by
    intro x
    rw [← Finset.mul_sum]
    have := charSum (d := d) hn x
    simp_rw [mul_div_assoc] at this
    rw [this]
    split_ifs <;> ring
  simp_rw [e]
  rw [tsum_mul_left.symm.trans (by rfl)]
  have hinj : Function.Injective (fun y : Fin d → ℤ => (n : ℤ) • y) :=
    smul_right_injective _ (by exact_mod_cast hn.ne')
  have hsupp : Function.support (fun x : Fin d → ℤ => if ∀ i, (n : ℤ) ∣ x i then (n : ℝ) ^ d * κ x else 0) ⊆
      Set.range (fun y : Fin d → ℤ => (n : ℤ) • y) := by
    intro x hx
    have hx' : ∀ i, (n : ℤ) ∣ x i := by
      by_contra hc
      exact hx (by simp only [if_neg hc])
    choose y hy using hx'
    exact ⟨y, funext fun i => by simp [hy i]⟩
  rw [← hinj.tsum_eq hsupp]
  have : ∀ y : Fin d → ℤ, (∀ i, (n : ℤ) ∣ ((n : ℤ) • y) i) := fun y i => ⟨y i, by simp⟩
  simp_rw [if_pos (this _)]

/-- **Independent modes with a nonnegative cosine series satisfy input (a) at every box.** Let the time defect at
side `n` be the sum over the momenta `j / n` of a mode function `g N` (`fock_timeDefect`: for independent bosonic
modes of energy `E(θ)`, `g N θ = log coth(N E(θ)/2)`), and let `g N` be a cosine series with nonnegative summable
coefficients `κ N` (positive definiteness of the mode function). Then `ImageSum` holds, so doubling the side
multiplies the time defect by at most `2^d` at every box (`growth_of_imageSum`). -/
theorem imageSum_of_modes {d : ℕ} (D : ℕ → ℕ → ℝ) (g : ℕ → (Fin d → ℝ) → ℝ) (κ : ℕ → (Fin d → ℤ) → ℝ)
    (hD : ∀ N n, 0 < n → D N n = ∑ j : Fin d → Fin n, g N (fun i => ((j i : ℕ) : ℝ) / n))
    (hg : ∀ N θ, g N θ = cosSeries (κ N) θ) (hκ0 : ∀ N x, 0 ≤ κ N x) (hκ : ∀ N, Summable (κ N)) :
    ImageSum D d κ where
  nonneg := hκ0
  summable N n hn := (hκ N).comp_injective (smul_right_injective _ (by exact_mod_cast hn.ne'))
  eq N n hn := by
    rw [hD N n hn]
    simp_rw [hg]
    exact torus_sum_cosSeries hn (κ N) (hκ N)

/-- **The model class in one statement.** For independent bosonic modes on the torus of side `n` with energies
`E(j/n) > 0`, if every mode function `θ ↦ log coth(N E(θ)/2)` (`N > 0`) is a cosine series with nonnegative
summable coefficients, doubling the side multiplies the time defect by at most `2^d`, at every box with `N > 0`,
`n > 0`. -/
theorem fock_growth {d : ℕ} (E : (Fin d → ℝ) → ℝ) (hE : ∀ θ, 0 < E θ) (E₀ : ℕ → ℝ)
    (κ : ℕ → (Fin d → ℤ) → ℝ) (hκ0 : ∀ N x, 0 ≤ κ N x) (hκ : ∀ N, Summable (κ N))
    (hg : ∀ N : ℕ, 0 < N → ∀ θ, Real.log ((1 + Real.exp (-(N * E θ))) / (1 - Real.exp (-(N * E θ)))) =
      cosSeries (κ N) θ) {N n : ℕ} (hN : 0 < N) (hn : 0 < n) :
    timeDefect (fun N n => fockLogZ (Finset.univ : Finset (Fin d → Fin n)) (E₀ n)
        (fun j => E (fun i => ((j i : ℕ) : ℝ) / n)) N) N (2 * n) ≤
      2 ^ d * timeDefect (fun N n => fockLogZ (Finset.univ : Finset (Fin d → Fin n)) (E₀ n)
        (fun j => E (fun i => ((j i : ℕ) : ℝ) / n)) N) N n := by
  classical
  set D : ℕ → ℕ → ℝ := fun N' n' => if 0 < N' then timeDefect (fun N n => fockLogZ
    (Finset.univ : Finset (Fin d → Fin n)) (E₀ n) (fun j => E (fun i => ((j i : ℕ) : ℝ) / n)) N) N' n' else 0
    with hDdef
  set g : ℕ → (Fin d → ℝ) → ℝ := fun N' θ => if 0 < N' then
    Real.log ((1 + Real.exp (-(N' * E θ))) / (1 - Real.exp (-(N' * E θ)))) else 0 with hgdef
  set κ' : ℕ → (Fin d → ℤ) → ℝ := fun N' => if 0 < N' then κ N' else 0 with hκ'
  have hIm : ImageSum D d κ' := by
    refine imageSum_of_modes D g κ' ?_ ?_ ?_ ?_
    · intro N' n' _
      simp only [hDdef, hgdef]
      split_ifs with hN'
      · unfold timeDefect
        exact fock_timeDefect _ _ _ (fun p _ => hE _) hN'
      · simp
    · intro N' θ
      simp only [hgdef, hκ']
      split_ifs with hN'
      · exact hg N' hN' θ
      · simp [cosSeries]
    · intro N' x; simp only [hκ']; split_ifs
      · exact hκ0 _ _
      · exact le_rfl
    · intro N'; simp only [hκ']; split_ifs
      · exact hκ N'
      · exact summable_zero
  have := growth_of_imageSum hIm N hn
  simpa [hDdef, if_pos hN] using this

end Image

/-! ### Part 4: on their Wilson kernel -/

section Wilson

open YM YM.Lattice YM.Wilson YM.Slice YM.TimeKernel
open YangMills.SliceGaussLaw YangMills.SliceGap YangMills.SliceDoubling YangMills.TraceConcentration
open YangMills.OpeningTraceWilson

variable {G : Gauge} (a : Axis)

/-- The log of the Wilson partition function with time period `N` over the spatial torus of side `n` (`0` at
`n = 0`). -/
def wilsonLogZ (β : ℝ) (N n : ℕ) : ℝ :=
  if h : 0 < n then Real.log (periodZ (G := G) (n := ⟨n, h⟩) a β N).re else 0

/-- Their time defect is the time defect of `wilsonLogZ`. -/
lemma wilsonD_eq_timeDefect (β : ℝ) : wilsonD (G := G) a β = timeDefect (wilsonLogZ (G := G) a β) := by
  funext N n
  unfold wilsonD timeDefect wilsonLogZ
  split_ifs with h
  · rfl
  · ring

/-- **Input (a) on their theory, as a statement on the space defect** (`s = 8`: three spatial directions). -/
theorem wilsonDiagonalGrowth_iff_space (β c : ℝ) (N₀ n₀ : ℕ) :
    WilsonDiagonalGrowth (G := G) a β c N₀ n₀ ↔
      ∀ k : ℕ, spaceDefect (wilsonLogZ (G := G) a β) 8 (2 * (2 * (2 ^ k * N₀))) (2 ^ k * n₀) -
          2 * spaceDefect (wilsonLogZ (G := G) a β) 8 (2 * (2 ^ k * N₀)) (2 ^ k * n₀) ≤
        (c - 8) * wilsonD (G := G) a β (2 * (2 ^ k * N₀)) (2 ^ k * n₀) := by
  unfold WilsonDiagonalGrowth
  rw [wilsonD_eq_timeDefect]
  exact diagonalGrowth_iff_space _ c 8 N₀ n₀

/-- `DiagonalSquare` on their theory. -/
def WilsonDiagonalSquare (β K : ℝ) (N₀ n₀ : ℕ) : Prop := DiagonalSquare (wilsonD (G := G) a β) K N₀ n₀

/-- Input (a) gives `WilsonDiagonalSquare` with `K = 4c`. -/
theorem wilsonDiagonalSquare_of_growth (β : ℝ) (hβ : 0 ≤ β) {c : ℝ} (hc : 1 ≤ c) {N₀ n₀ : ℕ} (hN₀ : 0 < N₀)
    (hg : WilsonDiagonalGrowth (G := G) a β c N₀ n₀) : WilsonDiagonalSquare (G := G) a β (4 * c) N₀ n₀ :=
  diagonalSquare_of_growth (timeConcentrates (G := G) a β hβ) hc hN₀ hg

/-- **A gap of the time transfer spectra, uniform along the spatial doublings, from `WilsonDiagonalSquare`.** As
`OpeningTraceWilson.wilson_gap`, with `WilsonDiagonalSquare a β K` (`K ≥ 4`) and `K · defect(N₀; n₀) ≤ ρ` in place
of `WilsonDiagonalGrowth a β c` and `WilsonTimeDefectSmall a β c ρ`. -/
theorem wilson_gap_of_square (β : ℝ) (hβ : 0 ≤ β) {K ρ : ℝ} (hK : 4 ≤ K) (hρ0 : 0 < ρ) (hρ : ρ < 1)
    {N₀ n₀ : ℕ} (hN₀ : 0 < N₀) (hn₀ : 0 < n₀) (hsq : WilsonDiagonalSquare (G := G) a β K N₀ n₀)
    (hs : K * wilsonD (G := G) a β N₀ n₀ ≤ ρ) (k : ℕ) :
    ∃ (d : ℕ → ℕ) (S : ∀ j, Spectrum (Fin (d j))),
      (∀ N, 0 < N → Tendsto (fun j => (S j).Z N) atTop
        (𝓝 (periodZ (G := G) (n := ⟨2 ^ k * n₀, side_pos k n₀ hn₀⟩) a β N).re)) ∧
      ∀ᶠ j in atTop, ∀ i : Fin (d j), i ≠ (S j).top →
        (S j).lam i / (S j).lam (S j).top ≤ Real.exp (Real.log ρ / N₀) := by
  classical
  set m : Side := ⟨2 ^ k * n₀, side_pos k n₀ hn₀⟩ with hm
  set M := 2 ^ k * N₀ with hM
  have hM0 : 0 < M := by positivity
  have hc := timeConcentrates (G := G) a β hβ
  have hit0 := square_iterate (by linarith) hρ0.le hρ (fun k => hc.nonneg _ _ (by positivity)) hsq hs k
  have hit : K * SliceDoubling.defect (G := G) (n := m) a β M ≤ ρ ^ (2 ^ k) := by
    unfold wilsonD at hit0
    rwa [dif_pos (side_pos k n₀ hn₀)] at hit0
  set δ := SliceDoubling.defect (G := G) (n := m) a β M with hδ
  set ε := ρ ^ (2 ^ k) with hε
  have hε0 : 0 < ε := pow_pos hρ0 _
  have hε1 : ε < 1 := pow_lt_one₀ hρ0.le hρ (by positivity)
  have hδ0 : 0 ≤ δ := defect_nonneg a β hβ hM0
  have hδε : δ ≤ ε / 4 := by
    have : 4 * δ ≤ K * δ := by nlinarith
    linarith
  obtain ⟨d, S, hS⟩ := slice_spectrum (G := G) (n := m) a β hβ
  refine ⟨d, S, hS, ?_⟩
  have hpos1 := SliceDoubling.periodZ_pos (G := G) (n := m) a β hβ hM0
  have hpos2 := SliceDoubling.periodZ_pos (G := G) (n := m) a β hβ (show 0 < 2 * M by omega)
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

end Wilson

end YangMills.OpeningGrowth

#print axioms YangMills.OpeningGrowth.diagonalGrowth_iff_space
#print axioms YangMills.OpeningGrowth.diagonalGrowth_extensive_iff
#print axioms YangMills.OpeningGrowth.diagonalSquare_of_growth
#print axioms YangMills.OpeningGrowth.square_iterate
#print axioms YangMills.OpeningGrowth.gap_of_square
#print axioms YangMills.OpeningGrowth.growth_of_imageSum
#print axioms YangMills.OpeningGrowth.diagonalGrowth_of_imageSum
#print axioms YangMills.OpeningGrowth.fock_timeDefect
#print axioms YangMills.OpeningGrowth.torus_sum_cosSeries
#print axioms YangMills.OpeningGrowth.imageSum_of_modes
#print axioms YangMills.OpeningGrowth.fock_growth
#print axioms YangMills.OpeningGrowth.wilsonDiagonalGrowth_iff_space
#print axioms YangMills.OpeningGrowth.wilsonDiagonalSquare_of_growth
#print axioms YangMills.OpeningGrowth.wilson_gap_of_square
