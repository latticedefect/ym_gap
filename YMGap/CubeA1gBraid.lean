import YMGap.CubeA1gDefect

/-!
# The A₁g rung on the braid ladder (2026-11-20)

## Where this comes from

Tom's mechanism is the golden ladder `braid m = φ^{2m} + φ^{−2m}` (`2, 3, 7, 18, 47`, `BraidLadder`), whose doubling is
`t ↦ t² − 2` (`BraidTime.braid_double`). The open step S6 (`A1gRungAt`, `CubeA1g`) is one inequality on the
cube-averaged partition functions `ZA`. This file writes it on the ladder.

For a block with power sums `s_M`, the natural variable is the ladder value `s = 2 s_N²/(s_N² − s_{2N})` (`TraceLadder`,
`BlockAndCurve.wilsonLadder` for the full kernel) and its square root `u = s_N · √(2/(s_N² − s_{2N}))`.

## What is here

* **Two levels, exact** (`λ₀, λ₁ > 0`, `s_M = λ₀ᴹ + λ₁ᴹ`): `pair_odd`: `(s_N² − s_{2N})/2 = λ₀ᴺλ₁ᴺ`;
  `pair_ladder`: the ladder value is `KerrOrbits.ladder (λ₀ᴺ) (λ₁ᴺ)`; **`pair_u`**: `u_N = x + x⁻¹` with
  `x = √((λ₁/λ₀)ᴺ) = (λ₁/λ₀)^{N/2}`; **`pair_u_double`**: `u_{2N} = u_N² − 2` exactly; **`pair_u_on_rung_iff`**:
  `u_N = braid m` iff `(λ₀/λ₁)ᴺ = φ^{4m}` or `ϕ^{4m}`, i.e. iff `(λ₁/λ₀)^{N/2} = φ^{∓2m}` (the claim of the brief,
  with both signs; for `λ₀ ≥ λ₁` only `φ^{−2m}`, or `m = 0`). In the variable `t = u² − 2` (`BraidTime`'s):
  `t_N = braid m` iff the ratio over the period is `φ^{±2m}` (`BraidTime.pair_on_rung_iff`), and `u_N = braid m` iff
  `t_N = braid (2m)`.
* **The quantity of `A1gRungAt` in ladder terms** (`rung_quantity_eq`): `(s_N² − s_{2N}) s_N²/s_{2N}² = 2s/(s − 2)²
  = 2u²/(u² − 2)²` (the constant of the brief is right), whenever `s_N² − s_{2N} > 0` and `s_{2N} > 0`.
* **On `ZA`**: `OA`, `sA`, `uA` (odd trace, ladder value, its square root); `OA_nonneg`, **`OA_double_le`**
  (`OA(2N) ≤ OA(N)²`, the limit of `CubicClock.oddTr_double_le` on the cube-fixed block); `uA_eq`:
  `uA = ZA(N)·√(2/(ZA(N)² − ZA(2N)))`.
* **General block, the surviving direction**: **`tickA`**: `(sA(N) − 2)² ≤ sA(2N)`, i.e. `t_{2N} ≥ t_N² − 2`;
  **`uA_double_ge`**: `uA(2N) ≥ uA(N)² − 2` (equality for two levels, `pair_u_double`), both when `OA(2N) > 0`.
  **`rungA_iterate`**: `braid m ≤ tA(N)` gives `braid (2ᵏm) ≤ tA(2ᵏN)`.
* **The rung in ladder terms, at one lattice**: **`rung_iff_ladder`** (`OA(N) > 0`): the inequality of `A1gRungAt` iff
  `2 sA/(sA − 2)² < 2ρᴺ`; `rung_iff_u` the same with `uA`; `rung_of_OA_zero`: if `OA(N) = 0` it holds for every
  `ρ > 0`. **`rung_of_ladder`**: `braid m ≤ tA(N)` and `2ϕ^{2m} < ρᴺ` give it; **`ladder_of_rung`**: with `OA(N) > 0`,
  the rung at `ρ = φ^{−n a}` gives `braid m ≤ tA(N)` for every `m` with `2m + 2 ≤ n a N`; `two_phi_lt_rung`:
  `n a N/2 + 1 ≤ m → 2ϕ^{2m} < φ^{−n a N}`. So the rung of rate `n` at the period `N` sits between the ladder
  indices `n·(aN)/2 − 1` and `n·(aN)/2 + 1`: **the A₁g pair at the period `N` lies above the rung of index linear in
  the physical period `aN`, with slope `n/2`**.
* **Along a family**: `A1gLadderAt C o` (some `c > 0` with, at all large lattices, `braid m ≤ tA(N)` for some
  `m ≥ c·aN + 1`); **`a1gRungAt_of_ladder`**: it gives `A1gRungAt C o` with `n = 2c`;
  **`ladder_of_a1gRungAt`**: `A1gRungAt C o` with rate `n` gives, at all large lattices and some period `N`,
  `OA(N) = 0` or `braid m ≤ tA(N)` for all `m` with `2m + 2 ≤ n·aN`.
* `rungFactor_pow`: `rungFactor(n a)ᴺ = rungFactor(n·(aN))`, the rung in the physical period.

## The bookkeeping

The rate `n` here is per unit of physical time on the A₁g pair, `φ^{−n}` on the ratio of the cube-fixed block
(`CubeA1g.a1gRatio_of_rung`). On the words it is `φ^{−n/48}` per half unit and `φ^{−n/24}` per unit of time on the
square norm (`CubeSkeleton.word_bound_half`, `word_bound_unit`, the 48 the chessboard's copies); in ladder terms one
unit of physical time adds `n/2` rungs of `braid` to the A₁g pair.

## Not here

The rung itself: nothing places `ZA` on a rung of index linear in `aN` uniformly along a family. `A1gLadderAt` is
the open step restated (`a1gRungAt_of_ladder`, `ladder_of_a1gRungAt`), a door, not progress on its input.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.CubeSkeleton

open Filter YangMills.TraceConcentration YangMills.EvenOddTrace YangMills.TraceLadder
open YangMills.BraidLadder YangMills.BraidTime YangMills.H4Fold YangMills.GoldenCubeGap
open scoped Topology goldenRatio

/-! ## The quantity of `A1gRungAt` in ladder terms -/

/-- **The quantity of `A1gRungAt` is `2s/(s − 2)²`**, `s = 2 A1²/(A1² − A2)` the ladder value. -/
theorem rung_quantity_eq {A1 A2 : ℝ} (hd : 0 < A1 ^ 2 - A2) (h2 : 0 < A2) :
    (A1 ^ 2 - A2) * A1 ^ 2 / A2 ^ 2
      = 2 * (A1 ^ 2 / ((A1 ^ 2 - A2) / 2)) / (A1 ^ 2 / ((A1 ^ 2 - A2) / 2) - 2) ^ 2 := by
  have hs2 : A1 ^ 2 / ((A1 ^ 2 - A2) / 2) - 2 = 2 * A2 / (A1 ^ 2 - A2) := by
    field_simp; ring
  rw [hs2]
  field_simp

/-! ## Two levels, exactly -/

section pair

variable {x y : ℝ}

/-- The odd trace of a pair: `((xᴺ + yᴺ)² − (x^{2N} + y^{2N}))/2 = xᴺyᴺ`. -/
theorem pair_odd (N : ℕ) :
    ((x ^ N + y ^ N) ^ 2 - (x ^ (2 * N) + y ^ (2 * N))) / 2 = x ^ N * y ^ N := by
  rw [mul_comm 2 N, pow_mul, pow_mul]; ring

/-- The ladder value of a pair is `KerrOrbits.ladder (xᴺ) (yᴺ)`. -/
theorem pair_ladder (N : ℕ) :
    (x ^ N + y ^ N) ^ 2 / (((x ^ N + y ^ N) ^ 2 - (x ^ (2 * N) + y ^ (2 * N))) / 2)
      = KerrOrbits.ladder (x ^ N) (y ^ N) := by
  rw [pair_odd]; rfl

/-- **The square-root variable of a pair is `x + x⁻¹`**, `x = √((λ₁/λ₀)ᴺ)`. -/
theorem pair_u (hx : 0 < x) (hy : 0 < y) (N : ℕ) :
    Real.sqrt (KerrOrbits.ladder (x ^ N) (y ^ N))
      = Real.sqrt ((y / x) ^ N) + (Real.sqrt ((y / x) ^ N))⁻¹ := by
  set X := Real.sqrt ((y / x) ^ N)
  have hq : 0 < (y / x) ^ N := pow_pos (div_pos hy hx) N
  have hX : 0 < X := Real.sqrt_pos.mpr hq
  have hX2 : X ^ 2 = (y / x) ^ N := Real.sq_sqrt hq.le
  have hxN := pow_pos hx N
  have hyN := pow_pos hy N
  have e : KerrOrbits.ladder (x ^ N) (y ^ N) = (X + X⁻¹) ^ 2 := by
    have : (X + X⁻¹) ^ 2 = X ^ 2 + 2 + (X ^ 2)⁻¹ := by field_simp; ring
    rw [this, hX2, div_pow]
    unfold KerrOrbits.ladder
    field_simp
    ring
  rw [e, Real.sqrt_sq (by positivity)]

/-- **Doubling the period of a pair is `u ↦ u² − 2`, exactly.** -/
theorem pair_u_double (hx : 0 < x) (hy : 0 < y) (N : ℕ) :
    Real.sqrt (KerrOrbits.ladder (x ^ (2 * N)) (y ^ (2 * N)))
      = Real.sqrt (KerrOrbits.ladder (x ^ N) (y ^ N)) ^ 2 - 2 := by
  rw [pair_u hx hy, pair_u hx hy]
  set X := Real.sqrt ((y / x) ^ N)
  have hq : 0 < (y / x) ^ N := pow_pos (div_pos hy hx) N
  have hX : 0 < X := Real.sqrt_pos.mpr hq
  have hX2 : X ^ 2 = (y / x) ^ N := Real.sq_sqrt hq.le
  have e : Real.sqrt ((y / x) ^ (2 * N)) = X ^ 2 := by
    rw [hX2, mul_comm, pow_mul, Real.sqrt_sq hq.le]
  rw [e]
  field_simp
  ring

/-- **A pair's square-root variable is on rung `m` exactly when its ratio over the period is `φ^{±4m}`**, i.e.
`(λ₁/λ₀)^{N/2} = φ^{∓2m}`. -/
theorem pair_u_on_rung_iff (hx : 0 < x) (hy : 0 < y) (N m : ℕ) :
    Real.sqrt (KerrOrbits.ladder (x ^ N) (y ^ N)) = braid m ↔
      x ^ N / y ^ N = φ ^ (2 * (2 * m)) ∨ x ^ N / y ^ N = ϕ ^ (2 * (2 * m)) := by
  have hxN := pow_pos hx N
  have hyN := pow_pos hy N
  have hL : 0 ≤ KerrOrbits.ladder (x ^ N) (y ^ N) := by unfold KerrOrbits.ladder; positivity
  have hb : (0 : ℝ) ≤ braid m := by linarith [two_le_braid m]
  have hd : ((braid (2 * m) : ℤ) : ℝ) = (braid m : ℝ) ^ 2 - 2 := by
    rw [braid_double]; push_cast; ring
  rw [← pair_on_rung_iff hxN hyN (2 * m), hd]
  constructor
  · intro h
    have := Real.sq_sqrt hL
    rw [h] at this
    linarith
  · intro h
    have e : KerrOrbits.ladder (x ^ N) (y ^ N) = (braid m : ℝ) ^ 2 := by linarith
    rw [e, Real.sqrt_sq hb]

end pair

/-! ## The ladder on `ZA` -/

section block

variable {G : YM.Gauge} {n : YM.Lattice.Side}

/-- The A₁g odd trace: `(ZA(N)² − ZA(2N))/2`. -/
def OA (β : ℝ) (N : ℕ) : ℝ :=
  ((ZA (G := G) (n := n) β N).re ^ 2 - (ZA (G := G) (n := n) β (2 * N)).re) / 2

/-- The A₁g ladder value: `ZA(N)²/OA(N)` (`u²`). -/
def sA (β : ℝ) (N : ℕ) : ℝ := (ZA (G := G) (n := n) β N).re ^ 2 / OA (G := G) (n := n) β N

/-- The A₁g square-root ladder variable `u = √sA`. -/
def uA (β : ℝ) (N : ℕ) : ℝ := Real.sqrt (sA (G := G) (n := n) β N)

theorem OA_nonneg (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) : 0 ≤ OA (G := G) (n := n) β N := by
  have := ZA_re_double_le (G := G) (n := n) β hβ hN
  unfold OA; linarith

/-- `uA = ZA(N) · √(2/(ZA(N)² − ZA(2N)))`, the variable of the brief. -/
theorem uA_eq (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) :
    uA (G := G) (n := n) β N = (ZA (G := G) (n := n) β N).re
      * Real.sqrt (2 / ((ZA (G := G) (n := n) β N).re ^ 2 - (ZA (G := G) (n := n) β (2 * N)).re)) := by
  have h1 := ZA_re_pos (G := G) (n := n) β hβ hN
  unfold uA sA OA
  rw [div_div_eq_mul_div, mul_div_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1.le]

/-- **The A₁g odd trace is submultiplicative under doubling**: `OA(2N) ≤ OA(N)²`. -/
theorem OA_double_le (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) :
    OA (G := G) (n := n) β (2 * N) ≤ OA (G := G) (n := n) β N ^ 2 := by
  obtain ⟨d, S, hS⟩ := blockSpectrum (G := G) (n := n) β hβ
  have hO : ∀ M, 0 < M → Tendsto (fun j => oddTr (S j) M) atTop (𝓝 (OA (G := G) (n := n) β M)) :=
    fun M hM => (((hS M hM).pow 2).sub (hS (2 * M) (by omega))).div_const 2
  exact le_of_tendsto_of_tendsto' (hO (2 * N) (by omega)) ((hO N hN).pow 2)
    fun j => YangMills.CubicClock.oddTr_double_le (S j) N

lemma OA_pos_of_double (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) (hO : 0 < OA (G := G) (n := n) β (2 * N)) :
    0 < OA (G := G) (n := n) β N := by
  have hle := OA_double_le (G := G) (n := n) β hβ hN
  rcases (OA_nonneg (G := G) (n := n) β hβ hN).lt_or_eq with h | h
  · exact h
  · rw [← h] at hle; norm_num at hle; linarith

lemma sA_sub_two (β : ℝ) {N : ℕ} (hO : 0 < OA (G := G) (n := n) β N) :
    sA (G := G) (n := n) β N - 2 = (ZA (G := G) (n := n) β (2 * N)).re / OA (G := G) (n := n) β N := by
  unfold sA
  rw [eq_div_iff hO.ne', sub_mul, div_mul_cancel₀ _ hO.ne']
  unfold OA; ring

lemma sA_pos (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) (hO : 0 < OA (G := G) (n := n) β N) :
    0 < sA (G := G) (n := n) β N := by
  have := ZA_re_pos (G := G) (n := n) β hβ hN
  unfold sA; positivity

/-- **The tick on the A₁g block, the direction that survives**: `(sA(N) − 2)² ≤ sA(2N)`, i.e. `t_{2N} ≥ t_N² − 2`
in `t = sA − 2`. -/
theorem tickA (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) (hO : 0 < OA (G := G) (n := n) β (2 * N)) :
    (sA (G := G) (n := n) β N - 2) ^ 2 ≤ sA (G := G) (n := n) β (2 * N) := by
  have hO1 := OA_pos_of_double β hβ hN hO
  rw [sA_sub_two β hO1, div_pow]
  exact div_le_div_of_nonneg_left (sq_nonneg _) hO (OA_double_le β hβ hN)

/-- **In the square-root variable: `uA(2N) ≥ uA(N)² − 2`** (an equality for two levels, `pair_u_double`). -/
theorem uA_double_ge (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) (hO : 0 < OA (G := G) (n := n) β (2 * N)) :
    uA (G := G) (n := n) β N ^ 2 - 2 ≤ uA (G := G) (n := n) β (2 * N) := by
  have hO1 := OA_pos_of_double β hβ hN hO
  have hs := sA_pos β hβ hN hO1
  unfold uA
  rw [Real.sq_sqrt hs.le]
  have h := Real.sqrt_le_sqrt (tickA β hβ hN hO)
  rw [Real.sqrt_sq_eq_abs] at h
  exact (le_abs_self _).trans h

/-- **The braid orbit bounds the A₁g block from below**: rung `m` at the period `N` (in `t = sA − 2`) gives rung
`2ᵏm` at the period `2ᵏN`. -/
theorem rungA_iterate (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N)
    (hO : ∀ k : ℕ, 0 < OA (G := G) (n := n) β (2 ^ (k + 1) * N)) {m : ℕ}
    (h : (braid m : ℝ) ≤ sA (G := G) (n := n) β N - 2) (k : ℕ) :
    (braid (2 ^ k * m) : ℝ) ≤ sA (G := G) (n := n) β (2 ^ k * N) - 2 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have e : 2 ^ (k + 1) * N = 2 * (2 ^ k * N) := by rw [pow_succ]; ring
    have em : 2 ^ (k + 1) * m = 2 * (2 ^ k * m) := by rw [pow_succ]; ring
    have hO' := hO k
    rw [e] at hO' ⊢
    rw [em]
    have ht := tickA β hβ (show 0 < 2 ^ k * N by positivity) hO'
    have h2 := two_le_braid (2 ^ k * m)
    have hsq : (braid (2 ^ k * m) : ℝ) ^ 2 ≤ (sA (G := G) (n := n) β (2 ^ k * N) - 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith) ih 2
    rw [braid_double]
    push_cast
    linarith

/-- **The rung in ladder terms, at one lattice**: with `OA(N) > 0`, the inequality of `A1gRungAt` holds iff
`2 sA/(sA − 2)² < 2ρᴺ`. -/
theorem rung_iff_ladder (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) (hO : 0 < OA (G := G) (n := n) β N) (ρ : ℝ) :
    ((ZA (G := G) (n := n) β N).re ^ 2 - (ZA (G := G) (n := n) β (2 * N)).re) * (ZA (G := G) (n := n) β N).re ^ 2
        < 2 * ρ ^ N * (ZA (G := G) (n := n) β (2 * N)).re ^ 2 ↔
      2 * sA (G := G) (n := n) β N / (sA (G := G) (n := n) β N - 2) ^ 2 < 2 * ρ ^ N := by
  have h2 := ZA_re_pos (G := G) (n := n) β hβ (show 0 < 2 * N by omega)
  have hd : 0 < (ZA (G := G) (n := n) β N).re ^ 2 - (ZA (G := G) (n := n) β (2 * N)).re := by
    unfold OA at hO; linarith
  unfold sA OA
  rw [← rung_quantity_eq hd h2, div_lt_iff₀ (by positivity)]

/-- The same with the square-root variable: `2 uA²/(uA² − 2)² < 2ρᴺ`. -/
theorem rung_iff_u (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) (hO : 0 < OA (G := G) (n := n) β N) (ρ : ℝ) :
    ((ZA (G := G) (n := n) β N).re ^ 2 - (ZA (G := G) (n := n) β (2 * N)).re) * (ZA (G := G) (n := n) β N).re ^ 2
        < 2 * ρ ^ N * (ZA (G := G) (n := n) β (2 * N)).re ^ 2 ↔
      2 * uA (G := G) (n := n) β N ^ 2 / (uA (G := G) (n := n) β N ^ 2 - 2) ^ 2 < 2 * ρ ^ N := by
  unfold uA
  rw [Real.sq_sqrt (sA_pos β hβ hN hO).le]
  exact rung_iff_ladder β hβ hN hO ρ

/-- With `OA(N) = 0` (one level in the limit) the inequality of `A1gRungAt` holds for every `ρ > 0`. -/
theorem rung_of_OA_zero (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) (hO : OA (G := G) (n := n) β N = 0) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ((ZA (G := G) (n := n) β N).re ^ 2 - (ZA (G := G) (n := n) β (2 * N)).re) * (ZA (G := G) (n := n) β N).re ^ 2
      < 2 * ρ ^ N * (ZA (G := G) (n := n) β (2 * N)).re ^ 2 := by
  have h2 := ZA_re_pos (G := G) (n := n) β hβ (show 0 < 2 * N by omega)
  have hd : (ZA (G := G) (n := n) β N).re ^ 2 - (ZA (G := G) (n := n) β (2 * N)).re = 0 := by
    unfold OA at hO; linarith
  rw [hd, zero_mul]
  positivity

/-- `rungFactor(n a)ᴺ = rungFactor(n·(aN))`: the rung in the physical period. -/
theorem rungFactor_pow (x : ℝ) (N : ℕ) : rungFactor x ^ N = rungFactor (N * x) := by
  unfold rungFactor
  rw [← Real.exp_nat_mul]
  congr 1; ring

/-- `n a N/2 + 1 ≤ m` gives `2ϕ^{2m} < φ^{−n a N}`. -/
theorem two_phi_lt_rung {k A : ℝ} {N m : ℕ} (h : k * A * N / 2 + 1 ≤ m) :
    2 * ϕ ^ (2 * m) < rungFactor (k * A) ^ N := by
  have hL := log_φ_pos
  have hlog2 : Real.log 2 < 2 * Real.log φ := by
    rw [show 2 * Real.log φ = Real.log (φ ^ 2) by rw [Real.log_pow]; norm_num, Real.goldenRatio_sq]
    exact Real.log_lt_log two_pos (by linarith [Real.one_lt_goldenRatio])
  rw [ϕ_pow_eq_exp, rungFactor, ← Real.exp_nat_mul]
  have hm := mul_le_mul_of_nonneg_right h hL.le
  calc 2 * Real.exp (-(((2 * m : ℕ) : ℝ) * Real.log φ))
      = Real.exp (Real.log 2 + -(((2 * m : ℕ) : ℝ) * Real.log φ)) := by
        rw [Real.exp_add, Real.exp_log two_pos]
    _ < Real.exp ((N : ℝ) * -(k * A * Real.log φ)) := by
        apply Real.exp_lt_exp.mpr
        push_cast
        nlinarith

/-- **A ladder rung gives the A₁g rung**: `braid m ≤ tA(N)` and `2ϕ^{2m} < ρᴺ` give the inequality of `A1gRungAt`. -/
theorem rung_of_ladder (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) {m : ℕ} {ρ : ℝ}
    (h : (braid m : ℝ) ≤ sA (G := G) (n := n) β N - 2) (hρ : 2 * ϕ ^ (2 * m) < ρ ^ N) :
    ((ZA (G := G) (n := n) β N).re ^ 2 - (ZA (G := G) (n := n) β (2 * N)).re) * (ZA (G := G) (n := n) β N).re ^ 2
      < 2 * ρ ^ N * (ZA (G := G) (n := n) β (2 * N)).re ^ 2 := by
  have hb := two_le_braid m
  have hO : 0 < OA (G := G) (n := n) β N := by
    rcases (OA_nonneg (G := G) (n := n) β hβ hN).lt_or_eq with h0 | h0
    · exact h0
    · exfalso
      have : sA (G := G) (n := n) β N = 0 := by unfold sA; rw [← h0, div_zero]
      linarith
  rw [rung_iff_ladder β hβ hN hO]
  set t := sA (G := G) (n := n) β N - 2
  have hs : sA (G := G) (n := n) β N = t + 2 := by simp [t]
  rw [hs]
  have ht : 2 ≤ t := hb.trans h
  have ht0 : 0 < t := by linarith
  have h1 : (t + 2) / t ^ 2 ≤ 2 / t := by
    rw [div_le_div_iff₀ (by positivity) ht0]; nlinarith
  have h2 : 2 / t ≤ 2 / (braid m : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by linarith) h
  have h3 := two_div_braid_le m
  have e : 2 * (t + 2) / t ^ 2 = 2 * ((t + 2) / t ^ 2) := by ring
  rw [e]
  have : (t + 2) / t ^ 2 < ρ ^ N := by linarith
  linarith

lemma braid_le_phi_pow (m : ℕ) : (braid m : ℝ) ≤ φ ^ (2 * m + 2) := by
  rw [← phi_ladder m]
  have h1 : ϕ ^ (2 * m) ≤ 1 := pow_le_one₀ ϕ_pos.le ϕ_lt_one.le
  have h2 : 1 ≤ φ ^ (2 * m) := one_le_pow₀ Real.one_lt_goldenRatio.le
  have e : φ ^ (2 * m + 2) = φ ^ (2 * m) * φ + φ ^ (2 * m) := by
    rw [pow_add, Real.goldenRatio_sq]; ring
  rw [e]
  nlinarith [Real.one_lt_goldenRatio]

/-- **The A₁g rung gives a ladder rung**: with `OA(N) > 0`, the inequality of `A1gRungAt` at `ρ = φ^{−k A}` gives
`braid m ≤ tA(N)` for every `m` with `2m + 2 ≤ k A N`. -/
theorem ladder_of_rung (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) (hO : 0 < OA (G := G) (n := n) β N) {k A : ℝ}
    (hR : ((ZA (G := G) (n := n) β N).re ^ 2 - (ZA (G := G) (n := n) β (2 * N)).re)
        * (ZA (G := G) (n := n) β N).re ^ 2 < 2 * rungFactor (k * A) ^ N * (ZA (G := G) (n := n) β (2 * N)).re ^ 2)
    {m : ℕ} (hm : (2 * m + 2 : ℝ) ≤ k * A * N) :
    (braid m : ℝ) ≤ sA (G := G) (n := n) β N - 2 := by
  rw [rung_iff_ladder β hβ hN hO] at hR
  have h2 := ZA_re_pos (G := G) (n := n) β hβ (show 0 < 2 * N by omega)
  set t := sA (G := G) (n := n) β N - 2
  have ht0 : 0 < t := by rw [show t = _ from sA_sub_two β hO]; positivity
  have hs : sA (G := G) (n := n) β N = t + 2 := by simp [t]
  rw [hs] at hR
  set R := rungFactor (k * A) ^ N
  have hR0 : 0 < R := pow_pos (rungFactor_pos _) N
  -- `1/t < (t + 2)/t² < R`
  have h1 : 1 < t * R := by
    have e : 2 * (t + 2) / t ^ 2 = 2 * ((t + 2) / t ^ 2) := by ring
    rw [e] at hR
    have : (t + 2) / t ^ 2 < R := by linarith
    rw [div_lt_iff₀ (by positivity)] at this
    nlinarith
  -- `R = e^{−kAN log φ}` and `braid m ≤ φ^{2m+2} ≤ e^{kAN log φ}`
  have hL := log_φ_pos
  have eR : R = Real.exp (-(k * A * N * Real.log φ)) := by
    simp only [R, rungFactor, ← Real.exp_nat_mul]; congr 1; ring
  have hb : (braid m : ℝ) ≤ Real.exp (k * A * N * Real.log φ) := by
    refine (braid_le_phi_pow m).trans ?_
    rw [← Real.exp_log (pow_pos Real.goldenRatio_pos _), Real.log_pow]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith
  have hE : Real.exp (k * A * N * Real.log φ) * R = 1 := by
    rw [eR, ← Real.exp_add]; simp
  have hEpos := Real.exp_pos (k * A * N * Real.log φ)
  have : Real.exp (k * A * N * Real.log φ) < t := by nlinarith
  linarith

open YangMills.TimeDefectRoute

/-- **The A₁g ladder along a family**: some `c > 0` with, at all large lattices, at some period `N > 0`, the A₁g
pair at or above the rung `m` of `braid` for some `m ≥ c·aN + 1` (`aN` the physical period). -/
def A1gLadderAt {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in o.fuse, ∃ N : ℕ, 0 < N ∧ ∃ m : ℕ, c * C.S.a x.1 * N + 1 ≤ m ∧
    (braid m : ℝ) ≤ sA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) N - 2

/-- **The ladder gives the rung**, with `n = 2c`. -/
theorem a1gRungAt_of_ladder {g : GaugeGroup} (C : YM.Family g.core) (hm : C.Makes) (o : YM.Extraction.Order)
    (h : A1gLadderAt C o) : A1gRungAt C o := by
  obtain ⟨c, hc, hev⟩ := h
  refine ⟨2 * c, by positivity, ?_⟩
  filter_upwards [hev] with x hx
  obtain ⟨N, hN, m, hmc, hb⟩ := hx
  refine ⟨N, hN, rung_of_ladder _ (beta_nonneg hm x.1 x.2) hN hb (two_phi_lt_rung ?_)⟩
  linarith

/-- **The rung gives the ladder below index `n·aN/2 − 1`**: `A1gRungAt C o` with rate `n` gives, at all large
lattices and at its period `N`, `OA(N) = 0` or `braid m ≤ tA(N)` for every `m` with `2m + 2 ≤ n·aN`. -/
theorem ladder_of_a1gRungAt {g : GaugeGroup} (C : YM.Family g.core) (hm : C.Makes) (o : YM.Extraction.Order)
    (h : A1gRungAt C o) : ∃ k : ℝ, 0 < k ∧ ∀ᶠ x in o.fuse, ∃ N : ℕ, 0 < N ∧
      (OA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) N = 0 ∨
        ∀ m : ℕ, (2 * m + 2 : ℝ) ≤ k * C.S.a x.1 * N →
          (braid m : ℝ) ≤ sA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) N - 2) := by
  obtain ⟨k, hk, hev⟩ := h
  refine ⟨k, hk, ?_⟩
  filter_upwards [hev] with x hx
  obtain ⟨N, hN, hR⟩ := hx
  refine ⟨N, hN, ?_⟩
  have hβ := beta_nonneg hm x.1 x.2
  rcases (OA_nonneg (G := g.core) (n := C.side x.1 x.2) _ hβ hN).lt_or_eq with h0 | h0
  · exact Or.inr fun m hmk => ladder_of_rung _ hβ hN h0 hR hmk
  · exact Or.inl h0.symm

end block

end YangMills.CubeSkeleton
