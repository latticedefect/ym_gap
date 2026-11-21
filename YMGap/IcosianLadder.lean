import YMGap.IcosianTower
import YMGap.BraidTime

/-!
# The icosian ladder: the rungs of the icosian Iwasawa tower on the braid ladder of the time steps (2026-11-21)

## Where it comes from

Tom, 2026-11-21, asking for the rungs of the icosian Iwasawa tower (`YMGap/IcosianTower.lean`) to be joined to the
braid ladder of the time steps (`YMGap/BraidLadder.lean`, `YMGap/BraidTime.lean`): "do both".

`IcosianTower` has the rungs `dk λ q x = αˣ + βˣ` (`α + β = λ`, `αβ = q`), their composition `dk_comp`, and the
tower step: one layer up the cyclotomic `ℤ₅`-tower over `ℚ(√5)` is the fifth rung (`towerRung_succ`). `BraidLadder`
has `braid n = φ^{2n} + φ^{−2n}` (`2, 3, 7, 18, 47, …`); `BraidTime` has its doubling and tripling, the pair version
`pair_rung_double`/`pair_rung_iterate`, their kernel's tick as a lower bound under doubling only, and the door
`SOBraidRungAt`. Here the two are put together for general `n`, `m`, `k`.

## What is here

**1. The braid ladder is the rung sequence of `λ = 3` at `q = 1`.** `braid_eq_dk`: `braid n = dk 3 1 n` (over `ℤ`;
`braid_cast_eq_dk` in any commutative ring). **`braid_mul`**: `braid (mk) = dk (braid m) 1 k` for every `m`, `k`
(`dk_comp` at `λ = 3`, `q = 1`); `braid_double_of_mul`, `braid_triple_of_mul` are `BraidTime.braid_double` and
`braid_triple` as its cases `k = 2, 3`. **`braid_five`**: `braid (5m) = b⁵ − 5b³ + 5b`, `b = braid m`;
`braid_pow_mul`, **`braid_five_pow`**: `braid (5ᵉm)` is `t ↦ t⁵ − 5t³ + 5t` iterated `e` times on `braid m`.
(`dk_two` … `dk_five`: the rungs `2` to `5` at any `q`.)

**Against the tower.** **`layer_step`**: at any `λ` and any norm `q`, `dk λ q (2·5^{n+1}) = dk (dk λ q (2·5ⁿ))
(q^{2·5ⁿ}) 5`; `towerRung_succ_of_layer` is `IcosianTower.towerRung_succ` as its case `q = 2`. **`braid_layer`**,
`braid_layer_zero`, **`braid_layer_succ`**: at the residue degrees `2·5ⁿ` of the inert prime 2 the braid ladder is the
tower's rung of `λ = 3` at `q = 1`, and one layer up is the ×5 step `braid (2·5^{n+1}) = dk (braid (2·5ⁿ)) 1 5`
(the norm `1^{2·5ⁿ} = 1` where `towerRung` has `2^{2·5ⁿ}`). Classical, not formalised here: `φ²` is the square of the
fundamental unit of `ℤ[φ]`, the integers of `layer 0 = ℚ(√5)`, of norm 1 and trace 3, so `braid n = Tr(φ^{2n})`.
**`dk_cosh`**, **`braid_cosh`**: `dk (2s cosh u) (s²) x = 2sˣ cosh(xu)` and `braid n = 2 cosh(2n log φ)`: the
Ramanujan rungs are rotations (`IcosianTower.rung_angle`, `λ² ≤ 4q`), the braid rungs are boosts; **`braid_sq_gt`**:
`(braid x)² > 4·1ˣ` for every `x ≥ 1`, outside the bound of `IcosianTower.dk_sq_le` at every rung.

**2. `t ↦ dk t 1 k` on `[2, ∞)`.** **`dk_one_mono`** (monotone, every `k`), `dk_five_mono` (the case `k = 5`),
`two_le_dk_one`, `two_lt_dk_one` (`> 2` for `t > 2`, `k ≥ 1`), `dk_one_sub_ge`, `dk_two_one`, `dk_one_two_mul`
(`2 dₖ(b) ≤ dₖ(2b)` for `b ≥ 2`, `k ≥ 1`).

**3. A pair: the period `kN` is the rung `k`.** **`pair_rung_pow`**: for `x, y > 0`,
`t(xᵏ, yᵏ) = dk (t(x, y)) 1 k` with `t = KerrOrbits.ladder − 2 = x/y + y/x` (an equality, through `pw_eq_dk`);
`pair_rung_five`: `t(x⁵, y⁵) = t⁵ − 5t³ + 5t`; **`pair_rung_mul`**: a pair on rung `m` at the period `N` is on rung
`mk` at the period `kN`; `pair_rung_double_of_mul` is `BraidTime.pair_rung_double`; **`pair_rung_five_iterate`**: a
pair on rung `m` at `N` is on rung `5ᵉm` at `5ᵉN`.

**4. The tick of period `k` on their kernel.** `PeriodTick k`: at every `β ≥ 0`, spatial torus and time period
`N ≥ 1`, if the odd trace at `kN` is positive and the ladder value at `N` is above the edge `4` (`t > 2`), then
`dk (t(N)) 1 k ≤ t(kN)`. Proved: **`periodTick_two`** (their tick `BlockAndCurve.wilson_tick`, which needs no edge),
`periodTick_one`; `oddTr_mul_le` and its limit **`wilsonOdd_mul_le`** (`O((j+1)N) ≤ 2ʲ O(N)^{j+1}` on their kernel),
`wilsonOdd_pos_of_mul`; **`periodTick_mul`**: the ticks compose (`dk_comp`, `dk_one_mono`), so `periodTick_pow`,
**`periodTick_two_pow`** (their kernel ticks at every period `2ᵃ` above the edge, a theorem) and
`periodTick_two_pow_five_pow` (with the tick of period 5, every `2ᵃ5ᵇ`). `FinitePeriodTick k`: the same inequality
for a finite spectrum; **`periodTick_of_finite`**: it gives `PeriodTick k` on their kernel (their partition functions
are limits of finite spectra, `SliceGaussLaw.slice_spectrum`; `tendsto_dk`). `finiteTick_pair`: for two positive
eigenvalues it is an equality at every `k`. **`not_tick_five_below_edge`**, `not_tick_four_below_edge`: without the
edge the tick of period 5 (four equal eigenvalues, `t = 2/3`, `dk(2/3, 1, 5) = 482/243`) and of period 4 (five equal,
`t = 1/2`, `dk(1/2, 1, 4) = 17/16`) are false for finite spectra; the edge is what makes the ticks compose.

**5. The door.** **`wilson_rung_tower`**: with `PeriodTick k`, `2 braid m ≤ t(N₀)` gives
`2 braid (kᵉm) ≤ t(kᵉN₀)` when the odd trace at `kᵉN₀` is positive; `wilson_defect_tower`: the time defect there is
at most `2 φ^{−2kᵉm}`. `SORungTowerAt k C o`: some `c > 0` with, at all large lattices of the order, the side
`n = kᵉN₀` and `2 braid m ≤ t(N₀)`, `c P ≤ kᵉm` (`P` the physical period), and `β ≥ 0`, the odd trace at the cube
positive. `soRungTowerAt_of_braidRung`: `SOBraidRungAt` gives it (`e = 0`). **`soBraidRungAt_of_tower`**: with
`PeriodTick k` it gives `SOBraidRungAt`. **`soBraidRungAt_of_dyadic`**: for `k = 2` with no input beyond the rung;
`soBraidRungAt_of_quinary`: for `k = 5` with `PeriodTick 5`. Terminals at `SO(3) × ℤ/2` (through
`BraidTime.jointExistenceWithGapAt₂_of_braidRung`): `jointExistenceWithGapAt₂_of_dyadic`,
**`jointExistenceWithGapAt₂_of_quinary`** (from `FinitePeriodTick 5`).

## The open input: `FinitePeriodTick 5`

Stated as a `def`, used only as a hypothesis. Judgement: I believe it true; it is not proved. Reasons: it is an
equality for every pair (`finiteTick_pair`); above the edge the top eigenvalue is simple and holds more than half of
the trace (`TraceLadder.top_gt_half`, `top_simple`), the regime of a dominant vacuum; an exact-rational check of random spectra with 3 to 6 eigenvalues and a local search
(`scratch_icosian_ladder/tick_check.py`, `tick_check.out`) found no violation at `k = 3, 5, 7`, the smallest margins
at pairs. This is evidence, not a proof. Below the edge it is false (`not_tick_five_below_edge`), so the edge in the
statement is needed. The same is believed for every `k ≥ 1`; here only `k = 2ᵃ` is a theorem.

## What is not here

* **The ×5 step does not make a rung.** `SORungTowerAt k` asks the same rung at the smaller period `n/kᵉ` at the
  same rate `c` (the rung `kᵉm` at the period `kᵉN₀` is `m` per `N₀`, for `k = 2` and `k = 5` alike), so the doors of
  part 5 are the time defect restated, as `SOBraidRungAt` is; the tick of period 5 adds the divisors `n/5ᵉ` as
  starting points and does not raise the rate. Where `5 ∤ n` the only choice is `e = 0` and `SORungTowerAt 5` is
  `SOBraidRungAt`. This file does not examine the powers of 2 or 5 in the sides of their families (their periods
  are `4(M + i + 1)`, `YM/Price/Waits.lean`, `page`).
* That the ladder value grows with the period between the periods `kᵉN₀` (it would let a rung at `N₀` reach every
  period `≥ 2ᵉN₀`, not only `2ᵉN₀`): not proved here.
* `FinitePeriodTick 5` and `PeriodTick 5`: open (above). `PeriodTick 3`: open.
* On the icosian side: the braid ladder sits at the norm `q = 1` of the unit `φ²`, not at the norm `2^{2·5ⁿ}` of a
  prime of a layer; no Hecke operator of the tower, and no step of the icosian classes over a layer, is shown to act
  as the time step of their theory (`BraidLadder`'s header says the same for the golden element of `E₈`).
* Not on a route to the terminal beyond the doors of part 5, whose start (`SORungTowerAt`) is open.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.IcosianLadder

open Filter
open scoped Topology goldenRatio
open YangMills.IcosianTower (dk pw dk_succ_succ pw_eq_dk dk_map dk_comp towerRung towerRung_succ)
open YangMills.BraidLadder YangMills.BraidTime YangMills.H4Fold

/-! ## 1. The braid ladder is the rung sequence of `λ = 3` at `q = 1` -/

theorem dk_zero' {R : Type*} [CommRing R] (t q : R) : dk t q 0 = 2 := rfl

theorem dk_one' {R : Type*} [CommRing R] (t q : R) : dk t q 1 = t := rfl

theorem dk_two {R : Type*} [CommRing R] (t q : R) : dk t q 2 = t ^ 2 - 2 * q := by
  have h : dk t q 2 = t * t - q * 2 := rfl
  rw [h]; ring

theorem dk_three {R : Type*} [CommRing R] (t q : R) : dk t q 3 = t ^ 3 - 3 * q * t := by
  have h : dk t q 3 = t * dk t q 2 - q * t := rfl
  rw [h, dk_two]; ring

theorem dk_four {R : Type*} [CommRing R] (t q : R) : dk t q 4 = t ^ 4 - 4 * q * t ^ 2 + 2 * q ^ 2 := by
  have h : dk t q 4 = t * dk t q 3 - q * dk t q 2 := rfl
  rw [h, dk_three, dk_two]; ring

/-- **The fifth rung**: `dk(t, q, 5) = t⁵ − 5q t³ + 5q² t`. -/
theorem dk_five {R : Type*} [CommRing R] (t q : R) :
    dk t q 5 = t ^ 5 - 5 * q * t ^ 3 + 5 * q ^ 2 * t := by
  have h : dk t q 5 = t * dk t q 4 - q * dk t q 3 := rfl
  rw [h, dk_four, dk_three]; ring

/-- Integer rungs cast to any ring. -/
theorem cast_dk {R : Type*} [CommRing R] (a b : ℤ) (k : ℕ) : ((dk a b k : ℤ) : R) = dk (a : R) (b : R) k := by
  simpa using dk_map (Int.castRingHom R) a b k

/-- **The braid ladder is the rung sequence of `λ = 3` at `q = 1`**: `braid n = dk 3 1 n`
(`φ² + φ⁻² = 3`, `φ² φ⁻² = 1`). -/
theorem braid_eq_dk (n : ℕ) : braid n = dk (3 : ℤ) 1 n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih0 ih1 =>
    have hb : braid (n + 2) = 3 * braid (n + 1) - braid n := by rw [braid]
    rw [hb, dk_succ_succ, ih0, ih1, one_mul]

/-- The same in any commutative ring. -/
theorem braid_cast_eq_dk {R : Type*} [CommRing R] (n : ℕ) : (braid n : R) = dk (3 : R) 1 n := by
  rw [braid_eq_dk, cast_dk]; simp

/-- **A rung of the braid ladder is a rung of the rung**: `braid (m k) = dk (braid m) 1 k`, for every `m`, `k`
(`IcosianTower.dk_comp` at `λ = 3`, `q = 1`). -/
theorem braid_mul (m k : ℕ) : braid (m * k) = dk (braid m) 1 k := by
  have h : ((braid (m * k) : ℤ) : ℝ) = ((dk (braid m) 1 k : ℤ) : ℝ) := by
    rw [cast_dk, Int.cast_one, braid_cast_eq_dk, braid_cast_eq_dk, ← dk_comp, one_pow]
  exact_mod_cast h

/-- `BraidTime.braid_double` is the case `k = 2`. -/
theorem braid_double_of_mul (n : ℕ) : braid (2 * n) = braid n ^ 2 - 2 := by
  rw [mul_comm, braid_mul, dk_two]; ring

/-- `BraidTime.braid_triple` is the case `k = 3`. -/
theorem braid_triple_of_mul (n : ℕ) : braid (3 * n) = braid n ^ 3 - 3 * braid n := by
  rw [mul_comm, braid_mul, dk_three]; ring

/-- **The ×5 step of the ladder**: `braid (5m) = (braid m)⁵ − 5 (braid m)³ + 5 braid m`. -/
theorem braid_five (m : ℕ) : braid (5 * m) = braid m ^ 5 - 5 * braid m ^ 3 + 5 * braid m := by
  rw [mul_comm, braid_mul, dk_five]; ring

/-- **The `j`-adic tower of the ladder**: `braid (jᵉ m)` is `t ↦ dk t 1 j` iterated `e` times on `braid m`. -/
theorem braid_pow_mul (j e m : ℕ) : braid (j ^ e * m) = (fun t => dk t 1 j)^[e] (braid m) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_succ_apply', ← ih, ← braid_mul]
    congr 1; ring

/-- **The tower at 5**: `braid (5ᵉ m) = (t ↦ t⁵ − 5t³ + 5t)^[e] (braid m)`. -/
theorem braid_five_pow (e m : ℕ) :
    braid (5 ^ e * m) = (fun t : ℤ => t ^ 5 - 5 * t ^ 3 + 5 * t)^[e] (braid m) := by
  rw [braid_pow_mul]
  congr 1
  funext t
  rw [dk_five]; ring

/-! ### Against the icosian Iwasawa tower -/

/-- **One layer up is the fifth rung, at any `λ` and any norm `q`**: `dk λ q (2·5^{n+1}) = dk (dk λ q (2·5ⁿ))
(q^{2·5ⁿ}) 5`. `IcosianTower.towerRung_succ` is the case `q = 2`. -/
theorem layer_step (lam q : ℝ) (n : ℕ) :
    dk lam q (2 * 5 ^ (n + 1)) = dk (dk lam q (2 * 5 ^ n)) (q ^ (2 * 5 ^ n)) 5 := by
  rw [dk_comp]
  congr 1
  rw [pow_succ]; ring

/-- `towerRung_succ` from `layer_step`. -/
theorem towerRung_succ_of_layer (lam : ℝ) (n : ℕ) :
    towerRung lam (n + 1) = dk (towerRung lam n) (2 ^ (2 * 5 ^ n)) 5 :=
  layer_step lam 2 n

/-- **The braid ladder at the residue degrees `2·5ⁿ` of the inert prime is the tower's rung at `λ = 3`,
`q = 1`.** -/
theorem braid_layer (n : ℕ) : (braid (2 * 5 ^ n) : ℝ) = dk 3 1 (2 * 5 ^ n) := braid_cast_eq_dk _

/-- At `ℚ(√5)` (`n = 0`): `braid 2 = 3² − 2 = 7` (`towerRung_zero` is `λ² − 4`, the `q = 2` case of `λ² − 2q`). -/
theorem braid_layer_zero : braid (2 * 5 ^ 0) = 3 ^ 2 - 2 := by decide

/-- **One layer up the tower is the ×5 step of the ladder**: `braid (2·5^{n+1}) = dk (braid (2·5ⁿ)) 1 5`, the
shape of `towerRung_succ` with the norm `1^{2·5ⁿ} = 1` in place of `2^{2·5ⁿ}`. -/
theorem braid_layer_succ (n : ℕ) : braid (2 * 5 ^ (n + 1)) = dk (braid (2 * 5 ^ n)) 1 5 := by
  rw [← braid_mul]
  congr 1
  rw [pow_succ]; ring

/-- The rungs as boosts: `dk (2s cosh u) (s²) x = 2 sˣ cosh(xu)` (the hyperbolic form of `IcosianTower.dk_cos`). -/
theorem dk_cosh_aux (s u : ℝ) (x : ℕ) :
    dk (2 * s * Real.cosh u) (s ^ 2) x = 2 * s ^ x * Real.cosh (x * u) ∧
      dk (2 * s * Real.cosh u) (s ^ 2) (x + 1) = 2 * s ^ (x + 1) * Real.cosh ((x + 1 : ℕ) * u) := by
  induction x with
  | zero => exact ⟨by simp [dk], by simp [dk]⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [dk_succ_succ, ih.1, ih.2]
    have hc : Real.cosh ((n + 1 + 1 : ℕ) * u) =
        2 * Real.cosh u * Real.cosh ((n + 1 : ℕ) * u) - Real.cosh (n * u) := by
      have e1 : ((n + 1 + 1 : ℕ) : ℝ) * u = ((n + 1 : ℕ) : ℝ) * u + u := by push_cast; ring
      have e2 : (n : ℝ) * u = ((n + 1 : ℕ) : ℝ) * u - u := by push_cast; ring
      rw [e1, e2, Real.cosh_add, Real.cosh_sub]
      ring
    rw [hc]
    ring

/-- **A rung multiplies the rapidity.** -/
theorem dk_cosh (s u : ℝ) (x : ℕ) : dk (2 * s * Real.cosh u) (s ^ 2) x = 2 * s ^ x * Real.cosh (x * u) :=
  (dk_cosh_aux s u x).1

/-- **The braid ladder is a boost**: `braid n = 2 cosh(2n log φ)`. The Ramanujan rungs are rotations
(`IcosianTower.rung_angle`: `λ² ≤ 4q` gives `2 q^{x/2} cos(xθ)`); here `λ² = 9 > 4 = 4q`. -/
theorem braid_cosh (n : ℕ) : (braid n : ℝ) = 2 * Real.cosh (2 * n * Real.log φ) := by
  rw [← phi_ladder n, Real.cosh_eq]
  have h1 : Real.exp (2 * n * Real.log φ) = φ ^ (2 * n) := by
    rw [show (2 * (n : ℝ) * Real.log φ) = ((2 * n : ℕ) : ℝ) * Real.log φ by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log Real.goldenRatio_pos]
  have h2 : Real.exp (-(2 * n * Real.log φ)) = ϕ ^ (2 * n) := by
    rw [Real.exp_neg, h1, ← inv_pow, ← ϕ_eq_inv]
  rw [h1, h2]; ring

/-- **Every rung `x ≥ 1` of the ladder is outside Ramanujan's bound at `q = 1`**: `(braid x)² > 4·1ˣ`. -/
theorem braid_sq_gt (x : ℕ) (hx : 1 ≤ x) : 4 * (1 : ℝ) ^ x < (braid x : ℝ) ^ 2 := by
  have h1 := phi_pow_le_braid x
  have h2 : φ ^ 2 ≤ φ ^ (2 * x) := pow_le_pow_right₀ Real.one_lt_goldenRatio.le (by omega)
  have h3 : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  have h4 := Real.one_lt_goldenRatio
  have hb : 2 < (braid x : ℝ) := by linarith
  rw [one_pow]; nlinarith

/-! ## 2. `t ↦ dk t 1 k` on `[2, ∞)` -/

/-- The joint induction: for `2 ≤ s ≤ t`, `2 ≤ dₖ(s) ≤ dₖ₊₁(s)` and `0 ≤ dₖ(t) − dₖ(s) ≤ dₖ₊₁(t) − dₖ₊₁(s)`. -/
theorem dk_one_mono_aux {s t : ℝ} (hs : 2 ≤ s) (hst : s ≤ t) (k : ℕ) :
    (2 ≤ dk s 1 k ∧ dk s 1 k ≤ dk s 1 (k + 1)) ∧
      (0 ≤ dk t 1 k - dk s 1 k ∧ dk t 1 k - dk s 1 k ≤ dk t 1 (k + 1) - dk s 1 (k + 1)) := by
  induction k with
  | zero =>
    show (2 ≤ (2 : ℝ) ∧ (2 : ℝ) ≤ s) ∧ (0 ≤ (2 : ℝ) - 2 ∧ (2 : ℝ) - 2 ≤ t - s)
    exact ⟨⟨le_rfl, hs⟩, by norm_num, by linarith⟩
  | succ k ih =>
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ih
    have es : dk s 1 (k + 1 + 1) = s * dk s 1 (k + 1) - 1 * dk s 1 k := dk_succ_succ _ _ _
    have et : dk t 1 (k + 1 + 1) = t * dk t 1 (k + 1) - 1 * dk t 1 k := dk_succ_succ _ _ _
    have hD : 0 ≤ dk s 1 (k + 1) := by linarith
    refine ⟨⟨by linarith, ?_⟩, by linarith, ?_⟩
    · rw [es]
      nlinarith [mul_nonneg (sub_nonneg.2 hs) hD]
    · rw [es, et]
      have hΔ : 0 ≤ dk t 1 (k + 1) - dk s 1 (k + 1) := by linarith
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ t - 2 by linarith) hΔ, mul_nonneg (sub_nonneg.2 hst) hD]

/-- Every rung of `t ≥ 2` at `q = 1` is at least `2`. -/
theorem two_le_dk_one {s : ℝ} (hs : 2 ≤ s) (k : ℕ) : 2 ≤ dk s 1 k := (dk_one_mono_aux hs le_rfl k).1.1

/-- **`t ↦ dk t 1 k` is monotone on `[2, ∞)`**, for every `k`. -/
theorem dk_one_mono {s t : ℝ} (hs : 2 ≤ s) (hst : s ≤ t) (k : ℕ) : dk s 1 k ≤ dk t 1 k := by
  linarith [(dk_one_mono_aux hs hst k).2.1]

/-- The case `k = 5` (the ×5 step): `t ↦ t⁵ − 5t³ + 5t` is monotone on `[2, ∞)`. -/
theorem dk_five_mono {s t : ℝ} (hs : 2 ≤ s) (hst : s ≤ t) :
    s ^ 5 - 5 * s ^ 3 + 5 * s ≤ t ^ 5 - 5 * t ^ 3 + 5 * t := by
  have h := dk_one_mono hs hst 5
  rw [dk_five, dk_five] at h
  linarith

/-- For `k ≥ 1` the increment grows: `t − s ≤ dₖ(t) − dₖ(s)`. -/
theorem dk_one_sub_ge {s t : ℝ} (hs : 2 ≤ s) (hst : s ≤ t) {k : ℕ} (hk : 1 ≤ k) :
    t - s ≤ dk t 1 k - dk s 1 k := by
  induction k, hk using Nat.le_induction with
  | base => exact le_of_eq rfl
  | succ k _ ih => linarith [(dk_one_mono_aux hs hst k).2.2]

/-- `dk 2 1 k = 2`. -/
theorem dk_two_one (k : ℕ) : dk (2 : ℝ) 1 k = 2 := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k ih0 ih1 => rw [dk_succ_succ, ih0, ih1]; ring

/-- **Above `2` every rung `k ≥ 1` is above `2`.** -/
theorem two_lt_dk_one {t : ℝ} (ht : 2 < t) {k : ℕ} (hk : 1 ≤ k) : 2 < dk t 1 k := by
  have h := dk_one_sub_ge (le_refl (2 : ℝ)) ht.le hk
  rw [dk_two_one] at h
  linarith

/-- The doubling of the argument, rung by rung: `δₖ = dₖ(2b) − 2dₖ(b)` has `0 ≤ δₖ₊₁ ≤ δₖ₊₂`. -/
theorem dk_two_mul_aux {b : ℝ} (hb : 2 ≤ b) (k : ℕ) :
    0 ≤ dk (2 * b) 1 (k + 1) - 2 * dk b 1 (k + 1) ∧
      dk (2 * b) 1 (k + 1) - 2 * dk b 1 (k + 1) ≤ dk (2 * b) 1 (k + 2) - 2 * dk b 1 (k + 2) := by
  induction k with
  | zero =>
    have e1 : dk (2 * b) 1 (0 + 1) - 2 * dk b 1 (0 + 1) = 0 := by
      show 2 * b - 2 * b = 0; ring
    have e2 : dk (2 * b) 1 (0 + 2) - 2 * dk b 1 (0 + 2) = 2 * b ^ 2 + 2 := by
      rw [zero_add, dk_two, dk_two]; ring
    rw [e1, e2]
    exact ⟨le_rfl, by positivity⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have eA : dk (2 * b) 1 (k + 1 + 2) = 2 * b * dk (2 * b) 1 (k + 2) - 1 * dk (2 * b) 1 (k + 1) :=
      dk_succ_succ _ _ _
    have eB : dk b 1 (k + 1 + 2) = b * dk b 1 (k + 2) - 1 * dk b 1 (k + 1) := dk_succ_succ _ _ _
    have hA : 2 ≤ dk (2 * b) 1 (k + 2) := two_le_dk_one (by linarith) _
    have e3 : k + 1 + 1 = k + 2 := rfl
    rw [e3]
    refine ⟨by linarith, ?_⟩
    rw [eA, eB]
    have hδ : 0 ≤ dk (2 * b) 1 (k + 2) - 2 * dk b 1 (k + 2) := by linarith
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ b - 2 by linarith) hδ]

/-- **`2 dₖ(b) ≤ dₖ(2b)`** for `b ≥ 2` and `k ≥ 1`. -/
theorem dk_one_two_mul {b : ℝ} (hb : 2 ≤ b) {k : ℕ} (hk : 1 ≤ k) : 2 * dk b 1 k ≤ dk (2 * b) 1 k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  linarith [(dk_two_mul_aux hb j).1]

/-! ## 3. A pair: the ladder variable at the period `kN` is `dk(t, 1, k)` of the one at `N` -/

/-- **For a pair, raising the period by `k` is the rung `k`**: `t(xᵏ, yᵏ) = dk (t(x, y)) 1 k`, `t = s − 2`. -/
theorem pair_rung_pow {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (k : ℕ) :
    KerrOrbits.ladder (x ^ k) (y ^ k) - 2 = dk (KerrOrbits.ladder x y - 2) 1 k := by
  rw [ladder_sub_two (pow_pos hx k) (pow_pos hy k), ladder_sub_two hx hy]
  have hr : x / y * (y / x) = 1 := by
    rw [div_mul_div_comm, mul_comm y x, div_self (mul_pos hx hy).ne']
  have h := pw_eq_dk (x / y) (y / x) k
  rw [hr, show pw (x / y) (y / x) k = (x / y) ^ k + (y / x) ^ k from rfl] at h
  rw [← h, div_pow, div_pow]

/-- **The ×5 step for a pair**: `t(x⁵, y⁵) = t⁵ − 5t³ + 5t`. -/
theorem pair_rung_five {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    KerrOrbits.ladder (x ^ 5) (y ^ 5) - 2 =
      (KerrOrbits.ladder x y - 2) ^ 5 - 5 * (KerrOrbits.ladder x y - 2) ^ 3 + 5 * (KerrOrbits.ladder x y - 2) := by
  rw [pair_rung_pow hx hy 5, dk_five]; ring

/-- **A pair on rung `m` at the period `N` is on rung `mk` at the period `kN`.** -/
theorem pair_rung_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {m : ℕ}
    (h : KerrOrbits.ladder x y - 2 = braid m) (k : ℕ) :
    KerrOrbits.ladder (x ^ k) (y ^ k) - 2 = braid (m * k) := by
  rw [pair_rung_pow hx hy k, h, braid_mul, cast_dk, Int.cast_one]

/-- `BraidTime.pair_rung_double` is the case `k = 2`. -/
theorem pair_rung_double_of_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {m : ℕ}
    (h : KerrOrbits.ladder x y - 2 = braid m) :
    KerrOrbits.ladder (x ^ 2) (y ^ 2) - 2 = braid (2 * m) := by
  rw [pair_rung_mul hx hy h 2, mul_comm]

/-- **A pair on rung `m` at the period `N` is on rung `5ᵉm` at the period `5ᵉN`** (the analogue of
`BraidTime.pair_rung_iterate`). -/
theorem pair_rung_five_iterate {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {m : ℕ}
    (h : KerrOrbits.ladder x y - 2 = braid m) (e : ℕ) :
    KerrOrbits.ladder (x ^ 5 ^ e) (y ^ 5 ^ e) - 2 = braid (5 ^ e * m) := by
  rw [pair_rung_mul hx hy h, mul_comm]

/-! ## 4. The tick of period `k` on their kernel -/

section Kernel

open YangMills.BlockAndCurve YangMills.SliceGaussLaw YangMills.TraceConcentration YangMills.EvenOddTrace
open YangMills.TraceLadder

/-- **The tick of period `k` on their kernel, above the edge of the ladder (open for `k = 5`).** At every coupling
`β ≥ 0`, on every spatial torus, at every time period `N ≥ 1`: if the odd trace at `kN` is positive and the ladder
value at `N` is above the edge `4` (`t = s − 2 > 2`), then `dk(t(N), 1, k) ≤ t(kN)`. For a pair it is an equality
(`pair_rung_pow`). `k = 2` is their tick (`periodTick_two`); the ticks compose (`periodTick_mul`). -/
def PeriodTick (k : ℕ) : Prop :=
  ∀ (G : YM.Gauge) (n : YM.Lattice.Side) (β : ℝ), 0 ≤ β → ∀ N : ℕ, 0 < N →
    0 < wilsonOdd G n β (k * N) → 4 < wilsonLadder G n β N →
      dk (wilsonLadder G n β N - 2) 1 k ≤ wilsonLadder G n β (k * N) - 2

/-- **The same inequality for a finite spectrum (open for `k = 5`).** -/
def FinitePeriodTick (k : ℕ) : Prop :=
  ∀ (d : ℕ) (S : Spectrum (Fin d)) (N : ℕ), 0 < N → 0 < oddTr S (k * N) → 4 < traceLadder S N →
    dk (traceLadder S N - 2) 1 k ≤ traceLadder S (k * N) - 2

/-- **Their tick is the tick of period 2** (`BlockAndCurve.wilson_tick`), with no condition on the ladder value. -/
theorem periodTick_two : PeriodTick 2 := by
  intro G n β hβ N hN hO _
  have h := wilson_tick (G := G) (n := n) hβ hN hO
  rw [dk_two]
  linarith

theorem periodTick_one : PeriodTick 1 := by
  intro G n β _ N _ _ _
  rw [one_mul]
  exact le_rfl

lemma sum_pow_le_pow_sum {ι : Type*} (T : Finset ι) (b : ι → ℝ) (hb : ∀ i ∈ T, 0 ≤ b i) (j : ℕ) :
    ∑ i ∈ T, b i ^ (j + 1) ≤ (∑ i ∈ T, b i) ^ (j + 1) := by
  calc ∑ i ∈ T, b i ^ (j + 1) ≤ ∑ i ∈ T, b i * (∑ l ∈ T, b l) ^ j := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hb i hi) (Finset.single_le_sum hb hi) j) (hb i hi)
    _ = (∑ i ∈ T, b i) ^ (j + 1) := by rw [← Finset.sum_mul, pow_succ']

/-- **The odd trace at the period `(j + 1)N` is at most `2ʲ O(N)^{j+1}`**, for a finite spectrum. -/
theorem oddTr_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Spectrum ι) (j N : ℕ) :
    oddTr S ((j + 1) * N) ≤ 2 ^ j * oddTr S N ^ (j + 1) := by
  have hb : ∀ i l, 0 ≤ S.lam i ^ N * S.lam l ^ N :=
    fun i l => mul_nonneg (pow_nonneg (S.nonneg i) N) (pow_nonneg (S.nonneg l) N)
  have e : ∀ i l, S.lam i ^ ((j + 1) * N) * S.lam l ^ ((j + 1) * N) = (S.lam i ^ N * S.lam l ^ N) ^ (j + 1) := by
    intro i l
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm N (j + 1)]
  have hA : 2 * oddTr S ((j + 1) * N) =
      ∑ i, ∑ l ∈ Finset.univ.erase i, (S.lam i ^ N * S.lam l ^ N) ^ (j + 1) := by
    rw [oddTr_eq]; simp_rw [e]; ring
  have hB : 2 * oddTr S N = ∑ i, ∑ l ∈ Finset.univ.erase i, S.lam i ^ N * S.lam l ^ N := by
    rw [oddTr_eq]; ring
  have h1 : ∑ i, ∑ l ∈ Finset.univ.erase i, (S.lam i ^ N * S.lam l ^ N) ^ (j + 1)
      ≤ ∑ i, (∑ l ∈ Finset.univ.erase i, S.lam i ^ N * S.lam l ^ N) ^ (j + 1) :=
    Finset.sum_le_sum fun i _ => sum_pow_le_pow_sum _ _ (fun l _ => hb i l) j
  have h2 : ∑ i, (∑ l ∈ Finset.univ.erase i, S.lam i ^ N * S.lam l ^ N) ^ (j + 1)
      ≤ (∑ i, ∑ l ∈ Finset.univ.erase i, S.lam i ^ N * S.lam l ^ N) ^ (j + 1) :=
    sum_pow_le_pow_sum _ _ (fun i _ => Finset.sum_nonneg fun l _ => hb i l) j
  have key : 2 * oddTr S ((j + 1) * N) ≤ (2 * oddTr S N) ^ (j + 1) := by
    rw [hA, hB]; exact h1.trans h2
  have e2 : (2 * oddTr S N) ^ (j + 1) = 2 * (2 ^ j * oddTr S N ^ (j + 1)) := by
    rw [mul_pow, pow_succ]; ring
  linarith

variable {G : YM.Gauge} {n : YM.Lattice.Side}

/-- **On their kernel**: `O((j + 1)N) ≤ 2ʲ O(N)^{j+1}`, the limit of `oddTr_mul_le`. -/
theorem wilsonOdd_mul_le {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) (j : ℕ) :
    wilsonOdd G n β ((j + 1) * N) ≤ 2 ^ j * wilsonOdd G n β N ^ (j + 1) := by
  obtain ⟨d, S, hS⟩ := slice_spectrum (G := G) (n := n) YM.timeAxis β hβ
  exact le_of_tendsto_of_tendsto' (tendsto_oddTr hS (Nat.mul_pos (Nat.succ_pos j) hN))
    (((tendsto_oddTr hS hN).pow (j + 1)).const_mul _) fun i => oddTr_mul_le (S i) j N

/-- **A positive odd trace at `kN` gives a positive odd trace at `N`** on their kernel. -/
theorem wilsonOdd_pos_of_mul {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : 1 ≤ k)
    (hO : 0 < wilsonOdd G n β (k * N)) : 0 < wilsonOdd G n β N := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hle := wilsonOdd_mul_le (G := G) (n := n) hβ hN j
  have h0 := wilsonOdd_nonneg (G := G) (n := n) hβ hN
  rcases h0.lt_or_eq with h | h
  · exact h
  · rw [← h, zero_pow (Nat.succ_ne_zero j), mul_zero] at hle; linarith

/-- **The ticks compose**: ticks of periods `j` and `k` give the tick of period `jk` (`dk_comp`, `dk_one_mono`). -/
theorem periodTick_mul {j k : ℕ} (hj : PeriodTick j) (hk : PeriodTick k) (hj1 : 1 ≤ j) (hk1 : 1 ≤ k) :
    PeriodTick (j * k) := by
  intro G n β hβ N hN hO h4
  have eN : j * k * N = k * (j * N) := by ring
  rw [eN] at hO ⊢
  have hjN : 0 < j * N := Nat.mul_pos (by omega) hN
  have hOj : 0 < wilsonOdd G n β (j * N) := wilsonOdd_pos_of_mul hβ hjN hk1 hO
  have h1 := hj G n β hβ N hN hOj h4
  have ht : 2 < wilsonLadder G n β N - 2 := by linarith
  have hdj : 2 < dk (wilsonLadder G n β N - 2) 1 j := two_lt_dk_one ht hj1
  have h4' : 4 < wilsonLadder G n β (j * N) := by linarith
  have h2 := hk G n β hβ (j * N) hjN hO h4'
  have h3 : dk (dk (wilsonLadder G n β N - 2) 1 j) 1 k ≤ dk (wilsonLadder G n β (j * N) - 2) 1 k :=
    dk_one_mono hdj.le h1 k
  have e := dk_comp (wilsonLadder G n β N - 2) 1 j k
  rw [one_pow] at e
  rw [← e]
  linarith

theorem periodTick_pow {k : ℕ} (h : PeriodTick k) (hk : 1 ≤ k) (e : ℕ) : PeriodTick (k ^ e) := by
  induction e with
  | zero => rw [pow_zero]; exact periodTick_one
  | succ e ih => rw [pow_succ]; exact periodTick_mul ih h (Nat.one_le_pow _ _ (by omega)) hk

/-- **Their kernel ticks at every period `2ᵃ`**, above the edge. -/
theorem periodTick_two_pow (a : ℕ) : PeriodTick (2 ^ a) := periodTick_pow periodTick_two (by norm_num) a

/-- **With the tick of period 5, every period `2ᵃ5ᵇ`.** -/
theorem periodTick_two_pow_five_pow (h5 : PeriodTick 5) (a b : ℕ) : PeriodTick (2 ^ a * 5 ^ b) :=
  periodTick_mul (periodTick_two_pow a) (periodTick_pow h5 (by norm_num) b)
    (Nat.one_le_pow _ _ (by norm_num)) (Nat.one_le_pow _ _ (by norm_num))

/-- A rung is continuous in its argument. -/
theorem tendsto_dk {α : Type*} {l : Filter α} {f : α → ℝ} {a : ℝ} (hf : Tendsto f l (𝓝 a)) (q : ℝ) (k : ℕ) :
    Tendsto (fun x => dk (f x) q k) l (𝓝 (dk a q k)) := by
  induction k using Nat.twoStepInduction with
  | zero => show Tendsto (fun _ => (2 : ℝ)) l (𝓝 2); exact tendsto_const_nhds
  | one => show Tendsto (fun x => f x) l (𝓝 a); exact hf
  | more k ih0 ih1 =>
    simp only [dk_succ_succ]
    exact (hf.mul ih1).sub (ih0.const_mul q)

/-- **The tick on their kernel from the tick on finite spectra**: their partition functions are limits of finite
spectra (`SliceGaussLaw.slice_spectrum`), and the tick passes to the limit (as `wilson_tick` does). -/
theorem periodTick_of_finite {k : ℕ} (hk : 1 ≤ k) (h : FinitePeriodTick k) : PeriodTick k := by
  intro G n β hβ N hN hO h4
  obtain ⟨d, S, hS⟩ := slice_spectrum (G := G) (n := n) YM.timeAxis β hβ
  have hkN : 0 < k * N := Nat.mul_pos (by omega) hN
  have hON : 0 < wilsonOdd G n β N := wilsonOdd_pos_of_mul hβ hN hk hO
  have hL : ∀ M, 0 < M → 0 < wilsonOdd G n β M →
      Tendsto (fun j => traceLadder (S j) M) atTop (𝓝 (wilsonLadder G n β M)) := fun M hM hOM =>
    ((hS M hM).pow 2).div (tendsto_oddTr hS hM) hOM.ne'
  have h1 := hL N hN hON
  have h2 := hL (k * N) hkN hO
  have hev1 : ∀ᶠ j in atTop, 4 < traceLadder (S j) N := h1.eventually (lt_mem_nhds h4)
  have hev2 : ∀ᶠ j in atTop, 0 < oddTr (S j) (k * N) := (tendsto_oddTr hS hkN).eventually (lt_mem_nhds hO)
  exact le_of_tendsto_of_tendsto (tendsto_dk (h1.sub_const 2) 1 k) (h2.sub_const 2)
    ((hev1.and hev2).mono fun j hj => h (d j) (S j) N hN hj.2 hj.1)

/-- **For two positive eigenvalues the finite tick is an equality**, at every period `k`. -/
theorem finiteTick_pair (S : Spectrum (Fin 2)) (h0 : 0 < S.lam 0) (h1 : 0 < S.lam 1) (N k : ℕ) :
    traceLadder S (k * N) - 2 = dk (traceLadder S N - 2) 1 k := by
  rw [traceLadder_pair, traceLadder_pair, ← pair_rung_pow (pow_pos h0 N) (pow_pos h1 N) k, ← pow_mul,
    ← pow_mul, mul_comm N k]

/-- Four equal eigenvalues. -/
def fourEqual : Spectrum (Fin 4) where
  lam := fun _ => 1
  nonneg := fun _ => zero_le_one
  top := 0
  top_pos := one_pos
  le_top := fun _ => le_rfl

/-- Five equal eigenvalues. -/
def fiveEqual : Spectrum (Fin 5) where
  lam := fun _ => 1
  nonneg := fun _ => zero_le_one
  top := 0
  top_pos := one_pos
  le_top := fun _ => le_rfl

/-- **Without the edge the tick of period 5 is false for a finite spectrum**: four equal eigenvalues have
`t = 2/3` at every period, and `dk(2/3, 1, 5) = 482/243 > 2/3`. -/
theorem not_tick_five_below_edge : ¬ ∀ (d : ℕ) (S : Spectrum (Fin d)) (N : ℕ), 0 < N → 0 < oddTr S (5 * N) →
    dk (traceLadder S N - 2) 1 5 ≤ traceLadder S (5 * N) - 2 := by
  intro h
  have hc : ∀ M, traceLadder fourEqual M = 8 / 3 := by
    intro M
    rw [traceLadder_const fourEqual M (fun _ => rfl) (by simp)]
    simp only [Fintype.card_fin]
    norm_num
  have hO : 0 < oddTr fourEqual (5 * 1) :=
    oddTr_pos fourEqual (5 * 1) (j := 1) (by decide) (by show (0 : ℝ) < 1; exact one_pos)
  have h' := h 4 fourEqual 1 one_pos hO
  rw [hc, hc, dk_five] at h'
  norm_num at h'

/-- **Without the edge the tick of period 4 is false for a finite spectrum**: five equal eigenvalues, `t = 1/2`,
`dk(1/2, 1, 4) = 17/16`. Above the edge the tick of period 4 on their kernel is a theorem (`periodTick_two_pow 2`):
the edge is what lets the ticks compose. -/
theorem not_tick_four_below_edge : ¬ ∀ (d : ℕ) (S : Spectrum (Fin d)) (N : ℕ), 0 < N → 0 < oddTr S (4 * N) →
    dk (traceLadder S N - 2) 1 4 ≤ traceLadder S (4 * N) - 2 := by
  intro h
  have hc : ∀ M, traceLadder fiveEqual M = 5 / 2 := by
    intro M
    rw [traceLadder_const fiveEqual M (fun _ => rfl) (by simp)]
    simp only [Fintype.card_fin]
    norm_num
  have hO : 0 < oddTr fiveEqual (4 * 1) :=
    oddTr_pos fiveEqual (4 * 1) (j := 1) (by decide) (by show (0 : ℝ) < 1; exact one_pos)
  have h' := h 5 fiveEqual 1 one_pos hO
  rw [hc, hc, dk_four] at h'
  norm_num at h'

end Kernel

/-! ## 5. The door: a rung carried up the `k`-adic periods to the cube -/

section Door

open YangMills.TwoComponent YangMills.SO3Defect YangMills.BlockAndCurve

/-- **The rung carried up `e` ticks of period `k`**: with the tick of period `k`, `2 braid m ≤ t(N₀)` gives
`2 braid (kᵉm) ≤ t(kᵉN₀)`. -/
theorem wilson_rung_tower {k : ℕ} (hT : PeriodTick k) (hk : 1 ≤ k) {G : YM.Gauge} {n : YM.Lattice.Side}
    {β : ℝ} (hβ : 0 ≤ β) {N₀ : ℕ} (hN : 0 < N₀) {m : ℕ}
    (h : 2 * (braid m : ℝ) ≤ wilsonLadder G n β N₀ - 2) (e : ℕ) :
    0 < wilsonOdd G n β (k ^ e * N₀) → 2 * (braid (k ^ e * m) : ℝ) ≤ wilsonLadder G n β (k ^ e * N₀) - 2 := by
  induction e with
  | zero => intro _; simpa using h
  | succ e ih =>
    intro hO
    have eN : k ^ (e + 1) * N₀ = k * (k ^ e * N₀) := by rw [pow_succ]; ring
    have em : k ^ (e + 1) * m = k ^ e * m * k := by rw [pow_succ]; ring
    rw [eN] at hO ⊢
    rw [em]
    have hpos : 0 < k ^ e * N₀ := Nat.mul_pos (pow_pos (by omega) e) hN
    have ih' := ih (wilsonOdd_pos_of_mul hβ hpos hk hO)
    have hb := two_le_braid (k ^ e * m)
    have h4 : 4 < wilsonLadder G n β (k ^ e * N₀) := by linarith
    have htick := hT G n β hβ _ hpos hO h4
    have h1 := dk_one_mono (show (2 : ℝ) ≤ 2 * (braid (k ^ e * m) : ℝ) by linarith) ih' k
    have h2 := dk_one_two_mul hb hk
    rw [braid_mul, cast_dk, Int.cast_one]
    linarith

/-- **The time defect up the `k`-adic periods**: then the defect at `kᵉN₀` is at most `2 φ^{−2kᵉm}`. -/
theorem wilson_defect_tower {k : ℕ} (hT : PeriodTick k) (hk : 1 ≤ k) {G : YM.Gauge} {n : YM.Lattice.Side}
    {β : ℝ} (hβ : 0 ≤ β) {N₀ : ℕ} (hN : 0 < N₀) {m : ℕ}
    (h : 2 * (braid m : ℝ) ≤ wilsonLadder G n β N₀ - 2) (e : ℕ) (hO : 0 < wilsonOdd G n β (k ^ e * N₀)) :
    SliceDoubling.defect (G := G) (n := n) YM.timeAxis β (k ^ e * N₀) ≤ 2 * ϕ ^ (2 * (k ^ e * m)) := by
  have hr := wilson_rung_tower hT hk hβ hN h e hO
  have hb := two_le_braid (k ^ e * m)
  have hpos : 0 < k ^ e * N₀ := Nat.mul_pos (pow_pos (by omega) e) hN
  exact (wilson_defect_le_of_rung hβ hpos hO (by linarith)).trans (two_div_braid_le _)

/-- **The rung of `SO(3) ⊕ 1₄` at a `k`-adic divisor of the cube (open).** Some `c > 0` with, at all large lattices
of the order: `β ≥ 0`, the odd trace at the cube positive, and the side `n = kᵉN₀` with
`2 braid m ≤ t(N₀)` and `c P ≤ kᵉm`. For `e = 0` it is `SOBraidRungAt` (`soRungTowerAt_of_braidRung`). -/
def SORungTowerAt (k : ℕ) (C : YM.Family G₂) (o : YM.Extraction.Order) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in o.fuse, 0 ≤ C.beta x.1 x.2 ∧
    0 < wilsonOdd SO (C.side x.1 x.2) (C.beta x.1 x.2) (C.side x.1 x.2).val ∧
    ∃ e N₀ m : ℕ, 0 < N₀ ∧ (C.side x.1 x.2).val = k ^ e * N₀ ∧
      c * (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) ≤ ((k ^ e * m : ℕ) : ℝ) ∧
      2 * (braid m : ℝ) ≤ wilsonLadder SO (C.side x.1 x.2) (C.beta x.1 x.2) N₀ - 2

/-- `SOBraidRungAt` is the case `e = 0`. -/
theorem soRungTowerAt_of_braidRung (k : ℕ) {C : YM.Family G₂} {o : YM.Extraction.Order}
    (h : SOBraidRungAt C o) : SORungTowerAt k C o := by
  obtain ⟨c, hc, hev⟩ := h
  refine ⟨c, hc, hev.mono fun x hx => ?_⟩
  obtain ⟨hβ, hO, m, hm, hr⟩ := hx
  exact ⟨hβ, hO, 0, (C.side x.1 x.2).val, m, (C.side x.1 x.2).pos, by simp, by simpa using hm, hr⟩

/-- **The door through the `k`-adic periods**: with the tick of period `k`, `SORungTowerAt k` gives
`SOBraidRungAt`. -/
theorem soBraidRungAt_of_tower {k : ℕ} (hT : PeriodTick k) (hk : 1 ≤ k) {C : YM.Family G₂}
    {o : YM.Extraction.Order} (h : SORungTowerAt k C o) : SOBraidRungAt C o := by
  obtain ⟨c, hc, hev⟩ := h
  refine ⟨c, hc, hev.mono fun x hx => ?_⟩
  obtain ⟨hβ, hO, e, N₀, m, hN₀, hside, hm, hr⟩ := hx
  refine ⟨hβ, hO, k ^ e * m, hm, ?_⟩
  have hO' : 0 < wilsonOdd SO (C.side x.1 x.2) (C.beta x.1 x.2) (k ^ e * N₀) := by rw [← hside]; exact hO
  rw [hside]
  exact wilson_rung_tower hT hk hβ hN₀ hr e hO'

/-- **The dyadic door, with no new input**: their tick carries a rung at `n/2ᵉ` to the cube. -/
theorem soBraidRungAt_of_dyadic {C : YM.Family G₂} {o : YM.Extraction.Order} (h : SORungTowerAt 2 C o) :
    SOBraidRungAt C o :=
  soBraidRungAt_of_tower periodTick_two (by norm_num) h

/-- **The quinary door**: with the tick of period 5, a rung at `n/5ᵉ` is carried to the cube. -/
theorem soBraidRungAt_of_quinary (hT : PeriodTick 5) {C : YM.Family G₂} {o : YM.Extraction.Order}
    (h : SORungTowerAt 5 C o) : SOBraidRungAt C o :=
  soBraidRungAt_of_tower hT (by norm_num) h

/-- **The terminal at `SO(3) × ℤ/2` through the quinary door**, from the tick of period 5 on finite spectra. -/
theorem jointExistenceWithGapAt₂_of_quinary (hT : FinitePeriodTick 5)
    (h : ∀ C : YM.Family G₂, C.Makes → C.path.levels.clock.kernel.penalty = 1 →
      ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S → SORungTowerAt 5 C o) :
    ConnectedStart.JointExistenceWithGapAt gauge₂ :=
  jointExistenceWithGapAt₂_of_braidRung fun C hm hp o S F =>
    soBraidRungAt_of_quinary (periodTick_of_finite (by norm_num) hT) (h C hm hp o S F)

/-- **The terminal at `SO(3) × ℤ/2` through the dyadic door**, with no input beyond the rung at a dyadic divisor. -/
theorem jointExistenceWithGapAt₂_of_dyadic
    (h : ∀ C : YM.Family G₂, C.Makes → C.path.levels.clock.kernel.penalty = 1 →
      ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S → SORungTowerAt 2 C o) :
    ConnectedStart.JointExistenceWithGapAt gauge₂ :=
  jointExistenceWithGapAt₂_of_braidRung fun C hm hp o S F => soBraidRungAt_of_dyadic (h C hm hp o S F)

end Door

end YangMills.IcosianLadder
