import YMGap.BraidLadder
import YMGap.BlockAndCurve
import YMGap.LossContraction
import YMGap.SO3Defect
import YMGap.CycleDoor
import YMGap.HeckeStep

/-!
# The braid ladder against the time steps of the project: where `φ⁻ⁿ` is a theorem and where it is a unit (2026-11-20)

## Where it comes from

Tom, 2026-11-20, on the time defect: "its just just pure phi^-4 it could within a certain window dimensions be
Phi^n"; then: the exponent is not fixed, it is "depending on the compression". `YMGap/BraidLadder.lean` proves the
thesis's ladder `braid n = φ^{2n} + φ^{−2n} = 2, 3, 7, 18, 47, …` on the golden element `G` of `E₈`
(`gold_ladder`, `gold_pow_fold_coord`, `gold_pow_twin_coord`) and says in its header that no time step of the
submission is shown to act as a power of `G`. This file tests five ties between that ladder and the time steps of
the project, for general `n`:

* their kernel's doubling of the time period (`BlockAndCurve.wilson_tick`, `CubicClock.tick_le`,
  `TraceLadder.ladder_sq`, `SliceDoubling.defect`, `SO3Defect.SOTimeDefectAt`);
* the class walk at level 167 on its flip-odd plane (`Flip167.golden_two`, `golden_three`, `H4Fold.hecke167_golden`);
* the chamber's transfer step (`BlockContraction.ContractsAt`, `HeckeStep.exists_isHeckeStep_iff`,
  `KreinPencil.contractsAt_level`);
* the compression of a word's loss (`LossContraction`: `Hierarchy.wordCompression`, `MixedCompressionRate`,
  `mixedCompressionRate_iff`, `WordLossContraction`);
* the fold of `E₈` (`gold_pow_fold_coord`, `gold_pow_twin_coord`).

## What is here

**1. The ladder is the doubling orbit of the tick.** `braid_double`: `braid (2n) = (braid n)² − 2`;
`braid_triple`: `braid (3n) = (braid n)³ − 3 braid n`; `two_le_braid`, `phi_pow_le_braid`. For a pair of
eigenvalues `x, y > 0` the variable is `t = s − 2 = x/y + y/x` (`ladder_sub_two`), and
**`pair_on_rung_iff`**: `t = braid m` exactly when `x/y = φ^{±2m}`. **`pair_rung_double`**,
**`pair_rung_iterate`**: a pair on rung `m` at the period `N` is on rung `2ᵏm` at the period `2ᵏN` (equality:
`TraceLadder.ladder_sq` is `t ↦ t² − 2`). So in the variable `t` the braid ladder's subsequence `m, 2m, 4m, …` is an
orbit of the map `t ↦ t² − 2` that their tick bounds, and a point on the ladder is a pair whose ratio over the period
is an even power of `φ`.

**2. On their kernel the orbit is a lower bound.** **`wilson_rung_double`**, **`wilson_rung_iterate`**: if the ladder
value of the Wilson partition functions in time, minus two, is at least `braid m` at the period `N`, it is at least
`braid (2ᵏm)` at the period `2ᵏN`, at every `β ≥ 0` and on every spatial torus. **`wilson_defect_eq_log`**: the time
defect is `log(1 + 2/t)`. **`wilson_defect_iterate`**: then the time defect at the period `2ᵏN` is at most
`2 ϕ^{2^{k+1} m} = 2 φ^{−2^{k+1}m}`. **`wilson_tick_eq_iff`**: the tick is an equality exactly when
`O(2N) = O(N)²`. For a finite spectrum, **`oddTr_double_lt`** and **`tick_lt_of_three`**: with three positive
eigenvalues the tick is strict, so equality forces at most two positive eigenvalues: a single pair, which is then
on a rung exactly when its ratio is a power of `φ` (part 1).

**3. The door at `SO(3) ⊕ 1₄`.** `SOBraidRungAt C o`: some `c > 0` with, at all large lattices of the order,
`2 · braid m ≤ t` at the cube for some `m ≥ c P` (`P` the physical period). **`soTimeDefectAt_of_braidRung`**:
it gives `SO3Defect.SOTimeDefectAt C o` with `Δ = 2c log φ`; **`jointExistenceWithGapAt₂_of_braidRung`**: with the
`ℤ/2` cycle input of `CycleDoor` it gives the terminal at `SO(3) × ℤ/2`. **This is the time defect restated in rungs**
(`wilson_defect_eq_log` is a bijection between `t` and the defect); it is a door, not progress on its input.

**4. The class walk at 167: the factor of `n` half-steps is exact.** On the flip-odd plane, with `P` the averaged
half-step of norm `q` and `B = (q + 1) P`: **`walk167_two_closed`**, **`walk167_three_closed`**:
`(ϕ + φ) Bᵏ u = ϕᵏ (Bu + φu) + (−φ)ᵏ (ϕu − Bu)` for every `k` (`ϕ + φ = √5`), so
`n` half-steps multiply the golden part by `ϕⁿ = φ⁻ⁿ` and the conjugate part by `(−φ)ⁿ`. **`walk167_two_braid`**,
**`walk167_three_braid`**: `B^{m+4n}u + B^m u = braid n · B^{m+2n}u`, which is `B^{2n} + B^{−2n} = braid n` on the
plane, written without the inverse. Against the pole: **`golden_lt_ramanujan`**: `φ/(q + 1) < 2√q/(q + 1)`
(`heckeFactor`) for `q ≥ 1`. The compression of the normalised half-step, in nats, is `log(q + 1) + log φ` on the
golden part and `log(q + 1) − log φ` on the conjugate part (`compression167_golden`, `compression167_conj`), and
**`not_rung_of_pole`**: for no integer `j` is `log(q + 1) ± log φ = j log φ` (`zpow_goldenRatio_ne_nat`: `φʲ` is
never an integer `≥ 2`). So against the pole the compression per half-step is not a whole number of golden rungs.

**5. `φ⁻ⁿ` at some time, and `φ⁻ⁿ` as a compression.** **`contractsAt_golden`**,
**`exists_golden_iff`**: a transfer step with a gap contracts by `ϕⁿ` over the time `ℓ · n log φ/(−log w)`, so
"contracts by `φ⁻ⁿ` at some time" is exactly "there is a gap", for every `n ≥ 1` (the analogue of
`exists_isHeckeStep_iff`). **`golden_contraction_iff_compression`**: a loss contraction by `φ^{−n}` over the step `s`
is a compression rate `Δ` with `Δ s = n log φ` (real `n`); **`goldenWordLossContraction_iff`**: the real-exponent
form `GoldenWordLossContraction` is `WordLossContraction`; **`wordLossContraction_of_natGolden`**: a natural exponent
`n ≥ 1` gives it. **These are changes of unit**: the exponent `n` is `−log κ / log φ` and carries no content.
**`gold_pow_squeeze`**, **`gold_pow_fold_log`**, **`gold_pow_twin_log`**: on `E₈`, `k` rungs of `G` compress every
fold coordinate by exactly `k log φ` nats and stretch every twin coordinate by the same amount; the product of a fold
and a twin coordinate is conserved in absolute value.

## What this settles and what it does not

Settled. In the ladder variable `t = s − 2` the braid ladder is an orbit of the doubling map `t ↦ t² − 2`
(`braid_double`), the map that their kernel's tick bounds from below; a pair lies on the orbit exactly when its ratio
over the period is `φ^{±2m}`; their kernel, once at or above a rung, stays at or above the doubled rungs at the
doubled periods; equality in the tick for a finite spectrum is a single pair. On the class walk at 167 (reading A of
the time step) the golden factors are exact: `n` half-steps give `φ⁻ⁿ` and `(−φ)ⁿ` for every `n`, and the braid
ladder holds for `B^{2n}`. On their transfer step and on the word's loss, `φ⁻ⁿ` "at some time" or "for some
compression" is the gap restated: the exponent fixes the unit of time.

Not settled. No theorem places their kernel on a rung: `SOBraidRungAt` is open and is the time defect restated.
Equality in the tick on their kernel is not decided here: the kernel's traces are limits of finite spectra
(`SliceGaussLaw.slice_spectrum`) and the strict inequality of each approximant does not pass to the limit. The class
walk's half-step is not a step of their theory: no map from the states of their transfer (or of a sector of it:
`SectorBrick`, the cube-invariant sector, `ClassTimeModel`) to the fifteen classes at 167 or to `E₈` exists in the
project (`HeckeStep.contractsAt_of_intertwiner` has no instance with a lattice-built `J`), so part 4 is about the
classes only. Against the pole `q + 1` the half-step's compression is not a multiple of `log φ` (part 4). Parts 1–2
and 4–5 are not on a route to the terminal; part 3 is a door whose input is the open time defect.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.BraidTime

open YangMills.BraidLadder YangMills.H4Fold
open scoped goldenRatio

/-! ## 0. Golden numbers -/

lemma ϕ_pos : 0 < ϕ := by unfold ϕ; linarith [Real.one_lt_goldenRatio]

lemma ϕ_eq_inv : ϕ = φ⁻¹ := eq_inv_of_mul_eq_one_left ϕ_mul_φ

lemma ϕ_lt_one : ϕ < 1 := by unfold ϕ; linarith [Real.goldenRatio_lt_two]

lemma log_ϕ : Real.log ϕ = -Real.log φ := by rw [ϕ_eq_inv, Real.log_inv]

lemma pp_one (k : ℕ) : ϕ ^ k * φ ^ k = 1 := by rw [← mul_pow, ϕ_mul_φ, one_pow]

/-- **`φ⁻ⁿ` in nats**: `ϕⁿ = e^{−n log φ}`. -/
theorem ϕ_pow_eq_exp (n : ℕ) : ϕ ^ n = Real.exp (-((n : ℝ) * Real.log φ)) := by
  rw [← Real.exp_log (pow_pos ϕ_pos n), Real.log_pow, log_ϕ]
  ring_nf

lemma log_φ_pos : 0 < Real.log φ := Real.log_pos Real.one_lt_goldenRatio

lemma ϕ_unit : ϕ ^ 2 + ϕ = 1 := (golden_unit_roots ϕ).2 (Or.inl rfl)

lemma negφ_unit : (-φ) ^ 2 + -φ = 1 := (golden_unit_roots (-φ)).2 (Or.inr rfl)

/-! ## 1. The ladder is the doubling orbit of the tick -/

/-- **Doubling the rung is the map `t ↦ t² − 2`**: `braid (2n) = (braid n)² − 2` (`3 → 7 → 47`). -/
theorem braid_double (n : ℕ) : braid (2 * n) = braid n ^ 2 - 2 := by
  have h1 := phi_ladder (2 * n)
  have h2 := phi_ladder n
  have hp := pp_one (2 * n)
  have e : ((braid (2 * n) : ℤ) : ℝ) = ((braid n ^ 2 - 2 : ℤ) : ℝ) := by
    push_cast
    rw [← h1, ← h2, show 2 * (2 * n) = 2 * n * 2 by ring, pow_mul, pow_mul]
    linear_combination (-2) * hp
  exact_mod_cast e

/-- **Tripling the rung is the map `t ↦ t³ − 3t`**: `braid (3n) = (braid n)³ − 3 braid n` (the tripled period of
`TraceLadder.ladder_cube`, `s ↦ s (s − 3)²`, in `t = s − 2`). -/
theorem braid_triple (n : ℕ) : braid (3 * n) = braid n ^ 3 - 3 * braid n := by
  have h1 := phi_ladder (3 * n)
  have h2 := phi_ladder n
  have hp := pp_one (2 * n)
  have e : ((braid (3 * n) : ℤ) : ℝ) = ((braid n ^ 3 - 3 * braid n : ℤ) : ℝ) := by
    push_cast
    rw [← h1, ← h2, show 2 * (3 * n) = 2 * n * 3 by ring, pow_mul, pow_mul]
    linear_combination (-3 * (ϕ ^ (2 * n) + φ ^ (2 * n))) * hp
  exact_mod_cast e

/-- Every rung is at least `2`. -/
theorem two_le_braid (m : ℕ) : (2 : ℝ) ≤ braid m := by
  rw [← phi_ladder m]
  have hp := pp_one (2 * m)
  nlinarith [sq_nonneg (ϕ ^ (2 * m) - φ ^ (2 * m)), pow_pos ϕ_pos (2 * m),
    pow_pos Real.goldenRatio_pos (2 * m)]

/-- Rung `m` is at least `φ^{2m}`. -/
theorem phi_pow_le_braid (m : ℕ) : φ ^ (2 * m) ≤ braid m := by
  rw [← phi_ladder m]
  linarith [pow_pos ϕ_pos (2 * m)]

/-- The ladder variable of a pair: `s − 2 = x/y + y/x`. -/
theorem ladder_sub_two {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    KerrOrbits.ladder x y - 2 = x / y + y / x := by
  unfold KerrOrbits.ladder
  field_simp
  ring

/-- **A pair is on rung `m` exactly when its ratio is `φ^{±2m}`.** -/
theorem pair_on_rung_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (m : ℕ) :
    KerrOrbits.ladder x y - 2 = braid m ↔ x / y = φ ^ (2 * m) ∨ x / y = ϕ ^ (2 * m) := by
  rw [ladder_sub_two hx hy, ← phi_ladder m]
  have hr : 0 < x / y := div_pos hx hy
  have hyx : y / x = (x / y)⁻¹ := (inv_div x y).symm
  rw [hyx]
  have hA : (φ ^ (2 * m))⁻¹ = ϕ ^ (2 * m) := by rw [← inv_pow, ← ϕ_eq_inv]
  have hB : (ϕ ^ (2 * m))⁻¹ = φ ^ (2 * m) := by rw [← inv_pow, ϕ_eq_inv, inv_inv]
  constructor
  · intro h
    have h2 : x / y * (x / y) + 1 = (ϕ ^ (2 * m) + φ ^ (2 * m)) * (x / y) := by
      have := congrArg (· * (x / y)) h
      rw [add_mul, inv_mul_cancel₀ hr.ne'] at this
      linarith
    have hp := pp_one (2 * m)
    have h0 : (x / y - φ ^ (2 * m)) * (x / y - ϕ ^ (2 * m)) = 0 := by linear_combination h2 + hp
    rcases mul_eq_zero.mp h0 with h3 | h3
    · exact Or.inl (sub_eq_zero.mp h3)
    · exact Or.inr (sub_eq_zero.mp h3)
  · rintro (h | h) <;> rw [h]
    · rw [hA]; ring
    · rw [hB]

/-- **Doubling the period of a pair doubles its rung.** -/
theorem pair_rung_double {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {m : ℕ}
    (h : KerrOrbits.ladder x y - 2 = braid m) :
    KerrOrbits.ladder (x ^ 2) (y ^ 2) - 2 = braid (2 * m) := by
  rw [TraceLadder.ladder_sq hx.ne' hy.ne', braid_double, h]
  push_cast
  ring

/-- **The pair's doubling orbit is the braid subsequence `m, 2m, 4m, …`**: a pair on rung `m` at the period `N` is on
rung `2ᵏm` at the period `2ᵏN`. -/
theorem pair_rung_iterate {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {m : ℕ}
    (h : KerrOrbits.ladder x y - 2 = braid m) (k : ℕ) :
    KerrOrbits.ladder (x ^ 2 ^ k) (y ^ 2 ^ k) - 2 = braid (2 ^ k * m) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have e1 : x ^ 2 ^ (k + 1) = (x ^ 2 ^ k) ^ 2 := by rw [pow_succ, pow_mul]
    have e2 : y ^ 2 ^ (k + 1) = (y ^ 2 ^ k) ^ 2 := by rw [pow_succ, pow_mul]
    rw [e1, e2, pair_rung_double (pow_pos hx _) (pow_pos hy _) ih, pow_succ, mul_comm (2 ^ k) 2, mul_assoc]

/-! ## 2. On their kernel the orbit is a lower bound -/

section Wilson

open YangMills.BlockAndCurve YangMills.SliceGaussLaw

variable {G : YM.Gauge} {n : YM.Lattice.Side}

lemma wilsonOdd_pos_of_double {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) (hO : 0 < wilsonOdd G n β (2 * N)) :
    0 < wilsonOdd G n β N := by
  have hle := wilsonOdd_double_le (G := G) (n := n) hβ hN
  have h0 := wilsonOdd_nonneg (G := G) (n := n) hβ hN
  rcases h0.lt_or_eq with h | h
  · exact h
  · rw [← h] at hle; norm_num at hle; linarith

lemma wilsonLadder_sub_two {β : ℝ} {N : ℕ} (hO : 0 < wilsonOdd G n β N) :
    wilsonLadder G n β N - 2 = (periodZ (G := G) (n := n) YM.timeAxis β (2 * N)).re / wilsonOdd G n β N := by
  unfold wilsonLadder
  rw [eq_div_iff hO.ne', sub_mul, div_mul_cancel₀ _ hO.ne']
  unfold wilsonOdd
  ring

/-- **One doubling on their kernel moves a rung to the doubled rung, at least.** -/
theorem wilson_rung_double {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) (hO : 0 < wilsonOdd G n β (2 * N))
    {m : ℕ} (h : (braid m : ℝ) ≤ wilsonLadder G n β N - 2) :
    (braid (2 * m) : ℝ) ≤ wilsonLadder G n β (2 * N) - 2 := by
  have ht := wilson_tick (G := G) (n := n) hβ hN hO
  have h2 := two_le_braid m
  have hsq : (braid m : ℝ) ^ 2 ≤ (wilsonLadder G n β N - 2) ^ 2 := pow_le_pow_left₀ (by linarith) h 2
  rw [braid_double]
  push_cast
  linarith

/-- **The braid orbit bounds their kernel from below**: rung `m` at the period `N` gives rung `2ᵏm` at the period
`2ᵏN`, at every `β ≥ 0` and on every spatial torus. -/
theorem wilson_rung_iterate {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N)
    (hO : ∀ k : ℕ, 0 < wilsonOdd G n β (2 ^ (k + 1) * N)) {m : ℕ}
    (h : (braid m : ℝ) ≤ wilsonLadder G n β N - 2) (k : ℕ) :
    (braid (2 ^ k * m) : ℝ) ≤ wilsonLadder G n β (2 ^ k * N) - 2 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have e : 2 ^ (k + 1) * N = 2 * (2 ^ k * N) := by rw [pow_succ]; ring
    have em : 2 ^ (k + 1) * m = 2 * (2 ^ k * m) := by rw [pow_succ]; ring
    have hO' := hO k
    rw [e] at hO' ⊢
    rw [em]
    exact wilson_rung_double hβ (by positivity) hO' ih

/-- **The time defect in the ladder variable**: `defect = log(1 + 2/t)`, `t = s − 2`. -/
theorem wilson_defect_eq_log {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) (hO : 0 < wilsonOdd G n β N) :
    SliceDoubling.defect (G := G) (n := n) YM.timeAxis β N
      = Real.log (1 + 2 / (wilsonLadder G n β N - 2)) := by
  have hZ1 := SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ hN
  have hZ2 := SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ (show 0 < 2 * N by omega)
  rw [wilsonLadder_sub_two hO]
  have key : 1 + 2 / ((periodZ (G := G) (n := n) YM.timeAxis β (2 * N)).re / wilsonOdd G n β N)
      = (periodZ (G := G) (n := n) YM.timeAxis β N).re ^ 2
        / (periodZ (G := G) (n := n) YM.timeAxis β (2 * N)).re := by
    unfold wilsonOdd
    field_simp
    ring
  rw [key, Real.log_div (pow_pos hZ1 2).ne' hZ2.ne', Real.log_pow]
  unfold SliceDoubling.defect
  push_cast
  ring

/-- **On a rung the time defect is at most `2 φ^{−2m}`.** -/
theorem wilson_defect_le_of_rung {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) (hO : 0 < wilsonOdd G n β N)
    {m : ℕ} (h : (braid m : ℝ) ≤ wilsonLadder G n β N - 2) :
    SliceDoubling.defect (G := G) (n := n) YM.timeAxis β N ≤ 2 / (braid m : ℝ) := by
  rw [wilson_defect_eq_log hβ hN hO]
  have h2 := two_le_braid m
  have ht : 0 < wilsonLadder G n β N - 2 := by linarith
  have h1 : 0 < 1 + 2 / (wilsonLadder G n β N - 2) := by positivity
  have hl := Real.log_le_sub_one_of_pos h1
  have hd : 2 / (wilsonLadder G n β N - 2) ≤ 2 / (braid m : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) h
  linarith

lemma two_div_braid_le (m : ℕ) : 2 / (braid m : ℝ) ≤ 2 * ϕ ^ (2 * m) := by
  have h := phi_pow_le_braid m
  have hp := pow_pos Real.goldenRatio_pos (2 * m)
  have e : ϕ ^ (2 * m) = 1 / φ ^ (2 * m) := by rw [ϕ_eq_inv, inv_pow, one_div]
  rw [e, mul_one_div]
  exact div_le_div_of_nonneg_left (by norm_num) hp h

/-- **The doubled rungs give a doubly exponential defect**: rung `m` at the period `N` gives the time defect at the
period `2ᵏN` at most `2 φ^{−2^{k+1} m}`. -/
theorem wilson_defect_iterate {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N)
    (hO : ∀ k : ℕ, 0 < wilsonOdd G n β (2 ^ (k + 1) * N)) {m : ℕ}
    (h : (braid m : ℝ) ≤ wilsonLadder G n β N - 2) (k : ℕ) :
    SliceDoubling.defect (G := G) (n := n) YM.timeAxis β (2 ^ k * N) ≤ 2 * ϕ ^ (2 * (2 ^ k * m)) := by
  have hk : 0 < 2 ^ k * N := by positivity
  have hOk : 0 < wilsonOdd G n β (2 ^ k * N) := by
    refine wilsonOdd_pos_of_double hβ hk ?_
    have e : 2 * (2 ^ k * N) = 2 ^ (k + 1) * N := by rw [pow_succ]; ring
    rw [e]; exact hO k
  exact (wilson_defect_le_of_rung hβ hk hOk (wilson_rung_iterate hβ hN hO h k)).trans (two_div_braid_le _)

/-- **The tick is an equality exactly when the odd trace is multiplicative**: `(s(N) − 2)² = s(2N)` iff
`O(2N) = O(N)²`. -/
theorem wilson_tick_eq_iff {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) (hO : 0 < wilsonOdd G n β (2 * N)) :
    (wilsonLadder G n β N - 2) ^ 2 = wilsonLadder G n β (2 * N) ↔
      wilsonOdd G n β (2 * N) = wilsonOdd G n β N ^ 2 := by
  have hO1 := wilsonOdd_pos_of_double hβ hN hO
  have hZ2 := SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ (show 0 < 2 * N by omega)
  rw [wilsonLadder_sub_two hO1, div_pow]
  show _ = (periodZ (G := G) (n := n) YM.timeAxis β (2 * N)).re ^ 2 / wilsonOdd G n β (2 * N) ↔ _
  have hz : 0 < (periodZ (G := G) (n := n) YM.timeAxis β (2 * N)).re ^ 2 := pow_pos hZ2 2
  rw [div_eq_div_iff (pow_pos hO1 2).ne' hO.ne']
  constructor
  · intro h
    have := mul_left_cancel₀ hz.ne' h
    linarith
  · intro h; rw [h]

end Wilson

section Strict

open Finset YangMills.TraceConcentration YangMills.EvenOddTrace YangMills.TraceLadder

/-- Strict Cauchy–Schwarz for two positive terms: `Σ b² < (Σ b)²`. -/
lemma sum_sq_lt_sq_sum {ι : Type*} [DecidableEq ι] (T : Finset ι) (b : ι → ℝ) (hb : ∀ l ∈ T, 0 ≤ b l)
    {j k : ι} (hj : j ∈ T) (hk : k ∈ T) (hjk : j ≠ k) (hbj : 0 < b j) (hbk : 0 < b k) :
    ∑ l ∈ T, b l ^ 2 < (∑ l ∈ T, b l) ^ 2 := by
  have hpair : b j + b k ≤ ∑ l ∈ T, b l := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := b) (show ({j, k} : Finset ι) ⊆ T from by
      intro l hl; rcases Finset.mem_insert.mp hl with rfl | hl
      · exact hj
      · rw [Finset.mem_singleton.mp hl]; exact hk) (fun l hl _ => hb l hl)
    rwa [Finset.sum_pair hjk] at h
  rw [sq (∑ l ∈ T, b l), Finset.sum_mul]
  refine Finset.sum_lt_sum (fun l hl => ?_) ⟨j, hj, ?_⟩
  · rw [sq]; exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hb hl) (hb l hl)
  · rw [sq]; nlinarith

/-- **Three positive terms make `e₂(a²) < e₂(a)²` strict**: `P₂² − Σa⁴ < (P₁² − P₂)²/2`. (The inequality is
`CubicClock.pair_sq_le`; the proof is its proof with one strict step.) -/
lemma pair_sq_lt {κ : Type*} [Fintype κ] [DecidableEq κ] (a : κ → ℝ) (ha : ∀ i, 0 ≤ a i) (P1 P2 : ℝ)
    (hP1 : ∑ i, a i = P1) (hP2 : ∑ i, a i ^ 2 = P2) {i j k : κ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : 0 < a i) (hj : 0 < a j) (hk : 0 < a k) :
    P2 ^ 2 - ∑ i, (a i ^ 2) ^ 2 < (P1 ^ 2 - P2) ^ 2 / 2 := by
  have hrest1 : ∀ i, ∑ j ∈ univ.erase i, a j = P1 - a i := fun i => by
    rw [Finset.sum_erase_eq_sub (mem_univ i), hP1]
  have hrest2 : ∀ i, ∑ j ∈ univ.erase i, a j ^ 2 = P2 - a i ^ 2 := fun i => by
    rw [Finset.sum_erase_eq_sub (mem_univ i), hP2]
  have hle1 : ∀ i, a i ≤ P1 := fun i => by
    rw [← hP1]
    exact Finset.single_le_sum (fun j _ => ha j) (mem_univ i)
  have h1 : ∀ i, a i ^ 2 * (P2 - a i ^ 2) ≤ (a i * (P1 - a i)) ^ 2 := by
    intro i
    have h := sum_sq_le_sq_sum (univ.erase i) a (fun j _ => ha j)
    rw [hrest1, hrest2] at h
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have h1s : a i ^ 2 * (P2 - a i ^ 2) < (a i * (P1 - a i)) ^ 2 := by
    have h := sum_sq_lt_sq_sum (univ.erase i) a (fun j _ => ha j)
      (Finset.mem_erase.mpr ⟨hij.symm, mem_univ j⟩) (Finset.mem_erase.mpr ⟨hik.symm, mem_univ k⟩) hjk hj hk
    rw [hrest1, hrest2] at h
    rw [mul_pow]
    exact mul_lt_mul_of_pos_left h (pow_pos hi 2)
  have hC : ∑ i, a i * (P1 - a i) = P1 ^ 2 - P2 := by
    have e : ∀ i ∈ (univ : Finset κ), a i * (P1 - a i) = a i * P1 - a i ^ 2 := fun i _ => by ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.sum_mul, hP1, hP2]
    ring
  have hc0 : ∀ i, 0 ≤ a i * (P1 - a i) := fun i => mul_nonneg (ha i) (by linarith [hle1 i])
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
  exact (Finset.sum_lt_sum (fun i _ => h1 i) ⟨i, mem_univ i, h1s⟩).trans_le h4

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (S : Spectrum κ)

/-- **With three positive eigenvalues the odd trace is strictly submultiplicative**: `O(2n) < O(n)²`. -/
theorem oddTr_double_lt (n : ℕ) {i j k : κ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : 0 < S.lam i) (hj : 0 < S.lam j) (hk : 0 < S.lam k) : oddTr S (2 * n) < oddTr S n ^ 2 := by
  have h4 : S.Z (2 * (2 * n)) = ∑ i, ((S.lam i ^ n) ^ 2) ^ 2 := by
    rw [S.Z_two_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_mul']
  have h := pair_sq_lt (fun i => S.lam i ^ n) (fun i => pow_nonneg (S.nonneg i) n) (S.Z n) (S.Z (2 * n))
    rfl (S.Z_two_mul n).symm hij hik hjk (pow_pos hi n) (pow_pos hj n) (pow_pos hk n)
  beta_reduce at h
  rw [← h4] at h
  unfold oddTr
  have e : ((S.Z n ^ 2 - S.Z (2 * n)) / 2) ^ 2 = (S.Z n ^ 2 - S.Z (2 * n)) ^ 2 / 4 := by ring
  rw [e]
  linarith

/-- **The tick is strict for three positive eigenvalues**: `(s(n) − 2)² < s(2n)`. So equality in the tick
(`CubicClock.tick_le`) forces at most two positive eigenvalues: a single pair, which ticks exactly
(`TraceLadder.ladder_sq`) and sits on a braid rung exactly when its ratio is `φ^{±2m}` (`pair_on_rung_iff`). -/
theorem tick_lt_of_three (n : ℕ) {i j k : κ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : 0 < S.lam i) (hj : 0 < S.lam j) (hk : 0 < S.lam k) :
    (traceLadder S n - 2) ^ 2 < traceLadder S (2 * n) := by
  have hlt := oddTr_double_lt S n hij hik hjk hi hj hk
  have hO2 : 0 < oddTr S (2 * n) := by
    have hne : j ≠ S.top ∨ i ≠ S.top := by
      by_contra hc; push Not at hc; exact hij (hc.2.trans hc.1.symm)
    rcases hne with h | h
    · exact oddTr_pos S (2 * n) h hj
    · exact oddTr_pos S (2 * n) h hi
  have hOn : oddTr S n ≠ 0 := by
    intro h0; rw [h0] at hlt; norm_num at hlt; linarith
  have hZ := Z_two_mul_eq S n hOn
  have hZ2 := S.Z_pos (2 * n)
  have hOn' : 0 < oddTr S n ^ 2 := by positivity
  show (traceLadder S n - 2) ^ 2 < S.Z (2 * n) ^ 2 / oddTr S (2 * n)
  rw [lt_div_iff₀ hO2]
  have hs : traceLadder S n - 2 = S.Z (2 * n) / oddTr S n := by
    rw [hZ, mul_div_assoc, div_self hOn, mul_one]
  rw [hs, div_pow]
  have hz : 0 < S.Z (2 * n) ^ 2 := pow_pos hZ2 2
  rw [div_mul_eq_mul_div, div_lt_iff₀ hOn']
  exact mul_lt_mul_of_pos_left hlt hz

end Strict

/-! ## 3. The door at `SO(3) ⊕ 1₄` -/

section Door

open Filter YangMills.TwoComponent YangMills.SO3Defect YangMills.BlockAndCurve

/-- **The time step of `SO(3) ⊕ 1₄` on a braid rung that grows with the period (open).** Some `c > 0` with, at all
large lattices of the order: `β ≥ 0`, the odd trace at the cube is positive, and `2 · braid m ≤ s − 2` for the
ladder value `s` at the cube, for some `m ≥ c P`, `P` the physical period. By `wilson_defect_eq_log` this is the
time defect in rung units; it is not weaker than `SOTimeDefectAt`, it is the same input counted in rungs. -/
def SOBraidRungAt (C : YM.Family G₂) (o : YM.Extraction.Order) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in o.fuse, 0 ≤ C.beta x.1 x.2 ∧
    0 < wilsonOdd SO (C.side x.1 x.2) (C.beta x.1 x.2) (C.side x.1 x.2).val ∧
    ∃ m : ℕ, c * (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) ≤ m ∧
      2 * (braid m : ℝ) ≤ wilsonLadder SO (C.side x.1 x.2) (C.beta x.1 x.2) (C.side x.1 x.2).val - 2

/-- **The door**: `SOBraidRungAt C o` gives `SOTimeDefectAt C o` with the rate `Δ = 2c log φ`. A restatement of the
input in rungs (see `SOBraidRungAt`), not progress on it. -/
theorem soTimeDefectAt_of_braidRung {C : YM.Family G₂} {o : YM.Extraction.Order} (h : SOBraidRungAt C o) :
    SOTimeDefectAt C o := by
  obtain ⟨c, hc, hev⟩ := h
  refine ⟨2 * c * Real.log φ, by have := log_φ_pos; positivity, hev.mono fun x hx => ?_⟩
  obtain ⟨hβ, hO, m, hm, hr⟩ := hx
  have hb := two_le_braid m
  have hN : 0 < (C.side x.1 x.2).val := (C.side x.1 x.2).pos
  have ht : 0 < wilsonLadder SO (C.side x.1 x.2) (C.beta x.1 x.2) (C.side x.1 x.2).val - 2 := by linarith
  rw [wilson_defect_eq_log hβ hN hO]
  have h1 := Real.log_le_sub_one_of_pos
    (show 0 < 1 + 2 / (wilsonLadder SO (C.side x.1 x.2) (C.beta x.1 x.2) (C.side x.1 x.2).val - 2) by positivity)
  have h2 : 2 / (wilsonLadder SO (C.side x.1 x.2) (C.beta x.1 x.2) (C.side x.1 x.2).val - 2)
      ≤ 2 / (2 * (braid m : ℝ)) := div_le_div_of_nonneg_left (by norm_num) (by linarith) hr
  have h3 : 2 / (2 * (braid m : ℝ)) ≤ ϕ ^ (2 * m) := by
    have := two_div_braid_le m
    rw [show 2 / (2 * (braid m : ℝ)) = (2 / (braid m : ℝ)) / 2 by field_simp]
    linarith
  have h4 : ϕ ^ (2 * m) ≤ Real.exp (-(2 * c * Real.log φ * (((C.S.period x.2 : ℕ+) : ℕ) : ℝ))) := by
    rw [ϕ_pow_eq_exp]
    apply Real.exp_le_exp.mpr
    have hl := log_φ_pos
    push_cast
    nlinarith
  linarith

/-- **The terminal at `SO(3) × ℤ/2` from a growing braid rung** of the time step of `SO(3) ⊕ 1₄` along every family
of `G₂` (with `CycleDoor`'s `ℤ/2` input, as in `CycleDoor.jointExistenceWithGapAt₂_of_SO`). -/
theorem jointExistenceWithGapAt₂_of_braidRung
    (h : ∀ C : YM.Family G₂, C.Makes → C.path.levels.clock.kernel.penalty = 1 →
      ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S → SOBraidRungAt C o) :
    ConnectedStart.JointExistenceWithGapAt gauge₂ :=
  CycleDoor.jointExistenceWithGapAt₂_of_SO fun C hm hp o S F => soTimeDefectAt_of_braidRung (h C hm hp o S F)

end Door

/-! ## 4. The class walk at 167: the factor of `n` half-steps is exact -/

section Walk167

open YangMills.Flip167

/-- **A sequence with `x_{k+2} = x_k − x_{k+1}` is golden**: `(ϕ + φ) x_k = ϕᵏ (x₁ + φ x₀) + (−φ)ᵏ (ϕ x₀ − x₁)`. -/
theorem golden_seq (x : ℕ → ℝ) (h : ∀ k, x (k + 2) = x k - x (k + 1)) (k : ℕ) :
    (ϕ + φ) * x k = ϕ ^ k * (x 1 + φ * x 0) + (-φ) ^ k * (ϕ * x 0 - x 1) := by
  induction k using Nat.twoStepInduction with
  | zero => simp only [pow_zero]; ring
  | one => simp only [pow_one]; ring
  | more n ih0 ih1 =>
    rw [h n]
    linear_combination ih0 - ih1 - ϕ ^ n * (x 1 + φ * x 0) * ϕ_unit
      - (-φ) ^ n * (ϕ * x 0 - x 1) * negφ_unit

/-- The recursion of a half-step with `B² + B = 1`, `B = c P`, along its iterates on an invariant set. -/
lemma walk_rec {X : Type*} {P : (X → ℝ) → (X → ℝ)} {Odd : (X → ℝ) → Prop} {c : ℝ} (hc : c ≠ 0)
    (hodd : ∀ v, Odd v → Odd (P v)) (hg : ∀ v, Odd v → ∀ i, P (P v) i = (v i - c * P v i) / c ^ 2)
    {u : X → ℝ} (hu : Odd u) (i : X) (k : ℕ) :
    c ^ (k + 2) * (P^[k + 2] u) i = c ^ k * (P^[k] u) i - c ^ (k + 1) * (P^[k + 1] u) i := by
  have hk : ∀ k, Odd (P^[k] u) := by
    intro k
    induction k with
    | zero => exact hu
    | succ k ih => rw [Function.iterate_succ_apply']; exact hodd _ ih
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hg _ (hk k) i]
  rw [pow_succ, pow_succ]
  field_simp

/-- The closed form for a half-step with `B² + B = 1`, `B = c P`, on an invariant set. -/
theorem walk_closed {X : Type*} {P : (X → ℝ) → (X → ℝ)} {Odd : (X → ℝ) → Prop} {c : ℝ} (hc : c ≠ 0)
    (hodd : ∀ v, Odd v → Odd (P v)) (hg : ∀ v, Odd v → ∀ i, P (P v) i = (v i - c * P v i) / c ^ 2)
    {u : X → ℝ} (hu : Odd u) (i : X) (k : ℕ) :
    (ϕ + φ) * (c ^ k * (P^[k] u) i)
      = ϕ ^ k * (c * P u i + φ * u i) + (-φ) ^ k * (ϕ * u i - c * P u i) := by
  have h := golden_seq (fun k => c ^ k * (P^[k] u) i) (fun k => walk_rec hc hodd hg hu i k) k
  simp only [pow_zero, one_mul, Function.iterate_zero, id_eq, pow_one, Function.iterate_one] at h
  exact h

lemma rung_ϕ (m n : ℕ) : ϕ ^ (m + 4 * n) + ϕ ^ m = (braid n : ℝ) * ϕ ^ (m + 2 * n) := by
  rw [← phi_ladder n]
  have hp := pp_one (2 * n)
  linear_combination (-ϕ ^ m) * hp

lemma rung_negφ (m n : ℕ) : (-φ) ^ (m + 4 * n) + (-φ) ^ m = (braid n : ℝ) * (-φ) ^ (m + 2 * n) := by
  rw [← phi_ladder n]
  have hp := pp_one (2 * n)
  have htt : (-φ) ^ (2 * n) = φ ^ (2 * n) := by rw [pow_mul, pow_mul, neg_sq]
  generalize -φ = t at htt ⊢
  linear_combination (t ^ m * t ^ (2 * n) - ϕ ^ (2 * n) * t ^ m) * htt + (-t ^ m) * hp

/-- The braid ladder for a half-step with `B² + B = 1`: `B^{m+4n} u + B^m u = braid n · B^{m+2n} u`. -/
theorem walk_braid {X : Type*} {P : (X → ℝ) → (X → ℝ)} {Odd : (X → ℝ) → Prop} {c : ℝ} (hc : c ≠ 0)
    (hodd : ∀ v, Odd v → Odd (P v)) (hg : ∀ v, Odd v → ∀ i, P (P v) i = (v i - c * P v i) / c ^ 2)
    {u : X → ℝ} (hu : Odd u) (i : X) (m n : ℕ) :
    c ^ (m + 4 * n) * (P^[m + 4 * n] u) i + c ^ m * (P^[m] u) i
      = (braid n : ℝ) * (c ^ (m + 2 * n) * (P^[m + 2 * n] u) i) := by
  have h1 := walk_closed hc hodd hg hu i (m + 4 * n)
  have h2 := walk_closed hc hodd hg hu i m
  have h3 := walk_closed hc hodd hg hu i (m + 2 * n)
  have e1 := rung_ϕ m n
  have e2 := rung_negφ m n
  have hpos : (ϕ + φ) ≠ 0 := by have := ϕ_pos; have := Real.goldenRatio_pos; positivity
  apply mul_left_cancel₀ hpos
  linear_combination h1 + h2 - (braid n : ℝ) * h3 + (c * P u i + φ * u i) * e1
    + (ϕ * u i - c * P u i) * e2

lemma hg_two : ∀ v : Fin 15 → ℝ, FlipOdd v → ∀ i,
    level167_two.walk.step (level167_two.walk.step v) i = (v i - 3 * level167_two.walk.step v i) / 3 ^ 2 :=
  fun v hv i => by rw [golden_two hv i]; norm_num

lemma hg_three : ∀ v : Fin 15 → ℝ, FlipOdd v → ∀ i,
    level167_three.walk.step (level167_three.walk.step v) i
      = (v i - 4 * level167_three.walk.step v i) / 4 ^ 2 :=
  fun v hv i => by rw [golden_three hv i]; norm_num

/-- **`n` half-steps of norm 2 at 167, exactly**: on the flip-odd plane, with `B = 3P₂`,
`(ϕ + φ) Bⁿu = ϕⁿ (Bu + φu) + (−φ)ⁿ (ϕu − Bu)`: the golden part is multiplied by `φ⁻ⁿ`, the conjugate part by
`(−φ)ⁿ`, for every `n`. -/
theorem walk167_two_closed {u : Fin 15 → ℝ} (hu : FlipOdd u) (i : Fin 15) (n : ℕ) :
    (ϕ + φ) * (3 ^ n * (level167_two.walk.step^[n] u) i)
      = ϕ ^ n * (3 * level167_two.walk.step u i + φ * u i)
        + (-φ) ^ n * (ϕ * u i - 3 * level167_two.walk.step u i) :=
  walk_closed (by norm_num) (fun _ hv => flipOdd_step_two hv) hg_two hu i n

/-- **`n` half-steps of norm 3 at 167, exactly**, with `B = 4P₃`. -/
theorem walk167_three_closed {u : Fin 15 → ℝ} (hu : FlipOdd u) (i : Fin 15) (n : ℕ) :
    (ϕ + φ) * (4 ^ n * (level167_three.walk.step^[n] u) i)
      = ϕ ^ n * (4 * level167_three.walk.step u i + φ * u i)
        + (-φ) ^ n * (ϕ * u i - 4 * level167_three.walk.step u i) :=
  walk_closed (by norm_num) (fun _ hv => flipOdd_step_three hv) hg_three hu i n

/-- **The braid ladder on the class walk at 167** (norm 2): `B^{m+4n}u + B^m u = braid n · B^{m+2n}u` on the
flip-odd plane, `B = 3P₂`: `B^{2n} + B^{−2n} = braid n` there, without the inverse. -/
theorem walk167_two_braid {u : Fin 15 → ℝ} (hu : FlipOdd u) (i : Fin 15) (m n : ℕ) :
    3 ^ (m + 4 * n) * (level167_two.walk.step^[m + 4 * n] u) i + 3 ^ m * (level167_two.walk.step^[m] u) i
      = (braid n : ℝ) * (3 ^ (m + 2 * n) * (level167_two.walk.step^[m + 2 * n] u) i) :=
  walk_braid (by norm_num) (fun _ hv => flipOdd_step_two hv) hg_two hu i m n

/-- **The braid ladder on the class walk at 167** (norm 3), `B = 4P₃`. -/
theorem walk167_three_braid {u : Fin 15 → ℝ} (hu : FlipOdd u) (i : Fin 15) (m n : ℕ) :
    4 ^ (m + 4 * n) * (level167_three.walk.step^[m + 4 * n] u) i + 4 ^ m * (level167_three.walk.step^[m] u) i
      = (braid n : ℝ) * (4 ^ (m + 2 * n) * (level167_three.walk.step^[m + 2 * n] u) i) :=
  walk_braid (by norm_num) (fun _ hv => flipOdd_step_three hv) hg_three hu i m n

/-- **The golden factors sit strictly inside Ramanujan's bound**: `φ/(q + 1) < 2√q/(q + 1)` for `q ≥ 1`. -/
theorem golden_lt_ramanujan {q : ℝ} (hq : 1 ≤ q) : φ / (q + 1) < heckeFactor q := by
  unfold heckeFactor
  have h1 : 1 ≤ Real.sqrt q := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hq
  exact div_lt_div_of_pos_right (by linarith [Real.goldenRatio_lt_two]) (by linarith)

/-- **The compression of the normalised half-step on the golden part**, in nats: `−log(ϕ/(q + 1)) = log(q + 1) +
log φ`. -/
theorem compression167_golden {q : ℝ} (hq : 0 < q + 1) : -Real.log (ϕ / (q + 1)) = Real.log (q + 1) + Real.log φ := by
  rw [Real.log_div ϕ_pos.ne' hq.ne', log_ϕ]; ring

/-- **On the conjugate part**: `−log(φ/(q + 1)) = log(q + 1) − log φ`. -/
theorem compression167_conj {q : ℝ} (hq : 0 < q + 1) : -Real.log (φ / (q + 1)) = Real.log (q + 1) - Real.log φ := by
  rw [Real.log_div Real.goldenRatio_ne_zero hq.ne']; ring

/-- **No integer power of `φ` is an integer `N ≥ 2`.** -/
theorem zpow_goldenRatio_ne_nat (j : ℤ) {N : ℕ} (hN : 2 ≤ N) : φ ^ j ≠ (N : ℝ) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rcases j with m | m
  · rw [Int.ofNat_eq_natCast, zpow_natCast]
    rcases m with _ | k
    · rw [pow_zero]; intro h; linarith
    · rw [← Real.goldenRatio_mul_fib_succ_add_fib k]
      have hf : Nat.fib (k + 1) ≠ 0 := (Nat.fib_pos.mpr (Nat.succ_pos k)).ne'
      exact ((Real.goldenRatio_irrational.mul_natCast hf).add_natCast _).ne_nat N
  · rw [zpow_negSucc]
    have h1 : 1 ≤ φ ^ (m + 1) := one_le_pow₀ Real.one_lt_goldenRatio.le
    have h2 : (φ ^ (m + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    intro h; linarith

lemma log_nat_ne_rung (j : ℤ) {N : ℕ} (hN : 2 ≤ N) : Real.log N ≠ j * Real.log φ := by
  intro h
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  rw [← Real.log_zpow] at h
  exact zpow_goldenRatio_ne_nat j hN
    (Real.log_injOn_pos (Set.mem_Ioi.mpr (zpow_pos Real.goldenRatio_pos j)) (Set.mem_Ioi.mpr hN0) h.symm)

/-- **Against the pole the compression per half-step is not a whole number of golden rungs**: for `q + 1 = N ≥ 2`
and every integer `j`, `log(q + 1) ± log φ ≠ j log φ`. -/
theorem not_rung_of_pole (j : ℤ) {N : ℕ} (hN : 2 ≤ N) :
    Real.log N + Real.log φ ≠ j * Real.log φ ∧ Real.log N - Real.log φ ≠ j * Real.log φ := by
  constructor
  · intro h
    exact log_nat_ne_rung (j - 1) hN (by push_cast; linarith)
  · intro h
    exact log_nat_ne_rung (j + 1) hN (by push_cast; linarith)

end Walk167

/-! ## 5. `φ⁻ⁿ` at some time, and `φ⁻ⁿ` as a compression -/

section Chamber

variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book} {V : YM.OS.Chamber S YM.timeAxis}

open scoped NNReal

/-- **A gap contracts by `φ⁻ⁿ` at its own time**: if the transfer step over `ℓ` contracts by `w < 1` off the
vacuum, over `ℓ' = ℓ · n log φ/(−log w)` it contracts by `ϕⁿ`. The gap restated; `n` fixes the unit of time. -/
theorem contractsAt_golden {ℓ : ℝ≥0} {w : ℝ} (hc : ContractsAt V ℓ w) (hℓ : 0 < ℓ) (hw0 : 0 < w) (hw1 : w < 1)
    (n : ℕ) (hn : 0 < n) :
    ∃ ℓ' : ℝ≥0, 0 < ℓ' ∧ (ℓ' : ℝ) = ℓ * ((n : ℝ) * Real.log φ / -Real.log w) ∧ ContractsAt V ℓ' (ϕ ^ n) := by
  have hl : Real.log w < 0 := Real.log_neg hw0 hw1
  have hℓr : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : 0 < (ℓ : ℝ) * ((n : ℝ) * Real.log φ / -Real.log w) :=
    mul_pos hℓr (div_pos (mul_pos hnr log_φ_pos) (neg_pos.mpr hl))
  obtain ⟨ℓ', hℓ'⟩ : ∃ ℓ' : ℝ≥0, (ℓ' : ℝ) = ℓ * ((n : ℝ) * Real.log φ / -Real.log w) := ⟨⟨_, hx.le⟩, rfl⟩
  refine ⟨ℓ', NNReal.coe_pos.mp (by rw [hℓ']; exact hx), hℓ', ?_⟩
  have h := contractsAt_level hc hℓ hw0 hw1 ℓ'
  have e : -(-Real.log w / ℓ) * (ℓ' : ℝ) = -((n : ℝ) * Real.log φ) := by
    rw [hℓ']
    have h1 : Real.log w ≠ 0 := hl.ne
    have h2 : (ℓ : ℝ) ≠ 0 := hℓr.ne'
    field_simp
  rwa [e, ← ϕ_pow_eq_exp] at h

/-- **Contracting by `φ⁻ⁿ` at some time is having a gap**, for every `n ≥ 1`: the analogue of
`exists_isHeckeStep_iff` with the golden factor. A restatement of the gap. -/
theorem exists_golden_iff (n : ℕ) (hn : 0 < n) :
    (∃ ℓ : ℝ≥0, 0 < ℓ ∧ ContractsAt V ℓ (ϕ ^ n)) ↔
      ∃ (ℓ : ℝ≥0) (w : ℝ), 0 < ℓ ∧ 0 < w ∧ w < 1 ∧ ContractsAt V ℓ w := by
  constructor
  · rintro ⟨ℓ, hℓ, h⟩
    exact ⟨ℓ, ϕ ^ n, hℓ, pow_pos ϕ_pos n, pow_lt_one₀ ϕ_pos.le ϕ_lt_one hn.ne', h⟩
  · rintro ⟨ℓ, w, hℓ, hw0, hw1, hc⟩
    obtain ⟨ℓ', hℓ', -, h⟩ := contractsAt_golden hc hℓ hw0 hw1 n hn
    exact ⟨ℓ', hℓ', h⟩

end Chamber

section Compression

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary

variable {g : GaugeGroup} {C : Family g.core} {p : Extraction.Order} {S : Table C.book}
variable (F : Final C p S) (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)

/-- **`κ = φ⁻ⁿ` is a compression of `n log φ` nats per step**: a loss contraction by `e^{−n log φ}` over the step
`s > 0` is the compression rate `Δ = n log φ/s`, for every real `n`. A change of unit. -/
theorem golden_contraction_iff_compression {s : ℝ} (hs : 0 < s) (n : ℝ) :
    (hierarchy F Q).MixedLossContraction starTag s (Real.exp (-(n * Real.log φ)))
      ↔ (hierarchy F Q).MixedCompressionRate starTag s (n * Real.log φ / s) := by
  rw [mixedCompressionRate_iff F Q hs.le, div_mul_cancel₀ _ hs.ne']

/-- The natural-exponent form: `ϕⁿ` is a compression of `n log φ` nats. -/
theorem natGolden_contraction_iff_compression {s : ℝ} (hs : 0 < s) (n : ℕ) :
    (hierarchy F Q).MixedLossContraction starTag s (ϕ ^ n)
      ↔ (hierarchy F Q).MixedCompressionRate starTag s ((n : ℝ) * Real.log φ / s) := by
  rw [ϕ_pow_eq_exp]
  exact golden_contraction_iff_compression F Q hs n

end Compression

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary in
/-- **The loss contraction with a golden ratio of compression `n log φ` (real `n > 0`).** -/
def GoldenWordLossContraction : Prop :=
  ∀ (g : GaugeGroup), g.IsSimple → ∀ (C : YM.Family g.core) (o : Extraction.Order) (S : Table C.book)
    (F : Final C o S) (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin),
    ∃ s n : ℝ, 0 < s ∧ 0 < n ∧ (hierarchy F Q).MixedLossContraction starTag s (Real.exp (-(n * Real.log φ)))

/-- **The golden form is `WordLossContraction`**: every `κ ∈ (0, 1)` is `φ^{−n}` for `n = −log κ/log φ`. The
exponent is a unit, not a constraint. -/
theorem goldenWordLossContraction_iff : GoldenWordLossContraction ↔ WordLossContraction := by
  have hl := log_φ_pos
  constructor
  · intro h g hg C o S F Q
    obtain ⟨s, n, hs, hn, hc⟩ := h g hg C o S F Q
    refine ⟨s, _, hs, Real.exp_pos _, ?_, hc⟩
    have h0 := Real.exp_lt_exp.mpr (neg_neg_of_pos (mul_pos hn hl))
    rwa [Real.exp_zero] at h0
  · intro h g hg C o S F Q
    obtain ⟨s, κ, hs, hκ0, hκ1, hc⟩ := h g hg C o S F Q
    refine ⟨s, -Real.log κ / Real.log φ, hs, div_pos (neg_pos.mpr (Real.log_neg hκ0 hκ1)) hl, ?_⟩
    have e : Real.exp (-(-Real.log κ / Real.log φ * Real.log φ)) = κ := by
      rw [div_mul_cancel₀ _ hl.ne', neg_neg, Real.exp_log hκ0]
    rw [e]
    exact hc

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary in
/-- **A natural golden exponent gives the terminal**: if for every family some step contracts every word's loss by
`ϕⁿ`, `n ≥ 1`, then `WordLossContraction`. -/
theorem wordLossContraction_of_natGolden
    (h : ∀ (g : GaugeGroup), g.IsSimple → ∀ (C : YM.Family g.core) (o : Extraction.Order)
      (S : Table C.book) (F : Final C o S)
      (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin),
      ∃ (s : ℝ) (n : ℕ), 0 < s ∧ 0 < n ∧ (hierarchy F Q).MixedLossContraction starTag s (ϕ ^ n)) :
    WordLossContraction := by
  intro g hg C o S F Q
  obtain ⟨s, n, hs, hn, hc⟩ := h g hg C o S F Q
  exact ⟨s, ϕ ^ n, hs, pow_pos ϕ_pos n, pow_lt_one₀ ϕ_pos.le ϕ_lt_one hn.ne', hc⟩

/-! ## On `E₈`: the squeeze, in nats -/

section Fold

open Matrix YangMills.E8Block YangMills.E8Names YangMills.PetrieRings

/-- **The squeeze is conserved**: `|fold_i(Gᵏn)| · |twin_j(Gᵏn)| = |fold_i(n)| · |twin_j(n)|`. -/
theorem gold_pow_squeeze (k : ℕ) (v : Fin 8 → ℤ) (i j : Fin 4) :
    |(fold *ᵥ fun l => ((srmMat *ᵥ ((gold ^ k) *ᵥ v)) l : ℝ)) (Fin.castAdd 4 i)|
        * |(twin *ᵥ fun l => ((srmMat *ᵥ ((gold ^ k) *ᵥ v)) l : ℝ)) j|
      = |(fold *ᵥ fun l => ((srmMat *ᵥ v) l : ℝ)) (Fin.castAdd 4 i)|
        * |(twin *ᵥ fun l => ((srmMat *ᵥ v) l : ℝ)) j| := by
  rw [gold_pow_fold_coord, gold_pow_twin_coord, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg,
    abs_of_pos ϕ_pos, abs_of_pos Real.goldenRatio_pos]
  have h := pp_one k
  linear_combination (|(fold *ᵥ fun l => ((srmMat *ᵥ v) l : ℝ)) (Fin.castAdd 4 i)|
    * |(twin *ᵥ fun l => ((srmMat *ᵥ v) l : ℝ)) j|) * h

/-- **`k` rungs compress a fold coordinate by exactly `k log φ` nats.** -/
theorem gold_pow_fold_log (k : ℕ) (v : Fin 8 → ℤ) (i : Fin 4)
    (hv : (fold *ᵥ fun l => ((srmMat *ᵥ v) l : ℝ)) (Fin.castAdd 4 i) ≠ 0) :
    Real.log |(fold *ᵥ fun l => ((srmMat *ᵥ ((gold ^ k) *ᵥ v)) l : ℝ)) (Fin.castAdd 4 i)|
      = Real.log |(fold *ᵥ fun l => ((srmMat *ᵥ v) l : ℝ)) (Fin.castAdd 4 i)| - k * Real.log φ := by
  rw [gold_pow_fold_coord, abs_mul, abs_pow, abs_of_pos ϕ_pos,
    Real.log_mul (pow_pos ϕ_pos k).ne' (abs_pos.mpr hv).ne', Real.log_pow, log_ϕ]
  ring

/-- **and stretch a twin coordinate by exactly `k log φ` nats.** -/
theorem gold_pow_twin_log (k : ℕ) (v : Fin 8 → ℤ) (j : Fin 4)
    (hv : (twin *ᵥ fun l => ((srmMat *ᵥ v) l : ℝ)) j ≠ 0) :
    Real.log |(twin *ᵥ fun l => ((srmMat *ᵥ ((gold ^ k) *ᵥ v)) l : ℝ)) j|
      = Real.log |(twin *ᵥ fun l => ((srmMat *ᵥ v) l : ℝ)) j| + k * Real.log φ := by
  rw [gold_pow_twin_coord, abs_mul, abs_pow, abs_neg, abs_of_pos Real.goldenRatio_pos,
    Real.log_mul (pow_pos Real.goldenRatio_pos k).ne' (abs_pos.mpr hv).ne', Real.log_pow]
  ring

end Fold

end YangMills.BraidTime
