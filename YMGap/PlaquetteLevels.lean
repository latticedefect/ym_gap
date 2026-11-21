import YMGap.E8Touch
import YMGap.LetterCoupling

/-!
# Their kinetic step on a plaquette, counted in levels of `E₈` (2026-11-21)

## Where this comes from

Tom, 2026-11-21, after `E8Touch` (the `E₈` pair as two touching horizons, dilated by `φ⁴` per level): asked whether to
join the plaquette's `letter⁴` on their kinetic step to the `E₈` levels, "Yes, join it". His sentence the same day:
"as energy enters the plaquete it grows in dimensions but it transfers that energy via coupling and holomony flips to
neighbooors.. in the perfect lattice fine.. deftect it compressions".

## What was already here (the check first)

Almost all of it. `PlaquetteLetter.kin_plaquette`: a spatial plaquette is an eigenfunction of their kinetic kernel
with eigenvalue `letter⁴` against the vacuum's `linkZ^{links}`: one factor of the letter for each of its four links.
`PlaquetteDecay.plaquette_decay`: `t` kinetic steps give `letter^{4t}`. `LetterCoupling`: the letter is continuous and
monotone in the coupling, every value in `[letter 0, 1)` is the letter of some coupling (`exists_letter_eq`),
`letter 0 = 0` for `SU(d)`, `d ≥ 2`, and `U(d)`; `exists_letter_pow_four_eq_inv` and `plaquette_decay_flip_su`: for
every `q > 1` a coupling at which `t` steps give exactly `q^{−t}`; `relPlaq`, `relPlaq_eq`: the plaquette after `k`
steps relative to the vacuum is `letter^{4k}` times the plaquette. `LetterFlip.letter_imaginary_angle`: `letter^{4t}`
as an imaginary angle. `SurfaceGravity.velocity_one_pow`: the rapidity adds over the links of a loop as over the
steps of time. `E8Touch.propagator_up`: one level of `E₈` multiplies the propagator `perp/par` by `φ⁻⁴`.

What was not written: the two side by side.

## What is here

* `propagator_iterate`: `k` levels of `E₈` multiply the propagator `perp/par` by `φ^{−4k}`.
* `levelsPerStep ℓ = log(1/ℓ)/log φ`: the number of levels of `E₈` that one kinetic step on a plaquette of letter `ℓ`
  is worth. **`letter_pow_eq_rung`**: `ℓ^{4k} = φ^{−4 · levelsPerStep ℓ · k}`, at every letter in `(0, 1]`;
  **`relPlaq_rate`**: so at every coupling with a positive letter, `k` kinetic steps multiply the plaquette, relative
  to the vacuum, by `φ^{−4κk}`, `κ = levelsPerStep (letter β)`: `κ` levels for each step, a real number set by the
  coupling. `levelsPerStep_mul`: if `ℓᵏ = φ^{−m}` then `κ k = m`.
* **`relPlaq_levels`**, **`relPlaq_reads_levels`**: at a coupling with `letterᵏ = φ^{−m}`, every `jk` kinetic steps on
  a plaquette are exactly `jm` levels of `E₈`: the plaquette relative to the vacuum, times the propagator of any
  point `x` of the icosians, is the propagator of `x` raised `jm` levels, times the plaquette. On every torus of side
  at least two, for every slice and every plaquette.
* **`relPlaq_touch`**: the same in the touching form: the factor is `e^{−2·(touch(φ^{jm} x) − touch(x))}`: what `jk`
  steps do to the plaquette is the touch gained by `jm` levels.
* **`exists_letter_levels`**: if `letter 0 = 0`, for all `m, k ≥ 1` there is a coupling with `letterᵏ = φ^{−m}`: every
  positive rational rate `m/k` of levels per step occurs. **`plaquette_levels_su`**, `plaquette_levels_unitary`: for
  `SU(d)`, `d ≥ 2` (and `U(d)`) and all `m, k ≥ 1` there is a coupling at which every `k` kinetic steps on a plaquette
  are exactly `m` levels of `E₈`, with no hypothesis. At `m = k = 1` the letter is `φ⁻¹`: one step, one level, one
  factor `φ⁻¹` for each of the plaquette's four links.

## What it gives

Their kinetic step, on the plaquette, reads the `E₈` pair exactly: energy entering the plaquette multiplies it by one
letter per link, and that is a number of levels of `E₈` fixed by the coupling. The rate is not a fixed power of `φ`:
it is `κ(β)` levels per step, every positive rational occurs, and it is what the coupling makes it.

## What is not here

* **The spatial coupling.** This is the kinetic kernel, at zero spatial coupling. With the spatial plaquettes on, a
  plaquette is not an eigenfunction (`LetterCoupling`, "What is not here"; `LetterFlip.heat_eq_evenPart_mul_kin`:
  heat = potential · kinetic · potential), the vacuum is not the constant, and the transfer of the plaquette's
  energy to its neighbours by the coupling is not in this file. The open step `CubeSkeleton.a1gRung_connected` is
  about that kernel and is not touched.
* **The family.** Nothing here says how many levels per unit of physical time their family's coupling gives. Their
  running coupling is in `MixingExponent.running_at_cutoff` (`β = bar + slope · log(1/a)` up to `o(log(1/a))`); the
  letter along it, and so `κ(β)/a`, is not computed.
* **Other words.** One word, the plaquette. A word of `k` links has `letterᵏ` under hypotheses
  (`WordHolonomy.word_sq_le`); not restated in levels.
* The value of the coupling at which `letterᵏ = φ^{−m}`, and its uniqueness.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.PlaquetteLevels

open YM YM.Lattice YM.Slice
open YangMills.LatticeLetter YangMills.PlaquetteDecay YangMills.LetterCoupling
open YangMills.SpecialUnitary YangMills.UnitaryCommutant
open YangMills.E8Block YangMills.CubeSkeleton YangMills.GoldenCubeGap YangMills.BraidTime
open scoped goldenRatio

/-! ## The `E₈` side: `k` levels -/

/-- **`k` levels of `E₈` multiply the propagator of the pair by `φ^{−4k}`.** -/
theorem propagator_iterate (x : Ico) (k : ℕ) :
    Ico.perp (Ico.up^[k] x) / Ico.par (Ico.up^[k] x) = φ⁻¹ ^ (4 * k) * (Ico.perp x / Ico.par x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', propagator_up, ih]
    ring

lemma rungFactor_natCast (m : ℕ) : rungFactor (m : ℝ) = φ⁻¹ ^ m := by
  unfold rungFactor
  rw [show -((m : ℝ) * Real.log φ) = (m : ℝ) * (-Real.log φ) by ring, Real.exp_nat_mul, Real.exp_neg,
    Real.exp_log Real.goldenRatio_pos]

/-! ## The letter in levels -/

/-- **The levels of `E₈` that one kinetic step on a plaquette of letter `ℓ` is worth**: `log(1/ℓ)/log φ`. -/
def levelsPerStep (ℓ : ℝ) : ℝ := Real.log ℓ⁻¹ / Real.log φ

/-- **`ℓ^{4k} = φ^{−4κk}`**, `κ = levelsPerStep ℓ`: a plaquette's four letters over `k` steps are `κk` levels. -/
theorem letter_pow_eq_rung {ℓ : ℝ} (hℓ : 0 < ℓ) (k : ℕ) :
    ℓ ^ (4 * k) = rungFactor (4 * levelsPerStep ℓ * k) := by
  have hL := log_φ_pos
  have h1 : Real.log ℓ⁻¹ / Real.log φ * Real.log φ = Real.log ℓ⁻¹ := div_mul_cancel₀ _ hL.ne'
  have h2 : Real.log ℓ⁻¹ = -Real.log ℓ := Real.log_inv ℓ
  have e : -(4 * (Real.log ℓ⁻¹ / Real.log φ) * (k : ℝ) * Real.log φ) = ((4 * k : ℕ) : ℝ) * Real.log ℓ := by
    push_cast
    linear_combination (-(4 * (k : ℝ))) * h1 - (4 * (k : ℝ)) * h2
  unfold rungFactor levelsPerStep
  rw [e, Real.exp_nat_mul, Real.exp_log hℓ]

/-- If `ℓᵏ = φ^{−m}`, the rate is `m/k`: `κ k = m`. -/
theorem levelsPerStep_mul {ℓ : ℝ} {m k : ℕ} (h : ℓ ^ k = φ⁻¹ ^ m) : levelsPerStep ℓ * k = m := by
  have hL := log_φ_pos
  have h3 := congrArg Real.log h
  rw [Real.log_pow, Real.log_pow, Real.log_inv] at h3
  unfold levelsPerStep
  rw [Real.log_inv, div_mul_eq_mul_div, div_eq_iff hL.ne']
  linarith

/-! ## Their kinetic step on a plaquette -/

variable {G : Gauge}

/-- **At every coupling with a positive letter, `k` kinetic steps multiply the plaquette, relative to the vacuum, by
`φ^{−4κk}`**, `κ = levelsPerStep (letter β)`. -/
theorem relPlaq_rate (hirr : ScalarCommutant G) {β : ℝ} (hβ : 0 ≤ β) (a : Axis) {n : Side} (hn : 1 < n.val)
    (f : SmallFace a n) (X : Leaf G a n) (hℓ : 0 < letter G β) (k : ℕ) :
    relPlaq a β f X k
      = ((rungFactor (4 * levelsPerStep (letter G β) * k) : ℝ) : ℂ) * plaq G a f X := by
  rw [relPlaq_eq hirr hβ a hn f X k, ← Complex.ofReal_pow, letter_pow_eq_rung hℓ k]

/-- **At a coupling with `letterᵏ = φ^{−m}`, `jk` kinetic steps multiply the plaquette by `φ^{−4jm}`.** -/
theorem relPlaq_levels (hirr : ScalarCommutant G) {β : ℝ} (hβ : 0 ≤ β) (a : Axis) {n : Side} (hn : 1 < n.val)
    (f : SmallFace a n) (X : Leaf G a n) {m k : ℕ} (h : letter G β ^ k = φ⁻¹ ^ m) (j : ℕ) :
    relPlaq a β f X (j * k) = ((φ⁻¹ ^ (4 * (j * m)) : ℝ) : ℂ) * plaq G a f X := by
  have e : letter G β ^ (4 * (j * k)) = φ⁻¹ ^ (4 * (j * m)) := by
    rw [show 4 * (j * k) = k * (4 * j) by ring, pow_mul, h, ← pow_mul]
    congr 1
    ring
  rw [relPlaq_eq hirr hβ a hn f X (j * k), ← Complex.ofReal_pow, e]

/-- **Every `jk` kinetic steps on a plaquette are exactly `jm` levels of `E₈`**: the plaquette relative to the
vacuum, times the propagator of a point of the icosians, is the propagator of that point raised `jm` levels, times
the plaquette. -/
theorem relPlaq_reads_levels (hirr : ScalarCommutant G) {β : ℝ} (hβ : 0 ≤ β) (a : Axis) {n : Side}
    (hn : 1 < n.val) (f : SmallFace a n) (X : Leaf G a n) {m k : ℕ} (h : letter G β ^ k = φ⁻¹ ^ m) (j : ℕ)
    (x : Ico) :
    relPlaq a β f X (j * k) * ((Ico.perp x / Ico.par x : ℝ) : ℂ)
      = ((Ico.perp (Ico.up^[j * m] x) / Ico.par (Ico.up^[j * m] x) : ℝ) : ℂ) * plaq G a f X := by
  rw [relPlaq_levels hirr hβ a hn f X h j, propagator_iterate x (j * m)]
  push_cast
  ring

/-- **The same in the touching form**: what `jk` steps do to the plaquette is the touch gained by `jm` levels. -/
theorem relPlaq_touch (hirr : ScalarCommutant G) {β : ℝ} (hβ : 0 ≤ β) (a : Axis) {n : Side} (hn : 1 < n.val)
    (f : SmallFace a n) (X : Leaf G a n) {m k : ℕ} (h : letter G β ^ k = φ⁻¹ ^ m) (j : ℕ) (x : Ico)
    (hx : x ≠ icoZero) :
    relPlaq a β f X (j * k)
      = ((Real.exp (-(2 * (touchE (Ico.up^[j * m] x) - touchE x))) : ℝ) : ℂ) * plaq G a f X := by
  have hd : touchE (Ico.up^[j * m] x) - touchE x = 2 * ((j * m : ℕ) : ℝ) * Real.log φ := by
    rw [touchE_iterate x (par_pos x hx) (perp_pos x hx) (j * m)]
    ring
  have e2 : Real.exp (-(2 * (2 * ((j * m : ℕ) : ℝ) * Real.log φ))) = φ⁻¹ ^ (4 * (j * m)) := by
    rw [show -(2 * (2 * ((j * m : ℕ) : ℝ) * Real.log φ)) = ((4 * (j * m) : ℕ) : ℝ) * (-Real.log φ) by
      push_cast; ring, Real.exp_nat_mul, Real.exp_neg, Real.exp_log Real.goldenRatio_pos]
  rw [relPlaq_levels hirr hβ a hn f X h j, hd, e2]

/-! ## The coupling exists, at every rational rate -/

/-- **If `letter 0 = 0`, for all `m, k ≥ 1` some coupling has `letterᵏ = φ^{−m}`.** -/
theorem exists_letter_levels (G : Gauge) (h0 : letter G 0 = 0) {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    ∃ β, 0 ≤ β ∧ letter G β ^ k = φ⁻¹ ^ m := by
  have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hmk : (0 : ℝ) < (m : ℝ) / k := div_pos (Nat.cast_pos.mpr hm) hk'
  have hle : letter G 0 ≤ rungFactor ((m : ℝ) / k) := by
    rw [h0]
    exact (rungFactor_pos _).le
  obtain ⟨β, hβ, hβt⟩ := exists_letter_eq G hle (rungFactor_lt_one hmk)
  refine ⟨β, hβ, ?_⟩
  rw [hβt, rungFactor_pow, mul_div_cancel₀ _ hk'.ne', rungFactor_natCast]

/-- **For `SU(d)`, `d ≥ 2`, and all `m, k ≥ 1` there is a coupling at which every `k` kinetic steps on a plaquette
are exactly `m` levels of `E₈`**, on every torus of side at least two, for every slice, every plaquette and every
point of the icosians. -/
theorem plaquette_levels_su (d : ℕ) (hd : 1 ≤ d) {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    ∃ β, 0 ≤ β ∧ ∀ {n : Side} (a : Axis), 1 < n.val → ∀ (f : SmallFace a n) (X : Leaf (suGauge d) a n)
      (j : ℕ) (x : Ico),
      relPlaq a β f X (j * k) * ((Ico.perp x / Ico.par x : ℝ) : ℂ)
        = ((Ico.perp (Ico.up^[j * m] x) / Ico.par (Ico.up^[j * m] x) : ℝ) : ℂ)
          * plaq (suGauge d) a f X := by
  obtain ⟨β, hβ0, hβ⟩ := exists_letter_levels (suGauge d) (letter_zero_su d hd) hm hk
  exact ⟨β, hβ0, fun a hn f X j x =>
    relPlaq_reads_levels (scalarCommutant_suGauge d) hβ0 a hn f X hβ j x⟩

/-- The same for `U(d)`. -/
theorem plaquette_levels_unitary (d : ℕ) {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    ∃ β, 0 ≤ β ∧ ∀ {n : Side} (a : Axis), 1 < n.val → ∀ (f : SmallFace a n) (X : Leaf (unitaryGauge d) a n)
      (j : ℕ) (x : Ico),
      relPlaq a β f X (j * k) * ((Ico.perp x / Ico.par x : ℝ) : ℂ)
        = ((Ico.perp (Ico.up^[j * m] x) / Ico.par (Ico.up^[j * m] x) : ℝ) : ℂ)
          * plaq (unitaryGauge d) a f X := by
  obtain ⟨β, hβ0, hβ⟩ := exists_letter_levels (unitaryGauge d) (letter_zero_unitary d) hm hk
  exact ⟨β, hβ0, fun a hn f X j x =>
    relPlaq_reads_levels (scalarCommutant_unitaryGauge d) hβ0 a hn f X hβ j x⟩

end YangMills.PlaquetteLevels
