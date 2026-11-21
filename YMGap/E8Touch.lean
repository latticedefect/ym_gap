import YMGap.CubeA1gTouch
import YMGap.E8Block

/-!
# How the two ergospheres touch on `E₈`: the dilation, the frequency, the defect, and what reads it (2026-11-21)

## Where this comes from

Tom, 2026-11-21, on "nothing here bounds the touch angle": "really we have nothing from e8 geometry that bounds the
plaqueete together and dilation are you kidding me"; "its all about how they touch.. don't you see.. how the
ergosphere touch creates a hecke freuqncy which is the code that is being read.."; and, the same hour: "as energy
enters the plaquete it grows in dimensions but it transfers that energy via coupling and holomony flips to
neighbooors.. in the perfect lattice fine.. deftect it compressions".

He is right: the record has it on `E₈`. `E8Block` (2026-11-16), the icosians `ℤ[φ]⁴`: every point has two squared
lengths `par`, `perp` (the reduced norm at `φ` and at its conjugate); the step up a level multiplies `par` by `φ²` and
`perp` by `ψ² = φ⁻²` (`par_up`, `perp_up`: a boost); the step is a bijection of the lattice (`down_up`, `up_down`:
every level is the same lattice); their product `N` is an integer that no level changes (`N_up`,
`N_eq_par_mul_perp`, `N_eq_sq`); and `A(φx) A(φ⁻¹x) − A(x)² = N(x)` exactly (`A_up_mul_A_down`). `H4Fold.par_down`,
`perp_down`, `par_down_iter`: the same step downward, the squeeze. rh-lean: `kerr_complex_time` (`ergo_touch`,
`golden_touch`, `inner_rate`), `shell_ladder/TouchStep` (`frequency_eq_touch`: `log n = 2 · touch(n + 1)`; Tom
there: "the primes are just the frquencyes ofr the heck of the two touching ergospheres"), `golden_rungs`
(`clockInternal_iterate`, `unit_rungs`: every unit of `ℚ(√5)` is `φᵏ`). `CubeA1gTouch` writes the open step as the
touch angle of the cube-fixed pair growing linearly in time, and said that nothing bounded it. What was not written:
the `E₈` pair in those terms.

## What is here

The pair `par x`, `perp x` of a point of the icosians is a pair of horizons: product `N x` (the spin squared), touch
angle `touchE x = ½ log(par/perp)`.

* **Held together.** `eq_zero_of_par_eq_zero`, `eq_zero_of_perp_eq_zero`, **`N_ne_zero`**, `par_pos`, `perp_pos`,
  `one_le_N`, **`horizons_bound`**: for every point other than zero both lengths are positive and the spin squared is
  an integer at least one: `par · perp ≥ 1`. One horizon cannot shrink unless the other grows. (By the irrationality
  of `φ`, `H4Fold.golden_int_eq`.)
* **The dilation.** **`ratio_up`**: one level up, `par/perp` is multiplied by exactly `φ⁴`. **`touchE_up`**,
  **`touchE_iterate`**: the touch angle grows by exactly `2 log φ` per level (two golden touches), `2k log φ` after
  `k` levels. `exp_neg_two_touchE`, `propagator_up`: the propagator `e^{−2·touch} = perp/par` is multiplied by `φ⁻⁴`
  at each level of `E₈`. (An identity of one level of `E₈`. The rate per unit of physical time is this to the number
  of levels read in that time, which nothing here fixes.)
* **The frequency.** `freqE x = log(par/perp) = 2 · touchE x`, **`freqE_up`**: the frequency of the touch (rh-lean's
  `frequency_eq_touch`: the level `q = r₊/r₋` enters at `log q`) grows by `4 log φ` per level.
* **`e8_ergo_touch`**: the ergospheres of the Kerr hole with those horizons (mass `(par + perp)/2`, spin squared
  `par · perp`) touch at the imaginary angle `i · touchE x` (`CubeA1gTouch.ergo_touch_of`, `cosh_sq_touchE`).
* **The touch is fixed by integers.** `par_add_perp` (`par + perp = 2A + B`), `par_sub_perp_sq`
  (`(par − perp)² = 5B²`); **`four_cosh_sq_touchE`**: the ladder value of an `E₈` point is the rational number
  `4 cosh²(touch) = (2A + B)²/N`; **`four_sinh_sq_touchE`**: `4 sinh²(touch) = 5B²/N`; **`touch_gap`**: a point whose
  two lengths differ has `4 sinh²(touch) ≥ 5/N`. The touch of an `E₈` point is zero or bounded below by its spin
  squared: at a given spin the two ergospheres cannot touch arbitrarily shallowly.
* **The energy, the dilation and what compresses.** The `E₈` form `A` is the energy. `energy_split`:
  `(φ − ψ) A = φ · perp − ψ · par`, a growing part and a shrinking part, both positive. **`A_up_dilate`**: one level
  up, `A(φx) = φ² A(x) − φ · perp(x)`: the energy grows by the dilation `φ²`, less `φ` times the side that
  compresses. **`energy_touch`**: `(φ − ψ) A = (−ψ) par · (1 + φ² e^{−2·touch})`: what the energy lacks of pure
  dilation is exactly the propagator of the touch.
* `A1gReadsE8At C o`: the cube-fixed pair of their slice reads the `E₈` pair: a point `x₀ ≠ 0` and a rate `c > 0`
  such that at all large lattices, at some period `N`, the ladder value of the cube-fixed pair is at least that of
  `x₀` raised `k` levels, with `2k ≥ c · a N + 2` (an inequality: their pair touches at least as deep).
  **`a1gRungAt_of_readsE8`**: then the open step `A1gRungAt C o` holds. This is the touch door of `CubeA1gTouch` with
  the angle counted in levels of `E₈`; it is not a weaker statement than that door.

## What it gives

On `E₈` the touch is exact: the dilation between the horizons is `φ⁴` per level, the spin squared is a positive
integer, the frequency of the touch is `2 · touch`, and the part of the energy that is not pure dilation is the
propagator. If the cube-fixed pair of their kernel reads that pair, one level for a fixed amount of physical time, the
open step follows, with the rate set by how many levels are read per unit of time.

## Not here

* **The reading.** `A1gReadsE8At` is a hypothesis: that the cube-fixed traces `ZA(N)`, `ZA(2N)` of their kernel have
  at least the ladder value of an `E₈` point at a level linear in the period. It carries the whole of the open step. `HalfBlockKernel` builds the half-step as a block
  map on gauge fields and says of itself: no measure, no noise, no contraction, and "no statement carries it to
  functions of gauge fields". That is the join still to be made.
* **The neighbours.** The transfer of a plaquette's energy to its neighbours by the coupling and the holonomy flips is
  a statement about their kernel, not about `E₈`: `LetterFlip.heat_eq_evenPart_mul_kin` (heat = potential · kinetic ·
  potential), `LinkCount.far_of_local` (an operator touching `m` links moves a word by at most `m`),
  `SpatialCluster`, `SpatialSum`. Not joined to the levels here.
* **The code.** Which points are read (the count at each frequency: the Hamming code through Construction A,
  `CubeA1gCount`, `CubeA1gFcc`; the Hecke eigenvalues at the level of the frequency) is not in this file.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.CubeSkeleton

open YangMills.E8Block YangMills.GoldenCubeGap YangMills.BraidLadder YangMills.BraidTime YangMills.H4Fold
open YM YM.Lattice YM.Slice Filter
open scoped goldenRatio Topology

/-! ## The pair of an icosian is held together -/

/-- The zero point of `ℤ[φ]⁴`. -/
def icoZero : Ico := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

lemma golden_int_zero {a b : ℤ} (h : (a : ℝ) + b * φ = 0) : a = 0 ∧ b = 0 := by
  have h' : (a : ℝ) + b * φ = ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * φ := by
    rw [h]
    simp
  exact golden_int_eq h'

lemma conj_int_zero {a b : ℤ} (h : (a : ℝ) + b * ψ = 0) : a = 0 ∧ b = 0 := by
  have h' : ((a + b : ℤ) : ℝ) + ((-b : ℤ) : ℝ) * φ = 0 := by
    push_cast
    linear_combination h - (b : ℝ) * Real.goldenRatio_add_goldenConj
  obtain ⟨h1, h2⟩ := golden_int_zero h'
  have hb : b = 0 := by omega
  exact ⟨by omega, hb⟩

lemma four_sq_zero {p q r s : ℝ} (h : p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 = 0) :
    p = 0 ∧ q = 0 ∧ r = 0 ∧ s = 0 := by
  have hp := sq_nonneg p
  have hq := sq_nonneg q
  have hr := sq_nonneg r
  have hs := sq_nonneg s
  have e0 : p ^ 2 = 0 := by linarith
  have e1 : q ^ 2 = 0 := by linarith
  have e2 : r ^ 2 = 0 := by linarith
  have e3 : s ^ 2 = 0 := by linarith
  exact ⟨(pow_eq_zero_iff two_ne_zero).mp e0, (pow_eq_zero_iff two_ne_zero).mp e1,
    (pow_eq_zero_iff two_ne_zero).mp e2, (pow_eq_zero_iff two_ne_zero).mp e3⟩

/-- A point whose first length vanishes is zero (`φ` is irrational). -/
theorem eq_zero_of_par_eq_zero (x : Ico) (h : Ico.par x = 0) : x = icoZero := by
  rw [Ico.par_eq_sum_sq] at h
  obtain ⟨e0, e1, e2, e3⟩ := four_sq_zero h
  obtain ⟨h0a, h0b⟩ := golden_int_zero e0
  obtain ⟨h1a, h1b⟩ := golden_int_zero e1
  obtain ⟨h2a, h2b⟩ := golden_int_zero e2
  obtain ⟨h3a, h3b⟩ := golden_int_zero e3
  exact Ico.ext h0a h1a h2a h3a h0b h1b h2b h3b

/-- A point whose second length vanishes is zero. -/
theorem eq_zero_of_perp_eq_zero (x : Ico) (h : Ico.perp x = 0) : x = icoZero := by
  rw [Ico.perp_eq_sum_sq] at h
  obtain ⟨e0, e1, e2, e3⟩ := four_sq_zero h
  obtain ⟨h0a, h0b⟩ := conj_int_zero e0
  obtain ⟨h1a, h1b⟩ := conj_int_zero e1
  obtain ⟨h2a, h2b⟩ := conj_int_zero e2
  obtain ⟨h3a, h3b⟩ := conj_int_zero e3
  exact Ico.ext h0a h1a h2a h3a h0b h1b h2b h3b

/-- **The spin squared of a point other than zero does not vanish.** -/
theorem N_ne_zero (x : Ico) (hx : x ≠ icoZero) : Ico.N x ≠ 0 := by
  intro h
  have hN : ((Ico.N x : ℤ) : ℝ) = 0 := by exact_mod_cast h
  rw [Ico.N_eq_par_mul_perp] at hN
  rcases mul_eq_zero.mp hN with h1 | h1
  · exact hx (eq_zero_of_par_eq_zero x h1)
  · exact hx (eq_zero_of_perp_eq_zero x h1)

theorem par_pos (x : Ico) (hx : x ≠ icoZero) : 0 < Ico.par x :=
  lt_of_le_of_ne (Ico.par_nonneg x) fun h => hx (eq_zero_of_par_eq_zero x h.symm)

theorem perp_pos (x : Ico) (hx : x ≠ icoZero) : 0 < Ico.perp x :=
  lt_of_le_of_ne (Ico.perp_nonneg x) fun h => hx (eq_zero_of_perp_eq_zero x h.symm)

/-- **The spin squared of a point other than zero is an integer at least one.** -/
theorem one_le_N (x : Ico) (hx : x ≠ icoZero) : 1 ≤ Ico.N x := by
  have h0 := Ico.N_nonneg x
  have h1 := N_ne_zero x hx
  omega

/-- **The two horizons are held together**: `par · perp ≥ 1` at every point other than zero. -/
theorem horizons_bound (x : Ico) (hx : x ≠ icoZero) : 1 ≤ Ico.par x * Ico.perp x := by
  rw [← Ico.N_eq_par_mul_perp]
  exact_mod_cast one_le_N x hx

/-! ## The dilation: `φ⁴` between the horizons at each level -/

lemma phi_psi_sq : (φ : ℝ) ^ 2 * ψ ^ 2 = 1 := by
  rw [← mul_pow, Real.goldenRatio_mul_goldenConj]
  norm_num

lemma psi_sq_pos : (0 : ℝ) < ψ ^ 2 := by
  have h : (ψ : ℝ) ≠ 0 := Real.goldenConj_ne_zero
  positivity

lemma par_iter_pos (x : Ico) (hp : 0 < Ico.par x) (k : ℕ) : 0 < Ico.par (Ico.up^[k] x) := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Ico.par_up]
    exact mul_pos (pow_pos Real.goldenRatio_pos 2) ih

lemma perp_iter_pos (x : Ico) (hq : 0 < Ico.perp x) (k : ℕ) : 0 < Ico.perp (Ico.up^[k] x) := by
  induction k with
  | zero => simpa using hq
  | succ k ih =>
    rw [Function.iterate_succ_apply', Ico.perp_up]
    exact mul_pos psi_sq_pos ih

/-- **One level up, the ratio of the two lengths is multiplied by exactly `φ⁴`.** -/
theorem ratio_up (x : Ico) (hq : 0 < Ico.perp x) :
    Ico.par (Ico.up x) / Ico.perp (Ico.up x) = φ ^ 4 * (Ico.par x / Ico.perp x) := by
  have hpq : Ico.par x / Ico.perp x * Ico.perp x = Ico.par x := div_mul_cancel₀ _ hq.ne'
  rw [Ico.par_up, Ico.perp_up, div_eq_iff (mul_pos psi_sq_pos hq).ne']
  linear_combination (-(φ ^ 4 * ψ ^ 2)) * hpq - (φ ^ 2 * Ico.par x) * phi_psi_sq

/-- **The touch angle of the pair of an icosian**: `½ log(par/perp)`. -/
def touchE (x : Ico) : ℝ := Real.log (Ico.par x / Ico.perp x) / 2

/-- **The frequency of the touch**: `log(par/perp)`, twice the touch angle. -/
def freqE (x : Ico) : ℝ := Real.log (Ico.par x / Ico.perp x)

lemma freqE_eq (x : Ico) : freqE x = 2 * touchE x := by
  unfold freqE touchE
  ring

/-- **One level up, the frequency grows by exactly `4 log φ`.** -/
theorem freqE_up (x : Ico) (hp : 0 < Ico.par x) (hq : 0 < Ico.perp x) :
    freqE (Ico.up x) = freqE x + 4 * Real.log φ := by
  have hφ : (0 : ℝ) < φ := Real.goldenRatio_pos
  unfold freqE
  rw [ratio_up x hq, Real.log_mul (pow_pos hφ 4).ne' (div_pos hp hq).ne', Real.log_pow]
  push_cast
  ring

/-- **One level up, the touch angle grows by exactly `2 log φ`**: two golden touches. -/
theorem touchE_up (x : Ico) (hp : 0 < Ico.par x) (hq : 0 < Ico.perp x) :
    touchE (Ico.up x) = touchE x + 2 * Real.log φ := by
  have h := freqE_up x hp hq
  rw [freqE_eq, freqE_eq] at h
  linarith

/-- **After `k` levels the touch angle has grown by `2k log φ`.** -/
theorem touchE_iterate (x : Ico) (hp : 0 < Ico.par x) (hq : 0 < Ico.perp x) (k : ℕ) :
    touchE (Ico.up^[k] x) = touchE x + 2 * k * Real.log φ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', touchE_up _ (par_iter_pos x hp k) (perp_iter_pos x hq k), ih]
    push_cast
    ring

/-- The propagator of the pair is the exponential of minus twice the touch angle. -/
lemma exp_neg_two_touchE (x : Ico) (hp : 0 < Ico.par x) (hq : 0 < Ico.perp x) :
    Real.exp (-(2 * touchE x)) = Ico.perp x / Ico.par x := by
  rw [← freqE_eq]
  unfold freqE
  rw [Real.exp_neg, Real.exp_log (div_pos hp hq), inv_div]

/-- **The propagator of the pair is multiplied by `φ⁻⁴` at each level of `E₈`.** -/
theorem propagator_up (x : Ico) :
    Ico.perp (Ico.up x) / Ico.par (Ico.up x) = φ⁻¹ ^ 4 * (Ico.perp x / Ico.par x) := by
  have hφ2 : (φ : ℝ) ^ 2 ≠ 0 := (pow_pos Real.goldenRatio_pos 2).ne'
  have hinv : (φ : ℝ)⁻¹ * φ = 1 := inv_mul_cancel₀ Real.goldenRatio_ne_zero
  have key : (ψ : ℝ) ^ 2 / φ ^ 2 = φ⁻¹ ^ 4 := by
    rw [div_eq_iff hφ2]
    linear_combination (φ⁻¹ ^ 2) * phi_psi_sq - (ψ ^ 2 + φ⁻¹ ^ 2) * (φ⁻¹ * φ + 1) * hinv
  rw [Ico.par_up, Ico.perp_up, mul_div_mul_comm, key]

/-- The mass squared of the pair is the spin squared times `cosh²` of the touch angle. -/
lemma cosh_sq_touchE (x : Ico) (hp : 0 < Ico.par x) (hq : 0 < Ico.perp x) :
    ((Ico.par x + Ico.perp x) / 2) ^ 2 = Ico.par x * Ico.perp x * Real.cosh (touchE x) ^ 2 := by
  have hr : 0 < Ico.par x / Ico.perp x := div_pos hp hq
  have h2 : Real.cosh (2 * touchE x) = (Ico.par x / Ico.perp x + Ico.perp x / Ico.par x) / 2 := by
    rw [← freqE_eq]
    unfold freqE
    rw [Real.cosh_log hr, inv_div]
  have hc : Real.cosh (touchE x) ^ 2 = (Real.cosh (2 * touchE x) + 1) / 2 := by
    have h1 := Real.cosh_sq (touchE x)
    have h3 := Real.cosh_two_mul (touchE x)
    linarith
  have e1 : Ico.par x / Ico.perp x * Ico.perp x = Ico.par x := div_mul_cancel₀ _ hq.ne'
  have e2 : Ico.perp x / Ico.par x * Ico.par x = Ico.perp x := div_mul_cancel₀ _ hp.ne'
  rw [hc, h2]
  linear_combination (-(Ico.par x) / 4) * e1 + (-(Ico.perp x) / 4) * e2

/-- **The ergospheres of the pair of an icosian touch at the imaginary angle `i · touchE`.** -/
theorem e8_ergo_touch (x : Ico) (hp : 0 < Ico.par x) (hq : 0 < Ico.perp x) :
    ergoOut ((Ico.par x + Ico.perp x) / 2) (Ico.par x * Ico.perp x) (Real.cosh (touchE x))
        = (Ico.par x + Ico.perp x) / 2 ∧
      ergoIn ((Ico.par x + Ico.perp x) / 2) (Ico.par x * Ico.perp x) (Real.cosh (touchE x))
        = (Ico.par x + Ico.perp x) / 2 :=
  ergo_touch_of (cosh_sq_touchE x hp hq)

/-! ## The touch of an `E₈` point is rational, and zero or bounded below by the spin -/

/-- The sum of the two lengths is an integer. -/
lemma par_add_perp (x : Ico) : Ico.par x + Ico.perp x = 2 * (Ico.A x : ℝ) + (Ico.B x : ℝ) := by
  simp only [Ico.par, Ico.perp]
  linear_combination (Ico.B x : ℝ) * Real.goldenRatio_add_goldenConj

/-- The square of their difference is five times a square of an integer. -/
lemma par_sub_perp_sq (x : Ico) : (Ico.par x - Ico.perp x) ^ 2 = 5 * (Ico.B x : ℝ) ^ 2 := by
  simp only [Ico.par, Ico.perp]
  linear_combination ((Ico.B x : ℝ) ^ 2) * ((φ + ψ + 1) * Real.goldenRatio_add_goldenConj
    - 4 * Real.goldenRatio_mul_goldenConj)

/-- **The ladder value of an `E₈` point is rational**: `4 cosh²(touch) = (2A + B)²/N`. -/
theorem four_cosh_sq_touchE (x : Ico) (hp : 0 < Ico.par x) (hq : 0 < Ico.perp x) :
    4 * Real.cosh (touchE x) ^ 2 = (2 * (Ico.A x : ℝ) + (Ico.B x : ℝ)) ^ 2 / (Ico.N x : ℝ) := by
  rw [Ico.N_eq_par_mul_perp, ← par_add_perp, eq_div_iff (mul_pos hp hq).ne']
  linear_combination (-4 : ℝ) * cosh_sq_touchE x hp hq

/-- **`4 sinh²(touch) = 5B²/N`**: the touch of an `E₈` point is fixed by two integers. -/
theorem four_sinh_sq_touchE (x : Ico) (hp : 0 < Ico.par x) (hq : 0 < Ico.perp x) :
    4 * Real.sinh (touchE x) ^ 2 = 5 * (Ico.B x : ℝ) ^ 2 / (Ico.N x : ℝ) := by
  rw [Ico.N_eq_par_mul_perp, ← par_sub_perp_sq, eq_div_iff (mul_pos hp hq).ne']
  linear_combination (-4 : ℝ) * cosh_sq_touchE x hp hq
    - 4 * (Ico.par x * Ico.perp x) * Real.cosh_sq (touchE x)

/-- **The touch of an `E₈` point is zero or bounded below by its spin**: if the two lengths differ (`B ≠ 0`),
`4 sinh²(touch) ≥ 5/N`. -/
theorem touch_gap (x : Ico) (hx : x ≠ icoZero) (hB : Ico.B x ≠ 0) :
    5 / (Ico.N x : ℝ) ≤ 4 * Real.sinh (touchE x) ^ 2 := by
  have hN : (0 : ℝ) < (Ico.N x : ℝ) := by exact_mod_cast one_le_N x hx
  have h0 : 0 < Ico.B x ^ 2 := by positivity
  have h1 : 1 ≤ Ico.B x ^ 2 := by omega
  have hB1 : (1 : ℝ) ≤ (Ico.B x : ℝ) ^ 2 := by exact_mod_cast h1
  rw [four_sinh_sq_touchE x (par_pos x hx) (perp_pos x hx), div_le_div_iff₀ hN hN]
  have h := mul_le_mul_of_nonneg_right hB1 hN.le
  linarith

/-! ## The energy, the dilation and what compresses -/

/-- **The energy splits into a growing and a shrinking part**: `(φ − ψ) A = φ · perp − ψ · par`. -/
theorem energy_split (x : Ico) :
    (φ - ψ) * (Ico.A x : ℝ) = φ * Ico.perp x - ψ * Ico.par x := by
  simp only [Ico.par, Ico.perp]
  ring

/-- **One level up, the energy grows by the dilation `φ²`, less `φ` times the side that compresses.** -/
theorem A_up_dilate (x : Ico) :
    (Ico.A (Ico.up x) : ℝ) = φ ^ 2 * Ico.A x - φ * Ico.perp x := by
  rw [Ico.A_up]
  simp only [Ico.perp]
  push_cast
  linear_combination (-(Ico.A x : ℝ)) * Real.goldenRatio_sq
    + (Ico.B x : ℝ) * Real.goldenRatio_mul_goldenConj

/-- **What the energy lacks of pure dilation is the propagator of the touch**:
`(φ − ψ) A = (−ψ) par · (1 + φ² e^{−2·touch})`. -/
theorem energy_touch (x : Ico) (hp : 0 < Ico.par x) (hq : 0 < Ico.perp x) :
    (φ - ψ) * (Ico.A x : ℝ) = -ψ * Ico.par x * (1 + φ ^ 2 * Real.exp (-(2 * touchE x))) := by
  have e : Ico.perp x / Ico.par x * Ico.par x = Ico.perp x := div_mul_cancel₀ _ hp.ne'
  rw [exp_neg_two_touchE x hp hq, energy_split]
  linear_combination (ψ * φ ^ 2) * e + (φ * Ico.perp x) * Real.goldenRatio_mul_goldenConj

/-! ## What reads it -/

/-- **The cube-fixed pair of their slice reads the `E₈` pair**: a point `x₀ ≠ 0` of the icosians (with
`perp ≤ par`) and a rate `c > 0` such that at all large lattices some period `N > 0` has ladder value at least that of
`x₀` raised `k` levels, `2k ≥ c · a N + 2`: the pair of their kernel touches at least as deep as the `E₈` pair at
that level. An inequality, not an equality. -/
def A1gReadsE8At {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order) : Prop :=
  ∃ (c : ℝ) (x₀ : Ico), 0 < c ∧ x₀ ≠ icoZero ∧ Ico.perp x₀ ≤ Ico.par x₀ ∧
    ∀ᶠ x in o.fuse, ∃ N : ℕ, 0 < N ∧ ∃ k : ℕ, c * C.S.a x.1 * N + 2 ≤ 2 * (k : ℝ) ∧
      4 * Real.cosh (touchE (Ico.up^[k] x₀)) ^ 2
        ≤ sA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) N

/-- **The open step, if the cube-fixed pair reads the `E₈` pair.** The touch angle of their pair is then at least
that of the `E₈` pair, which grows by `2 log φ` for every level read, and the levels are linear in the physical
period. -/
theorem a1gRungAt_of_readsE8 {g : GaugeGroup} (C : YM.Family g.core) (hm : C.Makes) (o : YM.Extraction.Order)
    (h : A1gReadsE8At C o) : A1gRungAt C o := by
  obtain ⟨c, x₀, hc, hx₀, hle, hev⟩ := h
  have hp : 0 < Ico.par x₀ := par_pos x₀ hx₀
  have hq : 0 < Ico.perp x₀ := perp_pos x₀ hx₀
  have h0 : 0 ≤ touchE x₀ := by
    unfold touchE
    exact div_nonneg (Real.log_nonneg ((one_le_div hq).mpr hle)) (by norm_num)
  have hlog := log_φ_pos
  refine a1gRungAt_of_touch C hm o ⟨c, hc, ?_⟩
  filter_upwards [hev] with x hx
  obtain ⟨N, hN, k, hk, hs⟩ := hx
  have hit := touchE_iterate x₀ hp hq k
  have hk0 : 0 ≤ 2 * (k : ℝ) * Real.log φ :=
    mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg k)) hlog.le
  have hY0 : 0 ≤ touchE (Ico.up^[k] x₀) := by
    rw [hit]
    linarith
  have hc1 : 1 ≤ Real.cosh (touchE (Ico.up^[k] x₀)) := Real.one_le_cosh _
  have h4 : 4 ≤ sA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) N := by nlinarith
  obtain ⟨y, hy0, hy⟩ := exists_touch (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) N h4
  have hsq : Real.cosh (touchE (Ico.up^[k] x₀)) ^ 2 ≤ Real.cosh y ^ 2 := by
    rw [hy] at hs
    linarith
  have hcc : Real.cosh (touchE (Ico.up^[k] x₀)) ≤ Real.cosh y := by
    nlinarith [Real.cosh_pos y, Real.cosh_pos (touchE (Ico.up^[k] x₀))]
  have hYy : touchE (Ico.up^[k] x₀) ≤ y := by
    have h5 := Real.cosh_le_cosh.mp hcc
    rwa [abs_of_nonneg hY0, abs_of_nonneg hy0] at h5
  refine ⟨N, hN, y, hy0, hy, ?_⟩
  have h1 : (c * C.S.a x.1 * N + 2) * Real.log φ ≤ 2 * (k : ℝ) * Real.log φ :=
    mul_le_mul_of_nonneg_right hk hlog.le
  rw [hit] at hYy
  linarith

end YangMills.CubeSkeleton
