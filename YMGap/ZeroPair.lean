import Mathlib
import YMGap.SurfaceGravity
import YMGap.Level167Curves
import YMGap.Ramanujan167a
import YMGap.Ramanujan167b

/-!
# The pair of a zero and its mirror; a half-step family on the line (2026-11-17)

## Where this comes from

Tom, 2026-11-17: "okay chase this lfmbd is a game changer for what is going on it has dicherlt and L can we model ?";
on the model's reading of the pair, "Yes, Lean it". Later the same day, on the walk of the classes: "so basically
if you can't stay wihtin the ramajan cricle 2sqrt you break symetry"; "and its in phase with the lattice"; "so if
you're out you take a walk until you find phase closure"; "or for ym there is a gap and you just flips the little
blackholes and disapte heat"; "which should be releated to the tempature as well"; to "Put the heat-per-flip
identity into Lean and write this chain down?": "Yes, do it" (part 5).

The model is `scratch_lmfdb/dirichlet_model.py` on LMFDB's zeros of the Riemann zeta function and of twelve
Dirichlet `L`-functions (`dag/viewer/lfun.html`; PLAN.md, "The mechanism the connections give", the block on
LMFDB's Dirichlet `L`-functions). In it the time is `t = log x`, a zero `β + iγ` and its mirror `1 − β + iγ` under
the functional equation grow like `x^β` and `x^{1−β}`, and the pole of the completed zeta function at `s = 1` with
its mirror at `s = 0` grows like `x` and `1`. `YMGap/SurfaceGravity.lean` has the velocity of a pair of
eigenvalues. This file states the model's pair on it, and carries the statement to the place in this folder where
the same pair is an eigenvalue: the half-steps between lattice classes (`YMGap/LatticeClasses.lean`), whose bound
of Ramanujan is an input of the class doors (`YMGap/ClassClock.lean`).

## What is here

**1. The pair.** For `x > 0` and a real `β`:

* **`velocity_mirror`**: `velocity (x^β) (x^{1−β}) = tanh((β − ½) log x)`. `mirror_mul`: the two multiply to `x`.
* **`velocity_mirror_eq_zero_iff`**: for `x ≠ 1` it vanishes exactly at `β = ½`: on the line the pair is the
  extremal hole (`SurfaceGravity.velocity_eq_zero_iff`). `velocity_mirror_pos_iff`: for `x > 1` it is positive
  exactly to the right of the line.
* **`velocity_pole`**: the pole pair, `velocity x 1 = tanh(½ log x)`. `velocity_pole_eq_fold`,
  `tanh_half_log_eq_fold`: at `x = q` it is the velocity of the fold rung at `q`, horizons `q/2` and `½`
  (`SurfaceGravity.fold_velocity_q`): the vacuum of the walk at `q` is the pole pair at the time `log q`.
  `velocity_pole_pow`: at `x^k` the rapidity is `k` times that at `x`.
* `velocity_vacuum_state`: the vacuum against a state, `velocity x (x^β) = tanh((1 − β) log x / 2)`: the mass of a
  state at `β` is `1 − β`.
* **`abs_velocity_mirror_lt_pole`**: for `x > 1`, a mirror pair is slower than the pole pair exactly when
  `0 < β < 1`: inside the strip, and only there.

**2. The pair of an eigenvalue of the half-step.** `pairSum q β = q^β + q^{1−β}`: the eigenvalue `λ` whose local
factor `1 − λ q^{−s} + q^{1−2s}` is `(1 − q^{β−s})(1 − q^{1−β−s})`.

* `pairSum_one`: at `β = 1` it is `q + 1`, the vacuum. `pairSum_half`: on the line it is `2√q`.
* **`pairSum_sq_le_iff`**: for `q ≠ 1`, `(q^β + q^{1−β})² ≤ 4q` exactly when `β = ½`: a real pair meets the bound
  of Ramanujan only on the line. `pairSum_sq`: `(q^β + q^{1−β})² = 4q + (q^β − q^{1−β})²`.
* `velocitySq_pairSum`: the squared velocity of the Hecke pencil (`SurfaceGravity.velocitySq_pencil`) at a real
  pair is `tanh²((β − ½) log q)`.
* `exists_pairSum`: every `λ ≥ 2√q` is the sum of a real pair.

**3. A family on the line.** For a family of lattice classes with half-steps of norm `q`
(`HalfStepFamily`): `OnLine` says that an observable off the constants whose half-step sum has the square norm of
a real pair has that pair on the line.

* **`HalfStepFamily.ramanujan_iff_onLine`** (`onLine_of_ramanujan`, `ramanujan_of_onLine`): for `q > 1` the bound
  of Ramanujan is the statement that the family is on the line. No spectral theorem is used: the statement is on
  the square norm of the half-step sum of each observable.
* `HalfStepFamily.vacuum_pair`: the constants are the pair at `β = 1` (Ward: `q + 1` half-steps).
  **`HalfStepFamily.eigen_half`**: on the line, an eigen-observable off the constants whose eigenvalue is a real
  pair has `β = ½`. `HalfStepFamily.eigen_velocitySq_nonpos`: with the bound, every eigen-observable off the
  constants has squared velocity at most zero (a rotation), while the vacuum's is the pole pair's
  (`velocitySq_vacuum_eq_pole`).
* **At level 167** (no hypothesis): `level167_two_onLine`, `level167_three_onLine`, `level167_onLine_5_to_43`,
  `level167_onLine_47_to_97`: the family of the fifteen classes is on the line at every prime norm below 100.

**4. To the terminal.** `ClassTimeInputOnLine`, `ClassBlockInputOnLine`: the inputs of the class doors with the
bound of Ramanujan and `κ < 1` replaced by `q > 1` and `OnLine`. **`jointExistenceWithGap_of_classTime_onLine`**,
**`jointExistenceWithGap_of_classBlock_onLine`**: the terminal from them.

**5. The flip and its heat; the temperature.** For the hole of two eigenvalues `x > y > 0`
(`SurfaceGravity.kappaOut`, `kappaIn`): `hawking x y = κ₊/2π`, `hawkingIn x y = κ₋/2π`.

* `velocity_eq_hawking`: `velocity = 4π r₊ T`. `hawking_eq_zero_iff`, `hawking_pos_iff`: the temperature is zero
  exactly for the extremal hole and positive exactly when the eigenvalues are distinct.
* `hawking_ratio`: `T₋/T₊ = x/y`. **`hawking_boltzmann`**: for eigenvalues `a > b > 0` of one step and a period `N`,
  `T₊/T₋ = e^{−N m}` with `m = log(a/b)`: the ratio of the two horizons' temperatures is the Boltzmann factor of the
  gap, the period the inverse temperature. `velocity_thermal`: `velocity (a^N) (b^N) = tanh(N m/2)`.
  `fold_hawking`: for the fold rung `D`, `T = (D − 2)/(D(D − 1))/2π`.
* `fold_kappaOut_q`: the hole of the half-step of norm `q` has `κ₊ = (q − 1)/(q(q + 1))`.
  **`fold_kappaOut_two_three`**: it is `1/6` at the norm 2 and at the norm 3. **`fold_kappaOut_le`**,
  `fold_kappaOut_eq_iff`: over all `q > 0` it is at most `(√2 − 1)²`, the floor `(√q − 1)²` of the gap at the norm 2,
  with equality exactly at `q = 1 + √2`, between the two.
* For a family of lattice classes with half-steps of norm `q` (the hole with horizons `q/2`, `½`):
  `HalfStepFamily.kappa_eq_spin_sq`: what one averaged half-step keeps, `κ = 4q/(q + 1)²`, is the spin squared
  `a²/M²`. **`HalfStepFamily.one_sub_kappa_eq_velocity_sq`**: what it gives up is the velocity squared,
  `1 − κ = ((q − 1)/(q + 1))²`; `one_sub_kappa_eq_hawking_sq`: that is `(4π r₊ T)²`.
* **`HalfStepFamily.heat_per_flip`**: with the bound of Ramanujan, one averaged half-step of an observable off the
  constants gives up at least the squared velocity of the hole times its square norm.
  **`HalfStepFamily.ramanujan_iff_heat`**: the bound of Ramanujan is exactly that statement (`HeatPerFlip`).
  `level167_two_heat`: at level 167, norm 2, with no hypothesis: at least `1/9` (the temperature is `1/(12π)`).
* Doors: `ClassTimeInputHeat`, `ClassBlockInputHeat`, **`jointExistenceWithGap_of_classTime_heat`**,
  **`jointExistenceWithGap_of_classBlock_heat`**: the class doors with the bound written as the heat of a flip.

No temperature of the Wilson theory is defined: `hawking` is the surface gravity of the hole of two eigenvalues
over `2π`, a definition on a pair of positive reals.

## What it gives, and what it does not

In the model's variable, row M4 of the plan ("only the vacuum falls") is one statement: the vacuum is the pair at
`β = 1`, and every other pair is at `β = ½`. For the half-steps between lattice classes that statement is the
bound of Ramanujan (part 3), it is a theorem at level 167 for the primes below 100, and it is the hypothesis of the
class doors (part 4).

* No `L`-function and no zero of one is in this file. The pairs are the real numbers `x^β` and `x^{1−β}`. That the
  zeros of a Dirichlet `L`-function are on the line is its Riemann hypothesis; it is not stated or used here.
* An eigenvalue inside the bound has a complex pair, not a real one: for it the statement is
  `eigen_velocitySq_nonpos`, and `OnLine` says nothing more.
* The doors are the class doors with their hypothesis rewritten. The class model of the Wilson theory that they
  ask for (`ClassTimeModel`, `ClassBlockModel`) is open, as before. This is not a proof of `WordLossContraction`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.ZeroPair

open YangMills.SurfaceGravity

/-! ## 1. The pair of a zero and its mirror -/

section Pair

variable {x : ℝ}

/-- The two of a mirror pair multiply to `x`. -/
theorem mirror_mul (hx : 0 < x) (β : ℝ) : x ^ β * x ^ (1 - β) = x := by
  have h : β + (1 - β) = 1 := by ring
  rw [← Real.rpow_add hx, h, Real.rpow_one]

/-- **The velocity of a zero and its mirror**: for the pair `x^β`, `x^{1−β}` it is `tanh((β − ½) log x)`. -/
theorem velocity_mirror (hx : 0 < x) (β : ℝ) :
    velocity (x ^ β) (x ^ (1 - β)) = Real.tanh ((β - 1 / 2) * Real.log x) := by
  have h := velocity_param (Real.exp_pos (Real.log x / 2)) ((β - 1 / 2) * Real.log x)
  have e1 : x ^ β = Real.exp (Real.log x / 2) * Real.exp ((β - 1 / 2) * Real.log x) := by
    rw [Real.rpow_def_of_pos hx, ← Real.exp_add]
    congr 1
    ring
  have e2 : x ^ (1 - β) = Real.exp (Real.log x / 2) * Real.exp (-((β - 1 / 2) * Real.log x)) := by
    rw [Real.rpow_def_of_pos hx, ← Real.exp_add]
    congr 1
    ring
  rw [e1, e2, h]

/-- **It vanishes exactly on the line** `β = ½`: there the pair is the extremal hole. -/
theorem velocity_mirror_eq_zero_iff (hx : 0 < x) (hx1 : x ≠ 1) (β : ℝ) :
    velocity (x ^ β) (x ^ (1 - β)) = 0 ↔ β = 1 / 2 := by
  have hl : Real.log x ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hx hx1
  rw [velocity_eq_zero_iff (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hx _),
    Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx, Real.exp_eq_exp]
  constructor
  · intro h
    have h2 := mul_left_cancel₀ hl h
    linarith
  · intro h
    rw [h]
    norm_num

/-- For `x > 1` the velocity is positive exactly to the right of the line. -/
theorem velocity_mirror_pos_iff (hx : 1 < x) (β : ℝ) :
    0 < velocity (x ^ β) (x ^ (1 - β)) ↔ 1 / 2 < β := by
  have h0 : 0 < x := by linarith
  rw [velocity_pos_iff (Real.rpow_pos_of_pos h0 _) (Real.rpow_pos_of_pos h0 _),
    Real.rpow_lt_rpow_left_iff hx]
  constructor <;> intro h <;> linarith

/-- **The pole pair**: the pair `x`, `1` (the poles of the completed zeta function at `s = 1` and `s = 0`, at the
time `log x`) has velocity `tanh(½ log x)`. -/
theorem velocity_pole (hx : 0 < x) : velocity x 1 = Real.tanh (Real.log x / 2) := by
  have h := velocity_mirror hx 1
  rw [Real.rpow_one, sub_self, Real.rpow_zero] at h
  rw [h]
  congr 1
  ring

/-- **The pole pair at `x = q` is the vacuum of the walk at `q`**: the fold rung with horizons `q/2` and `½`
(`SurfaceGravity.fold_velocity_q`). Both are `(q − 1)/(q + 1)`. -/
theorem velocity_pole_eq_fold {q : ℝ} (hq : q + 1 ≠ 0) : velocity q 1 = velocity (q / 2) (1 / 2) := by
  rw [fold_velocity_q hq]
  rfl

/-- `tanh(½ log q)` is the velocity of the fold rung at `q`. -/
theorem tanh_half_log_eq_fold {q : ℝ} (hq : 0 < q) :
    Real.tanh (Real.log q / 2) = velocity (q / 2) (1 / 2) := by
  rw [← velocity_pole hq, velocity_pole_eq_fold (by linarith)]

/-- **The rapidity of the pole pair adds over the windings**: at `x^k` (the prime power `p^k`, at the time
`k log p`) it is `k` times the rapidity at `x`. -/
theorem velocity_pole_pow (hx : 0 < x) (k : ℕ) :
    velocity (x ^ k) 1 = Real.tanh (k * (Real.log x / 2)) := by
  rw [velocity_pole (pow_pos hx k), Real.log_pow]
  congr 1
  ring

/-- **The vacuum against a state**: the pair `x`, `x^β` has velocity `tanh((1 − β) log x / 2)`. In the time
`t = log x` the mass of a state at `β` is `1 − β`: one half on the line. -/
theorem velocity_vacuum_state (hx : 0 < x) (β : ℝ) :
    velocity x (x ^ β) = Real.tanh ((1 - β) * Real.log x / 2) := by
  have h := velocity_param (Real.exp_pos ((1 + β) * Real.log x / 2)) ((1 - β) * Real.log x / 2)
  have e1 : Real.exp ((1 + β) * Real.log x / 2) * Real.exp ((1 - β) * Real.log x / 2) = x := by
    have e : (1 + β) * Real.log x / 2 + (1 - β) * Real.log x / 2 = Real.log x := by ring
    rw [← Real.exp_add, e, Real.exp_log hx]
  have e2 : Real.exp ((1 + β) * Real.log x / 2) * Real.exp (-((1 - β) * Real.log x / 2)) = x ^ β := by
    rw [Real.rpow_def_of_pos hx, ← Real.exp_add]
    congr 1
    ring
  rw [← h, e1, e2]

/-- For a pair `X`, `Y` with product `XY`: it is slower than the pair `XY`, `1` exactly when `Y > 1`. -/
private lemma pair_lt_pole_iff {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    (X - Y) / (X + Y) < (X * Y - 1) / (X * Y + 1) ↔ 1 < Y := by
  have h1 : 0 < X * Y + 1 := by have := mul_pos hX hY; linarith
  rw [div_lt_div_iff₀ (add_pos hX hY) h1]
  have e : (X * Y - 1) * (X + Y) - (X - Y) * (X * Y + 1) = 2 * X * (Y + 1) * (Y - 1) := by ring
  have h2 : 0 < 2 * X * (Y + 1) := by positivity
  constructor
  · intro h
    by_contra hc
    have h3 : 2 * X * (Y + 1) * (Y - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h2.le (sub_nonpos.mpr (not_lt.mp hc))
    linarith
  · intro h
    have h3 : 0 < 2 * X * (Y + 1) * (Y - 1) := mul_pos h2 (sub_pos.mpr h)
    linarith

/-- **Inside the strip, and only there, a mirror pair is slower than the pole pair.** For `x > 1`:
`|velocity (x^β) (x^{1−β})| < velocity x 1` exactly when `0 < β < 1`. -/
theorem abs_velocity_mirror_lt_pole (hx : 1 < x) (β : ℝ) :
    |velocity (x ^ β) (x ^ (1 - β))| < velocity x 1 ↔ 0 < β ∧ β < 1 := by
  have h0 : 0 < x := by linarith
  have hX : 0 < x ^ β := Real.rpow_pos_of_pos h0 _
  have hY : 0 < x ^ (1 - β) := Real.rpow_pos_of_pos h0 _
  have hXY : x ^ β * x ^ (1 - β) = x := mirror_mul h0 β
  have h1X : 1 < x ^ β ↔ 0 < β := by
    have h := Real.rpow_lt_rpow_left_iff hx (y := 0) (z := β)
    rwa [Real.rpow_zero] at h
  have h1Y : 1 < x ^ (1 - β) ↔ β < 1 := by
    have h := Real.rpow_lt_rpow_left_iff hx (y := 0) (z := 1 - β)
    rw [Real.rpow_zero] at h
    rw [h]
    constructor <;> intro h' <;> linarith
  have hw : velocity x 1 = (x ^ β * x ^ (1 - β) - 1) / (x ^ β * x ^ (1 - β) + 1) := by
    rw [hXY]
    rfl
  have hw' : velocity x 1 = (x ^ (1 - β) * x ^ β - 1) / (x ^ (1 - β) * x ^ β + 1) := by
    rw [mul_comm (x ^ (1 - β)), hXY]
    rfl
  have hneg : -velocity (x ^ β) (x ^ (1 - β)) = (x ^ (1 - β) - x ^ β) / (x ^ (1 - β) + x ^ β) := by
    unfold velocity
    rw [add_comm (x ^ (1 - β)), ← neg_div, neg_sub]
  rw [abs_lt, ← h1X, ← h1Y]
  refine and_congr ?_ ?_
  · rw [neg_lt, hneg, hw']
    exact pair_lt_pole_iff hY hX
  · rw [hw]
    exact pair_lt_pole_iff hX hY

end Pair

/-! ## 2. The pair of an eigenvalue of the half-step -/

section Local

variable {q : ℝ}

/-- **The sum of a mirror pair at the base `q`**: the eigenvalue `λ` of a half-step of norm `q` whose local factor
`1 − λ q^{−s} + q^{1−2s}` is `(1 − q^{β−s})(1 − q^{1−β−s})`, with zeros at `Re s = β` and `Re s = 1 − β`. -/
def pairSum (q β : ℝ) : ℝ := q ^ β + q ^ (1 - β)

theorem pairSum_pos (hq : 0 < q) (β : ℝ) : 0 < pairSum q β :=
  add_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hq _)

/-- **The vacuum is the pair at `β = 1`**: `q + 1`. -/
theorem pairSum_one (q : ℝ) : pairSum q 1 = q + 1 := by
  unfold pairSum
  rw [Real.rpow_one, sub_self, Real.rpow_zero]

/-- On the line the sum is `2√q`. -/
theorem pairSum_half (q : ℝ) : pairSum q (1 / 2) = 2 * Real.sqrt q := by
  unfold pairSum
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  ring

/-- `(q^β + q^{1−β})² = 4q + (q^β − q^{1−β})²`. -/
theorem pairSum_sq (hq : 0 < q) (β : ℝ) : pairSum q β ^ 2 = 4 * q + (q ^ β - q ^ (1 - β)) ^ 2 := by
  have h := mirror_mul hq β
  unfold pairSum
  linear_combination 4 * h

/-- **A real pair meets the bound of Ramanujan only on the line.** For `q ≠ 1`:
`(q^β + q^{1−β})² ≤ 4q` exactly when `β = ½`. -/
theorem pairSum_sq_le_iff (hq : 0 < q) (hq1 : q ≠ 1) (β : ℝ) : pairSum q β ^ 2 ≤ 4 * q ↔ β = 1 / 2 := by
  rw [pairSum_sq hq]
  constructor
  · intro h
    have h2 : (q ^ β - q ^ (1 - β)) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    have h3 : q ^ β = q ^ (1 - β) := by
      have h4 := (pow_eq_zero_iff two_ne_zero).mp h2
      linarith
    exact (velocity_mirror_eq_zero_iff hq hq1 β).mp
      ((velocity_eq_zero_iff (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hq _)).mpr h3)
  · intro h
    subst h
    norm_num

/-- **The squared velocity of the Hecke pencil at a real pair** is `tanh²((β − ½) log q)`: the square of the
velocity of the mirror pair at the time `log q`. -/
theorem velocitySq_pairSum (hq : 0 < q) (β : ℝ) :
    velocitySq (pairSum q β / (2 * q)) (1 / q) = Real.tanh ((β - 1 / 2) * Real.log q) ^ 2 := by
  have hX := Real.rpow_pos_of_pos hq β
  have hY := Real.rpow_pos_of_pos hq (1 - β)
  have hs : q ^ β + q ^ (1 - β) ≠ 0 := (add_pos hX hY).ne'
  have h := mirror_mul hq β
  rw [velocitySq_pencil (pairSum_pos hq β).ne' hq, ← velocity_mirror hq β]
  unfold velocity pairSum
  rw [div_pow, eq_div_iff (pow_ne_zero 2 hs), sub_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hs)]
  linear_combination (4 : ℝ) * h

/-- At the vacuum the squared velocity of the pencil is the square of the pole pair's velocity. -/
theorem velocitySq_vacuum_eq_pole (hq : 0 < q) :
    velocitySq ((q + 1) / (2 * q)) (1 / q) = velocity q 1 ^ 2 := by
  rw [velocitySq_vacuum hq]
  rfl

/-- **Every `λ ≥ 2√q` is the sum of a real pair.** -/
theorem exists_pairSum {lam : ℝ} (hq : 1 < q) (hl0 : 0 ≤ lam) (hl : 4 * q ≤ lam ^ 2) :
    ∃ β : ℝ, pairSum q β = lam := by
  have hq0 : 0 < q := by linarith
  have hs2 : Real.sqrt (lam ^ 2 - 4 * q) ^ 2 = lam ^ 2 - 4 * q := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ Real.sqrt (lam ^ 2 - 4 * q) := Real.sqrt_nonneg _
  have hlam : 0 < lam := by
    rcases hl0.eq_or_lt with h | h
    · rw [← h] at hl
      norm_num at hl
      linarith
    · exact h
  have hr0 : 0 < (lam + Real.sqrt (lam ^ 2 - 4 * q)) / 2 := by linarith
  have hroot : ((lam + Real.sqrt (lam ^ 2 - 4 * q)) / 2) ^ 2
      - lam * ((lam + Real.sqrt (lam ^ 2 - 4 * q)) / 2) + q = 0 := by
    linear_combination (1 / 4 : ℝ) * hs2
  have hlq : Real.log q ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hq0 (ne_of_gt hq)
  generalize (lam + Real.sqrt (lam ^ 2 - 4 * q)) / 2 = r at hr0 hroot
  refine ⟨Real.log r / Real.log q, ?_⟩
  have e0 : Real.log q * (Real.log r / Real.log q) = Real.log r := by field_simp
  have e1 : q ^ (Real.log r / Real.log q) = r := by
    rw [Real.rpow_def_of_pos hq0, e0, Real.exp_log hr0]
  unfold pairSum
  rw [Real.rpow_sub hq0, Real.rpow_one, e1]
  have hr' : r ≠ 0 := hr0.ne'
  field_simp
  linear_combination hroot

/-- The real-variable core of `HalfStepFamily.ramanujan_of_onLine`: `B` and `N` are the square norms of the
half-step sum of an observable and of the observable. -/
private lemma bound_of_onLine {N B : ℝ} (hq : 1 < q) (hN : 0 ≤ N) (hB : 0 ≤ B) (h0 : N = 0 → B = 0)
    (h : ∀ β : ℝ, B = pairSum q β ^ 2 * N → N = 0 ∨ β = 1 / 2) : B ≤ 4 * q * N := by
  have hq0 : 0 < q := by linarith
  rcases hN.eq_or_lt with hz | hpos
  · rw [h0 hz.symm, ← hz]
    simp
  · by_contra hc
    have hc' : 4 * q * N < B := not_le.mp hc
    have hN' : N ≠ 0 := hpos.ne'
    have hl2 : Real.sqrt (B / N) ^ 2 = B / N := Real.sq_sqrt (div_nonneg hB hN)
    have h4 : 4 * q ≤ Real.sqrt (B / N) ^ 2 := by
      rw [hl2, le_div_iff₀ hpos]
      exact hc'.le
    obtain ⟨β, hβ⟩ := exists_pairSum hq (Real.sqrt_nonneg _) h4
    have he : B = pairSum q β ^ 2 * N := by
      rw [hβ, hl2]
      field_simp
    rcases h β he with hz | hhalf
    · exact hN' hz
    · have h5 := (pairSum_sq_le_iff hq0 (ne_of_gt hq) β).mpr hhalf
      have h6 := mul_le_mul_of_nonneg_right h5 hpos.le
      rw [← he] at h6
      linarith

end Local

end YangMills.ZeroPair

/-! ## 3. A family of lattice classes on the line -/

namespace YangMills.HalfStepFamily

open YangMills.ZeroPair YangMills.SurfaceGravity

variable {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-- **The family is on the line.** For an observable `u` of the classes off the constants (weighted sum zero): if
the square norm of its half-step sum is that of a real pair, `Σ m_i (Σ_j count i j · u_j)² = (q^β + q^{1−β})² Σ m_i u_i²`,
then `u` is zero or the pair is on the line, `β = ½`. For `q > 1` it is the bound of Ramanujan
(`ramanujan_iff_onLine`). -/
def OnLine : Prop :=
  ∀ u : ι → ℝ, (∑ i, F.mass i * u i = 0) → ∀ β : ℝ,
    ∑ i, F.mass i * (∑ j, (F.count i j : ℝ) * u j) ^ 2 = pairSum (F.q : ℝ) β ^ 2 * ∑ i, F.mass i * u i ^ 2 →
      (∑ i, F.mass i * u i ^ 2 = 0) ∨ β = 1 / 2

/-- The square norm of an observable vanishes only for the zero observable. -/
lemma eq_zero_of_norm_zero {u : ι → ℝ} (h : ∑ i, F.mass i * u i ^ 2 = 0) (i : ι) : u i = 0 := by
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (F.mass_pos i).le (sq_nonneg (u i)))).mp h i (Finset.mem_univ i)
  exact (pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp hi).resolve_left (F.mass_pos i).ne')

/-- **With the bound of Ramanujan the family is on the line.** -/
theorem onLine_of_ramanujan (hq : 1 < F.q) (h : F.Ramanujan) : F.OnLine := by
  intro u hu β he
  have hq' : (1 : ℝ) < (F.q : ℝ) := by exact_mod_cast hq
  have hN : 0 ≤ ∑ i, F.mass i * u i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (F.mass_pos i).le (sq_nonneg _)
  rcases hN.eq_or_lt with h0 | hpos
  · exact Or.inl h0.symm
  · right
    have hR := h u hu
    rw [he] at hR
    exact (pairSum_sq_le_iff (by linarith) (ne_of_gt hq') β).mp (le_of_mul_le_mul_right hR hpos)

/-- **A family on the line has the bound of Ramanujan.** If the bound failed for an observable, the ratio of the
two square norms would be the square of a real pair off the line (`exists_pairSum`). -/
theorem ramanujan_of_onLine (hq : 1 < F.q) (h : F.OnLine) : F.Ramanujan := by
  intro u hu
  refine bound_of_onLine (by exact_mod_cast hq)
    (Finset.sum_nonneg fun i _ => mul_nonneg (F.mass_pos i).le (sq_nonneg _))
    (Finset.sum_nonneg fun i _ => mul_nonneg (F.mass_pos i).le (sq_nonneg _)) ?_ (fun β he => h u hu β he)
  intro h0
  simp [F.eq_zero_of_norm_zero h0]

/-- **For `q > 1` the bound of Ramanujan is the statement that the family is on the line.** -/
theorem ramanujan_iff_onLine (hq : 1 < F.q) : F.Ramanujan ↔ F.OnLine :=
  ⟨F.onLine_of_ramanujan hq, F.ramanujan_of_onLine hq⟩

/-- **The constants are the pair at `β = 1`** (Ward: every lattice has `q + 1` half-step sublattices): the vacuum
is the pole pair. -/
theorem vacuum_pair (i : ι) : ∑ j, (F.count i j : ℝ) * 1 = pairSum (F.q : ℝ) 1 := by
  rw [pairSum_one]
  have h := F.ward i
  simp only [mul_one]
  exact_mod_cast h

/-- **On the line, an eigen-observable off the constants whose eigenvalue is a real pair has `β = ½`.** -/
theorem eigen_half (h : F.OnLine) {u : ι → ℝ} {β : ℝ} (hu : ∑ i, F.mass i * u i = 0) (hne : ∃ i, u i ≠ 0)
    (he : ∀ i, ∑ j, (F.count i j : ℝ) * u j = pairSum (F.q : ℝ) β * u i) : β = 1 / 2 := by
  have hsum : ∑ i, F.mass i * (∑ j, (F.count i j : ℝ) * u j) ^ 2
      = pairSum (F.q : ℝ) β ^ 2 * ∑ i, F.mass i * u i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [he i]; ring
  rcases h u hu β hsum with h0 | h0
  · obtain ⟨i, hi⟩ := hne
    exact absurd (F.eq_zero_of_norm_zero h0 i) hi
  · exact h0

/-- **With the bound, every eigen-observable off the constants is a rotation**: the squared velocity of the pair
of its eigenvalue is at most zero (`SurfaceGravity.velocitySq_nonpos_iff_ramanujan`). -/
theorem eigen_velocitySq_nonpos (h : F.Ramanujan) (hq : 0 < F.q) {u : ι → ℝ} {lam : ℝ} (hl : lam ≠ 0)
    (hu : ∑ i, F.mass i * u i = 0) (hne : ∃ i, u i ≠ 0)
    (he : ∀ i, ∑ j, (F.count i j : ℝ) * u j = lam * u i) :
    velocitySq (lam / (2 * (F.q : ℝ))) (1 / (F.q : ℝ)) ≤ 0 := by
  have hq' : (0 : ℝ) < (F.q : ℝ) := by exact_mod_cast hq
  have hN : 0 ≤ ∑ i, F.mass i * u i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (F.mass_pos i).le (sq_nonneg _)
  have hpos : 0 < ∑ i, F.mass i * u i ^ 2 := by
    rcases hN.eq_or_lt with h0 | h0
    · obtain ⟨i, hi⟩ := hne
      exact absurd (F.eq_zero_of_norm_zero h0.symm i) hi
    · exact h0
  have hsum : ∑ i, F.mass i * (∑ j, (F.count i j : ℝ) * u j) ^ 2 = lam ^ 2 * ∑ i, F.mass i * u i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [he i]; ring
  have hR := h u hu
  rw [hsum] at hR
  exact (velocitySq_nonpos_iff_ramanujan hl hq').mpr (le_of_mul_le_mul_right hR hpos)

/-- `κ < 1` for `q > 1`. -/
theorem kappa_lt_one_of_one_lt (hq : 1 < F.q) : F.kappa < 1 := by
  have hq' : (1 : ℝ) < (F.q : ℝ) := by exact_mod_cast hq
  unfold kappa
  rw [div_lt_one (by positivity)]
  nlinarith [mul_pos (sub_pos.mpr hq') (sub_pos.mpr hq')]

end YangMills.HalfStepFamily

/-! ### At level 167: on the line at every prime norm below 100 -/

namespace YangMills.ZeroPair

open YangMills.Ramanujan167

/-- **At level 167 the half-steps of norm 2 are on the line.** No hypothesis. -/
theorem level167_two_onLine : level167_two.OnLine :=
  level167_two.onLine_of_ramanujan (by decide) level167_two_ramanujan

/-- **At level 167 the half-steps of norm 3 are on the line.** No hypothesis. -/
theorem level167_three_onLine : level167_three.OnLine :=
  level167_three.onLine_of_ramanujan (by decide) level167_three_ramanujan

/-- **At level 167 the half-steps of every prime norm from 5 to 43 are on the line.** -/
theorem level167_onLine_5_to_43 :
    level167q5.OnLine ∧ level167q7.OnLine ∧ level167q11.OnLine ∧ level167q13.OnLine ∧ level167q17.OnLine
      ∧ level167q19.OnLine ∧ level167q23.OnLine ∧ level167q29.OnLine ∧ level167q31.OnLine
      ∧ level167q37.OnLine ∧ level167q41.OnLine ∧ level167q43.OnLine := by
  obtain ⟨h5, h7, h11, h13, h17, h19, h23, h29, h31, h37, h41, h43⟩ := ramanujan_5_to_43
  exact ⟨level167q5.onLine_of_ramanujan (by decide) h5, level167q7.onLine_of_ramanujan (by decide) h7,
    level167q11.onLine_of_ramanujan (by decide) h11, level167q13.onLine_of_ramanujan (by decide) h13,
    level167q17.onLine_of_ramanujan (by decide) h17, level167q19.onLine_of_ramanujan (by decide) h19,
    level167q23.onLine_of_ramanujan (by decide) h23, level167q29.onLine_of_ramanujan (by decide) h29,
    level167q31.onLine_of_ramanujan (by decide) h31, level167q37.onLine_of_ramanujan (by decide) h37,
    level167q41.onLine_of_ramanujan (by decide) h41, level167q43.onLine_of_ramanujan (by decide) h43⟩

/-- **At level 167 the half-steps of every prime norm from 47 to 97 are on the line.** -/
theorem level167_onLine_47_to_97 :
    level167q47.OnLine ∧ level167q53.OnLine ∧ level167q59.OnLine ∧ level167q61.OnLine ∧ level167q67.OnLine
      ∧ level167q71.OnLine ∧ level167q73.OnLine ∧ level167q79.OnLine ∧ level167q83.OnLine
      ∧ level167q89.OnLine ∧ level167q97.OnLine := by
  obtain ⟨h47, h53, h59, h61, h67, h71, h73, h79, h83, h89, h97⟩ := ramanujan_47_to_97
  exact ⟨level167q47.onLine_of_ramanujan (by decide) h47, level167q53.onLine_of_ramanujan (by decide) h53,
    level167q59.onLine_of_ramanujan (by decide) h59, level167q61.onLine_of_ramanujan (by decide) h61,
    level167q67.onLine_of_ramanujan (by decide) h67, level167q71.onLine_of_ramanujan (by decide) h71,
    level167q73.onLine_of_ramanujan (by decide) h73, level167q79.onLine_of_ramanujan (by decide) h79,
    level167q83.onLine_of_ramanujan (by decide) h83, level167q89.onLine_of_ramanujan (by decide) h89,
    level167q97.onLine_of_ramanujan (by decide) h97⟩

end YangMills.ZeroPair

/-! ## 5. The flip and its heat; the temperature -/

namespace YangMills.ZeroPair

open YangMills.SurfaceGravity YangMills.KerrOrbits

section Temperature

variable {x y : ℝ}

/-- **The Hawking temperature of the hole of two eigenvalues**: the outer surface gravity over `2π`
(`r₊ = x`, `r₋ = y`, `a² = xy`). -/
def hawking (x y : ℝ) : ℝ := kappaOut x y / (2 * Real.pi)

/-- The temperature of the inner horizon: `κ₋/2π`. -/
def hawkingIn (x y : ℝ) : ℝ := kappaIn x y / (2 * Real.pi)

/-- **The velocity is `4π r₊ T`**: the surface gravity times the horizon, in units of the temperature. -/
theorem velocity_eq_hawking (hx : 0 < x) (hy : 0 < y) : velocity x y = 4 * Real.pi * x * hawking x y := by
  rw [velocity_eq_kappaOut hx hy]
  unfold hawking
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp
  ring

/-- **Zero temperature is the extremal hole**: the two eigenvalues coincide, there is no gap. -/
theorem hawking_eq_zero_iff (hx : 0 < x) (hy : 0 < y) : hawking x y = 0 ↔ x = y := by
  have h := velocity_eq_hawking hx hy
  have hv := velocity_eq_zero_iff hx hy
  have h4 : 4 * Real.pi * x ≠ 0 := by positivity
  constructor
  · intro h0
    rw [h0, mul_zero] at h
    exact hv.mp h
  · intro hxy
    have h1 := hv.mpr hxy
    rw [h] at h1
    exact (mul_eq_zero.mp h1).resolve_left h4

/-- The temperature is positive exactly when the eigenvalues are distinct. -/
theorem hawking_pos_iff (hx : 0 < x) (hy : 0 < y) : 0 < hawking x y ↔ y < x := by
  have h4 : 0 < 4 * Real.pi * x := by positivity
  rw [← velocity_pos_iff hx hy, velocity_eq_hawking hx hy]
  exact (mul_pos_iff_of_pos_left h4).symm

/-- **The two horizons' temperatures are in the ratio of the eigenvalues**: `T₋/T₊ = x/y`. -/
theorem hawking_ratio (hy : 0 < y) (hxy : y < x) : hawkingIn x y / hawking x y = x / y := by
  have h2 : (2 * Real.pi) ≠ 0 := by positivity
  rw [← kappa_ratio hy hxy]
  unfold hawkingIn hawking
  rw [div_div_div_cancel_right₀ h2]

/-- **The Boltzmann factor of the gap.** For eigenvalues `a > b > 0` of one step and a period `N`, the ratio of the
temperatures of the two horizons is `e^{−N m}`, `m = log (a/b)`: the period is the inverse temperature. -/
theorem hawking_boltzmann {a b : ℝ} (hb : 0 < b) (hab : b < a) {N : ℕ} (hN : N ≠ 0) :
    hawking (a ^ N) (b ^ N) / hawkingIn (a ^ N) (b ^ N) = Real.exp (-(N * Real.log (a / b))) := by
  have ha : 0 < a := lt_trans hb hab
  have h := hawking_ratio (pow_pos hb N) (pow_lt_pow_left₀ hab hb.le hN)
  calc hawking (a ^ N) (b ^ N) / hawkingIn (a ^ N) (b ^ N)
      = (hawkingIn (a ^ N) (b ^ N) / hawking (a ^ N) (b ^ N))⁻¹ := (inv_div _ _).symm
    _ = (a ^ N / b ^ N)⁻¹ := by rw [h]
    _ = (b / a) ^ N := by rw [inv_div, div_pow]
    _ = Real.exp (-(N * Real.log (a / b))) := by
        rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (div_pos ha hb), ← inv_pow, inv_div]

/-- **The velocity at the period `N` is the thermal polarisation** `tanh(N m/2)` of two levels with the gap
`m = log (a/b)` at the inverse temperature `N`. -/
theorem velocity_thermal {a b : ℝ} (hb : 0 < b) (hab : b < a) (N : ℕ) :
    velocity (a ^ N) (b ^ N) = Real.tanh (N * Real.log (a / b) / 2) := by
  have ha : 0 < a := lt_trans hb hab
  have hA : a ^ N ≠ 0 := (pow_pos ha N).ne'
  have hs : a ^ N + b ^ N ≠ 0 := (add_pos (pow_pos ha N) (pow_pos hb N)).ne'
  have e : Real.exp (-(N * Real.log (a / b))) = b ^ N / a ^ N := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (div_pos ha hb), ← inv_pow, inv_div, div_pow]
  rw [tanh_half, e]
  unfold velocity
  field_simp

/-- The temperature of the fold rung `D` (horizons `(D − 1)/2` and `½`). -/
theorem fold_hawking {D : ℝ} (hD : 2 < D) :
    hawking ((D - 1) / 2) (1 / 2) = (D - 2) / (D * (D - 1)) / (2 * Real.pi) := by
  unfold hawking
  rw [(fold_kappa hD).2]

/-- The outer surface gravity of the hole of the half-step of norm `q` (horizons `q/2`, `½`): `(q − 1)/(q(q + 1))`. -/
theorem fold_kappaOut_q {q : ℝ} (hq : 0 < q) : kappaOut (q / 2) (1 / 2) = (q - 1) / (q * (q + 1)) := by
  have h0 : q ≠ 0 := hq.ne'
  have h1 : q + 1 ≠ 0 := by positivity
  unfold kappaOut YangMills.KerrOrbits.spinSq
  field_simp

/-- **The norms 2 and 3 have the same surface gravity**, `1/6`. -/
theorem fold_kappaOut_two_three : kappaOut (2 / 2) (1 / 2) = 1 / 6 ∧ kappaOut (3 / 2) (1 / 2) = 1 / 6 := by
  rw [fold_kappaOut_q (by norm_num), fold_kappaOut_q (by norm_num)]
  constructor <;> norm_num

/-- `(√2 − 1)² q(q + 1) − (q − 1)` is the square of `(√2 − 1) q − 1`. -/
private lemma hottest_key (q : ℝ) :
    (Real.sqrt 2 - 1) ^ 2 * (q * (q + 1)) - (q - 1) = ((Real.sqrt 2 - 1) * q - 1) ^ 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination q * h2

/-- **The surface gravity of the hole of a half-step is at most `(√2 − 1)²`**, the floor `(√q − 1)²` of the gap at
the norm 2. -/
theorem fold_kappaOut_le {q : ℝ} (hq : 0 < q) : kappaOut (q / 2) (1 / 2) ≤ (Real.sqrt 2 - 1) ^ 2 := by
  rw [fold_kappaOut_q hq, div_le_iff₀ (by positivity)]
  have h := hottest_key q
  have h0 := sq_nonneg ((Real.sqrt 2 - 1) * q - 1)
  linarith

/-- **It is reached exactly at `q = 1 + √2`**, between the norms 2 and 3. -/
theorem fold_kappaOut_eq_iff {q : ℝ} (hq : 0 < q) :
    kappaOut (q / 2) (1 / 2) = (Real.sqrt 2 - 1) ^ 2 ↔ q = 1 + Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h := hottest_key q
  rw [fold_kappaOut_q hq, div_eq_iff (by positivity)]
  constructor
  · intro he
    have hz : ((Real.sqrt 2 - 1) * q - 1) ^ 2 = 0 := by linarith
    have h' : (Real.sqrt 2 - 1) * q - 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp hz
    linear_combination (1 + Real.sqrt 2) * h' - q * h2
  · intro he
    rw [he]
    linear_combination (-(Real.sqrt 2 ^ 2 + Real.sqrt 2 - 1)) * h2

end Temperature

end YangMills.ZeroPair

namespace YangMills.HalfStepFamily

open YangMills.ZeroPair YangMills.SurfaceGravity YangMills.KerrOrbits

variable {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-- **What a flip keeps is the spin squared** of the hole of the half-step of norm `q` (horizons `q/2`, `½`):
`κ = 4q/(q + 1)² = a²/M²`. -/
theorem kappa_eq_spin_sq :
    F.kappa = YangMills.KerrOrbits.spinSq ((F.q : ℝ) / 2) (1 / 2)
      / YangMills.KerrOrbits.mass ((F.q : ℝ) / 2) (1 / 2) ^ 2 := by
  have hq : (F.q : ℝ) + 1 ≠ 0 := by positivity
  unfold kappa YangMills.KerrOrbits.spinSq YangMills.KerrOrbits.mass
  field_simp
  ring

/-- **What a flip gives up is the velocity squared** of that hole: `1 − κ = ((q − 1)/(q + 1))²`. -/
theorem one_sub_kappa_eq_velocity_sq : 1 - F.kappa = velocity ((F.q : ℝ) / 2) (1 / 2) ^ 2 := by
  have hq : (F.q : ℝ) + 1 ≠ 0 := by positivity
  rw [fold_velocity_q hq]
  unfold kappa
  field_simp
  ring

/-- ... and it is the temperature squared, in units of the horizon: `1 − κ = (4π r₊ T)²`, `r₊ = q/2`. -/
theorem one_sub_kappa_eq_hawking_sq (hq : 0 < F.q) :
    1 - F.kappa = (4 * Real.pi * ((F.q : ℝ) / 2) * hawking ((F.q : ℝ) / 2) (1 / 2)) ^ 2 := by
  have hq' : (0 : ℝ) < (F.q : ℝ) := by exact_mod_cast hq
  rw [F.one_sub_kappa_eq_velocity_sq, velocity_eq_hawking (by positivity) (by norm_num)]

/-- **Every flip off the constants gives up at least the squared velocity of the hole**: for an observable with
weighted sum zero, the square norm lost in one averaged half-step is at least `v²` times the square norm. -/
def HeatPerFlip : Prop :=
  ∀ u : ι → ℝ, F.walk.wsum u = 0 →
    velocity ((F.q : ℝ) / 2) (1 / 2) ^ 2 * F.walk.ip u u ≤ F.walk.sqLoss u

/-- **The heat of a flip**, from the bound of Ramanujan. -/
theorem heat_per_flip (h : F.Ramanujan) : F.HeatPerFlip := by
  intro u hu
  have hc := F.contracts h u hu
  have e : (1 - F.kappa) * F.walk.ip u u = F.walk.ip u u - F.kappa * F.walk.ip u u := by ring
  rw [← F.one_sub_kappa_eq_velocity_sq, e]
  unfold Walk.sqLoss
  linarith

/-- **The bound of Ramanujan is the statement that every flip off the constants gives up at least the squared
velocity of the hole.** -/
theorem ramanujan_iff_heat : F.Ramanujan ↔ F.HeatPerFlip := by
  constructor
  · exact F.heat_per_flip
  · intro h u hu
    have hq : (0 : ℝ) < (F.q : ℝ) + 1 := by positivity
    have hstep : ∀ i, F.walk.step u i = (∑ j, (F.count i j : ℝ) * u j) / ((F.q : ℝ) + 1) := fun i => by
      show ∑ j, (F.count i j : ℝ) / ((F.q : ℝ) + 1) * u j = _
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hh := h u hu
    have e : (1 - F.kappa) * F.walk.ip u u = F.walk.ip u u - F.kappa * F.walk.ip u u := by ring
    rw [← F.one_sub_kappa_eq_velocity_sq, e] at hh
    have hc : F.walk.ip (F.walk.step u) (F.walk.step u) ≤ F.kappa * F.walk.ip u u := by
      unfold Walk.sqLoss at hh
      linarith
    have e1 : F.walk.ip (F.walk.step u) (F.walk.step u)
        = (∑ i, F.mass i * (∑ j, (F.count i j : ℝ) * u j) ^ 2) / ((F.q : ℝ) + 1) ^ 2 := by
      show ∑ i, F.mass i * (F.walk.step u i * F.walk.step u i) = _
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by
        rw [hstep i, ← pow_two, div_pow, mul_div_assoc]
    have e2 : F.walk.ip u u = ∑ i, F.mass i * u i ^ 2 := by
      show ∑ i, F.mass i * (u i * u i) = _
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2, kappa, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)] at hc
    exact hc

end YangMills.HalfStepFamily

namespace YangMills.ZeroPair

open YangMills.SurfaceGravity

/-- **At level 167, norm 2, every flip off the constants gives up at least one ninth.** No hypothesis. The hole has
horizons `1` and `½`, velocity `1/3`, and temperature `1/(12π)`. -/
theorem level167_two_heat (u : Fin 15 → ℝ) (hu : level167_two.walk.wsum u = 0) :
    1 / 9 * level167_two.walk.ip u u ≤ level167_two.walk.sqLoss u := by
  have h := level167_two.heat_per_flip level167_two_ramanujan u hu
  have e : velocity ((level167_two.q : ℝ) / 2) (1 / 2) ^ 2 = 1 / 9 := by
    have hq : (level167_two.q : ℝ) = 2 := by simp [level167_two]
    rw [hq]
    unfold velocity
    norm_num
  rwa [e] at h

theorem level167_two_hawking : hawking ((level167_two.q : ℝ) / 2) (1 / 2) = 1 / (12 * Real.pi) := by
  have hq : (level167_two.q : ℝ) = 2 := by simp [level167_two]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [hq]
  unfold hawking kappaOut YangMills.KerrOrbits.spinSq
  field_simp
  norm_num

end YangMills.ZeroPair

/-! ## 4. To the terminal -/

namespace YangMills

open ClassClock

/-- **Reading A, on the line (open).** `ClassTimeInput` with the bound of Ramanujan and `κ < 1` replaced by
`q > 1` and `OnLine`: every family with their history and reference coupling above `6.5·10⁵` has, on some
half-step family on the line, a class model of its reference-level theory with the half-step as the time step. -/
def ClassTimeInputOnLine : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    (650000 : ℝ) < C.path.levels.clock.bar →
      ∃ (ι : Type) (_ : Fintype ι) (F : HalfStepFamily ι), 1 < F.q ∧ F.OnLine ∧
        Nonempty (ClassTimeModel C.path F)

/-- On the line with `q > 1` is the bound with `κ < 1`: reading A. -/
theorem classTimeInput_of_onLine (h : ClassTimeInputOnLine) : ClassTimeInput := by
  intro g hg C hm hbar
  obtain ⟨ι, _, F, hq, hL, hM⟩ := h g hg C hm hbar
  exact ⟨ι, inferInstance, F, F.ramanujan_of_onLine hq hL, F.kappa_lt_one_of_one_lt hq, hM⟩

/-- **The terminal from reading A on the line** and the two decay statements of the descent. It is
`jointExistenceWithGap_of_classTime` with the bound of Ramanujan written as: off the constants, every pair is at
`β = ½`. -/
theorem jointExistenceWithGap_of_classTime_onLine (h : ClassTimeInputOnLine) (h1 : ProjectedInputRef)
    (h2 : ConditionalInput) : JointExistenceWithGap :=
  jointExistenceWithGap_of_classTime (classTimeInput_of_onLine h) h1 h2

/-- **Reading B, on the line (open).** `ClassBlockInput` with the bound of Ramanujan and `κ < 1` replaced by
`q > 1` and `OnLine`. -/
def ClassBlockInputOnLine : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∃ (ι : Type) (_ : Fintype ι) (F : HalfStepFamily ι), 1 < F.q ∧ F.OnLine ∧
      Nonempty (ClassBlockModel C F)

/-- On the line with `q > 1` is the bound with `κ < 1`: reading B. -/
theorem classBlockInput_of_onLine (h : ClassBlockInputOnLine) : ClassBlockInput := by
  intro g hg C hm
  obtain ⟨ι, _, F, hq, hL, hM⟩ := h g hg C hm
  exact ⟨ι, inferInstance, F, F.ramanujan_of_onLine hq hL, F.kappa_lt_one_of_one_lt hq, hM⟩

/-- **The terminal from reading B on the line.** -/
theorem jointExistenceWithGap_of_classBlock_onLine (h : ClassBlockInputOnLine) : JointExistenceWithGap :=
  jointExistenceWithGap_of_classBlock (classBlockInput_of_onLine h)

/-- **Reading A, on the heat of a flip (open).** `ClassTimeInput` with the bound of Ramanujan and `κ < 1` replaced
by `q > 1` and `HeatPerFlip`. -/
def ClassTimeInputHeat : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    (650000 : ℝ) < C.path.levels.clock.bar →
      ∃ (ι : Type) (_ : Fintype ι) (F : HalfStepFamily ι), 1 < F.q ∧ F.HeatPerFlip ∧
        Nonempty (ClassTimeModel C.path F)

theorem classTimeInput_of_heat (h : ClassTimeInputHeat) : ClassTimeInput := by
  intro g hg C hm hbar
  obtain ⟨ι, _, F, hq, hL, hM⟩ := h g hg C hm hbar
  exact ⟨ι, inferInstance, F, F.ramanujan_iff_heat.mpr hL, F.kappa_lt_one_of_one_lt hq, hM⟩

/-- **The terminal from reading A on the heat of a flip** and the two decay statements of the descent: the class
door with the bound of Ramanujan written as "every flip off the constants gives up at least the squared velocity
of the hole". -/
theorem jointExistenceWithGap_of_classTime_heat (h : ClassTimeInputHeat) (h1 : ProjectedInputRef)
    (h2 : ConditionalInput) : JointExistenceWithGap :=
  jointExistenceWithGap_of_classTime (classTimeInput_of_heat h) h1 h2

/-- **Reading B, on the heat of a flip (open).** -/
def ClassBlockInputHeat : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∃ (ι : Type) (_ : Fintype ι) (F : HalfStepFamily ι), 1 < F.q ∧ F.HeatPerFlip ∧
      Nonempty (ClassBlockModel C F)

theorem classBlockInput_of_heat (h : ClassBlockInputHeat) : ClassBlockInput := by
  intro g hg C hm
  obtain ⟨ι, _, F, hq, hL, hM⟩ := h g hg C hm
  exact ⟨ι, inferInstance, F, F.ramanujan_iff_heat.mpr hL, F.kappa_lt_one_of_one_lt hq, hM⟩

/-- **The terminal from reading B on the heat of a flip.** -/
theorem jointExistenceWithGap_of_classBlock_heat (h : ClassBlockInputHeat) : JointExistenceWithGap :=
  jointExistenceWithGap_of_classBlock (classBlockInput_of_heat h)

end YangMills

#print axioms YangMills.ZeroPair.velocity_mirror
#print axioms YangMills.ZeroPair.velocity_mirror_eq_zero_iff
#print axioms YangMills.ZeroPair.velocity_pole_eq_fold
#print axioms YangMills.ZeroPair.abs_velocity_mirror_lt_pole
#print axioms YangMills.ZeroPair.pairSum_sq_le_iff
#print axioms YangMills.ZeroPair.velocitySq_pairSum
#print axioms YangMills.ZeroPair.exists_pairSum
#print axioms YangMills.HalfStepFamily.ramanujan_iff_onLine
#print axioms YangMills.HalfStepFamily.eigen_half
#print axioms YangMills.HalfStepFamily.eigen_velocitySq_nonpos
#print axioms YangMills.ZeroPair.level167_two_onLine
#print axioms YangMills.ZeroPair.level167_onLine_5_to_43
#print axioms YangMills.ZeroPair.level167_onLine_47_to_97
#print axioms YangMills.jointExistenceWithGap_of_classTime_onLine
#print axioms YangMills.jointExistenceWithGap_of_classBlock_onLine
#print axioms YangMills.ZeroPair.velocity_eq_hawking
#print axioms YangMills.ZeroPair.hawking_eq_zero_iff
#print axioms YangMills.ZeroPair.hawking_boltzmann
#print axioms YangMills.ZeroPair.velocity_thermal
#print axioms YangMills.HalfStepFamily.one_sub_kappa_eq_velocity_sq
#print axioms YangMills.HalfStepFamily.one_sub_kappa_eq_hawking_sq
#print axioms YangMills.HalfStepFamily.ramanujan_iff_heat
#print axioms YangMills.ZeroPair.level167_two_heat
#print axioms YangMills.jointExistenceWithGap_of_classTime_heat
#print axioms YangMills.jointExistenceWithGap_of_classBlock_heat
#print axioms YangMills.ZeroPair.fold_kappaOut_two_three
#print axioms YangMills.ZeroPair.fold_kappaOut_le
#print axioms YangMills.ZeroPair.fold_kappaOut_eq_iff
