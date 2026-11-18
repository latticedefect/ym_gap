import Mathlib
import YMGap.KerrOrbits
import YMGap.HorizonFlip
import YMGap.TimeDefectRoute
import YM.Mink.Boost

/-!
# The surface gravity of the hole of two eigenvalues: the dilation between the horizons (2026-11-17)

## Where this comes from

Tom, 2026-11-17: "is there any gravity dialation on ym to make it RH"; "Yes, do it"; "still do it and see if it
provides the key for other things".

The record under those words. rh-lean `intake/raw/plans_2026-11-07/kerr_complex_time/KerrComplexTime.lean` (read
there, not imported: another pin): for a Kerr hole `(M, a)` the surface gravities are
`κ± = (r₊ − r₋)/(2(r±² + a²))`, with `κ₊r₊ = κ₋r₋` (`kappa_mul`), `κ₋/κ₊ = r₊/r₋` (`kappa_ratio`),
`κ² + Ω² = 1/(4r²)` at each horizon (`kappa_sq_add_omega_sq`); time translation at a horizon is the boost
`(u, v) ↦ (e^{−κt}u, e^{κt}v)`, a dilation of the two light-cone coordinates (`boost_mul`); for the fold rung `D`,
`κ₋ = (D − 2)/D`, `κ₊ = (D − 2)/(D(D − 1))` (`foldKerr_kappa`); and `rh_iff_corner_temperature`. In this folder:
`YMGap/KerrOrbits.lean` (two eigenvalues `x, y` of the transfer step to the power of the period are the two
horizons, `2M = x + y`, `a² = xy`, spin `a/M = 1/cosh τ`), `YMGap/HorizonFlip.lean` (the fold rung, the partial
flip), `YMGap/TimeDefectRoute.lean` (the door from a gap of the slice spectra). This file states the surface
gravity of the hole of two eigenvalues and what it is equal to elsewhere in the folder.

## What is here

**1. The surface gravities of two eigenvalues.** For `x, y > 0`: `kappaOut x y`, `kappaIn x y` (rh-lean's `kp`,
`km` at `r₊ = x`, `r₋ = y`, `a² = xy`) and the dimensionless `velocity x y = (x − y)/(x + y)`.

* `velocity_eq_kappaOut`, `velocity_eq_kappaIn`, `kappa_mul`: `velocity = 2κ₊r₊ = 2κ₋r₋`.
* **`kappa_ratio`**: `κ₋/κ₊ = x/y`. The dilation between the two horizons is the ratio of the two eigenvalues.
* **`gap_eq_log_dilation`**: for eigenvalues `a > b > 0` of one step and a period `N`,
  `log (κ₋/κ₊) = N · log (a/b)`: the gap times the period is the logarithm of that dilation.
* `velocity_pos_iff`, `velocity_eq_zero_iff`: it is positive exactly when the eigenvalues are distinct, and zero
  exactly when they coincide (the extremal hole, no gap).
* **`velocity_sq_add_spin_sq`**: `velocity² + (a/M)² = 1`. The spin of `KerrOrbits` and the velocity are the two
  sides of one angle (rh-lean's `kappa_sq_add_omega_sq` for this hole).
* **`velocity_param`**, `kappa_ratio_param`, `tanh_half`: with `x = g e^τ`, `y = g e^{−τ}` the velocity is `tanh τ`
  and the dilation is `e^{2τ}`. With `x/y = e^{Nm}`: `velocity = tanh(Nm/2)`.

**2. Composition.** `velocity_mul`: when two steps are composed (eigenvalues multiply), the velocities compose by
`(v₁ + v₂)/(1 + v₁v₂)`; `velocity_sq`: doubling the period gives `2v/(1 + v²)`. The rapidity `τ = Nm/2` is
additive in the period. `one_sub_velocity_sq`: `1 − v₂ = (1 − v)²/(1 + v²)`. **`defect_double`**: for two eigenvalues the
doubling defect `d = 1 − Z(2N)/Z(N)²` obeys the exact recursion `d ↦ d²/(2(1 − d)²)`: the squaring of the trace
route (`TraceConcentration.Spectrum.p_double_le` is its inequality for any spectrum) is this composition law.
**`velocity_one_pow`**: a loop of `k` links of letter `e^{−2τ}` has velocity `tanh(kτ)`: the rapidity adds over the
links of a loop as it does over the steps of time (`WordHolonomy.word_sq_le`, `PlaquetteLetter.kin_plaquette` are the
statements on the kinetic step: a word contracts once for each of its links). `ratio_eq_cayley`, `velocity_cayley`:
the ratio and the velocity are exchanged by `u ↦ (1 − u)/(1 + u)`. `velocity_two_state`: for a link with two
values the ratio is `tanh β` and the velocity is `e^{−2β}`, the weight of one flip.

**3. The same number elsewhere in the folder.**

* **`double_ratio_velocity`**, **`triple_ratio_velocity`**, `odd_over_even_velocity`: `Z(2N)/Z(N)² = (1 + v²)/2`,
  `Z(3N)/Z(N)³ = (1 + 3v²)/4`, and the odd trace over the even is `(1 − v²)/(3 + v²)` (`KerrOrbits.double_ratio`,
  `triple_ratio`, `EvenOddTrace`).
* **`ratio_le_iff_velocity`**, `velocity_ge_of_ratio_le`: a bound `y/x ≤ r` on the ratio of two eigenvalues is the
  floor `(1 − r)/(1 + r)` on the velocity; a Doeblin floor `y ≤ (1 − c) x` gives `velocity ≥ c/(2 − c)`.
* `fold_pair`, **`fold_velocity`**, `fold_velocity_q`, `fold_kappa`: for the fold rung `D` of `HorizonFlip` (horizons
  `½` and `(D − 1)/2`) the velocity is `(D − 2)/D = (q − 1)/(q + 1)`, `κ₋ = (D − 2)/D`, `κ₊ = (D − 2)/(D(D − 1))`.
* **`foldFlipAt_scale`**: the partial flip of `HorizonFlip` at the fraction `1/D` is the copy scaled by the velocity
  about `M`. `fold_share`: `1/D` is the inner horizon's share `r₋/(r₊ + r₋)`, and `velocity = 1 − 2 · share`.
* **`velocity_walk_angle`**: with the walk angle `cos² θ = 1/(q + 1)` of the plan's row Γ1, the velocity is
  `−cos 2θ = sin 2(θ − π/4)`: the distance of the angle from `π/4`.
* `velocitySq`, `velocitySq_pair`, `velocitySq_pencil`, **`velocitySq_nonpos_iff_ramanujan`**, `velocitySq_vacuum`:
  for the Hecke pencil `1 − λz + qz²` (roots with sum `λ/q` and product `1/q`) the squared velocity is `1 − 4q/λ²`.
  It is nonpositive exactly when `λ² ≤ 4q` (the Ramanujan bound: the horizons are complex, the boost is a rotation),
  and at the vacuum `λ = q + 1` it is `((q − 1)/(q + 1))²`.

**5. The same pair in the submission's boost** (`YM/Mink/Boost.lean`, read 2026-11-17; Tom: "take a look at
surface gravity in the ym proof"; "Yes, do it"). Their proof has no surface gravity and no thermal statement. It
has the boost, in the reconstruction (P8): `Ray.shift r` with `time ↦ cosh r · time + sinh r · along`
(`newClock`, `newProjection`), rapidities add (`adds`, `boost_add`), `speed` and `rapidity = artanh speed`
(`YM/Next/BOUNDARY/Decomposition.lean`), and the time reflection `Θ`, with which a boost generator anticommutes and
a rotation generator commutes (`Coordinates.time_parity`, `Derived.tangent_parts`).

* **`boost_rest`**, **`boost_lightcone`**: for `x = a e^τ`, `y = a e^{−τ}` their boost of rapidity `τ` takes the
  vector at rest of length `a` to the vector with time component `M = (x + y)/2` and component `(x − y)/2` along
  the boost; its light-cone components are the horizons `x` and `y`.
* **`boost_speed`**: the velocity of the pair is the speed of the boost. **`boost_shell`**: time² − along² = `a²`:
  the spin is the rest mass, and `a/M` is one over the Lorentz factor.
* **`boost_flip`**: the boost of rapidity `−τ` has the light-cone components exchanged: the flip `r ↦ 2M − r`.
* `shift_iterate`, **`boost_period`**: `N` steps on the pair are `N` applications of the boost of one step.
* **`velocity_boosted`**, **`velocity_rest_le_boosted`**: the two boosts are different and tied. A state of mass
  `μ` boosted by the rapidity `η` has energy `μ cosh η`; over a time `t` its pair with the vacuum has rapidity
  `(tμ/2) cosh η`, so the boost of space-time multiplies the rapidity of the pair by its Lorentz factor, and the
  state at rest is the slowest.

Where their proof joins the boost to the time step (read 2026-11-17: `YM/Next/BOUNDARY/Core.lean` in full,
`YM/Heat/Lift.lean`, `YM/Fields/Spectrum.lean`, `YM/Fields/System.lean`): `Heat/Lift` lifts the time semigroup of a
chamber to the unitary translations `unit` with a joint spectral measure `ℚmeasure` on energy–momentum (its header
says "no spectral gap"); `Core` attaches the field Hilbert space, on which the Poincaré group acts covariantly
(`Symmetries`), isometrically into the chamber, intertwining the translations (`Intervenes.across`), with the
momentum measure of a field vector equal to the `ℚmeasure` of its image (`Attachment.measures`,
`Attachment.projections`). So on field vectors the spectrum of the time step is carried by a boost-covariant
measure; `velocity_boosted` is that statement on one mass shell.

These are statements about one pair of positive numbers and their boost of a four-vector. They do not say that the
transfer step of the Wilson theory is a Lorentz boost of space-time: in their proof the boost acts on space-time
after the limit, and here it is read on the two eigenvalues before it.

**4. To the terminal.** `SliceVelocity`, `sliceRatio_iff_sliceVelocity`, `FamilySliceVelocity`,
`familySliceGap_iff_velocity`, `FamilySliceVelocityInput`, `familySliceGapInput_iff_velocity`, and the door
**`jointExistenceWithGap_of_surfaceGravity`**: a floor `tanh(Δ a_N / 2)` on the velocity of every pair (vacuum,
other eigenvalue) of the slice spectra along the family, with T7 (`SliceTransferBridge`), gives the terminal. It is
`jointExistenceWithGap_of_sliceGap` with its hypothesis written on the surface gravity; the two hypotheses are
equivalent.

## What this gives and what it does not

One number, `v = 2κr` at either horizon, is the same as: `tanh` of half the gap times the period; one minus twice
the inner horizon's share; the scale of the partial flip at the fraction `1/D`; minus the cosine of twice the walk
angle; and the variable in which the doubling and the tripling ratios are polynomials. Its square changes sign at
the Ramanujan bound. These are identities between statements already in the folder.

It proves no input. `FamilySliceVelocityInput` is `FamilySliceGapInput` in another variable and is open, and T7 is
open. A floor on the velocity uniform in the volume is the open statement, not a consequence of anything here: the
finite-volume floor is `velocity_ge_of_ratio_le` at the constant of `FiniteVolumeGap`, which tends to zero with
the volume.

It does not turn the Yang–Mills gap into the Riemann hypothesis. In rh-lean, `rh_iff_corner_temperature` is about
the corner line `r = M` of the rungs `2 < D ≤ 4` as the hole is cooled toward extremal; the gap is the statement
that the hole of the transfer step is not extremal, uniformly in the volume. What the two share is the hole, its
flip and this dilation. No statement of rh-lean is imported or used here.

The surface gravities are the formulas with these symbols; no metric is in this file. The Kerr reading is exact
for two eigenvalues; for a longer spectrum the statements are about each pair (vacuum, other eigenvalue).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.SurfaceGravity

open YangMills.KerrOrbits

/-! ## 1. The surface gravities of two eigenvalues -/

section Pair

variable {x y : ℝ}

/-- The outer surface gravity `κ₊ = (r₊ − r₋)/(2(r₊² + a²))` of the hole of two eigenvalues, `r₊ = x`, `r₋ = y`,
`a² = xy`. -/
def kappaOut (x y : ℝ) : ℝ := (x - y) / (2 * (x ^ 2 + spinSq x y))

/-- The inner surface gravity `κ₋ = (r₊ − r₋)/(2(r₋² + a²))`. -/
def kappaIn (x y : ℝ) : ℝ := (x - y) / (2 * (y ^ 2 + spinSq x y))

/-- The velocity of the pair: `(x − y)/(x + y)`. -/
def velocity (x y : ℝ) : ℝ := (x - y) / (x + y)

/-- `velocity = 2 κ₊ r₊`. -/
theorem velocity_eq_kappaOut (hx : 0 < x) (hy : 0 < y) : velocity x y = 2 * kappaOut x y * x := by
  unfold velocity kappaOut spinSq
  have h : x + y ≠ 0 := (add_pos hx hy).ne'
  have hx' : x ≠ 0 := hx.ne'
  have e : 2 * (x ^ 2 + x * y) = 2 * x * (x + y) := by ring
  rw [e, div_eq_iff h]
  field_simp

/-- `velocity = 2 κ₋ r₋`. -/
theorem velocity_eq_kappaIn (hx : 0 < x) (hy : 0 < y) : velocity x y = 2 * kappaIn x y * y := by
  unfold velocity kappaIn spinSq
  have h : x + y ≠ 0 := (add_pos hx hy).ne'
  have hy' : y ≠ 0 := hy.ne'
  have e : 2 * (y ^ 2 + x * y) = 2 * y * (x + y) := by ring
  rw [e, div_eq_iff h]
  field_simp

/-- `κ₊ r₊ = κ₋ r₋`. -/
theorem kappa_mul (hx : 0 < x) (hy : 0 < y) : kappaOut x y * x = kappaIn x y * y := by
  have h1 := velocity_eq_kappaOut hx hy
  have h2 := velocity_eq_kappaIn hx hy
  linarith

/-- The velocity is positive exactly when the eigenvalues are distinct, the larger first. -/
theorem velocity_pos_iff (hx : 0 < x) (hy : 0 < y) : 0 < velocity x y ↔ y < x := by
  unfold velocity
  rw [div_pos_iff_of_pos_right (add_pos hx hy), sub_pos]

/-- The velocity vanishes exactly when the eigenvalues coincide: the extremal hole. -/
theorem velocity_eq_zero_iff (hx : 0 < x) (hy : 0 < y) : velocity x y = 0 ↔ x = y := by
  unfold velocity
  rw [div_eq_zero_iff, sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h (add_pos hx hy).ne'
  · exact fun h => Or.inl h

/-- **The dilation between the horizons is the ratio of the eigenvalues**: `κ₋/κ₊ = x/y`. -/
theorem kappa_ratio (hy : 0 < y) (hxy : y < x) : kappaIn x y / kappaOut x y = x / y := by
  have hx : 0 < x := lt_trans hy hxy
  have hm := kappa_mul hx hy
  have hk : 0 < kappaOut x y := by
    have hv := (velocity_pos_iff hx hy).mpr hxy
    rw [velocity_eq_kappaOut hx hy] at hv
    by_contra hneg
    nlinarith [mul_nonneg (neg_nonneg.mpr (not_lt.mp hneg)) hx.le]
  rw [div_eq_div_iff hk.ne' hy.ne']
  linarith

/-- **`velocity² + (a/M)² = 1`**: the velocity and the spin are the two sides of one angle. -/
theorem velocity_sq_add_spin_sq (hx : 0 < x) (hy : 0 < y) :
    velocity x y ^ 2 + spinSq x y / mass x y ^ 2 = 1 := by
  unfold velocity spinSq mass
  have h : x + y ≠ 0 := (add_pos hx hy).ne'
  field_simp
  ring

/-- **The velocity is `tanh τ`** for the pair `g e^τ`, `g e^{−τ}`. -/
theorem velocity_param {g : ℝ} (hg : 0 < g) (τ : ℝ) :
    velocity (g * Real.exp τ) (g * Real.exp (-τ)) = Real.tanh τ := by
  unfold velocity
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h1 : g * Real.exp τ + g * Real.exp (-τ) ≠ 0 := by positivity
  have h2 : (Real.exp τ + Real.exp (-τ)) / 2 ≠ 0 := by positivity
  rw [div_eq_div_iff h1 h2]
  ring

/-- `tanh (δ/2) = (1 − e^{−δ})/(1 + e^{−δ})`: the velocity of the pair `1`, `e^{−δ}`. -/
theorem tanh_half (δ : ℝ) : Real.tanh (δ / 2) = velocity 1 (Real.exp (-δ)) := by
  have h := velocity_param (Real.exp_pos (-(δ / 2))) (δ / 2)
  have e1 : Real.exp (-(δ / 2)) * Real.exp (δ / 2) = 1 := by rw [← Real.exp_add]; simp
  have e2 : Real.exp (-(δ / 2)) * Real.exp (-(δ / 2)) = Real.exp (-δ) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1, e2] at h
  exact h.symm

/-- The dilation between the horizons is `e^{2τ}`. -/
theorem kappa_ratio_param {g τ : ℝ} (hg : 0 < g) (hτ : 0 < τ) :
    kappaIn (g * Real.exp τ) (g * Real.exp (-τ)) / kappaOut (g * Real.exp τ) (g * Real.exp (-τ)) =
      Real.exp (2 * τ) := by
  have hy : 0 < g * Real.exp (-τ) := mul_pos hg (Real.exp_pos _)
  have hxy : g * Real.exp (-τ) < g * Real.exp τ :=
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hg
  rw [kappa_ratio hy hxy, mul_div_mul_left _ _ hg.ne', ← Real.exp_sub]
  congr 1
  ring

/-- **The gap times the period is the logarithm of the dilation between the horizons**: for eigenvalues
`a > b > 0` of one step and a period `N`, `log (κ₋/κ₊) = N · log (a/b)`. -/
theorem gap_eq_log_dilation {a b : ℝ} (hb : 0 < b) (hab : b < a) {N : ℕ} (hN : N ≠ 0) :
    Real.log (kappaIn (a ^ N) (b ^ N) / kappaOut (a ^ N) (b ^ N)) = N * Real.log (a / b) := by
  rw [kappa_ratio (pow_pos hb N) (pow_lt_pow_left₀ hab hb.le hN), ← div_pow, Real.log_pow]

/-- **A bound on the ratio of two eigenvalues is a floor on the velocity**: `y/x ≤ r` exactly when
`(1 − r)/(1 + r) ≤ velocity x y`. -/
theorem ratio_le_iff_velocity (hx : 0 < x) (hy : 0 ≤ y) {r : ℝ} (hr : 0 < r) :
    y / x ≤ r ↔ (1 - r) / (1 + r) ≤ velocity x y := by
  unfold velocity
  have h1 : 0 < 1 + r := by linarith
  have h2 : 0 < x + y := by linarith
  rw [div_le_iff₀ hx, div_le_div_iff₀ h1 h2]
  constructor <;> intro h <;> nlinarith

/-- A Doeblin floor `y ≤ (1 − c) x` gives the floor `c/(2 − c)` on the velocity. -/
theorem velocity_ge_of_ratio_le (hx : 0 < x) (hy : 0 ≤ y) {c : ℝ} (hc1 : c ≤ 1) (h : y ≤ (1 - c) * x) :
    c / (2 - c) ≤ velocity x y := by
  unfold velocity
  have h1 : 0 < 2 - c := by linarith
  have h2 : 0 < x + y := by linarith
  rw [div_le_div_iff₀ h1 h2]
  nlinarith

end Pair

/-! ## 2. Composition -/

section Compose

variable {x₁ y₁ x₂ y₂ : ℝ}

/-- **Composing two steps composes the velocities** by `(v₁ + v₂)/(1 + v₁v₂)`. -/
theorem velocity_mul (hx₁ : 0 < x₁) (hy₁ : 0 < y₁) (hx₂ : 0 < x₂) (hy₂ : 0 < y₂) :
    velocity (x₁ * x₂) (y₁ * y₂) =
      (velocity x₁ y₁ + velocity x₂ y₂) / (1 + velocity x₁ y₁ * velocity x₂ y₂) := by
  unfold velocity
  have h1 : x₁ + y₁ ≠ 0 := (add_pos hx₁ hy₁).ne'
  have h2 : x₂ + y₂ ≠ 0 := (add_pos hx₂ hy₂).ne'
  have h3 : x₁ * x₂ + y₁ * y₂ ≠ 0 := (add_pos (mul_pos hx₁ hx₂) (mul_pos hy₁ hy₂)).ne'
  have e1 : (x₁ - y₁) / (x₁ + y₁) + (x₂ - y₂) / (x₂ + y₂) =
      2 * (x₁ * x₂ - y₁ * y₂) / ((x₁ + y₁) * (x₂ + y₂)) := by
    rw [div_add_div _ _ h1 h2]; congr 1; ring
  have e2 : 1 + (x₁ - y₁) / (x₁ + y₁) * ((x₂ - y₂) / (x₂ + y₂)) =
      2 * (x₁ * x₂ + y₁ * y₂) / ((x₁ + y₁) * (x₂ + y₂)) := by
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero h1 h2), add_mul, div_mul_cancel₀ _ (mul_ne_zero h1 h2)]; ring
  rw [e1, e2, div_div_div_cancel_right₀ (mul_ne_zero h1 h2), mul_div_mul_left _ _ (two_ne_zero)]

/-- **Doubling the period**: the velocity of the squares is `2v/(1 + v²)`. -/
theorem velocity_sq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    velocity (x ^ 2) (y ^ 2) = 2 * velocity x y / (1 + velocity x y ^ 2) := by
  have h := velocity_mul hx hy hx hy
  rw [← sq, ← sq, ← two_mul, ← sq] at h
  exact h

/-- Doubling the period squares the distance of the velocity from one: `1 − v₂ = (1 − v)²/(1 + v²)`. -/
theorem one_sub_velocity_sq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1 - velocity (x ^ 2) (y ^ 2) = (1 - velocity x y) ^ 2 / (1 + velocity x y ^ 2) := by
  unfold velocity
  have h : x + y ≠ 0 := (add_pos hx hy).ne'
  have h2 : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have e1 : 1 - (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) = 2 * y ^ 2 / (x ^ 2 + y ^ 2) := by field_simp; ring
  have e2 : (1 - (x - y) / (x + y)) ^ 2 = 4 * y ^ 2 / (x + y) ^ 2 := by field_simp; ring
  have e3 : 1 + ((x - y) / (x + y)) ^ 2 = 2 * (x ^ 2 + y ^ 2) / (x + y) ^ 2 := by field_simp; ring
  rw [e1, e2, e3, div_div_div_cancel_right₀ (pow_ne_zero 2 h), eq_div_iff (mul_ne_zero two_ne_zero h2)]
  field_simp
  ring

/-- **The doubling defect of two eigenvalues obeys an exact recursion.** With `d = 1 − Z(2N)/Z(N)²`, the defect
of the doubled period is `d²/(2(1 − d)²)`: a defect squares when the period is doubled. -/
theorem defect_double {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1 - (x ^ 4 + y ^ 4) / (x ^ 2 + y ^ 2) ^ 2 =
      (1 - (x ^ 2 + y ^ 2) / (x + y) ^ 2) ^ 2 / (2 * ((x ^ 2 + y ^ 2) / (x + y) ^ 2) ^ 2) := by
  have h : x + y ≠ 0 := (add_pos hx hy).ne'
  have h2 : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have e1 : 1 - (x ^ 4 + y ^ 4) / (x ^ 2 + y ^ 2) ^ 2 = 2 * (x * y) ^ 2 / (x ^ 2 + y ^ 2) ^ 2 := by field_simp; ring
  have e2 : 1 - (x ^ 2 + y ^ 2) / (x + y) ^ 2 = 2 * (x * y) / (x + y) ^ 2 := by field_simp; ring
  rw [e1, e2, div_pow, div_pow, ← mul_div_assoc, div_div_div_cancel_right₀ (pow_ne_zero 2 (pow_ne_zero 2 h))]
  rw [div_eq_div_iff (pow_ne_zero 2 h2) (mul_ne_zero two_ne_zero (pow_ne_zero 2 h2))]
  ring

/-- **The rapidity adds over the links of a loop.** A loop of `k` links, each of letter `e^{−2τ}`, against the
vacuum at `1`: the velocity is `tanh (k τ)`. -/
theorem velocity_one_pow (τ : ℝ) (k : ℕ) : velocity 1 (Real.exp (-(2 * τ)) ^ k) = Real.tanh (k * τ) := by
  have h := tanh_half (2 * (k * τ))
  have e : Real.exp (-(2 * τ)) ^ k = Real.exp (-(2 * (k * τ))) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [e, ← h]
  congr 1
  ring

/-- The ratio of the eigenvalues from the velocity: `y/x = (1 − v)/(1 + v)`. -/
theorem ratio_eq_cayley {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    y / x = (1 - velocity x y) / (1 + velocity x y) := by
  unfold velocity
  have h : x + y ≠ 0 := (add_pos_of_pos_of_nonneg hx hy).ne'
  have e1 : 1 - (x - y) / (x + y) = 2 * y / (x + y) := by field_simp; ring
  have e2 : 1 + (x - y) / (x + y) = 2 * x / (x + y) := by field_simp; ring
  rw [e1, e2, div_div_div_cancel_right₀ h, mul_div_mul_left _ _ two_ne_zero]

/-- The map `u ↦ (1 − u)/(1 + u)` exchanges the ratio and the velocity: the pair `1`, `(1 − u)/(1 + u)` has
velocity `u`. -/
theorem velocity_cayley {u : ℝ} (hu : 1 + u ≠ 0) : velocity 1 ((1 - u) / (1 + u)) = u := by
  unfold velocity
  have e1 : 1 - (1 - u) / (1 + u) = 2 * u / (1 + u) := by field_simp; ring
  have e2 : 1 + (1 - u) / (1 + u) = 2 / (1 + u) := by field_simp; ring
  rw [e1, e2, div_div_div_cancel_right₀ hu]
  ring

/-- **The two-state link.** The eigenvalues `e^β + e^{−β}` and `e^β − e^{−β}` of the one-link step of a link with
two values have ratio `tanh β` and velocity `e^{−2β}`: the letter and the weight of one flip, exchanged by
`u ↦ (1 − u)/(1 + u)`. -/
theorem velocity_two_state (β : ℝ) :
    (Real.exp β - Real.exp (-β)) / (Real.exp β + Real.exp (-β)) = Real.tanh β ∧
      velocity (Real.exp β + Real.exp (-β)) (Real.exp β - Real.exp (-β)) = Real.exp (-(2 * β)) := by
  have hp := Real.exp_pos β
  have hn := Real.exp_pos (-β)
  refine ⟨?_, ?_⟩
  · rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have h1 : Real.exp β + Real.exp (-β) ≠ 0 := by positivity
    have h2 : (Real.exp β + Real.exp (-β)) / 2 ≠ 0 := by positivity
    rw [div_eq_div_iff h1 h2]
    ring
  · unfold velocity
    have e2 : Real.exp β + Real.exp (-β) + (Real.exp β - Real.exp (-β)) = 2 * Real.exp β := by ring
    have e3 : Real.exp β + Real.exp (-β) - (Real.exp β - Real.exp (-β)) = 2 * Real.exp (-β) := by ring
    have e4 : Real.exp (-(2 * β)) = Real.exp (-β) / Real.exp β := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [e2, e3, e4, mul_div_mul_left _ _ two_ne_zero]

end Compose

/-! ## 3. The same number elsewhere in the folder -/

section Elsewhere

variable {x y : ℝ}

/-- **The doubling**: `Z(2N)/Z(N)² = (1 + v²)/2`. -/
theorem double_ratio_velocity (hx : 0 < x) (hy : 0 < y) :
    (x ^ 2 + y ^ 2) / (x + y) ^ 2 = (1 + velocity x y ^ 2) / 2 := by
  unfold velocity
  have h : x + y ≠ 0 := (add_pos hx hy).ne'
  field_simp
  ring

/-- **The tripling**: `Z(3N)/Z(N)³ = (1 + 3v²)/4`. -/
theorem triple_ratio_velocity (hx : 0 < x) (hy : 0 < y) :
    (x ^ 3 + y ^ 3) / (x + y) ^ 3 = (1 + 3 * velocity x y ^ 2) / 4 := by
  unfold velocity
  have h : x + y ≠ 0 := (add_pos hx hy).ne'
  field_simp
  ring

/-- The odd trace of two copies over the even trace is `(1 − v²)/(3 + v²)`. -/
theorem odd_over_even_velocity (hx : 0 < x) (hy : 0 < y) :
    x * y / (x ^ 2 + x * y + y ^ 2) = (1 - velocity x y ^ 2) / (3 + velocity x y ^ 2) := by
  unfold velocity
  have h : x + y ≠ 0 := (add_pos hx hy).ne'
  have h3 : x ^ 2 + x * y + y ^ 2 ≠ 0 := by positivity
  have e1 : 1 - ((x - y) / (x + y)) ^ 2 = 4 * (x * y) / (x + y) ^ 2 := by field_simp; ring
  have e2 : 3 + ((x - y) / (x + y)) ^ 2 = 4 * (x ^ 2 + x * y + y ^ 2) / (x + y) ^ 2 := by field_simp; ring
  rw [e1, e2, div_div_div_cancel_right₀ (pow_ne_zero 2 h), mul_div_mul_left _ _ (four_ne_zero)]

/-- The fold rung `D` of `HorizonFlip` is the hole of the pair `(D − 1)/2`, `½`. -/
theorem fold_pair (D : ℝ) :
    mass ((D - 1) / 2) (1 / 2) = HorizonFlip.foldMass D ∧ spinSq ((D - 1) / 2) (1 / 2) = HorizonFlip.foldASq D := by
  unfold mass spinSq HorizonFlip.foldMass HorizonFlip.foldASq
  constructor <;> ring

/-- **The velocity of the fold rung** is `(D − 2)/D`. -/
theorem fold_velocity {D : ℝ} (hD : D ≠ 0) : velocity ((D - 1) / 2) (1 / 2) = (D - 2) / D := by
  unfold velocity
  have e : (D - 1) / 2 + 1 / 2 = D / 2 := by ring
  rw [e, div_eq_div_iff (by positivity) hD]
  ring

/-- At the level `q = D − 1` it is `(q − 1)/(q + 1)`. -/
theorem fold_velocity_q {q : ℝ} (hq : q + 1 ≠ 0) : velocity (q / 2) (1 / 2) = (q - 1) / (q + 1) := by
  have h := fold_velocity hq
  rw [add_sub_cancel_right] at h
  rw [h]
  congr 1
  ring

/-- The surface gravities of the fold rung: `κ₋ = (D − 2)/D`, `κ₊ = (D − 2)/(D(D − 1))`. -/
theorem fold_kappa {D : ℝ} (hD : 2 < D) :
    kappaIn ((D - 1) / 2) (1 / 2) = (D - 2) / D ∧ kappaOut ((D - 1) / 2) (1 / 2) = (D - 2) / (D * (D - 1)) := by
  have h0 : D ≠ 0 := by linarith
  have h1 : D - 1 ≠ 0 := by linarith
  unfold kappaIn kappaOut spinSq
  constructor
  · rw [div_eq_div_iff (by nlinarith) h0]; ring
  · rw [div_eq_div_iff (by nlinarith) (mul_ne_zero h0 h1)]; ring

/-- `1/D` is the inner horizon's share of `2M`, and the velocity is one minus twice that share. -/
theorem fold_share {D : ℝ} (hD : D ≠ 0) :
    (1 / 2) / ((D - 1) / 2 + 1 / 2) = 1 / D ∧ velocity ((D - 1) / 2) (1 / 2) = 1 - 2 * (1 / D) := by
  refine ⟨?_, ?_⟩
  · have e : (D - 1) / 2 + 1 / 2 = D / 2 := by ring
    rw [e]; field_simp
  · rw [fold_velocity hD]; field_simp

/-- **The partial flip at the fraction `1/D` is the copy scaled by the velocity about `M`.** -/
theorem foldFlipAt_scale {D : ℝ} (hD : D ≠ 0) (r : ℝ) :
    HorizonFlip.foldFlipAt D (1 / D) r - HorizonFlip.foldMass D =
      velocity ((D - 1) / 2) (1 / 2) * (r - HorizonFlip.foldMass D) := by
  rw [fold_velocity hD]
  unfold HorizonFlip.foldFlipAt HorizonFlip.foldMass
  field_simp
  ring

/-- **The velocity is the distance of the walk angle from `π/4`**: with `cos² θ = 1/(q + 1)`,
`velocity = −cos 2θ`. -/
theorem velocity_walk_angle {q θ : ℝ} (hq : q + 1 ≠ 0) (h : Real.cos θ ^ 2 = 1 / (q + 1)) :
    velocity (q / 2) (1 / 2) = -Real.cos (2 * θ) := by
  rw [fold_velocity_q hq, Real.cos_two_mul, h]
  field_simp
  ring

/-- The squared velocity of a hole `(M, a²)`: `1 − a²/M²`. -/
def velocitySq (M aSq : ℝ) : ℝ := 1 - aSq / M ^ 2

/-- For two eigenvalues it is the square of the velocity. -/
theorem velocitySq_pair (hx : 0 < x) (hy : 0 < y) : velocitySq (mass x y) (spinSq x y) = velocity x y ^ 2 := by
  have h := velocity_sq_add_spin_sq hx hy
  unfold velocitySq
  linarith

/-- For the Hecke pencil `1 − λz + qz²`, whose roots have sum `λ/q` and product `1/q`, the squared velocity is
`1 − 4q/λ²`. -/
theorem velocitySq_pencil {lam q : ℝ} (hl : lam ≠ 0) (hq : 0 < q) :
    velocitySq (lam / (2 * q)) (1 / q) = 1 - 4 * q / lam ^ 2 := by
  unfold velocitySq
  have hq' : q ≠ 0 := hq.ne'
  congr 1
  field_simp
  ring

/-- **The squared velocity is nonpositive exactly at the Ramanujan bound** `λ² ≤ 4q`: the horizons are complex
and the boost is a rotation. -/
theorem velocitySq_nonpos_iff_ramanujan {lam q : ℝ} (hl : lam ≠ 0) (hq : 0 < q) :
    velocitySq (lam / (2 * q)) (1 / q) ≤ 0 ↔ lam ^ 2 ≤ 4 * q := by
  have hp : 0 < lam ^ 2 := by positivity
  rw [velocitySq_pencil hl hq, sub_nonpos, le_div_iff₀ hp, one_mul]

/-- At the vacuum `λ = q + 1` the squared velocity is `((q − 1)/(q + 1))²`. -/
theorem velocitySq_vacuum {q : ℝ} (hq : 0 < q) :
    velocitySq ((q + 1) / (2 * q)) (1 / q) = ((q - 1) / (q + 1)) ^ 2 := by
  have h1 : q + 1 ≠ 0 := by linarith
  rw [velocitySq_pencil h1 hq]
  field_simp
  ring

end Elsewhere

/-! ## 5. The same pair in the submission's boost -/

section TheirBoost

open YM YM.Mink

/-- The vector at rest of length `a` has time component `a`. -/
theorem time_rest (a : ℝ) : YM.time (a • YM.basis YM.timeAxis) = a := by
  rw [← clockL_at, map_smul, clockL_at, roll_clock, smul_eq_mul, mul_one]

/-- The vector at rest has no component along any direction of space. -/
theorem along_rest (e : Ray) (a : ℝ) : e.along (a • YM.basis YM.timeAxis) = 0 := by
  have h := map_smul e.alongL a (YM.basis YM.timeAxis)
  rw [Ray.alongL_at, Ray.alongL_at] at h
  rw [h]
  unfold Ray.along
  rw [roll_space]
  simp

/-- **The hole of two eigenvalues is the submission's boost applied to a vector at rest.** For the pair
`x = a e^τ`, `y = a e^{−τ}`: the boost of rapidity `τ` (`YM.Mink.Ray.shift`) takes the vector at rest of length `a`
to the vector whose time component is the mass `M = (x + y)/2` and whose component along the boost is half the
distance between the horizons, `(x − y)/2`. -/
theorem boost_rest (e : Ray) (a τ : ℝ) :
    YM.time (e.shift τ (a • YM.basis YM.timeAxis)) = mass (a * Real.exp τ) (a * Real.exp (-τ)) ∧
      e.along (e.shift τ (a • YM.basis YM.timeAxis)) = (a * Real.exp τ - a * Real.exp (-τ)) / 2 := by
  rw [Ray.newClock, Ray.newProjection, time_rest, along_rest]
  unfold mass
  rw [Real.cosh_eq, Real.sinh_eq]
  constructor <;> ring

/-- **The horizons are the light-cone components** of the boosted vector: time plus and minus the component along
the boost. -/
theorem boost_lightcone (e : Ray) (a τ : ℝ) :
    YM.time (e.shift τ (a • YM.basis YM.timeAxis)) + e.along (e.shift τ (a • YM.basis YM.timeAxis)) = a * Real.exp τ ∧
      YM.time (e.shift τ (a • YM.basis YM.timeAxis)) - e.along (e.shift τ (a • YM.basis YM.timeAxis)) = a * Real.exp (-τ) := by
  obtain ⟨h1, h2⟩ := boost_rest e a τ
  rw [h1, h2]
  unfold mass
  constructor <;> ring

/-- **The velocity is the speed of the boost**: the component along the boost over the time component. -/
theorem boost_speed (e : Ray) (a τ : ℝ) :
    e.along (e.shift τ (a • YM.basis YM.timeAxis)) / YM.time (e.shift τ (a • YM.basis YM.timeAxis)) =
      velocity (a * Real.exp τ) (a * Real.exp (-τ)) := by
  obtain ⟨h1, h2⟩ := boost_rest e a τ
  rw [h1, h2]
  unfold mass velocity
  rw [div_div_div_cancel_right₀ two_ne_zero]

/-- **The mass shell**: time squared minus the square of the component along the boost is `a² = xy`, the spin
squared. The spin of the hole is the rest mass of the boosted vector, and `a/M` is one over its Lorentz factor. -/
theorem boost_shell (e : Ray) (a τ : ℝ) :
    YM.time (e.shift τ (a • YM.basis YM.timeAxis)) ^ 2 - e.along (e.shift τ (a • YM.basis YM.timeAxis)) ^ 2 =
      spinSq (a * Real.exp τ) (a * Real.exp (-τ)) := by
  obtain ⟨h1, h2⟩ := boost_lightcone e a τ
  have h : YM.time (e.shift τ (a • YM.basis YM.timeAxis)) ^ 2 - e.along (e.shift τ (a • YM.basis YM.timeAxis)) ^ 2 =
      (YM.time (e.shift τ (a • YM.basis YM.timeAxis)) + e.along (e.shift τ (a • YM.basis YM.timeAxis))) *
        (YM.time (e.shift τ (a • YM.basis YM.timeAxis)) - e.along (e.shift τ (a • YM.basis YM.timeAxis))) := by ring
  rw [h, h1, h2]
  rfl

/-- **The flip reverses the boost**: the boost of rapidity `−τ` has the two light-cone components exchanged. In
the submission the time reflection `Θ` reverses a boost (`YM.Next.BOUNDARY.Descent.time_parity`). -/
theorem boost_flip (e : Ray) (a τ : ℝ) :
    YM.time (e.shift (-τ) (a • YM.basis YM.timeAxis)) + e.along (e.shift (-τ) (a • YM.basis YM.timeAxis)) =
        YM.time (e.shift τ (a • YM.basis YM.timeAxis)) - e.along (e.shift τ (a • YM.basis YM.timeAxis)) ∧
      YM.time (e.shift (-τ) (a • YM.basis YM.timeAxis)) - e.along (e.shift (-τ) (a • YM.basis YM.timeAxis)) =
        YM.time (e.shift τ (a • YM.basis YM.timeAxis)) + e.along (e.shift τ (a • YM.basis YM.timeAxis)) := by
  obtain ⟨h1, h2⟩ := boost_lightcone e a τ
  obtain ⟨h3, h4⟩ := boost_lightcone e a (-τ)
  rw [neg_neg] at h4
  exact ⟨h3.trans h2.symm, h4.trans h1.symm⟩

/-- `N` applications of the boost of rapidity `τ` are the boost of rapidity `N τ`. -/
theorem shift_iterate (e : Ray) (τ : ℝ) (N : ℕ) (x : E4) :
    (fun y => e.shift τ y)^[N] x = e.shift (N * τ) x := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hr : τ + (n : ℝ) * τ = ((n + 1 : ℕ) : ℝ) * τ := by push_cast; ring
    rw [Function.iterate_succ_apply', ih, Ray.adds, hr]

/-- **`N` steps of the transfer step on the pair are `N` applications of the boost of one step**, on the vector at
rest of length `aᴺ`: its time component is the mass of the pair `(xᴺ, yᴺ)`. -/
theorem boost_period (e : Ray) (a τ : ℝ) (N : ℕ) :
    YM.time ((fun y => e.shift τ y)^[N] (a ^ N • YM.basis YM.timeAxis)) =
      mass ((a * Real.exp τ) ^ N) ((a * Real.exp (-τ)) ^ N) := by
  rw [shift_iterate, (boost_rest e (a ^ N) (N * τ)).1, mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
    mul_neg]

/-- **The two boosts.** A state of mass `μ` at rest has momentum `μ • e₀`; boosted by the rapidity `η` its energy is
`μ cosh η` (`Ray.newClock`). Over a Euclidean time `t` the time step multiplies it by `e^{−t · energy}`, and against
the vacuum at `1` the pair has rapidity `(t μ / 2) cosh η`: the boost of space-time multiplies the rapidity of the
pair by its Lorentz factor. -/
theorem velocity_boosted (e : Ray) (t μ η : ℝ) :
    velocity 1 (Real.exp (-(t * YM.time (e.shift η (μ • YM.basis YM.timeAxis))))) =
      Real.tanh (t * μ / 2 * Real.cosh η) := by
  rw [Ray.newClock, time_rest, along_rest, mul_zero, add_zero]
  have h := tanh_half (t * (Real.cosh η * μ))
  rw [← h]
  congr 1
  ring

/-- **The state at rest is the slowest.** For `t, μ ≥ 0` every boosted state has a larger velocity against the
vacuum than the state at rest: the gap is at zero momentum. -/
theorem velocity_rest_le_boosted (e : Ray) {t μ : ℝ} (ht : 0 ≤ t) (hμ : 0 ≤ μ) (η : ℝ) :
    velocity 1 (Real.exp (-(t * μ))) ≤
      velocity 1 (Real.exp (-(t * YM.time (e.shift η (μ • YM.basis YM.timeAxis))))) := by
  rw [Ray.newClock, time_rest, along_rest, mul_zero, add_zero]
  have hc : μ ≤ Real.cosh η * μ := by
    have h1 := Real.one_le_cosh η
    nlinarith
  have hy : Real.exp (-(t * (Real.cosh η * μ))) ≤ Real.exp (-(t * μ)) := by
    apply Real.exp_le_exp.mpr
    have h2 := mul_le_mul_of_nonneg_left hc ht
    linarith
  have h1 := Real.exp_pos (-(t * μ))
  have h2 := Real.exp_pos (-(t * (Real.cosh η * μ)))
  unfold velocity
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

end TheirBoost

end YangMills.SurfaceGravity

/-! ## 4. To the terminal -/

namespace YangMills

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary
open MeasureTheory Filter
open YM.Slice YM.TimeKernel
open YangMills.SliceGaussLaw YangMills.TraceConcentration YangMills.OpeningTrace YangMills.OpeningTraceWilson
open YangMills.TimeDefectRoute YangMills.SurfaceGravity
open scoped Topology NNReal

namespace SurfaceGravity

/-- **The time transfer spectra at one lattice have velocity at least `v`**: `TimeDefectRoute.SliceRatio` with the
bound on each ratio (other eigenvalue over the top one) replaced by a floor on the velocity of the pair. -/
def SliceVelocity (G : YM.Gauge) (β : ℝ) (n : YM.Lattice.Side) (v : ℝ) : Prop :=
  ∀ (d : ℕ → ℕ) (S : ∀ j, Spectrum (Fin (d j))),
    (∀ N, 0 < N → Tendsto (fun j => (S j).Z N) atTop
      (𝓝 (periodZ (G := G) (n := n) YM.timeAxis β N).re)) →
    ∀ᶠ j in atTop, ∀ i : Fin (d j), i ≠ (S j).top → v ≤ velocity ((S j).lam (S j).top) ((S j).lam i)

/-- A ratio at most `e^{−δ}` is a velocity at least `tanh(δ/2)`. -/
theorem sliceRatio_iff_sliceVelocity (G : YM.Gauge) (β : ℝ) (n : YM.Lattice.Side) (δ : ℝ) :
    SliceRatio G β n (Real.exp (-δ)) ↔ SliceVelocity G β n (Real.tanh (δ / 2)) := by
  unfold SliceRatio SliceVelocity
  refine forall_congr' fun d => forall_congr' fun S => imp_congr_right fun _ => ?_
  refine eventually_congr (Eventually.of_forall fun j => forall_congr' fun i => imp_congr_right fun _ => ?_)
  rw [tanh_half]
  exact ratio_le_iff_velocity (S j).top_pos ((S j).nonneg i) (Real.exp_pos _)

/-- **A floor on the surface gravity along the family, in physical units**: at all large lattices `(N, p)` of the
order, the velocity of every pair (vacuum, other eigenvalue) of the time transfer spectra is at least
`tanh(Δ a_N / 2)`. -/
def FamilySliceVelocity {G : YM.Gauge} (C : YM.Family G) (o : Extraction.Order) (Δ : ℝ) : Prop :=
  ∀ᶠ x in o.fuse, SliceVelocity G (C.beta x.1 x.2) (C.side x.1 x.2) (Real.tanh (Δ * C.S.a x.1 / 2))

theorem familySliceGap_iff_velocity {G : YM.Gauge} (C : YM.Family G) (o : Extraction.Order) (Δ : ℝ) :
    FamilySliceGap C o Δ ↔ FamilySliceVelocity C o Δ := by
  unfold FamilySliceGap FamilySliceVelocity
  exact eventually_congr (Eventually.of_forall fun x => sliceRatio_iff_sliceVelocity _ _ _ _)

/-- The input of the slice-gap door, written on the surface gravity. -/
def FamilySliceVelocityInput : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : Extraction.Order) (S : Table C.book), Final C o S → ∃ Δ : ℝ, 0 < Δ ∧ FamilySliceVelocity C o Δ

theorem familySliceGapInput_iff_velocity : FamilySliceGapInput ↔ FamilySliceVelocityInput := by
  unfold FamilySliceGapInput FamilySliceVelocityInput
  simp only [familySliceGap_iff_velocity]

end SurfaceGravity

/-- **The terminal from a floor on the surface gravity along the family and T7.** It is
`jointExistenceWithGap_of_sliceGap` with its hypothesis written on the velocity `2κr` of each pair (vacuum, other
eigenvalue): the hole of the transfer step stays away from extremal by `tanh(Δ a_N / 2)`. -/
theorem jointExistenceWithGap_of_surfaceGravity (hA : SurfaceGravity.FamilySliceVelocityInput)
    (hB : SliceTransferBridge) : JointExistenceWithGap :=
  jointExistenceWithGap_of_sliceGap (SurfaceGravity.familySliceGapInput_iff_velocity.mpr hA) hB

end YangMills

#print axioms YangMills.SurfaceGravity.kappa_ratio
#print axioms YangMills.SurfaceGravity.gap_eq_log_dilation
#print axioms YangMills.SurfaceGravity.velocity_sq_add_spin_sq
#print axioms YangMills.SurfaceGravity.velocity_mul
#print axioms YangMills.SurfaceGravity.defect_double
#print axioms YangMills.SurfaceGravity.velocity_one_pow
#print axioms YangMills.SurfaceGravity.velocity_two_state
#print axioms YangMills.SurfaceGravity.boost_rest
#print axioms YangMills.SurfaceGravity.boost_shell
#print axioms YangMills.SurfaceGravity.boost_period
#print axioms YangMills.SurfaceGravity.velocity_boosted
#print axioms YangMills.SurfaceGravity.velocity_rest_le_boosted
#print axioms YangMills.SurfaceGravity.triple_ratio_velocity
#print axioms YangMills.SurfaceGravity.foldFlipAt_scale
#print axioms YangMills.SurfaceGravity.velocity_walk_angle
#print axioms YangMills.SurfaceGravity.velocitySq_nonpos_iff_ramanujan
#print axioms YangMills.SurfaceGravity.familySliceGapInput_iff_velocity
#print axioms YangMills.jointExistenceWithGap_of_surfaceGravity
