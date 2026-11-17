import Mathlib
import YM.Slice.Mirror
import YMGap.WilsonPencil
import YMGap.PlaquetteLetter
import YMGap.SecondDifference
import YMGap.HeckeStep

/-!
# The flip `r ↦ 2M − r` is the reflection through a link (2026-11-16)

## Where this comes from

Tom's picture of 2026-11-16, "fcc shells round the rung-3 Kerr hole": the shells of the face-centred cubic lattice
(`12, 6, 24, 12` points at radii `1, √2, √3, 2`) round a Kerr hole with horizons `r₋ = ½` and `r₊ = 1`
(`2M = 3/2`, `a² = ½`), and the flip `r ↦ 2M − r`, which sends the `12` nearest neighbours from `r₊` to `r₋`
and the shell radii to `½, 0.086, −0.232, −½`.

The submission's proof of reflection positivity (`YM/Slice/Reflection.lean`, `reflected_positive`) reflects the
time coordinate of a slice by `level C t = 2 · baseLine − shift − t` (`YM/Slice/Mirror.lean`), with `shift = 1`
for a cut through a link and `0` for a cut through a site. In half-units of the radius the horizons are at `1` and
`2` and the flip is `k ↦ 3 − k`: the reflection of a link cut with base `2`, the seam between `r₋` and `r₊`.

## What is here

**The Kerr numbers.**

* `mass = 3/4`, `aSq = 1/2`, `rPlus = 1`, `rMinus = 1/2`, `horizon r = r² − 2Mr + a²`; `horizon_factor`,
  `rPlus_add_rMinus`, `rPlus_mul_rMinus`: the horizons are the roots, with sum `2M` and product `a²`.
* `flip r = 2M − r`; `flip_flip`, `flip_rPlus`, `flip_rMinus`, `flip_mass`, `add_flip`, **`horizon_flip`**: an
  involution that exchanges the horizons, fixes `M`, keeps `r + flip r = 2M`, and leaves the horizon function
  unchanged.
* `omegaH`, `omegaH_sq`, `omegaH_mul`: the angular velocity of the horizon `a/(r₊² + a²)` has square `2/9` and is
  `2/(3√2)`.

**The shells.**

* `shell N`: the points of the face-centred cubic lattice (integer points of even coordinate sum) of norm `N`;
  **`shell_counts`**: `12, 6, 24, 12` at norms `2, 4, 6, 8` (radii `1, √2, √3, 2`).
* `shell_eight_eq_two_mul`, `shell_two_neg`: the fourth shell is twice the first, and the first is closed under
  `v ↦ −v`.
* `flip_one`, `flip_two`, `flip_sqrt_two`, `edge`, `flip_sqrt_three_neg`: the flipped radii. The first shell lands
  on `r₋`; the fourth on `−r₋` (through the centre: with the two facts above, on the same `12` points); the second
  at `(3 − 2√2)/2`, where `(3 − 2√2)(3 + 2√2) = 1`; the third at a negative radius.

**The flip as the submission's reflection.**

* `level_add`: `level C t + t = 2 · baseLine − shift`: the reflection keeps the sum, as the flip keeps `2M`.
* `level_link`, `level_link_base_two`, `level_one`, `level_two`: for a cut through a link with base `2` the
  reflection is `t ↦ 3 − t`; it exchanges `1` and `2`.
* **`flip_is_level`**: on half-integer radii `k/2` the flip is the same map `k ↦ 3 − k`.

**The Wilson pencil at the prime two, the ergosphere and the Wilson loop** (Tom, same day: "that is the cell
flip, the ergosphere also flips, the orbitals"; "the Wilson loop"; "at low primes under 3").

* **`two_mul_horizon`**, `two_mul_horizon_factor`: twice the horizon function is `1 − 3r + 2r² = (1 − r)(1 − 2r)`,
  the Hecke pencil `1 − λz + qz²` at `q = 2` with the vacuum's eigenvalue `λ = q + 1 = 3`: the thesis's D4 Wilson
  temporal transfer at zero mass (`HagedornGibbsBias.wilson_temporal_transfer_is_horizon_equation`), the vacuum's
  pencil of `YMGap/WilsonPencil.lean`. The horizons `r₋ = ½`, `r₊ = 1` are its roots `1/q` and `1`.
  `vacuum_metric_two`: its metric has determinant `−1/4` (the one indefinite direction).
* `inv_rPlus`, `inv_rMinus`: the inversion `r ↦ a²/r = 1/(q r)` exchanges the horizons too.
* `ergo`, `flip_ergo`, `flip_zero`, **`flip_four`**: the equatorial ergosphere is at `2M`; the flip exchanges it
  with the centre `r = 0`. On the four radii `0, ½, 1, 3/2` (centre, inner horizon, outer horizon, ergosphere) the
  flip is `k ↦ 3 − k`, the reversal `Fin.rev` of four points.
* **`loopTr_rev`**: reversing a loop of four links (`k ↦ 3 − k` on its links, each inverted) conjugates its
  trace: the Wilson loop read backwards. The same reversal of four points.

**The two ergosurfaces** (rh-lean `intake/raw/plans_2026-11-07/kerr_complex_time/KerrComplexTime.lean`:
`ergo_mirror`, `ergo_touch`, `foldKerr_touch`, for general `M`, `a`; here at these numbers, real statements only).

* `ergoP θ`, `ergoM θ = M ± √(M² − a² cos² θ)`; **`flip_ergoP`**: the flip exchanges them. `ergoP_pole`,
  `ergoM_pole`: at the poles they are the horizons. `ergoP_equator`, `ergoM_equator`: at the equator they are `2M`
  and `0`.
* `cosh_half_log_two_sq`, **`ergo_touch`**: at the imaginary angle `θ = i y`, `y = ½ log (r₊/r₋) = ½ log 2`,
  `M² − a² cosh² y = 0`: both ergosurfaces are at `r = M`, the fixed point of the flip. The angle is the half-width
  `½ log q` of a level-`q` window at `q = 2`.
* **`spin_sq`**: `a²/M² = 4q/(q + 1)²` at `q = 2`: the spin `a/M = 2√q/(q + 1) = 1/cosh(½ log q)` is the
  contraction factor of the one-scale inequality in `YMGap/WilsonPencil.lean` (`metric_nonneg_iff_contract`).
* `fold_horizon`, `fold_spin_sq`: for the fold rung `D` (`M = D/4`, `a² = (D − 1)/4`), four times the horizon
  function is `(2r − 1)(2r − (D − 1))`, the vacuum's polynomial at level `q = D − 1` in the half-unit `2r`, and
  `a²/M² = 4(D − 1)/D²`. Here `D = 3`, `q = 2`: the prime under three.

**The gap inequality at `κ = ½` is the horizon function of the transfer step.**

`YMGap/SecondDifference.lean` states the gap above the ground space as a polynomial in the transfer step
`T = e^{−2ℓH}`: the spectrum of `T` lies in `[0, κ] ∪ {1}` exactly when `(1 − T)(κ − T) ≥ 0` (`GapAbove V ℓ κ`).

* **`horizon_eq_gap`**: `horizon r = (1 − r)(½ − r)`, that polynomial at `κ = ½`, exactly. The radius is the
  eigenvalue of the transfer step: `r₊ = 1` is the vacuum and `r₋ = ½` the edge of the excited spectrum.
* `gap_centre`, `gap_radius_sq`, `horizon_eq_squares`, `flip_sub_mass`: the centre `(1 + κ)/2` of the forbidden
  interval is `M`, the square of its half-width `(1 − κ)/2` is `M² − a²`, the horizon function is
  `(r − M)² − (M² − a²)`, and the flip is the reflection in the centre (`gapAbove_iff_squares`).
* **`gapAbove_half_iff_horizon`**: `GapAbove V ℓ ½` says `a²‖u‖² − 2M‖e^{−ℓH}u‖² + ‖e^{−2ℓH}u‖² ≥ 0` for every
  vector: the horizon function of the transfer step is nonnegative; there is no state between the horizons.

**Every level** (the fold rung `D = q + 1`: `M = D/4`, `a² = (D − 1)/4`, horizons `½` and `q/2`).

* `foldMass`, `foldASq`, `foldHorizon`, `foldHorizon_factor`, `foldHorizon_three`, `rung_four`: the horizon
  function of the rung; at `D = 3` it is `horizon`; at `D = 4` (the level `q = 3`) the horizons are `½` and `3/2`.
* `foldHorizon_scale`, **`gapAbove_iff_foldHorizon`**: `GapAbove V ℓ (1/q)` holds exactly when the horizon function
  of rung `q + 1`, evaluated at `(q/2) T`, is nonnegative: no spectrum of the transfer step between the horizons,
  whose ratio is `r₋/r₊ = 1/q`.
* **`heckeFactor_sq`**, **`gapAbove_of_heckeStep`**: the thesis's identification asks for less. A Hecke step at
  `q` (`YMGap/HeckeStep.lean`) contracts by `2√q/(q + 1)`, which is the spin `a/M` of the rung, and gives the gap
  inequality with `κ = (a/M)²`.
* **`inv_le_spin_sq`**: `r₋/r₊ = 1/q ≤ 4q/(q + 1)² = (a/M)²` for `q ≥ 1`, with equality only at `q = 1`. So "no
  state between the horizons" is the stronger statement, and the Hecke step the weaker; at `q = 2` the two
  constants are `½` and `8/9`.

These are restatements of the open gap inequality at particular values of `κ`, not proofs of it. The time reflection of
`flip_is_level` is not a `Swap` of `YMGap/KreinPencil.lean` (it reverses time and defines the inner product; a
`Swap` is a linear operator commuting with the transfer step), so `PLAN.md` item G5 is not addressed here.

**The partial flip and the flattening** (Tom, 2026-11-16, from the viewer `dag/viewer/geometry.html` of rh-lean:
the flip slider at `1/3` and `2/3` "seems to give a torus"; the loop is "more circular at d = 32" than at `d = 8`).

* `flipAt u r = r + u (2M − 2r)`: the flip, a fraction `u` of the way. `flipAt_zero`, `flipAt_one`, `flipAt_half`
  (everything lands on `M`), **`flipAt_sub_mass`**: it is a copy of the loop scaled by `1 − 2u` about `M`.
* **`flipAt_third`**, **`flipAt_two_thirds`**: for rung 3, one third of the way sends the equator of the ergosphere
  `2M` to `r₊` and the centre to `r₋`; two thirds of the way sends them to `r₋` and `r₊`. The scale is `±1/3`.
* `foldFlipAt`, **`foldFlipAt_ergo`**, `foldFlipAt_centre`: for the rung `D` the fraction is `1/D`.
* `foldErgoP`, `foldErgoP_pole`, `foldErgoP_equator`, **`fold_flattening`**: the outer ergosurface of rung `D` reaches
  `(D − 1)/2` at the poles and `D/2` at the equator; the ratio is `1 − 1/D`, so its flattening is `1/D`, the same
  number. `flattening_values`: `1/8` and `1/32`. `spin_values`: `a²/M²` is `7/16` at `D = 8` and `31/256` at
  `D = 32`. `touch_lower`: the touching angle `½ log (D − 1)` is smaller at `D = 8` than at `D = 32`.

**The horizons as drawn** (the viewer's coordinates `ρ = √(r² + a²) sin θ`, `z = r cos θ`, in which the sphere of
radius `r` is an ellipse with squared axis ratio `r²/(r² + a²)`; its code puts the imaginary part of `ρ` on its own
axis, which is the quarter turn of the bridges at imaginary angles).

* **`axisRatioSq_rPlus`**, **`axisRatioSq_rMinus`**: for rung 3 the outer horizon has squared axis ratio `2/3` and
  the inner `1/3` (the two cosines squared of the magic angle of `SpinAxisTimeGeometry` in the thesis).
* `fold_axisRatioSq_outer`, `fold_axisRatioSq_inner`: for the rung `D` they are `1 − 1/D` and `1/D`; they add to
  one. `axisRatioSq_eq_share`: each is the horizon's share `r±/(r₊ + r₋)` of `2M`, the same `1/D` as the flip
  fraction and the flattening.

**Real and complex horizons: the electron, the muon and the tau** (Tom, 2026-11-16: "that's why tau and the
third generation of particles are so unstable, the horizon reaches real"). The thesis records the identity as
`insight:tree-parameter-is-a-horizon-radius` (Chapter 11 §11.2, addendum of 2026-11-16; Chapter 5 §5.5.5 items
(xxiii), (xxvi)): the Hecke factor `1 − λt + 2t²` is the horizon equation of the black hole in AdS₅ at temperature
`2πRT = λ`; the matter modes and the electron anchor (`λ = 1`) have `λ < 2√2` and complex horizons of modulus
`1/√2`; the photon (`λ = 3`) is the Hawking–Page point with horizons `R` and `R/2`; the muon and the tau are black
holes of horizon radius `103.38 R` and `1738.61 R`. There the tier is *identification*, and the orientation (hot or
cold) against the fugacity reading of item (viii) is recorded as open.

* `pencilTwo λ t = 1 − λt + 2t²`; `pencilTwo_three`: at the photon it is twice `horizon`.
* **`real_horizon_iff`**: a real horizon exists exactly when `λ² ≥ 8`.
* `pencilTwo_factor`: at `λ = 2ρ + 1/ρ` the horizons are `ρ` and `1/(2ρ)`.
* **`electron_no_real_horizon`**, **`complex_horizon`**, `electron_complex_horizon`: at `λ = 1` there is none; for
  `λ² < 8` the two complex horizons `(λ ± i√(8 − λ²))/4` have squared modulus `½ = a²`: they lie on the circle of
  the spin.
* **`muon_horizons`**, **`tau_horizons`**, `lepton_masses`: at `ρ = 103.38` and `1738.61` the horizons are real,
  with small partners `1/(2ρ)`, and `λ = 2ρ + 1/ρ` is between `206.76` and `206.78`, and between `3477.2` and
  `3477.3`: the masses in electron masses.

That a real horizon makes the particle unstable is not a statement of this file or of the thesis passage; the
passage says the muon and the tau are black holes above the Hawking–Page point.

**The swap in the middle, the golden rung and the quartic** (Tom, 2026-11-16: "the root midpoint identity";
"keep the swap in the middle … increase the D rung and the ellipse will get more circular, but it's when the
quartic and the hexagonal cancel out exactly"; "it's the shells: the inner is cubic and the outer is hexagon but
they swap, they change at that midpoint").

* `normInner D = 1/D`, `normOuter D = 1 − 1/D`: the horizons of rung `D` in units of `2M`, where the flip is
  `x ↦ 1 − x`. `norm_sum`, `norm_midpoint`, `norm_flip`: they add to one, their midpoint is `½`, the flip exchanges
  them.
* **`golden_rung`**: both are roots of `x² − x − 1` exactly when `D² + D − 1 = 0`. `root_midpoint`: the roots of
  `x² − x − 1` add to one, midpoint `½`. So the golden pair is the pair of horizons of the rung `D = 1/φ`.
* `quartic_factor`: `t⁴ − 3t² + 1 = (t² + t − 1)(t² − t − 1)` (the thesis's `A₄` walk determinant).
  **`jitterbug_quartic`**: the degree-four moment of a jitterbug vertex `(1, t, 0)` on the unit sphere is
  `(2/5)(t² + t − 1)(t² − t − 1)/(1 + t²)²` (Chapter 4 §4.3.2: `24/5` times it for the twelve vertices): the
  quartic cancels exactly at the golden rung and its inverse.
* `quartic v = 5(x⁴ + y⁴ + z⁴) − 3|v|⁴`, `shellQuartic N`; **`shell_quartic_sums`**: over the four shells of the
  face-centred cubic lattice the sums are `−24, 192, −432, −384`, that is `−6, +12, −12, −6` in units of `|v|⁴/5`.
  The cubic shell (the `6`) is positive and the shells with the hexagonal layers (the two `12`s and the `24`) are
  negative.
* **`cubic_hexagonal_cancel`**: the two shells of `12` and the cubic shell of `6` cancel exactly,
  `−6 + 12 − 6 = 0`. They are the two shells the flip puts on the same twelve points of the inner horizon, and the
  shell it puts inside them. `cubic_cancel_twentyfour`: the `6` and the `24` cancel as well.
* `flipAt_reverses`, **`shells_swap`**: past the midpoint `u = ½` the partial flip reverses the order of the radii:
  before the flip the shell of `12` is inside the cubic shell (`1 < √2`), after it the cubic shell is inside
  (`flip √2 < flip 1`), and at `u = ½` both are at `M`.

**The four shells after the flip** (Tom's screenshots of the viewer, 2026-11-16).

* **`after_flip_order`**: by distance from the centre the flipped shells are the cubic `6` at `3/2 − √2`, then the
  `24` at `√3 − 3/2`, then the two `12`s together at `½`.
* `running_before`, **`running_after`**: the degree-four moments summed from the inside out are `−6, +6, −6, −12`
  before the flip and `+12, 0, −12` after it. No inner run of shells cancels before the flip; after it the two
  innermost shells, the cubic `6` and the `24`, cancel exactly.

## The same statements in rh-lean

The rh-lean repository (latticedefect/rh-lean, Lean 4.33.1, read on 2026-11-16) has these, proved against its
certificate kernel, in `intake/raw/`. This file cannot import them (a different pin, and they rest on rh-lean's
sealed vendor modules); it restates what the Yang–Mills side needs and adds the statements about the transfer step.

| rh-lean | what it says there | here |
|---|---|---|
| `RH.KerrComplexTime.rp`, `rm`, `rp_add_rm`, `rp_mul_rm` (`plans_2026-11-07/kerr_complex_time`) | the horizons of a Kerr hole `(M, a)`, their sum `2M` and product `a²` | `rPlus`, `rMinus`, `rPlus_add_rMinus`, `rPlus_mul_rMinus`, at `M = 3/4`, `a² = 1/2` |
| `ergo_mirror`, `ergo_touch`, `foldKerr_touch`, `foldKerr_horizons` (same file) | the ergosurfaces are mirror images about `M`; they touch at the imaginary angle `½ log (r₊/r₋)`; for the fold rung it is `½ log (D − 1)` | `flip_ergoP`, `ergoP_pole`, `ergo_touch`, `fold_horizon` |
| `Thermo47.ihara_photon`, `norm_eq_inv_sqrt_iff`, `photon_gap` (`plans_2026-10-31/thermo_47/Core.lean`) | `qu² − λu + 1` at `λ = q + 1` has roots `1` and `1/q`; `\|u\| = 1/√q` is `Re s = ½` under `u = q^{−s}`; the gap `(√q − 1)²` | `two_mul_horizon_factor`, `spin_sq` (the spin `a` is `1/√q`), `heckeFactor_sq` |
| `theta_D3_2 … theta_D3_8` (`thermo_47/Packing.lean`) | the shells of `D₃` have `12, 6, 24, 12` points | `shell_counts` |
| `RH.Bootstrap.StepThree.euler_two_flip`, `inv_poissonK_two_flip` (`plans_2026-11-16/modular_bootstrap`) | at `p = 2` the prime's term of the certificate kernel is `(r₊ − r)/(r₊ + r₋ − r)` for this hole: its denominator is the flip | `flip`, `add_flip` |
| `kerr_flip_term`, `kerr_one_add_poisson`, `kerr_flipped_term_pos`, `kerr_poisson_twist` (same file) | the kernel's term at the flipped radius; the product at `θ` and `θ + π` is `(M² − a²)/(M² − a² cos² θ)` | `horizon_flip`, `gap_radius_sq` (the same `M² − a²`) |
| `RH.HawkingPage.rung_count`, `rung_logDeriv`, `shifted_prime_weight_norm` (`plans_2026-11-16/hawking_page`) | the rung is the count `(D − 2)/4`, the half-gap of the horizons; on rung `D` the primes come in two copies, the second on the line `Re w = (D − 1)/2` | `foldHorizon_factor` (horizons `½` and `(D − 1)/2`), `horizon_eq_squares` |
| `twist_dual_rung` (same file) | the twist `y ↦ −y` exchanges the two horizons | `flip_rPlus`, `inv_rPlus` |

Two conventions differ. The **rung**: here the fold rung is `D = q + 1` (`M = D/4`, `a² = (D − 1)/4`); in rh-lean's
`Winding.lean`, `D` is the dimension of the line `Re w = D/4` and the rung of a prime is
`kerrRung p D = 1 + p^{D/2}`, so the `D` of this file is `kerrRung p 2`. The **temperature**: rh-lean's
`loop_boltzmann` puts the prime loops at inverse temperature `½` with energy `k log p`; in this file the radius is
an eigenvalue of the transfer step, `r = q^{−s}` with the spin at `s = ½`.

What rh-lean does not have and this file does: the gap inequality of the transfer step as the horizon function
(`gapAbove_half_iff_horizon`, `gapAbove_iff_foldHorizon`, `gapAbove_of_heckeStep`), the flip as the submission's
reflection through a link (`flip_is_level`), and the reversed Wilson loop (`loopTr_rev`).

## What is not here

* The complex statement that the ergosurfaces coincide at `θ = i y` (it is `ergo_touch` in the rh-lean intake,
  with `Complex.cos`), the loop and the torus of the 2026-11-16 note, and any test of the flip against a statement
  of the Riemann hypothesis work.
* The orbits. No orbital radii are computed here, so "the orbitals flip" is not stated. Since 2026-11-17 the
  photon orbits are in `YMGap/KerrOrbits.lean` (the orbit cubic at a real angle, the tripled trace as the same
  cubic at the imaginary angle, the horizon and an orbit meeting at `a = M`); a flip of the orbits is still not
  stated.

* The radii `√2` and `√3` are not half-integers: the reading is exact for the two shells of `12` and for the
  horizons, and says nothing about the shells of `6` and `24`.
* No Kerr geometry: the horizon function and the angular velocity are the formulas, with these numbers.
* That the flip of the picture *is* the reflection of reflection positivity for a physical reason. The two maps
  have the same form on the lattice of half-integer radii; that is what is proved. The open item G5 of `PLAN.md`
  (a swap of the chamber from a lattice symmetry) is not closed by this.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.HorizonFlip

open YM YM.Lattice YM.Cells YM.Slice

/-! ### The Kerr numbers -/

/-- The mass: `2M = r₋ + r₊ = 3/2`. -/
def mass : ℝ := 3 / 4

/-- The square of the spin parameter: `a² = r₋ r₊`. -/
def aSq : ℝ := 1 / 2

def rPlus : ℝ := 1

def rMinus : ℝ := 1 / 2

/-- The horizon function `r² − 2Mr + a²`. -/
def horizon (r : ℝ) : ℝ := r ^ 2 - 2 * mass * r + aSq

/-- The flip `r ↦ 2M − r`. -/
def flip (r : ℝ) : ℝ := 2 * mass - r

theorem horizon_factor (r : ℝ) : horizon r = (r - rPlus) * (r - rMinus) := by
  unfold horizon mass aSq rPlus rMinus
  ring

theorem rPlus_add_rMinus : rPlus + rMinus = 2 * mass := by
  unfold rPlus rMinus mass
  norm_num

theorem rPlus_mul_rMinus : rPlus * rMinus = aSq := by
  unfold rPlus rMinus aSq
  norm_num

@[simp] theorem flip_flip (r : ℝ) : flip (flip r) = r := by
  unfold flip
  ring

/-- The flip sends the outer horizon to the inner one. -/
theorem flip_rPlus : flip rPlus = rMinus := by
  unfold flip rPlus rMinus mass
  norm_num

theorem flip_rMinus : flip rMinus = rPlus := by
  unfold flip rPlus rMinus mass
  norm_num

theorem flip_mass : flip mass = mass := by
  unfold flip
  ring

theorem add_flip (r : ℝ) : r + flip r = 2 * mass := by
  unfold flip
  ring

/-- **The horizon function does not change under the flip.** -/
theorem horizon_flip (r : ℝ) : horizon (flip r) = horizon r := by
  unfold horizon flip
  ring

/-- The angular velocity of the horizon, `a/(r₊² + a²)`. -/
def omegaH : ℝ := Real.sqrt aSq / (rPlus ^ 2 + aSq)

theorem omegaH_sq : omegaH ^ 2 = 2 / 9 := by
  unfold omegaH
  rw [div_pow, Real.sq_sqrt (by unfold aSq; norm_num)]
  unfold aSq rPlus
  norm_num

/-- `Ω_H = 2/(3√2)`. -/
theorem omegaH_mul : omegaH * (3 * Real.sqrt 2) = 2 := by
  have h : Real.sqrt aSq * Real.sqrt 2 = 1 := by
    rw [← Real.sqrt_mul (by unfold aSq; norm_num)]
    unfold aSq
    norm_num
  unfold omegaH
  have hd : rPlus ^ 2 + aSq = 3 / 2 := by
    unfold rPlus aSq
    norm_num
  rw [hd]
  linear_combination (2 : ℝ) * h

/-! ### The shells of the face-centred cubic lattice -/

/-- The coordinates that a point of norm at most `8` can have. -/
def range2 : List ℤ := [-2, -1, 0, 1, 2]

/-- The points of the face-centred cubic lattice of norm `N`: integer points with even coordinate sum. The
nearest neighbours have norm `2`, so the radius is `√(N/2)`. -/
def shell (N : ℤ) : List (ℤ × ℤ × ℤ) :=
  (range2.flatMap fun a => range2.flatMap fun b => range2.map fun c => (a, b, c)).filter
    fun x => (x.1 + x.2.1 + x.2.2) % 2 = 0 ∧ x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 = N

set_option maxRecDepth 100000 in
/-- **The shells have `12, 6, 24, 12` points** at radii `1, √2, √3, 2`. -/
theorem shell_counts :
    (shell 2).length = 12 ∧ (shell 4).length = 6 ∧ (shell 6).length = 24 ∧ (shell 8).length = 12 := by
  decide

set_option maxRecDepth 100000 in
/-- The fourth shell is twice the first. -/
theorem shell_eight_eq_two_mul :
    ∀ x ∈ shell 8, ∃ v ∈ shell 2, x = (2 * v.1, 2 * v.2.1, 2 * v.2.2) := by
  decide

set_option maxRecDepth 100000 in
/-- The first shell is closed under `v ↦ −v`. -/
theorem shell_two_neg : ∀ v ∈ shell 2, (-v.1, -v.2.1, -v.2.2) ∈ shell 2 := by
  decide

/-- The first shell, at radius `1 = r₊`, lands on the inner horizon. -/
theorem flip_one : flip 1 = rMinus := flip_rPlus

/-- The fourth shell, at radius `2`, lands on the inner horizon through the centre. -/
theorem flip_two : flip 2 = -rMinus := by
  unfold flip mass rMinus
  norm_num

/-- The second shell, at radius `√2`, lands at `(3 − 2√2)/2`. -/
theorem flip_sqrt_two : flip (Real.sqrt 2) = (3 - 2 * Real.sqrt 2) / 2 := by
  unfold flip mass
  ring

/-- `3 − 2√2` is the inverse of `3 + 2√2`. -/
theorem edge : (3 - 2 * Real.sqrt 2) * (3 + 2 * Real.sqrt 2) = 1 := by
  have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  linear_combination (-4 : ℝ) * h

/-- The third shell, at radius `√3`, lands at a negative radius. -/
theorem flip_sqrt_three_neg : flip (Real.sqrt 3) < 0 := by
  have h : (3 / 2 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  unfold flip mass
  linarith

/-! ### The flip as the submission's reflection through a link -/

section Reflection

variable {n : Side} (C : Cut n)

/-- The reflection keeps the sum, as the flip keeps `2M`. -/
theorem level_add (t : Per n) : level C t + t = 2 * C.baseLine - (C.kind.shift : Per n) := by
  unfold level
  ring

/-- The reflection through a link. -/
theorem level_link (h : C.kind = Kind.link) (t : Per n) : level C t = 2 * C.baseLine - 1 - t := by
  unfold level
  rw [h]
  simp [Kind.shift]

/-- **With base `2`, the reflection through a link is `t ↦ 3 − t`.** -/
theorem level_link_base_two (h : C.kind = Kind.link) (hb : C.baseLine = 2) (t : Per n) :
    level C t = 3 - t := by
  rw [level_link C h, hb]
  ring

/-- It sends `1` (the inner horizon, in half-units) to `2` (the outer). -/
theorem level_one (h : C.kind = Kind.link) (hb : C.baseLine = 2) : level C 1 = 2 := by
  rw [level_link_base_two C h hb]
  ring

theorem level_two (h : C.kind = Kind.link) (hb : C.baseLine = 2) : level C 2 = 1 := by
  rw [level_link_base_two C h hb]
  ring

/-- **On half-integer radii the flip is the reflection through a link**: both are `k ↦ 3 − k`. -/
theorem flip_is_level (h : C.kind = Kind.link) (hb : C.baseLine = 2) (k : ℤ) :
    level C (k : Per n) = ((3 - k : ℤ) : Per n) ∧ 2 * flip ((k : ℝ) / 2) = ((3 - k : ℤ) : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [level_link_base_two C h hb]
    push_cast
    ring
  · unfold flip mass
    push_cast
    ring

end Reflection

/-! ### The Wilson pencil at the prime two -/

/-- **Twice the horizon function is the Hecke pencil at `q = 2` with the vacuum's eigenvalue `3 = q + 1`**:
`1 − 3r + 2r²`, the D4 Wilson temporal transfer at zero mass. -/
theorem two_mul_horizon (r : ℝ) : 2 * horizon r = 1 - (2 + 1) * r + 2 * r ^ 2 := by
  unfold horizon mass aSq
  ring

/-- The vacuum's pencil `(1 − z)(1 − qz)` at `q = 2`: the horizons are its roots `1` and `1/q`. -/
theorem two_mul_horizon_factor (r : ℝ) : 2 * horizon r = (1 - r) * (1 - 2 * r) := by
  unfold horizon mass aSq
  ring

/-- It is the thesis's Wilson temporal transfer `−z(μ + 3) + 2z² + 1` at `μ = 0`. -/
theorem two_mul_horizon_wilson (r : ℝ) : 2 * horizon r = -(r * ((0 : ℝ) + 3)) + 2 * r ^ 2 + 1 := by
  unfold horizon mass aSq
  ring

/-- The metric of the vacuum's pencil at `q = 2` is indefinite: determinant `−1/4`. -/
theorem vacuum_metric_two : (YangMills.WilsonPencil.M (2 + 1) 2).det = -1 / 4 := by
  rw [YangMills.WilsonPencil.vacuum_metric]
  norm_num

/-- The inversion `r ↦ a²/r` exchanges the horizons as well. -/
theorem inv_rPlus : aSq / rPlus = rMinus := by
  unfold aSq rPlus rMinus
  norm_num

theorem inv_rMinus : aSq / rMinus = rPlus := by
  unfold aSq rPlus rMinus
  norm_num

/-! ### The ergosphere and the four radii -/

/-- The equatorial radius of the ergosphere, `2M`. -/
def ergo : ℝ := 2 * mass

/-- The flip sends the ergosphere to the centre. -/
theorem flip_ergo : flip ergo = 0 := by
  unfold flip ergo
  ring

theorem flip_zero : flip 0 = ergo := by
  unfold flip ergo
  ring

/-- **On the four radii `0, ½, 1, 3/2` (centre, inner horizon, outer horizon, ergosphere) the flip is the
reversal of four points.** -/
theorem flip_four (k : Fin 4) : flip ((k : ℝ) / 2) = ((Fin.rev k : ℕ) : ℝ) / 2 := by
  unfold flip mass
  fin_cases k <;> norm_num [Fin.rev]

theorem four_radii : ((0 : Fin 4) : ℝ) / 2 = 0 ∧ ((1 : Fin 4) : ℝ) / 2 = rMinus ∧
    ((2 : Fin 4) : ℝ) / 2 = rPlus ∧ ((3 : Fin 4) : ℝ) / 2 = ergo := by
  unfold rMinus rPlus ergo mass
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### The Wilson loop read backwards -/

open YangMills.PlaquetteLetter in
/-- **Reversing a loop of four links conjugates its trace.** The reversed loop visits the links in the order
`k ↦ 3 − k`, each inverted: the same reversal of four points as the flip. -/
theorem loopTr_rev (G : Gauge) {ι : Type*} (l₁ l₂ l₃ l₄ : ι) (Y : ι → G.El) :
    loopTr G l₄ l₃ l₂ l₁ Y = (starRingEnd ℂ) (loopTr G l₁ l₂ l₃ l₄ Y) := by
  unfold loopTr
  have h : Y l₄ * Y l₃ * (Y l₂)⁻¹ * (Y l₁)⁻¹ = (Y l₁ * Y l₂ * (Y l₃)⁻¹ * (Y l₄)⁻¹)⁻¹ := by group
  rw [h, Gauge.mat_inv, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
  rfl

/-! ### The two ergosurfaces -/

/-- The outer ergosurface at polar angle `θ`. -/
def ergoP (θ : ℝ) : ℝ := mass + Real.sqrt (mass ^ 2 - aSq * Real.cos θ ^ 2)

/-- The inner ergosurface at polar angle `θ`. -/
def ergoM (θ : ℝ) : ℝ := mass - Real.sqrt (mass ^ 2 - aSq * Real.cos θ ^ 2)

/-- **The flip exchanges the two ergosurfaces**, as it exchanges the horizons. -/
theorem flip_ergoP (θ : ℝ) : flip (ergoP θ) = ergoM θ := by
  unfold flip ergoP ergoM
  ring

theorem flip_ergoM (θ : ℝ) : flip (ergoM θ) = ergoP θ := by
  unfold flip ergoP ergoM
  ring

private lemma sqrt_pole : Real.sqrt (mass ^ 2 - aSq * Real.cos 0 ^ 2) = 1 / 4 := by
  rw [Real.cos_zero, show mass ^ 2 - aSq * 1 ^ 2 = (1 / 4 : ℝ) ^ 2 by unfold mass aSq; norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- At the poles the ergosurfaces are the horizons. -/
theorem ergoP_pole : ergoP 0 = rPlus := by
  unfold ergoP
  rw [sqrt_pole]
  unfold mass rPlus
  norm_num

theorem ergoM_pole : ergoM 0 = rMinus := by
  unfold ergoM
  rw [sqrt_pole]
  unfold mass rMinus
  norm_num

private lemma sqrt_equator : Real.sqrt (mass ^ 2 - aSq * Real.cos (Real.pi / 2) ^ 2) = mass := by
  rw [Real.cos_pi_div_two, show mass ^ 2 - aSq * (0 : ℝ) ^ 2 = mass ^ 2 by ring]
  exact Real.sqrt_sq (by unfold mass; norm_num)

/-- At the equator the outer ergosurface is at `2M` and the inner at the centre. -/
theorem ergoP_equator : ergoP (Real.pi / 2) = ergo := by
  unfold ergoP ergo
  rw [sqrt_equator]
  ring

theorem ergoM_equator : ergoM (Real.pi / 2) = 0 := by
  unfold ergoM
  rw [sqrt_equator]
  ring

/-- `cosh² (½ log 2) = 9/8`. -/
theorem cosh_half_log_two_sq : Real.cosh (Real.log 2 / 2) ^ 2 = 9 / 8 := by
  have h2 := Real.cosh_two_mul (Real.log 2 / 2)
  rw [show 2 * (Real.log 2 / 2) = Real.log 2 by ring, Real.cosh_eq, Real.exp_neg,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h2
  have hs := Real.cosh_sq (Real.log 2 / 2)
  norm_num at h2
  linarith

/-- **The ergosurfaces touch at the imaginary angle `i · ½ log (r₊/r₋)`**: there `M² − a² cosh² y = 0`, so both
are at `r = M`, the fixed point of the flip. Here `r₊/r₋ = 2` and the angle is `½ log 2`. -/
theorem ergo_touch : mass ^ 2 - aSq * Real.cosh (Real.log (rPlus / rMinus) / 2) ^ 2 = 0 := by
  rw [show rPlus / rMinus = 2 by unfold rPlus rMinus; norm_num, cosh_half_log_two_sq]
  unfold mass aSq
  norm_num

/-- **The spin is the contraction factor of the one-scale inequality at `q = 2`**: `a²/M² = 4q/(q + 1)²`. -/
theorem spin_sq : aSq / mass ^ 2 = 4 * 2 / (2 + 1) ^ 2 := by
  unfold aSq mass
  norm_num

/-- For the fold rung `D` (`M = D/4`, `a² = (D − 1)/4`), four times the horizon function is the vacuum's
polynomial at level `D − 1` in the half-unit `2r`. -/
theorem fold_horizon (D r : ℝ) :
    4 * (r ^ 2 - 2 * (D / 4) * r + (D - 1) / 4) = (2 * r - 1) * (2 * r - (D - 1)) := by
  ring

/-- For the fold rung `D`, `a²/M² = 4(D − 1)/D²`: the square of `2√q/(q + 1)` at `q = D − 1`. -/
theorem fold_spin_sq {D : ℝ} (hD : D ≠ 0) : (D - 1) / 4 / (D / 4) ^ 2 = 4 * (D - 1) / D ^ 2 := by
  field_simp

/-- The numbers of this file are the fold rung `D = 3`. -/
theorem rung_three : mass = (3 : ℝ) / 4 ∧ aSq = ((3 : ℝ) - 1) / 4 := by
  unfold mass aSq
  norm_num

/-! ### The gap inequality at `κ = ½` is the horizon function of the transfer step -/

/-- **The horizon function is the gap polynomial `(1 − r)(κ − r)` at `κ = ½`.** -/
theorem horizon_eq_gap (r : ℝ) : horizon r = (1 - r) * (1 / 2 - r) := by
  unfold horizon mass aSq
  ring

/-- The centre `(1 + κ)/2` of the forbidden interval is `M`. -/
theorem gap_centre : (1 + (1 / 2 : ℝ)) / 2 = mass := by
  unfold mass
  norm_num

/-- The square of its half-width `(1 − κ)/2` is `M² − a²`. -/
theorem gap_radius_sq : ((1 - (1 / 2 : ℝ)) / 2) ^ 2 = mass ^ 2 - aSq := by
  unfold mass aSq
  norm_num

/-- The horizon function measures the distance from the centre. -/
theorem horizon_eq_squares (r : ℝ) : horizon r = (r - mass) ^ 2 - (mass ^ 2 - aSq) := by
  unfold horizon
  ring

/-- The flip is the reflection in the centre of the forbidden interval. -/
theorem flip_sub_mass (r : ℝ) : flip r - mass = -(r - mass) := by
  unfold flip
  ring

section Chamber

open scoped NNReal

variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book} {V : YM.OS.Chamber S YM.timeAxis}

/-- **The gap inequality at `κ = ½` is: the horizon function of the transfer step is nonnegative.** For every
vector `u`, `a²‖u‖² − 2M‖e^{−ℓH}u‖² + ‖e^{−2ℓH}u‖² ≥ 0`; with `T = e^{−2ℓH}` this is `⟪u, horizon(T) u⟫ ≥ 0`, no
spectrum of `T` strictly between `r₋` and `r₊`. -/
theorem gapAbove_half_iff_horizon {ℓ : ℝ≥0} :
    GapAbove V ℓ (1 / 2) ↔
      ∀ u : V.H, 0 ≤ aSq * ‖u‖ ^ 2 - 2 * mass * ‖V.flow.E ℓ u‖ ^ 2 + ‖V.flow.E (ℓ + ℓ) u‖ ^ 2 := by
  unfold GapAbove aSq mass
  constructor
  · intro h u
    have := h u
    linarith
  · intro h u
    have := h u
    linarith

end Chamber

/-! ### Every level: the fold rung `D = q + 1` -/

/-- The mass of the fold rung `D`. -/
def foldMass (D : ℝ) : ℝ := D / 4

/-- The square of the spin parameter of the fold rung `D`. -/
def foldASq (D : ℝ) : ℝ := (D - 1) / 4

/-- The horizon function of the fold rung `D`. -/
def foldHorizon (D r : ℝ) : ℝ := r ^ 2 - 2 * foldMass D * r + foldASq D

/-- Its horizons are `½` and `(D − 1)/2`. -/
theorem foldHorizon_factor (D r : ℝ) : foldHorizon D r = (r - 1 / 2) * (r - (D - 1) / 2) := by
  unfold foldHorizon foldMass foldASq
  ring

theorem foldHorizon_three (r : ℝ) : foldHorizon 3 r = horizon r := by
  unfold foldHorizon foldMass foldASq horizon mass aSq
  ring

/-- The rung of the level `q = 3`: `M = 1`, `a² = 3/4`, horizons `½` and `3/2`. -/
theorem rung_four (r : ℝ) :
    foldMass 4 = 1 ∧ foldASq 4 = 3 / 4 ∧ foldHorizon 4 r = (r - 1 / 2) * (r - 3 / 2) := by
  refine ⟨by unfold foldMass; norm_num, by unfold foldASq; norm_num, ?_⟩
  rw [foldHorizon_factor]
  norm_num

/-- At `r = (q/2) t` the horizon function of rung `q + 1` is `q²/4` times the gap polynomial at `κ = 1/q`. -/
theorem foldHorizon_scale {q : ℝ} (hq : q ≠ 0) (t : ℝ) :
    foldHorizon (q + 1) (q / 2 * t) = q ^ 2 / 4 * ((1 - t) * (q⁻¹ - t)) := by
  unfold foldHorizon foldMass foldASq
  field_simp
  ring

section ChamberLevels

open scoped NNReal

variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book} {V : YM.OS.Chamber S YM.timeAxis}

/-- **The gap inequality at `κ = 1/q` is: the horizon function of rung `q + 1` of `(q/2) T` is nonnegative.** -/
theorem gapAbove_iff_foldHorizon {ℓ : ℝ≥0} {q : ℝ} (hq : 0 < q) :
    GapAbove V ℓ q⁻¹ ↔
      ∀ u : V.H, 0 ≤ foldASq (q + 1) * ‖u‖ ^ 2 - 2 * foldMass (q + 1) * (q / 2) * ‖V.flow.E ℓ u‖ ^ 2 +
        (q / 2) ^ 2 * ‖V.flow.E (ℓ + ℓ) u‖ ^ 2 := by
  have key : ∀ x y z : ℝ, foldASq (q + 1) * x - 2 * foldMass (q + 1) * (q / 2) * y + (q / 2) ^ 2 * z =
      q ^ 2 / 4 * (q⁻¹ * x - (1 + q⁻¹) * y + z) := by
    intro x y z
    unfold foldASq foldMass
    field_simp
    ring
  have hpos : 0 < q ^ 2 / 4 := by positivity
  unfold GapAbove
  constructor
  · intro h u
    rw [key]
    exact mul_nonneg hpos.le (h u)
  · intro h u
    have h1 := h u
    rw [key] at h1
    exact (mul_nonneg_iff_of_pos_left hpos).mp h1

/-- **The contraction factor of a Hecke step is the spin of the rung**: `(2√q/(q + 1))² = a²/M²`. -/
theorem heckeFactor_sq {q : ℝ} (hq : 0 < q) :
    heckeFactor q ^ 2 = foldASq (q + 1) / foldMass (q + 1) ^ 2 := by
  have hq1 : q + 1 ≠ 0 := by positivity
  unfold heckeFactor foldASq foldMass
  rw [div_pow, mul_pow, Real.sq_sqrt hq.le]
  field_simp
  ring

/-- **A Hecke step at `q` gives the gap inequality with `κ = (a/M)²`**, the square of the spin of rung `q + 1`. -/
theorem gapAbove_of_heckeStep (hb : S.Basic) {ℓ : ℝ≥0} {q : ℝ} (hq : 0 < q) (h : IsHeckeStep V ℓ q) :
    GapAbove V ℓ (foldASq (q + 1) / foldMass (q + 1) ^ 2) := by
  rw [← heckeFactor_sq hq]
  exact gapAbove_of_contractsAt hb ((isHeckeStep_iff_contractsAt hq).mp h)

end ChamberLevels

/-- **The ratio of the horizons is at most the square of the spin**: `1/q ≤ 4q/(q + 1)²` for `q ≥ 1`. "No state
between the horizons" is the stronger gap; the Hecke step gives the weaker one. -/
theorem inv_le_spin_sq {q : ℝ} (hq : 1 ≤ q) : q⁻¹ ≤ foldASq (q + 1) / foldMass (q + 1) ^ 2 := by
  have hq0 : 0 < q := by linarith
  unfold foldASq foldMass
  rw [inv_eq_one_div, div_le_div_iff₀ hq0 (by positivity)]
  nlinarith

/-- At `q = 2` the two constants are `½` and `8/9`. -/
theorem constants_two : (2 : ℝ)⁻¹ = 1 / 2 ∧ foldASq (2 + 1) / foldMass (2 + 1) ^ 2 = 8 / 9 := by
  unfold foldASq foldMass
  refine ⟨by norm_num, by norm_num⟩

/-! ### The partial flip and the flattening -/

/-- The flip, a fraction `u` of the way. -/
def flipAt (u r : ℝ) : ℝ := r + u * (2 * mass - 2 * r)

theorem flipAt_zero (r : ℝ) : flipAt 0 r = r := by
  unfold flipAt
  ring

theorem flipAt_one (r : ℝ) : flipAt 1 r = flip r := by
  unfold flipAt flip
  ring

/-- Halfway, everything is at `M`. -/
theorem flipAt_half (r : ℝ) : flipAt (1 / 2) r = mass := by
  unfold flipAt
  ring

/-- **The partial flip is a copy scaled by `1 − 2u` about `M`.** -/
theorem flipAt_sub_mass (u r : ℝ) : flipAt u r - mass = (1 - 2 * u) * (r - mass) := by
  unfold flipAt
  ring

/-- **One third of the way, the ergosphere's equator is on the outer horizon and the centre on the inner.** -/
theorem flipAt_third : flipAt (1 / 3) ergo = rPlus ∧ flipAt (1 / 3) 0 = rMinus := by
  unfold flipAt ergo mass rPlus rMinus
  refine ⟨by norm_num, by norm_num⟩

/-- **Two thirds of the way, they are exchanged.** -/
theorem flipAt_two_thirds : flipAt (2 / 3) ergo = rMinus ∧ flipAt (2 / 3) 0 = rPlus := by
  unfold flipAt ergo mass rPlus rMinus
  refine ⟨by norm_num, by norm_num⟩

/-- At one third and two thirds the loop is a copy of scale `1/3` and `−1/3` about `M`. -/
theorem flipAt_third_scale (r : ℝ) :
    flipAt (1 / 3) r - mass = 1 / 3 * (r - mass) ∧ flipAt (2 / 3) r - mass = -(1 / 3) * (r - mass) := by
  refine ⟨?_, ?_⟩ <;> rw [flipAt_sub_mass] <;> ring

/-- The partial flip of the fold rung `D`. -/
def foldFlipAt (D u r : ℝ) : ℝ := r + u * (2 * foldMass D - 2 * r)

theorem foldFlipAt_three (u r : ℝ) : foldFlipAt 3 u r = flipAt u r := by
  unfold foldFlipAt flipAt foldMass mass
  ring

/-- **For the rung `D` the fraction is `1/D`**: there the equator of the ergosphere is on the outer horizon. -/
theorem foldFlipAt_ergo {D : ℝ} (hD : D ≠ 0) : foldFlipAt D (1 / D) (2 * foldMass D) = (D - 1) / 2 := by
  unfold foldFlipAt foldMass
  field_simp
  ring

/-- And the centre is on the inner horizon. -/
theorem foldFlipAt_centre {D : ℝ} (hD : D ≠ 0) : foldFlipAt D (1 / D) 0 = 1 / 2 := by
  unfold foldFlipAt foldMass
  field_simp
  ring

/-- The outer ergosurface of the fold rung `D`. -/
def foldErgoP (D θ : ℝ) : ℝ := foldMass D + Real.sqrt (foldMass D ^ 2 - foldASq D * Real.cos θ ^ 2)

/-- At the poles it is the outer horizon `(D − 1)/2`. -/
theorem foldErgoP_pole {D : ℝ} (hD : 2 ≤ D) : foldErgoP D 0 = (D - 1) / 2 := by
  unfold foldErgoP
  rw [Real.cos_zero, show foldMass D ^ 2 - foldASq D * 1 ^ 2 = ((D - 2) / 4) ^ 2 by
    unfold foldMass foldASq; ring, Real.sqrt_sq (by linarith)]
  unfold foldMass
  ring

/-- At the equator it is `2M = D/2`. -/
theorem foldErgoP_equator {D : ℝ} (hD : 0 ≤ D) : foldErgoP D (Real.pi / 2) = D / 2 := by
  unfold foldErgoP
  rw [Real.cos_pi_div_two, show foldMass D ^ 2 - foldASq D * (0 : ℝ) ^ 2 = foldMass D ^ 2 by ring,
    Real.sqrt_sq (by unfold foldMass; linarith)]
  unfold foldMass
  ring

/-- **The flattening of the outer ergosphere is `1/D`**: its pole-to-equator ratio is `1 − 1/D`. -/
theorem fold_flattening {D : ℝ} (hD : 2 ≤ D) :
    foldErgoP D 0 / foldErgoP D (Real.pi / 2) = 1 - 1 / D := by
  have hD0 : D ≠ 0 := by linarith
  rw [foldErgoP_pole hD, foldErgoP_equator (by linarith)]
  field_simp

/-- The flattening is `1/8` at `D = 8` and `1/32` at `D = 32`. -/
theorem flattening_values :
    foldErgoP 8 0 / foldErgoP 8 (Real.pi / 2) = 1 - 1 / 8 ∧
      foldErgoP 32 0 / foldErgoP 32 (Real.pi / 2) = 1 - 1 / 32 :=
  ⟨fold_flattening (by norm_num), fold_flattening (by norm_num)⟩

/-- The square of the spin is `7/16` at `D = 8` and `31/256` at `D = 32`. -/
theorem spin_values :
    foldASq 8 / foldMass 8 ^ 2 = 7 / 16 ∧ foldASq 32 / foldMass 32 ^ 2 = 31 / 256 := by
  unfold foldASq foldMass
  refine ⟨by norm_num, by norm_num⟩

/-- The touching angle `½ log (D − 1)` is smaller at `D = 8` than at `D = 32`. -/
theorem touch_lower : Real.log (8 - 1) / 2 < Real.log (32 - 1) / 2 := by
  have h : Real.log (8 - 1) < Real.log (32 - 1) := Real.log_lt_log (by norm_num) (by norm_num)
  exact div_lt_div_of_pos_right h (by norm_num)

/-! ### The horizons as drawn -/

/-- For rung 3 the outer horizon, drawn as an ellipse, has squared axis ratio `2/3`. -/
theorem axisRatioSq_rPlus : rPlus ^ 2 / (rPlus ^ 2 + aSq) = 2 / 3 := by
  unfold rPlus aSq
  norm_num

/-- And the inner horizon `1/3`. -/
theorem axisRatioSq_rMinus : rMinus ^ 2 / (rMinus ^ 2 + aSq) = 1 / 3 := by
  unfold rMinus aSq
  norm_num

/-- For the rung `D` the outer horizon has squared axis ratio `1 − 1/D`. -/
theorem fold_axisRatioSq_outer {D : ℝ} (hD : 1 < D) :
    ((D - 1) / 2) ^ 2 / (((D - 1) / 2) ^ 2 + foldASq D) = 1 - 1 / D := by
  have h1 : D - 1 ≠ 0 := by linarith
  have h0 : D ≠ 0 := by linarith
  unfold foldASq
  have hden : ((D - 1) / 2) ^ 2 + (D - 1) / 4 = (D - 1) * D / 4 := by ring
  rw [hden]
  field_simp
  norm_num

/-- And the inner horizon `1/D`. -/
theorem fold_axisRatioSq_inner {D : ℝ} (hD : 0 < D) :
    ((1 : ℝ) / 2) ^ 2 / ((1 / 2) ^ 2 + foldASq D) = 1 / D := by
  have h0 : D ≠ 0 := hD.ne'
  unfold foldASq
  have hden : ((1 : ℝ) / 2) ^ 2 + (D - 1) / 4 = D / 4 := by ring
  rw [hden]
  field_simp
  norm_num

/-- Each squared axis ratio is the horizon's share of `2M`. -/
theorem axisRatioSq_eq_share :
    rPlus ^ 2 / (rPlus ^ 2 + aSq) = rPlus / (2 * mass) ∧
      rMinus ^ 2 / (rMinus ^ 2 + aSq) = rMinus / (2 * mass) := by
  unfold rPlus rMinus aSq mass
  refine ⟨by norm_num, by norm_num⟩

/-! ### Real and complex horizons: the electron, the muon and the tau -/

/-- The horizon equation at temperature `λ`: the Hecke factor at `2`. -/
def pencilTwo (lam t : ℝ) : ℝ := 1 - lam * t + 2 * t ^ 2

/-- At the photon, `λ = 3`, it is twice the horizon function of the rung-3 hole. -/
theorem pencilTwo_three (t : ℝ) : pencilTwo 3 t = 2 * horizon t := by
  unfold pencilTwo horizon mass aSq
  ring

/-- **A real horizon exists exactly when `λ² ≥ 8`**, that is `λ ≥ 2√2` for positive `λ`. -/
theorem real_horizon_iff (lam : ℝ) : (∃ t : ℝ, pencilTwo lam t = 0) ↔ 8 ≤ lam ^ 2 := by
  constructor
  · rintro ⟨t, ht⟩
    unfold pencilTwo at ht
    nlinarith [sq_nonneg (4 * t - lam)]
  · intro h
    have hs := Real.sq_sqrt (show 0 ≤ lam ^ 2 - 8 by linarith)
    refine ⟨(lam + Real.sqrt (lam ^ 2 - 8)) / 4, ?_⟩
    unfold pencilTwo
    linear_combination (1 / 8 : ℝ) * hs

/-- At `λ = 2ρ + 1/ρ` the horizons are the large black hole `ρ` and the small one `1/(2ρ)`. -/
theorem pencilTwo_factor {ρ : ℝ} (hρ : ρ ≠ 0) (t : ℝ) :
    pencilTwo (2 * ρ + 1 / ρ) t = 2 * (t - ρ) * (t - 1 / (2 * ρ)) := by
  unfold pencilTwo
  field_simp
  ring

/-- **The electron anchor, `λ = 1`, has no real horizon.** -/
theorem electron_no_real_horizon : ¬ ∃ t : ℝ, pencilTwo 1 t = 0 := by
  rw [real_horizon_iff]
  norm_num

/-- **Below `λ² = 8` the horizons are complex and lie on the circle of the spin**: `(λ + i√(8 − λ²))/4` is a root,
of squared modulus `½ = a²`. -/
theorem complex_horizon {lam : ℝ} (h : lam ^ 2 < 8) :
    (1 : ℂ) - lam * (⟨lam / 4, Real.sqrt (8 - lam ^ 2) / 4⟩ : ℂ) +
        2 * (⟨lam / 4, Real.sqrt (8 - lam ^ 2) / 4⟩ : ℂ) ^ 2 = 0 ∧
      Complex.normSq (⟨lam / 4, Real.sqrt (8 - lam ^ 2) / 4⟩ : ℂ) = aSq := by
  have hs := Real.mul_self_sqrt (show 0 ≤ 8 - lam ^ 2 by linarith)
  have hz : ∀ z : ℂ, z ^ 2 = z * z := fun z => sq z
  constructor
  · rw [hz]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.zero_re]
      linear_combination (-1 / 8 : ℝ) * hs
    · simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.one_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.zero_im]
      ring
  · rw [Complex.normSq_mk]
    unfold aSq
    linear_combination (1 / 16 : ℝ) * hs

/-- The electron's complex horizon `(1 + i√7)/4` is on the circle of the spin. -/
theorem electron_complex_horizon :
    Complex.normSq (⟨(1 : ℝ) / 4, Real.sqrt (8 - (1 : ℝ) ^ 2) / 4⟩ : ℂ) = aSq :=
  (complex_horizon (lam := 1) (by norm_num)).2

/-- **The muon has real horizons**: the large black hole `103.38` and its small partner. -/
theorem muon_horizons :
    pencilTwo (2 * 103.38 + 1 / 103.38) 103.38 = 0 ∧
      pencilTwo (2 * 103.38 + 1 / 103.38) (1 / (2 * 103.38)) = 0 := by
  refine ⟨?_, ?_⟩ <;> rw [pencilTwo_factor (by norm_num)] <;> ring

/-- **The tau has real horizons**: the large black hole `1738.61` and its small partner. -/
theorem tau_horizons :
    pencilTwo (2 * 1738.61 + 1 / 1738.61) 1738.61 = 0 ∧
      pencilTwo (2 * 1738.61 + 1 / 1738.61) (1 / (2 * 1738.61)) = 0 := by
  refine ⟨?_, ?_⟩ <;> rw [pencilTwo_factor (by norm_num)] <;> ring

/-- Their temperatures `λ = 2ρ + 1/ρ` are the masses in electron masses, `206.77` and `3477.2`. -/
theorem lepton_masses :
    ((206.76 : ℝ) < 2 * 103.38 + 1 / 103.38 ∧ (2 * 103.38 + 1 / 103.38 : ℝ) < 206.78) ∧
      ((3477.2 : ℝ) < 2 * 1738.61 + 1 / 1738.61 ∧ (2 * 1738.61 + 1 / 1738.61 : ℝ) < 3477.3) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-! ### The swap in the middle and the golden rung -/

/-- The inner horizon of rung `D` in units of `2M`. -/
def normInner (D : ℝ) : ℝ := 1 / D

/-- The outer horizon of rung `D` in units of `2M`. -/
def normOuter (D : ℝ) : ℝ := 1 - 1 / D

theorem norm_sum (D : ℝ) : normInner D + normOuter D = 1 := by
  unfold normInner normOuter
  ring

/-- The swap is in the middle for every rung. -/
theorem norm_midpoint (D : ℝ) : (normInner D + normOuter D) / 2 = 1 / 2 := by
  rw [norm_sum]

/-- In these units the flip is `x ↦ 1 − x`. -/
theorem norm_flip (D : ℝ) : 1 - normInner D = normOuter D ∧ 1 - normOuter D = normInner D := by
  unfold normInner normOuter
  refine ⟨rfl, by ring⟩

/-- They are the horizons of `foldHorizon` divided by `2M = D/2`. -/
theorem norm_eq_fold {D : ℝ} (hD : D ≠ 0) :
    normInner D = (1 / 2) / (2 * foldMass D) ∧ normOuter D = ((D - 1) / 2) / (2 * foldMass D) := by
  unfold normInner normOuter foldMass
  refine ⟨?_, ?_⟩ <;> field_simp <;> ring

/-- **The golden rung**: the two horizons are roots of `x² − x − 1` exactly when `D² + D − 1 = 0`. -/
theorem golden_rung {D : ℝ} (hD : D ≠ 0) :
    (normInner D ^ 2 - normInner D - 1 = 0 ↔ D ^ 2 + D - 1 = 0) ∧
      (normOuter D ^ 2 - normOuter D - 1 = 0 ↔ D ^ 2 + D - 1 = 0) := by
  have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have key : (1 / D) ^ 2 - 1 / D - 1 = -(D ^ 2 + D - 1) / D ^ 2 := by
    field_simp
    ring
  have key2 : (1 - 1 / D) ^ 2 - (1 - 1 / D) - 1 = -(D ^ 2 + D - 1) / D ^ 2 := by
    field_simp
    ring
  unfold normInner normOuter
  rw [key, key2, div_eq_zero_iff, neg_eq_zero]
  simp [hD]

/-- **The root midpoint identity**: the roots of `x² − x − 1` add to one, so their midpoint is `½`. -/
theorem root_midpoint :
    Real.goldenRatio + Real.goldenConj = 1 ∧ (Real.goldenRatio + Real.goldenConj) / 2 = 1 / 2 := by
  have h : Real.goldenRatio + Real.goldenConj = 1 := by
    unfold Real.goldenRatio Real.goldenConj
    ring
  exact ⟨h, by rw [h]⟩

/-- The quartic `t⁴ − 3t² + 1` is the product of the two golden quadratics. -/
theorem quartic_factor (t : ℝ) : t ^ 4 - 3 * t ^ 2 + 1 = (t ^ 2 + t - 1) * (t ^ 2 - t - 1) := by
  ring

/-- **The degree-four moment of a jitterbug vertex** `(1, t, 0)`, on the unit sphere: it vanishes exactly on the
golden quadratics. -/
theorem jitterbug_quartic (t : ℝ) :
    (1 + t ^ 4) / (1 + t ^ 2) ^ 2 - 3 / 5 =
      2 / 5 * ((t ^ 2 + t - 1) * (t ^ 2 - t - 1)) / (1 + t ^ 2) ^ 2 := by
  have h : (1 + t ^ 2) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-! ### The shells: the cubic one against the hexagonal ones -/

/-- The cubic harmonic of degree four, `5(x⁴ + y⁴ + z⁴) − 3|v|⁴`. -/
def quartic (v : ℤ × ℤ × ℤ) : ℤ :=
  5 * (v.1 ^ 4 + v.2.1 ^ 4 + v.2.2 ^ 4) - 3 * (v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2) ^ 2

/-- Its sum over the shell of norm `N`. -/
def shellQuartic (N : ℤ) : ℤ := ((shell N).map quartic).sum

set_option maxRecDepth 100000 in
/-- **The quartic moments of the four shells**: `−24, 192, −432, −384`. In units of `|v|⁴ = N²` they are
`−6, +12, −12, −6`: the cubic shell positive, the others negative. -/
theorem shell_quartic_sums :
    shellQuartic 2 = -24 ∧ shellQuartic 4 = 192 ∧ shellQuartic 6 = -432 ∧ shellQuartic 8 = -384 := by
  decide

/-- **The cubic shell and the two hexagonal shells cancel exactly**: on the unit sphere the degree-four moments of
the shells of `12`, `6` and `12` add to zero. -/
theorem cubic_hexagonal_cancel :
    (shellQuartic 2 : ℚ) / 2 ^ 2 + (shellQuartic 4 : ℚ) / 4 ^ 2 + (shellQuartic 8 : ℚ) / 8 ^ 2 = 0 := by
  obtain ⟨h2, h4, -, h8⟩ := shell_quartic_sums
  rw [h2, h4, h8]
  norm_num

/-- The cubic shell and the shell of `24` cancel as well. -/
theorem cubic_cancel_twentyfour :
    (shellQuartic 4 : ℚ) / 4 ^ 2 + (shellQuartic 6 : ℚ) / 6 ^ 2 = 0 := by
  obtain ⟨-, h4, h6, -⟩ := shell_quartic_sums
  rw [h4, h6]
  norm_num

/-- Past the midpoint the partial flip reverses the order of the radii. -/
theorem flipAt_reverses {u : ℝ} (hu : 1 / 2 < u) {r r' : ℝ} (h : r < r') : flipAt u r' < flipAt u r := by
  have e : flipAt u r' - flipAt u r = (1 - 2 * u) * (r' - r) := by
    unfold flipAt
    ring
  nlinarith

/-- **The two shells swap at the midpoint.** Before the flip the shell of `12` (radius `1`) is inside the cubic
shell (radius `√2`); at `u = ½` both are at `M`; after the flip the cubic shell is inside. -/
theorem shells_swap :
    (1 : ℝ) < Real.sqrt 2 ∧ flipAt (1 / 2) 1 = flipAt (1 / 2) (Real.sqrt 2) ∧ flip (Real.sqrt 2) < flip 1 := by
  have h : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  refine ⟨h, by rw [flipAt_half, flipAt_half], ?_⟩
  unfold flip
  linarith

/-! ### The four shells after the flip -/

/-- **The order of the four shells after the flip**, by distance from the centre: the cubic `6`, then the `24`,
then the two `12`s together. -/
theorem after_flip_order :
    |flip (Real.sqrt 2)| < |flip (Real.sqrt 3)| ∧ |flip (Real.sqrt 3)| < |flip 1| ∧ |flip 2| = |flip 1| := by
  have h2 : (1.41 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h2' : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h3 : (1.73 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h3' : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have e2 : |flip (Real.sqrt 2)| = 3 / 2 - Real.sqrt 2 := by
    unfold flip mass
    rw [abs_of_pos (by linarith)]
    ring
  have e3 : |flip (Real.sqrt 3)| = Real.sqrt 3 - 3 / 2 := by
    unfold flip mass
    rw [abs_of_neg (by linarith)]
    ring
  have e1 : |flip 1| = 1 / 2 := by
    unfold flip mass
    rw [abs_of_pos (by norm_num)]
    norm_num
  have e4 : |flip 2| = 1 / 2 := by
    unfold flip mass
    rw [abs_of_neg (by norm_num)]
    norm_num
  rw [e1, e2, e3, e4]
  refine ⟨by linarith, by linarith, rfl⟩

/-- The degree-four moments summed from the inside out, before the flip: `−6, +6, −6, −12`. -/
theorem running_before :
    (shellQuartic 2 : ℚ) / 2 ^ 2 = -6 ∧
      (shellQuartic 2 : ℚ) / 2 ^ 2 + (shellQuartic 4 : ℚ) / 4 ^ 2 = 6 ∧
      (shellQuartic 2 : ℚ) / 2 ^ 2 + (shellQuartic 4 : ℚ) / 4 ^ 2 + (shellQuartic 6 : ℚ) / 6 ^ 2 = -6 ∧
      (shellQuartic 2 : ℚ) / 2 ^ 2 + (shellQuartic 4 : ℚ) / 4 ^ 2 + (shellQuartic 6 : ℚ) / 6 ^ 2 +
        (shellQuartic 8 : ℚ) / 8 ^ 2 = -12 := by
  obtain ⟨h2, h4, h6, h8⟩ := shell_quartic_sums
  rw [h2, h4, h6, h8]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **After the flip**, in the order of `after_flip_order`: `+12, 0, −12`. The two innermost shells cancel. -/
theorem running_after :
    (shellQuartic 4 : ℚ) / 4 ^ 2 = 12 ∧
      (shellQuartic 4 : ℚ) / 4 ^ 2 + (shellQuartic 6 : ℚ) / 6 ^ 2 = 0 ∧
      (shellQuartic 4 : ℚ) / 4 ^ 2 + (shellQuartic 6 : ℚ) / 6 ^ 2 +
        ((shellQuartic 2 : ℚ) / 2 ^ 2 + (shellQuartic 8 : ℚ) / 8 ^ 2) = -12 := by
  obtain ⟨h2, h4, h6, h8⟩ := shell_quartic_sums
  rw [h2, h4, h6, h8]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end YangMills.HorizonFlip
