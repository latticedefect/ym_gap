import YMGap.KerrNewmanHecke
import YMGap.PlaquetteCell

/-!
# The rung `D = 0`: the massless hole with imaginary spin, and the dimension as energy (2026-11-23)

Tom, 2026-11-23: "yeah its D=0 so only -1/2 which is imaginary"; "the blackholes dimension is sort of like its energy
state it seems when its really small"; "yeah and reality is just a bunch of these moving around.. that is really what gives
us reality and number theory we get the heck and he l functions .. go with it".

## Where it stood

* `ErgoHecke`, `KerrNewmanHecke`: the step at `q` is the hole `M = (q + 1)/4`, `a² = q/4`, horizons `q/2` and `½`, the photon
  `q + 1`, the band `|λ| ≤ 2√q`, and with a charge `Q` the gap closes at `Q² = ((q − 1)/4)²`.
* rh-lean (read, not imported): the step at `q` is the rung `D = q + 1` (`HawkingRungs`, `M = D/4`, `a² = (D − 1)/4`). The
  rung's spin axis is `(D − 1)/2`, `−½` at `D = 0` (`SpinReal.spinAxis_values`). At `0D` the flip is `w ↦ −w`
  (`zero_dim_flip`), and the Boltzmann factor is a closed clock (`HawkingRungs.zero_dim`).

## What is here

1. **The dimension is the energy.** `mass_eq_rung`: the hole of the rung `D` has mass `D/4`. `photon_eq_rung`: its photon,
   the vacuum's Hecke value `q + 1`, is `D`. `rPlus_eq_spinAxis`: its outer horizon is the rung's spin axis `(D − 1)/2`.
   `spinAxis_mirror`: `D ↦ 4 − D` sends it to `1 − (D − 1)/2`.
2. **The rung `D = 0`** (`q = −1`):
   * `zero_mass`: `M = 0`. `zero_photon`: the photon is `0`, no vacuum energy.
   * `zero_spin`: the spin squared is `−¼`, and `spinC = i/2` squares to it: the spin is imaginary.
   * **`zero_horizons`**: `r² − 2Mr + a² = (r − ½)(r + ½)`, horizons `±½`. **`zero_spinAxis`**: the outer one, the spin axis,
     is `−½`.
   * `zero_edge`: the band's edge `2√q` is `2i`, with `(2i)² = 4q`. **`zero_photon_in_band`**: the photon `0` lies inside the
     band, `|0| ≤ |2i|`. There is no gap above the band.
   * **`zero_extremal`**: with the charge `Q = ½` the horizon function is `r²`: both horizons at `0`, `a² + Q² = 0`. This is
     `KerrNewmanHecke`'s extremal charge at `q = −1` (`zero_extremal_charge`).

3. **The spin axis is the Myers–Perry plane count** (Tom: "the spin axis is myers perry so D-1/2"). In `D` dimensions the
   `D − 1` space dimensions pair into rotation planes. `planes D = ⌊(D − 1)/2⌋`, and `leftover D` is `½` when `D` is even
   (one axis unpaired) and `0` when it is odd. `planes` is `PlaquetteCell.mpSpinCount`, which already
   counts the cell's planes and matches them to the plaquette planes (`PlaquetteCell.card_pair_eq_spinCount`).
   * **`spinAxis_planes`**: `(D − 1)/2 = planes D + leftover D` for every `D ≥ 1`.
   * `leftover_half`: `spinAxis (2m + 2) = m + ½`, `m` planes and a half (rh-lean `SpinReal.leftover_half`).
     `planes_four`, `planes_eight`, `planes_twentyfour`: 1, 3, 11.
   * `spinAxis_glue`: `spinAxis (D₁ + D₂) = spinAxis D₁ + spinAxis D₂ + ½` (rh-lean `SpinReal.leftover_glue`).
   * **`spin_sq_per_plane`**: the hole's spin squared `a² = (D − 1)/4` is `½` per plane: the equal-spin reading, with
     `a_i² = ½` in each plane. **`zero_spin_per_plane`**: at `D = 0`, `a² = (−½)·½ = −¼`.

   The count, not the geometry: the record's holes keep the Kerr-form horizons `r² − 2Mr + a² = 0` with `M = D/4`. A
   Myers–Perry hole in `D` dimensions has another horizon equation.

## What it says

* **Small holes: the dimension is the energy.** Along the ladder the mass is linear in the rung (`M = D/4`), and the
  vacuum's Hecke value is the rung itself. At `D = 0` both are zero. The spin is imaginary and only the horizon `−½` is
  left on the outer side.
* **Cold and collapsed is gapless.** At `D = 0` the photon sits inside the band, and with `Q = ½` the hole is extremal at
  `r = 0`.

## What it does not give

* Any statement about their gauge field. This is the dictionary at one rung, not a construction from their theory.
* Tom's larger reading, that reality is many such holes in motion and that Hecke operators and `L`-functions are what their
  motion gives, is a program. The identities here and in `ErgoHecke` are the parts of it that are proved.
-/

set_option autoImplicit false

noncomputable section

namespace ZeroRung

open Real ErgoHecke

/-! ## 1. The dimension is the energy -/

/-- The rung's spin axis `(D − 1)/2`. -/
def spinAxis (D : ℝ) : ℝ := (D - 1) / 2

/-- **The hole of the rung `D` has mass `D/4`.** -/
theorem mass_eq_rung (D : ℝ) : mass (D - 1) = D / 4 := by
  unfold mass
  ring

/-- **Its photon, the vacuum's Hecke value, is the rung.** -/
theorem photon_eq_rung (D : ℝ) : (D - 1) + 1 = D := by ring

/-- **Its outer horizon is the rung's spin axis.** -/
theorem rPlus_eq_spinAxis (D : ℝ) : rPlus (D - 1) = spinAxis D := by
  unfold rPlus spinAxis
  ring

theorem spinAxis_mirror (D : ℝ) : spinAxis (4 - D) = 1 - spinAxis D := by
  unfold spinAxis
  ring

/-! ## 2. The rung `D = 0` -/

theorem zero_mass : mass (-1) = 0 := by
  unfold mass
  norm_num

theorem zero_photon : (-1 : ℝ) + 1 = 0 := by norm_num

/-- The spin of the step at `q`, as a complex number: `√(q/4)`, imaginary for `q < 0`. -/
def spinC (q : ℝ) : ℂ := if 0 ≤ q then ((√q / 2 : ℝ) : ℂ) else ((√(-q) / 2 : ℝ) : ℂ) * Complex.I

/-- **At `D = 0` the spin is imaginary**: `a = i/2`, and `a² = q/4 = −¼`. -/
theorem zero_spin : spinC (-1) = Complex.I / 2 ∧ spinC (-1) ^ 2 = ((-1 : ℝ) / 4 : ℝ) := by
  have h : spinC (-1) = Complex.I / 2 := by
    unfold spinC
    rw [if_neg (by norm_num), neg_neg, sqrt_one]
    push_cast
    ring
  refine ⟨h, ?_⟩
  rw [h, div_pow, Complex.I_sq]
  push_cast
  ring

/-- **The horizons at `D = 0` are `±½`.** -/
theorem zero_horizons (r : ℝ) : r ^ 2 - 2 * mass (-1) * r + (-1) / 4 = (r - 1 / 2) * (r + 1 / 2) := by
  rw [zero_mass]
  ring

/-- **The outer horizon, the spin axis, is `−½`.** -/
theorem zero_spinAxis : spinAxis 0 = -1 / 2 := by
  unfold spinAxis
  norm_num

/-- The band's edge at `D = 0` is `2i`: its square is `4q = −4`. -/
theorem zero_edge : (2 * Complex.I) ^ 2 = ((4 * (-1 : ℝ) : ℝ) : ℂ) := by
  rw [mul_pow, Complex.I_sq]
  push_cast
  ring

/-- **The photon lies inside the band**: no gap above it. -/
theorem zero_photon_in_band : ‖(((-1 : ℝ) + 1 : ℝ) : ℂ)‖ ≤ ‖2 * Complex.I‖ := by
  rw [show ((-1 : ℝ) + 1) = 0 by norm_num]
  simp

/-- **With the charge `Q = ½` the hole at `D = 0` is extremal at `r = 0`.** -/
theorem zero_extremal (r : ℝ) : r ^ 2 - 2 * mass (-1) * r + (-1) / 4 + (1 / 2) ^ 2 = r ^ 2 := by
  rw [zero_mass]
  ring

/-- That charge is `KerrNewmanHecke`'s extremal charge `(q − 1)/4` at `q = −1`, up to sign. -/
theorem zero_extremal_charge : ((-1 : ℝ) - 1) / 4 = -(1 / 2) := by norm_num

/-! ## 3. The spin axis is the Myers–Perry plane count -/

/-- The number of rotation planes in `D` dimensions, `⌊(D − 1)/2⌋`: the record's `PlaquetteCell.mpSpinCount`
(2026-11-16, the thesis's `mpSpinCount`), reused here. -/
abbrev planes (D : ℕ) : ℕ := YangMills.PlaquetteCell.mpSpinCount D

/-- The unpaired axis: `½` in even dimension, `0` in odd. -/
def leftover (D : ℕ) : ℝ := if D % 2 = 0 then 1 / 2 else 0

/-- **The spin axis is the planes plus the leftover half.** -/
theorem spinAxis_planes (D : ℕ) (hD : 1 ≤ D) : spinAxis D = planes D + leftover D := by
  unfold spinAxis planes YangMills.PlaquetteCell.mpSpinCount leftover
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' D
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h1 : (2 * (j + 1) - 1) / 2 = j := by omega
    have h2 : 2 * (j + 1) % 2 = 0 := by omega
    rw [h1, if_pos h2]
    push_cast
    ring
  · have h1 : (2 * k + 1 - 1) / 2 = k := by omega
    have h2 : ¬ ((2 * k + 1) % 2 = 0) := by omega
    rw [h1, if_neg h2]
    push_cast
    ring

/-- **`m` planes and a half.** -/
theorem leftover_half (m : ℕ) : spinAxis (2 * m + 2) = m + 1 / 2 := by
  unfold spinAxis
  ring

theorem planes_four : planes 4 = 1 := by decide
theorem planes_eight : planes 8 = 3 := YangMills.PlaquetteCell.mpSpinCount_eight
theorem planes_twentyfour : planes 24 = 11 := by decide

/-- Gluing two rungs adds their spin axes and a half. -/
theorem spinAxis_glue (D₁ D₂ : ℝ) : spinAxis (D₁ + D₂) = spinAxis D₁ + spinAxis D₂ + 1 / 2 := by
  unfold spinAxis
  ring

/-- **The spin squared is `½` per plane.** -/
theorem spin_sq_per_plane {D : ℝ} (hD : 1 ≤ D) : spin (D - 1) ^ 2 = spinAxis D * (1 / 2) := by
  rw [spin_sq (by linarith)]
  unfold spinAxis
  ring

/-- **At `D = 0`, a negative half plane: `a² = (−½)·½ = −¼`.** -/
theorem zero_spin_per_plane : spinAxis 0 * (1 / 2) = (-1 : ℝ) / 4 := by
  unfold spinAxis
  norm_num

end ZeroRung
