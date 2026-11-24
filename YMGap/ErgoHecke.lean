import YMGap.WickAngle
import YMGap.HorizonFlip

/-!
# The ergosphere's frequency in Hecke: the horizon's rotation is the contraction (2026-11-23)

Tom, 2026-11-23: "don't we get the heck codes from how this works something werid with trees the ergosphere make a
frequency in hecke"; to the reading below, "Yes, state it".

## Where it stood

The record reads a Hecke step at `q` on a Kerr hole. These are rh-lean files, read here and not imported (rh-lean is
read-only); their statements are restated below where they are used.

* **The hole** (rh-lean `plans_2026-11-22/hecke_touch/`, `ErgoTemp.lean`, `HawkingRungs.lean`). `M = (q + 1)/4`,
  `a = √q/2`, with horizons `q/2` and `½`. It is the rung `D = q + 1`.
* **A Hecke value is a latitude.** `λ = 2√q c`, with `c = cos θ`, is the ergosurface at latitude `θ`. It lies at or
  outside the outer horizon exactly when `λ² ≤ 4q` (`ErgoTemp.ergo_outside_iff_ramanujan`). The photon `λ = q + 1`
  is the imaginary latitude `i · ½ log q`, where the two ergosurfaces meet (`ergo_photon`,
  `HeckeTouch.photon_imaginary_angle`).
* **On the tree the latitude is a turn.** `λ` splits into `x² − λx + q`, with roots `√q e^{±iθ}`: a non-backtracking step
  turns by `±θ` (`EsTower.ihara_root_on_circle`).
* **The codes** (`CodesLight.lean`). Duursma's zeta function of a binary code is a Hecke spectrum at `q = 2`. Its photon
  factor `(1 − T)(1 − 2T)` is the hole with horizons `1` and `½` (here `HorizonFlip`).
* **The surface gravities.** `q κ₊ = tanh(½ log q)` (`CodesLight.tanh_touch_eq_surface_gravity`). The rung's horizon
  angular velocity is `Ω = 2/(D √(D − 1))` (`HawkingRungs.omg_eq_kerr`). The inner horizon's surface gravity and angular
  velocity form a pure phase `e^{iθ_D}`, with `D = csc²(θ_D/2)` and `θ_D = gd(β_D/2)` (`hawking_page/NOTES.md` §2).
* **The Wick angle** (`WickAngle`). `φ = wickAngle q = gd(½ log q)`, with `cos φ = 2√q/(q + 1)`, the contraction off
  the photon.

## What is here

The hole of the step at `q` is defined for every real `q`: `mass`, `spin`, `rPlus = q/2`, `rMinus = ½`, `horizon`, and
at a horizon `r` the surface gravity `kappa q r = (r₊ − r₋)/(2(r² + a²))` and the angular velocity
`omega q r = a/(r² + a²)`. Throughout, `q > 0`.

1. **The hole.** `spin_sq`: `a² = q/4`. `horizon_factor`: `r² − 2Mr + a² = (r − q/2)(r − ½)`. `rPlus_eq`, `rMinus_eq`: for
   `q ≥ 1` these are `M ± √(M² − a²)`.
2. **Both horizons carry the Wick angle.** In units of its own diameter `2r`, each horizon has
   * **`outer_kappa`, `inner_kappa`: surface gravity `2r κ = sin φ = (q − 1)/(q + 1)`**;
   * **`outer_omega`, `inner_omega`: angular velocity `2r Ω = cos φ = 2√q/(q + 1)`**.

   `unit_phase`: `(2rκ)² + (2rΩ)² = 1` at both. **`phase_complex`**: `2r₊(κ₊ + iΩ₊) = i e^{−iφ}`. `kappa_eq_tanh`:
   `2r₊κ₊ = tanh(½ log q)`.
3. **The rotation is the contraction.** **`contraction_eq_rotation`: `2√q/(q + 1) = 2r₊Ω₊`.** `classKappa_eq`:
   `(2r₊Ω₊)² = 4q/(q + 1)²`, the class walks' contraction under Ramanujan (`ClassClock`'s `F.kappa`). **`walk_value`**: a Hecke
   value at latitude `θ`, over the degree, is `λ/(q + 1) = 2r₊Ω₊ · cos θ`, the horizon's rotation read at the mode's
   latitude. **`photon_value`**: at the imaginary latitude `cosh(½ log q)` it is `1`. `gap_eq`: the gap per step is
   `(√q − 1)²/(q + 1) = 1 − 2r₊Ω₊`.
4. **The ergosurfaces.** `ergoSq q c = M² − a²c²`, the squared offset of the ergosurface from `M` at latitude `c`.
   **`ergo_outside_iff`**: it is at or outside the outer horizon (`≥ M² − a²`) exactly when `(2√q c)² ≤ 4q`. Ramanujan is
   the matter sitting in the ergoregion. **`ergo_photon`**: at `c = cosh(½ log q)` it is `0`, so the two ergosurfaces meet
   there.
5. **Extremal.** `extremal`: at `q = 1` the horizons meet, `κ₊ = 0`, and `2r₊Ω₊ = 1`. The hole rotates at full speed and
   there is no gap.
6. **The inner phase.** `innerPhase q = π/2 − φ`. `inner_phase`: `κ₋ = cos(innerPhase)`, `Ω₋ = sin(innerPhase)`, the
   record's `κ₋ + iΩ₋ = e^{iθ_D}`. **`rung_eq_csc_sq`: `q + 1 = csc²(innerPhase/2)`**, the record's `D = csc²(θ_D/2)`, so the
   record's `θ_D` is `π/2 − φ`. `innerPhase_three`: at the photon rung `D = 4` it is `π/3` (the record's), where
   `φ = π/6`.
7. **The codes and the tower.** `codes_hole`: at `q = 2` this is `HorizonFlip`'s hole, `M = 3/4`, `a² = ½`, `r₊ = 1`,
   `r₋ = ½`, with the same `Ω_H` (`omega_two`). `codes_rotation`: `2r₊Ω₊ = 2√2/3`. `tower_rotation`: at `q = 4`, the tower's
   probe prime, `2r₊Ω₊ = 4/5`, the factor the record's light pulses settle at (`TowerTouch.tower_contraction`).

## What it says

* **The frequency a Hecke step makes is the horizon's.** The photon is the latitude where the horizon's rotation `2r₊Ω₊`,
  read at it, reaches `1`. Matter at a real latitude gets at most `2r₊Ω₊ < 1`. That is the contraction off the vacuum, and
  the gap is how far the hole falls short of rotating at full speed.
* **The Hawking temperature and the rotation are one turn.** `2rκ` and `2rΩ` are the sine and cosine of the Wick angle on
  both horizons. As `q → 1` the turn goes to `0`, the hole goes cold and extremal, and the gap closes.

## What it does not give

* That their transfer step is a Hecke step on such a hole. The hole is the reading of the number `q`, not a construction
  from their fields.
* Codes. A code is an input and the hole reads its zeta function. Whether every extremal code keeps its matter at the
  real latitudes is Duursma's conjecture, and it is not touched here.
-/

set_option autoImplicit false

noncomputable section

namespace ErgoHecke

open Real WickAngle

/-! ## 1. The hole of a step at `q` -/

/-- The mass `M = (q + 1)/4`. -/
def mass (q : ℝ) : ℝ := (q + 1) / 4

/-- The spin `a = √q/2`. -/
def spin (q : ℝ) : ℝ := √q / 2

/-- The outer horizon `q/2`. -/
def rPlus (q : ℝ) : ℝ := q / 2

/-- The inner horizon `½`. -/
def rMinus : ℝ := 1 / 2

/-- The horizon function `r² − 2Mr + a²`. -/
def horizon (q r : ℝ) : ℝ := r ^ 2 - 2 * mass q * r + spin q ^ 2

/-- The surface gravity at the horizon `r`: `(r₊ − r₋)/(2(r² + a²))`. -/
def kappa (q r : ℝ) : ℝ := (rPlus q - rMinus) / (2 * (r ^ 2 + spin q ^ 2))

/-- The angular velocity at the horizon `r`: `a/(r² + a²)`. -/
def omega (q r : ℝ) : ℝ := spin q / (r ^ 2 + spin q ^ 2)

theorem spin_sq {q : ℝ} (hq : 0 ≤ q) : spin q ^ 2 = q / 4 := by
  unfold spin
  rw [div_pow, sq_sqrt hq]
  norm_num

theorem horizon_factor {q : ℝ} (hq : 0 ≤ q) (r : ℝ) : horizon q r = (r - rPlus q) * (r - rMinus) := by
  unfold horizon
  rw [spin_sq hq]
  unfold mass rPlus rMinus
  ring

theorem disc_eq {q : ℝ} (hq : 0 ≤ q) : mass q ^ 2 - spin q ^ 2 = ((q - 1) / 4) ^ 2 := by
  rw [spin_sq hq]
  unfold mass
  ring

theorem rPlus_eq {q : ℝ} (hq : 1 ≤ q) : rPlus q = mass q + √(mass q ^ 2 - spin q ^ 2) := by
  rw [disc_eq (by linarith), sqrt_sq (by linarith)]
  unfold rPlus mass
  ring

theorem rMinus_eq {q : ℝ} (hq : 1 ≤ q) : rMinus = mass q - √(mass q ^ 2 - spin q ^ 2) := by
  rw [disc_eq (by linarith), sqrt_sq (by linarith)]
  unfold rMinus mass
  ring

/-! ## 2. Both horizons carry the Wick angle -/

theorem outer_kappa {q : ℝ} (hq : 0 < q) : 2 * rPlus q * kappa q (rPlus q) = sin (wickAngle q) := by
  rw [sin_wickAngle hq]
  unfold kappa
  rw [spin_sq hq.le]
  unfold rPlus rMinus
  have h1 : 0 < q + 1 := by linarith
  field_simp
  ring

theorem outer_omega {q : ℝ} (hq : 0 < q) : 2 * rPlus q * omega q (rPlus q) = cos (wickAngle q) := by
  rw [cos_wickAngle hq]
  unfold omega
  rw [spin_sq hq.le]
  unfold rPlus spin
  have h1 : 0 < q + 1 := by linarith
  field_simp
  ring

theorem inner_kappa {q : ℝ} (hq : 0 < q) : 2 * rMinus * kappa q rMinus = sin (wickAngle q) := by
  rw [sin_wickAngle hq]
  unfold kappa
  rw [spin_sq hq.le]
  unfold rPlus rMinus
  have h1 : 0 < q + 1 := by linarith
  field_simp
  ring

theorem inner_omega {q : ℝ} (hq : 0 < q) : 2 * rMinus * omega q rMinus = cos (wickAngle q) := by
  rw [cos_wickAngle hq]
  unfold omega
  rw [spin_sq hq.le]
  unfold rMinus spin
  have h1 : 0 < q + 1 := by linarith
  field_simp
  ring

/-- **Each horizon's complex surface gravity, in units of its diameter, is a unit phase.** -/
theorem unit_phase {q : ℝ} (hq : 0 < q) {r : ℝ} (hr : r = rPlus q ∨ r = rMinus) :
    (2 * r * kappa q r) ^ 2 + (2 * r * omega q r) ^ 2 = 1 := by
  rcases hr with rfl | rfl
  · rw [outer_kappa hq, outer_omega hq, sin_sq_add_cos_sq]
  · rw [inner_kappa hq, inner_omega hq, sin_sq_add_cos_sq]

/-- **The outer horizon's complex surface gravity is `i e^{−iφ}`**, in units of its diameter. -/
theorem phase_complex {q : ℝ} (hq : 0 < q) :
    ((2 * rPlus q * kappa q (rPlus q) : ℝ) : ℂ) + ((2 * rPlus q * omega q (rPlus q) : ℝ) : ℂ) * Complex.I
      = Complex.I * Complex.exp (-(wickAngle q : ℂ) * Complex.I) := by
  rw [outer_kappa hq, outer_omega hq, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    Complex.ofReal_sin, Complex.ofReal_cos]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem kappa_eq_tanh {q : ℝ} (hq : 0 < q) : 2 * rPlus q * kappa q (rPlus q) = tanh (log q / 2) := by
  rw [outer_kappa hq]
  unfold wickAngle
  rw [sin_gd]

/-! ## 3. The rotation is the contraction -/

/-- **The contraction off the photon is the horizon's rotation.** -/
theorem contraction_eq_rotation {q : ℝ} (hq : 0 < q) : 2 * √q / (q + 1) = 2 * rPlus q * omega q (rPlus q) := by
  rw [outer_omega hq, cos_wickAngle hq]

/-- Its square is the class walks' contraction `4q/(q + 1)²`. -/
theorem classKappa_eq {q : ℝ} (hq : 0 < q) : (2 * rPlus q * omega q (rPlus q)) ^ 2 = 4 * q / (q + 1) ^ 2 := by
  rw [← contraction_eq_rotation hq, div_pow, mul_pow, sq_sqrt hq.le]
  norm_num

/-- **A Hecke value at latitude `θ`, over the degree, is the horizon's rotation read at that latitude.** -/
theorem walk_value {q : ℝ} (hq : 0 < q) (θ : ℝ) :
    2 * √q * Real.cos θ / (q + 1) = 2 * rPlus q * omega q (rPlus q) * Real.cos θ := by
  rw [← contraction_eq_rotation hq]
  ring

/-- **At the photon's imaginary latitude the rotation reaches one.** -/
theorem photon_value {q : ℝ} (hq : 0 < q) : 2 * rPlus q * omega q (rPlus q) * cosh (log q / 2) = 1 := by
  rw [← contraction_eq_rotation hq, cosh_half_log hq]
  have hs : 0 < √q := sqrt_pos.mpr hq
  have h1 : 0 < q + 1 := by linarith
  field_simp

/-- The gap per step is how far the hole falls short of rotating at full speed. -/
theorem gap_eq {q : ℝ} (hq : 0 < q) : (√q - 1) ^ 2 / (q + 1) = 1 - 2 * rPlus q * omega q (rPlus q) := by
  rw [← contraction_eq_rotation hq]
  have h1 : 0 < q + 1 := by linarith
  field_simp
  nlinarith [sq_sqrt hq.le]

/-! ## 4. The ergosurfaces -/

/-- The squared offset of the ergosurface from `M` at latitude `c = cos θ`: `M² − a²c²`. -/
def ergoSq (q c : ℝ) : ℝ := mass q ^ 2 - spin q ^ 2 * c ^ 2

/-- **Ramanujan is the matter sitting in the ergoregion**: the ergosurface at `c` is at or outside the outer horizon
exactly when the Hecke value `2√q c` has square at most `4q`. -/
theorem ergo_outside_iff {q : ℝ} (hq : 0 < q) (c : ℝ) :
    mass q ^ 2 - spin q ^ 2 ≤ ergoSq q c ↔ (2 * √q * c) ^ 2 ≤ 4 * q := by
  unfold ergoSq
  rw [spin_sq hq.le, mul_pow, mul_pow, sq_sqrt hq.le]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- **At the photon's imaginary latitude the two ergosurfaces meet.** -/
theorem ergo_photon {q : ℝ} (hq : 0 < q) : ergoSq q (cosh (log q / 2)) = 0 := by
  unfold ergoSq
  rw [spin_sq hq.le, cosh_half_log hq]
  have hs : 0 < √q := sqrt_pos.mpr hq
  unfold mass
  field_simp
  rw [sq_sqrt hq.le]
  ring

/-! ## 5. Extremal -/

/-- **At `q = 1` the hole is extremal**: the horizons meet, it is cold, and it rotates at full speed. -/
theorem extremal : rPlus 1 = rMinus ∧ kappa 1 (rPlus 1) = 0 ∧ 2 * rPlus 1 * omega 1 (rPlus 1) = 1 := by
  refine ⟨by unfold rPlus rMinus; norm_num, by unfold kappa rPlus rMinus; norm_num, ?_⟩
  rw [outer_omega one_pos, wickAngle_one, Real.cos_zero]

/-! ## 6. The inner phase -/

/-- The inner horizon's phase angle `π/2 − φ`. -/
def innerPhase (q : ℝ) : ℝ := π / 2 - wickAngle q

/-- `κ₋ + iΩ₋ = e^{i · innerPhase}`. -/
theorem inner_phase {q : ℝ} (hq : 0 < q) :
    kappa q rMinus = Real.cos (innerPhase q) ∧ omega q rMinus = Real.sin (innerPhase q) := by
  have hk := inner_kappa hq
  have ho := inner_omega hq
  unfold rMinus at hk ho
  unfold innerPhase
  rw [cos_pi_div_two_sub, sin_pi_div_two_sub]
  unfold rMinus
  constructor <;> linarith

/-- **The rung is `csc²` of half the inner phase**: `q + 1 = 1/sin²(innerPhase/2)`, the record's `D = csc²(θ_D/2)`. -/
theorem rung_eq_csc_sq {q : ℝ} (hq : 0 < q) : q + 1 = 1 / Real.sin (innerPhase q / 2) ^ 2 := by
  have hc : Real.cos (innerPhase q) = (q - 1) / (q + 1) := by
    unfold innerPhase
    rw [cos_pi_div_two_sub, sin_wickAngle hq]
  have h2 : Real.cos (innerPhase q) = 1 - 2 * Real.sin (innerPhase q / 2) ^ 2 := by
    have e : innerPhase q = 2 * (innerPhase q / 2) := by ring
    conv_lhs => rw [e, cos_two_mul]
    nlinarith [sin_sq_add_cos_sq (innerPhase q / 2)]
  have hs : Real.sin (innerPhase q / 2) ^ 2 = 1 / (q + 1) := by
    have h1 : 0 < q + 1 := by linarith
    have := hc.symm.trans h2
    field_simp at this ⊢
    nlinarith
  rw [hs]
  field_simp

/-- At the photon rung `D = 4` the inner phase is `π/3`. -/
theorem innerPhase_three : innerPhase 3 = π / 3 := by
  unfold innerPhase
  rw [wickAngle_three]
  ring

/-! ## 7. The codes and the tower -/

/-- **At `q = 2` this is `HorizonFlip`'s hole**, the photon factor of the codes' zeta functions. -/
theorem codes_hole :
    mass 2 = YangMills.HorizonFlip.mass ∧ spin 2 ^ 2 = YangMills.HorizonFlip.aSq ∧
      rPlus 2 = YangMills.HorizonFlip.rPlus ∧ rMinus = YangMills.HorizonFlip.rMinus := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold mass YangMills.HorizonFlip.mass; norm_num
  · rw [spin_sq (by norm_num)]; unfold YangMills.HorizonFlip.aSq; norm_num
  · unfold rPlus YangMills.HorizonFlip.rPlus; norm_num
  · unfold rMinus YangMills.HorizonFlip.rMinus; norm_num

theorem omega_two : omega 2 (rPlus 2) = YangMills.HorizonFlip.omegaH := by
  have ⟨_, ha, hr, _⟩ := codes_hole
  have hs : spin 2 = √YangMills.HorizonFlip.aSq := by
    rw [← ha, sqrt_sq]
    unfold spin
    positivity
  unfold omega YangMills.HorizonFlip.omegaH
  rw [hs, hr, sq_sqrt (by unfold YangMills.HorizonFlip.aSq; norm_num)]

/-- The codes' rotation, `2√2/3`. -/
theorem codes_rotation : 2 * rPlus 2 * omega 2 (rPlus 2) = 2 * √2 / 3 := by
  rw [← contraction_eq_rotation (by norm_num)]
  norm_num

/-- **The tower's probe prime**: at `q = 4` the rotation is `4/5`. -/
theorem tower_rotation : 2 * rPlus 4 * omega 4 (rPlus 4) = 4 / 5 := by
  rw [← contraction_eq_rotation (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  norm_num

end ErgoHecke
