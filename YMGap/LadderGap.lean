import OAI.Geometry.IsometricImmersion.Metrics.WarpedMetric
import Mathlib

/-!
# The (2,3,n) ladder: curvature, the fold and the gap (2026-11-15)

Tom: "curious about the Bolza surfaces and the 235, 23n and n → ∞ creates a mass gap I have in the Riemann
visualizer"; "record it and then prove in lean"; "i think the rotation and the wick rotation/fold will show you".

This file is about where a spectral gap comes from on the triangle ladder. It does not use the submission's
library and it does not touch the open one-scale inequality (`YMGap/TheirTheorem.lean`). The record is
`thesis_final/09_strong_yangmills_qed_precision/OPENAI_YM_THESIS_MECHANISMS_2026-11-14.md`, §3.20.

## What is here

1. **The ladder.** `excess n = π(1/n − 1/6)` is the angle excess of the triangle with angles π/2, π/3, π/n. By
   Gauss–Bonnet it is curvature × area. It is positive for `n < 6`, zero at `n = 6`, negative for `n > 6`
   (`excess_pos_iff`, `excess_eq_zero_iff`, `excess_neg_iff`), and equals `π(6 − n)/(6n)` (`excess_eq`).
   `ladderGap n A = π(1/6 − 1/n)/(4A)` is `|K|/4` for the tiled plane with triangle area `A`. It is zero at
   `n = 6`, positive and increasing beyond, below `π/(24A)`, and tends to `π/(24A)` as `n → ∞`
   (`ladderGap_six`, `ladderGap_pos`, `ladderGap_lt`, `ladderGap_lt_cusp`, `ladderGap_tendsto`).

2. **The rotation.** A corner of order `n` is a rotation by `π/n`. On the `(q+1)`-regular tree a rotation by `θ`
   has energy `rotEnergy q θ = q + 1 − 2√q cos θ`. Every rotation has energy at least `(√q − 1)²`
   (`gap_le_rotEnergy`), the corner of order `n` tends to exactly `(√q − 1)²` as `n → ∞`
   (`rotEnergy_tendsto`), and in the variable `s = 4cos²(π/n)` of rh-lean's `HornWick` the ladder stays below
   the edge 4 and tends to it (`ladderS_le_four`, `ladderS_tendsto`), with the photon beyond the edge
   (`four_lt_photonS`).

3. **The Wick rotation.** Turning the angle to `θ = iu` replaces `cos` by `cosh` (`rotEnergy_wick`). The
   Wick-rotated energy is zero at `u = ½ log q` (`wickEnergy_photon`): that is the vacuum, the photon. So the
   gap is the difference between the unrotated and the Wick-rotated value at the fold's fixed point
   (`gap_eq_rot_sub_wick`), and the contraction factor off the photon is `2√q/(q+1) = 1/cosh(½ log q)`
   (`contraction_eq_sech`).

4. **The fold.** In the plane the same thing is `casimir s = s(1 − s)`. The fold `s ↦ 1 − s` keeps it
   (`casimir_fold`). On the fold's fixed line it is `¼ + r²` (`casimir_line`); Wick-rotated, `r = iu`, it is
   `¼ − u²` (`casimir_wick`), which is zero at `u = ½` (`casimir_vacuum`). On the real axis it is at most `¼`,
   with equality only at the fixed point `s = ½` (`quarter_sub_casimir_real`). The sphere's `K ℓ(ℓ+1)` at
   `K = −κ`, `ℓ = −s` is `κ s(1 − s)` (`sphere_wick`). `y^s` is an eigenfunction of `−y² d²/dy²` with
   eigenvalue `s(1 − s)` (`rpow_eigen`); `y^s` and `y^(1−s)` merge at `s = ½` into `√y`, the function the
   proof below completes the square against. The tree's gap tends to the plane's under scaling:
   `(√(e^h) − 1)²/h² → ¼` (`tree_gap_scaling`).

5. **The bound.** `hardy_halfline`: `¼ ∫ g²/t² ≤ ∫ g'²` for `g` of class C¹ with compact support in `(0, ∞)`.
   `mckean_halfplane`: `¼ ∫ f²/y² ≤ ∫ (f_x² + f_y²)` for `f` of class C¹ with compact support in the upper
   half-plane. `ladder_massGap`: for `n > 6` and the half-plane metric of curvature `−κ` with
   `κ · A = π(1/6 − 1/n)`, the energy is at least `ladderGap n A` times the squared norm.

## The curvature and Gauss–Bonnet

6. **The curvature by Liouville's formula.** For a conformal metric `λ(dx² + dy²)` the Gauss curvature is
   `−(1/(2λ)) Δ log λ` (`conformalCurvature`). For the half-plane factor `λ = 1/(κ y²)` it is `−κ` wherever
   `y > 0` (`halfPlane_curvature`). The energy density times the area density is `f_x² + f_y²`
   (`energy_conformal`), and `ladder_massGap'` is the bound with the squared norm written `∫ f² λ`.

7. **The curvature from the Riemann tensor.** OpenAI's `OAI.SmoothLocal.Geometry.gaussianCurvature` is defined
   from the Riemann tensor of a two-dimensional metric, built on its Christoffel symbols
   (`OAI/Geometry/IsometricImmersion/Metric.lean`, copied here unchanged with two more of their files; they
   compile at this pin). `gaussianCurvature_hyperbolic`: the warped metric `ds² + e^{2√κ s} dv²` has Gaussian
   curvature `−κ` at every point. `halfPlane_pullback`: the half-plane metric `(dx² + dy²)/(κ y²)` pulled back
   along `toHalfPlane κ (s, v) = (√κ v, e^{−√κ s})`, which is onto the upper half-plane (`toHalfPlane_surj`), is
   that warped metric.

8. **Gauss–Bonnet for the triangle.** For `0 < θ < π/6` the triangle in the half-plane bounded by the line
   `x = 0`, the unit circle and the circle of centre `(triCen θ, 0)` and radius `triRad θ` has vertices
   `(0, 1)`, `(0, triRad θ · sin θ)`, `(cos φ, sin φ)` (`tri_vertices`) and angles `π/2`, `θ`, `π/3` there
   (`tri_angles`, with `hasDerivAt_circle` for the tangents). Its area in the metric `(dx² + dy²)/y²` is
   `π − (π/2 + π/3 + θ)`: **`gaussBonnet_triangle : triArea θ = π/6 − θ`**. With `θ = π/n`, `n > 6`:
   `triArea_ladder : triArea (π/n) = −excess n`. In the metric of curvature `−κ` the area is `triArea θ / κ`
   (`triArea_metric`). The triangle exists exactly when `√3/(2 cos θ) ≤ 1`, that is `n ≥ 6`.

9. **The statement with no hypothesis left on curvature or area.** `ladder_gap_of_triangle`: for `n > 6` and
   `κ > 0`, with `A` the area of the `(2,3,n)` triangle in the metric of curvature `−κ`: `κ · A = π(1/6 − 1/n)`
   and the Dirichlet energy is at least `ladderGap n A = π(1/6 − 1/n)/(4A)` times `∫ f² λ`.

10. **The area is the two-dimensional integral.** `setIntegral_between`: Fubini on the region between two
   graphs, by the method of rh-lean's `plans_2026-11-15/one_sided_riesz/TailPrimitive.lean`.
   `triArea_eq_setIntegral`: `triArea θ` is the integral of `1/y²` over the triangle's region `triRegion θ`.

11. **The sides are geodesics.** In Mathlib's upper half-plane with its hyperbolic distance, a vertical line and a
   half-circle centred on the boundary are parametrised so that the distance is the parameter difference
   (`vertical_isGeodesic`, `circle_isGeodesic`; rh-lean's sealed
   `RH.BerryKeating.Modular.dilation_is_geodesic_translation` is the first on the imaginary axis).
   `tri_sides_geodesic`: each pair of the triangle's vertices lies on one of these lines.

## In the text, not in Lean

* That Mathlib's hyperbolic distance on the upper half-plane is the distance of the metric `(dx² + dy²)/y²`.
  Mathlib defines the distance by its formula.
* That OpenAI's `gaussianCurvature` does not depend on the coordinates; their library does not prove it. The
  curvature is computed in the warped coordinates and `halfPlane_pullback` is the change of coordinates.
* The sphere side (`n < 6`) and the sharpness of `¼`. The statement is about the tiled plane, not about a compact
  quotient such as the Klein quartic or the Bolza surface.

Mathlib itself, checked 2026-11-15: at this pin (2026-07-13) it has Riemannian metrics and manifolds, covariant
derivatives, metric compatibility and torsion; the Levi-Civita connection is in newer Mathlib; the Riemann
curvature of a covariant derivative on a manifold is an open pull request (mathlib4 #45069).
`openai-math/lean/LadderCurvature.lean` holds section 7 as first checked against their library in place
(Lean 4.34.1); it is the same proof.
-/

set_option autoImplicit false

noncomputable section

namespace LadderGap

open MeasureTheory Filter Topology

/-! ## 1. The ladder -/

/-- The angle excess of the triangle with angles `π/2`, `π/3`, `π/n`: `π/2 + π/3 + π/n − π`. By Gauss–Bonnet
this is curvature × area. -/
def excess (n : ℕ) : ℝ := Real.pi * (1 / (n : ℝ) - 1 / 6)

/-- The excess is `π(6 − n)/(6n)`; the numerator `6 − n` is the Cartan determinant of the tree `T_{2,3,n}`. -/
theorem excess_eq {n : ℕ} (hn : n ≠ 0) : excess n = Real.pi * (6 - n) / (6 * n) := by
  have h : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  unfold excess
  field_simp

/-- Sphere side: the excess is positive exactly for `n < 6`. -/
theorem excess_pos_iff {n : ℕ} (hn : 0 < n) : 0 < excess n ↔ n < 6 := by
  have h : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h6 : (0 : ℝ) < 6 * n := by positivity
  rw [excess_eq hn.ne', lt_div_iff₀ h6, zero_mul]
  constructor
  · intro H
    have : (n : ℝ) < 6 := by
      by_contra hc
      have hc' : (6 : ℝ) ≤ n := not_lt.mp hc
      linarith [mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (sub_nonpos.mpr hc')]
    exact_mod_cast this
  · intro H
    have : (n : ℝ) < 6 := by exact_mod_cast H
    exact mul_pos Real.pi_pos (by linarith)

/-- The plane: the excess vanishes exactly at `n = 6`. -/
theorem excess_eq_zero_iff {n : ℕ} (hn : 0 < n) : excess n = 0 ↔ n = 6 := by
  have h : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [excess_eq hn.ne', div_eq_zero_iff]
  constructor
  · rintro (H | H)
    · have h1 : (6 : ℝ) - n = 0 := by
        rcases mul_eq_zero.mp H with H | H
        · exact absurd H Real.pi_ne_zero
        · exact H
      have h2 : (n : ℝ) = 6 := by linarith
      exact_mod_cast h2
    · exact absurd H (mul_ne_zero (by norm_num) h)
  · rintro rfl
    left
    norm_num

/-- Hyperbolic side: the excess is negative exactly for `n > 6`. -/
theorem excess_neg_iff {n : ℕ} (hn : 0 < n) : excess n < 0 ↔ 6 < n := by
  have h : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h6 : (0 : ℝ) < 6 * n := by positivity
  rw [excess_eq hn.ne', div_lt_iff₀ h6, zero_mul]
  constructor
  · intro H
    have : (6 : ℝ) < n := by
      by_contra hc
      have hc' : (n : ℝ) ≤ 6 := not_lt.mp hc
      linarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hc')]
    exact_mod_cast this
  · intro H
    have : (6 : ℝ) < n := by exact_mod_cast H
    exact mul_neg_of_pos_of_neg Real.pi_pos (by linarith)

/-- `|K|/4` for the plane tiled by the `(2,3,n)` triangle of area `A`: `π(1/6 − 1/n)/(4A)`. -/
def ladderGap (n : ℕ) (A : ℝ) : ℝ := Real.pi * (1 / 6 - 1 / (n : ℝ)) / (4 * A)

theorem ladderGap_eq (n : ℕ) (A : ℝ) : ladderGap n A = -excess n / (4 * A) := by
  unfold ladderGap excess
  ring

/-- No gap at `n = 6`, the plane. -/
theorem ladderGap_six (A : ℝ) : ladderGap 6 A = 0 := by
  unfold ladderGap
  norm_num

/-- A gap for every `n > 6`. -/
theorem ladderGap_pos {n : ℕ} (hn : 6 < n) {A : ℝ} (hA : 0 < A) : 0 < ladderGap n A := by
  have h := (excess_neg_iff (by omega : 0 < n)).mpr hn
  rw [ladderGap_eq]
  exact div_pos (by linarith) (by positivity)

/-- The gap increases along the ladder. -/
theorem ladderGap_lt {m n : ℕ} (hm : 0 < m) (hmn : m < n) {A : ℝ} (hA : 0 < A) :
    ladderGap m A < ladderGap n A := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmn' : (m : ℝ) < n := Nat.cast_lt.mpr hmn
  have h1 : 1 / (n : ℝ) < 1 / (m : ℝ) := one_div_lt_one_div_of_lt hm' hmn'
  have h4 : (0 : ℝ) < 4 * A := by positivity
  unfold ladderGap
  rw [div_lt_div_iff_of_pos_right h4]
  exact mul_lt_mul_of_pos_left (by linarith) Real.pi_pos

/-- Every rung is below the cusp value `π/(24A)`. -/
theorem ladderGap_lt_cusp {n : ℕ} (hn : 0 < n) {A : ℝ} (hA : 0 < A) :
    ladderGap n A < Real.pi / (24 * A) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have e : ladderGap n A = Real.pi / (24 * A) - Real.pi / (4 * A * n) := by
    unfold ladderGap
    field_simp
    ring
  have hp : 0 < Real.pi / (4 * A * n) := div_pos Real.pi_pos (by positivity)
  rw [e]
  linarith

/-- **`n → ∞`.** The gap tends to its supremum `π/(24A)` at the cusp end of the ladder. -/
theorem ladderGap_tendsto (A : ℝ) :
    Tendsto (fun n : ℕ => ladderGap n A) atTop (𝓝 (Real.pi / (24 * A))) := by
  have h0 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h1 : Tendsto (fun n : ℕ => Real.pi * (1 / 6 - 1 / (n : ℝ)) / (4 * A)) atTop
      (𝓝 (Real.pi * (1 / 6 - 0) / (4 * A))) :=
    ((tendsto_const_nhds.sub h0).const_mul Real.pi).div_const (4 * A)
  have e : Real.pi * (1 / 6 - 0) / (4 * A) = Real.pi / (24 * A) := by ring
  rw [← e]
  exact h1

/-! ## 2. The rotation -/

/-- The ladder variable of rh-lean's `HornWick`: the corner of order `n` has `s = 4cos²(π/n)`. -/
def ladderS (n : ℕ) : ℝ := 4 * Real.cos (Real.pi / n) ^ 2

theorem ladderS_le_four (n : ℕ) : ladderS n ≤ 4 := by
  unfold ladderS
  nlinarith [Real.cos_sq_le_one (Real.pi / n)]

/-- As `n → ∞` the ladder reaches the edge `s = 4`. -/
theorem ladderS_tendsto : Tendsto ladderS atTop (𝓝 4) := by
  have h0 : Tendsto (fun n : ℕ => Real.pi / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat Real.pi
  have h1 : Tendsto (fun n : ℕ => Real.cos (Real.pi / n)) atTop (𝓝 (Real.cos 0)) :=
    (Real.continuous_cos.tendsto 0).comp h0
  have h2 : Tendsto (fun n : ℕ => 4 * Real.cos (Real.pi / n) ^ 2) atTop (𝓝 (4 * Real.cos 0 ^ 2)) :=
    (h1.pow 2).const_mul 4
  have e : (4 : ℝ) * Real.cos 0 ^ 2 = 4 := by rw [Real.cos_zero]; norm_num
  rw [e] at h2
  exact h2

/-- The photon's value of the same variable on the `(q+1)`-regular tree. -/
def photonS (q : ℝ) : ℝ := (q + 1) ^ 2 / q

theorem photonS_sub_four {q : ℝ} (hq : 0 < q) : photonS q - 4 = (q - 1) ^ 2 / q := by
  have h : q ≠ 0 := hq.ne'
  unfold photonS
  field_simp
  ring

/-- The photon lies beyond the edge of the ladder. -/
theorem four_lt_photonS {q : ℝ} (hq : 0 < q) (h1 : q ≠ 1) : 4 < photonS q := by
  have h := photonS_sub_four hq
  have h2 : q - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hp : 0 < (q - 1) ^ 2 / q :=
    div_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h2))) hq
  linarith

/-- The energy `q + 1 − T` of a rotation by `θ` on the `(q+1)`-regular tree, `T = 2√q cos θ`. -/
def rotEnergy (q θ : ℝ) : ℝ := q + 1 - 2 * √q * Real.cos θ

/-- The same with the angle Wick-rotated, `θ = iu`. -/
def wickEnergy (q u : ℝ) : ℝ := q + 1 - 2 * √q * Real.cosh u

theorem rotEnergy_zero {q : ℝ} (hq : 0 ≤ q) : rotEnergy q 0 = (√q - 1) ^ 2 := by
  unfold rotEnergy
  rw [Real.cos_zero]
  nlinarith [Real.sq_sqrt hq]

/-- **The gap.** Every rotation has energy at least `(√q − 1)²`. -/
theorem gap_le_rotEnergy {q : ℝ} (hq : 0 ≤ q) (θ : ℝ) : (√q - 1) ^ 2 ≤ rotEnergy q θ := by
  unfold rotEnergy
  have h1 := Real.cos_le_one θ
  have h2 := Real.sqrt_nonneg q
  nlinarith [Real.sq_sqrt hq, mul_nonneg h2 (sub_nonneg.mpr h1)]

/-- **`n → ∞`.** The corner of order `n`, a rotation by `π/n`, tends to exactly the gap. -/
theorem rotEnergy_tendsto {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun n : ℕ => rotEnergy q (Real.pi / n)) atTop (𝓝 ((√q - 1) ^ 2)) := by
  have h0 : Tendsto (fun n : ℕ => Real.pi / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat Real.pi
  have hc : Continuous fun θ : ℝ => rotEnergy q θ := by
    unfold rotEnergy
    fun_prop
  have h1 := (hc.tendsto 0).comp h0
  rw [rotEnergy_zero hq] at h1
  exact h1

/-! ## 3. The Wick rotation -/

/-- Turning the angle to `θ = iu` replaces the rotation by its Wick rotation. -/
theorem rotEnergy_wick (q u : ℝ) :
    (q : ℂ) + 1 - 2 * ((√q : ℝ) : ℂ) * Complex.cos ((u : ℂ) * Complex.I) = ((wickEnergy q u : ℝ) : ℂ) := by
  unfold wickEnergy
  rw [Complex.cos_mul_I]
  push_cast
  ring

/-- **The vacuum.** The Wick-rotated energy vanishes at `u = ½ log q`: the photon. -/
theorem wickEnergy_photon {q : ℝ} (hq : 0 < q) : wickEnergy q (Real.log q / 2) = 0 := by
  have hs : 0 < √q := Real.sqrt_pos.mpr hq
  have hl : Real.log q / 2 = Real.log (√q) := by rw [Real.log_sqrt hq.le]
  have h2 : √q * √q = q := Real.mul_self_sqrt hq.le
  have h3 : √q * (√q)⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  have h4 : 2 * √q * ((√q + (√q)⁻¹) / 2) = √q * √q + √q * (√q)⁻¹ := by ring
  unfold wickEnergy
  rw [hl, Real.cosh_log hs, h4, h2, h3]
  ring

/-- The gap is the unrotated value minus the Wick-rotated value, both at the fold's fixed point. -/
theorem gap_eq_rot_sub_wick {q : ℝ} (hq : 0 < q) :
    (√q - 1) ^ 2 = rotEnergy q 0 - wickEnergy q (Real.log q / 2) := by
  rw [rotEnergy_zero hq.le, wickEnergy_photon hq, sub_zero]

/-- The band edge over the photon. Off the photon the walk operator `T/(q+1)` contracts by
`2√q/(q+1)`, and that factor is `1/cosh` of the Wick distance `½ log q` to the vacuum. A contraction
`ContractsAt V ℓ w` (`YMGap/BlockContraction.lean`) with this `w` would give the mass gap
`log cosh(½ log q)/ℓ`. -/
theorem contraction_eq_sech {q : ℝ} (hq : 0 < q) :
    2 * √q / (q + 1) = 1 / Real.cosh (Real.log q / 2) := by
  have h := wickEnergy_photon hq
  unfold wickEnergy at h
  have hc : 0 < Real.cosh (Real.log q / 2) := Real.cosh_pos _
  have hq1 : 0 < q + 1 := by linarith
  rw [div_eq_div_iff hq1.ne' hc.ne']
  linarith

/-! ## 4. The fold -/

/-- The Casimir of the plane. -/
def casimir (s : ℂ) : ℂ := s * (1 - s)

/-- The fold `s ↦ 1 − s` keeps the Casimir. -/
theorem casimir_fold (s : ℂ) : casimir (1 - s) = casimir s := by
  unfold casimir
  ring

/-- On the fold's fixed line `s = ½ + ir` the Casimir is `¼ + r²`. -/
theorem casimir_line (r : ℝ) : casimir (1 / 2 + r * Complex.I) = ((1 / 4 + r ^ 2 : ℝ) : ℂ) := by
  unfold casimir
  push_cast
  linear_combination (-(r : ℂ) ^ 2) * Complex.I_sq

/-- Wick-rotated, `r = iu`, the Casimir is `¼ − u²`. -/
theorem casimir_wick (u : ℝ) :
    casimir (1 / 2 + (u * Complex.I) * Complex.I) = ((1 / 4 - u ^ 2 : ℝ) : ℂ) := by
  unfold casimir
  push_cast
  linear_combination (-(u : ℂ) ^ 2 * (Complex.I ^ 2 - 1)) * Complex.I_sq

/-- The vacuum is at Wick distance `½` from the fold's fixed point. -/
theorem casimir_vacuum : casimir (1 / 2 + (((1 / 2 : ℝ) : ℂ) * Complex.I) * Complex.I) = 0 := by
  rw [casimir_wick]
  norm_num

/-- On the line the Casimir is at least `¼`. -/
theorem quarter_le_casimir_line (r : ℝ) : (1 / 4 : ℝ) ≤ 1 / 4 + r ^ 2 := by
  nlinarith [sq_nonneg r]

/-- On the real axis the Casimir is at most `¼`, with equality only at the fixed point `s = ½`. -/
theorem quarter_sub_casimir_real (s : ℝ) : 1 / 4 - s * (1 - s) = (s - 1 / 2) ^ 2 := by
  ring

/-- The sphere's `K ℓ(ℓ+1)` at `K = −κ`, `ℓ = −s` is `κ s(1 − s)`. -/
theorem sphere_wick (κ s : ℂ) : (-κ) * ((-s) * ((-s) + 1)) = κ * casimir s := by
  unfold casimir
  ring

/-- `y^s` is an eigenfunction of `−y² d²/dy²` with eigenvalue `s(1 − s)`. -/
theorem rpow_eigen (s y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => t ^ s) (s * y ^ (s - 1)) y ∧
    HasDerivAt (fun t : ℝ => s * t ^ (s - 1)) (s * ((s - 1) * y ^ (s - 1 - 1))) y ∧
    -(y ^ (2 : ℝ)) * (s * ((s - 1) * y ^ (s - 1 - 1))) = s * (1 - s) * y ^ s := by
  refine ⟨Real.hasDerivAt_rpow_const (Or.inl hy.ne'),
    (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).const_mul s, ?_⟩
  have h : y ^ (2 : ℝ) * y ^ (s - 1 - 1) = y ^ s := by
    rw [← Real.rpow_add hy]
    congr 1
    ring
  linear_combination (-(s * (s - 1))) * h

/-- The tree's gap, scaled, tends to the plane's: `(√(e^h) − 1)²/h² → ¼`. -/
theorem tree_gap_scaling :
    Tendsto (fun h : ℝ => (√(Real.exp h) - 1) ^ 2 / h ^ 2) (𝓝[≠] 0) (𝓝 (1 / 4)) := by
  have d : HasDerivAt (fun h : ℝ => Real.exp (h / 2)) (1 / 2) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).div_const 2).exp
    simpa using h1
  have t := (hasDerivAt_iff_tendsto_slope_zero.mp d).pow 2
  have e : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
  rw [e] at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h _
  simp only [zero_add, zero_div, Real.exp_zero, smul_eq_mul]
  rw [Real.exp_half]
  ring

/-! ## 5. The bound -/

/-- A continuous function that vanishes near every `t ≤ 0` stays continuous after division by `t^k`. -/
theorem continuous_div_pow {h : ℝ → ℝ} (hh : Continuous h)
    (hz : ∀ t ≤ 0, ∀ᶠ z in 𝓝 t, h z = 0) (k : ℕ) : Continuous fun t => h t / t ^ k := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases le_or_gt t 0 with ht | ht
  · have e : (fun z => h z / z ^ k) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [hz t ht] with z hz'
      rw [hz', zero_div]
    exact continuousAt_const.congr e.symm
  · exact hh.continuousAt.div (continuous_pow k).continuousAt (pow_ne_zero k ht.ne')

/-- **Hardy's inequality on the half-line.** For `g` of class C¹ with compact support in `(0, ∞)`:
`¼ ∫ g²/t² ≤ ∫ g'²`. The proof completes the square against `√t`, the function where `t^s` and `t^(1−s)`
merge: `g'² − ¼ g²/t² = (g' − g/(2t))² + ½ (g²/t)'`, and the last term integrates to zero. -/
theorem hardy_halfline (g g' : ℝ → ℝ) (hd : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g')
    (hc : HasCompactSupport g) (h0 : tsupport g ⊆ Set.Ioi 0) :
    (1 / 4) * ∫ t, g t ^ 2 / t ^ 2 ≤ ∫ t, g' t ^ 2 := by
  have hg : Continuous g := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hg'eq : g' = deriv g := funext fun t => (hd t).deriv.symm
  have hc' : HasCompactSupport g' := hg'eq ▸ hc.deriv
  have hz : ∀ t ≤ 0, ∀ᶠ z in 𝓝 t, g z = 0 := by
    intro t ht
    have hnot : t ∉ tsupport g := fun h => absurd (h0 h) (not_lt.mpr ht)
    exact (notMem_tsupport_iff_eventuallyEq.mp hnot).mono fun z hz => hz
  have hz0 : ∀ t ≤ 0, g t = 0 := fun t ht => (hz t ht).self_of_nhds
  -- `u = g²/t` and its derivative
  have hud : ∀ t, HasDerivAt (fun t => g t ^ 2 / t) (2 * g t * g' t / t - g t ^ 2 / t ^ 2) t := by
    intro t
    rcases le_or_gt t 0 with ht | ht
    · have e : (fun t => g t ^ 2 / t) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [hz t ht] with z hz'
        rw [hz']
        simp
      have h1 : HasDerivAt (fun t => g t ^ 2 / t) 0 t :=
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq e
      have h2 : 2 * g t * g' t / t - g t ^ 2 / t ^ 2 = 0 := by simp [hz0 t ht]
      rw [h2]
      exact h1
    · have ht' : t ≠ 0 := ht.ne'
      have h := ((hd t).pow 2).div (hasDerivAt_id t) ht'
      have e : 2 * g t * g' t / t - g t ^ 2 / t ^ 2 = (2 * g t * g' t * t - g t ^ 2 * 1) / t ^ 2 := by
        field_simp
      rw [e]
      exact h.congr_deriv (by simp)
  have huc : Continuous fun t => g t ^ 2 / t :=
    continuous_iff_continuousAt.2 fun t => (hud t).continuousAt
  have hucs : HasCompactSupport fun t => g t ^ 2 / t :=
    hc.mono fun t ht h => ht (by simp [h])
  have hu'c : Continuous fun t => 2 * g t * g' t / t - g t ^ 2 / t ^ 2 := by
    have a := continuous_div_pow (h := fun t => 2 * g t * g' t) (by fun_prop)
      (fun t ht => by filter_upwards [hz t ht] with z hz'; simp [hz']) 1
    have b := continuous_div_pow (h := fun t => g t ^ 2) (by fun_prop)
      (fun t ht => by filter_upwards [hz t ht] with z hz'; simp [hz']) 2
    have a' : Continuous fun t => 2 * g t * g' t / t := by simpa using a
    exact a'.sub b
  have hu'cs : HasCompactSupport fun t => 2 * g t * g' t / t - g t ^ 2 / t ^ 2 :=
    hc.mono fun t ht h => ht (by simp [h])
  have hint0 : ∫ t, (2 * g t * g' t / t - g t ^ 2 / t ^ 2) = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable hud (hu'c.integrable_of_hasCompactSupport hu'cs)
      (huc.integrable_of_hasCompactSupport hucs)
  have hF : Integrable fun t => g t ^ 2 / t ^ 2 :=
    (continuous_div_pow (h := fun t => g t ^ 2) (by fun_prop)
      (fun t ht => by filter_upwards [hz t ht] with z hz'; simp [hz']) 2).integrable_of_hasCompactSupport
      (hc.mono fun t ht h => ht (by simp [h]))
  have hG : Integrable fun t => g' t ^ 2 :=
    (hg'.pow 2).integrable_of_hasCompactSupport (hc'.mono fun t ht h => ht (by simp [h]))
  have hU : Integrable fun t => 2 * g t * g' t / t - g t ^ 2 / t ^ 2 :=
    hu'c.integrable_of_hasCompactSupport hu'cs
  have hpt : ∀ t, (1 / 4) * (g t ^ 2 / t ^ 2) + (1 / 2) * (2 * g t * g' t / t - g t ^ 2 / t ^ 2)
      ≤ g' t ^ 2 := by
    intro t
    rcases eq_or_ne t 0 with rfl | ht
    · have h := hz0 0 le_rfl
      rw [h]
      simp
      positivity
    · have key : g' t ^ 2 - ((1 / 4) * (g t ^ 2 / t ^ 2)
          + (1 / 2) * (2 * g t * g' t / t - g t ^ 2 / t ^ 2)) = (g' t - g t / (2 * t)) ^ 2 := by
        field_simp
        ring
      linarith [sq_nonneg (g' t - g t / (2 * t))]
  calc (1 / 4) * ∫ t, g t ^ 2 / t ^ 2
      = ∫ t, ((1 / 4) * (g t ^ 2 / t ^ 2)
          + (1 / 2) * (2 * g t * g' t / t - g t ^ 2 / t ^ 2)) := by
        rw [integral_add (hF.const_mul _) (hU.const_mul _), integral_const_mul, integral_const_mul,
          hint0]
        ring
    _ ≤ ∫ t, g' t ^ 2 := integral_mono ((hF.const_mul _).add (hU.const_mul _)) hG hpt

/-- **McKean's bound on the upper half-plane.** For `f` of class C¹ with compact support in `{y > 0}`:
`¼ ∫ f²/y² ≤ ∫ (f_x² + f_y²)`. In the metric `(dx² + dy²)/y²` of curvature `−1` the left integral is the
squared norm and the right one the Dirichlet energy, so `−Δ ≥ ¼`. -/
theorem mckean_halfplane (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (h0 : tsupport f ⊆ {p | 0 < p.2}) :
    (1 / 4) * ∫ p : ℝ × ℝ, f p ^ 2 / p.2 ^ 2 ≤
      ∫ p : ℝ × ℝ, (fderiv ℝ f p (1, 0)) ^ 2 + (fderiv ℝ f p (0, 1)) ^ 2 := by
  have hfc : Continuous f := hf.continuous
  have hfd : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hdiff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hFc : Continuous fun p : ℝ × ℝ => f p ^ 2 / p.2 ^ 2 := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p ∈ tsupport f
    · have hp2 : 0 < p.2 := h0 hp
      exact (hfc.continuousAt.pow 2).div ((continuous_snd.pow 2).continuousAt)
        (pow_ne_zero 2 hp2.ne')
    · have e : (fun p : ℝ × ℝ => f p ^ 2 / p.2 ^ 2) =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp] with z hz
        have hz' : f z = 0 := hz
        rw [hz']
        simp
      exact continuousAt_const.congr e.symm
  have hFs : HasCompactSupport fun p : ℝ × ℝ => f p ^ 2 / p.2 ^ 2 :=
    hc.mono fun p hp h => hp (by simp [h])
  have hGc : Continuous fun p : ℝ × ℝ => (fderiv ℝ f p (0, 1)) ^ 2 :=
    (hfd.clm_apply continuous_const).pow 2
  have hGs : HasCompactSupport fun p : ℝ × ℝ => (fderiv ℝ f p (0, 1)) ^ 2 :=
    (hc.fderiv (𝕜 := ℝ)).mono fun p hp h => hp (by simp [h])
  have hEc : Continuous fun p : ℝ × ℝ => (fderiv ℝ f p (1, 0)) ^ 2 + (fderiv ℝ f p (0, 1)) ^ 2 :=
    ((hfd.clm_apply continuous_const).pow 2).add hGc
  have hEs : HasCompactSupport
      fun p : ℝ × ℝ => (fderiv ℝ f p (1, 0)) ^ 2 + (fderiv ℝ f p (0, 1)) ^ 2 :=
    (hc.fderiv (𝕜 := ℝ)).mono fun p hp h => hp (by simp [h])
  have hFi : Integrable fun p : ℝ × ℝ => f p ^ 2 / p.2 ^ 2 := hFc.integrable_of_hasCompactSupport hFs
  have hGi : Integrable fun p : ℝ × ℝ => (fderiv ℝ f p (0, 1)) ^ 2 :=
    hGc.integrable_of_hasCompactSupport hGs
  have hEi : Integrable fun p : ℝ × ℝ => (fderiv ℝ f p (1, 0)) ^ 2 + (fderiv ℝ f p (0, 1)) ^ 2 :=
    hEc.integrable_of_hasCompactSupport hEs
  -- the half-line inequality on every vertical line
  have hslice : ∀ x : ℝ,
      (1 / 4) * ∫ t, f (x, t) ^ 2 / t ^ 2 ≤ ∫ t, (fderiv ℝ f (x, t) (0, 1)) ^ 2 := by
    intro x
    refine hardy_halfline (fun t => f (x, t)) (fun t => fderiv ℝ f (x, t) (0, 1)) ?_ ?_ ?_ ?_
    · intro t
      have h1 : HasDerivAt (fun t : ℝ => (x, t)) ((0 : ℝ), (1 : ℝ)) t :=
        (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
      exact (hdiff (x, t)).hasFDerivAt.comp_hasDerivAt t h1
    · exact (hfd.comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const
    · refine HasCompactSupport.of_support_subset_isCompact (hc.isCompact.image continuous_snd) ?_
      intro t ht
      exact ⟨(x, t), subset_tsupport f ht, rfl⟩
    · intro t ht
      have h : (x, t) ∈ tsupport f :=
        tsupport_comp_subset_preimage f (f := fun y : ℝ => (x, y)) (by fun_prop) ht
      exact h0 h
  have e1 : ∫ p : ℝ × ℝ, f p ^ 2 / p.2 ^ 2 = ∫ x, ∫ t, f (x, t) ^ 2 / t ^ 2 :=
    integral_prod _ hFi
  have e2 : ∫ p : ℝ × ℝ, (fderiv ℝ f p (0, 1)) ^ 2 = ∫ x, ∫ t, (fderiv ℝ f (x, t) (0, 1)) ^ 2 :=
    integral_prod _ hGi
  calc (1 / 4) * ∫ p : ℝ × ℝ, f p ^ 2 / p.2 ^ 2
      = ∫ x, (1 / 4) * ∫ t, f (x, t) ^ 2 / t ^ 2 := by rw [e1, integral_const_mul]
    _ ≤ ∫ x, ∫ t, (fderiv ℝ f (x, t) (0, 1)) ^ 2 :=
        integral_mono (hFi.integral_prod_left.const_mul _) hGi.integral_prod_left hslice
    _ = ∫ p : ℝ × ℝ, (fderiv ℝ f p (0, 1)) ^ 2 := e2.symm
    _ ≤ ∫ p : ℝ × ℝ, (fderiv ℝ f p (1, 0)) ^ 2 + (fderiv ℝ f p (0, 1)) ^ 2 :=
        integral_mono hGi hEi fun p => le_add_of_nonneg_left (sq_nonneg _)

/-- **The gap on the ladder.** For `n > 6`, a triangle of area `A`, and the half-plane metric
`(dx² + dy²)/(κ y²)` of curvature `−κ` with `κ · A = π(1/6 − 1/n)` (Gauss–Bonnet for the triangle), the
Dirichlet energy is at least `ladderGap n A` times the squared norm `∫ f² dx dy/(κ y²)`. -/
theorem ladder_massGap {n : ℕ} (hn : 6 < n) {A κ : ℝ} (hA : 0 < A) (hκ : κ * A = -excess n)
    (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (h0 : tsupport f ⊆ {p | 0 < p.2}) :
    ladderGap n A * ∫ p : ℝ × ℝ, f p ^ 2 / (κ * p.2 ^ 2) ≤
      ∫ p : ℝ × ℝ, (fderiv ℝ f p (1, 0)) ^ 2 + (fderiv ℝ f p (0, 1)) ^ 2 := by
  have hex : excess n < 0 := (excess_neg_iff (by omega)).mpr hn
  have hκpos : 0 < κ := by
    by_contra h
    have h' : κ ≤ 0 := not_lt.mp h
    nlinarith [hκ, hex, h', hA]
  have hκne : κ ≠ 0 := hκpos.ne'
  have hAne : A ≠ 0 := hA.ne'
  have hgap : ladderGap n A = κ / 4 := by
    rw [ladderGap_eq, ← hκ]
    field_simp
  have hint : ∫ p : ℝ × ℝ, f p ^ 2 / (κ * p.2 ^ 2) = κ⁻¹ * ∫ p : ℝ × ℝ, f p ^ 2 / p.2 ^ 2 := by
    rw [← integral_const_mul]
    congr 1 with p
    ring
  have hm := mckean_halfplane f hf hc h0
  calc ladderGap n A * ∫ p : ℝ × ℝ, f p ^ 2 / (κ * p.2 ^ 2)
      = (1 / 4) * ∫ p : ℝ × ℝ, f p ^ 2 / p.2 ^ 2 := by
        rw [hgap, hint]
        field_simp
    _ ≤ _ := hm

/-! ## 6. The curvature of the half-plane metric -/

/-- The conformal factor of the half-plane metric `(dx² + dy²)/(κ y²)`. -/
def halfPlaneFactor (κ : ℝ) (p : ℝ × ℝ) : ℝ := 1 / (κ * p.2 ^ 2)

/-- The Gauss curvature of the conformal metric `λ(dx² + dy²)`, by Liouville's formula
`K = −(1/(2λ)) (∂ₓ² + ∂ᵧ²) log λ`. -/
def conformalCurvature (lam : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(1 / (2 * lam p)) *
    (deriv (fun t => deriv (fun s => Real.log (lam (s, p.2))) t) p.1
      + deriv (fun t => deriv (fun s => Real.log (lam (p.1, s))) t) p.2)

theorem log_halfPlaneFactor {κ : ℝ} (hκ : 0 < κ) (x : ℝ) {s : ℝ} (hs : s ≠ 0) :
    Real.log (halfPlaneFactor κ (x, s)) = -(Real.log κ + 2 * Real.log s) := by
  unfold halfPlaneFactor
  rw [one_div, Real.log_inv, Real.log_mul hκ.ne' (pow_ne_zero 2 hs), Real.log_pow]
  norm_num

theorem hasDerivAt_log_halfPlaneFactor {κ : ℝ} (hκ : 0 < κ) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => Real.log (halfPlaneFactor κ (x, s))) (-(2 * t⁻¹)) t := by
  have h1 : HasDerivAt (fun s => -(Real.log κ + 2 * Real.log s)) (-(2 * t⁻¹)) t :=
    (((Real.hasDerivAt_log ht.ne').const_mul 2).const_add (Real.log κ)).neg
  have e : (fun s => Real.log (halfPlaneFactor κ (x, s)))
      =ᶠ[𝓝 t] fun s => -(Real.log κ + 2 * Real.log s) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact log_halfPlaneFactor hκ x hs.ne'
  exact h1.congr_of_eventuallyEq e

/-- **The half-plane metric `(dx² + dy²)/(κ y²)` has curvature `−κ`.** -/
theorem halfPlane_curvature {κ : ℝ} (hκ : 0 < κ) (p : ℝ × ℝ) (hp : 0 < p.2) :
    conformalCurvature (halfPlaneFactor κ) p = -κ := by
  have hy : p.2 ≠ 0 := hp.ne'
  -- the factor does not depend on `x`
  have hx : deriv (fun t => deriv (fun s => Real.log (halfPlaneFactor κ (s, p.2))) t) p.1 = 0 := by
    have h : (fun t : ℝ => deriv (fun s : ℝ => Real.log (halfPlaneFactor κ (s, p.2))) t)
        = fun _ => (0 : ℝ) := by
      funext t
      simp [halfPlaneFactor]
    rw [h]
    simp
  -- in `y`: the first derivative is `−2/t`, the second `2/y²`
  have hyy : deriv (fun t => deriv (fun s => Real.log (halfPlaneFactor κ (p.1, s))) t) p.2
      = 2 * (p.2 ^ 2)⁻¹ := by
    have e : (fun t => deriv (fun s => Real.log (halfPlaneFactor κ (p.1, s))) t)
        =ᶠ[𝓝 p.2] fun t => -(2 * t⁻¹) := by
      filter_upwards [lt_mem_nhds hp] with t ht
      exact (hasDerivAt_log_halfPlaneFactor hκ p.1 ht).deriv
    rw [e.deriv_eq]
    have h2 : HasDerivAt (fun t : ℝ => -(2 * t⁻¹)) (-(2 * -(p.2 ^ 2)⁻¹)) p.2 :=
      ((hasDerivAt_inv hy).const_mul 2).neg
    rw [h2.deriv]
    ring
  unfold conformalCurvature
  rw [hx, hyy]
  unfold halfPlaneFactor
  field_simp
  ring

/-- Conformal invariance of the energy in two dimensions: the squared gradient in the metric
`λ(dx² + dy²)` is `λ⁻¹(f_x² + f_y²)` and the area density is `λ`; their product is `f_x² + f_y²`. -/
theorem energy_conformal {lam : ℝ} (h : lam ≠ 0) (fx fy : ℝ) :
    lam⁻¹ * (fx ^ 2 + fy ^ 2) * lam = fx ^ 2 + fy ^ 2 := by
  field_simp

/-- **The gap on the ladder, in the metric's own terms.** For `n > 6`, a triangle of area `A` and the
conformal factor `λ = halfPlaneFactor κ` with `κ · A = π(1/6 − 1/n)`: the metric has curvature `−κ`
(`halfPlane_curvature`) and the Dirichlet energy is at least `ladderGap n A` times `∫ f² λ`. -/
theorem ladder_massGap' {n : ℕ} (hn : 6 < n) {A κ : ℝ} (hA : 0 < A) (hκ : κ * A = -excess n)
    (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (h0 : tsupport f ⊆ {p | 0 < p.2}) :
    ladderGap n A * ∫ p : ℝ × ℝ, f p ^ 2 * halfPlaneFactor κ p ≤
      ∫ p : ℝ × ℝ, (fderiv ℝ f p (1, 0)) ^ 2 + (fderiv ℝ f p (0, 1)) ^ 2 := by
  have e : (fun p : ℝ × ℝ => f p ^ 2 * halfPlaneFactor κ p) = fun p => f p ^ 2 / (κ * p.2 ^ 2) := by
    funext p
    unfold halfPlaneFactor
    ring
  rw [e]
  exact ladder_massGap hn hA hκ f hf hc h0

/-! ## 7. The curvature from the Riemann tensor -/

section RiemannCurvature

open OAI OAI.SmoothLocal.Geometry
open scoped ContDiff Matrix

/-- The warping function of the hyperbolic plane of curvature `−κ`: `f(s, v) = e^{√κ s}`. -/
def hyperbolicWarp (κ : ℝ) (p : Coord) : ℝ := Real.exp (√κ * p 0)

theorem hyperbolicWarp_pos (κ : ℝ) (p : Coord) : 0 < hyperbolicWarp κ p := Real.exp_pos _

theorem hasFDerivAt_hyperbolicWarp (κ : ℝ) (p : Coord) :
    HasFDerivAt (hyperbolicWarp κ)
      (Real.exp (√κ * p 0) • (√κ • (ContinuousLinearMap.proj 0 : Coord →L[ℝ] ℝ))) p := by
  have h1 : HasFDerivAt (fun q : Coord => q 0) (ContinuousLinearMap.proj 0 : Coord →L[ℝ] ℝ) p :=
    hasFDerivAt_apply 0 p
  exact (h1.const_mul (√κ)).exp

theorem coordPartial_hyperbolicWarp (κ : ℝ) (p : Coord) :
    coordPartial 0 (hyperbolicWarp κ) p = √κ * hyperbolicWarp κ p := by
  unfold coordPartial
  rw [(hasFDerivAt_hyperbolicWarp κ p).fderiv]
  simp [hyperbolicWarp, mul_comm]

theorem coordPartial_coordPartial_hyperbolicWarp {κ : ℝ} (hκ : 0 ≤ κ) (p : Coord) :
    coordPartial 0 (coordPartial 0 (hyperbolicWarp κ)) p = κ * hyperbolicWarp κ p := by
  have h : coordPartial 0 (hyperbolicWarp κ) = fun q => √κ * hyperbolicWarp κ q :=
    funext (coordPartial_hyperbolicWarp κ)
  rw [h]
  have h2 := (hasFDerivAt_hyperbolicWarp κ p).const_mul (√κ)
  unfold coordPartial
  rw [h2.fderiv]
  simp only [hyperbolicWarp, smul_apply, ContinuousLinearMap.proj_apply,
    Pi.single_eq_same, smul_eq_mul, mul_one]
  linear_combination (Real.exp (√κ * p 0)) * Real.mul_self_sqrt hκ

/-- **The warped metric `ds² + e^{2√κ s} dv²` has Gaussian curvature `−κ`**, with the curvature defined from
the Riemann tensor (OpenAI's `OAI.SmoothLocal.Geometry.gaussianCurvature`, copied unchanged). -/
theorem gaussianCurvature_hyperbolic {κ : ℝ} (hκ : 0 < κ) (p : Coord) :
    gaussianCurvature (warpedMetric (hyperbolicWarp κ)) p = -κ := by
  have hne : ∀ q ∈ (Set.univ : Set Coord), hyperbolicWarp κ q ≠ 0 :=
    fun q _ => (hyperbolicWarp_pos κ q).ne'
  have hsm : ContDiff ℝ ∞ (hyperbolicWarp κ) := by
    unfold hyperbolicWarp
    fun_prop
  rw [gaussianCurvature_warpedMetric hsm.contDiffOn isOpen_univ hne (Set.mem_univ p),
    coordPartial_coordPartial_hyperbolicWarp hκ.le]
  have h0 := (hyperbolicWarp_pos κ p).ne'
  field_simp

/-- The change of coordinates to the upper half-plane: `(s, v) ↦ (x, y) = (√κ v, e^{−√κ s})`. -/
def toHalfPlane (κ : ℝ) (p : Coord) : ℝ × ℝ := (√κ * p 1, Real.exp (-(√κ * p 0)))

theorem toHalfPlane_snd_pos (κ : ℝ) (p : Coord) : 0 < (toHalfPlane κ p).2 := Real.exp_pos _

/-- Every point of the upper half-plane is reached. -/
theorem toHalfPlane_surj {κ : ℝ} (hκ : 0 < κ) (x y : ℝ) (hy : 0 < y) :
    ∃ p : Coord, toHalfPlane κ p = (x, y) := by
  have hs : √κ ≠ 0 := (Real.sqrt_pos.mpr hκ).ne'
  refine ⟨![-(Real.log y / √κ), x / √κ], ?_⟩
  unfold toHalfPlane
  refine Prod.ext ?_ ?_
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp
  · simp only [Matrix.cons_val_zero]
    rw [show -(√κ * -(Real.log y / √κ)) = Real.log y by field_simp, Real.exp_log hy]

theorem hasFDerivAt_toHalfPlane (κ : ℝ) (p : Coord) :
    HasFDerivAt (toHalfPlane κ)
      ((√κ • (ContinuousLinearMap.proj 1 : Coord →L[ℝ] ℝ)).prod
        (Real.exp (-(√κ * p 0)) • (-(√κ • (ContinuousLinearMap.proj 0 : Coord →L[ℝ] ℝ))))) p := by
  have h0 : HasFDerivAt (fun q : Coord => q 0) (ContinuousLinearMap.proj 0 : Coord →L[ℝ] ℝ) p :=
    hasFDerivAt_apply 0 p
  have h1 : HasFDerivAt (fun q : Coord => q 1) (ContinuousLinearMap.proj 1 : Coord →L[ℝ] ℝ) p :=
    hasFDerivAt_apply 1 p
  exact (h1.const_mul (√κ)).prodMk ((h0.const_mul (√κ)).neg.exp)

/-- **The half-plane metric in the warped coordinates.** The metric `(dx² + dy²)/(κ y²)`, with conformal
factor `halfPlaneFactor κ`, pulled back along `toHalfPlane κ` is the warped metric `ds² + e^{2√κ s} dv²`. -/
theorem halfPlane_pullback {κ : ℝ} (hκ : 0 < κ) (p v w : Coord) :
    halfPlaneFactor κ (toHalfPlane κ p) *
        ((fderiv ℝ (toHalfPlane κ) p v).1 * (fderiv ℝ (toHalfPlane κ) p w).1
          + (fderiv ℝ (toHalfPlane κ) p v).2 * (fderiv ℝ (toHalfPlane κ) p w).2)
      = v ⬝ᵥ (warpedMetric (hyperbolicWarp κ) p *ᵥ w) := by
  have hκne : κ ≠ 0 := hκ.ne'
  have hEpos : Real.exp (-(√κ * p 0)) ≠ 0 := (Real.exp_pos _).ne'
  rw [(hasFDerivAt_toHalfPlane κ p).fderiv]
  simp only [halfPlaneFactor, toHalfPlane, hyperbolicWarp, ContinuousLinearMap.prod_apply,
    smul_apply, neg_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, dotProduct, Matrix.mulVec, Fin.sum_univ_two, warpedMetric_00, warpedMetric_01,
    warpedMetric_10, warpedMetric_11]
  have hinv : Real.exp (√κ * p 0) = (Real.exp (-(√κ * p 0)))⁻¹ := by
    rw [Real.exp_neg, inv_inv]
  rw [hinv]
  field_simp
  rw [Real.sq_sqrt hκ.le]
  ring

end RiemannCurvature

/-! ## 8. Gauss–Bonnet for the (2,3,n) triangle -/

/-- `∫_a^b dy/y² = 1/a − 1/b` for positive `a`, `b`. -/
theorem integral_inv_sq_interval {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ y in a..b, 1 / y ^ 2 = 1 / a - 1 / b := by
  have hpos : ∀ y ∈ Set.uIcc a b, y ≠ 0 := by
    intro y hy
    have h0 : 0 < a ⊓ b := lt_inf_iff.mpr ⟨ha, hb⟩
    exact (lt_of_lt_of_le h0 hy.1).ne'
  have hderiv : ∀ y ∈ Set.uIcc a b, HasDerivAt (fun y : ℝ => -y⁻¹) (1 / y ^ 2) y := by
    intro y hy
    have h := (hasDerivAt_inv (hpos y hy)).neg
    have e : 1 / y ^ 2 = -(-(y ^ 2)⁻¹) := by rw [neg_neg, one_div]
    rw [e]
    exact h
  have hint : IntervalIntegrable (fun y : ℝ => 1 / y ^ 2) volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro y hy
    exact (continuousAt_const.div (continuousAt_id.pow 2)
      (pow_ne_zero 2 (hpos y hy))).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- The area, in the metric `(dx² + dy²)/y²`, of the region over `[0, x₁]` between the unit circle and the
circle of centre `(c, 0)` and radius `r`. -/
theorem area_between_arcs {r c x₁ : ℝ} (hr : 0 < r) (hx₁ : 0 ≤ x₁) (h1 : x₁ < 1) (hlo : -r < -c)
    (hhi : x₁ - c < r) :
    ∫ x in (0 : ℝ)..x₁, ∫ y in √(1 - x ^ 2)..√(r ^ 2 - (x - c) ^ 2), 1 / y ^ 2
      = (Real.arcsin x₁ - Real.arcsin ((x₁ - c) / r))
        - (Real.arcsin 0 - Real.arcsin ((0 - c) / r)) := by
  have hmem : ∀ x ∈ Set.uIcc (0 : ℝ) x₁, 0 ≤ x ∧ x ≤ x₁ := by
    intro x hx
    rw [Set.uIcc_of_le hx₁] at hx
    exact hx
  have hA : ∀ x ∈ Set.uIcc (0 : ℝ) x₁, 0 < 1 - x ^ 2 := by
    intro x hx
    obtain ⟨h0, hx1⟩ := hmem x hx
    nlinarith
  have hB : ∀ x ∈ Set.uIcc (0 : ℝ) x₁, 0 < r ^ 2 - (x - c) ^ 2 := by
    intro x hx
    obtain ⟨h0, hx1⟩ := hmem x hx
    have e : r ^ 2 - (x - c) ^ 2 = (r - (x - c)) * (r + (x - c)) := by ring
    rw [e]
    exact mul_pos (by linarith) (by linarith)
  have hinner : Set.EqOn (fun x => ∫ y in √(1 - x ^ 2)..√(r ^ 2 - (x - c) ^ 2), 1 / y ^ 2)
      (fun x => 1 / √(1 - x ^ 2) - 1 / √(r ^ 2 - (x - c) ^ 2)) (Set.uIcc 0 x₁) := by
    intro x hx
    exact integral_inv_sq_interval (Real.sqrt_pos.mpr (hA x hx)) (Real.sqrt_pos.mpr (hB x hx))
  rw [intervalIntegral.integral_congr hinner]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) x₁,
      HasDerivAt (fun x => Real.arcsin x - Real.arcsin ((x - c) / r))
        (1 / √(1 - x ^ 2) - 1 / √(r ^ 2 - (x - c) ^ 2)) x := by
    intro x hx
    obtain ⟨h0, hx1⟩ := hmem x hx
    have ha1 : x ≠ -1 := by linarith
    have ha2 : x ≠ 1 := by linarith
    have hu1 : (x - c) / r ≠ -1 := by
      intro h
      rw [div_eq_iff hr.ne'] at h
      linarith
    have hu2 : (x - c) / r ≠ 1 := by
      intro h
      rw [div_eq_iff hr.ne'] at h
      linarith
    have hu : HasDerivAt (fun x : ℝ => (x - c) / r) (1 / r) x :=
      ((hasDerivAt_id x).sub_const c).div_const r
    have h2 := (Real.hasDerivAt_arcsin hu1 hu2).comp x hu
    have e1 : r ^ 2 - (x - c) ^ 2 = r ^ 2 * (1 - ((x - c) / r) ^ 2) := by
      have hr0 := hr.ne'
      field_simp
    have h3 : 0 < 1 - ((x - c) / r) ^ 2 := by
      have h4 := hB x hx
      rw [e1] at h4
      exact (mul_pos_iff_of_pos_left (pow_pos hr 2)).mp h4
    have e : 1 / √(1 - ((x - c) / r) ^ 2) * (1 / r) = 1 / √(r ^ 2 - (x - c) ^ 2) := by
      rw [e1, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
      have hs : √(1 - ((x - c) / r) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h3).ne'
      have hr0 := hr.ne'
      field_simp
    have h2' : HasDerivAt (fun x : ℝ => Real.arcsin ((x - c) / r))
        (1 / √(r ^ 2 - (x - c) ^ 2)) x := by
      rw [← e]
      exact h2
    exact (Real.hasDerivAt_arcsin ha1 ha2).sub h2'
  have hcont : ContinuousOn (fun x : ℝ => 1 / √(1 - x ^ 2) - 1 / √(r ^ 2 - (x - c) ^ 2))
      (Set.uIcc 0 x₁) := by
    apply ContinuousOn.sub
    · exact continuousOn_const.div (Continuous.sqrt (by fun_prop)).continuousOn
        (fun x hx => (Real.sqrt_pos.mpr (hA x hx)).ne')
    · exact continuousOn_const.div (Continuous.sqrt (by fun_prop)).continuousOn
        (fun x hx => (Real.sqrt_pos.mpr (hB x hx)).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]

/-- The polar angle, seen from the origin, of the vertex where the two circles meet. -/
def triPhi (θ : ℝ) : ℝ := Real.arcsin (√3 / (2 * Real.cos θ))

/-- The polar angle of the same vertex seen from the centre of the third side. -/
def triPsi (θ : ℝ) : ℝ := triPhi θ - Real.pi / 3

/-- The radius of the third side. -/
def triRad (θ : ℝ) : ℝ := Real.sin (triPhi θ) / Real.sin (triPsi θ)

/-- The centre of the third side is `(triCen θ, 0)`. -/
def triCen (θ : ℝ) : ℝ := -(triRad θ * Real.cos θ)

/-- **The triangle.** In the upper half-plane: the line `x = 0`, the unit circle, and the circle of centre
`(triCen θ, 0)` and radius `triRad θ`. Its vertices are `(0, 1)`, `(0, triRad θ · sin θ)` and
`(cos φ, sin φ)` with `φ = triPhi θ`; its angles there are `π/2`, `θ` and `π/3` (`tri_vertices`,
`tri_angles`). `triArea θ` is its area in the metric `(dx² + dy²)/y²`, as the iterated integral over
`0 ≤ x ≤ cos φ` and `y` between the two circles. -/
def triArea (θ : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..Real.cos (triPhi θ),
    ∫ y in √(1 - x ^ 2)..√(triRad θ ^ 2 - (x - triCen θ) ^ 2), 1 / y ^ 2

theorem tri_cos_bounds {θ : ℝ} (hθ : 0 < θ) (hθ6 : θ < Real.pi / 6) :
    √3 / 2 < Real.cos θ ∧ Real.cos θ < 1 := by
  have hpi := Real.pi_pos
  constructor
  · rw [← Real.cos_pi_div_six]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two hθ.le (by linarith) hθ6
  · rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl (by linarith) hθ

theorem tri_sin_phi {θ : ℝ} (hθ : 0 < θ) (hθ6 : θ < Real.pi / 6) :
    Real.sin (triPhi θ) = √3 / (2 * Real.cos θ) ∧ √3 / 2 < √3 / (2 * Real.cos θ) ∧
      √3 / (2 * Real.cos θ) < 1 := by
  obtain ⟨hc1, hc2⟩ := tri_cos_bounds hθ hθ6
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have h32 : (0 : ℝ) < √3 / 2 := by positivity
  have hc0 : 0 < Real.cos θ := by linarith
  have hs1 : √3 / (2 * Real.cos θ) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hs2 : √3 / 2 < √3 / (2 * Real.cos θ) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  refine ⟨?_, hs2, hs1⟩
  unfold triPhi
  exact Real.sin_arcsin (by linarith) hs1.le

theorem tri_phi_bounds {θ : ℝ} (hθ : 0 < θ) (hθ6 : θ < Real.pi / 6) :
    Real.pi / 3 < triPhi θ ∧ triPhi θ < Real.pi / 2 := by
  obtain ⟨-, hs2, hs1⟩ := tri_sin_phi hθ hθ6
  have hpi := Real.pi_pos
  have h32 : (0 : ℝ) < √3 / 2 := by positivity
  constructor
  · unfold triPhi
    rw [Real.lt_arcsin_iff_sin_lt ⟨by linarith, by linarith⟩ ⟨by linarith, hs1.le⟩,
      Real.sin_pi_div_three]
    exact hs2
  · unfold triPhi
    exact Real.arcsin_lt_pi_div_two.mpr hs1

/-- The facts about the triangle's parameters used below. -/
theorem tri_facts {θ : ℝ} (hθ : 0 < θ) (hθ6 : θ < Real.pi / 6) :
    0 < triPsi θ ∧ triPsi θ < Real.pi / 6 ∧ 0 < Real.sin (triPsi θ) ∧ 0 < triRad θ ∧
      Real.cos (triPhi θ) - triCen θ = triRad θ * Real.cos (triPsi θ) ∧
      0 - triCen θ = triRad θ * Real.cos θ := by
  obtain ⟨hφ1, hφ2⟩ := tri_phi_bounds hθ hθ6
  obtain ⟨hsφ, hs2, hs1⟩ := tri_sin_phi hθ hθ6
  obtain ⟨hc1, hc2⟩ := tri_cos_bounds hθ hθ6
  have hpi := Real.pi_pos
  have h32 : (0 : ℝ) < √3 / 2 := by positivity
  have hc0 : 0 < Real.cos θ := by linarith
  have hψ0 : 0 < triPsi θ := by unfold triPsi; linarith
  have hψ6 : triPsi θ < Real.pi / 6 := by unfold triPsi; linarith
  have hsψ : 0 < Real.sin (triPsi θ) := Real.sin_pos_of_pos_of_lt_pi hψ0 (by linarith)
  have hsφ0 : 0 < Real.sin (triPhi θ) := by rw [hsφ]; linarith
  have hr : 0 < triRad θ := div_pos hsφ0 hsψ
  -- `sin φ · cos θ = √3/2 = sin(φ − ψ)`
  have hkey1 : Real.sin (triPhi θ) * Real.cos θ = √3 / 2 := by
    rw [hsφ]
    field_simp
  have hdiff : triPhi θ - triPsi θ = Real.pi / 3 := by unfold triPsi; ring
  have hkey2 : Real.sin (triPhi θ) * Real.cos (triPsi θ) - Real.cos (triPhi θ) * Real.sin (triPsi θ)
      = √3 / 2 := by
    rw [← Real.sin_sub, hdiff, Real.sin_pi_div_three]
  refine ⟨hψ0, hψ6, hsψ, hr, ?_, ?_⟩
  · unfold triCen triRad
    have hne := hsψ.ne'
    field_simp
    linarith
  · unfold triCen
    ring

/-- **Gauss–Bonnet for the triangle with angles `π/2`, `π/3`, `θ`** in the half-plane of curvature `−1`:
its area is `π − (π/2 + π/3 + θ) = π/6 − θ`. -/
theorem gaussBonnet_triangle {θ : ℝ} (hθ : 0 < θ) (hθ6 : θ < Real.pi / 6) :
    triArea θ = Real.pi / 6 - θ := by
  obtain ⟨hφ1, hφ2⟩ := tri_phi_bounds hθ hθ6
  obtain ⟨hψ0, hψ6, hsψ, hr, hc, hd⟩ := tri_facts hθ hθ6
  obtain ⟨hc1, hc2⟩ := tri_cos_bounds hθ hθ6
  have hpi := Real.pi_pos
  have h32 : (0 : ℝ) < √3 / 2 := by positivity
  have hcosθ : 0 < Real.cos θ := by linarith
  have hx₁ : 0 ≤ Real.cos (triPhi θ) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have h1 : Real.cos (triPhi θ) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl hφ2.le (by linarith)
  have hcosψ1 : Real.cos (triPsi θ) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl (by linarith) hψ0
  have hlo : -triRad θ < -triCen θ := by
    have e : -triCen θ = triRad θ * Real.cos θ := by linarith
    rw [e]
    nlinarith [mul_pos hr hcosθ]
  have hhi : Real.cos (triPhi θ) - triCen θ < triRad θ := by
    rw [hc]
    nlinarith
  have hrne := hr.ne'
  have e1 : (Real.cos (triPhi θ) - triCen θ) / triRad θ = Real.cos (triPsi θ) := by
    rw [hc]
    field_simp
  have e2 : (0 - triCen θ) / triRad θ = Real.cos θ := by
    rw [hd]
    field_simp
  have asc : ∀ t : ℝ, 0 ≤ t → t ≤ Real.pi → Real.arcsin (Real.cos t) = Real.pi / 2 - t := by
    intro t h0 ht
    rw [Real.arcsin_eq_pi_div_two_sub_arccos, Real.arccos_cos h0 ht]
  unfold triArea
  rw [area_between_arcs hr hx₁ h1 hlo hhi, e1, e2, asc (triPhi θ) (by linarith) (by linarith),
    asc (triPsi θ) hψ0.le (by linarith), asc θ hθ.le (by linarith), Real.arcsin_zero]
  unfold triPsi
  ring

theorem triArea_pos {θ : ℝ} (hθ : 0 < θ) (hθ6 : θ < Real.pi / 6) : 0 < triArea θ := by
  rw [gaussBonnet_triangle hθ hθ6]
  linarith

/-- The vertices: the two circles pass through `(cos φ, sin φ)`, the unit circle meets the line at
height `1`, and the third side meets it at height `triRad θ · sin θ`. -/
theorem tri_vertices {θ : ℝ} (hθ : 0 < θ) (hθ6 : θ < Real.pi / 6) :
    √(1 - (0 : ℝ) ^ 2) = 1 ∧
      √(triRad θ ^ 2 - (0 - triCen θ) ^ 2) = triRad θ * Real.sin θ ∧
      √(1 - Real.cos (triPhi θ) ^ 2) = Real.sin (triPhi θ) ∧
      √(triRad θ ^ 2 - (Real.cos (triPhi θ) - triCen θ) ^ 2) = Real.sin (triPhi θ) := by
  obtain ⟨hφ1, hφ2⟩ := tri_phi_bounds hθ hθ6
  obtain ⟨hψ0, hψ6, hsψ, hr, hc, hd⟩ := tri_facts hθ hθ6
  have hpi := Real.pi_pos
  have hsθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith)
  have hsφ : 0 < Real.sin (triPhi θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  refine ⟨by simp, ?_, ?_, ?_⟩
  · rw [hd]
    have e : triRad θ ^ 2 - (triRad θ * Real.cos θ) ^ 2 = (triRad θ * Real.sin θ) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [e, Real.sqrt_sq (mul_pos hr hsθ).le]
  · have e : 1 - Real.cos (triPhi θ) ^ 2 = Real.sin (triPhi θ) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq (triPhi θ)]
    rw [e, Real.sqrt_sq hsφ.le]
  · rw [hc]
    have hrs : triRad θ * Real.sin (triPsi θ) = Real.sin (triPhi θ) := by
      unfold triRad
      have hne := hsψ.ne'
      field_simp
    have e : triRad θ ^ 2 - (triRad θ * Real.cos (triPsi θ)) ^ 2 = Real.sin (triPhi θ) ^ 2 := by
      rw [← hrs]
      nlinarith [Real.sin_sq_add_cos_sq (triPsi θ)]
    rw [e, Real.sqrt_sq hsφ.le]

/-- The velocity of the circle of centre `(c, 0)` and radius `r` at parameter `s`. -/
theorem hasDerivAt_circle (c r s : ℝ) :
    HasDerivAt (fun s : ℝ => (c + r * Real.cos s, r * Real.sin s))
      (-(r * Real.sin s), r * Real.cos s) s := by
  have h1 : HasDerivAt (fun s : ℝ => c + r * Real.cos s) (-(r * Real.sin s)) s := by
    have h := ((Real.hasDerivAt_cos s).const_mul r).const_add c
    have e : -(r * Real.sin s) = r * -Real.sin s := by ring
    rw [e]
    exact h
  have h2 : HasDerivAt (fun s : ℝ => r * Real.sin s) (r * Real.cos s) s :=
    (Real.hasDerivAt_sin s).const_mul r
  exact h1.prodMk h2

/-- **The three angles**, as inner products of unit tangent vectors (the metric is conformal, so these are
the angles of the metric). At `(0, 1)`: the line `(0, 1)` and the unit circle `(1, 0)`. At
`(0, triRad θ · sin θ)`: the line `(0, 1)` and the third side `(−sin θ, cos θ)`. At `(cos φ, sin φ)`: the
unit circle `(−sin φ, cos φ)` and the third side `(−sin ψ, cos ψ)`. -/
theorem tri_angles (θ : ℝ) :
    (0 : ℝ) * 1 + 1 * 0 = Real.cos (Real.pi / 2) ∧
      0 * (-Real.sin θ) + 1 * Real.cos θ = Real.cos θ ∧
      (-Real.sin (triPhi θ)) * (-Real.sin (triPsi θ)) + Real.cos (triPhi θ) * Real.cos (triPsi θ)
        = Real.cos (Real.pi / 3) := by
  have hdiff : triPhi θ - triPsi θ = Real.pi / 3 := by unfold triPsi; ring
  refine ⟨by simp, by ring, ?_⟩
  rw [← hdiff, Real.cos_sub]
  ring

/-- The area in the metric of curvature `−κ` is the area in curvature `−1` divided by `κ`. -/
theorem triArea_metric (κ θ : ℝ) :
    ∫ x in (0 : ℝ)..Real.cos (triPhi θ),
      ∫ y in √(1 - x ^ 2)..√(triRad θ ^ 2 - (x - triCen θ) ^ 2), halfPlaneFactor κ (x, y)
      = triArea θ / κ := by
  have h : ∀ x y : ℝ, halfPlaneFactor κ (x, y) = κ⁻¹ * (1 / y ^ 2) := by
    intro x y
    unfold halfPlaneFactor
    ring
  simp only [h, intervalIntegral.integral_const_mul]
  unfold triArea
  ring

/-- **Gauss–Bonnet on the ladder.** For `n > 6` the triangle with angles `π/2`, `π/3`, `π/n` has area
`π(1/6 − 1/n) = −excess n` in curvature `−1`. -/
theorem triArea_ladder {n : ℕ} (hn : 6 < n) : triArea (Real.pi / n) = -excess n := by
  have hn' : (6 : ℝ) < n := by exact_mod_cast hn
  have hpi := Real.pi_pos
  have h1 : 0 < Real.pi / n := div_pos hpi (by linarith)
  have h2 : Real.pi / n < Real.pi / 6 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  rw [gaussBonnet_triangle h1 h2]
  unfold excess
  ring

/-! ## 9. The gap of the plane tiled by the (2,3,n) triangle -/

/-- **The statement with no hypothesis on the curvature or the area.** For `n > 6` and `κ > 0`, let `A` be
the area of the `(2,3,n)` triangle in the half-plane metric `(dx² + dy²)/(κ y²)` (`triArea_metric`). Then
`κ · A = π(1/6 − 1/n)` (Gauss–Bonnet, `triArea_ladder`), the metric has Gaussian curvature `−κ`
(`gaussianCurvature_hyperbolic` with `halfPlane_pullback`), and the Dirichlet energy of every `f` of class C¹
with compact support in the half-plane is at least `ladderGap n A = π(1/6 − 1/n)/(4A)` times `∫ f² λ`. -/
theorem ladder_gap_of_triangle {n : ℕ} (hn : 6 < n) {κ : ℝ} (hκ : 0 < κ)
    (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (h0 : tsupport f ⊆ {p | 0 < p.2}) :
    κ * (triArea (Real.pi / n) / κ) = -excess n ∧
      ladderGap n (triArea (Real.pi / n) / κ) * ∫ p : ℝ × ℝ, f p ^ 2 * halfPlaneFactor κ p ≤
        ∫ p : ℝ × ℝ, (fderiv ℝ f p (1, 0)) ^ 2 + (fderiv ℝ f p (0, 1)) ^ 2 := by
  have hκne := hκ.ne'
  have hA : κ * (triArea (Real.pi / n) / κ) = -excess n := by
    rw [← triArea_ladder hn]
    field_simp
  have hex : excess n < 0 := (excess_neg_iff (by omega)).mpr hn
  have hpos : 0 < triArea (Real.pi / n) / κ := by
    rw [triArea_ladder hn]
    exact div_pos (by linarith) hκ
  exact ⟨hA, ladder_massGap' hn hpos hA f hf hc h0⟩

/-! ## 10. The area as a two-dimensional integral -/

/-- The region over `(a, b]` between the graphs of `lo` and `hi`. -/
def between (a b : ℝ) (lo hi : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Ioc a b ∧ p.2 ∈ Set.Ioc (lo p.1) (hi p.1)}

theorem measurableSet_between {a b : ℝ} {lo hi : ℝ → ℝ} (hlo : Measurable lo) (hhi : Measurable hi) :
    MeasurableSet (between a b lo hi) := by
  have h1 : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Set.Ioc a b} :=
    measurableSet_Ioc.preimage measurable_fst
  have h2 : MeasurableSet {p : ℝ × ℝ | lo p.1 < p.2} :=
    measurableSet_lt (hlo.comp measurable_fst) measurable_snd
  have h3 : MeasurableSet {p : ℝ × ℝ | p.2 ≤ hi p.1} :=
    measurableSet_le measurable_snd (hhi.comp measurable_fst)
  have e : between a b lo hi
      = {p : ℝ × ℝ | p.1 ∈ Set.Ioc a b} ∩ ({p : ℝ × ℝ | lo p.1 < p.2} ∩ {p : ℝ × ℝ | p.2 ≤ hi p.1}) := by
    ext p
    simp [between, Set.mem_Ioc]
  rw [e]
  exact h1.inter (h2.inter h3)

/-- **Fubini on the region between two graphs.** The integral over the region is the iterated integral. The
method is that of rh-lean's `plans_2026-11-15/one_sided_riesz/TailPrimitive.lean`, which does the same swap on the
triangle `1 < t ≤ x`: the indicator of the region and `integral_prod`. -/
theorem setIntegral_between {a b : ℝ} {lo hi : ℝ → ℝ} (hlo : Measurable lo) (hhi : Measurable hi)
    (F : ℝ × ℝ → ℝ) (hF : IntegrableOn F (between a b lo hi)) :
    ∫ p in between a b lo hi, F p = ∫ x in Set.Ioc a b, ∫ y in Set.Ioc (lo x) (hi x), F (x, y) := by
  have hT := measurableSet_between (a := a) (b := b) hlo hhi
  have key : ∀ x : ℝ, ∫ y, (between a b lo hi).indicator F (x, y)
      = (Set.Ioc a b).indicator (fun x => ∫ y in Set.Ioc (lo x) (hi x), F (x, y)) x := by
    intro x
    by_cases hx : x ∈ Set.Ioc a b
    · rw [Set.indicator_of_mem hx, ← integral_indicator measurableSet_Ioc]
      congr 1
      funext y
      by_cases hy : y ∈ Set.Ioc (lo x) (hi x)
      · rw [Set.indicator_of_mem (show (x, y) ∈ between a b lo hi from ⟨hx, hy⟩),
          Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem (fun h : (x, y) ∈ between a b lo hi => hy h.2),
          Set.indicator_of_notMem hy]
    · have h0 : (fun y => (between a b lo hi).indicator F (x, y)) = fun _ => (0 : ℝ) :=
        funext fun y => Set.indicator_of_notMem (fun h : (x, y) ∈ between a b lo hi => hx h.1) F
      rw [h0, integral_zero, Set.indicator_of_notMem hx]
  calc ∫ p in between a b lo hi, F p
      = ∫ p, (between a b lo hi).indicator F p := (integral_indicator hT).symm
    _ = ∫ x, ∫ y, (between a b lo hi).indicator F (x, y) :=
        integral_prod _ (hF.integrable_indicator hT)
    _ = ∫ x, (Set.Ioc a b).indicator (fun x => ∫ y in Set.Ioc (lo x) (hi x), F (x, y)) x :=
        integral_congr_ae (Eventually.of_forall key)
    _ = ∫ x in Set.Ioc a b, ∫ y in Set.Ioc (lo x) (hi x), F (x, y) :=
        integral_indicator measurableSet_Ioc

/-- The triangle as a region of the half-plane: `0 < x ≤ cos φ`, `y` between the unit circle and the third
side. -/
def triRegion (θ : ℝ) : Set (ℝ × ℝ) :=
  between 0 (Real.cos (triPhi θ)) (fun x => √(1 - x ^ 2))
    (fun x => √(triRad θ ^ 2 - (x - triCen θ) ^ 2))

/-- Over the triangle's base the unit circle lies below the third side. -/
theorem tri_lower_le_upper {θ : ℝ} (hθ : 0 < θ) (hθ6 : θ < Real.pi / 6) {x : ℝ} (_hx0 : 0 ≤ x)
    (hx1 : x ≤ Real.cos (triPhi θ)) :
    √(1 - x ^ 2) ≤ √(triRad θ ^ 2 - (x - triCen θ) ^ 2) := by
  obtain ⟨hψ0, hψ6, hsψ, hr, hc, hd⟩ := tri_facts hθ hθ6
  obtain ⟨hc1, hc2⟩ := tri_cos_bounds hθ hθ6
  have h32 : (0 : ℝ) < √3 / 2 := by positivity
  have hcosθ : 0 < Real.cos θ := by linarith
  have hcen : triCen θ < 0 := by
    have := mul_pos hr hcosθ
    linarith
  have hrs : triRad θ * Real.sin (triPsi θ) = Real.sin (triPhi θ) := by
    unfold triRad
    have hne := hsψ.ne'
    field_simp
  have h1 : triRad θ ^ 2 * (Real.sin (triPsi θ) ^ 2 + Real.cos (triPsi θ) ^ 2) = triRad θ ^ 2 := by
    rw [Real.sin_sq_add_cos_sq, mul_one]
  have h2 : (triRad θ * Real.sin (triPsi θ)) ^ 2 = Real.sin (triPhi θ) ^ 2 := by rw [hrs]
  have h3 := Real.sin_sq_add_cos_sq (triPhi θ)
  have e : triRad θ ^ 2 - (Real.cos (triPhi θ) - triCen θ) ^ 2 = 1 - Real.cos (triPhi θ) ^ 2 := by
    rw [hc]
    linear_combination (-1 : ℝ) * h1 + h2 + h3
  apply Real.sqrt_le_sqrt
  nlinarith [e, mul_nonneg (neg_nonneg.mpr hcen.le) (sub_nonneg.mpr hx1)]

/-- **The area is the two-dimensional integral.** `triArea θ`, defined as an iterated integral, is the integral
of the area density `1/y²` over the triangle's region. -/
theorem triArea_eq_setIntegral {θ : ℝ} (hθ : 0 < θ) (hθ6 : θ < Real.pi / 6) :
    triArea θ = ∫ p in triRegion θ, 1 / p.2 ^ 2 := by
  obtain ⟨hφ1, hφ2⟩ := tri_phi_bounds hθ hθ6
  obtain ⟨hψ0, hψ6, hsψ, hr, hc, hd⟩ := tri_facts hθ hθ6
  have hpi := Real.pi_pos
  have hx₁ : 0 ≤ Real.cos (triPhi θ) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have h1 : Real.cos (triPhi θ) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl hφ2.le (by linarith)
  have hlo : Measurable fun x : ℝ => √(1 - x ^ 2) := (Continuous.sqrt (by fun_prop)).measurable
  have hhi : Measurable fun x : ℝ => √(triRad θ ^ 2 - (x - triCen θ) ^ 2) :=
    (Continuous.sqrt (by fun_prop)).measurable
  have y0pos : 0 < √(1 - Real.cos (triPhi θ) ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hF : IntegrableOn (fun p : ℝ × ℝ => 1 / p.2 ^ 2) (triRegion θ) := by
    refine Measure.integrableOn_of_bounded (M := 1 / √(1 - Real.cos (triPhi θ) ^ 2) ^ 2) ?_ ?_ ?_
    · have hsub : triRegion θ ⊆ Set.Icc 0 (Real.cos (triPhi θ)) ×ˢ Set.Icc 0 (triRad θ) := by
        rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, hy0, hy1⟩
        have hx0' : 0 < x := hx0
        have hx1' : x ≤ Real.cos (triPhi θ) := hx1
        have hy0' : √(1 - x ^ 2) < y := hy0
        have hy1' : y ≤ √(triRad θ ^ 2 - (x - triCen θ) ^ 2) := hy1
        refine ⟨⟨hx0'.le, hx1'⟩, (lt_of_le_of_lt (Real.sqrt_nonneg _) hy0').le, hy1'.trans ?_⟩
        calc √(triRad θ ^ 2 - (x - triCen θ) ^ 2) ≤ √(triRad θ ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x - triCen θ)])
          _ = triRad θ := Real.sqrt_sq hr.le
      exact ((measure_mono hsub).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
    · exact (measurable_const.div (measurable_snd.pow_const 2)).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem (measurableSet_between hlo hhi) ?_
      rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, hy0, hy1⟩
      have hx0' : 0 < x := hx0
      have hx1' : x ≤ Real.cos (triPhi θ) := hx1
      have hy0' : √(1 - x ^ 2) < y := hy0
      have hxx : (0 : ℝ) ≤ Real.cos (triPhi θ) + x := by linarith
      have hmono : 1 - Real.cos (triPhi θ) ^ 2 ≤ 1 - x ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hx1') hxx]
      have hy : √(1 - Real.cos (triPhi θ) ^ 2) ≤ y := (Real.sqrt_le_sqrt hmono).trans hy0'.le
      have hypos : 0 < y := lt_of_lt_of_le y0pos hy
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ y0pos.le hy 2)
  unfold triArea triRegion
  rw [setIntegral_between hlo hhi _ hF, intervalIntegral.integral_of_le hx₁]
  refine setIntegral_congr_fun measurableSet_Ioc (fun x hx => ?_)
  exact intervalIntegral.integral_of_le (tri_lower_le_upper hθ hθ6 hx.1.le hx.2)

/-! ## 11. The sides are geodesics -/

/-- The point `(x, e^u)` of Mathlib's upper half-plane. -/
def verticalPoint (x u : ℝ) : UpperHalfPlane :=
  UpperHalfPlane.mk ⟨x, Real.exp u⟩ (Real.exp_pos u)

/-- The point `(c + r tanh u, r / cosh u)` of the half-circle of centre `(c, 0)` and radius `r`. -/
def circlePoint (c r : ℝ) (hr : 0 < r) (u : ℝ) : UpperHalfPlane :=
  UpperHalfPlane.mk ⟨c + r * Real.tanh u, r / Real.cosh u⟩ (div_pos hr (Real.cosh_pos u))

theorem eq_abs_of_cosh_eq {d t : ℝ} (hd : 0 ≤ d) (h : Real.cosh d = Real.cosh t) : d = |t| := by
  have h1 : |d| ≤ |t| := Real.cosh_le_cosh.mp h.le
  have h2 : |t| ≤ |d| := Real.cosh_le_cosh.mp h.ge
  rw [abs_of_nonneg hd] at h1 h2
  exact le_antisymm h1 h2

/-- **A vertical line is a geodesic** of the hyperbolic distance of Mathlib's upper half-plane: in the
parameter `u` the distance is `|u − v|`. (rh-lean's sealed `RH.BerryKeating.Modular.dilation_is_geodesic_translation`
is this on the imaginary axis.) -/
theorem vertical_isGeodesic (x u v : ℝ) :
    dist (verticalPoint x u) (verticalPoint x v) = |u - v| := by
  apply eq_abs_of_cosh_eq dist_nonneg
  rw [UpperHalfPlane.cosh_dist, Complex.dist_eq_re_im]
  simp only [verticalPoint, UpperHalfPlane.coe_mk, UpperHalfPlane.mk_im, sub_self]
  rw [Real.sq_sqrt (by positivity), Real.cosh_eq, neg_sub, Real.exp_sub, Real.exp_sub]
  have hu := Real.exp_pos u
  have hv := Real.exp_pos v
  field_simp
  ring

/-- **A half-circle centred on the boundary is a geodesic**: in the parameter `u` the hyperbolic distance is
`|u − v|`. -/
theorem circle_isGeodesic (c r : ℝ) (hr : 0 < r) (u v : ℝ) :
    dist (circlePoint c r hr u) (circlePoint c r hr v) = |u - v| := by
  apply eq_abs_of_cosh_eq dist_nonneg
  rw [UpperHalfPlane.cosh_dist, Complex.dist_eq_re_im]
  simp only [circlePoint, UpperHalfPlane.coe_mk, UpperHalfPlane.mk_im]
  rw [Real.sq_sqrt (by positivity), Real.cosh_sub, Real.tanh_eq_sinh_div_cosh,
    Real.tanh_eq_sinh_div_cosh]
  have ha := Real.cosh_pos u
  have hb := Real.cosh_pos v
  have hsa := Real.cosh_sq u
  have hsb := Real.cosh_sq v
  have hrne := hr.ne'
  field_simp
  linear_combination (-(r ^ 2 * Real.cosh v ^ 2)) * hsa + (-(r ^ 2 * Real.cosh u ^ 2)) * hsb

/-- Every point of the upper half-plane is on its vertical line. -/
theorem exists_vertical (x y : ℝ) (hy : 0 < y) :
    ∃ u, ((verticalPoint x u : UpperHalfPlane) : ℂ) = ⟨x, y⟩ :=
  ⟨Real.log y, by simp [verticalPoint, Real.exp_log hy]⟩

/-- Every point of the half-circle `(x − c)² + y² = r²`, `y > 0`, is `circlePoint c r u` for some `u`. -/
theorem exists_circle {c r x y : ℝ} (hr : 0 < r) (hy : 0 < y) (h : (x - c) ^ 2 + y ^ 2 = r ^ 2) :
    ∃ u, ((circlePoint c r hr u : UpperHalfPlane) : ℂ) = ⟨x, y⟩ := by
  refine ⟨Real.arsinh ((x - c) / y), ?_⟩
  have hyne := hy.ne'
  have hrne := hr.ne'
  have hcosh : Real.cosh (Real.arsinh ((x - c) / y)) = r / y := by
    rw [Real.cosh_arsinh]
    have e : 1 + ((x - c) / y) ^ 2 = (r / y) ^ 2 := by
      field_simp
      linarith
    rw [e, Real.sqrt_sq (div_pos hr hy).le]
  simp only [circlePoint, UpperHalfPlane.coe_mk]
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_arsinh, hcosh]
  congr 1
  · field_simp
    ring
  · field_simp

/-- **The three sides of the triangle are geodesics.** Each pair of vertices lies on one geodesic line of the
upper half-plane: `(0, 1)` and `(0, r sin θ)` on the vertical line `x = 0`; `(0, 1)` and `(cos φ, sin φ)` on the
unit half-circle; `(0, r sin θ)` and `(cos φ, sin φ)` on the half-circle of centre `(c, 0)` and radius `r`. Along
each line the hyperbolic distance is the parameter difference (`vertical_isGeodesic`, `circle_isGeodesic`). -/
theorem tri_sides_geodesic {θ : ℝ} (hθ : 0 < θ) (hθ6 : θ < Real.pi / 6) (hr : 0 < triRad θ) :
    (∃ u v, ((verticalPoint 0 u : UpperHalfPlane) : ℂ) = ⟨0, 1⟩ ∧
        ((verticalPoint 0 v : UpperHalfPlane) : ℂ) = ⟨0, triRad θ * Real.sin θ⟩) ∧
      (∃ u v, ((circlePoint 0 1 one_pos u : UpperHalfPlane) : ℂ) = ⟨0, 1⟩ ∧
        ((circlePoint 0 1 one_pos v : UpperHalfPlane) : ℂ)
          = ⟨Real.cos (triPhi θ), Real.sin (triPhi θ)⟩) ∧
      (∃ u v, ((circlePoint (triCen θ) (triRad θ) hr u : UpperHalfPlane) : ℂ)
          = ⟨0, triRad θ * Real.sin θ⟩ ∧
        ((circlePoint (triCen θ) (triRad θ) hr v : UpperHalfPlane) : ℂ)
          = ⟨Real.cos (triPhi θ), Real.sin (triPhi θ)⟩) := by
  obtain ⟨hφ1, hφ2⟩ := tri_phi_bounds hθ hθ6
  obtain ⟨hψ0, hψ6, hsψ, -, hc, hd⟩ := tri_facts hθ hθ6
  have hpi := Real.pi_pos
  have hsθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith)
  have hsφ : 0 < Real.sin (triPhi θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hrs : triRad θ * Real.sin (triPsi θ) = Real.sin (triPhi θ) := by
    unfold triRad
    have hne := hsψ.ne'
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := exists_vertical 0 1 one_pos
    obtain ⟨v, hv⟩ := exists_vertical 0 (triRad θ * Real.sin θ) (mul_pos hr hsθ)
    exact ⟨u, v, hu, hv⟩
  · obtain ⟨u, hu⟩ := exists_circle (c := 0) (x := 0) one_pos one_pos (by norm_num)
    obtain ⟨v, hv⟩ := exists_circle (c := 0) (x := Real.cos (triPhi θ)) one_pos hsφ
      (by nlinarith [Real.sin_sq_add_cos_sq (triPhi θ)])
    exact ⟨u, v, hu, hv⟩
  · obtain ⟨u, hu⟩ := exists_circle (c := triCen θ) (x := 0) hr (mul_pos hr hsθ)
      (by rw [hd]; nlinarith [Real.sin_sq_add_cos_sq θ])
    obtain ⟨v, hv⟩ := exists_circle (c := triCen θ) (x := Real.cos (triPhi θ)) hr hsφ
      (by rw [hc, ← hrs]; nlinarith [Real.sin_sq_add_cos_sq (triPsi θ)])
    exact ⟨u, v, hu, hv⟩

end LadderGap
