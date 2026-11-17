import Mathlib
import YMGap.KerrOrbits
import YMGap.LadderGap

/-!
# The transfer step on the (2,3,∞) triangle: the ladder, the corners, Hartnoll–Yang's function (2026-11-17)

Tom, on `KerrOrbits` and `RicciFlow`: "the gap is below the curvature is the pure time 111 its 2 vs 2sqrt2";
"Time along [111]"; "bulk direction and direction of gravity"; "yeah like a bolsa surface 2,3 infinity"; "Yes,
write it"; "should look at the turok, sean hartnoll corner stuff we have".

## Where this comes from

Read for this, in the record:

* `YMGap/LadderGap.lean` and the mechanisms note §3.20: the `(2,3,n)` ladder, the gap `|K|/4` on its hyperbolic
  side (a quarter of the curvature), the ladder variable `s = 4cos²(π/n)` with edge `4`, the photon beyond the
  edge, the rotation energy `q + 1 − 2√q cos θ`.
* Thesis Ch4 §4.6.2 with its addendum of 2026-11-16 (`[111]` as the time axis, the bulk spin axis and the axis of
  gravity's compression), `lean/Framework/Substrate/SpinAxisTimeGeometry.lean`.
* Thesis Ch4 seam items (x) "Two corners, one universe" and (xvi); Ch12 "Where their cosmologies sit on the
  operator"; `thesis_final/DERIVATION_FROM_HARTNOLL_PRIMON_2026-09-07.md` §C(i); `THE_PICTURE_2026-09-06.md`.
  From these: Hartnoll and Yang's billiard table is the half fundamental domain `{0 ≤ x ≤ ½, x² + y² ≥ 1}` of the
  modular group, the triangle with corners `i` (angle `π/2`), `ρ = (½, √3/2)` (angle `π/3`) and the cusp; their
  eq. (3) gives the sum of the three scale factors as `(z/√2) g(x, y)` with `g = (x² − x + 1 + y²)/y`; `g` has its
  minimum `√3` at `ρ` and `g(i) = 2`; every isotropic universe sits at `ρ`; in the thesis's reading `ρ` is the
  spatial shape and `i` the time torus of the flat universe of Boyle, Finn and Turok, the stabiliser of `i` is
  `ℤ/4` (multiplication by `i`, the Wick rotation) and that of `ρ` is `ℤ/6`, and `SL₂(ℤ) = ℤ/4 *_{ℤ/2} ℤ/6`.

## What is here

**1. One ladder variable.** `KerrOrbits.ladder x y = (x + y)²/(xy)` is `LadderGap.photonS (x/y)`
(`ladder_eq_photonS`). For `x = g e^τ`, `y = g e^{−τ}` it is `4cosh² τ` (`ladder_param`); `ladder − 4 =
(x − y)²/(xy)` (`ladder_sub_four`), so a pair of different positive eigenvalues is beyond the edge
(`four_lt_ladder`). **`ladder_pow`**: for the eigenvalues `a, b` of a step to the power of the period `N`,
`ladder = 4cosh²(N (log a − log b)/2)`: the rapidity is half the gap times the period.

**2. The corners, by trace and determinant.** For a pair with trace `σ` and determinant `p ≠ 0`, `s = σ²/p`:
the even trace is `(s − 1) p`, the doubled trace `(s − 2) p`, the tripled trace `(s − 3) p σ`, the discriminant
`(s − 4) p` (`even_eq`, `doubled_eq`, `tripled_eq`, `disc_eq`). For a rotation by `θ` (`σ = 2cos θ`, `p = 1`),
`s = 4cos² θ`, the doubled trace is `2cos 2θ` and the tripled `2cos 3θ` (`rot_doubled`, `rot_tripled`).
`ladderS_two`, `ladderS_three`, `ladderS_four`, `ladderS_six`: the ladder values `0, 1, 2, 3`.

| `s` | rotation by | where | what vanishes |
|---|---|---|---|
| `0` | `π/2` | the corner `i` (stabiliser `ℤ/4` in `SL₂(ℤ)`, order 2 in `PSL₂`): the time corner | the trace (`corner_i`) |
| `1` | `π/3` | the corner `ρ` (stabiliser `ℤ/6`, order 3): the space corner | the even trace, the form `x² + xy + y²` (`corner_rho`) |
| `2` | `π/4` | the third corner of `(2,3,4)` | the doubled trace, the form `x² + y²` (`corner_four`) |
| `3` | `π/6` | the third corner of `(2,3,6)`, the flat rung | the tripled trace, the form `x² − xy + y²` (`corner_six`) |
| `4` | `0` | the cusp | the discriminant: the eigenvalues coincide (`ladder_eq_four_iff` in `KerrOrbits`) |
| `4cosh² τ` | `iτ` | beyond the cusp | nothing: a transfer step with a gap |

So `(2, 3, ∞)` is the three values `0, 1, 4`. The doubling and the tripling of the trace route are the values `2`
and `3`, which are not corners of the modular triangle; they are the third corners of the rungs `(2,3,4)` and
`(2,3,6)`. (In rh-lean's `shell_ladder` these are "order 4" and "order 6", the square and the hexagonal pairs.)

**3. `2` against `2√2`.** `rotEnergy_two_corner`: at `q = 2` the rotation by `π/4` has energy `1`, its term
`2√2 cos(π/4)` being `2` (`rotTerm_two_corner`); `rotEnergy_two_cusp`: at the cusp the energy is `3 − 2√2`;
`two_lt_edge`: `2 < 2√2 < 3`.

**4. Hartnoll and Yang's function at the corners.** `hyG x y = (x² − x + 1 + y²)/y`.
**`hyG_sub`**: `hyG − √3 = ((x − ½)² + (y − √3/2)²)/y`, so `√3 ≤ hyG` on the upper half-plane with equality only
at `ρ` (`hyG_ge`, `hyG_eq_iff`, `hyG_rho`); `hyG_i`: `g(i) = 2`. **On the imaginary axis it is the ladder**:
`hyG 0 y = y + 1/y` (`hyG_axis`), `hyG 0 e^τ = 2cosh τ` (`hyG_axis_exp`), and its square is `ladder (g e^τ)
(g e^{−τ})` (**`hyG_axis_sq`**); the flip `y ↦ 1/y` keeps it (`hyG_axis_inv`). The corner values: `g(ρ)² = 3 =
ladderS 6` and `g(i)² = 4`, the edge (`hyG_rho_sq`, `hyG_i_sq`). `hyG_ratio`: `g(ρ)/g(i) = √3/2 = 2√3/(3+1)`, the
contraction factor `2√q/(q+1)` of `LadderGap.contraction_eq_sech` at `q = 3`. `rescale_i`, `rescale_rho`: the
numbers `√2/g`, `1/√2` at `i` and `√(2/3)` at `ρ`, of the thesis note.

## The reading, and what is and is not established

Exact: every statement above. Put together: a pair of eigenvalues of a transfer step with gap `m`, at the period
`N`, has the ladder value that Hartnoll and Yang's `g²` takes at the point `i·e^{Nm/2}` of the imaginary axis. The
corner `i` is the point with no gap; lengthening the period moves the point up the axis, toward the cusp, by the
dilation `y ↦ e^u y` (a geodesic translation: `LadderGap.vertical_isGeodesic`); the distance from `i` is the
rapidity `Nm/2`.

In the text, not in Lean. `hyG = √3 · cosh d(τ, ρ)` with `d` the hyperbolic distance (it follows from `hyG_sub`
and the formula `cosh d = 1 + |z − w|²/(2 Im z Im w)`), so `g(ρ)/g(i) = 1/cosh d(i, ρ)` and the side of the
triangle from `i` to `ρ` has length `½ log 3`; that the side between the first two corners of the `(2,3,n)`
triangle has `3cosh² c_n = 4cos²(π/n)`. That Hartnoll and Yang's eq. (3) gives `g` is taken from the thesis note,
which read the paper in full; it is not checked here.

Not established. That the time axis `[111]` of the thesis is the imaginary axis of this triangle, and that the
bulk direction and the direction of gravity are the direction to the cusp, are the thesis's identifications
(Ch4 §4.6.2, seam item (x)); nothing here proves them. The match with the Yang–Mills transfer step is for two
eigenvalues; it gives no bound on the gap, and the map asked for in §3.20 point 4 (from the states off the vacuum
to a space where an operator with the gap of the cusp dominates the step) is not supplied. Not on a route.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.LadderBridge

open YangMills.KerrOrbits LadderGap

/-! ## 1. One ladder variable -/

/-- The ladder value of a pair is the photon's value of `LadderGap` at the ratio of the pair. -/
theorem ladder_eq_photonS {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : ladder x y = photonS (x / y) := by
  have hx' := hx.ne'
  have hy' := hy.ne'
  unfold ladder photonS
  field_simp

/-- For the pair `g e^τ`, `g e^{−τ}` the ladder value is `4cosh² τ`. -/
theorem ladder_param {g : ℝ} (hg : 0 < g) (τ : ℝ) :
    ladder (g * Real.exp τ) (g * Real.exp (-τ)) = 4 * Real.cosh τ ^ 2 := by
  have hg' := hg.ne'
  unfold ladder
  rw [sum_param, prod_param]
  field_simp
  ring

/-- The distance of the ladder value from the edge. -/
theorem ladder_sub_four {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : ladder x y - 4 = (x - y) ^ 2 / (x * y) := by
  have hx' := hx.ne'
  have hy' := hy.ne'
  unfold ladder
  field_simp
  ring

/-- A pair of different positive eigenvalues is beyond the edge of the ladder. -/
theorem four_lt_ladder {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) : 4 < ladder x y := by
  have h := ladder_sub_four hx hy
  have h2 : 0 < (x - y) ^ 2 / (x * y) :=
    div_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hxy)))) (mul_pos hx hy)
  linarith

/-- **The period.** For the eigenvalues `a, b > 0` of a step, to the power of the period `N`, the ladder value is
`4cosh²(N (log a − log b)/2)`: the rapidity is half the gap times the period. -/
theorem ladder_pow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (N : ℕ) :
    ladder (a ^ N) (b ^ N) = 4 * Real.cosh (N * ((Real.log a - Real.log b) / 2)) ^ 2 := by
  have e1 : a ^ N = Real.exp (N * ((Real.log a + Real.log b) / 2)) *
      Real.exp (N * ((Real.log a - Real.log b) / 2)) := by
    rw [← Real.exp_add]
    have e : (N : ℝ) * ((Real.log a + Real.log b) / 2) + N * ((Real.log a - Real.log b) / 2) =
        N * Real.log a := by ring
    rw [e, Real.exp_nat_mul, Real.exp_log ha]
  have e2 : b ^ N = Real.exp (N * ((Real.log a + Real.log b) / 2)) *
      Real.exp (-(N * ((Real.log a - Real.log b) / 2))) := by
    rw [← Real.exp_add]
    have e : (N : ℝ) * ((Real.log a + Real.log b) / 2) + -(N * ((Real.log a - Real.log b) / 2)) =
        N * Real.log b := by ring
    rw [e, Real.exp_nat_mul, Real.exp_log hb]
  rw [e1, e2]
  exact ladder_param (Real.exp_pos _) _

/-! ## 2. The corners, by trace and determinant -/

/-- The even trace of a pair with trace `σ` and determinant `p`. -/
theorem even_eq (σ : ℝ) {p : ℝ} (hp : p ≠ 0) : σ ^ 2 - p = (σ ^ 2 / p - 1) * p := by
  rw [sub_mul, div_mul_cancel₀ _ hp, one_mul]

/-- The doubled trace. -/
theorem doubled_eq (σ : ℝ) {p : ℝ} (hp : p ≠ 0) : σ ^ 2 - 2 * p = (σ ^ 2 / p - 2) * p := by
  rw [sub_mul, div_mul_cancel₀ _ hp]

/-- The tripled trace. -/
theorem tripled_eq (σ : ℝ) {p : ℝ} (hp : p ≠ 0) : σ ^ 3 - 3 * p * σ = (σ ^ 2 / p - 3) * p * σ := by
  rw [sub_mul, div_mul_cancel₀ _ hp]
  ring

/-- The discriminant. -/
theorem disc_eq (σ : ℝ) {p : ℝ} (hp : p ≠ 0) : σ ^ 2 - 4 * p = (σ ^ 2 / p - 4) * p := by
  rw [sub_mul, div_mul_cancel₀ _ hp]

/-- The doubled trace of a rotation by `θ` is `2cos 2θ`. -/
theorem rot_doubled (θ : ℝ) : (2 * Real.cos θ) ^ 2 - 2 * 1 = 2 * Real.cos (2 * θ) := by
  rw [Real.cos_two_mul]
  ring

/-- The tripled trace of a rotation by `θ` is `2cos 3θ`. -/
theorem rot_tripled (θ : ℝ) : (2 * Real.cos θ) ^ 3 - 3 * 1 * (2 * Real.cos θ) = 2 * Real.cos (3 * θ) := by
  have h := cheb3_cos θ
  unfold cheb3 at h
  linarith

theorem ladderS_two : ladderS 2 = 0 := by
  simp only [ladderS, Nat.cast_ofNat]
  rw [Real.cos_pi_div_two]
  norm_num

theorem ladderS_three : ladderS 3 = 1 := by
  simp only [ladderS, Nat.cast_ofNat]
  rw [Real.cos_pi_div_three]
  norm_num

theorem ladderS_four : ladderS 4 = 2 := by
  simp only [ladderS, Nat.cast_ofNat]
  rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem ladderS_six : ladderS 6 = 3 := by
  simp only [ladderS, Nat.cast_ofNat]
  rw [Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- **The corner `i`** (the rotation by `π/2`, the time corner): the trace vanishes. -/
theorem corner_i : 2 * Real.cos (Real.pi / 2) = 0 := by
  rw [Real.cos_pi_div_two, mul_zero]

/-- **The corner `ρ`** (the rotation by `π/3`, the space corner): the even trace vanishes. -/
theorem corner_rho : (2 * Real.cos (Real.pi / 3)) ^ 2 - 1 = 0 := by
  rw [Real.cos_pi_div_three]
  norm_num

/-- The third corner of `(2,3,4)` (the rotation by `π/4`): the doubled trace vanishes. -/
theorem corner_four : (2 * Real.cos (Real.pi / 4)) ^ 2 - 2 * 1 = 0 := by
  rw [rot_doubled]
  have e : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  rw [e, Real.cos_pi_div_two, mul_zero]

/-- The third corner of `(2,3,6)` (the rotation by `π/6`): the tripled trace vanishes. -/
theorem corner_six : (2 * Real.cos (Real.pi / 6)) ^ 3 - 3 * 1 * (2 * Real.cos (Real.pi / 6)) = 0 := by
  rw [rot_tripled]
  have e : 3 * (Real.pi / 6) = Real.pi / 2 := by ring
  rw [e, Real.cos_pi_div_two, mul_zero]

/-! ## 3. `2` against `2√2` -/

/-- At `q = 2` the term of the rotation by `π/4` is `2`. -/
theorem rotTerm_two_corner : 2 * √2 * Real.cos (Real.pi / 4) = 2 := by
  rw [Real.cos_pi_div_four]
  have e : 2 * √2 * (√2 / 2) = √2 * √2 := by ring
  rw [e, Real.mul_self_sqrt (by norm_num)]

/-- At `q = 2` the rotation by `π/4` has energy `1`. -/
theorem rotEnergy_two_corner : rotEnergy 2 (Real.pi / 4) = 1 := by
  unfold rotEnergy
  rw [rotTerm_two_corner]
  norm_num

/-- At `q = 2` the energy at the cusp is `3 − 2√2`. -/
theorem rotEnergy_two_cusp : rotEnergy 2 0 = 3 - 2 * √2 := by
  unfold rotEnergy
  rw [Real.cos_zero]
  ring

/-- `2 < 2√2 < 3`. -/
theorem two_lt_edge : (2 : ℝ) < 2 * √2 ∧ 2 * √2 < 3 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

/-! ## 4. Hartnoll and Yang's function at the corners -/

/-- Hartnoll and Yang's shape function: the sum of the three scale factors is `(z/√2) · hyG x y`. -/
def hyG (x y : ℝ) : ℝ := (x ^ 2 - x + 1 + y ^ 2) / y

/-- **The function above its minimum**: `hyG − √3 = ((x − ½)² + (y − √3/2)²)/y`. -/
theorem hyG_sub (x : ℝ) {y : ℝ} (hy : 0 < y) :
    hyG x y - √3 = ((x - 1 / 2) ^ 2 + (y - √3 / 2) ^ 2) / y := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold hyG
  rw [eq_div_iff hy.ne', sub_mul, div_mul_cancel₀ _ hy.ne']
  linear_combination (-1 / 4 : ℝ) * h3

/-- The minimum is `√3`. -/
theorem hyG_ge (x : ℝ) {y : ℝ} (hy : 0 < y) : √3 ≤ hyG x y := by
  have h := hyG_sub x hy
  have h2 : 0 ≤ ((x - 1 / 2) ^ 2 + (y - √3 / 2) ^ 2) / y := div_nonneg (by positivity) hy.le
  linarith

/-- It is attained only at the corner `ρ = (½, √3/2)`. -/
theorem hyG_eq_iff (x : ℝ) {y : ℝ} (hy : 0 < y) : hyG x y = √3 ↔ x = 1 / 2 ∧ y = √3 / 2 := by
  have h := hyG_sub x hy
  constructor
  · intro he
    rw [he, sub_self] at h
    have h2 : (x - 1 / 2) ^ 2 + (y - √3 / 2) ^ 2 = 0 := by
      have := h.symm
      rwa [div_eq_zero_iff, or_iff_left hy.ne'] at this
    have ha : (x - 1 / 2) ^ 2 = 0 := by nlinarith [sq_nonneg (x - 1 / 2), sq_nonneg (y - √3 / 2)]
    have hb : (y - √3 / 2) ^ 2 = 0 := by nlinarith [sq_nonneg (x - 1 / 2), sq_nonneg (y - √3 / 2)]
    have ha' : x - 1 / 2 = 0 := by simpa using ha
    have hb' : y - √3 / 2 = 0 := by simpa using hb
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    rw [sub_self, sub_self] at h
    simp at h
    linarith

/-- At the corner `ρ` the function is `√3`. -/
theorem hyG_rho : hyG (1 / 2) (√3 / 2) = √3 :=
  (hyG_eq_iff (1 / 2) (by positivity)).mpr ⟨rfl, rfl⟩

/-- At the corner `i` the function is `2`. -/
theorem hyG_i : hyG 0 1 = 2 := by
  unfold hyG
  norm_num

/-- On the imaginary axis the function is `y + 1/y`. -/
theorem hyG_axis {y : ℝ} (hy : y ≠ 0) : hyG 0 y = y + 1 / y := by
  unfold hyG
  field_simp
  ring

/-- At the height `e^τ` on the imaginary axis it is `2cosh τ`. -/
theorem hyG_axis_exp (τ : ℝ) : hyG 0 (Real.exp τ) = 2 * Real.cosh τ := by
  rw [hyG_axis (Real.exp_pos τ).ne', Real.cosh_eq, one_div, ← Real.exp_neg]
  ring

/-- **On the imaginary axis the square of Hartnoll and Yang's function is the ladder value of the pair.** -/
theorem hyG_axis_sq {g : ℝ} (hg : 0 < g) (τ : ℝ) :
    hyG 0 (Real.exp τ) ^ 2 = ladder (g * Real.exp τ) (g * Real.exp (-τ)) := by
  rw [hyG_axis_exp, ladder_param hg]
  ring

/-- The flip `y ↦ 1/y` of the imaginary axis, which fixes `i`, keeps the function. -/
theorem hyG_axis_inv {y : ℝ} (hy : y ≠ 0) : hyG 0 y⁻¹ = hyG 0 y := by
  rw [hyG_axis hy, hyG_axis (inv_ne_zero hy)]
  field_simp
  ring

/-- At the corner `ρ` the square is `3`, the ladder value of the flat rung. -/
theorem hyG_rho_sq : hyG (1 / 2) (√3 / 2) ^ 2 = ladderS 6 := by
  rw [hyG_rho, ladderS_six]
  exact Real.sq_sqrt (by norm_num)

/-- At the corner `i` the square is `4`, the edge of the ladder. -/
theorem hyG_i_sq : hyG 0 1 ^ 2 = 4 := by
  rw [hyG_i]
  norm_num

/-- The ratio of the corner values is the contraction factor `2√q/(q+1)` at `q = 3`. -/
theorem hyG_ratio : hyG (1 / 2) (√3 / 2) / hyG 0 1 = 2 * √3 / (3 + 1) := by
  rw [hyG_rho, hyG_i]
  ring

/-- The rescaling `√2/g` at the corner `i` is `1/√2`. -/
theorem rescale_i : √2 / hyG 0 1 = 1 / √2 := by
  rw [hyG_i]
  have h : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : (√2 : ℝ) ≠ 0 := by positivity
  field_simp
  linarith

/-- The rescaling `√2/g` at the corner `ρ` is `√(2/3)`. -/
theorem rescale_rho : √2 / hyG (1 / 2) (√3 / 2) = √(2 / 3) := by
  rw [hyG_rho, Real.sqrt_div (by norm_num)]

end YangMills.LadderBridge

#print axioms YangMills.LadderBridge.ladder_eq_photonS
#print axioms YangMills.LadderBridge.ladder_pow
#print axioms YangMills.LadderBridge.corner_six
#print axioms YangMills.LadderBridge.rotEnergy_two_corner
#print axioms YangMills.LadderBridge.hyG_sub
#print axioms YangMills.LadderBridge.hyG_eq_iff
#print axioms YangMills.LadderBridge.hyG_axis_sq
#print axioms YangMills.LadderBridge.hyG_rho_sq
#print axioms YangMills.LadderBridge.hyG_ratio
