import YMGap.CubicRoute
import YMGap.QuaternionLadder

/-!
# The block and the curve: the half-step along the diagonal, and its tick on their kernel (2026-11-18)

Tom, 2026-11-18, on what mates with their proof: "i meant the half step.. this seems to be the magic angle like
moving in a cubic traiangles mixed with the wick rotatoin fold complex time same of a traignalr surface 2,3,
infinit, 5, 23 its all traiagnels and likel is th eliit where the two angles and curve for the mass gap that is
related ot the ergosphere cusp"; "can't you see the block and the curve its the gap".

## The record this joins (cited, not restated)

* The block and the curve. At the norm `q` the pencil `x² − tx + q` has the block pair `q, 1` (two half-steps and
  the identity, trace `q + 1`) and the curve pairs `√q e^{±iθ}` (one half-step and its conjugate, trace
  `2√q cos θ ≤ 2√q`). The gap is the block's trace less the curve's largest: `(q + 1) − 2√q = (√q − 1)²`. For a
  quaternion it is a distance: `(q + 1) − tr α = N(α − 1)` (`QuaternionLadder.normSq_sub_one`,
  `rotEnergy_eq_normSq`, `gap_le_normSq`), and on the lattice at least one (`one_le_normSq_sub_one`: "2 against
  2√2"). In the ladder variable the block is `(q + 1)²/q`, the curve ends at `4`, and the difference is `(q − 1)²/q`
  (`LadderBridge.ladder_sub_four`), the photon's payment over `q` (`GapCertificate.payment_factor`).
* The Wick rotation and the fold: `LadderGap` (`rotEnergy_wick`, `wickEnergy_photon`, `contraction_eq_sech`,
  `gap_eq_rot_sub_wick`). The triangles: `LadderGap` (the `(2,3,n)` ladder, `ladderS n = 4cos²(π/n)`, the limit
  `n → ∞` at the edge `4`), `LadderBridge` (the corners `0, 1, 4` of `(2,3,∞)`; beyond the cusp `4cosh² τ`).
* The walk angle `cos² θ = 1/(q + 1)` (PLAN Γ1; rh-lean `RH.WalkAngle`); `SurfaceGravity.velocity_walk_angle`:
  the velocity of the fold rung is `−cos 2θ`. The ergospheres touch at the imaginary angle `½ log q`
  (`HorizonFlip`, rh-lean `kerr_complex_time`).
* The clock: `HalfStepClock` (`ladder_tick`: the square of a half-step has ladder value `(s − 2)²`),
  `CubicClock` (`oddTr_double_le`, `tick_le`: for every spectrum `(s(n) − 2)² ≤ s(2n)`; the pole and the cusp).

## What is here

**1. The half-step along the diagonal is the walk angle.** A quaternion with real part one (trace `2`) and norm
`D` turns by the angle `θ` with `cos² θ = 1/D` (`cos_sq_angle_of_tr_two`): the angle between the diagonal of a
cube and one of its edges. With `D = q + 1` that is the walk angle of the norm `q`: the walk on the tree steps
back with probability `cos² θ`. So for the diagonal half-step of norm `q + 1`:

* **`sin_sq_two_angle_of_diag`**: `sin²(2θ) = 4q/(q + 1)²`, the contraction of one Hecke step off the photon;
* **`cos_two_angle_of_diag`**: `cos(2θ) = −(q − 1)/(q + 1)`, minus the velocity of the fold rung `D = q + 1`;
* **`ladderOf_sq_of_diag`**: the square of the half-step has ladder value `4((q − 1)/(q + 1))²`: two half-steps
  along the diagonal carry, in their real part, the heat of one flip.

`diagTwo = 1 + i`, `diagThree = 1 + i + j`, `diagFour = 1 + i + j + k`: `q = 1, 2, 3`.
`diagThree_magic`: `cos² θ = 1/3`, the magic angle, with `cos 2θ = −1/3` and `sin² 2θ = 8/9`.
`diagFour_angle`: `cos² θ = 1/4`, `cos 2θ = −1/2`, `sin² 2θ = 3/4`. `diagTwo_angle`: `cos 2θ = 0`, a quarter
turn, no contraction: the norm `q = 1`, where block and curve coincide and there is no gap.
`ladderOf_mul_self`: the tick on integer quaternions, `ladderOf (α²) = (ladderOf α − 2)²`.

**2. The tick on their kernel.** For the Wilson partition functions `Z(N)` with time period `N` over the spatial
torus of side `n`, at every `β ≥ 0`: `wilsonOdd β N = (Z(N)² − Z(2N))/2`, the trace on the part of two copies
that is odd under their exchange, is the norm of the step in this dictionary (for a quaternion the same
combination of traces is `N(α)`).

* **`wilsonOdd_double_le`**: `O(2N) ≤ O(N)²`. For a quaternion the norm is multiplicative and this is an equality;
  for the trace it is an inequality.
* **`wilson_tick`**: with `wilsonLadder β N = Z(N)²/O(N)`: `(s(N) − 2)² ≤ s(2N)`. One doubling of the time period
  moves the ladder value at least as far as the square of a half-step moves it.
* `wilsonLadder_eq_ladderOfDefect`, `four_lt_wilsonLadder_iff`: the ladder value is `1 + coth(D/2)` of the time
  defect `D`, and it is past the cusp `4` exactly when `D < log 2`.
* **`wilson_pole_double`**: a trace past the pole of norm `q` at the period `N` is past the pole of norm `q²` at
  the period `2N`: the norm of two half-steps.

## What this shows and what it does not

Shown: the mechanism is one variable. On the curve (`s ≤ 4`) a half-step turns, and its clock stays on the curve.
Their time direction obeys the same tick as an inequality, at every coupling and in every volume, so once a box is
past the cusp it moves away from it at least as fast as the half-step's own square: the block (the pole pair
`q, 1`) leaves the curve (the cusp `4`) and the distance between them is the gap.

Not shown, and it is the open input unchanged: a box that is past the cusp far enough to start, in a space
direction as well as in time (`HalfStepClock`, "the chain, and what it leaves", item 3; `BlockPeriod`,
`FamilyBlockStart`). The tick is for the time period only: their kernel is the transfer step in time, and the
partition functions on tori with unequal space periods are not built (PLAN T6) (since: `TorusExtension`:
`TorusExtension.torusL`, `TorusExtension.torus_positivity`, `TorusExtension.torus_cubicExtension`). The lab's tall
boxes are past the
cusp in time and fall back to `s = 2` in space (`HalfStepClock` header). The half-step itself is not a step of
their theory: part 1 is about quaternions and part 2 about their traces, and what joins them is the ladder value,
not a map of gauge fields. `5` and `23` (the golden pair at the level 23 is `2cos(2π/5)`, `2cos(4π/5)`) are not
taken up here.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.BlockAndCurve

open YangMills.HalfBlock YangMills.QuaternionLadder

/-! ### The half-step along the diagonal -/

/-- The ladder value of a quaternion of real part one: `4/N`. -/
theorem ladderOf_of_tr_two (x : Q4) (ht : tr x = 2) : ladderOf x = 4 / (normSq x : ℝ) := by
  unfold ladderOf
  rw [ht]
  norm_num

/-- **The half-step along the diagonal turns by the angle of the diagonal**: for a quaternion of real part one and
norm `D`, `cos² θ = 1/D`. -/
theorem cos_sq_angle_of_tr_two (x : Q4) (hx : 0 < normSq x) (ht : tr x = 2) :
    Real.cos (angle x) ^ 2 = 1 / (normSq x : ℝ) := by
  have h := ladderOf_angle x hx
  rw [ladderOf_of_tr_two x ht] at h
  have hN : (0 : ℝ) < (normSq x : ℝ) := by exact_mod_cast hx
  rw [div_eq_iff hN.ne'] at h
  rw [eq_div_iff hN.ne']
  linarith

theorem cos_two_angle_of_tr_two (x : Q4) (hx : 0 < normSq x) (ht : tr x = 2) :
    Real.cos (2 * angle x) = 2 / (normSq x : ℝ) - 1 := by
  rw [Real.cos_two_mul, cos_sq_angle_of_tr_two x hx ht]
  ring

/-- **The velocity of the fold rung**: for the diagonal half-step of norm `q + 1`, `cos 2θ = −(q − 1)/(q + 1)`. -/
theorem cos_two_angle_of_diag (x : Q4) (ht : tr x = 2) {q : ℝ} (hq : 0 < q + 1)
    (hN : (normSq x : ℝ) = q + 1) : Real.cos (2 * angle x) = -((q - 1) / (q + 1)) := by
  have hx : 0 < normSq x := by
    have : (0 : ℝ) < (normSq x : ℝ) := by rw [hN]; exact hq
    exact_mod_cast this
  rw [cos_two_angle_of_tr_two x hx ht, hN]
  field_simp
  ring

/-- **The contraction of a Hecke step is the turn of the diagonal half-step**: for the diagonal half-step of norm
`q + 1`, `sin²(2θ) = 4q/(q + 1)²`. -/
theorem sin_sq_two_angle_of_diag (x : Q4) (ht : tr x = 2) {q : ℝ} (hq : 0 < q + 1)
    (hN : (normSq x : ℝ) = q + 1) : Real.sin (2 * angle x) ^ 2 = 4 * q / (q + 1) ^ 2 := by
  have h := Real.sin_sq_add_cos_sq (2 * angle x)
  rw [cos_two_angle_of_diag x ht hq hN] at h
  have h1 : Real.sin (2 * angle x) ^ 2 = 1 - (-((q - 1) / (q + 1))) ^ 2 := by linarith
  rw [h1]
  field_simp
  ring

/-- **The tick on integer quaternions**: the square of `α` has ladder value `(ladderOf α − 2)²`. -/
theorem ladderOf_mul_self (x : Q4) (hx : 0 < normSq x) : ladderOf (mul x x) = (ladderOf x - 2) ^ 2 := by
  have hN : (normSq x : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (normSq x : ℝ) := by exact_mod_cast hx
    exact this.ne'
  unfold ladderOf
  rw [tr_mul_self, normSq_mul]
  push_cast
  field_simp

/-- **Two half-steps along the diagonal carry the heat of a flip**: the square of the diagonal half-step of norm
`q + 1` has ladder value `4((q − 1)/(q + 1))²`. -/
theorem ladderOf_sq_of_diag (x : Q4) (ht : tr x = 2) {q : ℝ} (hq : 0 < q + 1)
    (hN : (normSq x : ℝ) = q + 1) : ladderOf (mul x x) = 4 * ((q - 1) / (q + 1)) ^ 2 := by
  have hx : 0 < normSq x := by
    have : (0 : ℝ) < (normSq x : ℝ) := by rw [hN]; exact hq
    exact_mod_cast this
  rw [ladderOf_mul_self x hx, ladderOf_of_tr_two x ht, hN]
  field_simp
  ring

/-- `1 + i`: the diagonal of the square, `q = 1`. -/
def diagTwo : Q4 := (1, 1, 0, 0)

/-- `1 + i + j`: the diagonal of the cube, `q = 2`. -/
def diagThree : Q4 := (1, 1, 1, 0)

/-- `1 + i + j + k`: the diagonal of the four-cube, `q = 3`. -/
def diagFour : Q4 := (1, 1, 1, 1)

theorem diag_norm : normSq diagTwo = 2 ∧ normSq diagThree = 3 ∧ normSq diagFour = 4 := by decide

theorem diag_tr : tr diagTwo = 2 ∧ tr diagThree = 2 ∧ tr diagFour = 2 := by decide

/-- **The magic angle.** The half-step `1 + i + j` turns by `θ` with `cos² θ = 1/3`; twice it is the tetrahedral
angle, `cos 2θ = −1/3`; and `sin² 2θ = 8/9`, the contraction of the Hecke step of norm two. -/
theorem diagThree_magic :
    Real.cos (angle diagThree) ^ 2 = 1 / 3 ∧ Real.cos (2 * angle diagThree) = -(1 / 3) ∧
      Real.sin (2 * angle diagThree) ^ 2 = 8 / 9 := by
  have hN : ((normSq diagThree : ℤ) : ℝ) = (2 : ℝ) + 1 := by rw [diag_norm.2.1]; norm_num
  have hx : 0 < normSq diagThree := by rw [diag_norm.2.1]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [cos_sq_angle_of_tr_two _ hx diag_tr.2.1, hN]; norm_num
  · rw [cos_two_angle_of_diag _ diag_tr.2.1 (by norm_num) hN]; norm_num
  · rw [sin_sq_two_angle_of_diag _ diag_tr.2.1 (by norm_num) hN]; norm_num

/-- The half-step `1 + i + j + k`: `cos² θ = 1/4` (`θ = π/3`), `cos 2θ = −1/2`, `sin² 2θ = 3/4`, the contraction
of the Hecke step of norm three. -/
theorem diagFour_angle :
    Real.cos (angle diagFour) ^ 2 = 1 / 4 ∧ Real.cos (2 * angle diagFour) = -(1 / 2) ∧
      Real.sin (2 * angle diagFour) ^ 2 = 3 / 4 := by
  have hN : ((normSq diagFour : ℤ) : ℝ) = (3 : ℝ) + 1 := by rw [diag_norm.2.2]; norm_num
  have hx : 0 < normSq diagFour := by rw [diag_norm.2.2]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [cos_sq_angle_of_tr_two _ hx diag_tr.2.2, hN]; norm_num
  · rw [cos_two_angle_of_diag _ diag_tr.2.2 (by norm_num) hN]; norm_num
  · rw [sin_sq_two_angle_of_diag _ diag_tr.2.2 (by norm_num) hN]; norm_num

/-- The half-step `1 + i`: `cos² θ = 1/2`, `cos 2θ = 0` and `sin² 2θ = 1`: a quarter turn and no contraction.
The norm `q = 1`, where the block `q + 1` and the curve `2√q` coincide. -/
theorem diagTwo_angle :
    Real.cos (angle diagTwo) ^ 2 = 1 / 2 ∧ Real.cos (2 * angle diagTwo) = 0 ∧
      Real.sin (2 * angle diagTwo) ^ 2 = 1 := by
  have hN : ((normSq diagTwo : ℤ) : ℝ) = (1 : ℝ) + 1 := by rw [diag_norm.1]; norm_num
  have hx : 0 < normSq diagTwo := by rw [diag_norm.1]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [cos_sq_angle_of_tr_two _ hx diag_tr.1, hN]; norm_num
  · rw [cos_two_angle_of_diag _ diag_tr.1 (by norm_num) hN]; norm_num
  · rw [sin_sq_two_angle_of_diag _ diag_tr.1 (by norm_num) hN]; norm_num

/-! ### The tick on their kernel -/

section Wilson

open MeasureTheory Filter
open YangMills.SliceGaussLaw YangMills.TraceConcentration YangMills.EvenOddTrace YangMills.TraceLadder
open YangMills.CubicClock
open scoped Topology

variable {G : YM.Gauge} {n : YM.Lattice.Side}

/-- **The odd trace of the Wilson partition functions** in the time direction: `(Z(N)² − Z(2N))/2`, the trace of
two copies of `N` time steps on the part odd under their exchange. -/
def wilsonOdd (G : YM.Gauge) (n : YM.Lattice.Side) (β : ℝ) (N : ℕ) : ℝ :=
  ((periodZ (G := G) (n := n) YM.timeAxis β N).re ^ 2
    - (periodZ (G := G) (n := n) YM.timeAxis β (2 * N)).re) / 2

/-- **The ladder value of the Wilson partition functions** in the time direction: `Z(N)²/O(N)`. -/
def wilsonLadder (G : YM.Gauge) (n : YM.Lattice.Side) (β : ℝ) (N : ℕ) : ℝ :=
  (periodZ (G := G) (n := n) YM.timeAxis β N).re ^ 2 / wilsonOdd G n β N

lemma tendsto_oddTr {β : ℝ} {d : ℕ → ℕ} {S : ∀ j, Spectrum (Fin (d j))}
    (hS : ∀ M, 0 < M → Tendsto (fun j => (S j).Z M) atTop
      (𝓝 (periodZ (G := G) (n := n) YM.timeAxis β M).re)) {M : ℕ} (hM : 0 < M) :
    Tendsto (fun j => oddTr (S j) M) atTop (𝓝 (wilsonOdd G n β M)) := by
  have h := (((hS M hM).pow 2).sub (hS (2 * M) (by omega))).div_const 2
  exact h

/-- The odd trace is nonnegative. -/
theorem wilsonOdd_nonneg {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) : 0 ≤ wilsonOdd G n β N := by
  obtain ⟨d, S, hS⟩ := slice_spectrum (G := G) (n := n) YM.timeAxis β hβ
  refine ge_of_tendsto (tendsto_oddTr hS hN) (Eventually.of_forall fun j => ?_)
  have h := (S j).Z_sq_sub_Z_two_mul_nonneg N
  rw [oddTr_def]
  linarith

/-- **The norm of the step is submultiplicative under doubling**: `O(2N) ≤ O(N)²`, at every `β ≥ 0` and on every
spatial torus. For a quaternion the same combination of traces is its norm and this is an equality. -/
theorem wilsonOdd_double_le {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) :
    wilsonOdd G n β (2 * N) ≤ wilsonOdd G n β N ^ 2 := by
  obtain ⟨d, S, hS⟩ := slice_spectrum (G := G) (n := n) YM.timeAxis β hβ
  exact le_of_tendsto_of_tendsto' (tendsto_oddTr hS (show 0 < 2 * N by omega))
    ((tendsto_oddTr hS hN).pow 2) fun j => oddTr_double_le (S j) N

/-- **The tick on their kernel**: `(s(N) − 2)² ≤ s(2N)` for the ladder value of the Wilson partition functions in
the time direction. One doubling of the time period moves the ladder value at least as far as the square of a
half-step moves it (`ladderOf_mul_self`, where it is an equality). -/
theorem wilson_tick {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) (hO : 0 < wilsonOdd G n β (2 * N)) :
    (wilsonLadder G n β N - 2) ^ 2 ≤ wilsonLadder G n β (2 * N) := by
  have hle := wilsonOdd_double_le (G := G) (n := n) hβ hN
  have h0 := wilsonOdd_nonneg (G := G) (n := n) hβ hN
  have hO1 : 0 < wilsonOdd G n β N := by
    rcases h0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hle
      norm_num at hle
      linarith
  have hsub : wilsonLadder G n β N - 2
      = (periodZ (G := G) (n := n) YM.timeAxis β (2 * N)).re / wilsonOdd G n β N := by
    unfold wilsonLadder
    rw [eq_div_iff hO1.ne', sub_mul, div_mul_cancel₀ _ hO1.ne']
    unfold wilsonOdd
    ring
  rw [hsub, div_pow]
  show _ ≤ (periodZ (G := G) (n := n) YM.timeAxis β (2 * N)).re ^ 2 / wilsonOdd G n β (2 * N)
  exact div_le_div_of_nonneg_left (sq_nonneg _) hO hle

/-- The ladder value is `1 + coth(D/2)` of the time defect `D`. -/
theorem wilsonLadder_eq_ladderOfDefect {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N)
    (hO : 0 < wilsonOdd G n β N) :
    wilsonLadder G n β N = ladderOfDefect (SliceDoubling.defect (G := G) (n := n) YM.timeAxis β N) := by
  have hZ1 := SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ hN
  have hZ2 := SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ (show 0 < 2 * N by omega)
  have hexp : Real.exp (-(SliceDoubling.defect (G := G) (n := n) YM.timeAxis β N))
      = (periodZ (G := G) (n := n) YM.timeAxis β (2 * N)).re
        / (periodZ (G := G) (n := n) YM.timeAxis β N).re ^ 2 := by
    have h2 : Real.exp (2 * Real.log (periodZ (G := G) (n := n) YM.timeAxis β N).re)
        = (periodZ (G := G) (n := n) YM.timeAxis β N).re ^ 2 := by
      rw [show (2 : ℝ) * Real.log (periodZ (G := G) (n := n) YM.timeAxis β N).re
          = Real.log (periodZ (G := G) (n := n) YM.timeAxis β N).re
            + Real.log (periodZ (G := G) (n := n) YM.timeAxis β N).re by ring,
        Real.exp_add, Real.exp_log hZ1, sq]
    unfold SliceDoubling.defect
    rw [neg_sub, Real.exp_sub, Real.exp_log hZ2, h2]
  have hd : 0 < (periodZ (G := G) (n := n) YM.timeAxis β N).re ^ 2
      - (periodZ (G := G) (n := n) YM.timeAxis β (2 * N)).re := by
    unfold wilsonOdd at hO
    linarith
  unfold wilsonLadder ladderOfDefect wilsonOdd
  rw [hexp]
  field_simp

/-- The time defect is positive where the odd trace is. -/
lemma defect_pos_of_odd {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) (hO : 0 < wilsonOdd G n β N) :
    0 < SliceDoubling.defect (G := G) (n := n) YM.timeAxis β N := by
  have hZ2 := SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ (show 0 < 2 * N by omega)
  have hlt : (periodZ (G := G) (n := n) YM.timeAxis β (2 * N)).re
      < (periodZ (G := G) (n := n) YM.timeAxis β N).re ^ 2 := by
    unfold wilsonOdd at hO
    linarith
  have h := Real.log_lt_log hZ2 hlt
  rw [Real.log_pow, Nat.cast_ofNat] at h
  unfold SliceDoubling.defect
  linarith

/-- **Past the cusp**: the ladder value of the time direction is above `4` exactly when the time defect is below
`log 2`. -/
theorem four_lt_wilsonLadder_iff {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) (hO : 0 < wilsonOdd G n β N) :
    4 < wilsonLadder G n β N ↔
      SliceDoubling.defect (G := G) (n := n) YM.timeAxis β N < Real.log 2 := by
  rw [wilsonLadder_eq_ladderOfDefect hβ hN hO]
  exact four_lt_ladderOfDefect_iff (defect_pos_of_odd hβ hN hO)

/-- **Two half-steps on their kernel**: a trace past the pole of norm `q ≥ 1` at the time period `N` is past the
pole of norm `q²` at the period `2N`. -/
theorem wilson_pole_double {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) (hO : 0 < wilsonOdd G n β (2 * N))
    {q : ℝ} (hq : 0 < q) (h : (q + 1) ^ 2 / q ≤ wilsonLadder G n β N) :
    (q ^ 2 + 1) ^ 2 / q ^ 2 ≤ wilsonLadder G n β (2 * N) := by
  have ht := wilson_tick (G := G) (n := n) hβ hN hO
  have h1 : q + q⁻¹ ≤ wilsonLadder G n β N - 2 := by
    rw [pole_ladder hq.ne'] at h
    linarith
  have h0 : 0 ≤ q + q⁻¹ := by positivity
  have h2 : (q + q⁻¹) ^ 2 ≤ (wilsonLadder G n β N - 2) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h3 : (q ^ 2 + 1) ^ 2 / q ^ 2 = (q + q⁻¹) ^ 2 := by
    field_simp
  linarith

end Wilson

end YangMills.BlockAndCurve
