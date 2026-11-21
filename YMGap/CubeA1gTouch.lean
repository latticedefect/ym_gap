import YMGap.CubeA1gBraid
import YMGap.LadderBridge

/-!
# The cube-fixed pair as a Kerr hole: its ergospheres touch at the rapidity, and the propagator is that touch (2026-11-21)

## Where this comes from

Tom, 2026-11-21: "eginevalues"; "is that the propigator?"; "we are dealing with qcd here.."; "take a look at RHlean
with the two erosphere touching"; "yeah go for it".

rh-lean, read for this (read-only): `intake/raw/plans_2026-11-07/kerr_complex_time` (`ergo_mirror`, `ergo_touch`,
`foldKerr_touch`, `golden_touch`, `inner_rate`; Tom there: "the corner is where the two ergosphere touch propagate the
flip") and `plans_2026-11-16/shell_ladder` (`TouchStep`: `touch D = ½ log(r₊/r₋)`, `frequency_eq_touch`). The two
ergosurfaces `M ± √(M² − a² cos² θ)` add to `2M`, the flip `r ↦ 2M − r` exchanges them, they never meet at a real angle,
and they touch at the imaginary angle `θ = iy`, `y = ½ log(r₊/r₋)`, where `a cosh y = M`: both at `r = M`, the fixed
point of the flip.

Already in this folder, for a pair of eigenvalues of the step: `KerrOrbits` (two eigenvalues are two horizons,
`2M = x + y`, `a² = xy`, `a/M = 1/cosh τ`, `τ` half the gap times the period), `HorizonFlip` (the outer horizon is the
vacuum, the inner the first excited state; `ergo_touch` at its numbers), `SurfaceGravity`, `LadderBridge.ladder_pow`.
Not yet written: the cube-fixed pair `ZA(N)`, `ZA(2N)` of the open step (`CubeA1g.A1gRungAt`) in these terms.

## What is here

* `ergoOut`, `ergoIn` (the two ergosurfaces for a mass, a spin squared and the cosine of the polar angle),
  `ergo_mirror`, `ergo_flip`, `ergo_touch_of`: they add to `2M`, the flip exchanges them, and where `M² = a² C²` both
  are at `M`.
* **The Kerr hole of the cube-fixed pair**: mass `massA = ZA(N)/2` (half the trace), spin squared `OA(N)` (the odd
  trace of two copies, `CubeA1gBraid.OA`); `massA_sq`: `M²/a² = sA/4`.
* **`ergoA_touch`**: if `sA(N) = 4 cosh² y`, the ergospheres of that hole touch at the imaginary angle `iy`.
  **`exists_touch`**: such a `y ≥ 0` exists as soon as `sA(N) ≥ 4` (the hole is not over-spun: the vacuum holds at
  least half of the trace).
* **`pair_touch`**, **`pair_propagator`**: for two levels `x, y` the touch angle is half the gap times the period,
  `N (log x − log y)/2`, and **`(y/x)ᴺ = e^{−2·touch}`**: the propagator of the excited level over the period is the
  exponential of minus twice the touch angle.
* **`rung_iff_touch`**: at one lattice and one period, the inequality of `A1gRungAt` is
  `cosh² y / cosh² 2y < ρᴺ`, `y` the touch angle.
* `braid_eq_cosh`: `braid m = 2 cosh(2 m log φ)`; **`ladder_iff_touch`**: the pair lies above the rung `m` of the braid
  ladder iff its touch angle is at least `m log φ`, `m` golden touches (rh-lean's `golden_touch`: `y = log φ`).
* `A1gTouchAt C o`: a constant `c > 0` such that at all large lattices some period `N` has a touch angle at least
  `(c · a N + 2) log φ`; **`a1gRungAt_of_touch`**: it gives the open step.

## What it is

The open step in the words of the touching ergospheres: **the touch angle of the cube-fixed pair grows at least
linearly in physical time**. A restatement (through `CubeA1gBraid.a1gRungAt_of_ladder`), not a weakening: nothing here
bounds the touch angle of their kernel from below. The exponent is not fixed: `c` is the number of golden touches per
unit of physical time and is what is open.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.CubeSkeleton

open YangMills.GoldenCubeGap YangMills.BraidLadder YangMills.BraidTime YangMills.H4Fold YangMills.KerrOrbits
open YM YM.Lattice YM.Slice Filter
open scoped goldenRatio Topology

/-! ## The two ergosurfaces -/

/-- The outer ergosurface for the mass `M`, the spin squared `a2` and the cosine `C` of the polar angle. -/
def ergoOut (M a2 C : ℝ) : ℝ := M + Real.sqrt (M ^ 2 - a2 * C ^ 2)

/-- The inner ergosurface. -/
def ergoIn (M a2 C : ℝ) : ℝ := M - Real.sqrt (M ^ 2 - a2 * C ^ 2)

/-- The two ergosurfaces add to `2M`. -/
lemma ergo_mirror (M a2 C : ℝ) : ergoOut M a2 C + ergoIn M a2 C = 2 * M := by
  unfold ergoOut ergoIn
  ring

/-- The flip `r ↦ 2M − r` exchanges them. -/
lemma ergo_flip (M a2 C : ℝ) : 2 * M - ergoOut M a2 C = ergoIn M a2 C := by
  unfold ergoOut ergoIn
  ring

/-- **Where `M² = a² C²` the two ergosurfaces touch, at the fixed point `r = M` of the flip.** For a real angle
`C = cos θ ≤ 1` this needs `a ≥ M`; at the imaginary angle `θ = iy`, `C = cosh y`. -/
lemma ergo_touch_of {M a2 C : ℝ} (h : M ^ 2 = a2 * C ^ 2) : ergoOut M a2 C = M ∧ ergoIn M a2 C = M := by
  unfold ergoOut ergoIn
  rw [h, sub_self, Real.sqrt_zero]
  simp

/-! ## Two levels: the touch angle is half the gap times the period, and the propagator is the touch -/

/-- **Two levels `x, y`**: the ladder value of the pair at the period `N` is `4 cosh²` of `N (log x − log y)/2`. -/
theorem pair_touch {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (N : ℕ) :
    ladder (x ^ N) (y ^ N) = 4 * Real.cosh (N * ((Real.log x - Real.log y) / 2)) ^ 2 :=
  LadderBridge.ladder_pow hx hy N

/-- **The propagator is the touch**: the weight of the excited level over the period, relative to the vacuum, is
`e^{−2y}`, `y = N (log x − log y)/2` the touch angle. -/
theorem pair_propagator {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (N : ℕ) :
    (y / x) ^ N = Real.exp (-(2 * (N * ((Real.log x - Real.log y) / 2)))) := by
  rw [show -(2 * ((N : ℝ) * ((Real.log x - Real.log y) / 2))) = (N : ℝ) * (Real.log y - Real.log x) by ring,
    Real.exp_nat_mul, Real.exp_sub, Real.exp_log hy, Real.exp_log hx]

/-- `braid m = 2 cosh(2 m log φ)`. -/
lemma braid_eq_cosh (m : ℕ) : (braid m : ℝ) = 2 * Real.cosh (2 * (m * Real.log φ)) := by
  have hφ : (0 : ℝ) < φ := Real.goldenRatio_pos
  have e1 : Real.exp (2 * (m * Real.log φ)) = φ ^ (2 * m) := by
    rw [show 2 * ((m : ℝ) * Real.log φ) = ((2 * m : ℕ) : ℝ) * Real.log φ by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log hφ]
  have e2 : Real.exp (-(2 * (m * Real.log φ))) = ϕ ^ (2 * m) := by
    rw [Real.exp_neg, e1, ϕ_eq_inv, inv_pow]
  rw [← phi_ladder m, Real.cosh_eq, e1, e2]
  ring

/-! ## The cube-fixed pair -/

section pair

variable {G : YM.Gauge} {n : YM.Lattice.Side}

/-- **The mass of the Kerr hole of the cube-fixed pair**: half the trace `ZA(N)`. Its spin squared is the odd trace
`OA(N)` of two copies. -/
def massA (β : ℝ) (N : ℕ) : ℝ := (ZA (G := G) (n := n) β N).re / 2

/-- `M²/a² = sA/4`. -/
lemma massA_sq (β : ℝ) (N : ℕ) (hO : 0 < OA (G := G) (n := n) β N) :
    massA (G := G) (n := n) β N ^ 2 = OA (G := G) (n := n) β N * (sA (G := G) (n := n) β N / 4) := by
  have hne := hO.ne'
  unfold massA sA
  field_simp
  ring

/-- **The ergospheres of the cube-fixed pair touch at the imaginary angle `iy`**, `sA(N) = 4 cosh² y`. -/
theorem ergoA_touch (β : ℝ) (N : ℕ) (hO : 0 < OA (G := G) (n := n) β N) {y : ℝ}
    (hy : sA (G := G) (n := n) β N = 4 * Real.cosh y ^ 2) :
    ergoOut (massA (G := G) (n := n) β N) (OA (G := G) (n := n) β N) (Real.cosh y) = massA (G := G) (n := n) β N ∧
      ergoIn (massA (G := G) (n := n) β N) (OA (G := G) (n := n) β N) (Real.cosh y) = massA (G := G) (n := n) β N := by
  apply ergo_touch_of
  rw [massA_sq β N hO, hy]
  ring

/-- **A touch angle exists when the hole is not over-spun**, `sA(N) ≥ 4`. -/
theorem exists_touch (β : ℝ) (N : ℕ) (h4 : 4 ≤ sA (G := G) (n := n) β N) :
    ∃ y : ℝ, 0 ≤ y ∧ sA (G := G) (n := n) β N = 4 * Real.cosh y ^ 2 := by
  have hu : 1 ≤ Real.sqrt (sA (G := G) (n := n) β N) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), one_mul]
    calc (2 : ℝ) = Real.sqrt 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt (sA (G := G) (n := n) β N) := Real.sqrt_le_sqrt h4
  refine ⟨Real.arcosh (Real.sqrt (sA (G := G) (n := n) β N) / 2), Real.arcosh_nonneg hu, ?_⟩
  rw [Real.cosh_arcosh hu, div_pow, Real.sq_sqrt (by linarith)]
  ring

lemma sA_sub_two_touch (β : ℝ) (N : ℕ) {y : ℝ} (hy : sA (G := G) (n := n) β N = 4 * Real.cosh y ^ 2) :
    sA (G := G) (n := n) β N - 2 = 2 * Real.cosh (2 * y) := by
  rw [hy, Real.cosh_two_mul, Real.cosh_sq y]
  ring

/-- **The inequality of `A1gRungAt` in the touch angle**: `cosh² y / cosh² 2y < ρᴺ`. -/
theorem rung_iff_touch (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) (hO : 0 < OA (G := G) (n := n) β N) {y : ℝ}
    (hy : sA (G := G) (n := n) β N = 4 * Real.cosh y ^ 2) (ρ : ℝ) :
    ((ZA (G := G) (n := n) β N).re ^ 2 - (ZA (G := G) (n := n) β (2 * N)).re) * (ZA (G := G) (n := n) β N).re ^ 2
        < 2 * ρ ^ N * (ZA (G := G) (n := n) β (2 * N)).re ^ 2 ↔
      Real.cosh y ^ 2 / Real.cosh (2 * y) ^ 2 < ρ ^ N := by
  rw [rung_iff_ladder β hβ hN hO ρ, sA_sub_two_touch β N hy, hy]
  have hc : 0 < Real.cosh (2 * y) := Real.cosh_pos _
  have e : 2 * (4 * Real.cosh y ^ 2) / (2 * Real.cosh (2 * y)) ^ 2
      = 2 * (Real.cosh y ^ 2 / Real.cosh (2 * y) ^ 2) := by
    field_simp
    ring
  rw [e]
  constructor <;> intro h <;> linarith

/-- **Above the rung `m` of the braid ladder iff the touch angle is at least `m` golden touches.** -/
theorem ladder_iff_touch (β : ℝ) (N : ℕ) {y : ℝ} (hy0 : 0 ≤ y)
    (hy : sA (G := G) (n := n) β N = 4 * Real.cosh y ^ 2) (m : ℕ) :
    (braid m : ℝ) ≤ sA (G := G) (n := n) β N - 2 ↔ m * Real.log φ ≤ y := by
  rw [sA_sub_two_touch β N hy, braid_eq_cosh]
  have hm : 0 ≤ (m : ℝ) * Real.log φ := mul_nonneg (Nat.cast_nonneg m) log_φ_pos.le
  have h2m : 0 ≤ 2 * ((m : ℝ) * Real.log φ) := mul_nonneg (by norm_num) hm
  have h2y : 0 ≤ 2 * y := mul_nonneg (by norm_num) hy0
  constructor
  · intro h
    have h' : Real.cosh (2 * (m * Real.log φ)) ≤ Real.cosh (2 * y) := by linarith
    have h'' := Real.cosh_le_cosh.mp h'
    rw [abs_of_nonneg h2m, abs_of_nonneg h2y] at h''
    linarith
  · intro h
    have h' : Real.cosh (2 * (m * Real.log φ)) ≤ Real.cosh (2 * y) :=
      Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg h2m, abs_of_nonneg h2y]; linarith)
    linarith

end pair

/-! ## Along a family -/

/-- **The touch angle grows linearly in physical time along a family**: a constant `c > 0` such that at all large
lattices some period `N > 0` has a touch angle `y ≥ (c · a N + 2) log φ`. -/
def A1gTouchAt {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in o.fuse, ∃ N : ℕ, 0 < N ∧ ∃ y : ℝ, 0 ≤ y ∧
    sA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) N = 4 * Real.cosh y ^ 2 ∧
    (c * C.S.a x.1 * N + 2) * Real.log φ ≤ y

/-- **The open step from the touch**: if the touch angle of the cube-fixed pair grows at least linearly in physical
time, `A1gRungAt C o`. -/
theorem a1gRungAt_of_touch {g : GaugeGroup} (C : YM.Family g.core) (hm : C.Makes) (o : YM.Extraction.Order)
    (h : A1gTouchAt C o) : A1gRungAt C o := by
  obtain ⟨c, hc, hev⟩ := h
  refine a1gRungAt_of_ladder C hm o ⟨c, hc, ?_⟩
  filter_upwards [hev] with x hx
  obtain ⟨N, hN, y, hy0, hys, hyl⟩ := hx
  have ht0 : 0 ≤ c * C.S.a x.1 * N + 1 := by
    have := (C.S.a_pos x.1).le
    positivity
  refine ⟨N, hN, ⌈c * C.S.a x.1 * N + 1⌉₊, Nat.le_ceil _, ?_⟩
  refine (ladder_iff_touch _ N hy0 hys _).mpr ?_
  have hceil : (⌈c * C.S.a x.1 * N + 1⌉₊ : ℝ) ≤ c * C.S.a x.1 * N + 2 := by
    have := (Nat.ceil_lt_add_one ht0).le
    linarith
  exact (mul_le_mul_of_nonneg_right hceil log_φ_pos.le).trans hyl

end YangMills.CubeSkeleton
