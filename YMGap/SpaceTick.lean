import YMGap.CubicRoute

/-!
# The tick for any transfer kernel, and along every axis of their lattice (2026-11-18)

Tom, 2026-11-18, to "Build the tick in a space direction next?": "Yes, build it".

## What was asked and what the record says it needs

`BlockAndCurve.lean` proved the tick of the half-step clock on their kernel for the time period:
`O(2N) ≤ O(N)²` for the odd trace, `(s(N) − 2)² ≤ s(2N)` for the ladder value. `HalfStepClock.lean` (the chain,
item 3) and the plan's row T6 say what a space direction needs: the Wilson partition functions on tori with unequal
periods, and a transfer operator along a space direction of such a torus. Their lattice is cubic by construction:
`YM.Lattice.Site n = Four (ZMod n)`, one modulus for the four axes (`YM/Lattice/Site.lean`). The one period that can
differ is the one their transfer kernel is iterated along (`SliceGaussLaw.periodZ a β N`, for any axis `a`).

## What is here

**1. The tick for any transfer kernel.** For a compact metric space `X` with a finite measure and a continuous
positive kernel `T` whose cyclic integrals `Z(N) = closed μ (replicate N T)` are positive (their abstract setting,
`YM.TimeKernel`, with `SliceGaussLaw.eventually_spectrum` and `quadZ_tendsto`):

* **`odd_double_le`**: `O(2N) ≤ O(N)²`, `O(N) = (Z(N)² − Z(2N))/2`.
* `odd_nonneg`, `dfc_nonneg`: the odd trace and the defect `D(N) = 2 log Z(N) − log Z(2N)` are nonnegative.
* **`dfc_double_le`**: `D(N) ≤ 1/4` gives `D(2N) ≤ 4 D(N)²`, with the threshold included.
  `SliceDoubling.closed_defect_double_le` has it for `D(N) < 1/4`; at `D(N) = 1/4` the odd trace gives
  `D(2N) ≤ 1/4`, which is the claim there. `TraceDoublingFour.Positivity` asks for the threshold included.
* **`lineL`, `lineL_nonneg`, `lineL_sq`**: the line `N ↦ log Z(N)` (zero at `N = 0`) has the two properties of
  `TraceDoublingFour.Positivity` in its direction, at every `N`.

So for a space direction there is no analysis left: any construction that writes the partition function of a torus
as the cyclic integral of a continuous positive kernel along one of its directions gets the tick and the positivity
in that direction from this section.

**2. Along every axis of their lattice.** With `a` any of the four axes, on the torus whose period along `a` is
`N` and whose other three periods are the side `n`, at every `β ≥ 0`:

* **`axisOdd_double_le`**, **`axis_tick`**: `O_a(2N) ≤ O_a(N)²` and `(s_a(N) − 2)² ≤ s_a(2N)`.
* **`axis_defect_double_le`**: the defect along `a` squares from `D ≤ 1/4`, the threshold included.

`BlockAndCurve.wilson_tick` is the case `a = YM.timeAxis`. A space axis of their lattice ticks as the time axis
does.

## What is not here

The tori the plan's T6 asks for: two different space periods, for instance `(2n, 2n, n, n)`. Of the sixteen boxes
with periods in `{n, 2n}`, the ten with no, one, three or four doubled directions are tori of part 2; the six with
two doubled directions are not on their lattice. The box recursion (`TraceDoublingFour.delta_iterate`) passes
through them, and no assignment of values to them from the others can stand in: positivity through `(2n, 2n, n, n)`
asks `log Z(2n, 2n, 2n, n) ≤ 4 log Z(2n, n, n, n)` of their partition functions, which is a statement about a
transfer step on a cross-section that is not cubic. Building them is lattice code with periods `x : Four ℕ+`: sites,
links, the Haar product, the Wilson energy, the layering along an axis with its kernel (their `YM/Slice`, 1,946
lines, and `YM/Cells`), the identity between the cyclic integral and the lattice partition function, and the
symmetry under permutations of the periods. With that and part 1, `CubicRoute.CubicExtension` follows by
`cubicExtension_of_time`. Not started here (since: `TorusExtension`: the tori with four periods
(`TorusLattice`, `TorusExtension.torusL`), and `CubicRoute.CubicExtension` for them,
`TorusExtension.torus_cubicExtension`, with no symmetry under permutations of the periods used).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.SpaceTick

open MeasureTheory Measure Filter Function
open YM YM.Lattice YM.Wilson YM.Slice YM.Slice.Time YM.TimeKernel YM.Analysis
open YangMills.SliceGaussLaw YangMills.SliceDoubling YangMills.TraceConcentration
open YangMills.EvenOddTrace YangMills.TraceLadder YangMills.CubicClock
open scoped Topology BigOperators ComplexOrder

/-! ### Any transfer kernel -/

section Kernel

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  [MetricSpace X] [BorelSpace X] [CompactSpace X] [SecondCountableTopology X]

/-- The cyclic integral of `N` copies of the kernel. -/
def Zc (T : K X) (N : ℕ) : ℝ := (closed μ (List.replicate N T)).re

/-- The odd trace: `(Z(N)² − Z(2N))/2`. -/
def odd (T : K X) (N : ℕ) : ℝ := (Zc μ T N ^ 2 - Zc μ T (2 * N)) / 2

/-- The defect of doubling the period: `2 log Z(N) − log Z(2N)`. -/
def dfc (T : K X) (N : ℕ) : ℝ := 2 * Real.log (Zc μ T N) - Real.log (Zc μ T (2 * N))

variable {μ}

/-- **The odd trace of a positive kernel**: `O(2N) ≤ O(N)²`. -/
theorem odd_double_le (T : K X) (h : NNKernel T) (hT : Continuous (uncurry T))
    (hpos : ∀ M, 0 < M → 0 < Zc μ T M) {N : ℕ} (hN : 0 < N) :
    odd μ T (2 * N) ≤ odd μ T N ^ 2 := by
  have hne : closed μ (List.replicate N T) ≠ 0 := fun h0 => by
    have := hpos N hN
    unfold Zc at this
    rw [h0] at this
    simp at this
  have hS := eventually_spectrum μ T h hT hN hne
  have ht : ∀ M, 0 < M → Tendsto (fun k => (quadZ μ T h k M ^ 2 - quadZ μ T h k (2 * M)) / 2) atTop
      (𝓝 (odd μ T M)) := fun M hM =>
    (((quadZ_tendsto μ T h hT hM).pow 2).sub (quadZ_tendsto μ T h hT (by omega))).div_const 2
  refine le_of_tendsto_of_tendsto (ht (2 * N) (by omega)) ((ht N hN).pow 2) ?_
  filter_upwards [hS] with k hSk
  obtain ⟨S, hZ⟩ := hSk
  have hd := oddTr_double_le S N
  simp only [oddTr_def, hZ] at hd
  exact hd

theorem odd_nonneg (T : K X) (h : NNKernel T) (hT : Continuous (uncurry T)) {N : ℕ} (hN : 0 < N) :
    0 ≤ odd μ T N := by
  have := closed_replicate_double_le μ T h hT hN
  unfold odd Zc
  linarith

theorem dfc_nonneg (T : K X) (h : NNKernel T) (hT : Continuous (uncurry T))
    (hpos : ∀ M, 0 < M → 0 < Zc μ T M) {N : ℕ} (hN : 0 < N) : 0 ≤ dfc μ T N := by
  have hle : Zc μ T (2 * N) ≤ Zc μ T N ^ 2 := closed_replicate_double_le μ T h hT hN
  have hl := Real.log_le_log (hpos (2 * N) (by omega)) hle
  rw [Real.log_pow, Nat.cast_ofNat] at hl
  unfold dfc
  linarith

/-- **The defect squares when the period is doubled, the threshold included**: `D(N) ≤ 1/4` gives
`D(2N) ≤ 4 D(N)²`. -/
theorem dfc_double_le (T : K X) (h : NNKernel T) (hT : Continuous (uncurry T))
    (hpos : ∀ M, 0 < M → 0 < Zc μ T M) {N : ℕ} (hN : 0 < N) (hD : dfc μ T N ≤ 1 / 4) :
    dfc μ T (2 * N) ≤ 4 * dfc μ T N ^ 2 := by
  rcases hD.lt_or_eq with hlt | heq
  · exact closed_defect_double_le μ T h hT hpos hN hlt
  · rw [heq]
    norm_num
    by_contra hcon
    rw [not_le] at hcon
    -- the three cyclic integrals
    have h1 := hpos N hN
    have h2 := hpos (2 * N) (by omega)
    have h4 := hpos (2 * (2 * N)) (by omega)
    set Z1 := Zc μ T N with hZ1
    set Z2 := Zc μ T (2 * N) with hZ2
    set Z4 := Zc μ T (2 * (2 * N)) with hZ4
    set t := Real.exp (-(1 / 4 : ℝ)) with ht
    have ht0 : 0 < t := Real.exp_pos _
    have ht34 : 3 / 4 ≤ t := by
      have := Real.add_one_le_exp (-(1 / 4 : ℝ))
      rw [ht]
      linarith
    have ht1 : t < 1 := by
      have := Real.exp_lt_exp.mpr (show (-(1 / 4 : ℝ)) < 0 by norm_num)
      rw [Real.exp_zero] at this
      exact this
    -- `Z2 = Z1² t`
    have e2 : Z2 = Z1 ^ 2 * t := by
      have hl : Real.log Z2 = Real.log (Z1 ^ 2 * t) := by
        rw [Real.log_mul (pow_pos h1 2).ne' ht0.ne', Real.log_pow, Nat.cast_ofNat, ht, Real.log_exp]
        unfold dfc at heq
        linarith
      calc Z2 = Real.exp (Real.log Z2) := (Real.exp_log h2).symm
        _ = Real.exp (Real.log (Z1 ^ 2 * t)) := by rw [hl]
        _ = Z1 ^ 2 * t := Real.exp_log (by positivity)
    -- `Z4 < Z2² t`
    have e4 : Z4 < Z2 ^ 2 * t := by
      have hl : Real.log Z4 < Real.log (Z2 ^ 2 * t) := by
        rw [Real.log_mul (pow_pos h2 2).ne' ht0.ne', Real.log_pow, Nat.cast_ofNat, ht, Real.log_exp]
        unfold dfc at hcon
        linarith
      exact (Real.log_lt_log_iff h4 (by positivity)).mp hl
    -- the odd trace
    have hodd := odd_double_le T h hT hpos hN
    unfold odd at hodd
    have hsharp : Z2 ^ 2 - Z4 ≤ (Z1 ^ 2 - Z2) ^ 2 / 2 := by nlinarith
    have hA : Z2 ^ 2 * (1 - t) < (Z1 ^ 2 - Z2) ^ 2 / 2 := by nlinarith
    rw [e2] at hA
    have hw : 0 < (Z1 ^ 2) ^ 2 := by positivity
    have hB : (Z1 ^ 2) ^ 2 * (t ^ 2 * (1 - t) - (1 - t) ^ 2 / 2) < 0 := by nlinarith
    have hC : 0 ≤ t ^ 2 * (1 - t) - (1 - t) ^ 2 / 2 := by nlinarith
    nlinarith [mul_nonneg hw.le hC]

/-- **The line of a transfer kernel**: `log Z(N)`, and `0` at the period `0`. -/
def lineL (μ : Measure X) (T : K X) (N : ℕ) : ℝ := if N = 0 then 0 else Real.log (Zc μ T N)

/-- The defect of the line is nonnegative at every period. -/
theorem lineL_nonneg (T : K X) (h : NNKernel T) (hT : Continuous (uncurry T))
    (hpos : ∀ M, 0 < M → 0 < Zc μ T M) (N : ℕ) : 0 ≤ 2 * lineL μ T N - lineL μ T (2 * N) := by
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    simp [lineL]
  · have h2 : 2 * N ≠ 0 := by omega
    unfold lineL
    rw [if_neg hN.ne', if_neg h2]
    exact dfc_nonneg T h hT hpos hN

/-- The defect of the line squares at every period, from `1/4` down. -/
theorem lineL_sq (T : K X) (h : NNKernel T) (hT : Continuous (uncurry T))
    (hpos : ∀ M, 0 < M → 0 < Zc μ T M) (N : ℕ)
    (hD : 2 * lineL μ T N - lineL μ T (2 * N) ≤ 1 / 4) :
    2 * lineL μ T (2 * N) - lineL μ T (2 * (2 * N)) ≤ 4 * (2 * lineL μ T N - lineL μ T (2 * N)) ^ 2 := by
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    simp [lineL]
  · have h2 : 2 * N ≠ 0 := by omega
    have h4 : 2 * (2 * N) ≠ 0 := by omega
    unfold lineL at hD ⊢
    rw [if_neg hN.ne', if_neg h2] at hD
    rw [if_neg hN.ne', if_neg h2, if_neg h4]
    exact dfc_double_le T h hT hpos hN hD

end Kernel

/-! ### Along every axis of their lattice -/

section Wilson

variable {G : Gauge} {n : Side} (a : Axis)

/-- The odd trace of the Wilson partition functions along the axis `a`: `(Z(N)² − Z(2N))/2`, `Z(N)` the partition
function of the torus with period `N` along `a` and side `n` in the other three directions. -/
def axisOdd (G : Gauge) (n : Side) (β : ℝ) (N : ℕ) : ℝ :=
  ((periodZ (G := G) (n := n) a β N).re ^ 2 - (periodZ (G := G) (n := n) a β (2 * N)).re) / 2

/-- The ladder value along the axis `a`: `Z(N)²/O(N)`. -/
def axisLadder (G : Gauge) (n : Side) (β : ℝ) (N : ℕ) : ℝ :=
  (periodZ (G := G) (n := n) a β N).re ^ 2 / axisOdd a G n β N

open scoped Matrix.Norms.Frobenius in
/-- **The odd trace along any axis**: `O_a(2N) ≤ O_a(N)²`, at every `β ≥ 0`. -/
theorem axisOdd_double_le (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) :
    axisOdd a G n β (2 * N) ≤ axisOdd a G n β N ^ 2 := by
  letI : @BorelSpace (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := instBorelSpaceLeaf _
  letI : @SecondCountableTopology (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace := instSecondCountableTopologyLeaf _
  letI : @CompactSpace (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (Leaf G a n))
  exact odd_double_le (μ := trans n G a) _ (step_positive a hβ) (heat_cont a β)
    (fun M hM => periodZ_pos (G := G) (n := n) a β hβ hM) hN

theorem axisOdd_nonneg (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) : 0 ≤ axisOdd a G n β N := by
  have := periodZ_double_le (G := G) (n := n) a β hβ hN
  unfold axisOdd
  linarith

/-- **The tick along any axis**: `(s_a(N) − 2)² ≤ s_a(2N)`. For `a = YM.timeAxis` this is
`BlockAndCurve.wilson_tick`. -/
theorem axis_tick (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) (hO : 0 < axisOdd a G n β (2 * N)) :
    (axisLadder a G n β N - 2) ^ 2 ≤ axisLadder a G n β (2 * N) := by
  have hle := axisOdd_double_le (G := G) (n := n) a β hβ hN
  have h0 := axisOdd_nonneg (G := G) (n := n) a β hβ hN
  have hO1 : 0 < axisOdd a G n β N := by
    rcases h0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hle
      norm_num at hle
      linarith
  have hsub : axisLadder a G n β N - 2
      = (periodZ (G := G) (n := n) a β (2 * N)).re / axisOdd a G n β N := by
    unfold axisLadder
    rw [eq_div_iff hO1.ne', sub_mul, div_mul_cancel₀ _ hO1.ne']
    unfold axisOdd
    ring
  rw [hsub, div_pow]
  show _ ≤ (periodZ (G := G) (n := n) a β (2 * N)).re ^ 2 / axisOdd a G n β (2 * N)
  exact div_le_div_of_nonneg_left (sq_nonneg _) hO hle

open scoped Matrix.Norms.Frobenius in
/-- **The defect along any axis squares, the threshold included**: `D_a(N) ≤ 1/4` gives `D_a(2N) ≤ 4 D_a(N)²`. -/
theorem axis_defect_double_le (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N)
    (hD : SliceDoubling.defect (G := G) (n := n) a β N ≤ 1 / 4) :
    SliceDoubling.defect (G := G) (n := n) a β (2 * N)
      ≤ 4 * SliceDoubling.defect (G := G) (n := n) a β N ^ 2 := by
  letI : @BorelSpace (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := instBorelSpaceLeaf _
  letI : @SecondCountableTopology (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace := instSecondCountableTopologyLeaf _
  letI : @CompactSpace (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (Leaf G a n))
  exact dfc_double_le (μ := trans n G a) _ (step_positive a hβ) (heat_cont a β)
    (fun M hM => periodZ_pos (G := G) (n := n) a β hβ hM) hN hD

end Wilson

end YangMills.SpaceTick
