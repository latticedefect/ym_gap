import Mathlib
import YMGap.HurwitzOrder
import YMGap.Level167Curves

/-!
# The distance `N(π − 1)` as a number of points: curves over `𝔽₂`, `𝔽₄` and `𝔽₁₆₇` (2026-11-17)

Tom, on the list "Not done" of `QuaternionLadder.lean`: "chase this". This file is its third item: "`N(π − 1)` as
a number of points of a curve is not joined to `Level167Curves`". The other three are `HurwitzOrder.lean`.

## The statement being joined

For an elliptic curve over a field of `q` elements with Frobenius `π` in its endomorphism ring, `N(π) = q` and the
number of points is `N(π − 1) = q + 1 − tr π` (classical; not proved here). `QuaternionLadder.normSq_sub_one` and
`Hur.norm_sub_one` are that identity for a quaternion; `rotEnergy_eq_normSq` says it is the rotation energy
`q + 1 − 2√q cos θ` of the ladder; Hasse's bound `tr² ≤ 4q` is `Hur.tr_sq_le`.

Which quaternions. The Hurwitz order of `HurwitzOrder.lean` is the endomorphism ring of the supersingular curve
in characteristic two (Deuring; not proved here), so its half-steps of norm two are the Frobenius elements of
curves over `𝔽₂`. The fifteen curves of `Level167Curves.lean` have their endomorphisms in fifteen orders of
another quaternion algebra, of discriminant 167, which is not set up; for those the join is through the number of
points alone.

## What is here

`points W`: the number of solutions of the Weierstrass equation of `W` over a finite ring, plus one for the point
at infinity. Mathlib's `W.toAffine.Equation` is that equation (`equation_iff`).

**1. Over `𝔽₂`.** Five curves, all with discriminant `1` (`disc_two`):

| curve | points | trace `3 − points` |
|---|---|---|
| `E1`: `y² + y = x³ + x + 1` | 1 | 2 |
| `E2`: `y² + xy = x³ + x² + 1` | 2 | 1 |
| `E3`: `y² + y = x³` (Mathlib's `ofJ0`) | 3 | 0 |
| `E4`: `y² + xy = x³ + 1` | 4 | −1 |
| `E5`: `y² + y = x³ + x` | 5 | −2 |

(`points_two`.) `energy_range`: the rotation energy of the ladder at `q = 2` runs from `3 − 2√2` to `3 + 2√2`,
which lie in `(0, 1)` and `(5, 6)`: the integers it allows are `1, …, 5`, and each is the number of points of a
curve.

**`points_two_hurwitz`**: the Hurwitz half-steps of norm two have `N(α − 1)` equal to the number of points of
`E1`, `E3` or `E5`, for `6`, `12` and `6` of them. These are the three curves with `a₁ = 0` (the supersingular
ones); the traces `±1` of `E2` and `E4` do not occur among the half-steps (`Hur.count_two`). So the half-step
`1 + i`, at distance one from the identity and with trace `2` where the edge is `2√2`
(`QuaternionLadder.tr_lt_edge_of_norm_two`), has the trace of the curve with one point: `2` against `2√2` is
Hasse's bound at `q = 2`, attained as far as an integer can.

**2. Over `𝔽₄`: doubling the period is extending the field.** `F4`: the field of four elements, `ω² = ω + 1`
(`elts4`, `elts4_complete`). `points_four`: over `𝔽₄` the three curves have `5, 9, 5` points.
**`points_four_hurwitz`**: for a Hurwitz half-step `α` of norm two, `N(α² − 1)` is the number of points over `𝔽₄`
of the curve whose number of points over `𝔽₂` is `N(α − 1)`. In the variable of `TraceLadder.ladder_sq`: the
ladder value goes from `s` to `(s − 2)²`, the doubling of the trace route (`ladder_two_four`: `2 ↦ 0`, `0 ↦ 4`).

**3. Over `𝔽₁₆₇`: the classes `0` and `11` of `Level167Curves`.** `points_1728`, `points_0`: Mathlib's curves
`ofJ1728` (`y² = x³ + x`) and `ofJ0` (`y² + y = x³`) over `𝔽₁₆₇` have `168 = 167 + 1` points each, by the kernel
(27 889 pairs each). `j_1728`, `j_0`: their invariants are `ssJ167 0` and `ssJ167 11`, the invariants of the
classes `0` and `11` of the fifteen. `trace_167`: so the trace `q + 1 − points` is `0`, the ladder value is `0`,
the corner `i` of `(2,3,∞)`: `π² = −167`.

## What is and is not established

Exact: the numbers of points, the discriminants, the counts of half-steps, the invariants. (The two counts over `𝔽₁₆₇` are
proved without enumeration, for every field of the right size, in `SupersingularCounts.lean`.)

Classical and not proved here: that the number of points is `N(π − 1)` for a Frobenius `π` in the endomorphism
ring; that the Hurwitz order is the endomorphism ring of `E3` over the algebraic closure; that the curves of the
classes with invariant in `𝔽₁₆₇` are supersingular (the kernel count gives trace `0` for two of them, which is
what supersingular means at a prime above 3). What is proved is that the numbers agree.

Not established. The other nine classes with invariant in `𝔽₁₆₇` (a model and a count for each). The count over
`𝔽₁₆₇²`. The fifteen orders. Nothing about a gauge field. Not on a route.
-/

set_option autoImplicit false

namespace YangMills.FrobeniusPoints

open Finset WeierstrassCurve YangMills.HurwitzOrder LadderGap

/-- The number of points of a Weierstrass curve over a finite ring: the solutions of its equation, and the point
at infinity. -/
def points {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] (W : WeierstrassCurve F) : ℕ :=
  ((univ : Finset (F × F)).filter fun p =>
    p.2 ^ 2 + W.a₁ * p.1 * p.2 + W.a₃ * p.2 = p.1 ^ 3 + W.a₂ * p.1 ^ 2 + W.a₄ * p.1 + W.a₆).card + 1

/-- The equation counted by `points` is Mathlib's affine equation of the curve. -/
theorem equation_iff {F : Type*} [CommRing F] (W : WeierstrassCurve F) (x y : F) :
    W.toAffine.Equation x y ↔
      y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
  Affine.equation_iff x y

/-! ## 1. Over the field of two elements -/

/-- `y² + y = x³ + x + 1`. -/
def E1 : WeierstrassCurve (ZMod 2) := ⟨0, 0, 1, 1, 1⟩

/-- `y² + xy = x³ + x² + 1`. -/
def E2 : WeierstrassCurve (ZMod 2) := ⟨1, 1, 0, 0, 1⟩

/-- `y² + y = x³`. -/
def E3 : WeierstrassCurve (ZMod 2) := ofJ0 (ZMod 2)

/-- `y² + xy = x³ + 1`. -/
def E4 : WeierstrassCurve (ZMod 2) := ⟨1, 0, 0, 0, 1⟩

/-- `y² + y = x³ + x`. -/
def E5 : WeierstrassCurve (ZMod 2) := ⟨0, 0, 1, 1, 0⟩

/-- **The five curves over `𝔽₂` have `1, 2, 3, 4, 5` points.** -/
theorem points_two : [points E1, points E2, points E3, points E4, points E5] = [1, 2, 3, 4, 5] := by
  decide +kernel

/-- Each has discriminant `1`. -/
theorem disc_two : E1.Δ = 1 ∧ E2.Δ = 1 ∧ E3.Δ = 1 ∧ E4.Δ = 1 ∧ E5.Δ = 1 := by decide +kernel

/-- The rotation energy at `q = 2` runs over an interval whose integers are `1, …, 5`. -/
theorem energy_range :
    0 < rotEnergy 2 0 ∧ rotEnergy 2 0 < 1 ∧ 5 < rotEnergy 2 Real.pi ∧ rotEnergy 2 Real.pi < 6 := by
  have h1 := LadderBridge.two_lt_edge.1
  have h2 := LadderBridge.two_lt_edge.2
  have hpi : rotEnergy 2 Real.pi = 3 + 2 * √2 := by
    unfold rotEnergy
    rw [Real.cos_pi]
    ring
  rw [LadderBridge.rotEnergy_two_cusp, hpi]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **The distances `N(α − 1)` of the Hurwitz half-steps of norm two are the numbers of points of `E1`, `E3`,
`E5`**: for six, twelve and six of them. -/
theorem points_two_hurwitz :
    ((Hur.halfSteps 2).filter fun α => Hur.norm (Hur.sub α Hur.one) = (points E1 : ℤ)).length = 6 ∧
    ((Hur.halfSteps 2).filter fun α => Hur.norm (Hur.sub α Hur.one) = (points E3 : ℤ)).length = 12 ∧
    ((Hur.halfSteps 2).filter fun α => Hur.norm (Hur.sub α Hur.one) = (points E5 : ℤ)).length = 6 := by
  decide +kernel

/-! ## 2. Over the field of four elements: doubling the period -/

/-- The field of four elements: `ω² = ω + 1`. -/
abbrev F4 := QuadraticAlgebra (ZMod 2) 1 1

/-- Its four elements `0, 1, ω, ω + 1`. -/
def elts4 : List F4 := [⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩]

theorem elts4_complete (z : F4) : z ∈ elts4 := by
  obtain ⟨r, i⟩ := z
  fin_cases r <;> fin_cases i <;> decide

/-- The number of points over `𝔽₄` of the curve `y² + a₃ y = x³ + a₄ x + a₆`. -/
def points4 (a₃ a₄ a₆ : F4) : ℕ :=
  ((elts4.flatMap fun x => elts4.map fun y => (x, y)).filter fun p =>
    p.2 ^ 2 + a₃ * p.2 = p.1 ^ 3 + a₄ * p.1 + a₆).length + 1

/-- **Over `𝔽₄` the curves `E1`, `E3`, `E5` have `5, 9, 5` points.** -/
theorem points_four : [points4 1 1 1, points4 1 0 0, points4 1 1 0] = [5, 9, 5] := by decide +kernel

/-- **Doubling the period is extending the field**: for a Hurwitz half-step `α` of norm two, `N(α² − 1)` is the
number of points over `𝔽₄` of the curve whose number of points over `𝔽₂` is `N(α − 1)`. -/
theorem points_four_hurwitz :
    ∀ α ∈ Hur.halfSteps 2,
      (Hur.norm (Hur.sub α Hur.one) = (points E1 : ℤ) ∧
        Hur.norm (Hur.sub (Hur.mul α α) Hur.one) = (points4 1 1 1 : ℤ)) ∨
      (Hur.norm (Hur.sub α Hur.one) = (points E3 : ℤ) ∧
        Hur.norm (Hur.sub (Hur.mul α α) Hur.one) = (points4 1 0 0 : ℤ)) ∨
      (Hur.norm (Hur.sub α Hur.one) = (points E5 : ℤ) ∧
        Hur.norm (Hur.sub (Hur.mul α α) Hur.one) = (points4 1 1 0 : ℤ)) := by
  decide +kernel

/-- The ladder values under the doubling `s ↦ (s − 2)²`: the half-steps of trace `±2` (`s = 2`) go to `s = 0`,
those of trace `0` (`s = 0`) to `s = 4`. -/
theorem ladder_two_four : ((2 : ℝ) - 2) ^ 2 = 0 ∧ ((0 : ℝ) - 2) ^ 2 = 4 := by norm_num

/-! ## 3. Over the field of 167 elements: the classes 0 and 11 -/

instance unitTwo167 : Fact (IsUnit (2 : ZMod 167)) := ⟨isUnit_iff_ne_zero.mpr (by decide)⟩

instance unitThree167 : Fact (IsUnit (3 : ZMod 167)) := ⟨isUnit_iff_ne_zero.mpr (by decide)⟩

/-- **The curve `y² = x³ + x` over `𝔽₁₆₇` has `168` points.** -/
theorem points_1728 : points (ofJ1728 (ZMod 167)) = 167 + 1 := by decide +kernel

/-- **The curve `y² + y = x³` over `𝔽₁₆₇` has `168` points.** -/
theorem points_0 : points (ofJ0 (ZMod 167)) = 167 + 1 := by decide +kernel

/-- The invariant of `y² = x³ + x` is that of the class `0` of the fifteen. -/
theorem j_1728 : algebraMap (ZMod 167) Level167.F167 (ofJ1728 (ZMod 167)).j = Level167.ssJ167 0 := by
  rw [ofJ1728_j, Level167.ssJ167_zero, map_ofNat]

/-- The invariant of `y² + y = x³` is that of the class `11` of the fifteen. -/
theorem j_0 : algebraMap (ZMod 167) Level167.F167 (ofJ0 (ZMod 167)).j = Level167.ssJ167 11 := by
  rw [ofJ0_j, Level167.ssJ167_eleven, map_zero]

/-- **The trace `q + 1 − points` is zero for both**: the ladder value of their Frobenius is `0`, the corner `i`. -/
theorem trace_167 :
    (167 : ℤ) + 1 - (points (ofJ1728 (ZMod 167)) : ℤ) = 0 ∧
    (167 : ℤ) + 1 - (points (ofJ0 (ZMod 167)) : ℤ) = 0 := by
  rw [points_1728, points_0]
  norm_num

end YangMills.FrobeniusPoints

#print axioms YangMills.FrobeniusPoints.points_two
#print axioms YangMills.FrobeniusPoints.points_two_hurwitz
#print axioms YangMills.FrobeniusPoints.points_four_hurwitz
#print axioms YangMills.FrobeniusPoints.points_1728
#print axioms YangMills.FrobeniusPoints.points_0
#print axioms YangMills.FrobeniusPoints.j_1728
#print axioms YangMills.FrobeniusPoints.j_0
#print axioms YangMills.FrobeniusPoints.energy_range
