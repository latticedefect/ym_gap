import Mathlib
import YMGap.HurwitzOrder
import YMGap.HorizonFlip

/-!
# The half-step of the torus is the clock (2026-11-17)

Tom, on what closes the Yang–Mills statement: "don't we have A and B done on the torus"; "we know how the torus
moves its all documented in RH lean.. the half step of the torus is the clock"; "it does 12-6 and doubles"; "Yes,
write and test". (A and B are the two readings of `ClassClock.lean`: the half-step as the time step, and as the
blocking step.)

## The record this stands on

rh-lean, read for this (it cannot be imported: another pin):

* `intake/raw/plans_2026-10-31/thermo_47/NOTES.md` with `Jitter.lean`, `Packing.lean`, `Core.lean`, `Tower.lean`.
  How the torus moves: the family of forms `x² + t·xy + y²`, `t = 2cos θ`, discriminant `t² − 4`: the square
  lattice at `t = 0`, the hexagonal one at `t = 1`, the degenerate one at `t = 2`; for `t` from `0` to `2` it runs
  along the boundary of the modular fundamental domain, the arc from `i` to `ρ` and then the line from `ρ` to the
  cusp (`second_half`). The first shell of the face-centred cubic lattice is the cuboctahedron, 12 points
  (`D3_min_eq_cuboct`); at the octahedral end "6 vectors, each doubled = 12 points". Beyond the cusp the clock:
  `a_{2e} = a_e² − 2` exactly for the normalised power sums (`photonNorm_doubling`), `P_e² = P_{2e} + 2ℓᵉ` in the
  tower (`Pop_sq`); the orbit `3, 7, 47, 2207`.
* `plans_2026-11-11/e8_4d` (`FourD.lean`: `24 σ₁(n)` Hurwitz quaternions of odd norm `n`; the 24 units are
  isotropic to degree four) and `plans_2026-11-11/hurwitz_wilson` (a Wilson term on the Hurwitz lattice and the
  positivity of its crossing weight). Their own last lines: no link from the gap on the classes to a transfer
  matrix of a four-dimensional gauge theory; no measure on a Hurwitz torus.

In this folder: `HorizonFlip.lean` (`shell`: the shells of the face-centred cubic lattice, `12, 6, 24, 12`, the
fourth twice the first), `HurwitzOrder.lean` (the half-steps of norm two by trace: `6, 0, 12, 0, 6`),
`LadderBridge.lean`, `TraceLadder.lean` (the ladder value, the corners, the walls of the table).

## What is here

**1. "12–6 and doubles."** For a Hurwitz quaternion `a ω + b i + c j + d k`, `imag2` is twice its imaginary part.

* **`trace_zero_cuboctahedron`**: the twelve half-steps of norm two and trace `0` have, as twice their imaginary
  parts, the twelve points of `HorizonFlip.shell 8`: the first shell of the face-centred cubic lattice (the
  cuboctahedron), doubled (`HorizonFlip.shell_eight_eq_two_mul`).
* **`trace_two_octahedron`**: the six of trace `2` and the six of trace `−2` each have, as twice their imaginary
  parts, the six points of `HorizonFlip.shell 4`: the second shell (the octahedron). Each point of the octahedron
  occurs twice, once for each sign of the real part: `12 = 6 + 6`.

**2. Two half-steps double the torus and turn it a quarter turn.** On the integer quaternions of `HalfBlock`, with
`α = 1 + i`:

* `halfStep_eq`: `α x = (x₀ − x₁, x₀ + x₁, x₂ − x₃, x₂ + x₃)`. **`mem_halfStep_iff`**: the sublattice `α ℤ⁴` is
  `x₀ ≡ x₁`, `x₂ ≡ x₃ (mod 2)`. `halfStep_generators`: it is generated over `2ℤ⁴` by the two diagonal
  half-translations `(1, 1, 0, 0)` and `(0, 0, 1, 1)`: the half-step torus is the doubled torus divided by those two
  translations.
* **`two_halfSteps`**: `α (α x) = 2 · (quarter x)`, with `quarter x = (−x₁, x₀, −x₃, x₂)`, the quarter turn that
  exchanges the first axis with the second and the third with the fourth (`quarter_normSq`, `quarter_quarter`).
  `four_halfSteps`: `α⁴ x = −4x`. `eight_halfSteps`: `α⁸ x = 16x`: the clock has eight ticks.
* At norm three: `Hur.onePlusOmega_cube` is `(1 + ω)³ = 3(i + j + k)`, and `diag_sq` is `(i + j + k)² = −3`:
  three half-steps triple the torus and turn it onto the axis `[111]`, a quarter turn about it.

**3. The clock on the ladder.** `Hur.tr_mul_self`: `tr(α²) = tr(α)² − 2N(α)` (for the normalised trace,
`t ↦ t² − 2`; rh-lean's `Pop_sq`, `photonNorm_doubling`). **`ladder_tick`**: the ladder value goes from `s` to
`(s − 2)²`. `tick_orbits`: `2 ↦ 0 ↦ 4 ↦ 4` and `3 ↦ 1 ↦ 1`: the half-step `1 + i` reaches the corner `i` in one
tick and the cusp in two; `1 + ω` reaches `ρ`, which the tick fixes. **`tick_stays`**: for `0 ≤ s ≤ 4` the next
value is again in `[0, 4]`. **`tick_grows`**: for `s > 4` the next value is larger. On the rotation side the clock
never leaves; past the cusp it runs away.

## The chain, and what it leaves

1. The half-step is a rotation with a dilation (`QuaternionLadder.tr_eq_angle`), with ladder value at most `4`
   (`Hur.ladderOf_le_four`): every half-step is on the rotation side; its clock turns and does not run away
   (`tick_stays`).
2. A transfer step with a gap is past the cusp (`LadderBridge.four_lt_ladder`), and there the same clock runs away
   (`tick_grows`; for any spectrum `TraceConcentration.Spectrum.p_double_le`; on their kernel at every coupling
   `OpeningTraceWilson.timeConcentrates`), from a start that is proved at a tall box (`OpeningSize.exists_tall`).
3. Two ticks turn time into a space direction (`two_halfSteps`). So the clock has to tick in a space direction as
   well: the transfer operator in a space direction on a torus with unequal periods (the plan's T6), and a start
   past the cusp in that direction too.

**On the exact `ℤ₂` tori** (`scratch_half_step_clock/`; the three-dimensional `ℤ₂` gauge theory, isotropic
coupling; controls pass).

(1) The partition function is unchanged when the time period is exchanged with a space period, on seven tori at
four couplings (largest difference of the logarithms `1.8·10⁻¹⁴`): the turned torus is the same theory.

(2) At a tall box `(N; 2, 2)` the ladder value of the time direction `s_t` and of a space direction `s_x`:

| β | `N` | `s_t` | `s_x` |
|---|---|---|---|
| 0.25 | 2, 4, 8, 16, 32 | 66.7, 1.7·10⁴, 8.8·10⁸, …, … | 66.7, 67.4, 34.3, 17.6, 9.35 |
| 0.50 | 2, 4, 8, 16, 32 | 4.73, 30.0, 1749, 6.1·10⁶, 7.0·10¹³ | 4.73, 4.70, 3.10, 2.29, 2.03 |
| 0.76 | 2, 4, 8, 16, 32 | 2.75, 3.17, 5.55, 34.2, 2182 | 2.75, 2.70, 2.48, 2.10, 2.00 |
| 1.00 | 2, 4, 8, 16, 32 | 2.67, 2.71, 2.86, 3.58, 8.49 | 2.67, 2.67, 2.67, 2.59, 2.26 |

As the box grows tall, the time direction moves away past the cusp at every coupling, and the space direction
falls back toward `2`: at `β = 0.50` it is below the cusp from `N = 8`. A tall box is past the cusp in time only.

(3) At the cubic boxes the three directions have one ladder value (by (1); checked directly at `2³`):

| β | `2³` | `3³` | `4³` |
|---|---|---|---|
| 0.25 | 66.7 | 4.8·10⁴ | 2.7·10⁸ |
| 0.40 | 10.2 | 591 | 1.7·10⁵ |
| 0.50 | 4.73 | 51.8 | 2978 |
| 0.76 | 2.75 | 2.73 | 2.73 |
| 1.00 | 2.67 | 2.67 | 2.67 |

On the confined side the cubic box is past the cusp in every direction from `2³` on and the value grows with the
box: from a cubic start the clock runs in every direction. At the critical coupling of this theory (`0.76`) and
above it the cubic box is below the cusp and does not move (`8/3 = 2.667` is four equal states, the four flux
sectors of the slice). At `β = 0.50` the cubic box runs away while the tall box of (2) falls below the cusp in
space: the shape of the box decides.

**What it leaves to prove, in the clock's variable.** That the Wilson torus is past the cusp in every direction at
one box whose size is fixed in physical units, along the submission's family. On the `ℤ₂` tori that holds on the
confined side and fails from the critical coupling on. It is the plan's input T8, with T6 as the construction
before it. Nothing here proves it.

## Readings, not theorems

That the jitterbug of the cuboctahedron is the motion of the half-steps of norm two from trace `0` to trace `±2`:
the two ends are `trace_zero_cuboctahedron` and `trace_two_octahedron`; the motion between them is not a statement
here (rh-lean's notes mark the face-angle picture as unverified geometry). That the gauge field's torus moves by
half-steps: the submission's blocks are scalar and odd, of side at least three (`HalfBlock.conj_mul_mul`: a block
of side `q` is two half-steps); no block kernel for a half-step is built on their objects. Not on a route.
-/

set_option autoImplicit false

namespace YangMills.HalfStepClock

open YangMills.HurwitzOrder

/-! ## 1. "12–6 and doubles" -/

/-- Twice the imaginary part of a Hurwitz quaternion `a ω + b i + c j + d k`. -/
def imag2 (x : Hur) : ℤ × ℤ × ℤ := (x.a + 2 * x.b, x.a + 2 * x.c, x.a + 2 * x.d)

/-- **The twelve half-steps of norm two and trace zero are the cuboctahedron** (the first shell of the
face-centred cubic lattice, doubled). -/
theorem trace_zero_cuboctahedron :
    (((Hur.halfSteps 2).filter fun x => Hur.tr x = 0).map imag2).Perm (HorizonFlip.shell 8) := by
  decide +kernel

/-- **The six half-steps of trace `2` and the six of trace `−2` are the octahedron, twice** (the second shell). -/
theorem trace_two_octahedron :
    (((Hur.halfSteps 2).filter fun x => Hur.tr x = 2).map imag2).Perm (HorizonFlip.shell 4) ∧
    (((Hur.halfSteps 2).filter fun x => Hur.tr x = -2).map imag2).Perm (HorizonFlip.shell 4) := by
  decide +kernel

/-! ## 2. Two half-steps double the torus and turn it a quarter turn -/

open YangMills.HalfBlock in
/-- The half-step `1 + i` on the integer quaternions. -/
def alpha : HalfBlock.Q4 := (1, 1, 0, 0)

/-- The quarter turn `x ↦ i x`: it exchanges the first axis with the second and the third with the fourth. -/
def quarter (x : HalfBlock.Q4) : HalfBlock.Q4 := (-x.2.1, x.1, -x.2.2.2, x.2.2.1)

/-- An integer multiple of an integer quaternion. -/
def scale (c : ℤ) (x : HalfBlock.Q4) : HalfBlock.Q4 := (c * x.1, c * x.2.1, c * x.2.2.1, c * x.2.2.2)

/-- The half-step in coordinates. -/
theorem halfStep_eq (x : HalfBlock.Q4) :
    HalfBlock.mul alpha x = (x.1 - x.2.1, x.1 + x.2.1, x.2.2.1 - x.2.2.2, x.2.2.1 + x.2.2.2) := by
  simp only [HalfBlock.mul, alpha, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- **The half-step sublattice**: `α ℤ⁴` is `x₀ ≡ x₁`, `x₂ ≡ x₃ (mod 2)`. -/
theorem mem_halfStep_iff (x : HalfBlock.Q4) :
    (∃ y : HalfBlock.Q4, x = HalfBlock.mul alpha y) ↔
      (x.1 - x.2.1) % 2 = 0 ∧ (x.2.2.1 - x.2.2.2) % 2 = 0 := by
  obtain ⟨p, q, r, s⟩ := x
  constructor
  · rintro ⟨⟨a, b, c, d⟩, h⟩
    rw [halfStep_eq] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨?_, ?_⟩ <;> simp only <;> omega
  · rintro ⟨h1, h2⟩
    simp only at h1 h2
    refine ⟨((p + q) / 2, (q - p) / 2, (r + s) / 2, (s - r) / 2), ?_⟩
    rw [halfStep_eq]
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- The half-step sublattice is generated over `2ℤ⁴` by the two diagonal half-translations. -/
theorem halfStep_generators :
    HalfBlock.mul alpha (1, 0, 0, 0) = (1, 1, 0, 0) ∧ HalfBlock.mul alpha (0, 0, 1, 0) = (0, 0, 1, 1) ∧
    HalfBlock.mul alpha (1, -1, 0, 0) = (2, 0, 0, 0) ∧ HalfBlock.mul alpha (1, 1, 0, 0) = (0, 2, 0, 0) ∧
    HalfBlock.mul alpha (0, 0, 1, -1) = (0, 0, 2, 0) ∧ HalfBlock.mul alpha (0, 0, 1, 1) = (0, 0, 0, 2) := by
  decide

/-- **Two half-steps are the doubling and a quarter turn.** -/
theorem two_halfSteps (x : HalfBlock.Q4) :
    HalfBlock.mul alpha (HalfBlock.mul alpha x) = scale 2 (quarter x) := by
  simp only [HalfBlock.mul, alpha, scale, quarter, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The quarter turn keeps lengths. -/
theorem quarter_normSq (x : HalfBlock.Q4) : HalfBlock.normSq (quarter x) = HalfBlock.normSq x := by
  simp only [HalfBlock.normSq, quarter]
  ring

/-- Two quarter turns are the reflection through the origin. -/
theorem quarter_quarter (x : HalfBlock.Q4) : quarter (quarter x) = scale (-1) x := by
  simp only [quarter, scale, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- Four half-steps: `α⁴ x = −4x`. -/
theorem four_halfSteps (x : HalfBlock.Q4) :
    HalfBlock.mul alpha (HalfBlock.mul alpha (HalfBlock.mul alpha (HalfBlock.mul alpha x))) = scale (-4) x := by
  simp only [HalfBlock.mul, alpha, scale, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- Eight half-steps: `α⁸ x = 16x`. The clock has eight ticks. -/
theorem eight_halfSteps (x : HalfBlock.Q4) :
    HalfBlock.mul alpha (HalfBlock.mul alpha (HalfBlock.mul alpha (HalfBlock.mul alpha
      (HalfBlock.mul alpha (HalfBlock.mul alpha (HalfBlock.mul alpha (HalfBlock.mul alpha x))))))) =
        scale 16 x := by
  rw [four_halfSteps, four_halfSteps]
  simp only [scale, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The diagonal `i + j + k`, the axis `[111]`. -/
def diag : Hur := ⟨0, 1, 1, 1⟩

/-- `(i + j + k)² = −3`: a quarter turn about the axis `[111]`, with the dilation `√3`. -/
theorem diag_sq : Hur.mul diag diag = ⟨-6, 3, 3, 3⟩ := by decide

/-- Three half-steps of norm three: `(1 + ω)³ = 3 (i + j + k)`. -/
theorem three_halfSteps :
    Hur.mul Hur.onePlusOmega (Hur.mul Hur.onePlusOmega Hur.onePlusOmega) = ⟨0, 3, 3, 3⟩ :=
  Hur.onePlusOmega_cube

/-! ## 3. The clock on the ladder -/

/-- **One tick**: `tr(α²) = tr(α)² − 2N(α)`. -/
theorem tr_mul_self (x : Hur) : Hur.tr (Hur.mul x x) = Hur.tr x ^ 2 - 2 * Hur.norm x := by
  simp only [Hur.tr, Hur.mul, Hur.norm]
  ring

/-- **One tick on the ladder**: the ladder value goes from `s` to `(s − 2)²`. -/
theorem ladder_tick (x : Hur) (hx : Hur.norm x ≠ 0) :
    Hur.ladderOf (Hur.mul x x) = (Hur.ladderOf x - 2) ^ 2 := by
  have hN : (Hur.norm x : ℝ) ≠ 0 := by exact_mod_cast hx
  unfold Hur.ladderOf
  rw [tr_mul_self, Hur.norm_mul]
  push_cast
  field_simp

/-- The orbits of the two half-steps: `2 ↦ 0 ↦ 4 ↦ 4` (from `1 + i`: the corner `i`, then the cusp) and
`3 ↦ 1 ↦ 1` (from `1 + ω`: the corner `ρ`, which the tick fixes). -/
theorem tick_orbits :
    ((2 : ℝ) - 2) ^ 2 = 0 ∧ ((0 : ℝ) - 2) ^ 2 = 4 ∧ ((4 : ℝ) - 2) ^ 2 = 4 ∧
    ((3 : ℝ) - 2) ^ 2 = 1 ∧ ((1 : ℝ) - 2) ^ 2 = 1 := by
  norm_num

/-- **On the rotation side the clock never leaves**: for `0 ≤ s ≤ 4` the next value is in `[0, 4]`. -/
theorem tick_stays {s : ℝ} (h0 : 0 ≤ s) (h4 : s ≤ 4) : 0 ≤ (s - 2) ^ 2 ∧ (s - 2) ^ 2 ≤ 4 := by
  refine ⟨sq_nonneg _, ?_⟩
  nlinarith

/-- **Past the cusp the clock runs away**: for `s > 4` the next value is larger. -/
theorem tick_grows {s : ℝ} (h : 4 < s) : s < (s - 2) ^ 2 := by
  nlinarith

end YangMills.HalfStepClock

#print axioms YangMills.HalfStepClock.trace_zero_cuboctahedron
#print axioms YangMills.HalfStepClock.trace_two_octahedron
#print axioms YangMills.HalfStepClock.mem_halfStep_iff
#print axioms YangMills.HalfStepClock.two_halfSteps
#print axioms YangMills.HalfStepClock.eight_halfSteps
#print axioms YangMills.HalfStepClock.ladder_tick
#print axioms YangMills.HalfStepClock.tick_grows
