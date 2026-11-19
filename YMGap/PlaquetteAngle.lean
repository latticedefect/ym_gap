import YMGap.LetterFlip
import YMGap.LadderGap
import YMGap.ClassClock
import YMGap.CoarseLoopPairs
import YMGap.WilsonAreaLaw

/-!
# The plaquette's angle: the letter, the curve, the corner, and the coupling of the class walk (2026-11-18)

## Where this comes from

Tom, 2026-11-18, on the triangle Lean (`TriangleLattice`, `TriangleHodge`) and the class model of
`ClassClock.lean`: "connect this and solve"; asked whether the triangle fills the encoding or the clock of the
model, "its both"; asked whether to go at the plaquette coupling or at the triangle first, "its the same thing"; to
the reading that the plaquette weight is a function of the angle of the plaquette's holonomy and that the triangle's
corner is that rotation, "yes!"; to this file, "Yes, write it".

The pieces are in the folder (cited, not restated):

* The letter is an angle. `LatticeLetter.letter G β ∈ [−1, 1]` (`letter_mem`); its flip fraction is
  `(1 − cos θ)/2 = sin²(θ/2)` (`LetterFlip.flip_fraction_real_angle`). The submission's kernel is `D K D`, and the
  dressed plaquette steps by `letter⁴` through it with the plaquettes on, in any volume
  (`LetterFlip.heat_dressed_plaquette`).
* The block and the curve. At the norm `q` the block has trace `q + 1` and a curve pair `√q e^{±iθ}` has trace
  `2√q cos θ` (`BlockAndCurve.lean`). `LadderGap.rotEnergy q θ = q + 1 − 2√q cos θ ≥ (√q − 1)²`
  (`gap_le_rotEnergy`), with the limit `(√q − 1)²` at the cusp (`rotEnergy_tendsto`).
* The triangle's corner. `LadderGap.ladderS n = 4cos²(π/n) ≤ 4`, tending to the edge `4` (`ladderS_tendsto`).
* The class rate. `ClassClock.rate G F β = max (4q/(q+1)²) (1 − e^{−2β}/linkZ β)²`: the classes contract by
  `F.kappa = 4q/(q + 1)²` under the bound of Ramanujan, the holonomy by the link term. `ClassClock`'s header: at
  `β > 6.5·10⁵` the link term is about `1 − 10^{−564000}`.
* The obstruction with the plaquettes on (`LetterFlip`, `KineticSlice`): the letter bound controls the second
  eigenvalue of the full step, not its ratio to the first, which is bounded below only by a partition function of
  the slice; and the Doeblin constant tends to `1` as `β → ∞`.

## What is here

**1. The letter as the curve's angle, at every coupling.** `letterAngle G β = arccos (letter G β)`.

* `cos_letterAngle`: `cos (letterAngle G β) = letter G β`; `flipFraction_eq_sin_sq`: the flip fraction is
  `sin²(θ/2)`.
* `curve_le`, `abs_curve_le`: the curve trace `2√q · letter` lies on the Ramanujan interval `[−2√q, 2√q]` for every
  `β ≥ 0` and every `q`: a real angle is a point of the curve.
* **`block_sub_curve`**: `(q + 1) − 2√q · letter = rotEnergy q (letterAngle)`. **`block_gap`**: it is at least
  `(√q − 1)²`, for every coupling.
* **`block_sub_curve_eq_cusp_add`**: `(q + 1) − 2√q · letter = (√q − 1)² + 4√q · flipFraction`. Against the
  constant the letter's gap is `1 − letter = 2 · flipFraction`, which goes to `0` as the flip fraction does (the
  cusp, `β → ∞`); against the block it goes to `(√q − 1)²`, which does not.
* **`curve_ratio_sq_le`**, `curve_ratio_sq_le_kappa`: `(2√q · letter/(q + 1))² ≤ 4q/(q + 1)² = F.kappa`, at every
  coupling: measured against the block, the letter contracts at least as fast as the classes, uniformly in `β`.
  `kappa_eq_ratio_sq`: `F.kappa = (2√q/(q + 1))²`, the square of the contraction of `LadderGap.contraction_eq_sech`.
* `ladder_of_corner`: when the angle is the corner `π/n`, `4 · letter² = ladderS n`: the plaquette's letter is the
  triangle's ladder value, on the side `< 4` of the cusp.

**2. The area letter.** `areaLetter ℓ A = (ℓ⁴)^A`: the letter of a loop of `A` plaquettes if its letter is that of
its plaquettes (an area law). `areaLetter_one`: one plaquette, `ℓ⁴`, the step of `heat_dressed_plaquette`.
`areaLetter_mul`: `areaLetter ℓ (q A) = areaLetter ℓ A ^ q`. **`areaLetter_tendsto_zero`**: for `|ℓ| < 1` and
`q ≥ 2`, `areaLetter ℓ (q^k) → 0`. `areaLetter_nonneg`, `areaLetter_anti`: for `|ℓ| ≤ 1` it decreases with the area.

**3. The two areas of a coarse plaquette** (Tom: "could be the same thing check"). After `n` half-steps by `a` the
sides of a coarse plaquette are `a(⋯(a e_μ))` (`side`); the six components of their wedge (`CoarseLoopPairs.wedge`)
are the areas of its six coordinate projections. Two norms of that one bivector:

* **Euclidean.** `lagrange` (the squares of the six components add to `|u|²|v|² − ⟨u, v⟩²`), `dot_mul`
  (multiplication by `a` multiplies inner products by `N(a)`), `normSq_side`, `dot_side`, **`euclidArea_sq`**: the
  squares add to `N(a)^{2n}`, so the area is `N(a)ⁿ = qⁿ`, for every quaternion and every plane. This is the area of
  the similarity of scale `√q` (`HalfBlock.normSq_mul`).
* **Lattice.** `latticeArea a n k`, the sum of the absolute values; **`normSq_pow_le_latticeArea`**: at least `qⁿ`.
  `latticeArea_α₃`: seven in every plane for `1 + i + j` (`CoarseLoopPairs.area_seven`), against Euclidean area
  three. `latticeArea_table`, the projected areas of `HalfStepPairs`' table: `2, 4, 4, 4, 4, 2` for `1 + i`,
  `5, 9, 9, 9, 9, 5` for `2 + i`, eight in every plane for `1 + i + j + k`.
* **The lattice area is the closed set.** **`latticeArea_le_closed`**, `surface_card_eq_latticeArea`: for
  `1 + i + j` every closed set of fine plaquettes on the coarse loop has at least `latticeArea` plaquettes, and the
  surface of `CoarseLoopPairs` has exactly that many (`SpatialClosedSet.seven_le_card`). `HalfStepPairs` has the
  same equality for `1 + i` and `2 + i` (`smallest_two`, `smallest_five`) and records that it fails for
  `1 + i + j + k` (closed set ten, lattice area eight; its script, not Lean).

So the seven of `SpatialClosedSet` and the `q` of the similarity are one bivector, measured in the lattice's norm
and in the Euclidean one; they agree only when one projection carries the whole area, a coarse plaquette in a
coordinate plane (planes `0` and `5` of `1 + i` and `2 + i`; the equality case is not stated in Lean). The order `s⁷` at which a coarse plaquette of `1 + i + j` can first move (`SpatialClosedSet`) is its
lattice area.

* **`coarse_areaLetter_le`**: the area letter on the lattice area is at most the letter on the Euclidean area:
  `(ℓ⁴)^7 ≤ (ℓ⁴)^3` for `1 + i + j`. **`coarse_areaLetter_tendsto_zero`**: along the half-steps the letter on the
  lattice area goes to zero.

**3′. The area law on their lattice is the area letter.** `WilsonAreaLaw.FamilyWilsonArea` (another session, the
same day; from `VortexDecay.VortexArea`, open) bounds every rectangle `R × T` of the family's torus by
`K e^{−σ(aR)(aT)}`. `tensionLetter σ a = e^{−σa²/4}`: **`exp_area_eq_areaLetter`**, `e^{−σ(aR)(aT)}` is the area
letter of the tension letter on the area `R T`; **`familyWilsonArea_iff_letter`**: `FamilyWilsonArea` is the
statement that every such rectangle is bounded by `K` times its area letter. `tensionLetter_mem`: the letter is in
`(0, 1)`; **`tensionLetter_tendsto`**: it tends to `1` as `a → 0`, the cusp. `block_gap_of_le_one`,
**`tension_block_gap`**: its block gap is at least `(√q − 1)²` at every spacing, as the plaquette letter's is at every
coupling. For a rectangle in a coordinate plane the lattice area and the Euclidean area are both `R T`.

**3″. The area law for the coarse plaquette's loop** (Tom: "Yes, state it"). `coarseWord a n k`: the coarse
plaquette of `n` half-steps by `a` in the plane `k`, each coarse link read as the staircase of its side
(`WordHalfStep.fineWord`, `stairWord`); `coarseWalk`: the same as a walk of the public lattice (`YM.Lattice.Walk`);
`walkWilson`: `(1/d) tr` of its holonomy, `TomboulisYaffe.wilsonRect` for any walk (`wilsonRect_eq_walkWilson`).
Tests: **`coarseWord_α₃`**, for `1 + i + j` and one half-step it is `CoarseLoopPairs.steps`, the loop whose smallest
closed set is seven; `length_coarseWalk_α₃`, twelve steps; `coarseWalk_closed_α₃`, the walk closes after one and two
half-steps; **`coarseWalk_two`**, the scalar half-step by `2` gives `TomboulisYaffe.rectWalk` of the `2 × 2` square in
every plane, the loop of `FamilyWilsonArea`.

* **`FamilyCoarseArea C o a`** (open): along the family, every such Wilson loop whose walk is shorter than the side is
  at most `K` times the area letter of the tension letter on its lattice area, `K e^{−σa²·latticeArea}`: seven
  plaquettes for one half-step by `1 + i + j`. `FamilyCoarseEuclidArea C o a q`: the same on the Euclidean area `qⁿ`.
  **`familyCoarseEuclidArea_of_lattice`**: the first gives the second (`coarse_areaLetter_le`).

**4. The class rate at the area coupling.** `linkTerm G β = 1 − e^{−2β}/linkZ β`. `linkZ_zero`, `linkTerm_zero`:
at `β = 0` the link weight is one and the link term is `0`. **`rate_eq_kappa_iff`**: the class rate is the classes'
own `F.kappa` exactly when the link term squared is at most `F.kappa`; `rate_zero`: so at `β = 0`.
**`decayRate_eq_of_link`**: then the decay rate is `−½ log max(F.kappa, ½)`, which depends on `q` and not on the
coupling.

**5. The door.** **`AreaClassInput`** (open): every family with `Makes` has, on some half-step family with the
bound and `κ < 1`, a class model of its descent (`ClassClock.ClassBlockModel`) whose coupling has link term no
slower than the classes. `classBlockInput_of_area`, door **`jointExistenceWithGap_of_area`**, and
`area_rate`: the rate the door gives is `−½ log max(κ, ½)` times the clock's constant, whatever the coupling of the
family.

**6. The coarse loops to the class route and the door** (Tom: "connect it to the class route and the door").
`areaLetter_tension`: `(ℓ⁴)^L = e^{−σa²L}` for the tension letter. `CoarseSmall C o α ε`: along the extraction, every
coarse loop of the half-step by `α` that fits and whose physical lattice area `a² · latticeArea` is at least `A₀`
is at most `ε`. **`coarseSmall_of_area`**: `FamilyCoarseArea` gives it for every `ε > 0`, with `A₀ = log(K/ε)/σ`:
the area law makes the coarse loops small beyond a fixed physical area, uniformly in the spacing.

* `FamilyCoarseAreaAll` (open): every family has an extraction and a half-step with `FamilyCoarseArea`.
* **`CoarseClassInput`** (open): every family has a half-step family with the bound and `0 < κ < 1` such that,
  whenever the coarse loops are uniformly at most `ε > 0` beyond a physical area, there is a class model of its
  descent whose link term squared is at most `ε`: the model's coupling is read from the coarse loops.
* **`areaClassInput_of_coarse`**: the two give `AreaClassInput` (take `ε = κ`). Door
  **`jointExistenceWithGap_of_coarseArea`**: `FamilyCoarseAreaAll` and `CoarseClassInput` → `AreaClassInput` →
  `ClassBlockInput` → `JointExistenceWithGap`.

## What is not here

* **The area statement on their lattice.** That the half-step carries the plaquette letter `ℓ⁴` of the submission's
  theory at its coupling to the letter on the coarse plaquette's lattice area, `(ℓ⁴)^7` for `1 + i + j`, is not
  stated on their lattice: no coarse law is defined (`SpatialClosedSet.lean`, "What is not here"), and an area law
  is the open item of the route of vortices (PLAN, R7). `SpatialClosedSet` has only that the first six orders of
  the coarse plaquette's mean vanish, in the Haar kinetic law at small coupling; that the seventh is not zero is not
  proved (since: `SevenNonzero.coarse_loop_seven_su`, `SevenNonzero.coarse_loop_seven_su2`, in the Haar kinetic
  law). `areaLetter` is a number, not a Wilson loop. `FamilyWilsonArea` is about rectangles in the plane
  (`i`, time); a coarse plaquette of a half-step is not one (lattice area seven against Euclidean area three for
  `1 + i + j`), so the area law there does not give the coarse plaquette's letter.
* **The closed set for every half-step.** That the smallest closed set is the lattice area is proved here for
  `1 + i + j` only (from `SpatialClosedSet`), and is false for `1 + i + j + k` by `HalfStepPairs`' script.
* **`FamilyCoarseArea` is open**, and not derived from `FamilyWilsonArea` or from `VortexArea`: those are about
  rectangles in one plane, and the coarse loop of `1 + i + j` has a projection in all six. No door takes it to the
  terminal (since: `jointExistenceWithGap_of_coarseArea`, section 6, takes `FamilyCoarseAreaAll`, every family's
  `FamilyCoarseArea`, with `CoarseClassInput` to the terminal); on the vortex route the area law is a consequence
  (`WilsonAreaLaw.jointExistenceWithGap_and_wilsonArea`),
  not an input. The length condition (the walk shorter than the side) is a sufficient condition for the loop not to
  wind round the torus, not a necessary one. The staircase is one choice of path for a coarse link.
* **`CoarseClassInput` still contains the model.** What the area law supplies is the coupling at which the model is
  read, not the model: the bounds `proj`, `cond` of the descent of their theory by the class walk are as open as in
  `ClassBlockInput`. Its premise is about Wilson loops of coarse plaquettes; that the model's coupling can be taken
  where those are small (that the coarse theory is the class walk at that coupling) is the renormalisation step,
  and is not proved. The door has two open inputs.
* **`AreaClassInput` is stronger than `ClassBlockInput`** (`classBlockInput_of_area`; not the converse). What it
  adds is the coupling of the model; the model itself, the descent of their theory with its action bounded by the
  class walk (`proj`, `cond`), is still the whole difficulty (`ClassClock.lean`, "No spatial coupling").
* **The ratio of eigenvalues with the potential** (`LetterFlip`, `KineticSlice`) is unchanged.
* `block_gap` and `curve_ratio_sq_le` are statements about the one number `letter G β`; they say nothing about the
  spectrum of the transfer step. Nothing here is a step on `WordLossContraction`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.PlaquetteAngle

open MeasureTheory Filter Topology
open YM YangMills.LatticeLetter

/-! ### 1. The letter as the curve's angle -/

section angle

variable (G : Gauge)

/-- The angle of the letter: `letter G β = cos (letterAngle G β)`, with the angle in `[0, π]`. -/
def letterAngle (β : ℝ) : ℝ := Real.arccos (letter G β)

theorem letterAngle_mem (β : ℝ) : 0 ≤ letterAngle G β ∧ letterAngle G β ≤ Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- **The letter is the cosine of its angle.** -/
theorem cos_letterAngle {β : ℝ} (hβ : 0 ≤ β) : Real.cos (letterAngle G β) = letter G β :=
  Real.cos_arccos (letter_mem G hβ).1 (letter_mem G hβ).2

/-- The flip fraction is `sin²(θ/2)` of the letter's angle. -/
theorem flipFraction_eq_sin_sq {β : ℝ} (hβ : 0 ≤ β) :
    LetterFlip.flipFraction G β = Real.sin (letterAngle G β / 2) ^ 2 := by
  rw [← LetterFlip.flip_fraction_real_angle, cos_letterAngle G hβ]
  rfl

/-- **The curve trace of the letter is on the Ramanujan interval**, at every coupling and every norm. -/
theorem curve_le {β : ℝ} (hβ : 0 ≤ β) (q : ℝ) : 2 * √q * letter G β ≤ 2 * √q := by
  have h := (letter_mem G hβ).2
  have h0 : 0 ≤ 2 * √q := by positivity
  nlinarith

theorem abs_curve_le {β : ℝ} (hβ : 0 ≤ β) (q : ℝ) : |2 * √q * letter G β| ≤ 2 * √q := by
  have h := letter_mem G hβ
  have h0 : 0 ≤ 2 * √q := by positivity
  rw [abs_le]
  constructor <;> nlinarith [h.1, h.2]

/-- **The block less the curve is the rotation energy of the letter's angle.** -/
theorem block_sub_curve {β : ℝ} (hβ : 0 ≤ β) (q : ℝ) :
    q + 1 - 2 * √q * letter G β = LadderGap.rotEnergy q (letterAngle G β) := by
  rw [LadderGap.rotEnergy, cos_letterAngle G hβ]

/-- **The block gap of the letter, at every coupling**: at least `(√q − 1)²`. -/
theorem block_gap {β : ℝ} (hβ : 0 ≤ β) {q : ℝ} (hq : 0 ≤ q) :
    (√q - 1) ^ 2 ≤ q + 1 - 2 * √q * letter G β := by
  rw [block_sub_curve G hβ]
  exact LadderGap.gap_le_rotEnergy hq _

/-- **The block gap is the cusp's gap plus `4√q` times the flip fraction.** Against the constant the letter's gap
is `1 − letter = 2 · flipFraction` (`LetterFlip.letter_eq_flip`); against the block the flip fraction is added to
`(√q − 1)²`. -/
theorem block_sub_curve_eq_cusp_add (β : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    q + 1 - 2 * √q * letter G β = (√q - 1) ^ 2 + 4 * √q * LetterFlip.flipFraction G β := by
  have h := Real.sq_sqrt hq
  unfold LetterFlip.flipFraction
  linear_combination (-1 : ℝ) * h

/-- **Against the block the letter contracts at least as fast as the classes**, at every coupling:
`(2√q · letter/(q + 1))² ≤ 4q/(q + 1)²`. -/
theorem curve_ratio_sq_le {β : ℝ} (hβ : 0 ≤ β) {q : ℝ} (hq : 0 ≤ q) :
    (2 * √q * letter G β / (q + 1)) ^ 2 ≤ 4 * q / (q + 1) ^ 2 := by
  have h := letter_mem G hβ
  have hl : letter G β ^ 2 ≤ 1 := by nlinarith [h.1, h.2]
  have hnum : (2 * √q * letter G β) ^ 2 ≤ 4 * q := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hq]
    nlinarith [mul_le_mul_of_nonneg_left hl hq]
  rw [div_pow]
  exact div_le_div_of_nonneg_right hnum (by positivity)

/-- **The plaquette's letter on the triangle's ladder**: when its angle is the corner `π/n`, `4 · letter²` is the
ladder value `4cos²(π/n)`. -/
theorem ladder_of_corner {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (h : letterAngle G β = Real.pi / n) :
    4 * letter G β ^ 2 = LadderGap.ladderS n := by
  rw [LadderGap.ladderS, ← h, cos_letterAngle G hβ]

end angle

section family

variable (G : Gauge) {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-- `F.kappa` is the square of the contraction `2√q/(q + 1)` of a Hecke step off the photon. -/
theorem kappa_eq_ratio_sq : F.kappa = (2 * √(F.q : ℝ) / ((F.q : ℝ) + 1)) ^ 2 := by
  rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), HalfStepFamily.kappa]
  ring

theorem curve_ratio_sq_le_kappa {β : ℝ} (hβ : 0 ≤ β) :
    (2 * √(F.q : ℝ) * letter G β / ((F.q : ℝ) + 1)) ^ 2 ≤ F.kappa :=
  curve_ratio_sq_le G hβ (Nat.cast_nonneg _)

end family

/-! ### 2. The area letter -/

/-- The letter of a loop of `A` plaquettes when its letter is that of its plaquettes: `(ℓ⁴)^A`. -/
def areaLetter (ℓ : ℝ) (A : ℕ) : ℝ := (ℓ ^ 4) ^ A

theorem areaLetter_one (ℓ : ℝ) : areaLetter ℓ 1 = ℓ ^ 4 := pow_one _

theorem areaLetter_mul (ℓ : ℝ) (q A : ℕ) : areaLetter ℓ (q * A) = areaLetter ℓ A ^ q := by
  unfold areaLetter
  rw [mul_comm q A, pow_mul]

/-- **The area letter of a coarse plaquette goes to zero along the half-steps**: after `k` half-steps of norm
`q ≥ 2` a coarse plaquette spans `q^k` fine ones. -/
theorem areaLetter_tendsto_zero {ℓ : ℝ} (hℓ : |ℓ| < 1) {q : ℕ} (hq : 2 ≤ q) :
    Tendsto (fun k : ℕ => areaLetter ℓ (q ^ k)) atTop (𝓝 0) := by
  have h4 : |ℓ ^ 4| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) hℓ (by norm_num)
  have hpow : Tendsto (fun m : ℕ => (ℓ ^ 4) ^ m) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_abs_lt_one h4
  have hq' : Tendsto (fun k : ℕ => q ^ k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by omega)
  exact hpow.comp hq'

theorem areaLetter_nonneg (ℓ : ℝ) (A : ℕ) : 0 ≤ areaLetter ℓ A := by
  unfold areaLetter
  positivity

/-- For `|ℓ| ≤ 1` the area letter decreases with the area. -/
theorem areaLetter_anti {ℓ : ℝ} (hℓ : |ℓ| ≤ 1) {A B : ℕ} (h : A ≤ B) : areaLetter ℓ B ≤ areaLetter ℓ A := by
  unfold areaLetter
  have h0 : 0 ≤ ℓ ^ 4 := by positivity
  have h1 : ℓ ^ 4 ≤ 1 := by
    have hl := abs_le.mp hℓ
    have hsq : ℓ ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg ℓ, hsq]
  exact pow_le_pow_of_le_one h0 h1 h

/-! ### 3. The two areas of a coarse plaquette -/

section areas

open YangMills.HalfBlock YangMills.CoarseLoopPairs YangMills.SpatialClosedSet

/-- The inner product on `ℤ⁴`. -/
def dot (u v : Q4) : ℤ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2

/-- **Lagrange's identity in four dimensions**: the squares of the six components of `u ∧ v` add to
`|u|²|v|² − ⟨u, v⟩²`, the squared area of the parallelogram of `u` and `v`. -/
theorem lagrange (u v : Q4) : ∑ c : Fin 6, wedge u v c ^ 2 = normSq u * normSq v - dot u v ^ 2 := by
  obtain ⟨u0, u1, u2, u3⟩ := u
  obtain ⟨v0, v1, v2, v3⟩ := v
  simp only [Fin.sum_univ_six, wedge, coord, plane, normSq, dot]
  ring

/-- Multiplication by a quaternion multiplies inner products by its norm. -/
theorem dot_mul (a u v : Q4) : dot (mul a u) (mul a v) = normSq a * dot u v := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨u0, u1, u2, u3⟩ := u
  obtain ⟨v0, v1, v2, v3⟩ := v
  simp only [dot, mul, normSq]
  ring

/-- The side `μ` of a coarse plaquette after `n` half-steps by `a`: `a(a(⋯(a e_μ)))`. -/
def side (a : Q4) (n : ℕ) (μ : Fin 4) : Q4 := (mul a)^[n] (e μ)

theorem normSq_side (a : Q4) (n : ℕ) (μ : Fin 4) : normSq (side a n μ) = normSq a ^ n := by
  unfold side
  induction n with
  | zero => simp only [Function.iterate_zero, id_eq, pow_zero]; fin_cases μ <;> simp [e, normSq]
  | succ n ih => rw [Function.iterate_succ_apply', normSq_mul, ih, pow_succ, mul_comm]

theorem dot_side (a : Q4) (n : ℕ) (μ ν : Fin 4) :
    dot (side a n μ) (side a n ν) = normSq a ^ n * dot (e μ) (e ν) := by
  unfold side
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', dot_mul, ih, pow_succ]; ring

theorem normSq_e (μ : Fin 4) : normSq (e μ) = 1 := by fin_cases μ <;> rfl

theorem dot_e_plane (k : Fin 6) : dot (e (plane k).1) (e (plane k).2) = 0 := by fin_cases k <;> rfl

/-- **The Euclidean area of a coarse plaquette after `n` half-steps by `a` is `N(a)ⁿ`**: the squares of its six
projected areas add to `N(a)^{2n}`, for every quaternion `a` and every plane. -/
theorem euclidArea_sq (a : Q4) (n : ℕ) (k : Fin 6) :
    ∑ c : Fin 6, wedge (side a n (plane k).1) (side a n (plane k).2) c ^ 2 = (normSq a ^ n) ^ 2 := by
  rw [lagrange, normSq_side, normSq_side, dot_side, dot_e_plane k, mul_zero]
  ring

/-- The lattice area of a coarse plaquette after `n` half-steps by `a`: its six projected areas added. -/
def latticeArea (a : Q4) (n : ℕ) (k : Fin 6) : ℕ :=
  ∑ c : Fin 6, (wedge (side a n (plane k).1) (side a n (plane k).2) c).natAbs

lemma sum_sq_le_sq_sum (x : Fin 6 → ℤ) (hx : ∀ c, 0 ≤ x c) : ∑ c, x c ^ 2 ≤ (∑ c, x c) ^ 2 := by
  simp only [Fin.sum_univ_six]
  have h := fun i j => mul_nonneg (hx i) (hx j)
  nlinarith [h 0 1, h 0 2, h 0 3, h 0 4, h 0 5, h 1 2, h 1 3, h 1 4, h 1 5, h 2 3, h 2 4, h 2 5, h 3 4, h 3 5,
    h 4 5]

/-- **The lattice area is at least the Euclidean area `N(a)ⁿ`.** -/
theorem normSq_pow_le_latticeArea (a : Q4) (n : ℕ) (k : Fin 6) : normSq a ^ n ≤ (latticeArea a n k : ℤ) := by
  have hE := euclidArea_sq a n k
  have hS : (latticeArea a n k : ℤ) =
      ∑ c : Fin 6, |wedge (side a n (plane k).1) (side a n (plane k).2) c| := by
    simp [latticeArea]
  have hsq := sum_sq_le_sq_sum (fun c => |wedge (side a n (plane k).1) (side a n (plane k).2) c|)
    (fun c => abs_nonneg _)
  simp only [sq_abs] at hsq
  rw [hE, ← hS] at hsq
  have hN : 0 ≤ normSq a ^ n := pow_nonneg (by unfold normSq; positivity) n
  have hL : (0 : ℤ) ≤ latticeArea a n k := Nat.cast_nonneg _
  nlinarith

/-- For `1 + i + j` one half-step gives lattice area seven in every plane (`CoarseLoopPairs.area_seven`); its
Euclidean area is three. -/
theorem latticeArea_α₃ (k : Fin 6) : latticeArea α₃ 1 k = 7 := area_seven k

/-- **The projected areas of `HalfStepPairs`' table**, from the bivector: `1 + i`, `2 + i`, `1 + i + j + k`. -/
theorem latticeArea_table :
    (∀ k, latticeArea (1, 1, 0, 0) 1 k = ![2, 4, 4, 4, 4, 2] k) ∧
    (∀ k, latticeArea (2, 1, 0, 0) 1 k = ![5, 9, 9, 9, 9, 5] k) ∧
    (∀ k, latticeArea (1, 1, 1, 1) 1 k = 8) := by
  decide +kernel

/-- **The lattice area of `1 + i + j` bounds every closed set on its coarse loop** (`SpatialClosedSet.seven_le_card`). -/
theorem latticeArea_le_closed (k : Fin 6) (C : Finset Face) (h : ClosedOn faceWord (coarseLoop k) C) :
    latticeArea α₃ 1 k ≤ C.card := by
  rw [latticeArea_α₃]
  exact seven_le_card k C h

/-- **The surface of the seven pairs has exactly the lattice area** (`CoarseLoopPairs.surface_card`). -/
theorem surface_card_eq_latticeArea (k : Fin 6) : (surface k).toFinset.card = latticeArea α₃ 1 k := by
  rw [surface_card, latticeArea_α₃]

/-- **On the lattice area the coarse letter is at most on the Euclidean area**: `(ℓ⁴)^{latticeArea} ≤ (ℓ⁴)^{qⁿ}`. -/
theorem coarse_areaLetter_le {ℓ : ℝ} (hℓ : |ℓ| ≤ 1) {a : Q4} {q : ℕ} (hq : normSq a = q) (n : ℕ) (k : Fin 6) :
    areaLetter ℓ (latticeArea a n k) ≤ areaLetter ℓ (q ^ n) := by
  apply areaLetter_anti hℓ
  have h := normSq_pow_le_latticeArea a n k
  rw [hq] at h
  exact_mod_cast h

/-- **Along the half-steps the letter on the lattice area of a coarse plaquette goes to zero.** -/
theorem coarse_areaLetter_tendsto_zero {ℓ : ℝ} (hℓ : |ℓ| < 1) {a : Q4} {q : ℕ} (hq : normSq a = q) (hq2 : 2 ≤ q)
    (k : Fin 6) : Tendsto (fun n => areaLetter ℓ (latticeArea a n k)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (areaLetter_tendsto_zero hℓ hq2)
    (fun _ => areaLetter_nonneg ℓ _) (fun n => coarse_areaLetter_le hℓ.le hq n k)

end areas

/-! ### 4. The class rate at the area coupling -/

section rate

variable (G : Gauge) {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-- The link term of the class rate, `1 − e^{−2β}/linkZ β`. -/
def linkTerm (β : ℝ) : ℝ := 1 - Real.exp (-(2 * β)) / linkZ G β

/-- At `β = 0` the link weight is one. -/
theorem linkZ_zero : linkZ G 0 = 1 := by
  simp [linkZ, linkWeight]

theorem linkTerm_zero : linkTerm G 0 = 0 := by
  simp [linkTerm]

/-- **The class rate is the classes' own exactly when the link term is no slower.** -/
theorem rate_eq_kappa_iff (β : ℝ) : ClassClock.rate G F β = F.kappa ↔ linkTerm G β ^ 2 ≤ F.kappa := by
  unfold ClassClock.rate linkTerm
  exact max_eq_left_iff

theorem rate_zero : ClassClock.rate G F 0 = F.kappa := by
  rw [rate_eq_kappa_iff, linkTerm_zero]
  simpa using F.kappa_nonneg

/-- **At a coupling whose link term is no slower than the classes, the decay rate is the classes'**:
`−½ log max(κ, ½)`, independent of the coupling. -/
theorem decayRate_eq_of_link {β : ℝ} (h : linkTerm G β ^ 2 ≤ F.kappa) :
    ClassClock.decayRate G F β = -Real.log (max F.kappa (1 / 2)) / 2 := by
  unfold ClassClock.decayRate
  rw [(rate_eq_kappa_iff G F β).2 h]

end rate

end YangMills.PlaquetteAngle

/-! ### 5. The door -/

namespace YangMills

open ClassClock PlaquetteAngle

/-- **The class model at the area coupling (open).** Every family with their history has, on some half-step family
with the bound and `κ < 1`, a class model of its descent with the half-step as the blocking step and a linear
clock, whose coupling has link term no slower than the classes. -/
def AreaClassInput : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∃ (ι : Type) (_ : Fintype ι) (F : HalfStepFamily ι), F.Ramanujan ∧ F.kappa < 1 ∧
      ∃ M : ClassBlockModel C F, linkTerm g.core M.β ^ 2 ≤ F.kappa

/-- The class model at the area coupling is a class model. -/
theorem classBlockInput_of_area (h : AreaClassInput) : ClassBlockInput := by
  intro g hg C hm
  obtain ⟨ι, hι, F, hR, hκ, M, -⟩ := h g hg C hm
  exact ⟨ι, hι, F, hR, hκ, ⟨M⟩⟩

/-- **The terminal from the class model at the area coupling.** -/
theorem jointExistenceWithGap_of_area (h : AreaClassInput) : JointExistenceWithGap :=
  jointExistenceWithGap_of_classBlock (classBlockInput_of_area h)

/-- **The rate the door gives depends on the classes only**: for a model at the area coupling, the rate of
`constructedUniformClustering_of_classBlock`, `decayRate · c`, is `−½ log max(κ, ½)` times the clock's constant. -/
theorem area_rate {g : GaugeGroup} {C : YM.Family g.core} {ι : Type} [Fintype ι] {F : HalfStepFamily ι}
    (M : ClassBlockModel C F) (h : linkTerm g.core M.β ^ 2 ≤ F.kappa) :
    decayRate g.core F M.β * M.c = -Real.log (max F.kappa (1 / 2)) / 2 * M.c := by
  rw [decayRate_eq_of_link g.core F h]

end YangMills

/-! ### 3′. The area law on their lattice is the area letter -/

namespace YangMills.PlaquetteAngle

open MeasureTheory Filter Topology
open YangMills.FluxSectors YangMills.VortexMerge YangMills.WilsonDoubling YangMills.VortexChain
  YangMills.KanazawaTheorem2 YangMills.KanazawaEndgame YangMills.WilsonAreaLaw

/-- The letter of the string tension `σ` at the spacing `a`: `e^{−σa²/4}`, so that a plaquette costs `e^{−σa²}`. -/
def tensionLetter (σ a : ℝ) : ℝ := Real.exp (-(σ * a ^ 2) / 4)

/-- **The physical area law is the area letter on the lattice area**: `e^{−σ(aR)(aT)} = (ℓ⁴)^{RT}` with
`ℓ = e^{−σa²/4}`. -/
theorem exp_area_eq_areaLetter (σ a : ℝ) (R T : ℕ) :
    Real.exp (-(σ * ((a * R) * (a * T)))) = areaLetter (tensionLetter σ a) (R * T) := by
  unfold areaLetter tensionLetter
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem tensionLetter_mem {σ a : ℝ} (hσ : 0 < σ) (ha : a ≠ 0) :
    0 < tensionLetter σ a ∧ tensionLetter σ a < 1 := by
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
  have h2 : 0 < a ^ 2 := by positivity
  have h3 := mul_pos hσ h2
  linarith

/-- **The cusp**: as the spacing goes to zero the letter of a fixed string tension tends to one. -/
theorem tensionLetter_tendsto (σ : ℝ) : Tendsto (tensionLetter σ) (𝓝 0) (𝓝 1) := by
  have hc : Continuous (tensionLetter σ) := by
    unfold tensionLetter
    fun_prop
  simpa [tensionLetter] using hc.tendsto 0

/-- The block gap of any letter at most one. -/
theorem block_gap_of_le_one {ℓ q : ℝ} (hℓ : ℓ ≤ 1) (hq : 0 ≤ q) : (√q - 1) ^ 2 ≤ q + 1 - 2 * √q * ℓ := by
  have h := Real.sq_sqrt hq
  have h0 : 0 ≤ √q := Real.sqrt_nonneg q
  nlinarith [mul_le_mul_of_nonneg_left hℓ h0]

/-- **The block gap of the area law's letter is at least `(√q − 1)²` at every spacing.** -/
theorem tension_block_gap {σ : ℝ} (hσ : 0 < σ) (a : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    (√q - 1) ^ 2 ≤ q + 1 - 2 * √q * tensionLetter σ a := by
  refine block_gap_of_le_one ?_ hq
  unfold tensionLetter
  rw [Real.exp_le_one_iff]
  have h2 : 0 ≤ σ * a ^ 2 := mul_nonneg hσ.le (sq_nonneg a)
  linarith

/-- **`FamilyWilsonArea` in the area letter**: every rectangle of the family's torus is bounded by `K` times the area
letter of the tension letter at the family's spacing, on the rectangle's area `R T`. -/
theorem familyWilsonArea_iff_letter {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order) (i : Axis) :
    FamilyWilsonArea C o i ↔ ∃ σ K : ℝ, 0 < σ ∧ 0 < K ∧ ∀ᶠ x in o.fuse,
      ∀ (y : Site (C.side x.1 x.2)) (p q' R T : ℕ), 2 ^ p * R = ((C.side x.1 x.2 : ℕ+) : ℕ) →
        2 ^ q' * T = ((C.side x.1 x.2 : ℕ+) : ℕ) → 1 ≤ p + q' →
        ‖∫ U, rect U y i timeAxis R T ∂wilsonLaw g (C.side x.1 x.2) (C.beta x.1 x.2) (coreHaar g)‖
          ≤ K * areaLetter (tensionLetter σ (C.S.a x.1)) (R * T) := by
  unfold FamilyWilsonArea
  simp_rw [exp_area_eq_areaLetter]

end YangMills.PlaquetteAngle

/-! ### 3″. The area law for the coarse plaquette's loop -/

namespace YangMills.PlaquetteAngle

open MeasureTheory Filter Topology
open YangMills.FluxSectors YangMills.VortexMerge YangMills.WilsonDoubling YangMills.VortexChain
  YangMills.KanazawaTheorem2 YangMills.KanazawaEndgame YangMills.WilsonAreaLaw

/-- The fine word of the coarse plaquette in the plane `k` after `n` half-steps by `a`, at the origin: each of its four
coarse links read as the staircase of its side (`WordHalfStep.stairWord`, `WordHalfStep.fineWord`). -/
def coarseWord (a : HalfBlock.Q4) (n : ℕ) (k : Fin 6) : List ((HalfBlock.Q4 × Fin 4) × Bool) :=
  WordHalfStep.fineWord (WordHalfStep.stairWord (side a n))
    (WordHalfStep.plaquette 0 (SpatialClosedSet.plane k).1 (SpatialClosedSet.plane k).2)

/-- **For `1 + i + j` and one half-step it is the staircase loop of `CoarseLoopPairs`**, whose smallest closed set is
seven. -/
theorem coarseWord_α₃ : ∀ k : Fin 6, coarseWord HalfBlock.α₃ 1 k = CoarseLoopPairs.steps k := by
  intro k; fin_cases k <;> rfl

/-- The coarse plaquette's loop as a walk of the public lattice (`YM.Lattice.Walk`): a forward link is a positive
step along its axis, a backward link a negative one. -/
def coarseWalk (a : HalfBlock.Q4) (n : ℕ) (k : Fin 6) : YM.Lattice.Walk :=
  (coarseWord a n k).map fun r => ⟨r.1.2, !r.2⟩

/-- The walk closes: its steps add to zero, for `1 + i + j` after one and two half-steps. -/
theorem coarseWalk_closed_α₃ : ∀ n ∈ [1, 2], ∀ k : Fin 6,
    ((coarseWalk HalfBlock.α₃ n k).map (YM.Lattice.Step.vec (R := ℤ))).sum = 0 := by
  decide +kernel

theorem length_coarseWalk_α₃ : ∀ k : Fin 6, (coarseWalk HalfBlock.α₃ 1 k).length = 12 := by
  decide +kernel

/-- **The scalar half-step by `2` gives the square of `FamilyWilsonArea`**: its coarse plaquette's walk is
`TomboulisYaffe.rectWalk` of the `2 × 2` square, in every plane. -/
theorem coarseWalk_two : ∀ k : Fin 6,
    coarseWalk (2, 0, 0, 0) 1 k =
      TomboulisYaffe.rectWalk (SpatialClosedSet.plane k).1 (SpatialClosedSet.plane k).2 2 2 := by
  decide +kernel

/-- The Wilson loop of a walk on the public lattice: `(1/d) tr` of its holonomy from `x`, as
`TomboulisYaffe.wilsonRect` for the rectangle. -/
def walkWilson {G : YM.Gauge} {n : YM.Lattice.Side} (U : YM.Wilson.Config G n) (x : YM.Lattice.Site n)
    (w : YM.Lattice.Walk) : ℂ :=
  (G.mat (YM.Lattice.travel U x w)).trace / G.repDim

theorem wilsonRect_eq_walkWilson {G : YM.Gauge} {n : YM.Lattice.Side} (U : YM.Wilson.Config G n)
    (x : YM.Lattice.Site n) (μ ν : Fin 4) (R T : ℕ) :
    TomboulisYaffe.wilsonRect U x μ ν R T = walkWilson U x (TomboulisYaffe.rectWalk μ ν R T) := rfl

theorem abs_tensionLetter_le {σ : ℝ} (hσ : 0 ≤ σ) (a : ℝ) : |tensionLetter σ a| ≤ 1 := by
  unfold tensionLetter
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  have h2 : 0 ≤ σ * a ^ 2 := mul_nonneg hσ (sq_nonneg a)
  linarith

/-- **The area law for the coarse plaquette's loop, on the lattice area (open).** Along the family, on its torus,
the Wilson loop of the coarse plaquette of `n` half-steps by `a`, in every plane and at every site, whose walk is
shorter than the side (so it does not wind), is at most `K` times the area letter of the tension letter on its
lattice area: `K e^{−σ a² · latticeArea}`. Beside `FamilyWilsonArea`, which is the same bound for rectangles in
one plane; the lattice area of `1 + i + j` is seven, its smallest closed set. -/
def FamilyCoarseArea {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order) (a : HalfBlock.Q4) :
    Prop :=
  ∃ σ K : ℝ, 0 < σ ∧ 0 < K ∧ ∀ᶠ x in o.fuse,
    ∀ (y : Site (C.side x.1 x.2)) (n : ℕ) (k : Fin 6),
      (coarseWalk a n k).length < ((C.side x.1 x.2 : ℕ+) : ℕ) →
      ‖∫ U, walkWilson (G := g.core) (n := C.side x.1 x.2) U y (coarseWalk a n k)
          ∂wilsonLaw g (C.side x.1 x.2) (C.beta x.1 x.2) (coreHaar g)‖
        ≤ K * areaLetter (tensionLetter σ (C.S.a x.1)) (latticeArea a n k)

/-- The same on the Euclidean area `qⁿ` (`N(a) = q`): the weaker form, the one a continuum area law gives. -/
def FamilyCoarseEuclidArea {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order) (a : HalfBlock.Q4)
    (q : ℕ) : Prop :=
  ∃ σ K : ℝ, 0 < σ ∧ 0 < K ∧ ∀ᶠ x in o.fuse,
    ∀ (y : Site (C.side x.1 x.2)) (n : ℕ) (k : Fin 6),
      (coarseWalk a n k).length < ((C.side x.1 x.2 : ℕ+) : ℕ) →
      ‖∫ U, walkWilson (G := g.core) (n := C.side x.1 x.2) U y (coarseWalk a n k)
          ∂wilsonLaw g (C.side x.1 x.2) (C.beta x.1 x.2) (coreHaar g)‖
        ≤ K * areaLetter (tensionLetter σ (C.S.a x.1)) (q ^ n)

/-- **The area law on the lattice area gives it on the Euclidean area** (`coarse_areaLetter_le`). -/
theorem familyCoarseEuclidArea_of_lattice {g : GaugeGroup} {C : YM.Family g.core} {o : YM.Extraction.Order}
    {a : HalfBlock.Q4} {q : ℕ} (hq : HalfBlock.normSq a = q) (h : FamilyCoarseArea C o a) :
    FamilyCoarseEuclidArea C o a q := by
  obtain ⟨σ, K, hσ, hK, hev⟩ := h
  refine ⟨σ, K, hσ, hK, hev.mono fun x hx y n k hlen => (hx y n k hlen).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (coarse_areaLetter_le (abs_tensionLetter_le hσ.le _) hq n k) hK.le

end YangMills.PlaquetteAngle

/-! ### 6. The coarse loops to the class route: the coupling of the model -/

namespace YangMills.PlaquetteAngle

open MeasureTheory Filter Topology
open YangMills.FluxSectors YangMills.VortexMerge YangMills.WilsonDoubling YangMills.VortexChain
  YangMills.KanazawaTheorem2 YangMills.KanazawaEndgame YangMills.WilsonAreaLaw

/-- The area letter of the tension letter on `L` plaquettes is `e^{−σ a² L}`. -/
theorem areaLetter_tension (σ a : ℝ) (L : ℕ) :
    areaLetter (tensionLetter σ a) L = Real.exp (-(σ * (a ^ 2 * L))) := by
  unfold areaLetter tensionLetter
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- **The coarse loops of the half-step by `α` are uniformly at most `ε` beyond a physical area**: along the
extraction, every coarse plaquette's Wilson loop whose walk is shorter than the side and whose physical lattice area
`a² · latticeArea` is at least `A₀`. -/
def CoarseSmall {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order) (α : HalfBlock.Q4) (ε : ℝ) :
    Prop :=
  ∃ A₀ : ℝ, ∀ᶠ x in o.fuse,
    ∀ (y : Site (C.side x.1 x.2)) (n : ℕ) (k : Fin 6),
      (coarseWalk α n k).length < ((C.side x.1 x.2 : ℕ+) : ℕ) →
      A₀ ≤ C.S.a x.1 ^ 2 * latticeArea α n k →
      ‖∫ U, walkWilson (G := g.core) (n := C.side x.1 x.2) U y (coarseWalk α n k)
          ∂wilsonLaw g (C.side x.1 x.2) (C.beta x.1 x.2) (coreHaar g)‖ ≤ ε

/-- **The area law makes the coarse loops small, uniformly along the family**: for every `ε > 0`, beyond the
physical area `A₀ = log(K/ε)/σ` every coarse loop is at most `ε`. -/
theorem coarseSmall_of_area {g : GaugeGroup} {C : YM.Family g.core} {o : YM.Extraction.Order}
    {α : HalfBlock.Q4} (h : FamilyCoarseArea C o α) {ε : ℝ} (hε : 0 < ε) : CoarseSmall C o α ε := by
  obtain ⟨σ, K, hσ, hK, hev⟩ := h
  refine ⟨Real.log (K / ε) / σ, hev.mono fun x hx y n k hlen hA => (hx y n k hlen).trans ?_⟩
  rw [areaLetter_tension]
  have hle : -(σ * (C.S.a x.1 ^ 2 * (latticeArea α n k : ℝ))) ≤ -(σ * (Real.log (K / ε) / σ)) := by
    have := mul_le_mul_of_nonneg_left hA hσ.le
    linarith
  have hA0 : σ * (Real.log (K / ε) / σ) = Real.log (K / ε) := by field_simp
  calc K * Real.exp (-(σ * (C.S.a x.1 ^ 2 * (latticeArea α n k : ℝ))))
      ≤ K * Real.exp (-(σ * (Real.log (K / ε) / σ))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hK.le
    _ = ε := by
        rw [hA0, Real.exp_neg, Real.exp_log (div_pos hK hε)]
        field_simp

end YangMills.PlaquetteAngle

/-! ### 6′. The door from the coarse loops -/

namespace YangMills

open ClassClock PlaquetteAngle

/-- **The area law for the coarse loops, for every family (open).** Every family with `Makes` has an extraction and
a half-step whose coarse loops satisfy `FamilyCoarseArea`. -/
def FamilyCoarseAreaAll : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∃ (o : YM.Extraction.Order) (α : HalfBlock.Q4), FamilyCoarseArea C o α

/-- **The class model at the coarse coupling (open).** Every family with `Makes` has a half-step family with the
bound and `0 < κ < 1` such that, whenever the coarse loops of a half-step are uniformly at most `ε > 0` beyond a
physical area (`CoarseSmall`), there is a class model of its descent (`ClassClock.ClassBlockModel`) whose link term
squared is at most `ε`: the model's coupling is read from the coarse loops. -/
def CoarseClassInput : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∃ (ι : Type) (_ : Fintype ι) (F : HalfStepFamily ι), F.Ramanujan ∧ 0 < F.kappa ∧ F.kappa < 1 ∧
      ∀ (o : YM.Extraction.Order) (α : HalfBlock.Q4) (ε : ℝ), 0 < ε → CoarseSmall C o α ε →
        ∃ M : ClassBlockModel C F, linkTerm g.core M.β ^ 2 ≤ ε

/-- **The coarse loops give the class model at the area coupling**: the area law makes the coarse loops at most
`κ` beyond a physical area (`coarseSmall_of_area`), and the model read there has link term no slower than the
classes. -/
theorem areaClassInput_of_coarse (hA : FamilyCoarseAreaAll) (hM : CoarseClassInput) : AreaClassInput := by
  intro g hg C hm
  obtain ⟨ι, hι, F, hR, hκ0, hκ1, hmod⟩ := hM g hg C hm
  obtain ⟨o, α, harea⟩ := hA g hg C hm
  obtain ⟨M, hMβ⟩ := hmod o α F.kappa hκ0 (coarseSmall_of_area harea hκ0)
  exact ⟨ι, hι, F, hR, hκ1, M, hMβ⟩

/-- **The terminal from the area law for coarse loops and the class model at the coarse coupling**:
`FamilyCoarseAreaAll` and `CoarseClassInput` → `AreaClassInput` → `ClassBlockInput` → `JointExistenceWithGap`. -/
theorem jointExistenceWithGap_of_coarseArea (hA : FamilyCoarseAreaAll) (hM : CoarseClassInput) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_area (areaClassInput_of_coarse hA hM)

end YangMills
