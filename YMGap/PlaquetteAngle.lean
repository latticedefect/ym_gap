import YMGap.LetterFlip
import YMGap.LadderGap
import YMGap.ClassClock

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
`areaLetter_mul`: `areaLetter ℓ (q A) = areaLetter ℓ A ^ q`. A half-step of norm `q` is a similarity of scale `√q`
(`HalfBlock.normSq_mul`), so a coarse plaquette after `k` half-steps spans `q^k` fine ones;
**`areaLetter_tendsto_zero`**: for `|ℓ| < 1` and `q ≥ 2`, `areaLetter ℓ (q^k) → 0`.

**3. The class rate at the area coupling.** `linkTerm G β = 1 − e^{−2β}/linkZ β`. `linkZ_zero`, `linkTerm_zero`:
at `β = 0` the link weight is one and the link term is `0`. **`rate_eq_kappa_iff`**: the class rate is the classes'
own `F.kappa` exactly when the link term squared is at most `F.kappa`; `rate_zero`: so at `β = 0`.
**`decayRate_eq_of_link`**: then the decay rate is `−½ log max(F.kappa, ½)`, which depends on `q` and not on the
coupling.

**4. The door.** **`AreaClassInput`** (open): every family with `Makes` has, on some half-step family with the
bound and `κ < 1`, a class model of its descent (`ClassClock.ClassBlockModel`) whose coupling has link term no
slower than the classes. `classBlockInput_of_area`, door **`jointExistenceWithGap_of_area`**, and
`area_rate`: the rate the door gives is `−½ log max(κ, ½)` times the clock's constant, whatever the coupling of the
family.

## What is not here

* **The area statement on their lattice.** That the half-step of norm `q` carries the plaquette letter `ℓ⁴` of the
  submission's theory at its coupling to the letter `(ℓ⁴)^q` of a loop of area `q` is not stated on their lattice:
  the half-step between finite tori is not set up (`WordHalfStep.lean`, "What is not here"), and an area law is
  the open item of the route of vortices (PLAN, R7). `areaLetter` is a number, not a Wilson loop.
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

/-! ### 3. The class rate at the area coupling -/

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

/-! ### 4. The door -/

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
