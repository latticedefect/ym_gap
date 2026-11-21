import YMGap.ErgoStiffness
import YMGap.StiffnessDoor

/-!
# The stiffness of a pinned cell is the stiffness of a pair: the stiffness door read as an ergosphere (2026-11-21)

## Where this comes from

Tom, 2026-11-21: "the stiffness is the erosphere and before it changes down a run e.g. the fundemental quantization
of quantum gravity"; asked whether to join the pair stiffness of `ErgoStiffness` to the cell stiffness of the
stiffness door: "Yes, join them".

## What was already here (the check first)

* `PinnedStiffness`: `cellZ β ν τ` (the partition function of a cell under a twist `τ` of its plaquettes),
  **`stiffness β ν τ = 2 log Z(1) − log Z(τ) − log Z(τ⁻¹)`** (the second difference of the free energy in the
  twist), `cellZ_pos`, **`stiffness_le`** (`≤ 2β · fieldEnergy τ`, every probability law), `pinned_stiffness_le`.
* `StiffnessDoor`: `StiffnessBound g β b` (every pinned cell, every twist of field energy at most one, has stiffness
  at most `b`), `stiffnessBound_two_beta`, the open `PinnedMixing`, the door `jointExistenceWithGap_of_pinnedMixing`.
* `StiffnessIteration`, `ReferenceStiffness`: the infinitesimal form `cellStiff`, `StiffAt`, the open iteration.
* `ErgoStiffness` (the same day): `pairStiff x y = y/(x + y)` for a pair of levels, `pairStiff_eq_ergo` (it is the
  equatorial thickness of the ergoregion over the ergosurface's radius), `pairStiff_eq_velocity`.
  `SurfaceGravity`: `velocity`, **`velocity_sq`** (the velocity of a pair at twice the period).

Not written: that the stiffness of the door is a pair stiffness.

## What is here

**Every cell under every twist is a pair.** For three positive numbers `Z(1)`, `Z(τ)`, `Z(τ⁻¹)` put
`x + y = Z(1)` and `x − y = √(Z(τ) Z(τ⁻¹))` (`pairX`, `pairY`): the untwisted partition function is the radius of the
ergosurface, and the geometric mean of the two twisted ones is what the twist leaves.

* **`secondDiff_eq_velocity`**: `2 log Z(1) − log Z(τ) − log Z(τ⁻¹) = −2 log (velocity x y)`.
* `cellX`, `cellY`: that pair for a cell. **`stiffness_eq_velocity`**, **`stiffness_eq_pairStiff`**: for every
  probability law and every twist, with no hypothesis,
  `PinnedStiffness.stiffness β ν τ = −2 log (1 − 2 · pairStiff (cellX) (cellY))`.
  **`stiffness_eq_ergo`**: the same with the ergoregion written out: `1 − 2 · (equatorial thickness)/(radius)`.
* **`stiffness_le_iff_velocity`**, **`stiffness_le_iff_pairStiff`**: `stiffness ≤ b` exactly when the velocity is at
  least `e^{−b/2}`, exactly when the ergoregion's share is at most `(1 − e^{−b/2})/2`.
* **`pairStiff_cell_le`** (from `stiffness_le`, no hypothesis): for `β ≥ 0` the ergoregion of every cell under every
  twist has share at most `(1 − e^{−β · fieldEnergy τ})/2`.
* **`stiffnessBound_iff_pair`**: `StiffnessDoor.StiffnessBound g β b` is the statement that the ergoregion of every
  pinned cell, under every twist of field energy at most one, has share at most `(1 − e^{−b/2})/2`.

**The stiffness of a pair when the period doubles.** `doorStiff x y = −2 log (velocity x y)`.

* **`doorStiff_double`**: `doorStiff (x², y²) = 2 log cosh (doorStiff x y / 2)`: the map of one doubling, exact.
  `two_log_cosh_eq`: `2 log cosh (h/2) = h − 2 log (2/(1 + e^{−h}))`; **`two_log_cosh_lt`**,
  **`doorStiff_double_lt`**: each doubling of the period lowers the stiffness of a pair, by exactly
  `2 log (2/(1 + e^{−h}))`: close to `2 log 2` while the pair is stiff, and the stiffness squares once it is small.

**The rungs at the door.** `neg_two_mul_le_log`; **`doorStiffE_iterate_le`**: the door's stiffness of the pair of an
icosian after `k` rungs is at most `8 φ^{−4k} · perp/par`, once that is below `2` (an identity of the levels of
`E₈`, with a bound; the number of rungs per unit of physical time is not fixed by it).

## What it gives

The quantity the stiffness door bounds is a pair stiffness, exactly and for every cell: the door's hypothesis and
the ergosphere are one statement. For a pair, the iteration in the period is not an estimate: one doubling is the
map `h ↦ 2 log cosh (h/2)`, a definite drop.

## What is not here

* **The iteration in space.** `StiffIterationAt`, `IteratesFrom` ask the stiffness of the cells of side `R' ≥ R`
  from that of side `R`: a cell twice as wide, not a period twice as long. `doorStiff_double` is the second; no
  theorem here gives the first, and the open inputs of `StiffnessIteration` and `ReferenceStiffness` are not
  touched.
* **The infinitesimal form.** `StiffnessIteration.cellStiff` (contact minus the variance of the current) is not
  joined to `stiffness`; only the finite-twist stiffness of `PinnedStiffness` is.
* **The doors for connected groups.** `PinnedMixing` and the other all-group inputs are false at `SO(3) × ℤ/2`
  (`SO3Defect`); they are not restated here.
* That `√(Z(τ) Z(τ⁻¹)) ≤ Z(1)` (a nonnegative stiffness, `cellY ≥ 0`) is not proved for a pinned cell.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

namespace StiffnessPair

open MeasureTheory PinnedStiffness StiffnessDoor ErgoStiffness SurfaceGravity
open E8Block CubeSkeleton PlaquetteLevels
open scoped goldenRatio

/-! ## The pair of three partition functions -/

/-- The outer level of the pair: `(Z(1) + √(Z(τ) Z(τ⁻¹)))/2`. -/
def pairX (Z1 Zt Zi : ℝ) : ℝ := (Z1 + Real.sqrt (Zt * Zi)) / 2

/-- The inner level of the pair: `(Z(1) − √(Z(τ) Z(τ⁻¹)))/2`. -/
def pairY (Z1 Zt Zi : ℝ) : ℝ := (Z1 - Real.sqrt (Zt * Zi)) / 2

lemma pairX_add_pairY (Z1 Zt Zi : ℝ) : pairX Z1 Zt Zi + pairY Z1 Zt Zi = Z1 := by
  unfold pairX pairY
  ring

lemma pairX_sub_pairY (Z1 Zt Zi : ℝ) : pairX Z1 Zt Zi - pairY Z1 Zt Zi = Real.sqrt (Zt * Zi) := by
  unfold pairX pairY
  ring

lemma pairY_le_pairX (Z1 Zt Zi : ℝ) : pairY Z1 Zt Zi ≤ pairX Z1 Zt Zi := by
  have h := Real.sqrt_nonneg (Zt * Zi)
  unfold pairX pairY
  linarith

lemma velocity_pair (Z1 Zt Zi : ℝ) :
    velocity (pairX Z1 Zt Zi) (pairY Z1 Zt Zi) = Real.sqrt (Zt * Zi) / Z1 := by
  unfold SurfaceGravity.velocity
  rw [pairX_sub_pairY, pairX_add_pairY]

lemma velocity_pair_pos {Z1 Zt Zi : ℝ} (h1 : 0 < Z1) (ht : 0 < Zt) (hi : 0 < Zi) :
    0 < velocity (pairX Z1 Zt Zi) (pairY Z1 Zt Zi) := by
  rw [velocity_pair]
  exact div_pos (Real.sqrt_pos.mpr (mul_pos ht hi)) h1

/-- **The second difference of three logarithms is `−2 log` of the velocity of their pair.** -/
theorem secondDiff_eq_velocity {Z1 Zt Zi : ℝ} (h1 : 0 < Z1) (ht : 0 < Zt) (hi : 0 < Zi) :
    2 * Real.log Z1 - Real.log Zt - Real.log Zi
      = -(2 * Real.log (velocity (pairX Z1 Zt Zi) (pairY Z1 Zt Zi))) := by
  rw [velocity_pair, Real.log_div (Real.sqrt_pos.mpr (mul_pos ht hi)).ne' h1.ne',
    Real.log_sqrt (mul_pos ht hi).le, Real.log_mul ht.ne' hi.ne']
  ring

lemma one_sub_two_pairStiff {x y : ℝ} (h : x + y ≠ 0) : 1 - 2 * pairStiff x y = velocity x y := by
  rw [pairStiff_eq_velocity h]
  ring

/-! ## The cell of the stiffness door -/

variable {g : GaugeGroup} {l : ℕ+}

/-- The outer level of the pair of a cell under a twist. -/
def cellX (β : ℝ) (ν : Measure (Configuration g l)) (τ : Site l × Directions → g.image) : ℝ :=
  pairX (cellZ β ν fun _ => 1) (cellZ β ν τ) (cellZ β ν fun p => (τ p)⁻¹)

/-- The inner level of the pair of a cell under a twist. -/
def cellY (β : ℝ) (ν : Measure (Configuration g l)) (τ : Site l × Directions → g.image) : ℝ :=
  pairY (cellZ β ν fun _ => 1) (cellZ β ν τ) (cellZ β ν fun p => (τ p)⁻¹)

/-- The radius of the ergosurface of the cell's pair is the untwisted partition function. -/
lemma cellX_add_cellY (β : ℝ) (ν : Measure (Configuration g l)) (τ : Site l × Directions → g.image) :
    cellX β ν τ + cellY β ν τ = cellZ β ν fun _ => 1 :=
  pairX_add_pairY _ _ _

lemma cell_velocity_pos (β : ℝ) (ν : Measure (Configuration g l)) [IsProbabilityMeasure ν]
    (τ : Site l × Directions → g.image) : 0 < velocity (cellX β ν τ) (cellY β ν τ) :=
  velocity_pair_pos (cellZ_pos β ν _) (cellZ_pos β ν τ) (cellZ_pos β ν _)

/-- **The stiffness of the door is `−2 log` of the velocity of the cell's pair**, for every law and every twist. -/
theorem stiffness_eq_velocity (β : ℝ) (ν : Measure (Configuration g l)) [IsProbabilityMeasure ν]
    (τ : Site l × Directions → g.image) :
    stiffness β ν τ = -(2 * Real.log (velocity (cellX β ν τ) (cellY β ν τ))) := by
  unfold stiffness cellX cellY
  exact secondDiff_eq_velocity (cellZ_pos β ν _) (cellZ_pos β ν τ) (cellZ_pos β ν _)

/-- **The stiffness of the door is a pair stiffness**: `−2 log (1 − 2 · pairStiff)`. -/
theorem stiffness_eq_pairStiff (β : ℝ) (ν : Measure (Configuration g l)) [IsProbabilityMeasure ν]
    (τ : Site l × Directions → g.image) :
    stiffness β ν τ = -(2 * Real.log (1 - 2 * pairStiff (cellX β ν τ) (cellY β ν τ))) := by
  have hne : cellX β ν τ + cellY β ν τ ≠ 0 := by
    rw [cellX_add_cellY]
    exact (cellZ_pos β ν _).ne'
  rw [one_sub_two_pairStiff hne, stiffness_eq_velocity]

/-- **The stiffness of the door, with the ergoregion written out**: `1 − 2 · (equatorial thickness)/(radius)`. -/
theorem stiffness_eq_ergo (β : ℝ) (ν : Measure (Configuration g l)) [IsProbabilityMeasure ν]
    (τ : Site l × Directions → g.image) :
    stiffness β ν τ = -(2 * Real.log (1 - 2 *
      ((ergoOut ((cellX β ν τ + cellY β ν τ) / 2) (cellX β ν τ * cellY β ν τ) 0
          - ergoOut ((cellX β ν τ + cellY β ν τ) / 2) (cellX β ν τ * cellY β ν τ) 1)
        / ergoOut ((cellX β ν τ + cellY β ν τ) / 2) (cellX β ν τ * cellY β ν τ) 0))) := by
  have hpos : 0 < cellX β ν τ + cellY β ν τ := by
    rw [cellX_add_cellY]
    exact cellZ_pos β ν _
  rw [stiffness_eq_pairStiff, pairStiff_eq_ergo hpos (pairY_le_pairX _ _ _)]

/-- `stiffness ≤ b` exactly when the velocity of the cell's pair is at least `e^{−b/2}`. -/
theorem stiffness_le_iff_velocity (β : ℝ) (ν : Measure (Configuration g l)) [IsProbabilityMeasure ν]
    (τ : Site l × Directions → g.image) (b : ℝ) :
    stiffness β ν τ ≤ b ↔ Real.exp (-(b / 2)) ≤ velocity (cellX β ν τ) (cellY β ν τ) := by
  rw [stiffness_eq_velocity, ← Real.le_log_iff_exp_le (cell_velocity_pos β ν τ)]
  constructor <;> intro h <;> linarith

/-- **`stiffness ≤ b` exactly when the ergoregion's share is at most `(1 − e^{−b/2})/2`.** -/
theorem stiffness_le_iff_pairStiff (β : ℝ) (ν : Measure (Configuration g l)) [IsProbabilityMeasure ν]
    (τ : Site l × Directions → g.image) (b : ℝ) :
    stiffness β ν τ ≤ b ↔ pairStiff (cellX β ν τ) (cellY β ν τ) ≤ (1 - Real.exp (-(b / 2))) / 2 := by
  have hne : cellX β ν τ + cellY β ν τ ≠ 0 := by
    rw [cellX_add_cellY]
    exact (cellZ_pos β ν _).ne'
  rw [stiffness_le_iff_velocity, ← one_sub_two_pairStiff hne]
  constructor <;> intro h <;> linarith

/-- **The ergoregion of every cell under every twist** has share at most `(1 − e^{−β · fieldEnergy τ})/2`. -/
theorem pairStiff_cell_le {β : ℝ} (hβ : 0 ≤ β) (ν : Measure (Configuration g l)) [IsProbabilityMeasure ν]
    (τ : Site l × Directions → g.image) :
    pairStiff (cellX β ν τ) (cellY β ν τ) ≤ (1 - Real.exp (-(β * fieldEnergy τ))) / 2 := by
  have h := (stiffness_le_iff_pairStiff β ν τ (2 * β * fieldEnergy τ)).mp (stiffness_le hβ ν τ)
  rwa [show 2 * β * fieldEnergy τ / 2 = β * fieldEnergy τ by ring] at h

/-- **The stiffness bound of the door, as a bound on ergoregions**: `StiffnessBound g β b` says that the ergoregion
of every pinned cell, under every twist of field energy at most one, has share at most `(1 − e^{−b/2})/2`. -/
theorem stiffnessBound_iff_pair (g : GaugeGroup) (β b : ℝ) :
    StiffnessBound g β b ↔
      ∀ (l : ℕ+) (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (V : Configuration g l)
        (τ : Site l × Directions → g.image), fieldEnergy τ ≤ 1 →
          pairStiff (cellX β (pinnedLaw Λ g.core.probHaar V) τ) (cellY β (pinnedLaw Λ g.core.probHaar V) τ)
            ≤ (1 - Real.exp (-(b / 2))) / 2 := by
  haveI hP : @IsProbabilityMeasure g.image (inferInstance : MeasurableSpace g.image) g.core.probHaar :=
    inferInstanceAs (IsProbabilityMeasure g.core.probHaar)
  constructor
  · intro h l Λ _ V τ hτ
    exact (stiffness_le_iff_pairStiff β _ τ b).mp (h l Λ V τ hτ)
  · intro h l Λ _ V τ hτ
    exact (stiffness_le_iff_pairStiff β _ τ b).mpr (h l Λ V τ hτ)

/-! ## The stiffness of a pair when the period doubles -/

/-- The stiffness of a pair of levels, in the door's form: `−2 log (velocity)`. -/
def doorStiff (x y : ℝ) : ℝ := -(2 * Real.log (velocity x y))

lemma doorStiff_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : y < x) : 0 < doorStiff x y := by
  have hv : 0 < velocity x y := div_pos (sub_pos.mpr hxy) (add_pos hx hy)
  have hv1 : velocity x y < 1 := by
    unfold SurfaceGravity.velocity
    rw [div_lt_one (add_pos hx hy)]
    linarith
  have h := Real.log_neg hv hv1
  unfold doorStiff
  linarith

/-- **One doubling of the period**: `doorStiff (x², y²) = 2 log cosh (doorStiff x y / 2)`. -/
theorem doorStiff_double {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : y < x) :
    doorStiff (x ^ 2) (y ^ 2) = 2 * Real.log (Real.cosh (doorStiff x y / 2)) := by
  have hv : 0 < velocity x y := div_pos (sub_pos.mpr hxy) (add_pos hx hy)
  have hinv : (velocity x y)⁻¹ * velocity x y = 1 := inv_mul_cancel₀ hv.ne'
  have e : (velocity x y + (velocity x y)⁻¹) / 2 = (2 * velocity x y / (1 + velocity x y ^ 2))⁻¹ := by
    rw [inv_div, eq_div_iff (by positivity)]
    linear_combination hinv
  unfold doorStiff
  rw [velocity_sq hx hy, show -(2 * Real.log (velocity x y)) / 2 = -Real.log (velocity x y) by ring,
    Real.cosh_neg, Real.cosh_log hv, e, Real.log_inv]
  ring

/-- `2 log cosh (h/2) = h − 2 log (2/(1 + e^{−h}))`. -/
theorem two_log_cosh_eq (h : ℝ) :
    2 * Real.log (Real.cosh (h / 2)) = h - 2 * Real.log (2 / (1 + Real.exp (-h))) := by
  have hE : 0 < 1 + Real.exp (-h) := by positivity
  have e : Real.cosh (h / 2) = Real.exp (h / 2) * (2 / (1 + Real.exp (-h)))⁻¹ := by
    rw [Real.cosh_eq, inv_div, show -(h / 2) = h / 2 + -h by ring, Real.exp_add]
    ring
  rw [e, Real.log_mul (Real.exp_pos _).ne' (inv_ne_zero (div_pos two_pos hE).ne'), Real.log_exp,
    Real.log_inv]
  ring

/-- **A doubling lowers a positive stiffness.** -/
theorem two_log_cosh_lt {h : ℝ} (hh : 0 < h) : 2 * Real.log (Real.cosh (h / 2)) < h := by
  rw [two_log_cosh_eq]
  have hE : Real.exp (-h) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hE0 := Real.exp_pos (-h)
  have h1 : 1 < 2 / (1 + Real.exp (-h)) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have h2 := Real.log_pos h1
  linarith

/-- **Each doubling of the period lowers the stiffness of a pair.** -/
theorem doorStiff_double_lt {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : y < x) :
    doorStiff (x ^ 2) (y ^ 2) < doorStiff x y := by
  rw [doorStiff_double hx hy hxy]
  exact two_log_cosh_lt (doorStiff_pos hx hy hxy)

/-! ## The rungs of `E₈` at the door -/

lemma neg_two_mul_le_log {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) : -(2 * u) ≤ Real.log (1 - u) := by
  have hpos : 0 < 1 - u := by linarith
  have h12 : (0 : ℝ) < 1 + 2 * u := by linarith
  have hE : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
  rw [Real.le_log_iff_exp_le hpos]
  calc Real.exp (-(2 * u)) = (Real.exp (2 * u))⁻¹ := Real.exp_neg _
    _ ≤ (1 + 2 * u)⁻¹ := inv_anti₀ h12 hE
    _ ≤ 1 - u := by
        rw [inv_eq_one_div, div_le_iff₀ h12]
        nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 1 - 2 * u)]

/-- **The door's stiffness of the pair of an icosian after `k` rungs** is at most `8 φ^{−4k} · perp/par`, once
`φ^{−4k} · perp/par ≤ 1/4`. -/
theorem doorStiffE_iterate_le (x : Ico) (hp : 0 < Ico.par x) (hq : 0 < Ico.perp x) (k : ℕ)
    (hsmall : φ⁻¹ ^ (4 * k) * (Ico.perp x / Ico.par x) ≤ 1 / 4) :
    doorStiff (Ico.par (Ico.up^[k] x)) (Ico.perp (Ico.up^[k] x))
      ≤ 8 * (φ⁻¹ ^ (4 * k) * (Ico.perp x / Ico.par x)) := by
  have hP := par_iter_pos x hp k
  have hQ := perp_iter_pos x hq k
  have hs := stiffE_iterate_le x hp hq k
  have hs0 : 0 ≤ stiffE (Ico.up^[k] x) := by
    unfold stiffE pairStiff
    positivity
  have hne : Ico.par (Ico.up^[k] x) + Ico.perp (Ico.up^[k] x) ≠ 0 := (add_pos hP hQ).ne'
  have hv : velocity (Ico.par (Ico.up^[k] x)) (Ico.perp (Ico.up^[k] x)) = 1 - 2 * stiffE (Ico.up^[k] x) :=
    (one_sub_two_pairStiff hne).symm
  have hlog := neg_two_mul_le_log (u := 2 * stiffE (Ico.up^[k] x)) (by linarith) (by linarith)
  unfold doorStiff
  rw [hv]
  linarith

end StiffnessPair

end YangMills
