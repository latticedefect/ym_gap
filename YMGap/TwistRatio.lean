import YMGap.PinnedStiffness

/-!
# The twist ratio of a cell from its stiffness: the vortex free energy (2026-11-22)

Tom, 2026-11-22: "Yes, build it" (the first Wilson lemma toward P3 of `ProofPath`, after reading that P3 is not a port
of the O(3) paper's decorrelation; and "shouldn't this line up with qcd/qft and feynman path integrals").

**Why.** The O(3) decorrelation resamples coarse orientation variables whose conditional law minorizes Haar measure
when the stiffness is small. The Wilson law has no global orientation. Its counterpart of a coarse variable is the
flux through a cell, and the cost of inserting a flux is the twisted-to-untwisted ratio of the cell's partition
function: 't Hooft's vortex free energy, the standard order parameter for confinement. This file ties that ratio to the
stiffness, exactly, for the discrete stiffness of `PinnedStiffness`: `stiffness β ν τ = 2 log Z(1) − log Z(τ) −
log Z(τ⁻¹)`, for any probability measure `ν` on the configurations (the pinned law of a cell included).

**What is proved.**
* **`cellZ_mul_inv`**: `Z(τ) · Z(τ⁻¹) = Z(1)² · e^{−stiffness τ}`, exactly.
* `sqrt_cellZ_mul_inv`, **`max_cellZ_ge`**: the geometric mean of the two twisted partition functions is
  `Z(1) e^{−stiffness/2}`, so one of `τ`, `τ⁻¹` costs at most half the stiffness.
* **`cellZ_of_involutive`**, **`vortexFreeEnergy_eq`**: for a twist equal to its inverse at every plaquette (the
  centre element `−1` of `SU(2)` on any set of plaquettes, `involutive_sheet`), `Z(τ) = Z(1) e^{−stiffness τ / 2}`: the
  vortex free energy `log Z(1) − log Z(τ)` is exactly half the stiffness.
* **`cellZ_ge_of_le`**: if the inverse twist costs something (`Z(τ⁻¹) ≤ Z(1)`, which holds for centre twists of the
  periodic torus, `FluxSectors.abs_twistZ_le`), then `Z(τ) ≥ Z(1) e^{−stiffness τ}`.
* `cellZ_ge_of_stiffness_le`, `cellZ_ge_of_involutive_le`: the same with a bound `θ` on the stiffness; and with their
  starting bound (`stiffness_le`), `cellZ_involutive_ge_start`: `Z(τ) ≥ Z(1) e^{−β · fieldEnergy τ}`.

**What it does not do.** `StiffAt` in `StiffnessIteration` bounds the curvature of the free energy at zero twist
(`cellStiff`), not this second difference at a finite twist; the two are not related here. A coupling or cluster
expansion at the coarse scale, which would turn a minorized flux into decay, is not built. And by
`CubeA1gTwistRatio.no_ratio_criterion`, twist ratios alone cannot give the cube rung S6: the ratios fix the share of a
sector, not the spectrum inside it. P3 stays open.
-/

set_option autoImplicit false
noncomputable section

namespace YangMills

namespace TwistRatio

open MeasureTheory PinnedStiffness

variable {g : GaugeGroup} {l : ℕ+} (β : ℝ) (ν : Measure (Configuration g l)) [IsProbabilityMeasure ν]
  (τ : Site l × Directions → g.image)

/-- **The product of the two twisted partition functions is fixed by the stiffness**:
`Z(τ) · Z(τ⁻¹) = Z(1)² · e^{−stiffness τ}`. -/
theorem cellZ_mul_inv :
    cellZ β ν τ * cellZ β ν (fun p => (τ p)⁻¹)
      = (cellZ β ν fun _ => (1 : g.image)) ^ 2 * Real.exp (-(stiffness β ν τ)) := by
  have hZ1 := cellZ_pos β ν (fun _ => (1 : g.image))
  have hZt := cellZ_pos β ν τ
  have hZi := cellZ_pos β ν (fun p => (τ p)⁻¹)
  have e : -(stiffness β ν τ) = Real.log (cellZ β ν τ) + Real.log (cellZ β ν fun p => (τ p)⁻¹)
      - ((2 : ℕ) : ℝ) * Real.log (cellZ β ν fun _ => (1 : g.image)) := by
    unfold stiffness; push_cast; ring
  rw [e, Real.exp_sub, Real.exp_add, Real.exp_nat_mul, Real.exp_log hZt, Real.exp_log hZi, Real.exp_log hZ1]
  field_simp

/-- **The geometric mean of the two twisted partition functions** is `Z(1) e^{−stiffness/2}`. -/
theorem sqrt_cellZ_mul_inv :
    Real.sqrt (cellZ β ν τ * cellZ β ν (fun p => (τ p)⁻¹))
      = (cellZ β ν fun _ => (1 : g.image)) * Real.exp (-(stiffness β ν τ) / 2) := by
  have hZ1 := cellZ_pos β ν (fun _ => (1 : g.image))
  rw [cellZ_mul_inv]
  have e : (cellZ β ν fun _ => (1 : g.image)) ^ 2 * Real.exp (-(stiffness β ν τ))
      = ((cellZ β ν fun _ => (1 : g.image)) * Real.exp (-(stiffness β ν τ) / 2)) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  rw [e]
  exact Real.sqrt_sq (mul_pos hZ1 (Real.exp_pos _)).le

/-- **One of the twist and its inverse costs at most half the stiffness**:
`max (Z(τ), Z(τ⁻¹)) ≥ Z(1) e^{−stiffness/2}`. -/
theorem max_cellZ_ge :
    (cellZ β ν fun _ => (1 : g.image)) * Real.exp (-(stiffness β ν τ) / 2)
      ≤ max (cellZ β ν τ) (cellZ β ν fun p => (τ p)⁻¹) := by
  have hZt := cellZ_pos β ν τ
  have hZi := cellZ_pos β ν (fun p => (τ p)⁻¹)
  rw [← sqrt_cellZ_mul_inv]
  rcases le_total (cellZ β ν τ) (cellZ β ν fun p => (τ p)⁻¹) with h | h
  · rw [max_eq_right h]
    calc Real.sqrt (cellZ β ν τ * cellZ β ν (fun p => (τ p)⁻¹))
        ≤ Real.sqrt ((cellZ β ν fun p => (τ p)⁻¹) * cellZ β ν (fun p => (τ p)⁻¹)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h hZi.le)
      _ = cellZ β ν (fun p => (τ p)⁻¹) := Real.sqrt_mul_self hZi.le
  · rw [max_eq_left h]
    calc Real.sqrt (cellZ β ν τ * cellZ β ν (fun p => (τ p)⁻¹))
        ≤ Real.sqrt (cellZ β ν τ * cellZ β ν τ) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h hZt.le)
      _ = cellZ β ν τ := Real.sqrt_mul_self hZt.le

/-- **The vortex free energy of a twist**: `log Z(1) − log Z(τ)`, the free energy of inserting the twist. -/
def vortexFreeEnergy : ℝ := Real.log (cellZ β ν fun _ => (1 : g.image)) - Real.log (cellZ β ν τ)

/-- A twist equal to its inverse at every plaquette: the centre element `−1` of `SU(2)` on any set of plaquettes. -/
theorem involutive_sheet (z : g.image) (hz : z * z = 1) (S : Finset (Site l × Directions)) :
    ∀ p, (fun q => if q ∈ S then z else (1 : g.image)) p * (fun q => if q ∈ S then z else (1 : g.image)) p = 1 := by
  intro p
  by_cases hp : p ∈ S
  · simp only [hp, if_true, hz]
  · simp only [hp, if_false, mul_one]

/-- **For a twist equal to its inverse, the ratio is exactly the stiffness**: `Z(τ) = Z(1) e^{−stiffness τ / 2}`. -/
theorem cellZ_of_involutive (hτ : ∀ p, τ p * τ p = 1) :
    cellZ β ν τ = (cellZ β ν fun _ => (1 : g.image)) * Real.exp (-(stiffness β ν τ) / 2) := by
  have hinv : (fun p => (τ p)⁻¹) = τ := funext fun p => inv_eq_of_mul_eq_one_right (hτ p)
  have hZt := cellZ_pos β ν τ
  have h := sqrt_cellZ_mul_inv β ν τ
  rw [hinv, Real.sqrt_mul_self hZt.le] at h
  exact h

/-- **The vortex free energy of a twist equal to its inverse is half its stiffness.** -/
theorem vortexFreeEnergy_eq (hτ : ∀ p, τ p * τ p = 1) :
    vortexFreeEnergy β ν τ = stiffness β ν τ / 2 := by
  have hZ1 := cellZ_pos β ν (fun _ => (1 : g.image))
  unfold vortexFreeEnergy
  rw [cellZ_of_involutive β ν τ hτ, Real.log_mul hZ1.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- **If the inverse twist costs something, the twist costs at most the stiffness**: from `Z(τ⁻¹) ≤ Z(1)`,
`Z(τ) ≥ Z(1) e^{−stiffness τ}`. -/
theorem cellZ_ge_of_le (h : (cellZ β ν fun p => (τ p)⁻¹) ≤ cellZ β ν fun _ => (1 : g.image)) :
    (cellZ β ν fun _ => (1 : g.image)) * Real.exp (-(stiffness β ν τ)) ≤ cellZ β ν τ := by
  have hZ1 := cellZ_pos β ν (fun _ => (1 : g.image))
  have hZi := cellZ_pos β ν (fun p => (τ p)⁻¹)
  have hm := cellZ_mul_inv β ν τ
  have he := Real.exp_pos (-(stiffness β ν τ))
  by_contra hlt
  push Not at hlt
  have : cellZ β ν τ * cellZ β ν (fun p => (τ p)⁻¹)
      < (cellZ β ν fun _ => (1 : g.image)) * Real.exp (-(stiffness β ν τ))
        * cellZ β ν fun _ => (1 : g.image) :=
    mul_lt_mul hlt h hZi (by positivity)
  nlinarith

/-- With a bound `θ` on the stiffness, under `Z(τ⁻¹) ≤ Z(1)`: `Z(τ) ≥ Z(1) e^{−θ}`. -/
theorem cellZ_ge_of_stiffness_le {θ : ℝ} (hs : stiffness β ν τ ≤ θ)
    (h : (cellZ β ν fun p => (τ p)⁻¹) ≤ cellZ β ν fun _ => (1 : g.image)) :
    (cellZ β ν fun _ => (1 : g.image)) * Real.exp (-θ) ≤ cellZ β ν τ := by
  have hZ1 := cellZ_pos β ν (fun _ => (1 : g.image))
  refine le_trans ?_ (cellZ_ge_of_le β ν τ h)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hZ1.le

/-- With a bound `θ` on the stiffness of a twist equal to its inverse: `Z(τ) ≥ Z(1) e^{−θ/2}`. -/
theorem cellZ_ge_of_involutive_le {θ : ℝ} (hτ : ∀ p, τ p * τ p = 1) (hs : stiffness β ν τ ≤ θ) :
    (cellZ β ν fun _ => (1 : g.image)) * Real.exp (-θ / 2) ≤ cellZ β ν τ := by
  have hZ1 := cellZ_pos β ν (fun _ => (1 : g.image))
  rw [cellZ_of_involutive β ν τ hτ]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hZ1.le

/-- **At the start**: for `β ≥ 0` and a twist equal to its inverse, their starting bound on the stiffness gives
`Z(τ) ≥ Z(1) e^{−β · fieldEnergy τ}`. -/
theorem cellZ_involutive_ge_start {β : ℝ} (hβ : 0 ≤ β) (hτ : ∀ p, τ p * τ p = 1) :
    (cellZ β ν fun _ => (1 : g.image)) * Real.exp (-(β * fieldEnergy τ)) ≤ cellZ β ν τ := by
  have h := cellZ_ge_of_involutive_le β ν τ hτ (stiffness_le hβ ν τ)
  have e : -(2 * β * fieldEnergy τ) / 2 = -(β * fieldEnergy τ) := by ring
  rwa [e] at h

end TwistRatio

end YangMills
