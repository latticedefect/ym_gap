import YMGap.HalfPeriodDoor
import YMGap.TorusFactor

/-!
# Compression is the fold: rapidity down their trajectory gives the gap of the spectra (2026-11-23)

Tom, 2026-11-23: "they are already packed as tight as possible and in higher dimension the compression is dimensional
reduction", "the compression is the fold wick rotation can you tie it in the proof we've done all this".

## The pieces this joins

* **The fold reading is the velocity floor is the gap of the spectra.** `ProofPath.familySliceVelocity_of_readsBoost`:
  the `E₈` squeeze read by their transfer (`SliceReadsBoost`, the touch rising `2 log φ` a level, `touchE_iterate`)
  gives the velocity floor `tanh(Δ a/2)` of every (vacuum, excited) pair; `SurfaceGravity.familySliceGap_iff_velocity`:
  that floor is `FamilySliceGap`, the ratio `e^{−Δ a}`; `DoorWiring.SliceGapAt` is it at every family.
* **Compression is a boost.** A pair at ratio `e^{−δ}` has rapidity `δ/2`; `T ↦ T^b` multiplies it by `b`, so one coarse
  step is `b` fine ones: the fold's Wick rotation composes as boosts add rapidities (`LadderGap`, `SurfaceGravity`).
* **Their trajectory** (`TrajectoryDoor`): level `0` pinned at `bar` with side the period, sides multiplied by their
  blocks.

## What is here

* **`RatioCompressionAt g`** (open): along every family, beyond some period, at every level `m < N`, a ratio
  `e^{−δ}` of the level-`m` transfer spectra at its coupling gives the ratio `e^{−δ/b_m}` at level `m + 1`: one block
  at their running coupling divides the rapidity by at most the block. Exact for an exact blocking.
* **`RatioBaseAt g`** (open): at the one coupling `bar`, on the tori of side the period, a gap `e^{−δ₀}` of the spectra.
* **`ratio_down_trajectory`**: the ratio `e^{−δ₀/den(k)}` at every level `k`; at the cutoff `e^{−δ₀ a_N}`.
* **`sliceGapAt_of_foldTrajectory`**: `DoorWiring.SliceGapAt g`.
* Doors: `jointExistenceWithGapConnected_of_fold_defect` (with S5 from `TrajectoryDoor`),
  `jointExistenceWithGapConnected_of_fold_half` (with the half-period bound down their trajectory).

* **The base at `bar` from one start box** (Tom: "Yes, wire it"): `BarBlockStartAt` (one box inequality at `bar` with
  budgeted blocks, and their periods of block form) gives `RatioBaseAt` through the record's fixed-coupling block
  recursion `TorusFactor.wilson_block_ratio` (`ratioBaseAt_of_barBlockStart`, `familyFoldTrajectory_of_blockStart`).

The `E₈` side of the reading is joined in `FoldReading` (`readsBoost_of_familySliceVelocity`): the velocity floor gives
the fold reading back, so `SliceReadsBoost` is exactly the gap of the spectra.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.FoldTrajectory

open MeasureTheory Filter
open YM YM.Lattice YangMills.TimeDefectRoute YangMills.ConnectedStart YangMills.PeriodRateConnected

variable {g : GaugeGroup}

/-- **One block of their schedule divides the rapidity by at most the block** (open): along every family of `g` at
kernel penalty one, beyond some period, at every cutoff `N`, period `p` and level `m < N`, a ratio `e^{−δ}` of the
level-`m` transfer spectra gives `e^{−δ/b_m}` at level `m + 1`, `b_m` the block. -/
def RatioCompressionAt (g : GaugeGroup) : Prop :=
  ∀ C : YM.Family g.core, C.Makes → C.path.levels.clock.kernel.penalty = 1 → ∃ P₁ : ℕ,
    ∀ N p m : ℕ, P₁ ≤ (C.S.period p).val → m < N → ∀ δ : ℝ, 0 < δ →
      SliceRatio g.core (C.path.β N p m) (C.S.side m p) (Real.exp (-δ)) →
        SliceRatio g.core (C.path.β N p (m + 1)) (C.S.side (m + 1) p)
          (Real.exp (-(δ / ((C.S.block m : ℕ+) : ℕ))))

/-- **A gap of the spectra at their reference coupling** (open): at the coupling `bar`, on every torus whose side is a
large period, the transfer spectra have ratio `e^{−δ₀}`. -/
def RatioBaseAt (g : GaugeGroup) : Prop :=
  ∀ C : YM.Family g.core, C.Makes → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ (C.S.period p).val →
    SliceRatio g.core C.path.levels.clock.bar (C.S.period p) (Real.exp (-δ₀))

lemma den_succ_cast (S : YM.Schedule) (k : ℕ) :
    (((S.denominator (k + 1) : ℕ+) : ℕ) : ℝ) = (((S.denominator k : ℕ+) : ℕ) : ℝ) * (((S.block k : ℕ+) : ℕ) : ℝ) := by
  show (((S.denominator k * S.block k : ℕ+) : ℕ) : ℝ) = _
  rw [PNat.mul_coe, Nat.cast_mul]

/-- **Down their trajectory**: from the gap at `bar`, the ratio `e^{−δ₀/den(k)}` at every level `k ≤ N`. -/
theorem ratio_down_trajectory (hR : RatioCompressionAt g) (C : YM.Family g.core) (hm : C.Makes)
    (hpen : C.path.levels.clock.kernel.penalty = 1) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {P₀ : ℕ}
    (hB : ∀ p : ℕ, P₀ ≤ (C.S.period p).val →
      SliceRatio g.core C.path.levels.clock.bar (C.S.period p) (Real.exp (-δ₀))) :
    ∃ P₁ : ℕ, ∀ N p : ℕ, P₁ ≤ (C.S.period p).val → ∀ k : ℕ, k ≤ N →
      SliceRatio g.core (C.path.β N p k) (C.S.side k p)
        (Real.exp (-(δ₀ / (((C.S.denominator k : ℕ+) : ℕ) : ℝ)))) := by
  obtain ⟨P₁, hP₁⟩ := hR C hm hpen
  refine ⟨max P₁ P₀, fun N p hp k => ?_⟩
  induction k with
  | zero =>
    intro _
    have h0 := hB p (le_trans (le_max_right _ _) hp)
    rw [hm.wilson.reaches N p, TrajectoryDoor.side_zero, C.S.den_zero]
    simpa using h0
  | succ k ih =>
    intro hk
    have hden : (0 : ℝ) < (((C.S.denominator k : ℕ+) : ℕ) : ℝ) := by exact_mod_cast (C.S.denominator k).pos
    have h1 := hP₁ N p k (le_trans (le_max_left _ _) hp) (by omega) _ (div_pos hδ₀ hden) (ih (by omega))
    rw [den_succ_cast, ← div_div]
    exact h1

/-- **Compression as the fold gives the gap of the spectra at one group.** -/
theorem sliceGapAt_of_foldTrajectory (hR : RatioCompressionAt g) (hB : RatioBaseAt g) : DoorWiring.SliceGapAt g := by
  intro C hm hpen o S F
  obtain ⟨δ₀, hδ₀, P₀, hb⟩ := hB C hm
  obtain ⟨P₁, hdown⟩ := ratio_down_trajectory hR C hm hpen hδ₀ hb
  refine ⟨δ₀, hδ₀, ?_⟩
  filter_upwards [YangMills.eventually_period_ge C o P₁] with x hx
  have h := hdown x.1 x.2 hx x.1 le_rfl
  have ha : δ₀ * C.S.a x.1 = δ₀ / (((C.S.denominator x.1 : ℕ+) : ℕ) : ℝ) := by
    unfold YM.Schedule.a; rw [div_eq_mul_inv]
  show SliceRatio g.core (C.path.β x.1 x.2 x.1) (C.S.side x.1 x.2) (Real.exp (-(δ₀ * C.S.a x.1)))
  rw [ha]
  exact h

/-! ## The doors to the connected terminal -/

/-- **Compression as the fold and a gap at `bar`, at every simple connected group** (open). -/
def FamilyFoldTrajectory : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g → RatioCompressionAt g ∧ RatioBaseAt g

theorem sliceGapConnected_of_fold (h : FamilyFoldTrajectory) : DoorWiring.FamilySliceGapConnected :=
  fun g hg hc => sliceGapAt_of_foldTrajectory (h g hg hc).1 (h g hg hc).2

/-- **Line A along their trajectory**: the gap of the spectra from the fold, and S5 from the defect's compression with
the Vitali door at `bar` (`TrajectoryDoor`). -/
theorem jointExistenceWithGapConnected_of_fold_defect (hF : FamilyFoldTrajectory)
    (hD : TrajectoryDoor.FamilyTrajectoryLocal) : JointExistenceWithGapConnected :=
  TrajectoryDoor.jointExistenceWithGapConnected_of_trajectoryLocal_sliceGap hD (sliceGapConnected_of_fold hF)

/-- **The half-period door along their trajectory**: the gap from the fold, and the half-period bound from its own
compression and a bound at `bar` (`HalfPeriodDoor`). -/
theorem jointExistenceWithGapConnected_of_fold_half (hF : FamilyFoldTrajectory)
    (hH : HalfPeriodDoor.FamilyHalfTrajectory) : JointExistenceWithGapConnected :=
  HalfPeriodDoor.jointExistenceWithGapConnected_of_sliceGap_halfTrajectory (sliceGapConnected_of_fold hF) hH

/-! ## The base at `bar` from one start box (`TorusFactor.wilson_block_ratio`)

The record's fixed-coupling block recursion: one box inequality at a coupling `β`, at a start cube `n₀` and its first
block `b₀`, `log Z(n₀) − log Z(b₀ n₀)/b₀⁴ ≤ θ(b₀) ρ` with `0 < ρ < 1`, and blocks that keep the budget, give the ratio
`ρ^{1/n₀}` of the transfer spectra at every side `n₀ b₀ ⋯ b_{k−1}`, at the same `β`. At `bar` it gives `RatioBaseAt`
on every period of that form. -/

/-- **One start box at their reference coupling** (open): at every family, a start cube `n₀`, budgeted blocks `b` and
`0 < ρ < 1` with the box inequality at `bar`, and every large period of the form `n₀ b₀ ⋯ b_{k−1}`. The last clause
is a condition on their schedule: their periods are only known to be multiples of four. -/
def BarBlockStartAt (g : GaugeGroup) : Prop :=
  ∀ C : YM.Family g.core, C.Makes →
    ∃ (n₀ n₁ : Side) (b : ℕ → ℕ) (ρ : ℝ), TorusFactor.Budget 4 b ∧ (n₁ : ℕ) = b 0 * n₀ ∧ 0 < ρ ∧ ρ < 1 ∧
      Real.log (YM.Wilson.partition g.core n₀ C.path.levels.clock.bar)
          - Real.log (YM.Wilson.partition g.core n₁ C.path.levels.clock.bar) / (b 0 : ℝ) ^ 4
        ≤ BoxWinding.theta 4 (b 0) * ρ ∧
      ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ (C.S.period p).val → ∃ k : ℕ, ((C.S.period p : ℕ+) : ℕ) = BlockRoute.W b k * n₀

/-- **The base at `bar` from one start box**: `RatioBaseAt` with `δ₀ = −log ρ / n₀`. -/
theorem ratioBaseAt_of_barBlockStart (h : BarBlockStartAt g) : RatioBaseAt g := by
  intro C hm
  obtain ⟨n₀, n₁, b, ρ, hB, h1, hρ0, hρ1, h0, P₀, hper⟩ := h C hm
  have hbar : 0 ≤ C.path.levels.clock.bar := C.path.levels.clock.bar_pos.le
  have hn₀ : (0 : ℝ) < ((n₀ : ℕ+) : ℕ) := by exact_mod_cast n₀.pos
  refine ⟨-Real.log ρ / ((n₀ : ℕ+) : ℕ), div_pos (neg_pos.mpr (Real.log_neg hρ0 hρ1)) hn₀, P₀, fun p hp => ?_⟩
  obtain ⟨k, hk⟩ := hper p hp
  have hr := TorusFactor.wilson_block_ratio g.core C.path.levels.clock.bar hbar hB h1 hρ0 hρ1 h0 k hk
  rw [show -(-Real.log ρ / ((n₀ : ℕ+) : ℕ)) = Real.log ρ / ((n₀ : ℕ+) : ℕ) by ring]
  exact hr

/-- **Compression as the fold with one start box at `bar`, at every simple connected group** (open). -/
def FamilyFoldBlockStart : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g → RatioCompressionAt g ∧ BarBlockStartAt g

theorem familyFoldTrajectory_of_blockStart (h : FamilyFoldBlockStart) : FamilyFoldTrajectory :=
  fun g hg hc => ⟨(h g hg hc).1, ratioBaseAt_of_barBlockStart (h g hg hc).2⟩

end YangMills.FoldTrajectory
