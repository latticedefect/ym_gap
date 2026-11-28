import YMGap.NoLongRange
import YMGap.HalfPeriodDoor
import YMGap.FoldTrajectory

/-!
# Lee–Yang in Ruelle time at the base: the gap at `bar` and a bounded doubling defect there (2026-11-27)

Tom, 2026-11-27: "we have lee yang in YM gap", "Join to the base at bar".

## Which zeros

In this folder Lee–Yang is in Ruelle time (`ZeroPair`, `VortexSquare`): the time is `t = log x`, a state is a pair
`x^β`, `x^{1−β}`, the vacuum is the pole pair `β = 1`, and every other pair lies on the line `β = ½` exactly under
the bound of Ramanujan (`HalfStepFamily.ramanujan_iff_onLine`; a theorem at levels 23 and 167). These zeros are the
eigenvalue pairs of the transfer: on the line, every state off the vacuum is strictly inside it. That is a gap of
the spectra, the right zeros for the mass gap. The zeros of the partition function in a complex coupling (the strip
of `VitaliDoor.StripBoundAt`) are another object, and a worse one: analyticity of the free energy along the whole
path, false for a group with a bulk transition on it.

## Where Lee–Yang sits at the base

`HalfPeriodDoor` (2026-11-23): the terminal for connected groups from **the gap of the spectra** (`SliceGapAt`) and
**a bounded half-period defect** (`HalfPeriodBoundAt`), through `D(2m) ≤ 2 r^m (e^{D(m)} − 1)`: the gap does the decay,
and the defect at half the own period needs only a bound. Each input has its trajectory form, with a base at the one
coupling `bar`:

* the gap: `FoldTrajectory.RatioCompressionAt` along their levels and **`FoldTrajectory.RatioBaseAt`**: at `bar`, on
  every large period torus, every ratio `λ_i/λ_top` off the vacuum is at most `e^{−δ₀}`. **This is Lee–Yang in
  Ruelle time for the Wilson transfer at `bar`**: the excited pairs strictly inside, uniformly in the torus.
* the bound: `HalfPeriodDoor.HalfTrajectoryCompressionAt` and `HalfPeriodDoor.HalfBaseAt g bar`, a bounded half-period
  defect at `bar`.

## What is here

* `DoublingBoundAt g B` (open): at the coupling `B` the cube's doubling defect stays bounded on large tori. Bounded,
  not small: it holds in a massless phase too, where the Casimir term keeps it of order one.
* **`halfBaseEven_of_doubling`**: with `NoLongRange.halfDefect_double_le`, it bounds the half-period defect on every
  large even torus (`HalfBaseEven`).
* **`halfPeriodBoundAt_of_trajectoryEven`**: `HalfPeriodDoor.halfPeriodBoundAt_of_trajectory` reads its base only at
  the family's own period, which is divisible by four (`YM.Schedule.period_four`), so the even base is enough.
* **`FamilyLeeYangBase`**, **`jointExistenceWithGapConnected_of_leeYangBase`**: at every simple connected group,
  Lee–Yang at `bar` (`RatioBaseAt`), the ratio and the half-period defect not worsening along their levels, and a
  bounded doubling defect at `bar` give the terminal.

## What is open

* **`RatioBaseAt`**, Lee–Yang for the Wilson transfer at `bar`. The class model has it (Ramanujan at 23 and 167); the
  bridge from their `ℤ⁴` lattice, one class, to a family of several classes is the open input of `ClassClock`.
* `RatioCompressionAt`, `HalfTrajectoryCompressionAt`: their renormalisation group along their levels.
* `DoublingBoundAt` at `bar`: the free energy's finite-size correction at one coupling bounded by the volume.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.LeeYangBase

open MeasureTheory Filter
open YM YM.Lattice YangMills.ConnectedStart YangMills.HalfPeriodDoor YangMills.StiffnessDoor

variable {g : GaugeGroup}

/-- **A bounded doubling defect at one coupling** (open): at the coupling `B` the cube's doubling defect stays
bounded on large tori. -/
def DoublingBoundAt (g : GaugeGroup) (B : ℝ) : Prop :=
  ∃ L : ℝ, ∃ N₀ : ℕ, ∀ m : Side, N₀ ≤ m.val → doublingDefect g m B ≤ L

/-- **A bounded half-period defect at one coupling, on the even tori.** -/
def HalfBaseEven (g : GaugeGroup) (B : ℝ) : Prop :=
  ∃ L : ℝ, ∃ N₀ : ℕ, ∀ m : Side, N₀ ≤ m.val → Ph g B (2 * m) ≤ L

/-- **The doubling bound gives the even half-period bound**: `Ph g B (2m) ≤ 16 · doublingDefect g m B`. -/
theorem halfBaseEven_of_doubling {B : ℝ} (hB : 0 ≤ B) (h : DoublingBoundAt g B) : HalfBaseEven g B := by
  obtain ⟨L, N₀, hL⟩ := h
  exact ⟨16 * L, N₀, fun m hm =>
    (NoLongRange.halfDefect_double_le (g := g) hB m).trans (by linarith [hL m hm])⟩

/-- **The half-period bound from their trajectory and an even base at `bar`.** -/
theorem halfPeriodBoundAt_of_trajectoryEven {Cv a : ℝ} (hCv : 0 ≤ Cv) (ha : 0 < a)
    (hT : HalfTrajectoryCompressionAt g Cv a)
    (hbase : ∀ C : YM.Family g.core, C.Makes → HalfBaseEven g C.path.levels.clock.bar) :
    HalfPeriodBoundAt g := by
  intro C hm hpen o S F
  obtain ⟨P₁, hit⟩ := half_trajectory_iterate hT C hm hpen
  obtain ⟨L, N₀, hb⟩ := hbase C hm
  set s := a * Real.log Real.goldenRatio with hs
  have hs0 : 0 < s := mul_pos ha (Real.log_pos Real.one_lt_goldenRatio)
  set ρ := Real.exp (-s) with hρ
  have hρ1 : ρ < 1 := by
    have := Real.exp_lt_exp.mpr (show -s < 0 by linarith)
    rwa [Real.exp_zero] at this
  have h1ρ : 0 < 1 - ρ := by linarith
  refine ⟨L + Cv / (1 - ρ), ?_⟩
  filter_upwards [YangMills.eventually_period_ge C o (max P₁ (2 * N₀))] with x hx
  have hP₁ : P₁ ≤ (C.S.period x.2).val := le_trans (le_max_left _ _) hx
  have hN₀ : 2 * N₀ ≤ (C.S.period x.2).val := le_trans (le_max_right _ _) hx
  have h1 := hit x.1 x.2 hP₁ x.1 le_rfl
  rw [hm.wilson.reaches x.1 x.2, TrajectoryDoor.side_zero] at h1
  have h4 : 4 ∣ (C.S.period x.2).val := C.S.period_four x.2
  have hp0 := (C.S.period x.2).pos
  set mh : Side := ⟨(C.S.period x.2).val / 2, by omega⟩ with hmh
  have hmh2 : C.S.period x.2 = 2 * mh := PNat.eq (by
    rw [PNat.mul_coe, PNat.val_ofNat]
    show (C.S.period x.2).val = 2 * ((C.S.period x.2).val / 2)
    omega)
  have hmN : N₀ ≤ mh.val := by
    show N₀ ≤ (C.S.period x.2).val / 2
    omega
  have h2 : Ph g C.path.levels.clock.bar (C.S.period x.2) ≤ L := by
    rw [hmh2]
    exact hb mh hmN
  have h3 := TrajectoryDoor.corr_sum_side_le C.S hCv ha x.1 x.2
  rw [← hs, ← hρ] at h3
  have h5 : Cv * Real.exp (-(s * ((C.S.period x.2).val : ℝ))) / (1 - ρ) ≤ Cv / (1 - ρ) := by
    refine div_le_div_of_nonneg_right ?_ h1ρ.le
    have : Real.exp (-(s * ((C.S.period x.2).val : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have : (0 : ℝ) ≤ ((C.S.period x.2).val : ℝ) := by positivity
                                  nlinarith)
    nlinarith
  show Ph g (C.path.β x.1 x.2 x.1) (C.S.side x.1 x.2) ≤ _
  linarith

/-- **Lee–Yang at `bar`, the two compressions and a bounded doubling defect, at every simple connected group**
(open). -/
def FamilyLeeYangBase : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g →
    FoldTrajectory.RatioCompressionAt g ∧ FoldTrajectory.RatioBaseAt g ∧
      ∃ Cv a : ℝ, 0 ≤ Cv ∧ 0 < a ∧ HalfTrajectoryCompressionAt g Cv a ∧
        ∀ C : YM.Family g.core, C.Makes → DoublingBoundAt g C.path.levels.clock.bar

/-- **The terminal at every simple connected group from Lee–Yang at `bar`**: the gap of the spectra at `bar` carried
along their levels, and the half-period bound from a bounded doubling defect at `bar`. -/
theorem jointExistenceWithGapConnected_of_leeYangBase (h : FamilyLeeYangBase) : JointExistenceWithGapConnected := by
  refine jointExistenceWithGapConnected_of_sliceGap_half
    (FoldTrajectory.sliceGapConnected_of_fold fun g hg hc => ⟨(h g hg hc).1, (h g hg hc).2.1⟩) ?_
  intro g hg hc
  obtain ⟨-, -, Cv, a, hCv, ha, hT, hb⟩ := h g hg hc
  exact halfPeriodBoundAt_of_trajectoryEven hCv ha hT fun C hm =>
    halfBaseEven_of_doubling C.path.levels.clock.bar_pos.le (hb C hm)

end YangMills.LeeYangBase
