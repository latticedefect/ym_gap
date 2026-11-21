import YMGap.ConnectedStart
import YMGap.ReferenceStiffness
import YMGap.StiffnessPair

/-!
# The stiffness doors for connected groups (2026-11-21)

## Where this comes from

Tom, 2026-11-21, after the stiffness of the door was read as an ergosphere (`StiffnessPair`): asked whether to
restate the stiffness door for connected groups, so that it is no longer vacuous: "Yes, restate it".

## What was already here (the check first)

* The doors of the stiffness line, all asked of every simple group and all landing on `BoxDoor.FamilyOwnStart`:
  `StiffnessDoor.jointExistenceWithGap_of_pinnedMixing` (`PinnedMixing`, `MixingLength`),
  `MixingExponent.jointExistenceWithGap_of_mixingByGroup` (`PinnedMixingAt`, `MixingLengthAt`),
  `StiffnessIteration.jointExistenceWithGap_of_iterationByGroup`,
  `ReferenceStiffness.jointExistenceWithGap_of_referenceIteration`.
* `TwoComponent.not_ownStart`: the start is false at `SO(3) × ℤ/2`, a simple group with two components. So
  (`SO3Defect`) `not_mixingByGroup`, `not_iterationByGroup`, `not_referenceIterationByGroup`,
  `not_pinnedMixing_and_length`: the inputs of those doors are false as stated, and the doors are vacuous.
* `ConnectedStart`: `ConnectedGroup g`, `StartAt g` (line A's start at penalty one, at one group; its conclusion is
  `TorusStartConstAt`: one constant and one rate for the family's own tori),
  `jointExistenceWithGapAt_of_startAt`, `FamilyStartConnected`, `jointExistenceWithGapConnected_of_start`,
  `not_connected₂` (`SO(3) × ℤ/2` is not connected). Only the cube route used it.

Not written: the stiffness doors at connected groups.

## What is here

* `FamilyScaleAt g`: at one group, along every family, each lattice eventually has a scale `X > 0` with `a · X ≤ L`
  (one `L` for the family) such that its torus, when at least `X` wide, has doubling defect at most `K e^{−n/X}`
  (the hypothesis of `ReferenceStiffness.ownStart_of_familyScale`, at one group).
  **`startAt_of_familyScaleAt`**: it gives `ConnectedStart.StartAt g`, with the constant `max K 0` and the rate `1/L`.
  (Shorter than the all-group proof: `StartAt` takes one constant, so no prefactor has to be paid.)
* `familyScaleAt_of_coupled`, `familyScaleAt_of_mixing`, `IterationAt`, `familyScaleAt_of_iteration`,
  `ReferenceIterationAt`, `familyScaleAt_of_reference`: each of the three inputs of the stiffness line, at one group,
  gives the family scale.
* **`MixingByConnectedGroup`**, **`IterationByConnectedGroup`**, **`ReferenceIterationByConnectedGroup`**: the three
  inputs, asked of the simple connected groups only. Doors **`jointExistenceWithGapConnected_of_mixing`**,
  **`jointExistenceWithGapConnected_of_iteration`**, **`jointExistenceWithGapConnected_of_reference`**, to
  `ConnectedStart.JointExistenceWithGapConnected` (through `startConnected_of_mixing`, `startConnected_of_iteration`,
  `startConnected_of_reference`).
* `mixingByConnectedGroup_of_all`, `iterationByConnectedGroup_of_all`, `referenceIterationByConnectedGroup_of_all`:
  each is weaker than its all-group form.
* **`pinnedMixingAt_iff_ergo`**: the hypothesis of `PinnedMixingAt` in the ergosphere form of `StiffnessPair`: the
  stiffness bound `b` is the bound `(1 − e^{−b/2})/2` on the ergoregion's share of every pinned cell under every twist
  of field energy at most one.

## What it gives

The stiffness line now has doors whose inputs are not refuted by `TwoComponent`: `SO(3) × ℤ/2` is not connected
(`ConnectedStart.not_connected₂`), so it is outside them. They land on the terminal at connected groups.

## What is not here

* **Any of the inputs.** `PinnedMixingAt` with a mixing length the family keeps bounded, the stiffness iteration,
  the decorrelation and the reference cells' stiffness are open, as before; this file changes for which groups they
  are asked, not what they ask. That the restated inputs hold for a connected group is not shown.
* **The groups with several components.** The terminal there needs another argument (for `SO(3) × ℤ/2`:
  `CycleDoor.jointExistenceWithGapAt₂_of_SO`).
* The all-group doors are left as they are.
-/

set_option autoImplicit false

namespace YangMills

namespace StiffnessConnected

open Filter StiffnessDoor StiffnessIteration ReferenceStiffness MixingExponent ConnectedStart
open PinnedStiffness StiffnessPair ErgoStiffness

noncomputable section

/-! ### A mixing scale for each lattice of a family, at one group -/

/-- **A mixing scale for each lattice of the families of one group**: along every family, eventually, each lattice
has a scale `X > 0` with `a · X ≤ L` such that its torus, when at least `X` wide, has doubling defect at most
`K e^{−n/X}`. -/
def FamilyScaleAt (g : GaugeGroup) : Prop :=
  ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      ∃ K L : ℝ, 0 < L ∧ ∀ᶠ x in o.fuse, ∃ X : ℝ, 0 < X ∧ C.S.a x.1 * X ≤ L ∧
        (X ≤ (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) →
          doublingDefect g (C.side x.1 x.2) (C.beta x.1 x.2)
            ≤ K * Real.exp (-((((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) / X)))

/-- **The family scale gives line A's start at the group**, with the constant `max K 0` and the rate `1/L`. -/
theorem startAt_of_familyScaleAt (g : GaugeGroup) (h : FamilyScaleAt g) : StartAt g := by
  intro C hm _ o S F
  obtain ⟨K, L, hL0, hev⟩ := h C hm o S F
  obtain ⟨P, hP⟩ := exists_nat_ge L
  refine ⟨max K 0, 1 / L, by positivity, ?_⟩
  filter_upwards [hev, eventually_period_ge C o P] with x hx hper
  obtain ⟨X, hX0, hXL, hmix⟩ := hx
  have hper' : C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) = (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) :=
    C.S.span_side x.1 x.2
  have hn0 : (0 : ℝ) < (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) := by exact_mod_cast (C.side x.1 x.2).pos
  have hLan : L ≤ C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) := by
    rw [hper']
    exact hP.trans (by exact_mod_cast hper)
  have ha0 : 0 < C.S.a x.1 := by nlinarith
  have hXn : X ≤ (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) := by nlinarith
  have hd := hmix hXn
  have h12 : C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) / L
      ≤ (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) / X := by
    rw [div_le_div_iff₀ hL0 hX0]
    nlinarith
  calc doublingDefect g (C.side x.1 x.2) (C.beta x.1 x.2)
      ≤ K * Real.exp (-((((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) / X)) := hd
    _ ≤ max K 0 * Real.exp (-((((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) / X)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ max K 0 * Real.exp (-(1 / L * (C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ)))) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (le_max_right _ _)
        have e : 1 / L * (C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ))
            = C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) / L := by ring
        rw [e]
        linarith

/-! ### The three inputs of the stiffness line, at one group -/

/-- Mixing on a scale `Xc(β)` that the family's spacing keeps bounded gives the family scale. -/
theorem familyScaleAt_of_coupled {g : GaugeGroup} {Xc : ℝ → ℝ} {K : ℝ} (hM : CoupledMixingAt g Xc K)
    (hL : CoupledLengthAt g Xc) : FamilyScaleAt g := by
  intro C hm o S F
  obtain ⟨L, hL0, hev⟩ := hL C hm o S F
  refine ⟨K, L, hL0, ?_⟩
  filter_upwards [hev] with x hx
  exact ⟨Xc (C.beta x.1 x.2), hx.1, hx.2, fun hXn =>
    hM (C.beta x.1 x.2) (TimeDefectRoute.beta_nonneg hm x.1 x.2) (C.side x.1 x.2) hXn⟩

/-- The preliminary mixing and the mixing length, at one group. -/
theorem familyScaleAt_of_mixing {g : GaugeGroup} {X : ℝ → ℝ} {K : ℝ} (hM : PinnedMixingAt g X K)
    (hL : MixingLengthAt g X) : FamilyScaleAt g :=
  familyScaleAt_of_coupled (Xc := fun β => X (2 * β))
    (fun β hβ n hn => hM β (2 * β) hβ (stiffnessBound_two_beta g hβ) n hn) hL

/-- **The stiffness iteration with a rate, at one group** (the body of `StiffnessIteration.IterationByGroup`). -/
def IterationAt (g : GaugeGroup) : Prop :=
  ∃ (θ Y E : ℝ → ℝ) (κ K : ℝ),
    StiffIterationAt g θ κ E ∧ StiffDecorrelationAt g θ Y K ∧ (∀ β, 0 < Y β) ∧ 0 ≤ K ∧
      CoupledLengthAt g (fun β => Y β * (2 * Real.exp (κ * β + E β)))

theorem familyScaleAt_of_iteration {g : GaugeGroup} (h : IterationAt g) : FamilyScaleAt g := by
  obtain ⟨θ, Y, E, κ, K, hI, hD, hY, hK, hL⟩ := h
  exact familyScaleAt_of_coupled (coupledMixingAt_of_iteration hI hD hY hK) hL

/-- **The iteration started at the reference scale, at one group** (the body of
`ReferenceStiffness.ReferenceIterationByGroup`). -/
def ReferenceIterationAt (g : GaugeGroup) : Prop :=
  ∃ θ Y K : ℝ, 0 < Y ∧
    StiffDecorrelationAt g (fun _ => θ) (fun _ => Y) K ∧
    (∀ h₀ : ℝ, ∃ M : ℝ, 0 < M ∧ IteratesFrom g h₀ θ M) ∧
    ReferenceCellStiffnessAt g

/-- The reference cells, the iteration from them and the decorrelation give the family scale (the proof of
`ReferenceStiffness.ownStart_of_reference`, at one group). -/
theorem familyScaleAt_of_reference {g : GaugeGroup} (h : ReferenceIterationAt g) : FamilyScaleAt g := by
  intro C hm o S F
  obtain ⟨θ, Y, K, hY, hD, hI, hR⟩ := h
  obtain ⟨h₀, L₀, hL₀, hev⟩ := hR C hm o S F
  obtain ⟨M, hM, hIt⟩ := hI h₀
  refine ⟨K, Y * M * L₀, by positivity, ?_⟩
  filter_upwards [hev] with x hx
  obtain ⟨R₀, hR₀, haR₀, hst⟩ := hx
  have hβ := TimeDefectRoute.beta_nonneg hm x.1 x.2
  obtain ⟨R', hRR', hR'M, hst'⟩ := hIt (C.beta x.1 x.2) hβ R₀ hR₀ hst
  have hR'2 : 2 ≤ R' := hR₀.trans hRR'
  have hR'0 : (0 : ℝ) < (R' : ℝ) := by
    have : (2 : ℝ) ≤ (R' : ℝ) := by exact_mod_cast hR'2
    linarith
  have ha0 : 0 < C.S.a x.1 := by
    have e := C.S.span_side x.1 x.2
    have hp : (0 : ℝ) < (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) := by exact_mod_cast (C.S.period x.2).pos
    have hn : (0 : ℝ) < (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) := by exact_mod_cast (C.side x.1 x.2).pos
    nlinarith
  refine ⟨Y * R', mul_pos hY hR'0, ?_, fun hXn => hD _ hβ R' hR'2 hst' _ hXn⟩
  have h1 : C.S.a x.1 * (R' : ℝ) ≤ M * L₀ := by
    calc C.S.a x.1 * (R' : ℝ) ≤ C.S.a x.1 * (M * R₀) := mul_le_mul_of_nonneg_left hR'M ha0.le
      _ = M * (C.S.a x.1 * R₀) := by ring
      _ ≤ M * L₀ := mul_le_mul_of_nonneg_left haR₀ hM.le
  calc C.S.a x.1 * (Y * R') = Y * (C.S.a x.1 * R') := by ring
    _ ≤ Y * (M * L₀) := mul_le_mul_of_nonneg_left h1 hY.le
    _ = Y * M * L₀ := by ring

/-! ### The doors, for connected groups -/

/-- **The preliminary mixing, asked of the simple connected groups** (open). -/
def MixingByConnectedGroup : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g →
    ∃ (X : ℝ → ℝ) (K : ℝ), PinnedMixingAt g X K ∧ MixingLengthAt g X

/-- **The stiffness iteration with a rate, asked of the simple connected groups** (open). -/
def IterationByConnectedGroup : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g → IterationAt g

/-- **The iteration started at the reference scale, asked of the simple connected groups** (open). -/
def ReferenceIterationByConnectedGroup : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g → ReferenceIterationAt g

theorem startConnected_of_mixing (h : MixingByConnectedGroup) : FamilyStartConnected := fun g hg hc => by
  obtain ⟨X, K, hM, hL⟩ := h g hg hc
  exact startAt_of_familyScaleAt g (familyScaleAt_of_mixing hM hL)

theorem startConnected_of_iteration (h : IterationByConnectedGroup) : FamilyStartConnected :=
  fun g hg hc => startAt_of_familyScaleAt g (familyScaleAt_of_iteration (h g hg hc))

theorem startConnected_of_reference (h : ReferenceIterationByConnectedGroup) : FamilyStartConnected :=
  fun g hg hc => startAt_of_familyScaleAt g (familyScaleAt_of_reference (h g hg hc))

/-- **The terminal at connected groups from the preliminary mixing and the mixing length.** -/
theorem jointExistenceWithGapConnected_of_mixing (h : MixingByConnectedGroup) :
    JointExistenceWithGapConnected :=
  jointExistenceWithGapConnected_of_start (startConnected_of_mixing h)

/-- **The terminal at connected groups from the stiffness iteration, the decorrelation and the length.** -/
theorem jointExistenceWithGapConnected_of_iteration (h : IterationByConnectedGroup) :
    JointExistenceWithGapConnected :=
  jointExistenceWithGapConnected_of_start (startConnected_of_iteration h)

/-- **The terminal at connected groups from the iteration started at the reference scale.** -/
theorem jointExistenceWithGapConnected_of_reference (h : ReferenceIterationByConnectedGroup) :
    JointExistenceWithGapConnected :=
  jointExistenceWithGapConnected_of_start (startConnected_of_reference h)

/-- Each connected input is weaker than its all-group form. -/
theorem mixingByConnectedGroup_of_all (h : MixingByGroup) : MixingByConnectedGroup :=
  fun g hg _ => h g hg

theorem iterationByConnectedGroup_of_all (h : IterationByGroup) : IterationByConnectedGroup :=
  fun g hg _ => h g hg

theorem referenceIterationByConnectedGroup_of_all (h : ReferenceIterationByGroup) :
    ReferenceIterationByConnectedGroup :=
  fun g hg _ => h g hg

/-! ### The input in the ergosphere form -/

/-- **The preliminary mixing with its hypothesis read as an ergosphere** (`StiffnessPair.stiffnessBound_iff_pair`):
the stiffness bound `b` is the bound `(1 − e^{−b/2})/2` on the ergoregion's share of every pinned cell, under every
twist of field energy at most one. -/
theorem pinnedMixingAt_iff_ergo (g : GaugeGroup) (X : ℝ → ℝ) (K : ℝ) :
    PinnedMixingAt g X K ↔
      ∀ β b : ℝ, 0 ≤ β →
        (∀ (l : ℕ+) (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (V : Configuration g l)
          (τ : Site l × Directions → g.image), fieldEnergy τ ≤ 1 →
            pairStiff (cellX β (pinnedLaw Λ g.core.probHaar V) τ) (cellY β (pinnedLaw Λ g.core.probHaar V) τ)
              ≤ (1 - Real.exp (-(b / 2))) / 2) →
        ∀ n : YM.Lattice.Side, X b ≤ ((n : ℕ) : ℝ) →
          doublingDefect g n β ≤ K * Real.exp (-(((n : ℕ) : ℝ) / X b)) := by
  constructor
  · intro h β b hβ hb n hn
    exact h β b hβ ((stiffnessBound_iff_pair g β b).mpr hb) n hn
  · intro h β b hβ hb n hn
    exact h β b hβ ((stiffnessBound_iff_pair g β b).mp hb) n hn

end

end StiffnessConnected

end YangMills
