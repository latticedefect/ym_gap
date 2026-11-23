import YMGap.PeriodRateConnected
import YMGap.CubeTransfer
import YMGap.CubicRoute

/-!
# The doors wired together: what was already proved and not composed (2026-11-23)

Tom, 2026-11-23: "okay we should have stuff already in the proof that should be wired together". The generated graph
(`dag/statements.jsonl`) shows three kinds of cut. This file closes them with no new input.

**1. The connected doors did not reach the terminal.** Fifteen theorems conclude
`ConnectedStart.JointExistenceWithGapConnected`, but no closed statement carried the rest of the groups, so in the
graph none of them reached `JointExistenceWithGap`. The remaining groups are P4.
* **`ComponentsTerminal`**: the terminal at every simple group whose image is not connected.
* **`jointExistenceWithGap_iff_connected`**: `JointExistenceWithGap ↔ JointExistenceWithGapConnected ∧
  ComponentsTerminal`. With it, every connected door reaches the terminal, jointly with `ComponentsTerminal`.
  `ProofPath.componentsTerminal_of_inputs` gives `ComponentsTerminal` from P4a and P4b, both as closed statements.

**2. Line A's one open statement is two weaker ones.** `PeriodRateConnected.jointExistenceWithGapAt_of_periodRateAt`
uses the rate `periodDefect ≤ e^{−Δ · period}` for exactly two things: the own-period defect tends to zero, and the
transfer spectra have a gap. Everything after that is proved.
* **`PeriodDefectAt`**: the own-period defect tends to zero, with no rate, at the families their construction
  returns (penalty one). It is the cube route's S5 (`CubeSkeleton.periodDefect_connected`), which is asked only there.
* **`SliceGapAt`**: a gap `Δ > 0` of the time transfer spectra along those families.
* **`jointExistenceWithGapAt_of_defect_gap`**: the two together give the terminal at the group.
* **`periodDefectAt_of_periodRateAt`**, **`sliceGapAt_of_periodRateAt`**: the rate gives each.
  So `FamilyPeriodRateConnected` implies `FamilyPeriodDefectConnected ∧ FamilySliceGapConnected`, and the pair is
  enough. The converse is not claimed: from the gap and a vanishing defect a rate does not follow, because the
  number of excited states grows with the spatial volume.

**3. The cube route has the same first input.** `CubeTransfer.CubeTransferGapAt` is, term for term, that first input
together with a gap on the cube-adapted forms.
* **`cubeTransferGapAt_iff`**: `CubeTransferGapAt g ↔ PeriodDefectAt g ∧ CubeGapAt g`.
* **`jointExistenceWithGapConnected_of_defect_cubeGap`**: S5 and the cube gap give the connected terminal.
  `CubeSkeleton.cubeGapConnected_of_a1gRung` gives the cube gap from S6 (`A1gRungConnected`).

So the two connected routes of the record share S5, `FamilyPeriodDefectConnected`, and differ only in the gap they
ask: of the transfer spectra (line A) or on the cube-fixed block (the cube route).

**4. Two names for one statement.** `CubicRoute.OwnPeriodDefectVanishes` is `FamilyPeriodDefect` with `periodDefect`
unfolded (`ownPeriodDefectVanishes_iff`, by `Iff.rfl`).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.DoorWiring

open YM Filter
open YangMills.ConnectedStart YangMills.ChessRoute YangMills.TimeDefectRoute YangMills.CubeTransfer
open YangMills.PeriodRateConnected

/-! ## 1. The connected doors and P4 -/

/-- **P4 as one statement: the terminal at every simple group whose image is not connected** (open). -/
def ComponentsTerminal : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ¬ ConnectedGroup g → JointExistenceWithGapAt g

/-- **The terminal is the connected terminal and P4.** -/
theorem jointExistenceWithGap_iff_connected :
    JointExistenceWithGap ↔ JointExistenceWithGapConnected ∧ ComponentsTerminal := by
  rw [jointExistenceWithGap_iff]
  refine ⟨fun h => ⟨fun g hg _ => h g hg, fun g hg _ => h g hg⟩, fun ⟨hc, hn⟩ g hg => ?_⟩
  by_cases hcg : ConnectedGroup g
  · exact hc g hg hcg
  · exact hn g hg hcg

/-- **Every connected door reaches the terminal with P4.** -/
theorem jointExistenceWithGap_of_connected (hc : JointExistenceWithGapConnected) (hn : ComponentsTerminal) :
    JointExistenceWithGap :=
  jointExistenceWithGap_iff_connected.mpr ⟨hc, hn⟩

/-! ## 2. Line A's rate as two weaker statements -/

/-- **S5 at one group: the own-period defect tends to zero, no rate**, at every family of `g` at kernel penalty one
and every order with their history. -/
def PeriodDefectAt (g : GaugeGroup) : Prop :=
  ∀ C : YM.Family g.core, C.Makes → C.path.levels.clock.kernel.penalty = 1 →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ x in o.fuse, periodDefect C x < ε

/-- **The gap of the time transfer spectra at one group**, at the same families. -/
def SliceGapAt (g : GaugeGroup) : Prop :=
  ∀ C : YM.Family g.core, C.Makes → C.path.levels.clock.kernel.penalty = 1 →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      ∃ Δ : ℝ, 0 < Δ ∧ FamilySliceGap C o Δ

/-- **The door at one group from the two**: the vanishing defect and the gap of the spectra give the terminal. The
proof of `jointExistenceWithGapAt_of_periodRateAt`, after the rate has been used. -/
theorem jointExistenceWithGapAt_of_defect_gap (g : GaugeGroup) (hg : g.IsSimple) (hD : PeriodDefectAt g)
    (hG : SliceGapAt g) : JointExistenceWithGapAt g := by
  obtain ⟨C, hpen, hmakes, hreg, orders⟩ := YangMills.constructed.{0, 0} g hg 1 zero_lt_one
  refine ⟨wilsonFamily C, hreg, fun p hp => ?_⟩
  obtain ⟨q, S, F, L, Q, M, X, core, -⟩ := orders ⟨.full, ⟨p, hp⟩⟩
  obtain ⟨Δ, hΔ, hfam⟩ := hG C hmakes hpen _ S F
  have hCh := PenaltyOne.chessDefectAt hg C hmakes _ S F (hD C hmakes hpen _ S F)
  have hQ := PenaltyOne.quadThermalAt C hmakes _ hCh
  have hTh := PenaltyOne.thermalAt C _ hQ
  obtain ⟨ℓ, κ, hℓ, hκ0, hκ1, hc⟩ := PenaltyOne.bridgeAt C _ hTh Δ hΔ hfam
  obtain ⟨Δ', hΔ'⟩ := hasMassGap_of_gapAbove F Q core hℓ hκ1 (gapAbove_of_lattice F hc)
  exact ⟨q.per, q.per.monotone, hierarchy F Q, core, Δ', hΔ'⟩

/-- The rate gives the vanishing defect. -/
theorem periodDefectAt_of_periodRateAt (g : GaugeGroup) (h : PeriodRateAt g) : PeriodDefectAt g :=
  fun C hm hpen o S F => PenaltyOne.periodDefectAt_of_periodRateAt C o (h C hm hpen o S F)

/-- The rate gives the gap of the spectra. -/
theorem sliceGapAt_of_periodRateAt (g : GaugeGroup) (h : PeriodRateAt g) : SliceGapAt g :=
  fun C hm hpen o S F => PenaltyOne.sliceGapAt_of_periodRateAt C hm o (h C hm hpen o S F)

/-- **S5, at every simple connected group** (open; `CubeSkeleton.periodDefect_connected` asks it of every family). -/
def FamilyPeriodDefectConnected : Prop := ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g → PeriodDefectAt g

/-- **The gap of the spectra, at every simple connected group** (open). -/
def FamilySliceGapConnected : Prop := ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g → SliceGapAt g

/-- **Line A from the two weaker statements.** -/
theorem jointExistenceWithGapConnected_of_defect_gap (hD : FamilyPeriodDefectConnected)
    (hG : FamilySliceGapConnected) : JointExistenceWithGapConnected :=
  fun g hg hc => jointExistenceWithGapAt_of_defect_gap g hg (hD g hg hc) (hG g hg hc)

theorem periodDefectConnected_of_periodRate (h : FamilyPeriodRateConnected) : FamilyPeriodDefectConnected :=
  fun g hg hc => periodDefectAt_of_periodRateAt g (h g hg hc)

theorem sliceGapConnected_of_periodRate (h : FamilyPeriodRateConnected) : FamilySliceGapConnected :=
  fun g hg hc => sliceGapAt_of_periodRateAt g (h g hg hc)

/-- The all-family statement of `ChessRoute` gives S5. -/
theorem periodDefectConnected_of_periodDefect (h : FamilyPeriodDefect) : FamilyPeriodDefectConnected :=
  fun g hg _ C hm _ o S F => h g hg C hm o S F

/-- The all-family input on the spectra gives the gap at connected groups. -/
theorem sliceGapConnected_of_sliceGapInput (h : FamilySliceGapInput) : FamilySliceGapConnected :=
  fun g hg _ C hm _ o S F => h g hg C hm o S F

/-! ## 3. The cube route: the same S5 and a gap on the cube-adapted forms -/

/-- **The gap on the cube-adapted forms at one group**, at the families their construction returns. -/
def CubeGapAt (g : GaugeGroup) : Prop :=
  ∀ C : YM.Family g.core, C.Makes → C.path.levels.clock.kernel.penalty = 1 →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      ∃ Δ : ℝ, 0 < Δ ∧ CubeTransferGapFamily C o Δ

/-- **The cube route's input is S5 and the cube gap.** -/
theorem cubeTransferGapAt_iff (g : GaugeGroup) : CubeTransferGapAt g ↔ PeriodDefectAt g ∧ CubeGapAt g :=
  ⟨fun h => ⟨fun C hm hpen o S F => (h C hm hpen o S F).1, fun C hm hpen o S F => (h C hm hpen o S F).2⟩,
    fun ⟨hD, hC⟩ C hm hpen o S F => ⟨hD C hm hpen o S F, hC C hm hpen o S F⟩⟩

/-- **The cube gap, at every simple connected group** (open; from S6 in `CubeSkeleton`). -/
def FamilyCubeGapConnected : Prop := ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g → CubeGapAt g

/-- **The cube route from S5 and the cube gap.** -/
theorem jointExistenceWithGapConnected_of_defect_cubeGap (hD : FamilyPeriodDefectConnected)
    (hC : FamilyCubeGapConnected) : JointExistenceWithGapConnected :=
  fun g hg hc => jointExistenceWithGapAt_of_cubeTransferAt g hg ((cubeTransferGapAt_iff g).mpr ⟨hD g hg hc, hC g hg hc⟩)

/-- The all-group cube input gives S5. -/
theorem periodDefectConnected_of_cubeTransfer (h : FamilyCubeTransferGap) : FamilyPeriodDefectConnected :=
  fun g hg _ => ((cubeTransferGapAt_iff g).mp (h g hg)).1

/-- The all-group cube input gives the cube gap at connected groups. -/
theorem cubeGapConnected_of_cubeTransfer (h : FamilyCubeTransferGap) : FamilyCubeGapConnected :=
  fun g hg _ => ((cubeTransferGapAt_iff g).mp (h g hg)).2

/-! ## 4. Two names for one statement -/

/-- `CubicRoute.OwnPeriodDefectVanishes` is `FamilyPeriodDefect`, with `periodDefect` unfolded. -/
theorem ownPeriodDefectVanishes_iff : CubicRoute.OwnPeriodDefectVanishes ↔ FamilyPeriodDefect := Iff.rfl

end YangMills.DoorWiring
