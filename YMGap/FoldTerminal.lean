import YMGap.HolographicGrowth

/-!
# The fold line's doors to the terminal itself (2026-11-24)

Tom, 2026-11-24: "is this all wired up?"; "Yes, both".

`FoldCycle`, `FoldBlock`, `GoldenClosure`, `TimeCompression` and `HolographicGrowth` end at the connected terminal,
`ConnectedStart.JointExistenceWithGapConnected`. The terminal `JointExistenceWithGap` is the connected one together with
`DoorWiring.ComponentsTerminal`, the groups with several components (P4; `DoorWiring.jointExistenceWithGap_of_connected`).
These are the six doors with it.

* **`jointExistenceWithGap_of_perfectCycle`** (`FoldCycle.FamilyPerfectCycle`, with `TrajectoryDoor.FamilyTrajectoryLocal`).
* **`jointExistenceWithGap_of_foldStar`**, **`jointExistenceWithGap_of_foldCorrStar`** (`FoldBlock`).
* **`jointExistenceWithGap_of_closure_foldCorr`** (`GoldenClosure.FamilyTrajectoryClosure`, with `FoldBlock.FamilyFoldCorrStar`).
* **`jointExistenceWithGap_of_closureC_foldCorr`** (`TimeCompression.FamilyTrajectoryClosureC`).
* **`jointExistenceWithGap_of_holographic_foldCorr`** (`HolographicGrowth.FamilyTrajectoryHolographic`).

Each takes `DoorWiring.ComponentsTerminal` as a hypothesis; its only proof is the `sorry` of `ProofPath` (P4).

Standard axioms (checked 2026-11-24).
-/

set_option autoImplicit false

namespace YangMills.FoldTerminal

open YangMills.ConnectedStart

theorem jointExistenceWithGap_of_perfectCycle (h : FoldCycle.FamilyPerfectCycle)
    (hD : TrajectoryDoor.FamilyTrajectoryLocal) (hC : DoorWiring.ComponentsTerminal) : JointExistenceWithGap :=
  DoorWiring.jointExistenceWithGap_of_connected (FoldCycle.jointExistenceWithGapConnected_of_perfectCycle h hD) hC

theorem jointExistenceWithGap_of_foldStar (h : FoldBlock.FamilyFoldStar)
    (hD : TrajectoryDoor.FamilyTrajectoryLocal) (hC : DoorWiring.ComponentsTerminal) : JointExistenceWithGap :=
  DoorWiring.jointExistenceWithGap_of_connected (FoldBlock.jointExistenceWithGapConnected_of_foldStar h hD) hC

theorem jointExistenceWithGap_of_foldCorrStar (h : FoldBlock.FamilyFoldCorrStar)
    (hD : TrajectoryDoor.FamilyTrajectoryLocal) (hC : DoorWiring.ComponentsTerminal) : JointExistenceWithGap :=
  DoorWiring.jointExistenceWithGap_of_connected (FoldBlock.jointExistenceWithGapConnected_of_foldCorrStar h hD) hC

theorem jointExistenceWithGap_of_closure_foldCorr (h : GoldenClosure.FamilyTrajectoryClosure)
    (hF : FoldBlock.FamilyFoldCorrStar) (hC : DoorWiring.ComponentsTerminal) : JointExistenceWithGap :=
  DoorWiring.jointExistenceWithGap_of_connected (GoldenClosure.jointExistenceWithGapConnected_of_closure_foldCorr h hF) hC

theorem jointExistenceWithGap_of_closureC_foldCorr (h : TimeCompression.FamilyTrajectoryClosureC)
    (hF : FoldBlock.FamilyFoldCorrStar) (hC : DoorWiring.ComponentsTerminal) : JointExistenceWithGap :=
  DoorWiring.jointExistenceWithGap_of_connected
    (TimeCompression.jointExistenceWithGapConnected_of_closureC_foldCorr h hF) hC

theorem jointExistenceWithGap_of_holographic_foldCorr (h : HolographicGrowth.FamilyTrajectoryHolographic)
    (hF : FoldBlock.FamilyFoldCorrStar) (hC : DoorWiring.ComponentsTerminal) : JointExistenceWithGap :=
  DoorWiring.jointExistenceWithGap_of_connected
    (HolographicGrowth.jointExistenceWithGapConnected_of_holographic_foldCorr h hF) hC

end YangMills.FoldTerminal
