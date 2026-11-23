import sys
p=sys.argv[1]; s=open(p).read()
row_anchor="| `YMGap/ClassCount.lean` |"
assert s.count(row_anchor)==1
row=("| `YMGap/DoorWiring.lean` | on `PeriodRateConnected.lean`, `CubeTransfer.lean`, `CubicRoute.lean`: **the doors wired "
     "together**. Theorem (`jointExistenceWithGap_iff_connected`: the terminal is the connected terminal and P4, "
     "`ComponentsTerminal`; `jointExistenceWithGapAt_of_defect_gap`: line A's rate is used only for S5 and the gap of the "
     "spectra; `cubeTransferGapAt_iff`: the cube route asks the same S5; `ownPeriodDefectVanishes_iff`). |\n")
s=s.replace(row_anchor,row+row_anchor,1)
sec='''## The doors wired together (2026-11-23)

Tom, 2026-11-23: "okay we should have stuff already in the proof that should be wired together". Module `DoorWiring`,
with closed statements added to `CubeSkeleton` and `ProofPath`; axioms receipt `scratch_doorwiring/axioms.out`
(`propext`, `Classical.choice`, `Quot.sound` for every wire). The generated graph showed where proved theorems had not
been composed. No new input is assumed.

**The connected doors did not reach the terminal.** Fifteen theorems conclude the connected terminal: line A's start,
its thermal form, the period rate, the count, the compressions, the strip, the stiffness iterations, the flow, the
roots. But the groups with several components (P4) were not a closed statement, so none of these doors reached
`JointExistenceWithGap` in the graph.
* **`ComponentsTerminal`**: the terminal at every simple group whose image is not connected.
* **`jointExistenceWithGap_iff_connected`**: the terminal is the connected terminal together with `ComponentsTerminal`.
* **`ProofPath.componentsTerminal_of_inputs`**: P4a (`ComponentsCentralInput`) and P4b (`ComponentsNonCentralInput`)
  give it. They are the two `sorry`s, now as closed statements.

In the graph the closed statements that reach the terminal went from 117 to 137.

**Line A's one open statement is two weaker ones.** The door from the period rate uses the rate
`periodDefect ≤ e^{−Δ · period}` for two things only: the own-period defect tends to zero, and the transfer spectra
have a gap. The rest is proved.
* **`PeriodDefectAt`** (S5, no rate) and **`SliceGapAt`** (the gap of the spectra), at the families their
  construction returns.
* **`jointExistenceWithGapAt_of_defect_gap`**: the two give the terminal at the group. The rate gives each
  (`periodDefectAt_of_periodRateAt`, `sliceGapAt_of_periodRateAt`).
* The converse is not claimed. A gap and a vanishing defect do not give a rate, because the number of excited states
  grows with the spatial volume.

**The cube route asks the same S5.** `CubeTransfer.CubeTransferGapAt` is S5 together with a gap on the cube-adapted
forms (**`cubeTransferGapAt_iff`**). `CubeSkeleton`'s S5 and S6 are now closed statements:
* `DoorWiring.FamilyPeriodDefectConnected` and `CubeSkeleton.A1gRungConnected`;
* **`jointExistenceWithGapConnected_of_defect_rung`** (no `sorry`), and the assembly `jointExistenceWithGapConnected_of_cube`
  goes through it.

So the two connected routes share S5 and differ only in the gap they ask: of the transfer spectra (line A) or on the
cube-fixed block (S6). S5 also follows from `ChessRoute.FamilyPeriodDefect` and from `CubeTransfer.FamilyCubeTransferGap`.
`CubicRoute.OwnPeriodDefectVanishes` is `FamilyPeriodDefect` with its body unfolded (`ownPeriodDefectVanishes_iff`, by
`Iff.rfl`).

**What did not wire.** No hypothesis statement follows from proved ones by composing existing theorems. The graph
checks this and finds none. The statements still off every route are proved constructions that nothing consumes as a
closed statement (`SlabPairs`, `TransferForm`, `QuadratureForm`), consequences of line A's start (`FamilyVortexStart`,
`FamilyStartWilson`), and their own `JointExistence`.

'''
anchor="## Build\n"
assert s.count(anchor)==1
s=s.replace(anchor,sec+anchor,1)
open(p,'w').write(s)
