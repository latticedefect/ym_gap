import sys
p=sys.argv[1]; s=open(p).read()
reps=[
("""   (R8ᶻ), which as written looks false at a centreless direct factor.
""","""   (R8ᶻ), which as written looks false at a centreless direct factor.
   **Wired 2026-11-23 (`DoorWiring`; Tom: "we should have stuff already in the proof that should be wired
   together").** The rate is used for two things only, so it is two weaker statements: S5, the own-period defect
   tending to zero with no rate (`FamilyPeriodDefectConnected`), and a gap of the transfer spectra
   (`FamilySliceGapConnected`); `jointExistenceWithGapConnected_of_defect_gap`. The cube route asks the same S5 with a
   gap on the cube-fixed block (`cubeTransferGapAt_iff`; S6 gives it, `CubeSkeleton.cubeGapConnected_of_a1gRung`). P4
   is one closed statement, `ComponentsTerminal` (from P4a and P4b, `ProofPath.componentsTerminal_of_inputs`), and
   `jointExistenceWithGap_iff_connected` takes every connected door to the terminal with it: in the graph the
   statements that reach the terminal went from 117 to 137.
"""),
("""| R2 | `ConnectedStart.FamilyStartConnected` ⟺ `ThermalStart.FamilyThermalStartConnected` ⟹ `PeriodRateConnected.FamilyPeriodRateConnected` |""",
 """| R2 | `ConnectedStart.FamilyStartConnected` ⟺ `ThermalStart.FamilyThermalStartConnected` ⟹ `PeriodRateConnected.FamilyPeriodRateConnected` ⟹ `DoorWiring.FamilyPeriodDefectConnected` (S5, no rate) ∧ `DoorWiring.FamilySliceGapConnected` (the gap of the spectra), which is enough |"""),
("""| R8ᶻ | P4 `componentsSectorDefects` | as written its sectors come from the centre; at a centreless direct factor (`SO(3) × S₃`) it asks the whole own-period defect to decay, which looks false | with the connected terminal, the terminal |""",
 """| R8ᶻ | P4: `ProofPath.ComponentsCentralInput` (P4a, `componentsSectorDefects`) and `ComponentsNonCentralInput` (P4b, `componentsNonCentral`), which give `DoorWiring.ComponentsTerminal` | as written its sectors come from the centre; at a centreless direct factor (`SO(3) × S₃`) it asks the whole own-period defect to decay, which looks false | with the connected terminal, the terminal (`DoorWiring.jointExistenceWithGap_iff_connected`) |"""),
]
for a,b in reps:
    assert s.count(a)==1, a[:60]
    s=s.replace(a,b)
open(p,'w').write(s)
