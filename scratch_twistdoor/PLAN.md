# The door from a twist-kept start — plan (2026-11-19)

Tom: "prove both"; after the dual start (`DualStart`), "Yes, start the door". His reading: the three planes through
the time axis are the three-colour plane, `ZK` the colour-neutral sector, the gap needed only on colour-neutral states.

## What was read

`ConnectedStart.jointExistenceWithGapAt_of_startAt` (line A's chain at one group), `PenaltyOne` (each step at one
family), `TimeDefectRoute` (`SliceRatio`, `FamilySliceGap`, `form`, `thermalPart`, `gap_form_ge`, `PairRep`,
`PairRep.gap`, `LatticePairRep`), `SecondDifference.LatticeGapAbove`, `PhaseGap.jointExistenceWithGap_of_gap`,
`FluxSplit`, `SplitDoor`, `VortexDecay`, `JointFlux` (headers).

## Finding

* Every door of line A, and the split doors (`SplitDoor`, `VortexDecay`), pass through the plain start or through
  one top state of the full transfer spectrum (`gap_form_ge`); at `SO(3) × ℤ/2` the deconfined `ℤ/2` vacua (one per
  electric-flux sector) break both. `SplitDoor`'s flux half `Φ` is near `1` there (deconfined centre).
* The gap inequality needs only one top **per sector** when the pair weights vanish between sectors. Done:
  `SectorBridge` (door to the terminal, `sectorGapAt_of_startAt` places it below line A's start).
* Their pairs are on the torus of finite period: every sector carries weight `Z_e/Z`, so every sector's gap is
  needed, not only `e = 0`.

## Next

1. Construction: local words (`PastTest`) commute with the centre twists of sheets away from their support;
   the quadrature pairs of `ChessRoute` (`LatticeQuadPairs`) in a basis adapted to the joint sectors
   (`JointFlux.gtriple`, `TorusTwist.gheat_sheet`), giving `LatticeSectorRep` from their kernel.
2. Inputs per sector: the sector chain (period rate → sector ratio, sector chess defect → excited part) from a
   start of each joint sector; at `SO(3) × ℤ/2` the `ℤ/2` sector `e = 0` is `DualStart`; the sectors `e ≠ 0` need
   the dual sum with characters (Poisson with `sgn(η·c)`), only wrapping clusters change.
