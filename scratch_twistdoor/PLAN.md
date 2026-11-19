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

## Construction done (2026-11-19, `SectorSum`, `SectorKernel`, `SectorBrick`; Tom: "Yes, build it")

* The tiles of their quadrature (`YM.Analysis.Quad`) are not permuted by the twists, so the split is at the kernels:
  `closedF_twisted_gen`, `sum_sector_closedF`, `sum_joint_closedF`, `op_sector`, `op_joint`, `sum_joint_pair`.
* Quadrature by sectors: `kernelSectorQuad` (any compact space), `SectorQuad.toSumRep` (a spectrum and top per
  sector; zero-trace sectors add nothing), the bridge in sum form `SumRep.gap`, `jointExistenceWithGap_of_sumGap`.
* Their kernel: `triple` (cubic `heat`, three sheet twists), `brickSumRep` (slab observable with invariant kernel),
  door `jointExistenceWithGap_of_brickSectorGap` (`FamilyBrickSectorGap`).
* PLAN row relabelled A4ᵉᶠ (A4ˢ was already `SplitDoor`'s).

## Next

1. Invariance: the slab observable of `SlabPairs.slabPairs` (smeared local words) has a kernel invariant under the
   centre twists of three sheets outside the smearing's support (read `YMGap/SlabPairs.lean`, `Brick`, `testB`).
2. Inputs per sector at `SO(3) × ℤ/2`: the sector spectra of `heat`; the `ℤ/2` sectors `e ≠ 0` (dual sum with
   characters).

## Slab invariance done (2026-11-19, `SlabTwist`; Tom: "Yes, prove it")

`testB_twist`, `extend_twist`, `brickOf`, `value_brickOf`, `pulse_brickOf_twist`, `spatial_margin`, `seen_box`,
`slabPairs_twist` (their `slabPairs` with the brick written out; the obtained brick must stay opaque, or the pair
step unfolds `comb` and times out), door `jointExistenceWithGap_of_twistSpectra` (`FamilyTwistSpectraGap`, with the
central element and the three directions chosen per group). Left on this thread: the sector spectra (the ratio and
excited part in every joint sector of `heat`), at `SO(3) × ℤ/2` the `ℤ/2` sectors `e ≠ 0`. Bisection copies:
`scratch_slabtwist/` (untracked, contain `sorry`).

## The sector spectra, started (2026-11-19, `SectorRatio`; Tom: "Yes, start them")

Ratio half done: `SectorQuad.ratio_of_defect`, `kernelSectorQuad_ratio`, `brickSumRep_ratio`, door
`jointExistenceWithGap_of_twistDefect` (`FamilyTwistDefectGap`). `SectorSum.unitSpec` fixed (ratio 0).

Next, two pieces:
1. The excited part by sectors: line A's chain `periodDefect → chessDefect (familyChessBound) → quadThermal →
   thermal` (`ChessRoute`, `ChessThermal`, `PenaltyOne`), redone with the sector spectra and sector pairs. Read
   `ChessThermal` first (how the thermal part is bounded by the chessboard expectation times `D e^D`).
2. The sectors' time defects at `SO(3) × ℤ/2`: the product of `TwistProduct` at general periods (`TorusTwist.xtwistZ`),
   `SO(3) ⊕ 1₄`'s time defect (line A's input there), the `ℤ/2` sector time defect (time-direction covering, fibre 2;
   characters for `e ≠ 0`).

## Excited part done (2026-11-19, `SectorChess`, `QuarterTwist`; Tom: "Excited part")

`SectorQuad.thermal_sq_le`, `SectorQuad.excited_le`, `sum_joint_chess`, `kernelSectorQuad_excited_of_bound`,
`brickSumRep_excited`; `symbol_eq_extend`, `pulse_twist_of_value`, `seen_box_gen`, `quarterSlab_twist`; door
`jointExistenceWithGap_of_sectorDefect` (`FamilySectorDefectGap`: the sectors' time defects only).

Left on this thread: the sectors' time defects at `SO(3) × ℤ/2`: the product of `TwistProduct` at general periods
(`TorusTwist.xtwistZ`), `SO(3) ⊕ 1₄`'s time defect (line A's at the connected group), and the `ℤ/2` sectors' time
defects (time-direction covering, fibre 2; characters for `e ≠ 0`).

## Tidy and SectorStart (2026-11-19; Tom: "lets clean it up still continue")

* Each sector module's docstring says its place on the route ("On the route"); README "The sector route, as it
  stands"; PLAN row A4ᵉᶠ.
* `SectorStart`: at `q = 1` the sector door's input is line A's time defect; `sectorDefectGap_of_startAt`.
* No sector box recursion: sector partition functions are not reflection positive in spatial directions; a time-only
  chain is not volume uniform. At `SO(3) × ℤ/2` use the product instead: next step there is `TwistProduct` at general
  periods (`TorusTwist.xtwistZ`) and the `ℤ/2` sectors' time defects.

## The split at SO(3) × ℤ/2 done (2026-11-19, `SectorProduct`; Tom: "Yes, start it")

`leafΦ`, `threadΦ`, `weight_Φ`, `mp_leaf`, `mp_thread`, `heat_Φ`, `z₂`, `act_Φ`, `sector_Φ`, `jointKernel_Φ`,
`closed_Φ`, `closed_im`, `brickSectorZ₂`, `brickSectorDefect₂`, `sectorDefectGap₂`, `jointExistenceWithGapAt₂`.
Lean notes: `Slice.weight` (ambiguous with `Wilson.weight`); `fun_prop` for continuity on threads (an explicit
`Continuous.comp` timed out unifying topologies); sector-kernel continuity from `SectorBrick.triple … .cont_joint`
with the three `letI`s; `show … from` to cross `gauge₂.core` / `G₂` in rewrites.

Next on this thread: the `ℤ/2` sectors' time defects at weak coupling (dual closed-field gas, time-direction
covering of fibre 2, characters for `e ≠ 0`).
