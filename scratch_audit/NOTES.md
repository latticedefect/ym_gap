# Audit: proved work that does not reach a door (2026-11-23)

Tom, 2026-11-23: "also didn't we already do all the slices already and tie this up I feel like there are large parts
of this proof that you are just ignoring that have been done and maybe not wired up properly"; "Yes, wire and audit".

Script: `audit.py`, on the last Lean reading of `scripts/graph.py` (`.lake/ymgap_graph/theorems.jsonl`,
`statements.jsonl`). It was run on the reading of 13:03, before the wire below, and again after it. `audit.out` is
the run after the wire. A door is a theorem
concluding `YangMills.JointExistenceWithGap`; *on a route* is graph.py's (a theorem a door's proof uses).

## What it asks

* **Q1**: theorems on no route that prove a statement a route needs, from hypotheses that are all proved.
  Equivalences and refutations (`not_…`) are left out. Raw hypotheses, which name no statement, are shown.
* **Q2**: joins that are missing at the group level. The family body of `X` reaches the family body of `Y` through
  theorems about one family, but no theorem joins `X` to `Y`. Three rules:
  * A raw hypothesis counts as a statement when its text is word for word that statement's family body, as with
    `a1gRungAt_of_periodRate` and `PeriodRateAt`.
  * A join is kept only if `X` speaks of every family `Y` asks about: one group against all groups, connected
    groups, penalty one.
  * A join is marked RAW when one of its steps has a hypothesis that matches nothing.
* **Q3**: closed statements that are proved, or follow from the sorry, whose proofs are on no route and reach no door.
* **Q4**: dead ends. Closed statements concluded on no route that nothing uses.
* **Q5**: open inputs whose body is proved, word for word, without the name.

The method was checked on the gap found by hand (`StartAt → PeriodRateAt`): Q2 finds it.

## What it found

**One real join, now a theorem** (`ProofPath`):

* `FamilyPeriodRateConnected → CubeSkeleton.A1gRungConnected` (S6), by `CubeSkeleton.a1gRungAt_of_periodRate` at
  every family of penalty one. That theorem had no user outside `CubeA1gFull`. New:
  `ProofPath.a1gRungConnected_of_periodRate`, `ProofPath.a1gRungConnected_of_path`.

**One join that was already there.** On the 13:03 reading, Q2 also found `StartAt g ⟶ PeriodRateAt g` at one
group. Its connected form already existed:
* `PeriodRateConnected.periodRateConnected_of_start`, the same family chain
  `torusStartAt_iff_const → ownStartAt_of_torusStartAt → periodRateAt_of_ownStartAt`;
* with `DoorWiring.periodDefectConnected_of_periodRate`, S5 from the start was a composition of two existing theorems.

I first wrote a duplicate (`DoorWiring.periodRateConnected_of_start`) and took it back. Q2 now skips a join whose
connected forms are already joined. `ProofPath.periodDefectConnected_of_path` and `sliceGapConnected_of_path` only
compose existing theorems.

So both open steps of the cube route, `periodDefect_connected` (S5) and `a1gRung_connected` (S6), follow from
`ProofPath.startAt_connected` (P1–P3). The record already said this in prose:
* `CubeA1gFull`: "the cube route asks no more than line A's period rate";
* `CubeSkeleton`: the block start "would make S6 superfluous".

The S6 theorem puts it in the graph. It closes nothing: the cube route is a weaker ask than the start, and a route
apart only if S5 and S6 are proved without it.

**Joins that are not real:**
* `FamilySliceReadsBoost`, `FamilyPeriodRate` or `PeriodRateAt` ⟶ `FamilyCubeSliceGap` or `FamilySectorGap` (RAW).
  `cubeSliceGapFamily_of_pairs` and `sectorGapFamily_of_pairs` take a raw thermal hypothesis: the excited part of
  the pairs goes to zero. That is the second input, `SliceTransferBridge` or `FamilyBelowHagedorn`, so it does not
  drop out.
* `FamilyBrickSectorGap ⟶ FamilySumGap`: sound, but each already reaches the terminal alone. The same holds for
  `FamilyPeriodRate` or `FamilyTorusStartConst ⟶ FamilySliceReadsBoost` (through `familySliceGap_iff_velocity`): the
  rate already gives the terminal alone.
* `FamilyLevelCount ⟶ …`: `FamilyLevelCount` is refuted (`LevelCount.not_levelCount`).

**Proved and reaching no door (Q3)**: `TransferForm` (T7a, `YangMills.transferForm`), `QuadratureForm` and
`SlabPairs`. No route takes them as named hypotheses. The routes use their lemmas directly: `pairRe_eq_form` and
`form_translate_eq_brickPair`, through `ChessRoute.slab_at` and `SlabTwist.slabPairs_twist`. So they are not unwired
work. The T7 inputs ask for the excited part with its own transfer form (`ThermalVanishes`), and a transfer form is
not unique.

**Conditional proofs (Q1)**. These hold in a regime, not at the family's coupling:
* strong coupling: `stiffDecorrelationAt_of_aboveFlip` (`18 tanh b₁ < 1`), `smallCoupling_of_le`, `rangeAt_of_lt`;
* finite-volume ratios: `sliceRatio_*`;
* one-lattice conditions: `confinedAt_of_defect`;
* one group: the `G₂` terminals of `CycleDoor`, `SectorCycles` and `SectorProduct`, which feed P4 one group at a
  time.

None is a wire.

**Q5**: none.

## What it cannot see

The audit matches statement names and exact body text. It misses any join that needs a lemma in between: an
inequality with other constants, or an `ε`–`δ` restatement. The 246 modules with no theorem on a route break down
by area as follows:

| area | modules | theorems |
|---|---|---|
| the trace route | 60 | 1338 |
| Wilson's law | 50 | 1299 |
| blocks and classes | 47 | 1336 |
| strong coupling | 31 | 429 |
| the time slice | 22 | 468 |
| the construction | 12 | 245 |
| thesis mechanisms | 10 | 397 |
| levels | 10 | 162 |

Most are end results, labs and refutations. This audit checked only what their statements say about the doors'
inputs.
