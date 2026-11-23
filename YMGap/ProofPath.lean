import YMGap.StiffnessConnected
import YMGap.CubeSkeleton
import YMGap.E8Touch
import YMGap.RicciFlow
import YMGap.PlaquetteAngle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import YMGap.BlockAndCurve
import YMGap.QuarterTwist
import YMGap.VortexDecay
import YMGap.FluxCost
import YMGap.SectorCycles
import YMGap.HagedornGibbsBias
import YMGap.RicciScaling
import YMGap.ThermalPurity

/-!
# The proof path as a skeleton: six named open steps, the rest proved (2026-11-21)

**This file is imported by nothing** (as `YMGap/Challenge.lean` and `YMGap/CubeSkeleton.lean`): the default target has
no `sorry`. Each `sorry` below is a named step; `#print axioms` of the final theorems shows `sorryAx` entering only
through them.

## Where this comes from

Tom, 2026-11-21, on the routes page listing as live some inputs the tree has refuted: "the vacous statement might not
be vacous if we get more infromation on it... can you think about what we have what has changed and talk to me and
build a proof path skeleton even if it has sorries that can be filled".

## What we have, and what changed

* **The doors.** `ConnectedStart`: line A's start at one group gives the terminal at that group, with no other open
  input (`jointExistenceWithGapAt_of_startAt`). `StiffnessConnected` (today): the stiffness line's three inputs, asked
  of connected groups, give that start. Of the three, the one that asks no rate against the running is the iteration
  started at the reference scale (`ReferenceStiffness`): reference cells of bounded stiffness, the iteration from them
  down to a threshold, and the decorrelation at the threshold.
* **What changed today.** The stiffness the door bounds is a pair stiffness, the ergoregion of the cell's pair
  (`StiffnessPair.stiffness_eq_pairStiff`, `ErgoStiffness.pairStiff_eq_ergo`). For a pair, one doubling of the period
  is the exact map `h ↦ 2 log cosh (h/2)` (`StiffnessPair.doorStiff_double`): a drop of `2 log (2/(1 + e^{−h}))`,
  close to `2 log 2` while the pair is stiff, and a squaring once it is small. On `E₈` the stiffness sits on rungs
  (`ErgoStiffness.stiffE_iterate`). And the one-link number for the directions that do not commute, the adjoint
  letter, is exact (`LinkAdjoint`, `PlaquetteNeighbour`).
* **The statements the tree refuted.** The all-group starts are false at `SO(3) × ℤ/2` (`TwoComponent`), a group with
  two components whose degenerate vacua keep the defect above a constant. They are false as stated, not in what they
  mean: with the number of vacua known the constant can be taken out (`TwistKept`), and for that group the terminal
  is reached from its identity component and its proved `ℤ/2` sectors (`CycleDoor.jointExistenceWithGapAt₂_of_SO`).
  The general form of that step is P4 below.

## The path

For a simple connected group:

* **P1 `referenceCells_connected`** (open: their renormalisation group on pinned, twisted cells). Along every family, cells of bounded physical
  size have stiffness at most a number of the family: their running, read on our cells.
* **P2 `oneDoubling_connected`** (open: the core). `OneDoublingAt g θ δ`: one doubling of the side of a cell lowers
  its stiffness by `δ` while it is above `θ`. For a pair in the period this is a theorem with
  `δ = 2 log (2/(1 + e^{−θ}))` (`pair_one_doubling`, proved here).
* **P3 `decorrelation_connected`** (open: the O(3) paper's second half, for the Wilson law). Cells of stiffness `θ`
  give a doubling defect that decays on their scale.

Proved here: **`iteratesFrom_of_oneDoubling`** (one doubling, repeated, is `ReferenceStiffness.IteratesFrom` with the
factor `2^⌈(h₀ − θ)/δ⌉`: no rate is asked of `δ`), `referenceIterationAt_connected`, `startAt_connected`,
**`jointExistenceWithGapConnected_of_path`**.

**The Ricci flow and how the pair's law outpaces it** (Tom, later: "do we use ricci flow here on the gap and how it
outpaces it as well"). Their renormalisation group runs the coupling down to their reference level at the one-loop
rate, which is the Ricci flow of the group's metric (`RicciFlow.hatBeta_coarse`, `transfer_ricci`), and P1 is that
running read on our cells. Below the reference level, in P2, the flow is not used: `ReferenceStiffness` records
that the quadratic count gives no gain in four dimensions and that the drop has to come from the fluctuations
transverse to the commuting directions, which neither Lean has; those directions are what make the group Einstein,
`Ric = casimir/4` (`RicciFlow`), the curvature that drives the flow. My reading, not proved: at weak coupling P2's
drop per doubling is the flow's step. For a pair the law is exact, and it shows the two regimes:
**`pair_drop_le`** (while stiff a doubling drops the stiffness by at most `2 log 2`: a bounded drop per doubling, a
linear flow in the logarithm of the scale) and **`pair_double_le_sq`**, **`pair_collapse`**,
**`pair_iterate_collapse`** (near disorder a doubling squares it, `h ↦ ≤ h²/4`, so after `j` doublings
`h ≤ 4(h₀/4)^{2^j}`: doubly exponential, faster than any linear flow).

**The time half of the contraction, on their kernel** (Tom: "okay can we solve contraction"). Proved:
`ladderStiff s = log(s/(s − 4))`, the stiffness of a ladder value (for a pair at the period `N`, `s = 4cosh²τ` and it
is `−2 log tanh τ`); **`pair_law_ladderStiff`** (the pair's doubling law sends `ladderStiff s` to
`ladderStiff ((s − 2)²)`: the tick of `BlockAndCurve` is the pair law in this variable); **`wilson_stiff_double`**
(at every coupling and on every spatial torus, a time ladder past the cusp at the period `N` is past it at `2N` and
`ladderStiff (s(2N)) ≤ 2 log cosh(ladderStiff (s(N))/2)`, from `BlockAndCurve.wilson_tick`);
**`wilson_stiff_collapse`** (along the periods `2^j N₀`, `ladderStiff ≤ 4 (ladderStiff (s(N₀))/4)^(2^j)`: once
started, the contraction in time runs at least as fast as a pair's, doubly exponentially). What is not proved is
the start: a period `N₀` of bounded physical size, uniformly in the volume, at which the time ladder is past the
cusp by a fixed margin. In a large box at a fixed physical period the many excited states pull `s` toward `2`,
and a start that waits for the volume (`N₀ ≈ log(volume)/m`) gives a rate that falls like `1/log(volume)`. The
start in a box of bounded size is the space half, P1–P3.

**The start at `d = 1`, and the hole compressed to a dot** (Tom: "its 1 the kerr hole", "its a dot", "dot and line it
has nothing to compare to itself the singularity"). Proved: **`kerr_hole_start`** (a Kerr hole, two distinct
horizons `y < x`, is past the cusp, `4 < ladder x y`, and the stiffness of its ladder value is its pair stiffness:
the start is automatic at the bottom rung; the over-spun side needs many levels, and a hole has two);
**`dot_stiff`** (a dot, one level with the inner horizon gone, has stiffness zero: nothing to compare itself to);
**`kerr_hole_to_dot`** (under doublings of the period the hole's stiffness tends to zero: the inner level vanishes
against the outer and the hole compresses to the dot). What the drop to `d = 1` needs is that the cell be its core
pair: `StiffCorePairAt` below.

**P2 joined to the Ricci flow's step** (Tom: "Yes, join them"). Proved: **`flow_doubling_step`** (wherever on the
flow, one doubling of the scale lowers their running coupling by exactly `slope · log 2`, from
`RicciFlow.flow_flowTime`); `flowStep_pos` (positive at a simple group, through their `GaugeGroup.coreSimple` and
`RicciFlow.slope_pos`); **`oneDoubling_of_followsFlow`**, **`oneDoubling_of_flow`**, `referenceIterationAt_of_flow`,
door **`jointExistenceWithGapConnected_of_flow`**. Open in that form: **`FollowsFlowConnected`**
(`StiffFollowsFlowAt g c θ`: one doubling of a cell lowers its stiffness by `c` times the flow's step while it is
above `θ`; at the classical level the stiffness is the coupling, `stiffAt_initial`, which is `c = 1`). It is P2 with
the drop named, so at least as strong as P2; what it adds is that the drop is the step of their own running,
continued below their reference level.

**Keep applying the flow, then drop to the core** (Tom: "we need to compress further down to d=4, d2 down to d=1
which is just the core of the kerr blackhole", "well keep applying ricci flowand drop it yes"). The ladder in the
record: `8 → 4` the fold, which loses nothing (`H4Fold.fold_top_injective`), and the squeeze (`gravity_squeeze`);
`4` the quaternion half-step (`HalfBlock`, `QuaternionLadder`); `2` the complex corners `i`, `ρ` (ladder values `0`,
`1`); `1` the core pair: every cell's stiffness is a pair's (`StiffnessPair.stiffness_eq_pairStiff`, the pair of its
untwisted and twisted partition functions), on which the doubling law is exact. Open at the bottom rung:
**`StiffCorePairAt g θ`** (below `θ`, one doubling acts on a cell's stiffness at least as on its core pair,
`h ↦ 2 log cosh(h/2)`). Proved: **`flow_then_core`** (with the flow above `θ ≤ 4` and the core below it, a side
`R' ≤ M R` brings any cell to `θ`, and `j` more doublings bring it to `4(θ/4)^{2^j}`). Why two phases, my reading:
in the stiff regime the pair law would drop the stiffness by nearly `2 log 2` per doubling, faster than the
running's step `slope · log 2` at `c = 1` whenever `slope < 2`, so above `θ` the flow is the right law and the core's
law only below it.

For a simple group with several components:

* **P4a `componentsSectorDefects`** (open, cut 2026-11-21 to the sectors; restated 2026-11-23 to the groups whose
  component group is central, `CentralComponents`): the sectors' time defects at that group (`SectorDefectsAt`, every
  joint flux sector about its own top); **`jointExistenceWithGapAt_of_sectorDefects`** (proved) gives the terminal
  there.
* **P4b `componentsNonCentral`** (open, 2026-11-23): at a group whose component group is not central (`SO(3) × S₃`),
  the terminal itself. There the centre's sectors miss the components: the `S₃` block's zero-temperature time defect
  is `log 21`, so the 2026-11-21 form looked false. `components` is proved from P4a and P4b.

Then **`jointExistenceWithGap_of_path`**: the terminal.

## What each step would take

* P1: not a reading of their library (scoped 2026-11-21, after a read of `YM/RG/`). Their renormalisation group
  controls the torus partition function only: its representatives must be gauge invariant and covariant under
  every torus symmetry (`Activities.Valid.moves`), and a pinned cell has neither; a non-central twist also
  breaks gauge invariance, and their walks are read through the adjoint (`Slot.eval`), which does not see a
  centre phase. Pushing the pinned, twisted weight down their levels is routine (`push_integral` and the block
  density are local); bounding the result at the reference level, a boundary-conditioned step with derivative
  bounds on their forced gas, is new analysis.
* P3: the argument exists for O(3) (`preliminary.tex`, "From small stiffness to local decorrelation"); for a gauge
  field the twists are of links, and it has to be redone.
* P2: the passage from weak to strong coupling, one doubling at a time. `ReferenceStiffness` records that in four
  dimensions the quadratic count gives no gain (`ModeGain`) and that the gain has to come from the fluctuations
  transverse to the commuting directions. Today's exact handle on those is the adjoint letter. Not derived.
* P4: the time defect of each joint flux sector about its own top, for a general group with finitely many
  components; the door from it is proved (Part IV).

## What is not here

* Any of P1 to P4.
* The cube route (`CubeSkeleton`) and the word (`Challenge`) are other paths to the same terminal; this file does
  not use them.
* `OneDoublingAt` is asked at every coupling and every side, for the worst pin. That it holds in that form, rather
  than only from the reference cells on, is part of P2.

## Part II: the code compression as gravity's squeeze

Tom, later the same day: "3 strong 5 weak.. in the heck trace and should be in the code compression", "can you
write the skelton with sorries please"; then, to the reading that the code compression is gravity's perpendicular
squeeze with the weak `√5` between the shells: "Yes, that reading"; and "phi 214 releates to the roots".

**What the thesis says** (read 2026-11-21). The fold `E₈ → H₄ ⊕ φH₄` carries electromagnetism on the parallel `H₄`,
the transverse shear, and gravity on the perpendicular `φH₄`, the compression mode: each cascade step compresses the
perpendicular directions, and `φ` is the scale between the two spaces (Ch 13 §13.1.11 and §13.7.3, Ch 4 §4.5,
§4.5.2c). The weak force is the ramification of the golden field itself, `5 = disc ℚ(√5)`, where the golden pair
collapses (Ch 9 §9.1.2c); gravity at `7`, inert in `ℚ(√5)`, shifts the pair without breaking it (§9.1.2d). The depth
of gravity's compression is `φ^{−214}`, `214 = 2·107 = 240 − 26`: every root of `E₈` but the 26 of the `F₄` matter
core (Ch 12, `insight:gravity-depth-is-all-roots-minus-f4-matter`; the integers are a theorem, the selection an
identification: a 26-dimensional representation is not 26 chosen roots). The force assignments are identifications
throughout.

**In the Lean** (`E8Block`, `E8Touch`; an icosian `x` with parallel norm `par`, perpendicular norm `perp`,
`N = par · perp`, and `(par − perp)² = 5 B²`):

* **Gravity's squeeze, one level** (`gravity_squeeze`): `par ↦ φ² par`, `perp ↦ φ⁻² perp`, `N` kept. The propagator
  `perp/par` falls by `φ⁻⁴` per level (`E8Touch.propagator_up`), the touch rises by `2 log φ` (`touchE_up`).
* **The perfect lattice** (`perfect_iff`): `B = 0` exactly when `par = perp`, touch zero. **The weak floor at a
  defect** (`weak_floor`, `E8Touch.touch_gap`): if `B ≠ 0`, `4 sinh²(touch) ≥ 5/N`.
* **The weak term above the cusp** (`cusp_add_weak`): `4 cosh²(touch) = 4 + 5 B²/N`. For their cube-fixed pair
  `sA = 4 cosh²(touch)` (`CubeA1gTouch`), and `sA = 4` is touch zero: two equal levels, no gap. An `E₈` level stands
  above that cusp by the weak `5` times `B²/N`, and the squeeze raises it by `φ⁴` per level.

**Open in Part II:**

* **G `weakAboveCusp_connected`.** Along every family of a simple connected group, at all large lattices, some period
  `N` has the cube-fixed ratio of their kernel at least `4 + 5 B_k²/N`, the weak term of an `E₈` point raised `k`
  levels, with `k` linear in the physical period (`2k ≥ c · a N + 2`): their kernel stands above the cusp by at least
  the weak term of `k` levels of gravity's squeeze. It is `E8Touch.A1gReadsE8At` in other words
  (`weakAboveCusp_iff_readsE8`), and it gives the cube route's open step S6 (`a1gRung_of_squeeze`).
* **S5**, the cube route's thermal input, is used as it stands (`CubeSkeleton.periodDefect_connected`).

Proved: `cubeTransferGapAt_of_squeeze` (the cube route's assembly with G in the place of S6),
**`jointExistenceWithGapConnected_of_squeeze`**, and with P4 **`jointExistenceWithGap_of_squeeze`**.

**The depth: both counts tried** (Tom: "I'm not sure. try both"). The levels `k` are the depth of the squeeze and
`c` its levels per unit of physical period; one level is the factor `φ⁴` between the two norms, so the cube route's
rate is `n = 2c` rungs per unit of physical time and a word falls by `φ^{−n/48}` per half unit. `RootRate c` is G
with `c` fixed. **Reading 1** `AllRootsRate` (`n = 240`, `c = 120`: `φ^{−5}` per half unit) and **reading 2**
`GravityRootsRate` (`n = 214`, `c = 107`: `φ^{−107/24}` per half unit). Proved: the first implies the second
(`gravityRoots_of_allRoots`), each gives G and the terminal at connected groups with S5
(`jointExistenceWithGapConnected_of_allRoots`, `_of_gravityRoots`). Neither is a new `sorry`.

What their running says about both. **As a depth**, the count of golden rungs from their reference level (spacing
one, coupling `bar`) to the end of the flow: `depth_gt`, from `RicciFlow.extinction_gt` (`bar > 6.5·10⁵` for every
`Final`), puts it above `650000/(slope · log φ)` rungs, above 240 at every group with `slope ≤ 5000`; for `SU(3)`,
with their normalisation `casimir = 2N² = 18` (README; not in Lean), `slope ≈ 0.836` and it is above `1.6·10⁶`. So
neither count is the depth of their families. **As a
rate**, `n` rungs per unit of their physical time, the A₁g ratio falls by `e^{−m a}` per step for a gap `m` in
their units, so `n log φ ≤ m` (up to the factor 2 of `A1gRungAt`). Their family keeps physical lengths fixed with the
coupling `bar` at spacing one, so a gap at the scale where the coupling becomes strong is near `e^{−bar/slope}` in
those units (asymptotic freedom; physics, not Lean), and `n = 240` or `214` asks a gap of order `10²` there. So
both readings, as rates in their units, are expected false by that margin. What would carry a count of roots is a
second scale: in pure Yang–Mills there is one, and the thesis's `214` compares two (the Planck cell and the
electron). With the reference cell as that cell, the depth reading asks `bar ≈ n · slope · log φ`: for `SU(3)`
about 86 at `n = 214` and 97 at `n = 240`. The inequality `reference_weak` proves holds on `1.8 ≤ bar ≤ 84` and on
`bar ≥ 8.9·10⁵`; their delivered families take the upper branch (`final_bar_gt`), so both values lie outside them.

**The Planck cell as the second scale** (Tom: "The Planck cell"). `planckCoupling G n = n · slope · log φ` is the
coupling at the Planck cell if the gap lies `n` golden rungs below it, and `planckTime` places that cell on their
flow (`flow_planckTime`). Proved: **`planck_depth`**, from the Planck cell to the end of the flow is exactly
`n log φ` of log-dilation; **`planckTime_gt`**, for every family their theorem delivers the Planck cell is coarser
than their reference level by more than `(6.5·10⁵ − β_P)/slope`, so all of their controlled renormalisation group
lies below the Planck length and the flow from their reference level to the Planck cell lies beyond it;
**`planck_gap_eq`**, a gap of `φ^{−n}` per Planck length is `e^{−bar/slope}` per unit of their length, whatever `n`.
So in their units both counts give one gap scale: the count places the Planck cell (`β_P ≈ 86` for SU(3) at
`n = 214`, 97 at 240; 38 and 43 for SU(2)) and leaves G as it is, with its rate per family. The `RootRate` readings
above ask one rate for all families, which this reading does not. Between their reference level and the Planck cell
the flow crosses `84 < β < 8.9·10⁵`, where the inequality of `reference_weak` fails.

## Part III: the steps at the mapped corners

Tom, the same day, after the reading "the contraction, and at a defect the angular gap between `[111]` and the Wick
closure is the mass gap; energy that cannot pass the photon channel disperses as heat or, if sufficient, reforms
as a particle going back and forth": "so only certain anngles are particles which are mapped", "and they should be
the steps e.g. lette to words", and to stating it: "Yes, state it".

The record: an angle closes only at a rational part of a turn (README, "The walk and phase closure": 32 of 38,437
computed pairs); the letter is an angle at every coupling (`PlaquetteAngle.letterAngle`), and at the triangle's
corner `π/n` its square is the ladder value `ladderS n` (`ladder_of_corner`); the class door at the area coupling
asks only the model's link term no slower than the classes (`PlaquetteAngle.AreaClassInput`, through
`rate_eq_kappa_iff`).

Proved here: `linkAngle` (`arccos` of the link term of a step); `linkTerm_of_corner` (at a corner `π/n`, `n ≥ 2`,
the link term is `cos(π/n)`); **`cos_sq_corner_le`** (`cos²(π/n) ≤ 3/4` for `2 ≤ n ≤ 6`); **`cos_sq_hexagon`**
(`cos²(π/6) = 3/4`: the hexagonal corner is exactly the contraction `κ = 4·3/4² = 3/4` of a half-step family of
norm 3, `kappa_of_three`); **`three_quarters_lt_cos_sq_heptagon`** (the corner `π/7` does not pass). So for the
strong half-step the corners that pass are the two-, three-, four-, five- and six-fold ones, and the hexagon is the
edge. **`areaClassInput_of_corner`**, door **`jointExistenceWithGap_of_corner`**.

**The corners and the sheet swap** (Tom: "no on the corner and sheet swaps", "turok and harntold and homolomony";
the thesis's record: Ch 4 seam items (ii), (x), (xi), with Hartnoll–Yang's billiard, the `(2,3,∞)` triangle, and
Turok's CPT-symmetric cosmologies). Proved:

* **`cornerPasses_iff_le_six`**, **`cornerPasses_iff_closes`**: for `n ≥ 2` a corner passes the strong classes
  exactly when `n ≤ 6`, exactly when the `(2,3,n)` triangle closes, spherical or flat (`LadderGap.excess n ≥ 0`).
  The hexagon is the flat triangle; the Hurwitz triangle `(2,3,7)`, the frustration's `7`, is the first
  hyperbolic one.
* **`archimedes`**, **`cusp_distance_pi`** (Tom: "andn then we stuff at many triangles around the cricle to give
  pi"): `n · sin(π/n) → π`, and the corners close in on the cusp at that rate, `n²(4 − ladderS n)/4 → π²`.
* **`linkAngle_zero`**: at zero coupling the step's link angle is `π/2`: the corner `i` of the modular triangle, the
  quarter turn. At their reference coupling the link term is near `1`, the cusp. The ladder values of the three
  corners `i, ρ, ∞` are `0, 1, 4` (`LadderBridge.ladderS_two`, `ladderS_three`, `ladderS_tendsto`).
* **`corner_cells`**: on the fifteen classes the corner `i` is the class `0` (one `T₂` loop, mass 3: weight 2,
  `|Aut| = 4`, `j = 1728`, the time modulus of the flat universe), the corner `ρ` the class `11` (no loop, mass 2:
  weight 3, `|Aut| = 6`, `j = 0`, its space modulus), and the class `12` the `D = −7` cell on the wall; the sheet
  swap (`Flip167.flip167`, the Fricke involution at 167, Turok's CPT sign and Hartnoll's parity by item (ii)) fixes
  all three.
* **`odd_vanishes_at_corners`**: an observable odd under the sheet swap vanishes on those three classes, item (xi):
  the root-number-odd sector, the golden pair (`Flip167.golden_two`), is zero at the orbifold points, as Hartnoll's
  odd Maass forms are on the walls.

Not done here: the holonomy model of Ch 5 §5.5.5 (letters on the isogenies, `I − zT_q`, the critical hopping
`1/(q + 1)`) is in ym_gap's `LinkHolonomy` and `ClassHolonomy` and is not joined to the corners.

**The Miller planes in their cube group** (Tom: "the miller planes 111 a the 3 colours of the trainages face and the
miller plans 100 are the colour by colours frieke involution frobieus swaps", "on the vertexs"). The three colours
are the three space axes, the vertices of the `(111)` triangle; their cube group (`CubeSkeleton.cubeGroup`, the 48
signed permutations of their `YM.Signed` fixing time, under which their kernel is invariant,
`CubeInvariance.heat_cubeAct`) splits along the two families of planes. Proved:

* **`colourSwap`** `k`: the reflection in the `(100)` plane of the axis `k`, a cube move (`colourSwap_mem`) that
  keeps every colour (`colourSwap_perm`), is an involution (`colourSwap_sq`), and commutes with the other two
  (`colourSwap_comm`): the colour-by-colour swaps.
* **`colourCycle`**: a third of a turn about `[111]`, a cube move (`colourCycle_mem`) moving the triangle's vertices
  `0 ↦ 1 ↦ 2 ↦ 0` with time fixed (`colourCycle_apply`), of order three (`colourCycle_order`): the `ℤ/3` of the
  corner `ρ`, whose stabiliser `S₃` permutes the three scale factors (thesis Ch 4 item (x)).
* **`quarterTurn`**: the quarter turn in the `(100)`-type plane of the axes `0, 1`, a cube move
  (`quarterTurn_mem`) of order four (`quarterTurn_order`), whose square is the swap of both of its colours
  (`quarterTurn_sq`): the `ℤ/4` of the corner `i`, the Wick rotation `η ↦ iη` of item (x).
* **`cube_eq_perm_mul_swaps`**, `cube_factors_mem`: every cube move is a permutation of the three colours times
  colour swaps, both cube moves.

**The sheet swap is the same involution** (Tom: "its not.. its the cell jitterbugging and the same colour verters
create the sheets.. they swap by friend involution as it transforms", "its ricci flow compressing it"). The sheets
are made by the same-colour vertices of the cell as it jitterbugs under the compression of the Ricci flow, and the
Fricke involution exchanges them as the cell transforms. At 167 it is `W = (4 6)(7 8)` (thesis Ch 4 §4.5.7: its
odd sector `e₄ − e₆`, `e₇ − e₈` is the golden pair; the full exchange `U₈` is three reflections, `det U₈ = −1`, and
its spinor lift exchanges `S⁺ ↔ S⁻` with `Û² = −I`), and the edge `(7, 8)` is the one the Ricci flow collapses
(§4.6.6). The representative Miller colouring of the twelve-vertex core (§4.6.8) is not the sheets: my earlier
note that the flip "crosses red and blue" compared against it and is withdrawn.

**The jitterbugging cell** (Tom: "yes"). `jitterA t k a b`: the vertex of colour `k` at twist `t`, its `k`-th
coordinate zero, then `±1`, then `±t` (the cuboctahedron at `t = 1`, the icosahedron's three golden rectangles at
`t = 1/φ`, the octahedron at `t = 0`); `jitterB`, the other twist (`±t`, then `±1`). Proved: **`jitterA_sheet`**
(the four vertices of a colour make its sheet, in the `(100)` plane of its axis); **`face_equilateral`** (the `(111)`
face `(0, 1, t)`, `(t, 0, 1)`, `(1, t, 0)`, one vertex of each colour, is equilateral at every twist);
**`cycle_jitterA`** (the colour cycle takes colour `k` to colour `k + 1` in the same twist); **`flip_jitterA`** (a
colour swap keeps the twist); **`quarter_jitterA`** (the quarter turn takes every vertex of one twist to a vertex of
the other: the swap of the sheets); **`jitter_one`** (at the cuboctahedron the two twists are one cell). Not here:
the twist as a function of the flow's time (the Ricci flow compressing the cell is Tom's reading, and the thesis's
flow is the Ollivier–Ricci flow on `B₂(167)`, §4.6.6, a different object from the coupling's flow of `RicciFlow`).

Open: **H′ `cornerClassInput`**: every family has, on a half-step family of norm 3 with the Ramanujan bound, a class
model of its descent whose step's link angle is a corner `π/n`, `2 ≤ n ≤ 6`. It is at least as strong as
`AreaClassInput` and so as `ClassClock.ClassBlockInput`: it fixes the model's coupling at a corner (the couplings
where the link term is `cos(π/n)`), and the model itself (the bounds `proj`, `cond` of the descent) is as open as
there. The angle is that of the model's link term, not the plaquette letter of their kernel (`letterAngle`), which
tends to the cusp at their reference coupling.

Set aside, not used: the first Part II of that day, on the Brandt tables of level 167 (Tom: "you're … doing finit
again"); its text is kept in `scratch_proofpath/PartII_level167_set_aside.lean.txt`.

## Part IV: the centre cut

Tom, the same day, after the scope of P1 found their renormalisation group blind to the centre (their walks are
read through the adjoint, `PathActions.Slot.eval`; their representatives are gauge invariant and torus covariant,
`Activities.Valid.moves`): "well maybe why they can't prove it", "time is complex on on the imaginary axis..", and to
building the stiffness line on centre twists: "exactly yes our shit works so cut it up and fix it".

A centre twist in the time direction is a phase in imaginary time: the twisted partition functions are the Fourier
transform of the electric-flux sectors (`FluxSplit.twisted_eq_sum`, from `FluxSectors.twTrace_eq_sum_flux`), each
sector is nonnegative (`FluxSectors.flux_nonneg`), and phase closure, `Σ_r χ(re) = q` at `e = 0` and `0` otherwise,
selects the sector with no flux. That is what our side sees and their library does not. Cut along it:

* **P4 to the sectors.** `SectorDefectsAt g` (the sectors' time defects, `QuarterTwist.SectorDefectGap`, each joint
  sector about its own top); **`jointExistenceWithGapAt_of_sectorDefects`** (proved: the terminal at that group,
  through `SectorBrick`, `SectorSum`). P4's `sorry` is now `componentsSectorDefects`, this form at a group with
  several components, in place of the terminal itself; it is the form the record does not refute at `SO(3) × ℤ/2`
  (`SectorBridge`).
* **The stiffness line on centre twists.** `centreStiff D n β s k = 2 log Z − log Z(z^k) − log Z(z^{−k})` on their
  torus. **`deficit_le_stiff`**, **`phiAt_le_centreStiff`** (proved, every coupling and side, no hypothesis): the
  vortex deficit is at most half the mean centre stiffness. **`vortexArea_of_centreStiff`**: area decay of the
  centre stiffness (`CentreStiffArea`, open) gives the confinement half `VortexDecay.VortexArea`;
  **`jointExistenceWithGap_of_centreStiff`**: with the no-flux half `VortexDecay.NoFluxDecay`, the terminal.
* **The `ℤ/2` centre is the core pair.** **`twisted_two`** (`Z(z) = Z₀ − Z₁`), **`centre_pair_two`**,
  **`centreStiff_two`** (proved, on their torus of even side, every coupling): the `ℤ/2` centre stiffness is exactly
  `doorStiff Z₀ Z₁`, the door stiffness of the pair (no flux, flux). The bottom rung's core pair (`StiffCorePairAt`),
  for the `ℤ/2` centre, is the pair of its two flux sectors.

What the cut leaves, said plainly. The no-flux half is not a centre statement: with the centre element `1`, the only
one a group with no centre has, it is line A's torus start itself (`CentrelessDoors.noFluxDecay_iff`), and at
`SU(N)` it is the gap of the colour-neutral states, the glueball gap. Phase closure removes the flux sectors from the
problem and leaves that gap as it was. The centre stiffness's area decay is 't Hooft's confinement criterion at
bounded physical size, not proved here either.

## Part V: the light cone

Tom, the same day: "lets think about light the boost cones.. its moving stright the the light cones all the little
spiral insight it perfectly twoards gravity it doesn't experimence time, at this scale there is no measurement it
needs to measure from the past.. primes give you that but you got to rememebr that that twist is nessisry because
hexagons can't tile 3d", "its also why we have music its the circle osf fiths"; to joining the twist's floor to the
light-cone door: "Yes, join them"; and "take the matter cone and remove the light cone you'll get the mass gap".

Their terminal's mass gap is that sentence: no spectrum with `p ≠ 0` and `p² < Δ²`, the forward cone with the light
cone and the shells below `Δ` removed; `WightmanTheory.hasMassGap_of_energy_gap` (`LorentzGap`) proves, by boosts, that an energy gap
gives it. A pair of levels is a point in light-cone coordinates: its velocity `(x − y)/(x + y)` is `tanh` of its
rapidity (`SurfaceGravity.velocity_param`), and doubling the period adds that rapidity to itself
(`SurfaceGravity.velocity_sq`). On the `E₈` lattice the coordinates are `(par, perp)` and the mass is `N = par · perp`.

* **`matter_minus_light`**: the lattice meets the light cone only at the vacuum, every other point has
  `par · perp ≥ 1`, and the squeeze keeps `par · perp`: the lattice's matter cone with the light cone removed lies on
  or above the mass shell `N = 1`, by integrality. **`velocity_lt_one`**: every point off the vacuum moves strictly
  inside the cone.
* **`squeeze_speed`**, **`squeeze_boost`**: one level of gravity's squeeze is a boost of speed `√5/3`, rapidity
  `2 log φ` (`φ² − ψ² = √5`, `φ² + ψ² = 3`), composed by the relativistic law.
* **`velocity_sq_E8`**, **`weak_speed_floor`**: `v² = 5B²/(5B² + 4N)`; off the perfect lattice a point moves at
  least at `√(5/(5 + 4N))`. The weak floor is a floor on the speed.
* **`SliceReadsBoost`** (open): their (vacuum, excited) pairs are boosted over `N` steps at least as far as an `E₈`
  point raised `k` levels, `c a N ≤ 2k`. **`familySliceVelocity_of_readsBoost`**: it gives the light-cone floor
  `tanh(Δ a/2)` with `Δ = 2c log φ`. **`jointExistenceWithGap_of_readsBoost`**: the terminal, through
  `jointExistenceWithGap_of_surfaceGravity`, with that door's second input `TimeDefectRoute.SliceTransferBridge`.

What it is and is not. The lattice statements are theorems. The reading is the door's floor written in the
squeeze's units, `c` levels per unit of physical time; it asks no less than the floor it gives, and it is the same
reading as Part II's G, on the slice spectra instead of the cube-fixed ratio. The slice transfer bridge is open
(it follows from a block start with the proved chess bound, `BlockPeriod.sliceTransferBridge_of_blockStart_chessBound`).
In the lattice the gap is the mass shell `N ≥ 1`, kept by the boost; in the door it is a floor on the rapidity per
unit time. The step between them, that their spectrum is a lattice of this kind, is the open reading.

## Part VI: the thermal side

Tom, the same day: "yeah but combine it with the thermo", "and the geometry that we ahve developed"; to building the
thermal side in the light-cone variable: "Yes, build it".

The light-cone door has two inputs: the velocity floor, and the thermal one, `TimeDefectRoute.SliceTransferBridge`
(the excited states' part of the pairs at the torus's own period). With the proved chessboard bound
(`familyChessBound`) the bridge follows from `FamilyPeriodDefect`, the time defect at the own period vanishing
(`familyChessDefect_of_bound`, `sliceTransferBridge_of_chessDefect`). One variable carries all three sides:
`t = tanh(β/2)`, `β` the gap times the period.

* **Thermo.** **`velocity_gibbs`**: a pair's velocity is its Gibbs polarisation, the difference of the two
  populations; for `(1, e^{−β})` it is `tanh(β/2)`. **`pair_defect_lorentz`**: a pair's time defect is
  `log(2/(1 + v²))`, zero on the light cone and `log 2` at rest. **`spectrum_p_le_thermal`**: on any spectrum whose
  excited levels are at most `ρ` times the vacuum, the time defect at `N ≥ N₀` is at most `2ρ^{N − N₀}` times the
  excited weight at `N₀`: energy against the count of states.
* **Hagedorn and the geometry.** `zV`, the single-letter function of the free gauge field on `S³`
  (`HagedornGibbsBias`). **`hagedorn_tanh`**: `1 − z_V = (3t² − 1)/(2t³)`; **`below_hagedorn_iff`**: the count of
  states converges (`z_V < 1`) exactly when `t² > 1/3`; **`hagedorn_at_magic_angle`**: the Hagedorn point is
  `t² = cos²θ` for the turn `θ` of the norm-two half-step `1 + i + j` along `[111]`, whose double is the tetrahedral
  angle (`BlockAndCurve.diagThree_magic`), the step that does not close in three dimensions. **`unit_defect_beats_hagedorn`**:
  an `E₈` point of mass one off the perfect lattice moves at least at `√5/3`, the squeeze's speed, above `1/√3`.
* **The join.** `SliceEntropy` (open per torus: the excited weight of their spectra at a period `N₀` is at most `K`).
  **`defect_le_thermal`** (proved): a velocity floor `tanh(δ/2)` and that count bound their time defect at every
  `N ≥ N₀` by `2K e^{−δ(N − N₀)}`, through the spectra of `SliceGaussLaw.slice_spectrum`.
  `FamilyBelowHagedorn` (open: their tori grow in physical units, and the count is bounded at a period of bounded
  physical length). **`familyPeriodDefect_of_thermo`**, **`sliceTransferBridge_of_thermo`**: the velocity floor and
  the count give the thermal input. Doors **`jointExistenceWithGap_of_lightThermo`** (the light-cone door with its
  bridge supplied: inputs the velocity floor and `FamilyBelowHagedorn`) and **`jointExistenceWithGap_of_boostThermo`**
  (the squeeze's boost and the count).

What it leaves. The bridge is no longer a separate input on this door: what replaces it is a bound on the count of
excited states at one period of bounded physical length, uniform along the family. That count is the lattice side
of the Hagedorn sum; the free computation on `S³` (`zV`) is a model, not their kernel, and nothing joins the two.
By their indexing the physical side is the period `period p` (spacing `1/denominator N`, `side = period p ·
denominator N`; `CubeA1gLevels`' account), which runs through all large volumes along `o.fuse`; that it tends to
infinity is asked in `FamilyBelowHagedorn`, not proved here. The velocity floor is as open as in Part V.
(Later the same day, Part VIII: `FamilyBelowHagedorn` is very likely false as stated, since the excited weight at a
fixed physical period grows with the volume; the door survives with the logarithmic window `FamilyBelowHagedornLog`.)

## Part VII: quantum gravity's rungs, driven by the flow

Tom, the same day: "didn't I have quantum gravity defined" (he did, in `ErgoStiffness`: "the stiffness is the
erosphere and before it changes down a run e.g. the fundemental quantization of quantum gravity"; on `E₈` the
stiffness takes only the rung values `1/(1 + φ^{4k} par/perp)`, `ErgoStiffness.stiffE_iterate`: it holds, then drops a
whole rung); "that with ricci flow should show you something"; "Yes, build it"; and "yeah the flows just pushes
forward it creates the torus.. think of the higgs field being pushed throuhg the center and curling around the ends".

The reading: their running is continuous and only pushes forward, one doubling lowering the coupling by exactly
`slope · log 2 > 0` (`flow_doubling_step`, `flowStep_pos`); a quantised stiffness cannot move by less than a rung. So
it holds until the flow has pushed it off its rung, and then it drops a whole rung. Above a threshold there are
finitely many rungs, and the uniform drop P2 asks for comes from the quantisation, with no rate asked of the flow.
(One turn of the flow round the torus as one rung is my reading of Tom's torus, not a statement here.)

* `StiffOnRungsAt g L` (open: the cells' stiffness is quantised on the ladder `L`), `StiffFlowsAt g θ M` (open: within
  `M` doublings every cell above `θ` falls, by however little). **`flows_of_followsFlow`**: cells that follow their
  running at any rate `c > 0` push forward in one doubling.
* **`rung_step`** (on a strictly increasing unbounded ladder, a fall from the rung `k + 1` lands on the rung `k`),
  **`rung_descent`** (from the rung `k` to `θ` within the factor `2^{M k}`), **`iteratesFrom_of_rungs`**
  (`ReferenceStiffness.IteratesFrom` from any `h₀`): proved, no `sorry`.
* **`goldenLadder θ k = θ φ^{4k}`**, `goldenLadder_strictMono`, `goldenLadder_unbounded`, `goldenLadder_zero`, and
  **`e8_odds_golden`**: the odds of the `E₈` stiffness after `k` levels times `φ^{4k}` are the starting odds; read in
  the odds, the rungs of `E₈` are the golden ladder.
* `RungsConnected` (open: at every simple connected group and threshold, a ladder reaching below it, quantisation on
  it, and the forward flow); **`referenceIterationAt_of_rungs`**, **`jointExistenceWithGapConnected_of_rungs`**,
  **`jointExistenceWithGap_of_rungs`**: P2 replaced by the rungs, with P1, P3 and P4 as they stand.

What it trades. P2 asked a uniform drop at every doubling for every bound above `θ`; this asks no rate, only that the
stiffness never fall short of a rung once it falls (quantisation) and that it fall (the flow). The quantisation of
their cells' stiffness is the open content: the `E₈` ladder is a theorem about icosians, and that their cells sit on
a ladder, golden or other, is not proved. The ladder is in the units of `StiffAt` (the infinitesimal `cellStiff`);
the `E₈` identity is in the odds of the pair stiffness, and joining the two units is part of the open input.
(Part VIII: one ladder for every coupling needs the stiffness to jump in the coupling, `not_onRungs_of_continuous`;
with the ladder allowed to depend on the coupling, the uniformity of the number of rungs is P2 again.)
## Part VIII: what the attempts found

Tom, the same day, after the count that every form ends at the same core: "try a bunch of shit".

* **The rungs of Part VII need the stiffness to jump.** **`not_onRungs_of_continuous`** (proved): if at some side the
  least bound of the cells' stiffness is continuous in the coupling on an interval and passes from at most the lowest
  rung to above the next, `StiffOnRungsAt` fails there (the intermediate value theorem). The least bound is a Gibbs
  average, continuous in `β` (physics, not proved here), and it grows with the coupling, so one ladder for all
  couplings is very likely false. What rescues it: a ladder that depends on the coupling, with the number of rungs
  above the threshold bounded uniformly in it; that uniformity is P2's content.
* **The fixed window of Part VI is too small.** At a fixed physical period the excited weight of a torus grows with
  its spatial volume (the free energy is extensive), so `FamilyBelowHagedorn`, which asks the count bounded at a
  fixed physical length together with tori that grow, is very likely false (physics, not proved here). The rescue is
  the window `log(volume)/m` that a gas of excitations needs: **`FamilyBelowHagedornLog`** (the count at a period of
  physical length `L₀ + c log(physical side)`), **`belowHagedornLog_of_belowHagedorn`** (it asks less),
  **`tendsto_sub_log`**, **`familyPeriodDefect_of_thermoLog`** and door **`jointExistenceWithGap_of_lightThermoLog`**
  (proved): the period of the torus, linear in its side, still beats the logarithm.

## Part IX: the Ricci-scaling door at the bottom rung (2026-11-22)

Tom: "Mass from defect and distortion (WidenRicci, FlowedPrimes)… The door widen_of_ricciScaling says: positive
approximants whose defect shrinks by e^(−δ) at each flow step force positivity at the end. That's the shape of our P2
(one doubling lowers the stiffness by δ while it's above θ) and of the doubling defect D(n)." Read against the pair, it
is the shape of the soft regime, not of P2: while a cell is stiff one doubling drops it by a bounded amount
(`pair_drop_le`, at most `2 log 2`; the running's step, `flow_doubling_step`), so a fixed factor `e^{−δ}` per doubling
cannot hold there; below a threshold the pair squares (`pair_double_le_sq`, `h ↦ ≤ h²/4`), faster than any fixed
factor. rh-lean's door (ported in `RicciScaling`: `nonneg_of_ricciScaling`, `flowFamily`, `flowFamily_pos_iff`) sits
between the two, and asks less at the bottom than the core pair.

* **`StiffContractsBelowAt g θ δ`**: below `θ`, one doubling multiplies a cell's stiffness by at most `e^{−δ}`.
  **`stiff_flow_below`** (proved): along the doublings the bounds are rh-lean's flow to the target `0`,
  `RicciScaling.flowFamily 0 θ δ k = e^{−kδ} θ`.
* **`contractsBelow_of_corePair`** (proved): the core pair below `θ < 4` (`StiffCorePairAt`) gives the contraction with
  `e^{−δ} = θ/4`.
* **`iteratesFrom_of_flowDoor`** (proved): P2 at one threshold `θ₁` and the contraction below `θ₁` bring a cell of any
  stiffness to any `θ > 0` within a fixed factor of the side. P2 is asked at one threshold, not at every one.
* **`FlowDoorConnected`** (open): at every simple connected group, P2 at one threshold and the contraction below it.
  **`flowDoorAt_of_flowCore`** (proved: the flow above `θ` and the core pair below give it, so it asks no more than
  `flow_then_core`'s two inputs); **`referenceIterationAt_of_flowDoor`**, door
  **`jointExistenceWithGapConnected_of_flowDoor`**, **`jointExistenceWithGap_of_flowDoor`** (proved, with P1, P3 and
  P4 as they stand, so from the `sorry`s).

Not proved: `FlowDoorConnected`, P1, P3, P4. The mass of a dilation (`RicciScaling.poleOp_dilate`: on `h(·/λ)`,
`−d²/dw² + ¼ = λ⁻²(−d²/du² + ¼) + (1 − λ⁻²)/4`) is ported and not read on their kernel; nothing here says what a
doubling of the lattice does to the generator of their transfer.
-/

set_option autoImplicit false

namespace YangMills

namespace ProofPath

open Filter StiffnessDoor StiffnessIteration ReferenceStiffness ConnectedStart StiffnessConnected StiffnessPair

noncomputable section

/-! ## Proved: the pair as the model of one doubling -/

/-- The drop of the stiffness of a pair in one doubling of the period, at the threshold `θ`. -/
def drop (θ : ℝ) : ℝ := 2 * Real.log (2 / (1 + Real.exp (-θ)))

lemma drop_pos {θ : ℝ} (hθ : 0 < θ) : 0 < drop θ := by
  unfold drop
  have hE : Real.exp (-θ) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hE0 := Real.exp_pos (-θ)
  have h1 : 1 < 2 / (1 + Real.exp (-θ)) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have h2 := Real.log_pos h1
  linarith

/-- **A pair obeys the one-doubling law, exactly**: while its stiffness is at least `θ`, one doubling of the period
lowers it by at least `drop θ`. -/
theorem pair_one_doubling {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : y < x) {θ : ℝ}
    (hθ : θ ≤ doorStiff x y) : doorStiff (x ^ 2) (y ^ 2) ≤ doorStiff x y - drop θ := by
  rw [doorStiff_double hx hy hxy, two_log_cosh_eq]
  unfold drop
  have hmono : Real.log (2 / (1 + Real.exp (-θ)))
      ≤ Real.log (2 / (1 + Real.exp (-(doorStiff x y)))) := by
    apply Real.log_le_log (by positivity)
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have h := Real.exp_le_exp.mpr (neg_le_neg hθ)
    linarith
  linarith

/-! ## Proved: how the pair's law outpaces a linear flow (Tom: "do we use ricci flow here on the gap and how it
outpaces it as well") -/

/-- **While stiff, one doubling of a pair drops it by at most `2 log 2`**: `h − 2 log cosh(h/2) ≤ 2 log 2`. A drop of
bounded size per doubling, the shape of a linear flow in the logarithm of the scale. -/
theorem pair_drop_le (h : ℝ) : h - 2 * Real.log (Real.cosh (h / 2)) ≤ 2 * Real.log 2 := by
  have hc : Real.exp (h / 2) / 2 ≤ Real.cosh (h / 2) := by
    rw [Real.cosh_eq]
    have := Real.exp_pos (-(h / 2))
    linarith
  have hpos : 0 < Real.exp (h / 2) / 2 := by positivity
  have hl := Real.log_le_log hpos hc
  rw [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp] at hl
  linarith

/-- **Near disorder one doubling of a pair squares it**: `2 log cosh(h/2) ≤ h²/4`. -/
theorem pair_double_le_sq (h : ℝ) : 2 * Real.log (Real.cosh (h / 2)) ≤ h ^ 2 / 4 := by
  have hc := Real.cosh_le_exp_half_sq (h / 2)
  have hl := Real.log_le_log (Real.cosh_pos _) hc
  rw [Real.log_exp] at hl
  nlinarith

/-- **The collapse is doubly exponential**: a nonnegative sequence with `h (j+1) ≤ h j ²/4` has
`h j ≤ 4 (h 0/4)^(2^j)`, so once below `4` it falls faster than any linear drop. -/
theorem pair_collapse {h : ℕ → ℝ} (h0 : ∀ j, 0 ≤ h j) (hstep : ∀ j, h (j + 1) ≤ h j ^ 2 / 4) (j : ℕ) :
    h j ≤ 4 * (h 0 / 4) ^ (2 ^ j) := by
  induction j with
  | zero =>
    simp only [pow_zero, pow_one]
    linarith
  | succ j ih =>
    have hb : 0 ≤ 4 * (h 0 / 4) ^ (2 ^ j) := le_trans (h0 j) ih
    have hsq : h j ^ 2 ≤ (4 * (h 0 / 4) ^ (2 ^ j)) ^ 2 := pow_le_pow_left₀ (h0 j) ih 2
    calc h (j + 1) ≤ h j ^ 2 / 4 := hstep j
      _ ≤ (4 * (h 0 / 4) ^ (2 ^ j)) ^ 2 / 4 := by linarith
      _ = 4 * (h 0 / 4) ^ (2 ^ (j + 1)) := by rw [pow_succ 2 j, pow_mul]; ring

/-- **For a pair under doublings of the period**: from stiffness `h₀ = doorStiff x y`, after `j` doublings the stiffness
is at most `4 (h₀/4)^(2^j)`. -/
theorem pair_iterate_collapse {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : y < x) (j : ℕ) :
    doorStiff (x ^ (2 ^ j)) (y ^ (2 ^ j)) ≤ 4 * (doorStiff x y / 4) ^ (2 ^ j) := by
  have hpos : ∀ j : ℕ, 0 < x ^ (2 ^ j) ∧ 0 < y ^ (2 ^ j) ∧ y ^ (2 ^ j) < x ^ (2 ^ j) := fun j =>
    ⟨pow_pos hx _, pow_pos hy _, pow_lt_pow_left₀ hxy hy.le (by positivity)⟩
  have hstep : ∀ i : ℕ, doorStiff (x ^ (2 ^ (i + 1))) (y ^ (2 ^ (i + 1)))
      ≤ doorStiff (x ^ (2 ^ i)) (y ^ (2 ^ i)) ^ 2 / 4 := fun i => by
    obtain ⟨h1, h2, h3⟩ := hpos i
    have e : ∀ z : ℝ, z ^ (2 ^ (i + 1)) = (z ^ (2 ^ i)) ^ 2 := fun z => by rw [pow_succ, pow_mul]
    rw [e x, e y, doorStiff_double h1 h2 h3]
    exact pair_double_le_sq _
  have hc := pair_collapse (h := fun i => doorStiff (x ^ (2 ^ i)) (y ^ (2 ^ i)))
    (fun i => (doorStiff_pos (hpos i).1 (hpos i).2.1 (hpos i).2.2).le) hstep j
  simpa only [pow_zero, pow_one] using hc

/-! ## Proved: the time half of the contraction on their kernel (Tom: "okay can we solve contraction") -/

/-- **The stiffness of a ladder value**: `log(s/(s − 4))`. For a pair at the period `N`, `s = 4cosh²τ` and this is the
pair's stiffness `−2 log tanh τ` (`StiffnessPair.doorStiff` of the pair `(x^N, y^N)`). -/
def ladderStiff (s : ℝ) : ℝ := Real.log (s / (s - 4))

lemma ladderStiff_nonneg {s : ℝ} (hs : 4 < s) : 0 ≤ ladderStiff s := by
  unfold ladderStiff
  apply Real.log_nonneg
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- **The pair's doubling law is the tick in the stiffness variable**: `2 log cosh(ladderStiff s / 2) =
ladderStiff ((s − 2)²)` for `s > 4`. -/
theorem pair_law_ladderStiff {s : ℝ} (hs : 4 < s) :
    2 * Real.log (Real.cosh (ladderStiff s / 2)) = ladderStiff ((s - 2) ^ 2) := by
  have h4 : 0 < s - 4 := by linarith
  have hs0 : 0 < s := by linarith
  have hq : 0 < s / (s - 4) := div_pos hs0 h4
  have hc : Real.cosh (ladderStiff s / 2) ^ 2 = (s - 2) ^ 2 / (s * (s - 4)) := by
    have e2 : Real.cosh (ladderStiff s / 2) ^ 2 = (Real.cosh (ladderStiff s) + 1) / 2 := by
      have := Real.cosh_two_mul (ladderStiff s / 2)
      rw [show 2 * (ladderStiff s / 2) = ladderStiff s by ring, Real.cosh_sq'] at this
      linarith [Real.cosh_sq (ladderStiff s / 2)]
    rw [e2, Real.cosh_eq, Real.exp_neg]
    unfold ladderStiff
    rw [Real.exp_log hq]
    field_simp
    ring
  have hcpos := Real.cosh_pos (ladderStiff s / 2)
  have hlog : 2 * Real.log (Real.cosh (ladderStiff s / 2)) = Real.log (Real.cosh (ladderStiff s / 2) ^ 2) := by
    rw [Real.log_pow]
    push_cast
    ring
  rw [hlog, hc]
  unfold ladderStiff
  congr 1
  rw [show (s - 2) ^ 2 - 4 = s * (s - 4) by ring]

/-- `ladderStiff` falls as the ladder value rises past the cusp. -/
lemma ladderStiff_anti {a b : ℝ} (ha : 4 < a) (hab : a ≤ b) : ladderStiff b ≤ ladderStiff a := by
  unfold ladderStiff
  have h1 : 0 < b - 4 := by linarith
  have h2 : 0 < a - 4 := by linarith
  apply Real.log_le_log (div_pos (by linarith) h1)
  rw [div_le_div_iff₀ h1 h2]
  nlinarith

open BlockAndCurve in
/-- **The time half of the contraction, one doubling, on their kernel**: at every coupling `β ≥ 0` and on every
spatial torus, if the time ladder of the Wilson partition functions is past the cusp at the period `N`, then it is
past the cusp at `2N` and its stiffness obeys the pair's doubling law as an inequality,
`ladderStiff (s(2N)) ≤ 2 log cosh (ladderStiff (s(N))/2)` (from `BlockAndCurve.wilson_tick`). -/
theorem wilson_stiff_double {G : YM.Gauge} {n : YM.Lattice.Side} {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N)
    (hO : 0 < wilsonOdd G n β (2 * N)) (h4 : 4 < wilsonLadder G n β N) :
    4 < wilsonLadder G n β (2 * N) ∧
      ladderStiff (wilsonLadder G n β (2 * N))
        ≤ 2 * Real.log (Real.cosh (ladderStiff (wilsonLadder G n β N) / 2)) := by
  have ht := wilson_tick (G := G) (n := n) hβ hN hO
  have hsq : 4 < (wilsonLadder G n β N - 2) ^ 2 := by nlinarith
  refine ⟨lt_of_lt_of_le hsq ht, ?_⟩
  rw [pair_law_ladderStiff h4]
  exact ladderStiff_anti hsq ht

open BlockAndCurve in
/-- **The time half of the contraction, iterated, on their kernel**: once the time ladder is past the cusp at a period
`N₀`, along the periods `2^j N₀` it stays past the cusp and its stiffness falls doubly exponentially,
`ladderStiff (s(2^j N₀)) ≤ 4 (ladderStiff (s(N₀))/4)^(2^j)`, at every coupling and on every spatial torus (given the
odd traces there positive). -/
theorem wilson_stiff_collapse {G : YM.Gauge} {n : YM.Lattice.Side} {β : ℝ} (hβ : 0 ≤ β) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hO : ∀ j : ℕ, 0 < wilsonOdd G n β (2 * (2 ^ j * N₀))) (h4 : 4 < wilsonLadder G n β N₀) (j : ℕ) :
    ladderStiff (wilsonLadder G n β (2 ^ j * N₀))
      ≤ 4 * (ladderStiff (wilsonLadder G n β N₀) / 4) ^ (2 ^ j) := by
  have hpast : ∀ j : ℕ, 4 < wilsonLadder G n β (2 ^ j * N₀) := by
    intro j
    induction j with
    | zero => simpa using h4
    | succ j ih =>
      have e : 2 ^ (j + 1) * N₀ = 2 * (2 ^ j * N₀) := by ring
      rw [e]
      exact (wilson_stiff_double hβ (by positivity) (hO j) ih).1
  have hstep : ∀ i : ℕ, ladderStiff (wilsonLadder G n β (2 ^ (i + 1) * N₀))
      ≤ ladderStiff (wilsonLadder G n β (2 ^ i * N₀)) ^ 2 / 4 := by
    intro i
    have e : 2 ^ (i + 1) * N₀ = 2 * (2 ^ i * N₀) := by ring
    rw [e]
    exact (wilson_stiff_double hβ (by positivity) (hO i) (hpast i)).2.trans (pair_double_le_sq _)
  have hc := pair_collapse (h := fun i => ladderStiff (wilsonLadder G n β (2 ^ i * N₀)))
    (fun i => ladderStiff_nonneg (hpast i)) hstep j
  simpa only [pow_zero, one_mul] using hc

/-! ## Proved: the start at `d = 1`, and the hole compressed to a dot (Tom: "its 1 the kerr hole", "its a dot",
"dot and line it has nothing to compare to itself the singularity") -/

/-- **The start at `d = 1` is automatic**: a Kerr hole, two distinct horizons `y < x`, is past the cusp, and the
stiffness of its ladder value is its pair stiffness. The over-spun side of the cusp needs many levels; a hole has
two. -/
theorem kerr_hole_start {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : y < x) :
    4 < KerrOrbits.ladder x y ∧ ladderStiff (KerrOrbits.ladder x y) = doorStiff x y := by
  refine ⟨LadderBridge.four_lt_ladder hx hy hxy.ne', ?_⟩
  have h4 := LadderBridge.ladder_sub_four hx hy
  have hs' : KerrOrbits.ladder x y = 4 + (x - y) ^ 2 / (x * y) := by linarith
  have hd : x - y ≠ 0 := by linarith
  have hs : KerrOrbits.ladder x y / (KerrOrbits.ladder x y - 4) = (((x - y) / (x + y)) ^ 2)⁻¹ := by
    rw [hs']
    have hxy0 : x * y ≠ 0 := (mul_pos hx hy).ne'
    have hp : x + y ≠ 0 := by linarith
    field_simp
    ring
  unfold ladderStiff doorStiff SurfaceGravity.velocity
  rw [hs, Real.log_inv, Real.log_pow]
  push_cast
  ring

/-- **A dot has nothing to compare itself to**: one level, the inner horizon gone, and its stiffness is zero. -/
theorem dot_stiff {x : ℝ} (hx : 0 < x) : doorStiff x 0 = 0 := by
  unfold doorStiff SurfaceGravity.velocity
  simp [hx.ne']

/-- **The hole compresses to a dot**: under doublings of the period the stiffness of a Kerr hole tends to zero, the
dot's: the inner level vanishes against the outer one. -/
theorem kerr_hole_to_dot {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : y < x) :
    Filter.Tendsto (fun j : ℕ => doorStiff (x ^ (2 ^ j)) (y ^ (2 ^ j))) Filter.atTop (nhds 0) := by
  have hr0 : 0 < y / x := div_pos hy hx
  have hr1 : y / x < 1 := (div_lt_one hx).mpr hxy
  have hpow : Filter.Tendsto (fun j : ℕ => (y / x) ^ (2 ^ j)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2))
  have hv : ∀ j : ℕ, SurfaceGravity.velocity (x ^ (2 ^ j)) (y ^ (2 ^ j))
      = (1 - (y / x) ^ (2 ^ j)) / (1 + (y / x) ^ (2 ^ j)) := by
    intro j
    unfold SurfaceGravity.velocity
    rw [div_pow]
    have hxn : x ^ (2 ^ j) ≠ 0 := pow_ne_zero _ hx.ne'
    have hpos : 0 < x ^ (2 ^ j) + y ^ (2 ^ j) := by positivity
    field_simp
  have hlim : Filter.Tendsto (fun j : ℕ => (1 - (y / x) ^ (2 ^ j)) / (1 + (y / x) ^ (2 ^ j)))
      Filter.atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ)).sub hpow).div (tendsto_const_nhds (x := (1 : ℝ)).add hpow)
      (by norm_num)
    rw [show ((1 : ℝ) - 0) / (1 + 0) = 1 by norm_num] at h
    exact h
  have hlog := ((Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hlim).const_mul (-2)
  rw [Real.log_one, mul_zero] at hlog
  refine hlog.congr (fun j => ?_)
  unfold doorStiff
  rw [hv j]
  simp only [Function.comp]
  ring

/-! ## Proved: one doubling, repeated, is the iteration -/

/-- **The one-doubling law for the cells of a gauge group**: at every coupling and every side `R ≥ 2`, cells of
stiffness `h ≥ θ` have, at twice the side, stiffness at most `max θ (h − δ)`. -/
def OneDoublingAt (g : GaugeGroup) (θ δ : ℝ) : Prop :=
  ∀ β : ℝ, 0 ≤ β → ∀ R : ℕ, 2 ≤ R → ∀ h : ℝ, θ ≤ h → StiffAt g β R h → StiffAt g β (2 * R) (max θ (h - δ))

lemma stiffAt_mono {g : GaugeGroup} {β : ℝ} {m : ℕ} {h h' : ℝ} (hs : StiffAt g β m h) (hle : h ≤ h') :
    StiffAt g β m h' :=
  fun l x₀ V C hC hC1 A hA => (hs l x₀ V C hC hC1 A hA).trans hle

/-- **One doubling, repeated, gives the iteration from any `h₀`**, within the factor `2^⌈(h₀ − θ)/δ⌉` of the side.
No rate is asked of `δ`. -/
theorem iteratesFrom_of_oneDoubling {g : GaugeGroup} {θ δ : ℝ} (hδ : 0 < δ) (hone : OneDoublingAt g θ δ)
    (h₀ : ℝ) : ∃ M : ℝ, 0 < M ∧ IteratesFrom g h₀ θ M := by
  refine ⟨(2 : ℝ) ^ ⌈(h₀ - θ) / δ⌉₊, by positivity, ?_⟩
  intro β hβ R hR hst
  have key : ∀ j : ℕ, StiffAt g β (2 ^ j * R) (max θ (h₀ - j * δ)) := by
    intro j
    induction j with
    | zero =>
      simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, sub_zero]
      exact stiffAt_mono hst (le_max_right _ _)
    | succ j ih =>
      have h2 : 2 ≤ 2 ^ j * R := le_trans hR (Nat.le_mul_of_pos_left R (pow_pos (by norm_num) j))
      have hstep := hone β hβ (2 ^ j * R) h2 (max θ (h₀ - j * δ)) (le_max_left _ _) ih
      have e : 2 ^ (j + 1) * R = 2 * (2 ^ j * R) := by ring
      rw [e]
      refine stiffAt_mono hstep (max_le (le_max_left _ _) ?_)
      push_cast
      rcases le_total θ (h₀ - j * δ) with hc | hc
      · rw [max_eq_right hc]
        exact le_trans (by linarith) (le_max_right _ _)
      · rw [max_eq_left hc]
        exact le_trans (by linarith) (le_max_left _ _)
  refine ⟨2 ^ ⌈(h₀ - θ) / δ⌉₊ * R, Nat.le_mul_of_pos_left R (pow_pos (by norm_num) _), le_of_eq (by simp), ?_⟩
  refine stiffAt_mono (key _) (max_le le_rfl ?_)
  have hceil := Nat.le_ceil ((h₀ - θ) / δ)
  have h1 : (h₀ - θ) / δ * δ ≤ (⌈(h₀ - θ) / δ⌉₊ : ℝ) * δ := mul_le_mul_of_nonneg_right hceil hδ.le
  rw [div_mul_cancel₀ _ hδ.ne'] at h1
  linarith

/-! ## P1, P2, P3: the open steps at a simple connected group -/

/-- **P1 (open: their renormalisation group on pinned, twisted cells).** Along every family of a simple connected group, eventually, cells of
some side `R₀ ≥ 2` and physical size `a · R₀ ≤ L₀` have stiffness at most `h₀`, with `h₀`, `L₀` fixed for the family:
their running, read on our cells (`ReferenceStiffness.ReferenceCellStiffnessAt`). -/
theorem referenceCells_connected (g : GaugeGroup) (hg : g.IsSimple) (hc : ConnectedGroup g) :
    ReferenceCellStiffnessAt g := by
  sorry

/-- **P2 (open: the core).** For every threshold `θ > 0` there is a drop `δ > 0` with the one-doubling law: at every
coupling, one doubling of the side of a cell lowers its stiffness by `δ` while it is above `θ`. The passage from weak
to strong coupling, one doubling at a time. For a pair in the period it is `pair_one_doubling`. -/
theorem oneDoubling_connected (g : GaugeGroup) (hg : g.IsSimple) (hc : ConnectedGroup g) (θ : ℝ) (hθ : 0 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ OneDoublingAt g θ δ := by
  sorry

/-- **P3 (open: from small stiffness to the doubling defect).** There are a threshold `θ > 0`, a factor `Y > 0` and
a constant `K` such that at every coupling, cells of side `m` with stiffness `θ` give, on every torus of side
`n ≥ Y m`, a doubling defect at most `K e^{−n/(Y m)}` (`StiffnessIteration.StiffDecorrelationAt`). -/
theorem decorrelation_connected (g : GaugeGroup) (hg : g.IsSimple) (hc : ConnectedGroup g) :
    ∃ θ Y K : ℝ, 0 < θ ∧ 0 < Y ∧ StiffDecorrelationAt g (fun _ => θ) (fun _ => Y) K := by
  sorry

/-! ## The assembly at connected groups (no further `sorry`) -/

/-- The iteration started at the reference scale, at a simple connected group, from P1, P2, P3. -/
theorem referenceIterationAt_connected (g : GaugeGroup) (hg : g.IsSimple) (hc : ConnectedGroup g) :
    ReferenceIterationAt g := by
  obtain ⟨θ, Y, K, hθ, hY, hD⟩ := decorrelation_connected g hg hc
  obtain ⟨δ, hδ, hone⟩ := oneDoubling_connected g hg hc θ hθ
  exact ⟨θ, Y, K, hY, hD, fun h₀ => iteratesFrom_of_oneDoubling hδ hone h₀, referenceCells_connected g hg hc⟩

/-- Line A's start at a simple connected group. -/
theorem startAt_connected (g : GaugeGroup) (hg : g.IsSimple) (hc : ConnectedGroup g) : StartAt g :=
  startAt_of_familyScaleAt g (familyScaleAt_of_reference (referenceIterationAt_connected g hg hc))

/-- **The terminal at every simple connected group**, from P1, P2, P3. -/
theorem jointExistenceWithGapConnected_of_path : JointExistenceWithGapConnected :=
  fun g hg hc => jointExistenceWithGapAt_of_startAt g hg (startAt_connected g hg hc)

/-- **S5 from P1–P3.** The start at every simple connected group gives the rate
(`PeriodRateConnected.periodRateConnected_of_start`) and the rate gives S5
(`DoorWiring.periodDefectConnected_of_periodRate`). -/
theorem periodDefectConnected_of_path : DoorWiring.FamilyPeriodDefectConnected :=
  DoorWiring.periodDefectConnected_of_periodRate
    (PeriodRateConnected.periodRateConnected_of_start fun g hg hc => startAt_connected g hg hc)

/-- **The gap of the spectra from P1–P3**, the same way (`DoorWiring.sliceGapConnected_of_periodRate`). -/
theorem sliceGapConnected_of_path : DoorWiring.FamilySliceGapConnected :=
  DoorWiring.sliceGapConnected_of_periodRate
    (PeriodRateConnected.periodRateConnected_of_start fun g hg hc => startAt_connected g hg hc)

/-- **S6 from the period rate**, at every family of penalty one: `CubeSkeleton.a1gRungAt_of_periodRate` (the rate
controls every sector, the A₁g rung only the cube-fixed one), assembled at the connected groups. -/
theorem a1gRungConnected_of_periodRate (h : PeriodRateConnected.FamilyPeriodRateConnected) :
    CubeSkeleton.A1gRungConnected :=
  fun g hg hc C hm hpen o S F => CubeSkeleton.a1gRungAt_of_periodRate C hm o (h g hg hc C hm hpen o S F)

/-- **S6 from P1–P3.** With `periodDefectConnected_of_path`, both open steps of the cube route
(`CubeSkeleton.periodDefect_connected`, `CubeSkeleton.a1gRung_connected`) follow from line A's start: the cube route
is open only where the start is. -/
theorem a1gRungConnected_of_path : CubeSkeleton.A1gRungConnected :=
  a1gRungConnected_of_periodRate
    (PeriodRateConnected.periodRateConnected_of_start fun g hg hc => startAt_connected g hg hc)

/-! ## P4: the groups with several components, and the terminal -/

/-- **The sectors' time defects at one group**: a central `z` of order `q` and three directions of the time slice
such that, along every family their construction returns, the time defect of every joint flux sector of the brick
decays with the period (`QuarterTwist.SectorDefectGap`). Each sector is measured against its own top, so degenerate
vacua in different sectors cost nothing. -/
def SectorDefectsAt (g : GaugeGroup) : Prop :=
  ∃ (q : ℕ) (_ : NeZero q) (z : g.core.El) (_ : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (i j l : YM.Slice.Flat YM.timeAxis), ∀ C : YM.Family g.core, C.Makes →
      C.path.levels.clock.kernel.penalty = 1 → ∀ (o : YM.Extraction.Order) (S : YM.Table C.book),
        YM.Spec.Final C o S → QuarterTwist.SectorDefectGap q z hzq i j l C o

/-- **The door by sectors at one group**: the sectors' time defects give the terminal at that group, through the
gap by sectors on their kernel (`QuarterTwist.brickSectorGap_of_sectorDefect`, `SectorBrick`, `SectorSum`). -/
theorem jointExistenceWithGapAt_of_sectorDefects (g : GaugeGroup) (hg : g.IsSimple) (h : SectorDefectsAt g) :
    JointExistenceWithGapAt g := by
  obtain ⟨q, hq, z, hz, hzq, i, j, l, hC⟩ := h
  exact SectorSum.jointExistenceWithGapAt_of_sumGapAt g hg fun C hm hp o S F =>
    SectorBrick.sumGapFamily_of_brickSectorGap C o
      (QuarterTwist.brickSectorGap_of_sectorDefect hg C hm o S F q z hz hzq i j l (hC C hm hp o S F))

/-- **The component group is central**: a central `z` of finite order `q` such that every element of the group is a
power of `z` times an element of the identity component. (A reading, not proved here: `SO(3) × ℤ/2`,
`TwoComponent.gauge₂`, is such a group with `z = diag(1₃, −1₄)`; `SO(3) × S₃`, with `S₃` by permutation matrices in a
second block, is not, since its centre is trivial.) -/
def CentralComponents (g : GaugeGroup) : Prop :=
  ∃ (q : ℕ) (z : g.core.El), (∀ h, z * h = h * z) ∧ z ^ q = 1 ∧
    ∀ u : g.core.El, ∃ k : ℕ, z ^ k * u ∈ connectedComponent (1 : g.core.El)

/-- **P4a (open: the components, when the component group is central, cut to their sectors).** At a simple group
whose image is not connected and whose components are the powers of a central element, the sectors' time defects. Line A's start is false there as stated (`TwoComponent.not_ownStart`): the degenerate vacua,
one in each sector of the component group, keep the one-top defect above a constant. This asks less: every sector
about its own top (`SectorBridge`, "the reading corrected"), the form that is not refuted at `SO(3) × ℤ/2`, where
the terminal is reached from the identity component and the proved `ℤ/2` sectors
(`CycleDoor.jointExistenceWithGapAt₂_of_SO`). At a connected group line A's start gives the same form with `q = 1`
(`SectorStart.sectorDefectGap_of_startAt`). **Read again 2026-11-22 (reading, not Lean):** the sectors here come from a
central `z`; at a group with trivial centre (`SO(3) × S₃` is simple in the sense of `GaugeGroup.IsSimple`) every
sector `e ≠ 0` is the zero kernel, `SectorDefectGap` then forces `q = 1`, and the statement asks the whole own-period
defect to decay, which the deconfined `S₃` part should prevent. **Restated 2026-11-23** (Tom: "Yes, restate P4"):
this `sorry` is now asked only where the component group is central (`CentralComponents`), where the centre's flux
sectors are the component group's; the other groups are P4b. -/
theorem componentsSectorDefects (g : GaugeGroup) (hg : g.IsSimple) (hnc : ¬ ConnectedGroup g)
    (hcc : CentralComponents g) : SectorDefectsAt g := by
  sorry

/-- **P4b (open: the terminal itself, when the component group is not central).** At such a group the centre's
sectors do not see the components, so no form of `SectorDefectsAt` is the right input, and no door from a sector
statement exists yet. The `sorry` is the terminal at that group, which is what it should be until that door is built.

Why P4 as written fails there (a reading; the count is exact, the large-`β` statement is not proved). In the
zero-temperature limit a finite gauge group `Γ` on a torus sits on its flat connections. Their number on a box with
`V` sites and `E` links is `|Γ|^{V−1}·|Hom(ℤ⁴, Γ)|`, so the time defect at the torus's own period is
`log(|Hom(ℤ⁴, Γ)|/|Γ|)`: `log 8` for `ℤ/2` (as in `PeriodRateRefuted`), `log 21` for `S₃` (126 commuting
quadruples, counted by machine). With the block-diagonal embedding the partition function factors
(`TwoComponent.partition_eq₂` is the `ℤ/2` case), so the time defect of `SO(3) × S₃` is at least that of its `S₃`
block. The one-top defect then stays near `log 21` and cannot decay.

What would replace the `sorry`:
* the factorization for every block-diagonal direct product (the general form of `TwoComponent.partition_eq₂`):
  **done 2026-11-23**, `BlockProduct.boxZ_prod`, `timeDefect_prod` (the time defects add, at couplings `w₁β`, `w₂β`);
* the sectors of the component group in place of the centre's, a door by those sectors (the counterpart of
  `SectorBrick`, `SectorSum`), and, for its input, a Peierls bound for the finite factor at weak coupling;
* for a component group acting by outer automorphisms (`PU(3) ⋊ ℤ/2`), the connected statement with twisted
  boundary conditions. -/
theorem componentsNonCentral (g : GaugeGroup) (hg : g.IsSimple) (hnc : ¬ ConnectedGroup g)
    (hcc : ¬ CentralComponents g) : JointExistenceWithGapAt g := by
  sorry

/-- **P4a as one closed statement** (open): the sectors' time defects at every simple group whose image is not
connected and whose component group is central. Its only proof here is the `sorry` of `componentsSectorDefects`. -/
def ComponentsCentralInput : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ¬ ConnectedGroup g → CentralComponents g → SectorDefectsAt g

/-- **P4b as one closed statement** (open): the terminal at every simple group whose image is not connected and
whose component group is not central. Its only proof here is the `sorry` of `componentsNonCentral`. -/
def ComponentsNonCentralInput : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ¬ ConnectedGroup g → ¬ CentralComponents g → JointExistenceWithGapAt g

/-- **P4 from P4a and P4b** (no `sorry`): `DoorWiring.ComponentsTerminal`, which with the connected terminal is the
terminal (`DoorWiring.jointExistenceWithGap_iff_connected`). -/
theorem componentsTerminal_of_inputs (ha : ComponentsCentralInput) (hb : ComponentsNonCentralInput) :
    DoorWiring.ComponentsTerminal := by
  intro g hg hnc
  by_cases hcc : CentralComponents g
  · exact jointExistenceWithGapAt_of_sectorDefects g hg (ha g hg hnc hcc)
  · exact hb g hg hnc hcc

/-- **The terminal at a group with several components**: from its sectors' time defects when the component group is
central (P4a), and P4b otherwise. -/
theorem components (g : GaugeGroup) (hg : g.IsSimple) (hnc : ¬ ConnectedGroup g) :
    JointExistenceWithGapAt g :=
  componentsTerminal_of_inputs (fun g hg hnc hcc => componentsSectorDefects g hg hnc hcc)
    (fun g hg hnc hcc => componentsNonCentral g hg hnc hcc) g hg hnc

/-- **The terminal**, from P1, P2, P3, P4. -/
theorem jointExistenceWithGap_of_path : JointExistenceWithGap :=
  jointExistenceWithGap_iff.mpr fun g hg => by
    by_cases hc : ConnectedGroup g
    · exact jointExistenceWithGapConnected_of_path g hg hc
    · exact components g hg hc

/-! ## P2 as the Ricci flow's step (Tom: "Yes, join them") -/

section flowstep

open RicciFlow

/-- **The Ricci flow's step for one doubling of the scale**: wherever on the flow, one doubling lowers their
running coupling by `slope · log 2`. -/
theorem flow_doubling_step {G : YM.Gauge} (S : YM.RG.Calendar G) (σ : ℝ) :
    flow S.bar (ricci G) (flowTime σ) - flow S.bar (ricci G) (flowTime (σ + Real.log 2))
      = G.slopeConstant * Real.log 2 := by
  rw [flow_flowTime, flow_flowTime]
  ring

/-- **The cells follow the flow (an open form of P2)**: at every coupling and every side `R ≥ 2`, cells of stiffness
`h ≥ θ` have, at twice the side, stiffness at most `h − c · slope · log 2`: one doubling of a cell lowers its
stiffness by `c` times the Ricci flow's step of their own running. At the classical level the stiffness is the
coupling (`StiffnessIteration.stiffAt_initial`: `StiffAt g β m β`), which is `c = 1`. -/
def StiffFollowsFlowAt (g : GaugeGroup) (c θ : ℝ) : Prop :=
  ∀ β : ℝ, 0 ≤ β → ∀ R : ℕ, 2 ≤ R → ∀ h : ℝ, θ ≤ h → StiffAt g β R h →
    StiffAt g β (2 * R) (h - c * (g.core.slopeConstant * Real.log 2))

/-- Following the flow is the one-doubling law with the flow's step as the drop. -/
theorem oneDoubling_of_followsFlow {g : GaugeGroup} {c θ : ℝ} (h : StiffFollowsFlowAt g c θ) :
    OneDoublingAt g θ (c * (g.core.slopeConstant * Real.log 2)) :=
  fun β hβ R hR k hk hs => stiffAt_mono (h β hβ R hR k hk hs) (le_max_right _ _)

/-- The flow's step is positive at a simple group. -/
theorem flowStep_pos {g : GaugeGroup} (hg : g.IsSimple) {c : ℝ} (hc : 0 < c) :
    0 < c * (g.core.slopeConstant * Real.log 2) :=
  mul_pos hc (mul_pos (slope_pos (GaugeGroup.coreSimple hg)) (Real.log_pos one_lt_two))

/-- **P2 from the flow (open)**: at every simple connected group and every threshold `θ > 0`, the cells follow the
flow at some rate `c > 0` while their stiffness is above `θ`. -/
def FollowsFlowConnected : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g → ∀ θ : ℝ, 0 < θ →
    ∃ c : ℝ, 0 < c ∧ StiffFollowsFlowAt g c θ

/-- **The flow gives P2.** -/
theorem oneDoubling_of_flow (hF : FollowsFlowConnected) (g : GaugeGroup) (hg : g.IsSimple)
    (hc : ConnectedGroup g) (θ : ℝ) (hθ : 0 < θ) : ∃ δ : ℝ, 0 < δ ∧ OneDoublingAt g θ δ := by
  obtain ⟨c, hc0, hf⟩ := hF g hg hc θ hθ
  exact ⟨_, flowStep_pos hg hc0, oneDoubling_of_followsFlow hf⟩

/-- The iteration from the reference scale with P2 taken from the flow (P1 and P3 as in Part I). -/
theorem referenceIterationAt_of_flow (hF : FollowsFlowConnected) (g : GaugeGroup) (hg : g.IsSimple)
    (hc : ConnectedGroup g) : ReferenceIterationAt g := by
  obtain ⟨θ, Y, K, hθ, hY, hD⟩ := decorrelation_connected g hg hc
  obtain ⟨δ, hδ, hone⟩ := oneDoubling_of_flow hF g hg hc θ hθ
  exact ⟨θ, Y, K, hY, hD, fun h₀ => iteratesFrom_of_oneDoubling hδ hone h₀, referenceCells_connected g hg hc⟩

/-- **The terminal at every simple connected group with P2 from the flow**: P1, the cells following the flow, P3. -/
theorem jointExistenceWithGapConnected_of_flow (hF : FollowsFlowConnected) : JointExistenceWithGapConnected :=
  fun g hg hc => jointExistenceWithGapAt_of_startAt g hg
    (startAt_of_familyScaleAt g (familyScaleAt_of_reference (referenceIterationAt_of_flow hF g hg hc)))

/-- **The core of a cell, the bottom rung `d = 1` (open)**: below the threshold `θ`, one doubling of a cell acts on its
stiffness at least as the doubling of its core pair, `h ↦ 2 log cosh(h/2)` (`StiffnessPair.doorStiff_double`). Every
cell's stiffness is the stiffness of a pair, built from its untwisted and twisted partition functions
(`StiffnessPair.stiffness_eq_pairStiff`); this asks that below `θ` the doubled cell's pair be no stiffer than the
square of the cell's. -/
def StiffCorePairAt (g : GaugeGroup) (θ : ℝ) : Prop :=
  ∀ β : ℝ, 0 ≤ β → ∀ R : ℕ, 2 ≤ R → ∀ h : ℝ, 0 ≤ h → h ≤ θ → StiffAt g β R h →
    StiffAt g β (2 * R) (2 * Real.log (Real.cosh (h / 2)))

/-- **Keep applying the Ricci flow, then drop to the core** (Tom: "we need to compress further down to d=4, d2 down
to d=1 which is just the core of the kerr blackhole", "well keep applying ricci flowand drop it yes"). If above `θ`
the cells follow the flow and below `θ ≤ 4` they double like their core pair, then from any stiffness `h₀` a side
`R' ≤ M R` brings the cell to `θ` by the flow, and from there `j` more doublings bring it to `4 (θ/4)^(2^j)`. -/
theorem flow_then_core {g : GaugeGroup} (hg : g.IsSimple) {c θ : ℝ} (hc : 0 < c) (hθ0 : 0 ≤ θ) (hθ4 : θ ≤ 4)
    (hA : StiffFollowsFlowAt g c θ) (hB : StiffCorePairAt g θ) (h₀ : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ β : ℝ, 0 ≤ β → ∀ R : ℕ, 2 ≤ R → StiffAt g β R h₀ →
      ∃ R' : ℕ, R ≤ R' ∧ (R' : ℝ) ≤ M * R ∧ ∀ j : ℕ, StiffAt g β (2 ^ j * R') (4 * (θ / 4) ^ (2 ^ j)) := by
  obtain ⟨M, hM, hit⟩ := iteratesFrom_of_oneDoubling (flowStep_pos hg hc) (oneDoubling_of_followsFlow hA) h₀
  refine ⟨M, hM, fun β hβ R hR hs => ?_⟩
  obtain ⟨R', hRR', hR'M, hθ⟩ := hit β hβ R hR hs
  refine ⟨R', hRR', hR'M, fun j => ?_⟩
  have hR'2 : 2 ≤ R' := le_trans hR hRR'
  induction j with
  | zero =>
    simp only [pow_zero, one_mul, pow_one]
    exact stiffAt_mono hθ (by linarith)
  | succ j ih =>
    have hq0 : 0 ≤ θ / 4 := by positivity
    have hq1 : θ / 4 ≤ 1 := by linarith
    have hb0 : 0 ≤ 4 * (θ / 4) ^ (2 ^ j) := by positivity
    have hpow : (θ / 4) ^ (2 ^ j) ≤ (θ / 4) ^ 1 :=
      pow_le_pow_of_le_one hq0 hq1 (Nat.one_le_two_pow)
    have hbθ : 4 * (θ / 4) ^ (2 ^ j) ≤ θ := by
      rw [pow_one] at hpow
      linarith
    have h2 : 2 ≤ 2 ^ j * R' := le_trans hR'2 (Nat.le_mul_of_pos_left R' (pow_pos (by norm_num) j))
    have hstep := hB β hβ (2 ^ j * R') h2 _ hb0 hbθ ih
    have e : 2 ^ (j + 1) * R' = 2 * (2 ^ j * R') := by ring
    rw [e]
    refine stiffAt_mono hstep ?_
    calc 2 * Real.log (Real.cosh (4 * (θ / 4) ^ (2 ^ j) / 2)) ≤ (4 * (θ / 4) ^ (2 ^ j)) ^ 2 / 4 :=
          pair_double_le_sq _
      _ = 4 * (θ / 4) ^ (2 ^ (j + 1)) := by rw [pow_succ 2 j, pow_mul]; ring

end flowstep

/-! ## Part II. The code compression as gravity's squeeze -/

section squeeze

open scoped goldenRatio
open E8Block CubeSkeleton

/-! ### Proved: the squeeze, the perfect lattice, the weak term -/

/-- **Gravity's squeeze, one level**: the parallel norm is stretched by `φ²`, the perpendicular compressed by
`ψ² = φ⁻²`, and the norm `N = par · perp`, the lattice, is kept. -/
theorem gravity_squeeze (x : Ico) :
    Ico.par (Ico.up x) = φ ^ 2 * Ico.par x ∧ Ico.perp (Ico.up x) = ψ ^ 2 * Ico.perp x ∧
      Ico.N (Ico.up x) = Ico.N x :=
  ⟨Ico.par_up x, Ico.perp_up x, Ico.N_up x⟩

lemma norm_up_iterate (x : Ico) (k : ℕ) : Ico.N (Ico.up^[k] x) = Ico.N x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Ico.N_up, ih]

lemma up_iterate_ne_zero (x : Ico) (hx : x ≠ icoZero) (k : ℕ) : Ico.up^[k] x ≠ icoZero := by
  intro h
  have h1 := norm_up_iterate x k
  rw [h] at h1
  have h0 : Ico.N icoZero = 0 := by decide
  exact N_ne_zero x hx (h1.symm.trans h0)

/-- **The perfect lattice**: `B = 0` exactly when the two norms are equal, touch zero. -/
theorem perfect_iff (x : Ico) : Ico.B x = 0 ↔ Ico.par x = Ico.perp x := by
  have h := par_sub_perp_sq x
  constructor
  · intro hB
    have h0 : (Ico.par x - Ico.perp x) ^ 2 = 0 := by rw [h, hB]; simp
    have h1 := (pow_eq_zero_iff (two_ne_zero)).mp h0
    linarith
  · intro he
    have h0 : (Ico.B x : ℝ) ^ 2 = 0 := by
      have h2 : (5 : ℝ) * (Ico.B x : ℝ) ^ 2 = 0 := by rw [← h, he, sub_self]; ring
      linarith
    have h1 : (Ico.B x : ℝ) = 0 := (pow_eq_zero_iff (two_ne_zero)).mp h0
    exact_mod_cast h1

/-- **The weak floor at a defect** (`E8Touch.touch_gap`): off the perfect lattice the touch is at least the weak
`5/N`. -/
theorem weak_floor (x : Ico) (hx : x ≠ icoZero) (hB : Ico.B x ≠ 0) :
    5 / (Ico.N x : ℝ) ≤ 4 * Real.sinh (touchE x) ^ 2 :=
  touch_gap x hx hB

/-- **The weak term above the cusp**: `4 cosh²(touch) = 4 + 5 B²/N`. -/
theorem cusp_add_weak (x : Ico) (hx : x ≠ icoZero) :
    4 * Real.cosh (touchE x) ^ 2 = 4 + 5 * (Ico.B x : ℝ) ^ 2 / (Ico.N x : ℝ) := by
  rw [Real.cosh_sq, ← four_sinh_sq_touchE x (par_pos x hx) (perp_pos x hx)]
  ring

/-- The weak term of a point raised `k` levels, over the norm of the point. -/
lemma cusp_add_weak_iterate (x : Ico) (hx : x ≠ icoZero) (k : ℕ) :
    4 * Real.cosh (touchE (Ico.up^[k] x)) ^ 2
      = 4 + 5 * (Ico.B (Ico.up^[k] x) : ℝ) ^ 2 / (Ico.N x : ℝ) := by
  rw [cusp_add_weak _ (up_iterate_ne_zero x hx k), norm_up_iterate]

/-! ### G: their kernel above the cusp by the weak term of the squeeze (open) -/

/-- **G in its weak form.** A point `x₀ ≠ 0` of the icosians (with `perp ≤ par`) and a rate `c > 0` such that at all
large lattices some period `N > 0` has the cube-fixed ratio `sA(N)` of their kernel at least `4 + 5 B_k²/N(x₀)`, the
cusp plus the weak term of `x₀` raised `k` levels by the squeeze, with `2k ≥ c · a N + 2`. -/
def WeakAboveCuspAt {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order) : Prop :=
  ∃ (c : ℝ) (x₀ : Ico), 0 < c ∧ x₀ ≠ icoZero ∧ Ico.perp x₀ ≤ Ico.par x₀ ∧
    ∀ᶠ x in o.fuse, ∃ N : ℕ, 0 < N ∧ ∃ k : ℕ, c * C.S.a x.1 * N + 2 ≤ 2 * (k : ℝ) ∧
      4 + 5 * (Ico.B (Ico.up^[k] x₀) : ℝ) ^ 2 / (Ico.N x₀ : ℝ)
        ≤ sA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) N

/-- **The weak form is the `E₈` reading** (`E8Touch.A1gReadsE8At`), word for word through `cusp_add_weak`. -/
theorem weakAboveCusp_iff_readsE8 {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order) :
    WeakAboveCuspAt C o ↔ A1gReadsE8At C o := by
  constructor
  · rintro ⟨c, x₀, hc, hx₀, hle, hev⟩
    refine ⟨c, x₀, hc, hx₀, hle, ?_⟩
    filter_upwards [hev] with x hx
    obtain ⟨N, hN, k, hk, hs⟩ := hx
    exact ⟨N, hN, k, hk, by rw [cusp_add_weak_iterate x₀ hx₀ k]; exact hs⟩
  · rintro ⟨c, x₀, hc, hx₀, hle, hev⟩
    refine ⟨c, x₀, hc, hx₀, hle, ?_⟩
    filter_upwards [hev] with x hx
    obtain ⟨N, hN, k, hk, hs⟩ := hx
    exact ⟨N, hN, k, hk, by rw [← cusp_add_weak_iterate x₀ hx₀ k]; exact hs⟩

/-- **G (open): their kernel stands above the cusp by the weak term of gravity's squeeze**, at every simple connected
group and every family their construction returns (penalty one), with the levels linear in the physical period. -/
theorem weakAboveCusp_connected (g : GaugeGroup) (hg : g.IsSimple) (hc : ConnectedGroup g)
    (C : YM.Family g.core) (hm : C.Makes) (hpen : C.path.levels.clock.kernel.penalty = 1)
    (o : YM.Extraction.Order) (S : YM.Table C.book) (F : YM.Spec.Final C o S) : WeakAboveCuspAt C o := by
  sorry

/-- G gives the cube route's open step S6 (`E8Touch.a1gRungAt_of_readsE8`). -/
theorem a1gRung_of_squeeze (g : GaugeGroup) (hg : g.IsSimple) (hc : ConnectedGroup g)
    (C : YM.Family g.core) (hm : C.Makes) (hpen : C.path.levels.clock.kernel.penalty = 1)
    (o : YM.Extraction.Order) (S : YM.Table C.book) (F : YM.Spec.Final C o S) : A1gRungAt C o :=
  a1gRungAt_of_readsE8 C hm o ((weakAboveCusp_iff_readsE8 C o).mp (weakAboveCusp_connected g hg hc C hm hpen o S F))

/-! ### The assembly (no further `sorry` here; S5 is the cube route's) -/

/-- **The cube route's assembly with the weak form in the place of S6**, at one group: S3 and S4 (proved), S5
(`periodDefect_connected`, open in `CubeSkeleton`), and the weak form along every family. -/
theorem cubeTransferGapAt_of_weak (g : GaugeGroup) (hg : g.IsSimple) (hc : ConnectedGroup g)
    (hG : ∀ (C : YM.Family g.core), C.Makes → C.path.levels.clock.kernel.penalty = 1 →
      ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S → WeakAboveCuspAt C o) :
    CubeTransfer.CubeTransferGapAt g := by
  intro C hm hpen o S F
  have h6 : A1gRungAt C o := a1gRungAt_of_readsE8 C hm o ((weakAboveCusp_iff_readsE8 C o).mp (hG C hm hpen o S F))
  obtain ⟨n, hn, h6⟩ := a1gRatio_of_rung C o h6
  refine ⟨periodDefect_connected g hg hc C hm o S F, n * Real.log φ,
    mul_pos hn (Real.log_pos Real.one_lt_goldenRatio), fun m W c => ?_⟩
  filter_upwards [cubeChess_exists g C hm o W c, h6 m W c] with x hx h6x
  obtain ⟨Q, hQ⟩ := hx
  refine ⟨Q, ?_⟩
  filter_upwards [h6x Q hQ] with j hj
  rw [exp_eq_rung]
  exact labelRatio_of_fixedRatio Q hQ j hj

/-- **The cube route's assembly with G in the place of S6.** -/
theorem cubeTransferGapAt_of_squeeze (g : GaugeGroup) (hg : g.IsSimple) (hc : ConnectedGroup g) :
    CubeTransfer.CubeTransferGapAt g :=
  cubeTransferGapAt_of_weak g hg hc fun C hm hpen o S F => weakAboveCusp_connected g hg hc C hm hpen o S F

/-- **The terminal at every simple connected group**, from G and S5. -/
theorem jointExistenceWithGapConnected_of_squeeze : JointExistenceWithGapConnected :=
  fun g hg hc =>
    CubeTransfer.jointExistenceWithGapAt_of_cubeTransferAt g hg (cubeTransferGapAt_of_squeeze g hg hc)

/-- **The terminal**, from G, S5 and P4. -/
theorem jointExistenceWithGap_of_squeeze : JointExistenceWithGap :=
  jointExistenceWithGap_iff.mpr fun g hg => by
    by_cases hc : ConnectedGroup g
    · exact jointExistenceWithGapConnected_of_squeeze g hg hc
    · exact components g hg hc

/-! ### The depth: all 240 roots, or the 214 of gravity (Tom: "try both") -/

/-- **G at a given rate `c`**, along every family of every simple connected group: the weak form with `c` fixed. The
cube route's rate is then `n = 2c` rungs per unit of physical time (`CubeA1gBraid.a1gRungAt_of_ladder`, through
`E8Touch.a1gRungAt_of_readsE8`), and a word falls by `φ^{−n/48}` per half unit (`CubeSkeleton.word_bound_half`). -/
def RootRate (c : ℝ) : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g → ∀ C : YM.Family g.core, C.Makes →
    C.path.levels.clock.kernel.penalty = 1 → ∀ (o : YM.Extraction.Order) (S : YM.Table C.book),
      YM.Spec.Final C o S →
        ∃ x₀ : Ico, x₀ ≠ icoZero ∧ Ico.perp x₀ ≤ Ico.par x₀ ∧
          ∀ᶠ x in o.fuse, ∃ N : ℕ, 0 < N ∧ ∃ k : ℕ, c * C.S.a x.1 * N + 2 ≤ 2 * (k : ℝ) ∧
            4 + 5 * (Ico.B (Ico.up^[k] x₀) : ℝ) ^ 2 / (Ico.N x₀ : ℝ)
              ≤ sA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) N

/-- **Reading 1, all 240 roots**: `n = 240` rungs per unit of physical time, `c = 120`; a word falls by
`φ^{−240/48} = φ^{−5}` per half unit. -/
def AllRootsRate : Prop := RootRate 120

/-- **Reading 2, the 214 of gravity** (`214 = 240 − 26`, the `F₄` matter core kept): `n = 214`, `c = 107`; a word
falls by `φ^{−214/48} = φ^{−107/24}` per half unit. -/
def GravityRootsRate : Prop := RootRate 107

/-- A rate holds at every smaller rate. -/
theorem rootRate_mono {c c' : ℝ} (hcc : c' ≤ c) (h : RootRate c) : RootRate c' := by
  intro g hg hcon C hm hpen o S F
  obtain ⟨x₀, hx₀, hle, hev⟩ := h g hg hcon C hm hpen o S F
  refine ⟨x₀, hx₀, hle, ?_⟩
  filter_upwards [hev] with x hx
  obtain ⟨N, hN, k, hk, hs⟩ := hx
  refine ⟨N, hN, k, ?_, hs⟩
  have ha := (C.S.a_pos x.1).le
  have h1 : c' * C.S.a x.1 * N ≤ c * C.S.a x.1 * N :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc ha) (Nat.cast_nonneg N)
  linarith

/-- **The first reading implies the second.** -/
theorem gravityRoots_of_allRoots (h : AllRootsRate) : GravityRootsRate :=
  rootRate_mono (by norm_num) h

/-- A rate gives the weak form G. -/
theorem weakAboveCusp_of_rootRate {c : ℝ} (hc : 0 < c) (h : RootRate c) (g : GaugeGroup) (hg : g.IsSimple)
    (hcon : ConnectedGroup g) (C : YM.Family g.core) (hm : C.Makes)
    (hpen : C.path.levels.clock.kernel.penalty = 1) (o : YM.Extraction.Order) (S : YM.Table C.book)
    (F : YM.Spec.Final C o S) : WeakAboveCuspAt C o := by
  obtain ⟨x₀, hx₀, hle, hev⟩ := h g hg hcon C hm hpen o S F
  exact ⟨c, x₀, hc, hx₀, hle, hev⟩

/-- **The terminal at every simple connected group from a rate**, with S5. -/
theorem jointExistenceWithGapConnected_of_rootRate {c : ℝ} (hc : 0 < c) (h : RootRate c) :
    JointExistenceWithGapConnected :=
  fun g hg hcon => CubeTransfer.jointExistenceWithGapAt_of_cubeTransferAt g hg
    (cubeTransferGapAt_of_weak g hg hcon (weakAboveCusp_of_rootRate hc h g hg hcon))

theorem jointExistenceWithGapConnected_of_allRoots (h : AllRootsRate) : JointExistenceWithGapConnected :=
  jointExistenceWithGapConnected_of_rootRate (by norm_num) h

theorem jointExistenceWithGapConnected_of_gravityRoots (h : GravityRootsRate) : JointExistenceWithGapConnected :=
  jointExistenceWithGapConnected_of_rootRate (by norm_num) h

lemma log_phi_lt_half : Real.log φ < 1 / 2 := by
  rw [Real.log_lt_iff_lt_exp Real.goldenRatio_pos]
  have h1 := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hφ : φ = (1 + Real.sqrt 5) / 2 := rfl
  have h5 : Real.sqrt 5 < 9 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [hφ]
  linarith

/-- **The depth of their families, against both counts.** From their reference level (spacing one) to the end of
the flow there is more than `650000/slope` of log-dilation (`RicciFlow.extinction_gt`, from `final_bar_gt`), so more
than `650000/(slope · log φ)` golden rungs; at every simple group with `slope ≤ 5000`, more than 240. Neither count
is the depth of the families their theorem delivers. -/
theorem depth_gt {G : YM.Gauge} (h : G.Simple) {C : YM.Family G} {f : YM.Extraction.Order} {T : YM.Table C.book}
    (F : YM.Spec.Final C f T) (hs : G.slopeConstant ≤ 5000) :
    240 < RicciFlow.extinction C.path.levels.clock / Real.log φ := by
  have he := RicciFlow.extinction_gt h F
  have hsp := RicciFlow.slope_pos h
  have hl := log_phi_lt_half
  have hl0 : 0 < Real.log φ := Real.log_pos Real.one_lt_goldenRatio
  have h130 : 130 ≤ 650000 / G.slopeConstant := by
    rw [le_div_iff₀ hsp]
    linarith
  rw [lt_div_iff₀ hl0]
  linarith

end squeeze

/-! ## The Planck cell as the second scale (Tom: "The Planck cell") -/

section planck

open scoped goldenRatio
open RicciFlow

variable {G : YM.Gauge}

/-- **The coupling at the Planck cell, if the gap lies `n` golden rungs below it**: `n · slope · log φ`. -/
def planckCoupling (G : YM.Gauge) (n : ℝ) : ℝ := n * G.slopeConstant * Real.log φ

/-- **The Planck cell on their flow**: the log-dilation, toward coarser lattices from their reference level, at
which the linear flow reaches the Planck coupling. -/
def planckTime (S : YM.RG.Calendar G) (n : ℝ) : ℝ := (S.bar - planckCoupling G n) / G.slopeConstant

/-- The flow from their reference level reaches the Planck coupling at `planckTime`. -/
theorem flow_planckTime (h : G.Simple) (S : YM.RG.Calendar G) (n : ℝ) :
    flow S.bar (ricci G) (flowTime (planckTime S n)) = planckCoupling G n := by
  rw [flow_flowTime]
  unfold planckTime
  have hs := (slope_pos h).ne'
  field_simp
  ring

/-- **From the Planck cell to the end of the flow: `n` golden rungs** of log-dilation. -/
theorem planck_depth (h : G.Simple) (S : YM.RG.Calendar G) (n : ℝ) :
    extinction S - planckTime S n = n * Real.log φ := by
  unfold extinction planckTime planckCoupling
  have hs := (slope_pos h).ne'
  field_simp
  ring

/-- **Their reference level is finer than the Planck cell** by more than `(650000 − β_P)/slope` of log-dilation, for
every family their theorem delivers (`ReferenceCoupling.final_bar_gt`): their controlled renormalisation group lies
below the Planck length, and the flow from their reference level to the Planck cell is outside it. -/
theorem planckTime_gt (h : G.Simple) {C : YM.Family G} {f : YM.Extraction.Order} {T : YM.Table C.book}
    (F : YM.Spec.Final C f T) (n : ℝ) :
    (650000 - planckCoupling G n) / G.slopeConstant < planckTime C.path.levels.clock n := by
  unfold planckTime
  exact div_lt_div_of_pos_right (sub_lt_sub_right (ReferenceCoupling.final_bar_gt F) _) (slope_pos h)

/-- **In their units the gap of the Planck reading does not depend on `n`**: a gap `φ^{−n}` per Planck length,
the Planck length being `e^{planckTime}` of their units, is `e^{−bar/slope}` per unit of their length, the end of the
flow. -/
theorem planck_gap_eq (h : G.Simple) (S : YM.RG.Calendar G) (n : ℝ) :
    Real.exp (-(n * Real.log φ)) * Real.exp (-(planckTime S n)) = Real.exp (-(extinction S)) := by
  rw [← Real.exp_add]
  congr 1
  have := planck_depth h S n
  linarith

end planck

/-! ## Part III. The steps at the mapped corners (Tom: "only certain anngles are particles which are mapped",
"they should be the steps e.g. lette to words", "Yes, state it") -/

section corners

open PlaquetteAngle ClassClock

/-- **The link angle of a step**: `arccos` of its link term, the per-step link contraction that sets the class rate
(`PlaquetteAngle.rate_eq_kappa_iff`). -/
def linkAngle (G : YM.Gauge) (β : ℝ) : ℝ := Real.arccos (linkTerm G β)

/-- **At a corner the link term is the corner's cosine.** If the link angle is `π/n` with `n ≥ 2`, the link term lies
in `[−1, 1]` and equals `cos(π/n)`. -/
theorem linkTerm_of_corner {G : YM.Gauge} {β : ℝ} {n : ℕ} (h2 : 2 ≤ n) (h : linkAngle G β = Real.pi / n) :
    linkTerm G β = Real.cos (Real.pi / n) := by
  unfold linkAngle at h
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2' : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have hpos : 0 < Real.pi / n := div_pos Real.pi_pos hn
  have hlt : Real.pi / n < Real.pi := by
    rw [div_lt_iff₀ hn]
    nlinarith [Real.pi_pos]
  by_cases hone : 1 ≤ linkTerm G β
  · rw [Real.arccos_of_one_le hone] at h
    linarith
  by_cases hneg : linkTerm G β ≤ -1
  · rw [Real.arccos_of_le_neg_one hneg] at h
    linarith
  rw [← h, Real.cos_arccos (not_le.mp hneg).le (not_le.mp hone).le]

/-- **Every corner up to the hexagon passes the strong classes**: `cos²(π/n) ≤ 3/4` for `2 ≤ n ≤ 6`. -/
theorem cos_sq_corner_le {n : ℕ} (h2 : 2 ≤ n) (h6 : n ≤ 6) : Real.cos (Real.pi / n) ^ 2 ≤ 3 / 4 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : Real.pi / 6 ≤ Real.pi / n :=
    div_le_div_of_nonneg_left Real.pi_pos.le hn (by exact_mod_cast h6)
  have h2' : Real.pi / n ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast h2)
  have hc : Real.cos (Real.pi / n) ≤ Real.cos (Real.pi / 6) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) h1
  have hc0 : 0 ≤ Real.cos (Real.pi / n) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hn.le, div_pos Real.pi_pos hn], h2'⟩
  rw [Real.cos_pi_div_six] at hc
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]

/-- **The hexagon is exactly the strong contraction**: `cos²(π/6) = 3/4`. -/
theorem cos_sq_hexagon : Real.cos (Real.pi / 6) ^ 2 = 3 / 4 := by
  rw [Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- **The heptagon does not pass**: `3/4 < cos²(π/7)`. -/
theorem three_quarters_lt_cos_sq_heptagon : 3 / 4 < Real.cos (Real.pi / 7) ^ 2 := by
  have h1 : Real.pi / 7 < Real.pi / 6 := by
    have := Real.pi_pos
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
    linarith
  have hc : Real.cos (Real.pi / 6) < Real.cos (Real.pi / 7) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) h1
  rw [Real.cos_pi_div_six] at hc
  have h0 : 0 < Real.sqrt 3 / 2 := by positivity
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- **A corner passes the strong classes exactly up to the hexagon**: for `n ≥ 2`, `cos²(π/n) ≤ 3/4 ↔ n ≤ 6`. -/
theorem cornerPasses_iff_le_six {n : ℕ} (h2 : 2 ≤ n) : Real.cos (Real.pi / n) ^ 2 ≤ 3 / 4 ↔ n ≤ 6 := by
  refine ⟨fun h => ?_, cos_sq_corner_le h2⟩
  by_contra hn
  have h7 : 7 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : Real.pi / n ≤ Real.pi / 7 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast h7)
  have hc : Real.cos (Real.pi / 7) ≤ Real.cos (Real.pi / n) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (div_pos Real.pi_pos hnpos).le
      (by linarith [Real.pi_pos, div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 7)]) h1
  have hc7 : 0 ≤ Real.cos (Real.pi / 7) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 7)],
      by linarith [Real.pi_pos]⟩
  have hsq := mul_le_mul hc hc hc7 (hc7.trans hc)
  have h7lt := three_quarters_lt_cos_sq_heptagon
  nlinarith

/-- **A corner passes the strong classes exactly when its triangle closes**: for `n ≥ 2`, `cos²(π/n) ≤ 3/4` iff the
`(2,3,n)` triangle is spherical or flat, `LadderGap.excess n ≥ 0`. The hexagon is the flat one; the Hurwitz
triangle `(2,3,7)` is the first hyperbolic one. -/
theorem cornerPasses_iff_closes {n : ℕ} (h2 : 2 ≤ n) :
    Real.cos (Real.pi / n) ^ 2 ≤ 3 / 4 ↔ 0 ≤ LadderGap.excess n := by
  have hn : 0 < n := by omega
  rw [cornerPasses_iff_le_six h2]
  constructor
  · intro h
    rcases lt_or_eq_of_le h with h' | h'
    · exact ((LadderGap.excess_pos_iff hn).mpr h').le
    · exact ((LadderGap.excess_eq_zero_iff hn).mpr h').ge
  · intro h
    by_contra hc
    have hneg : LadderGap.excess n < 0 := (LadderGap.excess_neg_iff hn).mpr (by omega)
    linarith

/-- **Archimedes: the triangles around the circle give `π`** (Tom: "andn then we stuff at many triangles around the
cricle to give pi"): `n · sin(π/n) → π`, half the perimeter of the regular `n`-gon inscribed in the unit circle. -/
theorem archimedes :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) * Real.sin (Real.pi / n)) Filter.atTop (nhds Real.pi) := by
  have hs := (Real.hasDerivAt_sin 0).tendsto_slope_zero
  simp only [zero_add, Real.sin_zero, sub_zero, Real.cos_zero, smul_eq_mul] at hs
  have h0 : Filter.Tendsto (fun n : ℕ => Real.pi / n) Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat Real.pi, ?_⟩
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    exact (div_pos Real.pi_pos (by exact_mod_cast hn)).ne'
  have h := (hs.comp h0).const_mul Real.pi
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hp := Real.pi_ne_zero
  simp only [Function.comp]
  field_simp

/-- **The corners close in on the cusp at the rate `π`**: `n² (4 − ladderS n)/4 = (n sin(π/n))² → π²`. The ladder
value of the corner `π/n` is `4cos²(π/n)`, its distance to the cusp `4` is `4sin²(π/n)`, and Archimedes' triangles
measure it. -/
theorem cusp_distance_pi :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (4 - LadderGap.ladderS n) / 4) Filter.atTop
      (nhds (Real.pi ^ 2)) := by
  refine (archimedes.pow 2).congr (fun n => ?_)
  unfold LadderGap.ladderS
  rw [mul_pow, Real.sin_sq]
  ring

/-- **At zero coupling the step sits at the corner `i`**: the link term vanishes and the link angle is `π/2`, the
quarter turn of the time corner. -/
theorem linkAngle_zero (G : YM.Gauge) : linkAngle G 0 = Real.pi / 2 := by
  unfold linkAngle
  rw [linkTerm_zero, Real.arccos_zero]

/-- **The two corners on the fifteen classes** (thesis Ch 4 seam item (x), receipt 86): the class `0` has one
`T₂` self-loop and mass `3` (Eichler weight 2: `j = 1728`, `|Aut| = 4`, the corner `i`, the time modulus of the
flat universe), the class `11` none and mass `2` (weight 3: `j = 0`, `|Aut| = 6`, the corner `ρ`, its space
modulus), the class `12` two (the `D = −7` cell on the wall); and the sheet swap of `Flip167` fixes all three. -/
theorem corner_cells : brandt167 0 0 = 1 ∧ brandt167 11 11 = 0 ∧ brandt167 12 12 = 2 ∧ mass167 0 = 3 ∧
    mass167 11 = 2 ∧ Flip167.flip167 0 = 0 ∧ Flip167.flip167 11 = 11 ∧ Flip167.flip167 12 = 12 := by
  decide +kernel

/-- **The sheet-swap-odd sector vanishes at the corners** (thesis Ch 4 seam item (xi); on Hartnoll's side the
Dirichlet condition of the odd Maass forms at the elliptic points): an observable odd under the flip is zero on the
classes of `i` and `ρ` and on the `D = −7` cell. -/
theorem odd_vanishes_at_corners {u : Fin 15 → ℝ} (hu : Flip167.FlipOdd u) : u 0 = 0 ∧ u 11 = 0 ∧ u 12 = 0 :=
  ⟨Flip167.flipOdd_fixed hu (by decide), Flip167.flipOdd_fixed hu (by decide),
    Flip167.flipOdd_fixed hu (by decide)⟩

/-- A half-step family of norm 3 contracts by `3/4`. -/
theorem kappa_of_three {ι : Type*} [Fintype ι] (F : HalfStepFamily ι) (h : F.q = 3) : F.kappa = 3 / 4 := by
  unfold HalfStepFamily.kappa
  rw [h]
  norm_num

/-- **H′: the steps at the mapped corners (open).** Every family with their history has, on some half-step family of
norm 3 with the bound of Ramanujan, a class model of its descent (`ClassClock.ClassBlockModel`, a linear clock) whose
step's link angle is a corner `π/n` with `2 ≤ n ≤ 6`. -/
def CornerClassInput : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∃ (ι : Type) (_ : Fintype ι) (F : HalfStepFamily ι), F.q = 3 ∧ F.Ramanujan ∧
      ∃ (M : ClassBlockModel C F) (n : ℕ), 2 ≤ n ∧ n ≤ 6 ∧ linkAngle g.core M.β = Real.pi / n

/-- **A step at a mapped corner is no slower than the strong classes**, so the corner reading gives the class model
at the area coupling. -/
theorem areaClassInput_of_corner (h : CornerClassInput) : AreaClassInput := by
  intro g hg C hm
  obtain ⟨ι, hι, F, hq, hR, M, n, h2, h6, hang⟩ := h g hg C hm
  have hk : F.kappa = 3 / 4 := kappa_of_three F hq
  refine ⟨ι, hι, F, hR, by rw [hk]; norm_num, M, ?_⟩
  rw [linkTerm_of_corner h2 hang, hk]
  exact cos_sq_corner_le h2 h6

/-- **The terminal from the steps at the mapped corners.** -/
theorem jointExistenceWithGap_of_corner (h : CornerClassInput) : JointExistenceWithGap :=
  jointExistenceWithGap_of_area (areaClassInput_of_corner h)

/-- **H′ (open).** -/
theorem cornerClassInput : CornerClassInput := by
  sorry

theorem jointExistenceWithGap_of_cornerPath : JointExistenceWithGap :=
  jointExistenceWithGap_of_corner cornerClassInput

end corners

/-! ### The Miller planes in their cube group (Tom: "the miller planes 111 a the 3 colours of the trainages face
and the miller plans 100 are the colour by colours frieke involution frobieus swaps", "on the vertexs") -/

section miller

open YM CubeSkeleton

/-- **The swap of one colour**: the reflection in the `(100)` plane perpendicular to the space axis `k`, one sign
flipped and every axis kept. -/
def colourSwap (k : Fin 3) : Signed := ⟨Equiv.refl _, fun i => decide (i = Fin.castSucc k)⟩

/-- The three colours cycled: `e₀ → e₁ → e₂ → e₀`, time kept. -/
def cyclePerm : Equiv.Perm (Fin 4) where
  toFun := ![1, 2, 0, 3]
  invFun := ![2, 0, 1, 3]
  left_inv := by decide
  right_inv := by decide

/-- **The colour cycle**: a third of a turn about `[111]`, cycling the vertices of the `(111)` triangle. -/
def colourCycle : Signed := ⟨cyclePerm, fun _ => false⟩

/-- The quarter turn in the `(100)`-type plane of the axes `0, 1`. -/
def quarterTurn : Signed := ⟨Equiv.swap 0 1, fun i => decide (i = 0)⟩

/-- A colour swap is a cube move. -/
theorem colourSwap_mem (k : Fin 3) : colourSwap k ∈ cubeGroup := by
  refine ⟨rfl, ?_⟩
  fin_cases k <;> decide

/-- **A colour swap keeps every colour**: it permutes no axis. -/
theorem colourSwap_perm (k : Fin 3) : (colourSwap k).perm = Equiv.refl _ := rfl

/-- **A colour swap is an involution.** -/
theorem colourSwap_sq (k : Fin 3) : colourSwap k * colourSwap k = 1 := by
  refine Signed.ext (by ext i; rfl) ?_
  funext i
  simp [colourSwap]

/-- **The colour swaps commute.** -/
theorem colourSwap_comm (k l : Fin 3) : colourSwap k * colourSwap l = colourSwap l * colourSwap k := by
  refine Signed.ext (by ext i; rfl) ?_
  funext i
  simp only [Signed.mul_flip, colourSwap, Equiv.refl_apply]
  exact Bool.xor_comm _ _

/-- The colour cycle is a cube move. -/
theorem colourCycle_mem : colourCycle ∈ cubeGroup := ⟨by decide, rfl⟩

/-- **The colour cycle moves the vertices of the `(111)` triangle round**: `0 ↦ 1 ↦ 2 ↦ 0`, time fixed. -/
theorem colourCycle_apply :
    colourCycle.perm 0 = 1 ∧ colourCycle.perm 1 = 2 ∧ colourCycle.perm 2 = 0 ∧ colourCycle.perm 3 = 3 := by
  decide

/-- **The colour cycle has order three**: the `ℤ/3` of the corner `ρ`. -/
theorem colourCycle_order : colourCycle ^ 3 = 1 ∧ colourCycle ≠ 1 := by
  refine ⟨?_, fun h => ?_⟩
  · rw [pow_three]
    exact Signed.ext (Equiv.ext fun i => by fin_cases i <;> decide) (funext fun i => by fin_cases i <;> decide)
  · have h0 := congrArg (fun s : Signed => s.perm 0) h
    exact absurd h0 (by decide)

/-- The quarter turn is a cube move. -/
theorem quarterTurn_mem : quarterTurn ∈ cubeGroup := ⟨by decide, by decide⟩

/-- **The quarter turn squares to two colour swaps**: the half turn in the plane is the swap of both of its colours. -/
theorem quarterTurn_sq : quarterTurn * quarterTurn = colourSwap 0 * colourSwap 1 :=
  Signed.ext (Equiv.ext fun i => by fin_cases i <;> decide) (funext fun i => by fin_cases i <;> decide)

/-- **The quarter turn has order four**: the `ℤ/4` of the corner `i`. -/
theorem quarterTurn_order : quarterTurn ^ 4 = 1 ∧ quarterTurn ^ 2 ≠ 1 := by
  refine ⟨?_, fun h => ?_⟩
  · rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq, quarterTurn_sq]
    exact Signed.ext (Equiv.ext fun i => by fin_cases i <;> decide) (funext fun i => by fin_cases i <;> decide)
  · rw [sq, quarterTurn_sq] at h
    have h0 := congrArg (fun s : Signed => s.flip 0) h
    exact absurd h0 (by decide)

/-- **Every cube move is a permutation of the three colours followed by colour swaps**: `g = p · s` with `p`
permuting the axes and flipping none, and `s` flipping signs and permuting none. -/
theorem cube_eq_perm_mul_swaps (g : Signed) :
    g = (⟨g.perm, fun _ => false⟩ : Signed) * ⟨Equiv.refl _, g.flip⟩ := by
  refine Signed.ext (by ext i; rfl) ?_
  funext i
  simp

/-- Both factors of a cube move are cube moves. -/
theorem cube_factors_mem {g : Signed} (hg : g ∈ cubeGroup) :
    (⟨g.perm, fun _ => false⟩ : Signed) ∈ cubeGroup ∧ (⟨Equiv.refl _, g.flip⟩ : Signed) ∈ cubeGroup :=
  ⟨⟨hg.1, rfl⟩, ⟨rfl, hg.2⟩⟩

end miller

/-! ### The jitterbugging cell: the colour sheets and the Fricke swap of the two twists (Tom: "its the cell
jitterbugging and the same colour verters create the sheets.. they swap by friend involution as it transforms",
"its ricci flow compressing it", "yes") -/

section jitterbug

/-- The sign of a bit. -/
def sgn (a : Bool) : ℝ := if a then 1 else -1

/-- **A vertex of the cell at twist `t`, one twist**: colour `k` (its `k`-th coordinate zero), then `±1`, then `±t`.
At `t = 1` the twelve vertices are the cuboctahedron's, at `t = 1/φ` the icosahedron's (three golden rectangles),
at `t = 0` they meet in pairs at the octahedron's. -/
def jitterA (t : ℝ) (k : Fin 3) (a b : Bool) : Fin 3 → ℝ := fun i =>
  if i = k then 0 else if i = k + 1 then sgn a else sgn b * t

/-- **The same vertex in the other twist**: colour `k`, then `±t`, then `±1`. -/
def jitterB (t : ℝ) (k : Fin 3) (a b : Bool) : Fin 3 → ℝ := fun i =>
  if i = k then 0 else if i = k + 1 then sgn a * t else sgn b

/-- The colour cycle on a point: the coordinate `j` moved to `j + 1`. -/
def cycleV (v : Fin 3 → ℝ) : Fin 3 → ℝ := ![v 2, v 0, v 1]

/-- The colour swap of the axis `j` on a point: the reflection in its `(100)` plane. -/
def flipV (j : Fin 3) (v : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => if i = j then -v i else v i

/-- The quarter turn in the plane of the axes `0, 1`: `(x, y, z) ↦ (−y, x, z)`. -/
def quarterV (v : Fin 3 → ℝ) : Fin 3 → ℝ := ![-v 1, v 0, v 2]

/-- **The colour sheet**: every vertex of colour `k` lies in the `(100)` plane of the axis `k`. -/
theorem jitterA_sheet (t : ℝ) (k : Fin 3) (a b : Bool) : jitterA t k a b k = 0 := by
  simp [jitterA]

/-- **The `(111)` face**: the three vertices `(0, 1, t)`, `(t, 0, 1)`, `(1, t, 0)`, one of each colour, are at equal
distances at every twist. -/
theorem face_equilateral (t : ℝ) :
    (∑ i, (jitterA t 0 true true i - jitterA t 1 true true i) ^ 2
      = ∑ i, (jitterA t 1 true true i - jitterA t 2 true true i) ^ 2) ∧
    (∑ i, (jitterA t 1 true true i - jitterA t 2 true true i) ^ 2
      = ∑ i, (jitterA t 2 true true i - jitterA t 0 true true i) ^ 2) := by
  simp [jitterA, sgn, Fin.sum_univ_three]
  constructor <;> ring

/-- **The colour cycle keeps the twist**: it takes the vertex of colour `k` to the vertex of colour `k + 1`. -/
theorem cycle_jitterA (t : ℝ) (k : Fin 3) (a b : Bool) : cycleV (jitterA t k a b) = jitterA t (k + 1) a b := by
  funext i
  fin_cases k <;> fin_cases i <;> simp [cycleV, jitterA]

/-- **A colour swap keeps the twist**: it changes signs and colours nothing. -/
theorem flip_jitterA (t : ℝ) (j k : Fin 3) (a b : Bool) :
    ∃ a' b' : Bool, flipV j (jitterA t k a b) = jitterA t k a' b' := by
  refine ⟨if j = k + 1 then !a else a, if j = k + 2 then !b else b, ?_⟩
  funext i
  fin_cases j <;> fin_cases k <;> fin_cases i <;> cases a <;> cases b <;> simp [flipV, jitterA, sgn]

/-- **The quarter turn exchanges the two twists**: it takes every vertex of the one twist to a vertex of the other,
rotating each colour sheet a quarter turn in its plane. This is the swap of the sheets. -/
theorem quarter_jitterA (t : ℝ) (k : Fin 3) (a b : Bool) :
    ∃ (k' : Fin 3) (a' b' : Bool), quarterV (jitterA t k a b) = jitterB t k' a' b' := by
  fin_cases k
  · exact ⟨1, b, !a, by funext i; fin_cases i <;> cases a <;> cases b <;> simp [quarterV, jitterA, jitterB, sgn]⟩
  · exact ⟨0, b, a, by funext i; fin_cases i <;> cases a <;> cases b <;> simp [quarterV, jitterA, jitterB, sgn]⟩
  · exact ⟨2, !b, a, by funext i; fin_cases i <;> cases a <;> cases b <;> simp [quarterV, jitterA, jitterB, sgn]⟩

/-- **At the cuboctahedron the two twists are one cell**: at `t = 1` the vertices coincide, label by label. -/
theorem jitter_one (k : Fin 3) (a b : Bool) : jitterA 1 k a b = jitterB 1 k a b := by
  funext i
  simp [jitterA, jitterB]

end jitterbug

/-! ## Part IV: the centre cut (Tom: "exactly yes our shit works so cut it up and fix it") -/

section centre

open YM YM.Lattice YM.Wilson YM.Slice FluxSectors VortexDecay

/-- **The vortex deficit is at most half the mean centre stiffness**, for any positive `S` and positive twisted
values: `Φ = (1/q) Σ_k (1 − w_k/S) ≤ (1/2q) Σ_k (2 log S − log w_k − log w_{−k})`, from `1 − x ≤ −log x` and the
reflection `k ↦ −k`. -/
theorem deficit_le_stiff {q : ℕ} [NeZero q] {S : ℝ} (hS : 0 < S) {w : ZMod q → ℝ} (hw : ∀ k, 0 < w k) :
    FluxSplit.deficit S w ≤ (2 * (q : ℝ))⁻¹ * ∑ k, (2 * Real.log S - Real.log (w k) - Real.log (w (-k))) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hneg : ∑ k, Real.log (w (-k)) = ∑ k, Real.log (w k) :=
    Fintype.sum_equiv (Equiv.neg _) _ _ (fun k => rfl)
  have hterm : ∀ k, 1 - w k / S ≤ Real.log S - Real.log (w k) := by
    intro k
    have h := Real.log_le_sub_one_of_pos (div_pos (hw k) hS)
    rw [Real.log_div (hw k).ne' hS.ne'] at h
    linarith
  have hsum : ∑ k, (1 - w k / S) ≤ ∑ k, (Real.log S - Real.log (w k)) :=
    Finset.sum_le_sum fun k _ => hterm k
  have hcs : ∑ k, (2 * Real.log S - Real.log (w k) - Real.log (w (-k)))
      = 2 * ∑ k, (Real.log S - Real.log (w k)) := by
    simp only [Finset.sum_sub_distrib, hneg, ← Finset.mul_sum]
    ring
  unfold FluxSplit.deficit
  rw [hcs, ← mul_assoc, mul_inv_rev, mul_assoc (q : ℝ)⁻¹, inv_mul_cancel₀ two_ne_zero, mul_one]
  exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hq.le)

/-- **The stiffness of a centre twist** on their cubic torus of side `n`: the second difference of the free energy in
the 't Hooft twist `z^k` on the sheet `xᵢ = s`, `2 log Z − log Z(z^k) − log Z(z^{−k})` (the finite-twist stiffness of
`PinnedStiffness.stiffness`, for a central twist of the whole torus). -/
def centreStiff {g : GaugeGroup} (D : CentreData g) (n : Side) (β : ℝ) (s : Per n) (k : ZMod (D.q + 1)) : ℝ :=
  2 * Real.log (partition g.core n β) - Real.log (FluxSplit.twisted D.a β D.z D.i s k)
    - Real.log (FluxSplit.twisted D.a β D.z D.i s (-k))

lemma partition_pos' {G : Gauge} (n : Side) (β : ℝ) : 0 < partition G n β := by
  have h := FluxCost.twistZ_pos (G := G) (n := n) (fun _ => 1) β
  rwa [twistZ_one] at h

/-- **The vortex deficit on their torus is at most half the mean centre stiffness**, at every coupling and side. -/
theorem phiAt_le_centreStiff {g : GaugeGroup} (D : CentreData g) (n : Side) (β : ℝ) (s : Per n) :
    phiAt D n β s ≤ (2 * ((D.q + 1 : ℕ) : ℝ))⁻¹ * ∑ k, centreStiff D n β s k :=
  deficit_le_stiff (partition_pos' n β) fun _ => FluxCost.twistZ_pos _ β

theorem phiAt_le_of_centreStiff {g : GaugeGroup} (D : CentreData g) (n : Side) (β : ℝ) (s : Per n) {B : ℝ}
    (hB : 0 ≤ B) (hk : ∀ k, centreStiff D n β s k ≤ B) : phiAt D n β s ≤ B := by
  refine (phiAt_le_centreStiff D n β s).trans ?_
  have hq : (0 : ℝ) < ((D.q + 1 : ℕ) : ℝ) := by positivity
  calc (2 * ((D.q + 1 : ℕ) : ℝ))⁻¹ * ∑ k, centreStiff D n β s k
      ≤ (2 * ((D.q + 1 : ℕ) : ℝ))⁻¹ * ∑ _k : ZMod (D.q + 1), B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hk k) (by positivity)
    _ = B / 2 := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        field_simp
    _ ≤ B := by linarith

/-- **The stiffness line on centre twists, along the family (open)**: the stiffness of every centre twist decays
like the area of the cross-section, on the family's torus and its double. -/
def CentreStiffArea {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order) (D : CentreData g) : Prop :=
  ∃ ρ K : ℝ, 0 < ρ ∧ 0 < K ∧ ∀ᶠ x in o.fuse,
    ∀ (s₁ : Per (C.side x.1 x.2)) (s₂ : Per (2 * C.side x.1 x.2)) (k : ZMod (D.q + 1)),
      centreStiff D (C.side x.1 x.2) (C.beta x.1 x.2) s₁ k ≤ K * Real.exp (-(ρ * physSide C x ^ 2)) ∧
      centreStiff D (2 * C.side x.1 x.2) (C.beta x.1 x.2) s₂ k ≤ K * Real.exp (-(ρ * physSide C x ^ 2))

/-- **The centre stiffness gives the vortex half** (`VortexDecay.VortexArea`, the confinement criterion along the
family), with the same constants. -/
theorem vortexArea_of_centreStiff {g : GaugeGroup} {C : YM.Family g.core} {o : YM.Extraction.Order}
    {D : CentreData g} (h : CentreStiffArea C o D) : VortexArea C o D := by
  obtain ⟨ρ, K, hρ, hK, hev⟩ := h
  refine ⟨ρ, K, hρ, hK, ?_⟩
  filter_upwards [hev] with x hx
  intro s₁ s₂
  have hB : 0 ≤ K * Real.exp (-(ρ * physSide C x ^ 2)) := by positivity
  exact ⟨phiAt_le_of_centreStiff D _ _ s₁ hB fun k => (hx s₁ s₂ k).1,
    phiAt_le_of_centreStiff D _ _ s₂ hB fun k => (hx s₁ s₂ k).2⟩

/-- **The centre stiffness and the no-flux half (open)**, at every simple group, with one choice of centre data. -/
def FamilyCentreStiffHalves : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      ∃ D : CentreData g, CentreStiffArea C o D ∧ NoFluxDecay C o D

theorem centreHalves_of_centreStiff (h : FamilyCentreStiffHalves) : FamilyCentreHalves := by
  intro g hg C hm o S F
  obtain ⟨D, h1, h2⟩ := h g hg C hm o S F
  exact ⟨D, vortexArea_of_centreStiff h1, h2⟩

/-- **The terminal from the centre stiffness and the no-flux half**, through `VortexDecay.jointExistenceWithGap_of_halves`. -/
theorem jointExistenceWithGap_of_centreStiff (h : FamilyCentreStiffHalves) : JointExistenceWithGap :=
  jointExistenceWithGap_of_halves (centreHalves_of_centreStiff h)

/-! ### The `ℤ/2` centre: the core pair is the pair of flux sectors -/

/-- With `Z = F₀ + F₁` and both twisted values `F₀ − F₁`, the door's pair is `(F₀, F₁)`. -/
theorem centre_pair_two {F₀ F₁ : ℝ} (h : F₁ ≤ F₀) :
    pairX (F₀ + F₁) (F₀ - F₁) (F₀ - F₁) = F₀ ∧ pairY (F₀ + F₁) (F₀ - F₁) (F₀ - F₁) = F₁ := by
  have hs : Real.sqrt ((F₀ - F₁) * (F₀ - F₁)) = F₀ - F₁ := Real.sqrt_mul_self (by linarith)
  unfold pairX pairY
  rw [hs]
  constructor <;> ring

/-- **The `ℤ/2` twist in imaginary time is the difference of the two sectors** on their cubic torus of even side:
`Z(z) = Z₀ − Z₁` (`FluxSplit.twisted_eq_sum` with `χ(1) = −1`). -/
theorem twisted_two {G : Gauge} {n : Side} (a : Axis) {z : G.El} {β : ℝ} (hβ : 0 ≤ β)
    (hz : ∀ h, z * h = h * z) (hzq : z ^ 2 = 1) (i : Flat a) (s : Per n) {m : ℕ} (hn : (n : ℕ) = 2 * m + 1 + 1) :
    FluxSplit.twisted (q := 2) a β z i s 1 = FluxSplit.sector a β hzq i s 0 - FluxSplit.sector a β hzq i s 1 := by
  have h := FluxSplit.twisted_eq_sum a hβ hz hzq i s hn 1
  rw [SectorCycles.univ_zmod2] at h
  rw [Finset.sum_pair (by decide), mul_zero, one_mul, AddChar.map_zero_eq_one, SectorCycles.chi_two_one] at h
  have h2 := congrArg Complex.re h
  simp only [Complex.ofReal_re, Complex.add_re, Complex.neg_re, one_mul, neg_mul] at h2
  linarith

/-- **The `ℤ/2` centre stiffness is the door stiffness of the pair (no flux, flux)**: on their cubic torus of even
side, at every coupling, `2 log Z − log Z(z) − log Z(z⁻¹) = doorStiff Z₀ Z₁`. The core pair of the bottom rung,
for the `ℤ/2` centre, is the pair of its two electric-flux sectors. -/
theorem centreStiff_two {G : Gauge} {n : Side} (a : Axis) {z : G.El} {β : ℝ} (hβ : 0 ≤ β)
    (hz : ∀ h, z * h = h * z) (hzq : z ^ 2 = 1) (i : Flat a) (s : Per n) {m : ℕ} (hn : (n : ℕ) = 2 * m + 1 + 1) :
    2 * Real.log (partition G n β) - Real.log (FluxSplit.twisted (q := 2) a β z i s 1)
        - Real.log (FluxSplit.twisted (q := 2) a β z i s (-1))
      = doorStiff (FluxSplit.sector a β hzq i s 0) (FluxSplit.sector a β hzq i s 1) := by
  have hneg : (-1 : ZMod 2) = 1 := rfl
  have ht := twisted_two a hβ hz hzq i s hn
  have hsum := FluxSplit.sum_sector (G := G) (n := n) a β hzq i s
  rw [SectorCycles.univ_zmod2, Finset.sum_pair (by decide)] at hsum
  have hpos : 0 < FluxSplit.twisted (q := 2) a β z i s 1 := FluxCost.twistZ_pos _ β
  have hP : 0 < partition G n β := partition_pos' n β
  rw [hneg, ← hsum, ht]
  rw [ht] at hpos
  rw [← hsum] at hP
  unfold doorStiff SurfaceGravity.velocity
  rw [Real.log_div hpos.ne' hP.ne']
  ring

end centre

/-! ## Part V: the light cone (Tom: "take the matter cone and remove the light cone you'll get the mass gap") -/

section lightcone

open scoped goldenRatio
open E8Block CubeSkeleton SurfaceGravity

/-- `tanh` is monotone. -/
lemma tanh_mono {s t : ℝ} (h : s ≤ t) : Real.tanh s ≤ Real.tanh t := by
  rw [Real.tanh_eq, Real.tanh_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : Real.exp (s - t) ≤ Real.exp (t - s) := Real.exp_le_exp.mpr (by linarith)
  have e1 : Real.exp s * Real.exp (-t) = Real.exp (s - t) := by rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (-s) * Real.exp t = Real.exp (t - s) := by rw [← Real.exp_add]; ring_nf
  nlinarith [e1, e2, h1]

/-- **One level of gravity's squeeze is a boost of speed `√5/3`**: the pair `(φ², ψ²)` moves at `√5/3`
(`φ² − ψ² = √5`, `φ² + ψ² = 3`), and that is `tanh (2 log φ)`, the rapidity `2 log φ` of one level. -/
theorem squeeze_speed :
    velocity (φ ^ 2) (ψ ^ 2) = Real.sqrt 5 / 3 ∧ Real.tanh (2 * Real.log φ) = Real.sqrt 5 / 3 := by
  have hd : (φ : ℝ) ^ 2 - ψ ^ 2 = Real.sqrt 5 := by
    have e : (φ : ℝ) ^ 2 - ψ ^ 2 = (φ - ψ) * (φ + ψ) := by ring
    rw [e, Real.goldenRatio_sub_goldenConj, Real.goldenRatio_add_goldenConj, mul_one]
  have hs : (φ : ℝ) ^ 2 + ψ ^ 2 = 3 := by
    have e : (φ : ℝ) ^ 2 + ψ ^ 2 = (φ + ψ) ^ 2 - 2 * (φ * ψ) := by ring
    rw [e, Real.goldenRatio_add_goldenConj, Real.goldenRatio_mul_goldenConj]
    norm_num
  have hv : velocity (φ ^ 2) (ψ ^ 2) = Real.sqrt 5 / 3 := by
    unfold velocity
    rw [hd, hs]
  refine ⟨hv, ?_⟩
  have h1 : Real.exp (2 * Real.log φ) = φ ^ 2 := by
    rw [show 2 * Real.log φ = Real.log φ + Real.log φ by ring, Real.exp_add,
      Real.exp_log Real.goldenRatio_pos]
    ring
  have h2 : Real.exp (-(2 * Real.log φ)) = ψ ^ 2 := by
    rw [Real.exp_neg, h1]
    exact inv_eq_of_mul_eq_one_right phi_psi_sq
  rw [Real.tanh_eq, h1, h2, hd, hs]

/-- **The squeeze composes as a boost**: one level adds the speed `√5/3` to an `E₈` point's velocity by the
relativistic law (`SurfaceGravity.velocity_mul`). -/
theorem squeeze_boost (x : Ico) (hp : 0 < Ico.par x) (hq : 0 < Ico.perp x) :
    velocity (Ico.par (Ico.up x)) (Ico.perp (Ico.up x))
      = (velocity (Ico.par x) (Ico.perp x) + Real.sqrt 5 / 3) /
          (1 + velocity (Ico.par x) (Ico.perp x) * (Real.sqrt 5 / 3)) := by
  rw [Ico.par_up, Ico.perp_up, mul_comm (φ ^ 2), mul_comm (ψ ^ 2),
    velocity_mul hp hq (pow_pos Real.goldenRatio_pos 2) psi_sq_pos, squeeze_speed.1]

/-- **The matter cone with the light cone removed, on the `E₈` lattice** (Tom: "take the matter cone and remove the
light cone you'll get the mass gap"). In its light-cone coordinates `(par, perp)` the lattice meets the light cone
only at the vacuum, every other point lies on or above the mass shell `par · perp = 1`, and the squeeze, a boost,
keeps the mass. -/
theorem matter_minus_light (x : Ico) :
    (Ico.par x = 0 ∨ Ico.perp x = 0 → x = icoZero) ∧ (x ≠ icoZero → 1 ≤ Ico.par x * Ico.perp x) ∧
      Ico.par (Ico.up x) * Ico.perp (Ico.up x) = Ico.par x * Ico.perp x := by
  refine ⟨fun h => h.elim (eq_zero_of_par_eq_zero x) (eq_zero_of_perp_eq_zero x), horizons_bound x, ?_⟩
  rw [Ico.par_up, Ico.perp_up]
  linear_combination (Ico.par x * Ico.perp x) * phi_psi_sq

/-- Every point off the vacuum moves strictly inside the light cone. -/
theorem velocity_lt_one (x : Ico) (hx : x ≠ icoZero) : |velocity (Ico.par x) (Ico.perp x)| < 1 := by
  have hp := par_pos x hx
  have hq := perp_pos x hx
  unfold velocity
  rw [abs_div, abs_of_pos (add_pos hp hq), div_lt_one (add_pos hp hq), abs_lt]
  constructor <;> linarith

/-- **The weak term as a speed**: `v² = 5B²/(5B² + 4N)` for the velocity of every `E₈` point. -/
theorem velocity_sq_E8 (x : Ico) :
    velocity (Ico.par x) (Ico.perp x) ^ 2
      = 5 * (Ico.B x : ℝ) ^ 2 / (5 * (Ico.B x : ℝ) ^ 2 + 4 * (Ico.N x : ℝ)) := by
  have hsum : (Ico.par x + Ico.perp x) ^ 2 = 5 * (Ico.B x : ℝ) ^ 2 + 4 * (Ico.N x : ℝ) := by
    rw [Ico.N_eq_par_mul_perp, ← par_sub_perp_sq]
    ring
  unfold velocity
  rw [div_pow, hsum, par_sub_perp_sq]

/-- **The weak floor as a speed**: off the perfect lattice (`B ≠ 0`) a point moves at least at `√(5/(5 + 4N))`. -/
theorem weak_speed_floor (x : Ico) (hx : x ≠ icoZero) (hB : Ico.B x ≠ 0) :
    5 / (5 + 4 * (Ico.N x : ℝ)) ≤ velocity (Ico.par x) (Ico.perp x) ^ 2 := by
  rw [velocity_sq_E8 x]
  have hN : (0 : ℝ) < (Ico.N x : ℝ) := by exact_mod_cast one_le_N x hx
  have h0 : 0 < Ico.B x ^ 2 := by positivity
  have h1 : 1 ≤ Ico.B x ^ 2 := by omega
  have hB1 : (1 : ℝ) ≤ (Ico.B x : ℝ) ^ 2 := by exact_mod_cast h1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hN.le (sub_nonneg.mpr hB1)]

lemma sliceVelocity_mono {G : YM.Gauge} {β : ℝ} {n : YM.Lattice.Side} {v v' : ℝ} (h : SliceVelocity G β n v)
    (hle : v' ≤ v) : SliceVelocity G β n v' := by
  intro d S hS
  filter_upwards [h d S hS] with j hj i hi
  exact hle.trans (hj i hi)

/-- **Their slice spectra read the squeeze's boost (open)**: an `E₈` point `x₀ ≠ 0` with `perp ≤ par` and a rate
`c > 0` such that, at all large lattices of the order, some period `N` and some number of levels `k` with
`c · a · N ≤ 2k` have every (vacuum, excited) pair of their time transfer spectra moving, per step, at least at
`tanh(touch(upᵏ x₀)/N)`: over `N` steps every pair is boosted at least as far as `x₀` raised `k` levels of the
squeeze. -/
def SliceReadsBoost {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order) : Prop :=
  ∃ (c : ℝ) (x₀ : Ico), 0 < c ∧ x₀ ≠ icoZero ∧ Ico.perp x₀ ≤ Ico.par x₀ ∧
    ∀ᶠ x in o.fuse, ∃ N : ℕ, 0 < N ∧ ∃ k : ℕ, c * C.S.a x.1 * N ≤ 2 * (k : ℝ) ∧
      SliceVelocity g.core (C.beta x.1 x.2) (C.side x.1 x.2) (Real.tanh (touchE (Ico.up^[k] x₀) / N))

/-- **The boost gives the light-cone floor**: with `Δ = 2c log φ`, the velocity of every (vacuum, excited) pair is
at least `tanh(Δ a/2)` along the family (`SurfaceGravity.FamilySliceVelocity`). -/
theorem familySliceVelocity_of_readsBoost {g : GaugeGroup} {C : YM.Family g.core} {o : YM.Extraction.Order}
    (h : SliceReadsBoost C o) : ∃ Δ : ℝ, 0 < Δ ∧ FamilySliceVelocity C o Δ := by
  obtain ⟨c, x₀, hc, hx0, hle, hev⟩ := h
  have hlog : 0 < Real.log φ := Real.log_pos Real.one_lt_goldenRatio
  refine ⟨2 * c * Real.log φ, by positivity, ?_⟩
  filter_upwards [hev] with x hx
  obtain ⟨N, hN, k, hk, hS⟩ := hx
  refine sliceVelocity_mono hS (tanh_mono ?_)
  have hp := par_pos x₀ hx0
  have hq := perp_pos x₀ hx0
  have ht0 : 0 ≤ touchE x₀ := by
    unfold touchE
    have h1 : 1 ≤ Ico.par x₀ / Ico.perp x₀ := (one_le_div hq).mpr hle
    have h2 := Real.log_nonneg h1
    linarith
  rw [touchE_iterate x₀ hp hq k]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [le_div_iff₀ hNpos]
  nlinarith [mul_le_mul_of_nonneg_right hk hlog.le]

/-- The reading at every simple group (open). -/
def FamilySliceReadsBoost : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S → SliceReadsBoost C o

theorem sliceVelocityInput_of_readsBoost (h : FamilySliceReadsBoost) : FamilySliceVelocityInput :=
  fun g hg C hm o S F => familySliceVelocity_of_readsBoost (h g hg C hm o S F)

/-- **The terminal from the squeeze's boost**, through the light-cone door
(`jointExistenceWithGap_of_surfaceGravity`), with its second input, the slice transfer bridge. -/
theorem jointExistenceWithGap_of_readsBoost (h : FamilySliceReadsBoost)
    (hB : TimeDefectRoute.SliceTransferBridge) : JointExistenceWithGap :=
  jointExistenceWithGap_of_surfaceGravity (sliceVelocityInput_of_readsBoost h) hB

end lightcone

/-! ## Part VI: the thermal side (Tom: "combine it with the thermo", "and the geometry that we ahve developed") -/

section thermo

open scoped Topology
open Filter SurfaceGravity TraceConcentration

/-- **The velocity of a pair is its Gibbs polarisation**: the difference of the two populations `x/(x + y)` and
`y/(x + y)`. For the pair `(1, e^{−β})` it is `tanh(β/2)` (`SurfaceGravity.tanh_half`): the polarisation of a
two-level system at inverse temperature `β`, the gap times the period. -/
theorem velocity_gibbs (x y : ℝ) : velocity x y = x / (x + y) - y / (x + y) := by
  unfold velocity
  ring

/-- **The time defect of a pair is its Lorentz factor**: `2 log(x + y) − log(x² + y²) = log(2/(1 + v²))`, `v` the
pair's velocity. Zero on the light cone (`v = 1`), `log 2` at rest (`v = 0`, two equal levels). -/
theorem pair_defect_lorentz {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    2 * Real.log (x + y) - Real.log (x ^ 2 + y ^ 2) = Real.log (2 / (1 + velocity x y ^ 2)) := by
  have hs : x + y ≠ 0 := (add_pos hx hy).ne'
  have hq : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have e : 2 / (1 + velocity x y ^ 2) = (x + y) ^ 2 / (x ^ 2 + y ^ 2) := by
    unfold velocity
    field_simp
    ring
  rw [e, Real.log_div (pow_ne_zero 2 hs) hq, Real.log_pow]
  push_cast
  ring

lemma tanh_pos' {s : ℝ} (hs : 0 < s) : 0 < Real.tanh s := by
  have h := tanh_half (2 * s)
  rw [show 2 * s / 2 = s by ring] at h
  rw [h]
  unfold velocity
  have h1 : Real.exp (-(2 * s)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact div_pos (by linarith) (by positivity)

/-- The single-letter partition function of the free gauge field on `S³` at `x = e^{−β}` (`HagedornGibbsBias`). -/
def zV (x : ℝ) : ℝ := 2 * x ^ 2 * (3 - x) / (1 - x) ^ 3

/-- **The Hagedorn function in the light-cone variable**: for `β > 0`, `t = tanh(β/2)`,
`1 − z_V(e^{−β}) = (3t² − 1)/(2t³)` (`HagedornGibbsBias.letter_tanh_form`). -/
theorem hagedorn_tanh {β : ℝ} (hβ : 0 < β) :
    1 - zV (Real.exp (-β)) = (3 * Real.tanh (β / 2) ^ 2 - 1) / (2 * Real.tanh (β / 2) ^ 3) := by
  have hx1 : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hx0 : 0 < Real.exp (-β) := Real.exp_pos _
  have ht' : Real.tanh (β / 2) = (1 - Real.exp (-β)) / (1 + Real.exp (-β)) := tanh_half β
  have ht0 : 0 < Real.tanh (β / 2) := tanh_pos' (by linarith)
  have hrel : Real.exp (-β) * (1 + Real.tanh (β / 2)) = 1 - Real.tanh (β / 2) := by
    rw [ht']
    field_simp
    ring
  have h1x : (1 - Real.exp (-β)) ^ 3 ≠ 0 := pow_ne_zero 3 (by linarith)
  have ht3 : 2 * Real.tanh (β / 2) ^ 3 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 3 ht0.ne')
  unfold zV
  rw [one_sub_div h1x, div_eq_div_iff h1x ht3]
  linear_combination Framework.Substrate.HagedornGibbsBias.letter_tanh_form _ _ hrel

/-- **Colder than Hagedorn exactly when the pair moves faster than `1/√3`**: for `β > 0`, the single-letter sum is
below one, so the count of states converges, exactly when `tanh(β/2)² > 1/3`. -/
theorem below_hagedorn_iff {β : ℝ} (hβ : 0 < β) : zV (Real.exp (-β)) < 1 ↔ 1 / 3 < Real.tanh (β / 2) ^ 2 := by
  have h := hagedorn_tanh hβ
  have ht := tanh_pos' (half_pos hβ)
  have hd : 0 < 2 * Real.tanh (β / 2) ^ 3 := by have := pow_pos ht 3; linarith
  constructor
  · intro hz
    have h0 : 0 < (3 * Real.tanh (β / 2) ^ 2 - 1) / (2 * Real.tanh (β / 2) ^ 3) := by rw [← h]; linarith
    have h1 := (div_pos_iff_of_pos_right hd).mp h0
    linarith
  · intro ht2
    have h0 : 0 < (3 * Real.tanh (β / 2) ^ 2 - 1) / (2 * Real.tanh (β / 2) ^ 3) := div_pos (by linarith) hd
    rw [← h] at h0
    linarith

/-- **The Hagedorn point is at the magic angle**: the free gauge field reaches its Hagedorn point exactly when the
pair's velocity `tanh(β/2)` is the cosine of the magic angle, the turn of the norm-two half-step `1 + i + j` along
`[111]`, twice of which is the tetrahedral angle (`BlockAndCurve.diagThree_magic`): the step that does not close in
three dimensions. -/
theorem hagedorn_at_magic_angle {β : ℝ} (hβ : 0 < β) :
    zV (Real.exp (-β)) = 1 ↔
      Real.tanh (β / 2) ^ 2 = Real.cos (QuaternionLadder.angle BlockAndCurve.diagThree) ^ 2 := by
  rw [BlockAndCurve.diagThree_magic.1]
  have h := hagedorn_tanh hβ
  have ht := tanh_pos' (half_pos hβ)
  have hd : 2 * Real.tanh (β / 2) ^ 3 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 3 ht.ne')
  constructor
  · intro hz
    rw [hz, sub_self] at h
    have h3 := (div_eq_zero_iff.mp h.symm).resolve_right hd
    linarith
  · intro ht2
    have h3 : 3 * Real.tanh (β / 2) ^ 2 - 1 = 0 := by rw [ht2]; norm_num
    rw [h3, zero_div] at h
    linarith

/-- **A unit defect moves faster than the Hagedorn velocity**: an `E₈` point of mass `N = 1` off the perfect lattice
moves at least at `√5/3`, the speed of one level of the squeeze, and `(√5/3)² = 5/9 > 1/3`. -/
theorem unit_defect_beats_hagedorn (x : E8Block.Ico) (hx : x ≠ CubeSkeleton.icoZero) (hB : E8Block.Ico.B x ≠ 0)
    (hN : E8Block.Ico.N x = 1) :
    (Real.sqrt 5 / 3) ^ 2 ≤ velocity (E8Block.Ico.par x) (E8Block.Ico.perp x) ^ 2 ∧
      (1 : ℝ) / 3 < (Real.sqrt 5 / 3) ^ 2 := by
  have h := weak_speed_floor x hx hB
  rw [hN] at h
  have h5 : (Real.sqrt 5 / 3) ^ 2 = 5 / 9 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [h5]
  norm_num at h
  exact ⟨h, by norm_num⟩

/-- **The thermal bound on a spectrum**: if every excited level is at most `ρ` times the vacuum, the time defect at
a period `N ≥ N₀` is at most twice the Boltzmann factor `ρ^{N − N₀}` times the excited weight at `N₀`,
`Σ_{i ≠ top} (λᵢ/λ_top)^{N₀}`: energy against the count of states. -/
theorem spectrum_p_le_thermal {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Spectrum ι) {ρ : ℝ}
    (hr : ∀ i, i ≠ S.top → S.lam i ≤ ρ * S.lam S.top) {N₀ N : ℕ} (hN : N₀ ≤ N) :
    S.p N ≤ 2 * ρ ^ (N - N₀) * ∑ i ∈ Finset.univ.erase S.top, (S.lam i / S.lam S.top) ^ N₀ := by
  have hL0 : 0 < S.lam S.top := S.top_pos
  have hr0 : ∀ i, 0 ≤ S.lam i / S.lam S.top := fun i => div_nonneg (S.nonneg i) hL0.le
  have hrρ : ∀ i, i ≠ S.top → S.lam i / S.lam S.top ≤ ρ := fun i hi => (div_le_iff₀ hL0).mpr (hr i hi)
  have hZ : ∀ n : ℕ, S.Z n = S.lam S.top ^ n *
      (1 + ∑ i ∈ Finset.univ.erase S.top, (S.lam i / S.lam S.top) ^ n) := by
    intro n
    unfold Spectrum.Z
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ S.top), mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hL0.ne')]
  set s : ℕ → ℝ := fun n => ∑ i ∈ Finset.univ.erase S.top, (S.lam i / S.lam S.top) ^ n with hs
  have hs0 : ∀ n, 0 ≤ s n := fun n => Finset.sum_nonneg fun i _ => pow_nonneg (hr0 i) n
  have h1 : 0 < 1 + s N := by linarith [hs0 N]
  have h2 : 1 ≤ 1 + s (2 * N) := by linarith [hs0 (2 * N)]
  have hp : S.p N ≤ 2 * Real.log (1 + s N) := by
    unfold Spectrum.p
    rw [hZ N, hZ (2 * N), Real.log_mul (pow_ne_zero _ hL0.ne') h1.ne',
      Real.log_mul (pow_ne_zero _ hL0.ne') (by linarith), Real.log_pow, Real.log_pow]
    have key : 2 * ((N : ℝ) * Real.log (S.lam S.top) + Real.log (1 + s N)) -
        (((2 * N : ℕ) : ℝ) * Real.log (S.lam S.top) + Real.log (1 + s (2 * N)))
        = 2 * Real.log (1 + s N) - Real.log (1 + s (2 * N)) := by
      push_cast
      ring
    rw [key]
    have := Real.log_nonneg h2
    linarith
  have hlog : Real.log (1 + s N) ≤ s N := by
    have := Real.log_le_sub_one_of_pos h1
    linarith
  have hsN : s N ≤ ρ ^ (N - N₀) * s N₀ := by
    simp only [hs]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≠ S.top := Finset.ne_of_mem_erase hi
    have e : (S.lam i / S.lam S.top) ^ N = (S.lam i / S.lam S.top) ^ N₀ * (S.lam i / S.lam S.top) ^ (N - N₀) := by
      rw [← pow_add]
      congr 1
      omega
    rw [e, mul_comm (ρ ^ (N - N₀))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr0 i) (hrρ i hi') _) (pow_nonneg (hr0 i) _)
  calc S.p N ≤ 2 * Real.log (1 + s N) := hp
    _ ≤ 2 * s N := by linarith
    _ ≤ 2 * (ρ ^ (N - N₀) * s N₀) := by linarith
    _ = 2 * ρ ^ (N - N₀) * s N₀ := by ring

/-- **The count of states at a period (open, per torus)**: for every family of finite spectra whose traces converge to
their partition functions, eventually the excited weight at the period `N₀`, `Σ_{i ≠ top} (λᵢ/λ_top)^{N₀}`, is at
most `K`. The lattice counterpart of the single-letter sum below its Hagedorn point. -/
def SliceEntropy (G : YM.Gauge) (β : ℝ) (n : YM.Lattice.Side) (N₀ : ℕ) (K : ℝ) : Prop :=
  ∀ (d : ℕ → ℕ) (S : ∀ j, Spectrum (Fin (d j))),
    (∀ N, 0 < N → Tendsto (fun j => (S j).Z N) atTop
      (𝓝 (SliceGaussLaw.periodZ (G := G) (n := n) YM.timeAxis β N).re)) →
    ∀ᶠ j in atTop, ∑ i ∈ Finset.univ.erase (S j).top, ((S j).lam i / (S j).lam (S j).top) ^ N₀ ≤ K

/-- **The thermal bound on their torus**: a velocity floor `tanh(δ/2)` and the count `K` at `N₀` bound the time
defect of their partition functions at every period `N ≥ N₀` by `2K e^{−δ(N − N₀)}`. -/
theorem defect_le_thermal {G : YM.Gauge} {β : ℝ} (hβ : 0 ≤ β) {n : YM.Lattice.Side} {δ K : ℝ} {N₀ N : ℕ}
    (hN₀ : 0 < N₀) (hN : N₀ ≤ N) (hv : SliceVelocity G β n (Real.tanh (δ / 2)))
    (hS : SliceEntropy G β n N₀ K) :
    SliceDoubling.defect (G := G) (n := n) YM.timeAxis β N ≤ 2 * K * Real.exp (-(δ * ((N - N₀ : ℕ) : ℝ))) := by
  obtain ⟨d, S, hconv⟩ := SliceGaussLaw.slice_spectrum (G := G) (n := n) YM.timeAxis β hβ
  have hNpos : 0 < N := lt_of_lt_of_le hN₀ hN
  have h2N : 0 < 2 * N := by omega
  have hlim : Tendsto (fun j => (S j).p N) atTop
      (𝓝 (SliceDoubling.defect (G := G) (n := n) YM.timeAxis β N)) := by
    unfold Spectrum.p SliceDoubling.defect
    have h1 := (hconv N hNpos).log (SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ hNpos).ne'
    have h2 := (hconv (2 * N) h2N).log (SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ h2N).ne'
    exact (h1.const_mul 2).sub h2
  refine le_of_tendsto hlim ?_
  filter_upwards [hv d S hconv, hS d S hconv] with j hjv hjs
  have key : velocity 1 (Real.exp (-δ)) = (1 - Real.exp (-δ)) / (1 + Real.exp (-δ)) := rfl
  have hρ : ∀ i, i ≠ (S j).top → (S j).lam i ≤ Real.exp (-δ) * (S j).lam (S j).top := by
    intro i hi
    have h0 := hjv i hi
    rw [tanh_half, key] at h0
    have h1 := (ratio_le_iff_velocity (S j).top_pos ((S j).nonneg i) (Real.exp_pos (-δ))).mpr h0
    exact (div_le_iff₀ (S j).top_pos).mp h1
  calc (S j).p N
      ≤ 2 * Real.exp (-δ) ^ (N - N₀) *
          ∑ i ∈ Finset.univ.erase (S j).top, ((S j).lam i / (S j).lam (S j).top) ^ N₀ :=
        spectrum_p_le_thermal (S j) hρ hN
    _ ≤ 2 * Real.exp (-δ) ^ (N - N₀) * K :=
        mul_le_mul_of_nonneg_left hjs (by positivity)
    _ = 2 * K * Real.exp (-(δ * ((N - N₀ : ℕ) : ℝ))) := by
        rw [← Real.exp_nat_mul]
        ring_nf

open YangMills.FluxSectors YangMills.VortexMerge YangMills.WilsonDoubling YangMills.VortexChain
  YangMills.KanazawaTheorem2 YangMills.KanazawaEndgame YangMills.WilsonAreaLaw in
/-- **The thermal inputs bound the Wilson loops** (2026-11-22, `ThermalPurity`; Tom: "try it or translate it to the
more formal math methods"). On the public lattice of even side, for every gauge group with a scalar centre element of
order `q ≥ 2`: a velocity floor `tanh(δ/2)` of the time transfer and the count `K` of its excited weight at a period
`N₀ ≤ n` (the two thermal inputs of R8ᵗ, per torus) bound every rectangle of the plane (`i`, time) other than the whole
plane, `|⟨W(R × T)⟩| ≤ ((d²)^{RT/n²} + 1) (2K e^{−δ(n − N₀)})^{RT/n²}`: the time defect at the torus's own period is the
Rényi-2 entropy of the thermal state, `defect_le_thermal` bounds it, and `ThermalPurity.wilson_le_of_defect_le` carries
it to the loops. The rate is linear in the side: not an area law. -/
theorem wilson_le_thermal {g : GaugeGroup} {l : ℕ+} {L : ℕ} (hL : l.val = 2 * L) {β : ℝ} (hβ : 0 ≤ β)
    {z : g.image} {ω : ℂ} (hz : IsScalar z ω) {q : ℕ} [NeZero q] (hq : 1 < q) (hωχ : ω = chi q 1)
    {i : Axis} (hi : i ≠ timeAxis) (y : Site l) (p q' R T : ℕ) (hR : 2 ^ p * R = l.val)
    (hT : 2 ^ q' * T = l.val) (hpq : 1 ≤ p + q') {δ K : ℝ} {N₀ : ℕ} (hN₀ : 0 < N₀) (hN : N₀ ≤ (l : ℕ))
    (hv : SliceVelocity g.core β l (Real.tanh (δ / 2))) (hS : SliceEntropy g.core β l N₀ K) :
    ‖∫ U, rect U y i timeAxis R T ∂wilsonLaw g l β (coreHaar g)‖
      ≤ (((g.core.repDim : ℝ) ^ 2) ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) + 1)
        * (2 * K * Real.exp (-(δ * (((l : ℕ) - N₀ : ℕ) : ℝ)))) ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) :=
  ThermalPurity.wilson_le_of_defect_le hL hβ hz hq hωχ hi y p q' R T hR hT hpq
    (defect_le_thermal hβ hN₀ hN hv hS)

/-- **Below the Hagedorn point along the family (open)**: their tori grow without bound in physical units, and for
some `K` and some physical length `L₀`, at all large lattices, the excited weight of their time transfer spectra at
a period `N₀` of physical length at most `L₀` is at most `K`. -/
def FamilyBelowHagedorn : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      Tendsto (fun x => VortexDecay.physSide C x) o.fuse atTop ∧
      ∃ K L₀ : ℝ, ∀ᶠ x in o.fuse, ∃ N₀ : ℕ, 0 < N₀ ∧ N₀ ≤ ((C.side x.1 x.2 : ℕ+) : ℕ) ∧
        C.S.a x.1 * N₀ ≤ L₀ ∧ SliceEntropy g.core (C.beta x.1 x.2) (C.side x.1 x.2) N₀ K

/-- **The light cone and the count of states give the thermal input**: the velocity floor along the family and the
count below the Hagedorn point make the time defect at the torus's own period vanish (`FamilyPeriodDefect`). -/
theorem familyPeriodDefect_of_thermo (hV : FamilySliceVelocityInput) (hH : FamilyBelowHagedorn) :
    FamilyPeriodDefect := by
  intro g hg C hm o S F ε hε
  obtain ⟨Δ, hΔ, hfv⟩ := hV g hg C hm o S F
  obtain ⟨hgrow, K, L₀, hK⟩ := hH g hg C hm o S F
  have hT : ∀ᶠ x in o.fuse,
      2 * |K| * Real.exp (-(Δ * (VortexDecay.physSide C x + -L₀))) < ε := by
    have h1 := (tendsto_atTop_add_const_right _ (-L₀) hgrow).const_mul_atTop hΔ
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (2 * |K|)
    rw [mul_zero] at h2
    exact h2.eventually (gt_mem_nhds hε)
  filter_upwards [hfv, hK, hT] with x hx1 hx2 hx3
  obtain ⟨N₀, hN₀, hN₀s, hL, hent⟩ := hx2
  have hd := defect_le_thermal (TimeDefectRoute.beta_nonneg hm x.1 x.2) hN₀ hN₀s hx1 hent
  have hcast : (((((C.side x.1 x.2 : ℕ+) : ℕ) - N₀ : ℕ)) : ℝ) = (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) - N₀ := by
    rw [Nat.cast_sub hN₀s]
  rw [hcast] at hd
  have hexp : Real.exp (-(Δ * C.S.a x.1 * ((((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) - N₀)))
      ≤ Real.exp (-(Δ * (VortexDecay.physSide C x + -L₀))) := by
    apply Real.exp_le_exp.mpr
    unfold VortexDecay.physSide
    nlinarith
  have hK' : 2 * K * Real.exp (-(Δ * C.S.a x.1 * ((((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) - N₀)))
      ≤ 2 * |K| * Real.exp (-(Δ * (VortexDecay.physSide C x + -L₀))) := by
    have e1 := Real.exp_pos (-(Δ * C.S.a x.1 * ((((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) - N₀)))
    have hk := le_abs_self K
    have hk0 := abs_nonneg K
    nlinarith
  unfold periodDefect
  exact lt_of_le_of_lt (hd.trans hK') hx3

/-- **The slice transfer bridge from the light cone and the count of states**, with the proved chessboard bound
(`familyChessBound`). -/
theorem sliceTransferBridge_of_thermo (hV : FamilySliceVelocityInput) (hH : FamilyBelowHagedorn) :
    TimeDefectRoute.SliceTransferBridge :=
  sliceTransferBridge_of_chessDefect (familyChessDefect_of_bound familyChessBound (familyPeriodDefect_of_thermo hV hH))

/-- **The terminal from the light cone and the count of states**: the light-cone door with its thermal input
supplied. -/
theorem jointExistenceWithGap_of_lightThermo (hV : FamilySliceVelocityInput) (hH : FamilyBelowHagedorn) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_surfaceGravity hV (sliceTransferBridge_of_thermo hV hH)

/-- **The terminal from the squeeze's boost and the count of states**. -/
theorem jointExistenceWithGap_of_boostThermo (h : FamilySliceReadsBoost) (hH : FamilyBelowHagedorn) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_lightThermo (sliceVelocityInput_of_readsBoost h) hH

end thermo

/-! ## Part VII: quantum gravity's rungs, driven by the flow (Tom: "Yes, build it") -/

section rungs

open scoped goldenRatio

/-- **The stiffness is quantised on a ladder `L` (open)**: every cell's stiffness sits on a rung or below `L 0`, so a
bound below the next rung is the rung itself: `StiffAt g β R h` with `L k ≤ h < L (k + 1)` gives
`StiffAt g β R (L k)`. Tom's quantum gravity: the stiffness holds on a rung, then drops a whole rung
(`ErgoStiffness.stiffE_iterate`). -/
def StiffOnRungsAt (g : GaugeGroup) (L : ℕ → ℝ) : Prop :=
  ∀ β : ℝ, 0 ≤ β → ∀ R : ℕ, 2 ≤ R → ∀ (h : ℝ) (k : ℕ), L k ≤ h → h < L (k + 1) → StiffAt g β R h →
    StiffAt g β R (L k)

/-- **The flow only pushes forward (open)**: within `M` doublings of the side the stiffness of every cell above `θ`
falls, by however little; no rate is asked. -/
def StiffFlowsAt (g : GaugeGroup) (θ : ℝ) (M : ℕ) : Prop :=
  ∀ β : ℝ, 0 ≤ β → ∀ R : ℕ, 2 ≤ R → ∀ h : ℝ, θ < h → StiffAt g β R h →
    ∃ h' : ℝ, h' < h ∧ StiffAt g β (2 ^ M * R) h'

/-- **Following the flow at any rate pushes forward in one doubling**: the cells following their running at a rate
`c > 0` (`StiffFollowsFlowAt`) fall at every doubling, by `c · slope · log 2` (`flowStep_pos`). -/
theorem flows_of_followsFlow {g : GaugeGroup} (hg : g.IsSimple) {c θ : ℝ} (hc : 0 < c)
    (h : StiffFollowsFlowAt g c θ) : StiffFlowsAt g θ 1 := by
  intro β hβ R hR k hk hs
  refine ⟨k - c * (g.core.slopeConstant * Real.log 2), by linarith [flowStep_pos hg hc], ?_⟩
  rw [pow_one]
  exact h β hβ R hR k hk.le hs

lemma two_le_pow_mul {M R : ℕ} (hR : 2 ≤ R) : 2 ≤ 2 ^ M * R :=
  le_trans hR (Nat.le_mul_of_pos_left R (pow_pos (by norm_num) M))

/-- **On rungs, a fall is a whole rung**: on a strictly increasing, unbounded ladder, if the stiffness is quantised on
it and falls within `M` doublings, a cell on the rung `k + 1` above `θ` is on the rung `k` after `M` doublings. -/
theorem rung_step {g : GaugeGroup} {L : ℕ → ℝ} (hL : StrictMono L) (hU : ∀ h : ℝ, ∃ k, h < L k)
    {θ : ℝ} {M : ℕ} (hQ : StiffOnRungsAt g L) (hF : StiffFlowsAt g θ M) {β : ℝ} (hβ : 0 ≤ β) {R : ℕ}
    (hR : 2 ≤ R) {k : ℕ} (hk : θ < L (k + 1)) (hs : StiffAt g β R (L (k + 1))) :
    StiffAt g β (2 ^ M * R) (L k) := by
  classical
  obtain ⟨h', hh', hs'⟩ := hF β hβ R hR (L (k + 1)) hk hs
  by_cases h0 : h' < L 0
  · exact stiffAt_mono hs' (le_trans h0.le (hL.monotone (Nat.zero_le k)))
  · have hex : ∃ n, h' < L n := hU h'
    have hnspec : h' < L (Nat.find hex) := Nat.find_spec hex
    have hn0 : Nat.find hex ≠ 0 := by
      intro hz
      rw [hz] at hnspec
      exact h0 hnspec
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hLj : L j ≤ h' := by
      exact not_lt.mp (Nat.find_min hex (show j < Nat.find hex by omega))
    have hj1 : h' < L (j + 1) := by
      rw [hj] at hnspec
      exact hnspec
    have hsj := hQ β hβ (2 ^ M * R) (two_le_pow_mul hR) h' j hLj hj1 hs'
    have hjk : j < k + 1 := hL.lt_iff_lt.mp (lt_of_le_of_lt hLj hh')
    exact stiffAt_mono hsj (hL.monotone (by omega))

/-- **Down the ladder**: from the rung `k`, at most `k` falls bring a cell to `θ`, within the factor `2^{M k}` of the
side, at every coupling. -/
theorem rung_descent {g : GaugeGroup} {L : ℕ → ℝ} (hL : StrictMono L) (hU : ∀ h : ℝ, ∃ k, h < L k)
    {θ : ℝ} {M : ℕ} (hb : L 0 ≤ θ) (hQ : StiffOnRungsAt g L) (hF : StiffFlowsAt g θ M) {β : ℝ} (hβ : 0 ≤ β) :
    ∀ k : ℕ, ∀ R : ℕ, 2 ≤ R → StiffAt g β R (L k) →
      ∃ R' : ℕ, R ≤ R' ∧ R' ≤ 2 ^ (M * k) * R ∧ StiffAt g β R' θ := by
  intro k
  induction k with
  | zero =>
    intro R _ hs
    exact ⟨R, le_rfl, by simp, stiffAt_mono hs hb⟩
  | succ k ih =>
    intro R hR hs
    by_cases hk : θ < L (k + 1)
    · obtain ⟨R', h2, h3, h4⟩ := ih (2 ^ M * R) (two_le_pow_mul hR) (rung_step hL hU hQ hF hβ hR hk hs)
      refine ⟨R', le_trans (Nat.le_mul_of_pos_left R (pow_pos (by norm_num) M)) h2, ?_, h4⟩
      calc R' ≤ 2 ^ (M * k) * (2 ^ M * R) := h3
        _ = 2 ^ (M * (k + 1)) * R := by ring
    · exact ⟨R, le_rfl, Nat.le_mul_of_pos_left R (pow_pos (by norm_num) _), stiffAt_mono hs (not_lt.mp hk)⟩

/-- **Quantised and pushed forward gives the iteration**: with no rate asked of the fall, the stiffness goes from any
`h₀` to `θ` within the factor `2^{M k}` of the side, `k` the first rung above `h₀`
(`ReferenceStiffness.IteratesFrom`). The uniform drop of P2 comes from the quantisation, not from a rate. -/
theorem iteratesFrom_of_rungs {g : GaugeGroup} {L : ℕ → ℝ} (hL : StrictMono L) (hU : ∀ h : ℝ, ∃ k, h < L k)
    {θ : ℝ} {M : ℕ} (hb : L 0 ≤ θ) (hQ : StiffOnRungsAt g L) (hF : StiffFlowsAt g θ M) (h₀ : ℝ) :
    ∃ M' : ℝ, 0 < M' ∧ IteratesFrom g h₀ θ M' := by
  obtain ⟨k, hk⟩ := hU h₀
  refine ⟨(2 : ℝ) ^ (M * k), by positivity, ?_⟩
  intro β hβ R hR hs
  obtain ⟨R', h1, h2, h3⟩ := rung_descent hL hU hb hQ hF hβ k R hR (stiffAt_mono hs hk.le)
  exact ⟨R', h1, by exact_mod_cast h2, h3⟩

/-- **The golden ladder**: rungs `θ φ^{4k}`, spaced by the factor `φ⁴` of one level of the squeeze. -/
def goldenLadder (θ : ℝ) (k : ℕ) : ℝ := θ * φ ^ (4 * k)

lemma one_lt_phi_four : (1 : ℝ) < φ ^ 4 := one_lt_pow₀ Real.one_lt_goldenRatio (by norm_num)

theorem goldenLadder_strictMono {θ : ℝ} (hθ : 0 < θ) : StrictMono (goldenLadder θ) := by
  intro a b hab
  unfold goldenLadder
  rw [pow_mul, pow_mul]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ one_lt_phi_four hab) hθ

theorem goldenLadder_unbounded {θ : ℝ} (hθ : 0 < θ) (h : ℝ) : ∃ k, h < goldenLadder θ k := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (h / θ) one_lt_phi_four
  refine ⟨k, ?_⟩
  unfold goldenLadder
  rw [pow_mul, mul_comm]
  exact (div_lt_iff₀ hθ).mp hk

theorem goldenLadder_zero (θ : ℝ) : goldenLadder θ 0 = θ := by simp [goldenLadder]

/-- **The `E₈` stiffness steps down the golden ladder**: the odds of the stiffness of an icosian raised `k` levels,
times the rung `φ^{4k}`, are the starting odds `perp/par` (`ErgoStiffness.stiffE_odds`,
`PlaquetteLevels.propagator_iterate`): read in the odds, the rungs of `E₈` are the golden ladder. -/
theorem e8_odds_golden (x : E8Block.Ico) (hp : 0 < E8Block.Ico.par x) (hq : 0 < E8Block.Ico.perp x) (k : ℕ) :
    ErgoStiffness.stiffE (E8Block.Ico.up^[k] x) / (1 - ErgoStiffness.stiffE (E8Block.Ico.up^[k] x)) *
        goldenLadder 1 k = E8Block.Ico.perp x / E8Block.Ico.par x := by
  rw [ErgoStiffness.stiffE_odds _ (CubeSkeleton.par_iter_pos x hp k) (CubeSkeleton.perp_iter_pos x hq k),
    PlaquetteLevels.propagator_iterate, goldenLadder, one_mul, mul_comm, ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ Real.goldenRatio_ne_zero, one_pow, one_mul]

/-- **Quantum gravity's rungs at every simple connected group (open)**: for every threshold `θ > 0`, a strictly
increasing unbounded ladder with its lowest rung at most `θ` on which the cells' stiffness is quantised, and a
number `M` of doublings within which every cell above `θ` falls. -/
def RungsConnected : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g → ∀ θ : ℝ, 0 < θ →
    ∃ (L : ℕ → ℝ) (M : ℕ), StrictMono L ∧ (∀ h : ℝ, ∃ k, h < L k) ∧ L 0 ≤ θ ∧
      StiffOnRungsAt g L ∧ StiffFlowsAt g θ M

/-- The iteration at the reference scale with P2 replaced by the rungs (P1 and P3 as in Part I). -/
theorem referenceIterationAt_of_rungs (hR : RungsConnected) (g : GaugeGroup) (hg : g.IsSimple)
    (hc : ConnectedGroup g) : ReferenceIterationAt g := by
  obtain ⟨θ, Y, K, hθ, hY, hD⟩ := decorrelation_connected g hg hc
  obtain ⟨L, M, hL, hU, hb, hQ, hF⟩ := hR g hg hc θ hθ
  exact ⟨θ, Y, K, hY, hD, fun h₀ => iteratesFrom_of_rungs hL hU hb hQ hF h₀, referenceCells_connected g hg hc⟩

/-- **The terminal at every simple connected group with P2 replaced by the rungs**: P1, the rungs, P3. -/
theorem jointExistenceWithGapConnected_of_rungs (hR : RungsConnected) : JointExistenceWithGapConnected :=
  fun g hg hc => jointExistenceWithGapAt_of_startAt g hg
    (startAt_of_familyScaleAt g (familyScaleAt_of_reference (referenceIterationAt_of_rungs hR g hg hc)))

/-- **The terminal with P2 replaced by the rungs**, and P4 for the groups with several components. -/
theorem jointExistenceWithGap_of_rungs (hR : RungsConnected) : JointExistenceWithGap :=
  jointExistenceWithGap_iff.mpr fun g hg => by
    by_cases hc : ConnectedGroup g
    · exact jointExistenceWithGapConnected_of_rungs hR g hg hc
    · exact components g hg hc

end rungs

/-! ## Part VIII: what the attempts found (Tom: "try a bunch of shit") -/

section attempts

open scoped Topology
open Filter SurfaceGravity

/-- **One ladder for every coupling needs the stiffness to jump** (an obstruction to `StiffOnRungsAt`): if at some side
the least bound `s β` of the cells' stiffness is continuous in the coupling on `[β₀, β₁]` and passes from at most the
lowest rung to above the next, the quantisation fails: at some coupling between, `s β` sits strictly between the two
rungs. -/
theorem not_onRungs_of_continuous {g : GaugeGroup} {L : ℕ → ℝ} (hL : StrictMono L) {R : ℕ} (hR : 2 ≤ R)
    (s : ℝ → ℝ) (hs : ∀ β, 0 ≤ β → ∀ h, StiffAt g β R h ↔ s β ≤ h) {β₀ β₁ : ℝ} (h0 : 0 ≤ β₀) (h01 : β₀ ≤ β₁)
    (hcont : ContinuousOn s (Set.Icc β₀ β₁)) (hlo : s β₀ ≤ L 0) (hhi : L 1 < s β₁) : ¬ StiffOnRungsAt g L := by
  intro hQ
  have hL01 : L 0 < L 1 := hL (by norm_num)
  have hmid : (L 0 + L 1) / 2 ∈ Set.Icc (s β₀) (s β₁) := ⟨by linarith, by linarith⟩
  obtain ⟨β, hβ, hsβ⟩ := intermediate_value_Icc h01 hcont hmid
  have hβ0 : 0 ≤ β := le_trans h0 hβ.1
  have hst : StiffAt g β R (s β) := (hs β hβ0 _).mpr le_rfl
  have hq := hQ β hβ0 R hR (s β) 0 (by rw [hsβ]; linarith) (by rw [hsβ, zero_add]; linarith) hst
  have h2 := (hs β hβ0 _).mp hq
  rw [hsβ] at h2
  linarith

/-- `p − c log p → ∞`. -/
lemma tendsto_sub_log {c : ℝ} (hc : 0 ≤ c) : Tendsto (fun p : ℝ => p - c * Real.log p) atTop atTop := by
  have hε : (0 : ℝ) < 1 / (2 * (c + 1)) := by positivity
  have hb := Real.isLittleO_log_id_atTop.bound hε
  have hlow : ∀ᶠ p in atTop, p / 2 ≤ p - c * Real.log p := by
    filter_upwards [hb, eventually_ge_atTop (1 : ℝ)] with p hp hp1
    have hlog0 : 0 ≤ Real.log p := Real.log_nonneg hp1
    simp only [id, Real.norm_eq_abs, abs_of_nonneg hlog0, abs_of_nonneg (show (0 : ℝ) ≤ p by linarith)] at hp
    have h1 : c * Real.log p ≤ c * (1 / (2 * (c + 1)) * p) := mul_le_mul_of_nonneg_left hp hc
    have h2 : c * (1 / (2 * (c + 1)) * p) = (c / (c + 1)) * (p / 2) := by field_simp
    have h3 : c / (c + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have h4 : (c / (c + 1)) * (p / 2) ≤ p / 2 := by nlinarith
    linarith
  exact tendsto_atTop_mono' atTop hlow (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))

/-- **The count of states at a period growing like the logarithm of the volume (open)**: their tori grow in physical
units, and for some `K`, `L₀` and `c ≥ 0`, at all large lattices, the excited weight of their time transfer spectra
at a period `N₀` of physical length at most `L₀ + c log(physical side)` is at most `K`. It asks less than
`FamilyBelowHagedorn` (`belowHagedornLog_of_belowHagedorn`), whose fixed window is very likely false at growing
volume: at a fixed temperature the excited weight grows with the volume, since the free energy is extensive. A
window of order `log(volume)/m` is what a gas of excitations of mass `m` needs, and the period of the torus, linear in
its side, still beats it. -/
def FamilyBelowHagedornLog : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      Tendsto (fun x => VortexDecay.physSide C x) o.fuse atTop ∧
      ∃ K L₀ c : ℝ, 0 ≤ c ∧ ∀ᶠ x in o.fuse, ∃ N₀ : ℕ, 0 < N₀ ∧ N₀ ≤ ((C.side x.1 x.2 : ℕ+) : ℕ) ∧
        C.S.a x.1 * N₀ ≤ L₀ + c * Real.log (VortexDecay.physSide C x) ∧
        SliceEntropy g.core (C.beta x.1 x.2) (C.side x.1 x.2) N₀ K

theorem belowHagedornLog_of_belowHagedorn (h : FamilyBelowHagedorn) : FamilyBelowHagedornLog := by
  intro g hg C hm o S F
  obtain ⟨hgrow, K, L₀, hK⟩ := h g hg C hm o S F
  refine ⟨hgrow, K, L₀, 0, le_rfl, ?_⟩
  filter_upwards [hK] with x ⟨N₀, h1, h2, h3, h4⟩
  exact ⟨N₀, h1, h2, by simpa using h3, h4⟩

/-- **The thermal input from the logarithmic window**: the velocity floor and the count at a period of physical length
`L₀ + c log(side)` make the time defect at the torus's own period vanish. -/
theorem familyPeriodDefect_of_thermoLog (hV : FamilySliceVelocityInput) (hH : FamilyBelowHagedornLog) :
    FamilyPeriodDefect := by
  intro g hg C hm o S F ε hε
  obtain ⟨Δ, hΔ, hfv⟩ := hV g hg C hm o S F
  obtain ⟨hgrow, K, L₀, c, hc, hK⟩ := hH g hg C hm o S F
  have hT : ∀ᶠ x in o.fuse, 2 * |K| * Real.exp (-(Δ * ((VortexDecay.physSide C x -
      c * Real.log (VortexDecay.physSide C x)) + -L₀))) < ε := by
    have h1 := (tendsto_atTop_add_const_right _ (-L₀) ((tendsto_sub_log hc).comp hgrow)).const_mul_atTop hΔ
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (2 * |K|)
    rw [mul_zero] at h2
    exact h2.eventually (gt_mem_nhds hε)
  filter_upwards [hfv, hK, hT] with x hx1 hx2 hx3
  obtain ⟨N₀, hN₀, hN₀s, hL, hent⟩ := hx2
  have hd := defect_le_thermal (TimeDefectRoute.beta_nonneg hm x.1 x.2) hN₀ hN₀s hx1 hent
  have hcast : (((((C.side x.1 x.2 : ℕ+) : ℕ) - N₀ : ℕ)) : ℝ) = (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) - N₀ := by
    rw [Nat.cast_sub hN₀s]
  rw [hcast] at hd
  have hexp : Real.exp (-(Δ * C.S.a x.1 * ((((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) - N₀)))
      ≤ Real.exp (-(Δ * ((VortexDecay.physSide C x - c * Real.log (VortexDecay.physSide C x)) + -L₀))) := by
    apply Real.exp_le_exp.mpr
    unfold VortexDecay.physSide at hL ⊢
    nlinarith
  have hK' : 2 * K * Real.exp (-(Δ * C.S.a x.1 * ((((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) - N₀)))
      ≤ 2 * |K| * Real.exp (-(Δ * ((VortexDecay.physSide C x - c * Real.log (VortexDecay.physSide C x)) + -L₀))) := by
    have e1 := Real.exp_pos (-(Δ * C.S.a x.1 * ((((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) - N₀)))
    have hk := le_abs_self K
    have hk0 := abs_nonneg K
    nlinarith
  unfold periodDefect
  exact lt_of_le_of_lt (hd.trans hK') hx3

/-- **The light-cone door with the logarithmic window**: the velocity floor and `FamilyBelowHagedornLog`. -/
theorem jointExistenceWithGap_of_lightThermoLog (hV : FamilySliceVelocityInput) (hH : FamilyBelowHagedornLog) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_surfaceGravity hV
    (sliceTransferBridge_of_chessDefect (familyChessDefect_of_bound familyChessBound
      (familyPeriodDefect_of_thermoLog hV hH)))

end attempts

/-! ## Part IX: the Ricci-scaling door at the bottom rung -/

section flowdoor

/-- **Below `θ` the stiffness contracts by a fixed factor per doubling** (rh-lean's Ricci-scaling shape): at every
coupling and every side `R ≥ 2`, cells of stiffness `0 ≤ h ≤ θ` have, at twice the side, stiffness at most `e^{−δ} h`. -/
def StiffContractsBelowAt (g : GaugeGroup) (θ δ : ℝ) : Prop :=
  ∀ β : ℝ, 0 ≤ β → ∀ R : ℕ, 2 ≤ R → ∀ h : ℝ, 0 ≤ h → h ≤ θ → StiffAt g β R h →
    StiffAt g β (2 * R) (Real.exp (-δ) * h)

/-- **Along the doublings below `θ` the bounds are rh-lean's flow to `0`**: from stiffness `θ` at side `R`, stiffness
`flowFamily 0 θ δ k = e^{−kδ} θ` at side `2^k R`. -/
theorem stiff_flow_below {g : GaugeGroup} {θ δ : ℝ} (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (hcon : StiffContractsBelowAt g θ δ)
    {β : ℝ} (hβ : 0 ≤ β) {R : ℕ} (hR : 2 ≤ R) (hs : StiffAt g β R θ) (k : ℕ) :
    StiffAt g β (2 ^ k * R) (RicciScaling.flowFamily 0 θ δ k) := by
  rw [RicciScaling.flowFamily_zero]
  have hr0 : 0 ≤ Real.exp (-δ) := (Real.exp_pos _).le
  have hr1 : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  induction k with
  | zero => simpa using hs
  | succ k ih =>
    have h2 : 2 ≤ 2 ^ k * R := le_trans hR (Nat.le_mul_of_pos_left R (pow_pos (by norm_num) k))
    have hb0 : 0 ≤ Real.exp (-δ) ^ k * θ := mul_nonneg (pow_nonneg hr0 k) hθ
    have hbθ : Real.exp (-δ) ^ k * θ ≤ θ := mul_le_of_le_one_left hθ (pow_le_one₀ hr0 hr1)
    have hstep := hcon β hβ (2 ^ k * R) h2 _ hb0 hbθ ih
    have e : 2 ^ (k + 1) * R = 2 * (2 ^ k * R) := by ring
    rw [e]
    refine stiffAt_mono hstep (le_of_eq ?_)
    ring

/-- **The core pair gives the contraction**: below `θ < 4`, doubling like the core pair (`h ↦ 2 log cosh(h/2)`, at most
`h²/4`) multiplies the stiffness by at most `θ/4 = e^{−log(4/θ)}`. -/
theorem contractsBelow_of_corePair {g : GaugeGroup} {θ : ℝ} (hθ0 : 0 < θ) (hθ4 : θ < 4) (hB : StiffCorePairAt g θ) :
    0 < Real.log (4 / θ) ∧ StiffContractsBelowAt g θ (Real.log (4 / θ)) := by
  refine ⟨Real.log_pos ((one_lt_div hθ0).mpr hθ4), fun β hβ R hR h hh0 hhθ hs => ?_⟩
  refine stiffAt_mono (hB β hβ R hR h hh0 hhθ hs) ?_
  have he : Real.exp (-Real.log (4 / θ)) = θ / 4 := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  rw [he]
  calc 2 * Real.log (Real.cosh (h / 2)) ≤ h ^ 2 / 4 := pair_double_le_sq h
    _ ≤ θ / 4 * h := by nlinarith

/-- **P2 at one threshold and the contraction below it give the iteration to every threshold**: from stiffness `h₀`,
within a fixed factor of the side, stiffness `θ`, for every `θ > 0`. P2 brings the cell to `θ₁`
(`iteratesFrom_of_oneDoubling`); `j` more doublings bring it to `e^{−jδ₂} θ₁ < θ` (`stiff_flow_below`). -/
theorem iteratesFrom_of_flowDoor {g : GaugeGroup} {θ₁ δ₁ δ₂ : ℝ} (hθ₁ : 0 < θ₁) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hone : OneDoublingAt g θ₁ δ₁) (hcon : StiffContractsBelowAt g θ₁ δ₂) {θ : ℝ} (hθ : 0 < θ) (h₀ : ℝ) :
    ∃ M : ℝ, 0 < M ∧ IteratesFrom g h₀ θ M := by
  obtain ⟨M₁, hM₁, hit⟩ := iteratesFrom_of_oneDoubling hδ₁ hone h₀
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos hθ hθ₁) (Real.exp_lt_one_iff.mpr (by linarith : -δ₂ < 0))
  refine ⟨(2 : ℝ) ^ j * M₁, by positivity, ?_⟩
  intro β hβ R hR hs
  obtain ⟨R', hRR', hR'M, hs'⟩ := hit β hβ R hR hs
  have hR'2 : 2 ≤ R' := le_trans hR hRR'
  have hflow := stiff_flow_below hθ₁.le hδ₂.le hcon hβ hR'2 hs' j
  rw [RicciScaling.flowFamily_zero] at hflow
  refine ⟨2 ^ j * R', le_trans hRR' (Nat.le_mul_of_pos_left R' (pow_pos (by norm_num) j)), ?_, ?_⟩
  · push_cast
    calc (2 : ℝ) ^ j * R' ≤ 2 ^ j * (M₁ * R) := by gcongr
      _ = 2 ^ j * M₁ * R := by ring
  · refine stiffAt_mono hflow ?_
    have := (lt_div_iff₀ hθ₁).mp hj
    linarith

/-- **The flow door at every simple connected group (open)**: P2 at one threshold `θ₁`, and below `θ₁` the stiffness
contracts by a fixed factor per doubling. -/
def FlowDoorConnected : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g →
    ∃ θ₁ δ₁ δ₂ : ℝ, 0 < θ₁ ∧ 0 < δ₁ ∧ 0 < δ₂ ∧ OneDoublingAt g θ₁ δ₁ ∧ StiffContractsBelowAt g θ₁ δ₂

/-- **The flow above and the core pair below give the flow door** at a simple group: `StiffFollowsFlowAt g c θ`
(`c > 0`) and `StiffCorePairAt g θ` (`0 < θ < 4`), the two inputs of `flow_then_core`. -/
theorem flowDoorAt_of_flowCore {g : GaugeGroup} (hg : g.IsSimple) {c θ : ℝ} (hc : 0 < c) (hθ0 : 0 < θ)
    (hθ4 : θ < 4) (hA : StiffFollowsFlowAt g c θ) (hB : StiffCorePairAt g θ) :
    ∃ θ₁ δ₁ δ₂ : ℝ, 0 < θ₁ ∧ 0 < δ₁ ∧ 0 < δ₂ ∧ OneDoublingAt g θ₁ δ₁ ∧ StiffContractsBelowAt g θ₁ δ₂ := by
  obtain ⟨hpos, hcon⟩ := contractsBelow_of_corePair hθ0 hθ4 hB
  exact ⟨θ, _, _, hθ0, flowStep_pos hg hc, hpos, oneDoubling_of_followsFlow hA, hcon⟩

/-- The iteration at the reference scale with P2 replaced by the flow door (P1 and P3 as in Part I). -/
theorem referenceIterationAt_of_flowDoor (hF : FlowDoorConnected) (g : GaugeGroup) (hg : g.IsSimple)
    (hc : ConnectedGroup g) : ReferenceIterationAt g := by
  obtain ⟨θ, Y, K, hθ, hY, hD⟩ := decorrelation_connected g hg hc
  obtain ⟨θ₁, δ₁, δ₂, hθ₁, hδ₁, hδ₂, hone, hcon⟩ := hF g hg hc
  exact ⟨θ, Y, K, hY, hD, fun h₀ => iteratesFrom_of_flowDoor hθ₁ hδ₁ hδ₂ hone hcon hθ h₀,
    referenceCells_connected g hg hc⟩

/-- **The terminal at every simple connected group with P2 replaced by the flow door**: P1, the flow door, P3. -/
theorem jointExistenceWithGapConnected_of_flowDoor (hF : FlowDoorConnected) : JointExistenceWithGapConnected :=
  fun g hg hc => jointExistenceWithGapAt_of_startAt g hg
    (startAt_of_familyScaleAt g (familyScaleAt_of_reference (referenceIterationAt_of_flowDoor hF g hg hc)))

/-- **The terminal with P2 replaced by the flow door**, and P4 for the groups with several components. -/
theorem jointExistenceWithGap_of_flowDoor (hF : FlowDoorConnected) : JointExistenceWithGap :=
  jointExistenceWithGap_iff.mpr fun g hg => by
    by_cases hc : ConnectedGroup g
    · exact jointExistenceWithGapConnected_of_flowDoor hF g hg hc
    · exact components g hg hc

end flowdoor


end

end ProofPath

end YangMills
