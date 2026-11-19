# The dual ℤ/2 start at strong coupling — plan (2026-11-19)

Tom: "prove both" (the door from a twist-kept start, and the dual ℤ/2 start); chose "Do it here" for this one.

## The statement

`TwistKept.twistKept_defect_le`: the twist-kept ℤ/2 defect is at most `dDual(n) + Peierls(n)`, with
`dDual(n) = log Zs(n, r) − log Zs(2n, r)/16`, `r = (1 − y)/(1 + y)`. By `Z2Vacua.closedSum_eq`, `card_kerT_d2_eq`,
`card_kerM_d2`: `Zs(n, r) = 2^{−2V} (1 + r)^{6V} closedSum(n, y)`, so `dDual(n)` is exactly the doubling defect of
`closedSum(n, y) = Σ_{ω : d2 ω = 0} y^{|ω|}` (the extensive factors cancel). Target:
`log closedSum(n, y) − log closedSum(2n, y)/16 ≤ K n⁴ (c y)^{n/2}` (or any `e^{−c n}` form) for small `y`.

## Why not a slice gap

`TripleJoin.defect_le_of_sliceGap` bounds a time defect at fixed slice with the constant `e^{defect(1)}`, extensive
in the slice volume; it cannot give the cube defect's decay. A corridor/gluing comparison of `closedSum(2n)` with
`closedSum(n)^16` leaves surface-order errors `O(n³ y⁶)`. The decay needs translation invariance: only clusters that
wrap the torus survive in the defect.

## The tool found in their library

`YM/Push/ABSOLUTE_SUMS/` (namespaces `YM.Push.AbsoluteSums.{Gas, Ursell, Clusters, FiniteLog, Log, Omissions, Forest}`):
a hard-core polymer gas with Ursell coefficients. `Log.price_log`: for labels `ι`, supports `X : ι → Support n`,
conflict `R` (`Gas.Hard R`, `Clusters.Tests R X`: conflicts meet), and `Forest.Ready X B (‖w‖) a γ δ q`
(a Kotecký–Preiss-type hit condition with cover penalty), `log (total R w) = logSum R w`, both absolutely summable,
`total = Σ' separated sets Π w`, `logSum = Σ' clusters term`. Tail bounds: `Clusters.cluster_tail`, `log_hit_tail`.

## Route

1. **Polymers.** `ι` = connected closed supports of plaquette fields on `T_n` (Adj: share a cube; `Z2Peierls.comp`,
   `comp_closed`). Weight `y^{|γ|}`. Conflict: overlap or adjacency. Support `X γ` = sites of the cubes containing
   faces of `γ` (adjacency ⇒ supports meet). Show `closedSum(n, y) = total R w` (closed fields ↔ separated sets of
   connected closed polymers: components of a closed field are closed and pairwise non-adjacent; a separated set sums
   to a closed field).
2. **Ready.** For `y` small: per-site hit sums with the cover penalty, from `Z2Animals.card_conn_le`
   (`486^{2(k−1)}` connected sets of `k` faces through a face).
3. **Log.** `price_log` on `T_n` and `T_{2n}`.
4. **Covering.** `π : T_{2n} → T_n` (coordinates mod `n`). A cluster on `T_{2n}` whose union lies in a box of side
   `< n` projects injectively to a cluster on `T_n` with the same term; each such cluster on `T_n` has exactly 16
   lifts. So `logSum(T_n) − logSum(T_{2n})/16 = Σ_{large on T_n} − (1/16) Σ_{large on T_{2n}}`, "large" = union not
   in a box of side `< n` (cover number `≥ n/B`), bounded by the tail estimates.
5. **Join.** `dDual(n) ≤ …` into `TwistKept`/`TwistProduct`: the twist-kept start at `SO(3) × ℤ/2` reduces to the
   start of `SO(3) ⊕ 1₄`.

## Then

The door from a twist-kept start: line A's chain uses the plain torus; a sector version of the chain (transfer operator
on the centre-invariant states) — read `PenaltyOne`, `BoxDoor`, `ChessBound` first.

## Tom's reading for the door (2026-11-19)

"triple is miller planes hamming code"; asked which triple: "all of it, its the 3 colour plane". The three planes
through the time axis (`TwistKept.tsTwist`, `Z2FluxFano.timeTwists`, `TwistFano`'s colour star at `j = 0`) are the
three-colour plane; `ZK` (zero flux through them) is the colour-neutral sector. For the door: the gap is needed only on
colour-neutral (centre-invariant) states, which is what local gauge-invariant observables generate.
