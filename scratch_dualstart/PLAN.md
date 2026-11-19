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

## Progress and design decisions (2026-11-19)

* **Step 1 done** (commit e6d66feb0): `ClosedGas.closedSum_eq_gas`, `Poly`, `Clash`, `clash_hard`, `wPoly`.
* **Step 2 design (Ready).** Their API: `Support n = Finset (Site n)`; `coverNumber M X` = least number of `M`-balls
  (`halo M D`) with a union connected by `separation ≤ 1` steps covering `X` (`YM/Lattice/Support.lean`);
  `Ac.Hit X M f a γ` (`YM/Ac/Tree.lean`): per site `x`, `SumBudget (i ↦ if x ∈ X i then f i · e^{a · coverNumber M (X i)})
  γ`; `Forest.Ready X B w a γ δ q := 0 < γ ∧ 0 < δ ∧ degreePrice B γ δ ≤ q ∧ q < 1 ∧ w ≥ 0 ∧ Ac.Hit X B w (a + δ) γ`,
  `degreePrice B γ δ = 4 (2B+1)⁴ γ/δ` (`Weigh.lean`); `Clusters.Tests R X := R i j → Ac.meets X j (X i)` (supports meet).
  Choose **`B = 0`**: `halo 0 X = X` (separation `0` iff equal), so `coverNumber 0 X ≤ |X|` when `X` is linked by
  `separation ≤ 1` steps, and `coverNumber 0 X ≥ |X|` always. Supports: **`X γ = {p.1 + o : p ∈ γ, o ∈ {0,1}⁴}`** (the
  corners of the unit hypercube at each face's base site). Adjacent faces (`Z2Peierls.adj_nb`: offsets in `{−1,0,1}⁴`)
  have corner sets that meet; a connected polymer has a linked corner set, `|X γ| ≤ 16|γ|`. Hit: polymers with
  `x ∈ X γ` contain a face based in `x − {0,1}⁴` (96 faces), then `Z2Animals.card_conn_le` (`486^{2(k−1)}` connected sets of
  `k` faces through a face): the per-site sum is `≤ (96/486²) Σ_{k≥6} (486² y e^{16(a+δ)})^k`.
* **Step 4 design.** "Large" cluster: union of supports with `≥ n/2` sites (with `B = 0` the cover number is at least
  the number of sites), weighted by `e^{−a·cover}` in the tail bounds; a cluster with fewer sites lies in a box of side
  `< n/2` and projects injectively under `T_{2n} → T_n`.
