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

## Steps 2–3 done (commit 1857a5f63)

`ClosedGasReady`: `polySupp` (radius-one halo of base sites), `sep_adj`, `tests`, `coverNumber_le` (≤ 81|γ|), `hit`
(≤ 972 y e^{81c} per site), `ready` (radius 0, δ = 1, `486² y e^{81(a+1)} ≤ 1/2`), **`log_closedSum`**:
`log closedSum n y = Gas.logSum (Clash n) (wPoly n y)`.

## Step 4, concretely

`Gas.logSum R w = ∑' z : Clusters ι, Gas.term R w z`, `Clusters ι = Σ m, (Option (Fin m) → ι)`,
`term z = coefficient R z.2 · ∏ w (z.2 i) / (z.1+1)!` (`FiniteLog.lean`). Tail tools (`Clusters.lean`, namespace
`YM.Push.AbsoluteSums.Ursell`): `charge X B w a i = w i · currency B a (X i)`, `currency B a Y = e^{a·coverNumber B Y}`,
`cluster_at`/`cluster_tail` (rooted at a marked set `Q`, length ≥ m: budget `b q^m (1−q)⁻¹`), `connected_pay`
(nonzero coefficient ⇒ `currency (unionOf X z) ≤ ∏ currency (X (z i))`), `pay_cover`, `log_hit_tail`.
Sub-steps:
4a. `proj : Face (Per (2n)) → Face (Per n)` (coordinates cast `ZMod (2n) → ZMod n`, same type). On a set of faces whose
    base sites lie within separation `< n/4` of one site, `proj` is injective and preserves `Adj` both ways and the
    closedness of indicators (cubes near the set map bijectively).
4b. "Small" cluster: `unionOf polySupp z` has fewer than `n/4` sites (connected union ⇒ inside such a ball). Small
    clusters on `T_{2n}` ↦ clusters on `T_n` (`proj` on each polymer) with the same term; each small cluster on `T_n`
    has exactly 16 lifts (the 16 preimages of a base site, then unique continuation).
4c. Large clusters: union with `≥ n/4` sites ⇒ `coverNumber 0 (union) ≥ n/4` ⇒ by `connected_pay` and the budgets,
    `∑_{large, rooted at a site} |term| ≤ γ e^{−a n/4} (1−q)⁻¹`; summed over the `V` sites of the torus.
4d. `log closedSum n − log closedSum (2n)/16 = Σ_{large,n} − (1/16) Σ_{large,2n}`, so
    `|dDual(n)| ≤ 2 n⁴ K e^{−a n/4}`. Then into `TwistKept`/`TwistProduct`.

## Step 4, refined (avoid counting lifts)

`Site n = Four (Per n)`, `Per n = ZMod n.val`; `π : Site (2n) → Site n` the coordinatewise `ZMod.castHom` (an additive
group hom with `π (e i) = e i`), on faces `(x, q) ↦ (π x, q)`. Write each cluster's term as
`term z = Σ_{x ∈ union z} term z / |union z|`, so `Σ_{small z on T_m} term z = Σ_{x ∈ Site m} R_m(x)`,
`R_m(x) = Σ_{small z, x ∈ union z} term z / |union z|`. For `x ∈ Site (2n)`: `π` restricted to the ball of radius
`< n/2` about `x` is a bijection onto the ball about `π x` that preserves `Adj`, `d2`-closedness, `Clash`, sizes; so
small clusters through `x` (union of `< n/4` sites, hence inside the ball) correspond to small clusters through `π x`
with the same term: `R_{2n}(x) = R_n(π x)`. Each fibre of `π` has 16 points, so
`Σ_{x ∈ Site (2n)} R_{2n}(x) = 16 Σ_{y ∈ Site n} R_n(y)`. Lemmas to write: `pi_ball_inj` (separation `< n` and equal
image ⇒ equal), `pi_ball_surj`, `pi_adj`, `pi_closed`, `pi_clash`, `card_fibre`; then the cluster bijection.

## Step 4a progress (uncommitted, compiles in the LSP)

`YMGap/TorusCover.lean` (namespace `YangMills.TorusCover`): `two_val`, `two_dvd`, `projC` (`ZMod.castHom`), `proj`
(`Site (2n) →+ Site n`), `proj_apply`, `projC_intCast`, `proj_zero_of_small`, **`proj_inj`** (separation `< n`, equal
images ⇒ equal), `proj_e`, `liftV` (centred lift `d i ↦ ((d i).valMinAbs : ZMod 2n)`), `proj_liftV`,
`valMinAbs_liftV` (so `pdist (liftV d) = pdist d`). Next: `liftAt x̃ y = x̃ + liftV (y − π x̃)` (inverse on the ball),
faces `(x, q) ↦ (π x, q)`, `Adj`/`d2`/closedness/`Clash` preserved inside a ball of radius `< n/8`, then the
cluster bijection (restrict to clusters with nonzero coefficient: their union is linked, by `Tests` and the connected
conflict graph, hence inside a ball once it has `< n/8` sites; `pot R (π ∘ z) = pot R z` ⇒ same coefficient).
Small `n` (below a threshold `N₀`): `dDual(n) ≤ log closedSum n ≤ 6 n⁴ y` (all subsets), absorbed in the constant.
* (later, uncommitted) `TorusCover`: `projF`, `projQ`, **`d2_proj`** (sep + 1 < n), `sep_of_d2`, `projF_inj`,
  **`adj_proj`** (n > 4), `liftF`, `projF_liftF`, **`adj_lift`** (n > 4). Next: closedness of `projF '' γ` and of the
  lifted set for a polymer whose bases lie within `r` of a site (`2r + 2 < n`), polymers down/up (`projPoly`,
  `liftPoly`), `Clash` both ways, then clusters.

## Step 4b/4c design, final (after commit a010cb5d6)

* `near x r γ := ∀ p ∈ γ.1, separation x p.1 ≤ r`. `projPoly` (image under `projF`; nonempty, `Conn` via `adj_proj`,
  closed via `closed_proj`) and `liftPoly` (image under `liftS x`; `Conn` via `adj_lift` plus `liftF p b = liftS x b`
  by `proj_inj`, closed via `closed_lift`), inverse to each other for near polymers, sizes kept. `Clash` both ways
  for polymers near `x` (shared face via `projF_inj`; adjacency via `adj_proj`/`adj_lift`).
* **Root at faces, not sites** (avoids the halo under `proj`): `F z` = union of the face sets of a cluster's polymers;
  `term z = Σ_{f ∈ F z} term z / |F z|`. `ρ_z = (1/|F z|) Σ_{f ∈ F z} [∀ i, near f.1 r (z i)] ∈ [0, 1]`;
  `Σ_z term z = Σ_f R_m(f) + Σ_z (1 − ρ_z) term z`, `R_m(f) = Σ_{z : f ∈ F z, ∀ i, near f.1 r (z i)} term z/|F z|`.
  Through the covering `R_{2n}(f) = R_n(projF f)` (cluster bijection componentwise; `F` maps bijectively; `pot` and so
  the coefficient kept), and each fibre of `projF` has 16 faces: `Σ_f R_{2n} = 16 Σ_f R_n`.
* Remainder: `1 − ρ_z > 0` ⇒ two faces of `F z` at base separation `> r`; nonzero coefficient ⇒ the union of supports
  is linked (Tests + connected conflict graph) ⇒ at least `r + 1` sites ⇒ `coverNumber 0 ≥ r + 1` (radius 0) ⇒ by
  `connected_pay`/`pay_cover` and the per-site budgets, `Σ_z |(1 − ρ_z) term z| ≤ V K e^{−a (r+1)}`. Take
  `r = ⌊n/4⌋ − 2`.

## Step 4b/4c tools located (after commit da31f9836)

* `Ursell.coefficient R z = mass (pot R z)`, `pot R z` = pairs `{i, j}` with `R (z i) (z j)` (`Ursell.lean`): equal
  conflict patterns ⇒ equal coefficient. `Gas.term R w z = coefficient R z.2 · ∏ w (z.2 i) / (z.1+1)!`.
* Remainder: **`Ursell.log_hit_tail ht h ha m x`**: `SumBudget (z ↦ if m ≤ z.1 ∧ x ∈ unionOf X z.2 then
  clusters R w z.2 · currency B a (unionOf X z.2) else 0) (γ q^m (1−q)⁻¹)`, `clusters R w z = |coefficient| ∏ w /(m+1)!`.
  With `m = 0`, `x = f.1`: for clusters through `f` that are not near `f`, `currency 0 a (union) ≥ e^{a(r+1)}` once
  `coverNumber 0 (union) ≥ r + 1`: radius-0 cover number ≥ size; the union is linked for a nonzero coefficient
  (`Forest.rooted_paths`: `Ac.chain` of meeting supports along a spanning tree, as in `Clusters.connected_pay`; each
  support linked, `ClosedGasReady.linked`); a linked set holding two sites at separation `d` has `≥ d + 1` sites
  (values of `separation x ·` along a chain change by ≤ 1). So `|B(f)| ≤ e^{−a(r+1)} γ (1−q)⁻¹`.
* Fibres of `projF`: 16 (surjective hom `proj`, `card (Site 2n) = 16 card (Site n)`).

## Step 4b clusters, part 1 (commit after da31f9836)

`TorusClusters`: `NearC`, `projClu`, `pot_projClu`, **`term_projClu`** (the Ursell term is kept). Remaining for the
dual start: (i) `liftClu` and the equivalence of near clusters (with the faces `F z` of a cluster carried bijectively);
(ii) the face-rooted decomposition of `Gas.logSum` (tsums; summability from `Gas.absolute` / `price_log`);
(iii) fibres of `projF` have 16 faces; (iv) the remainder via `Ursell.log_hit_tail` and linkedness; (v) the bound on
`dDual(n)`; (vi) the join into `TwistKept` / `TwistProduct`.
* `TorusClusters` (cont.): `liftClu`, `nearC_lift`, `nearC_proj`, `projClu_liftClu`, `liftClu_projClu`, `facesC`,
  `facesC_proj`, `facesC_near`, `card_facesC_proj`, `mem_facesC_proj`. Next module `ClusterReach`: union of supports
  linked for a nonzero coefficient (copy the spanning-tree lines of `Ursell.connected_pay`: `connectedGroups`,
  `belongs`, `Breadth.build`, `Graph.sprouts`, `spanned`, then `Trees.rooted_paths` gives `Ac.chain (installed ..)`;
  `unionOf X z = overall X (X (z none)) (z ∘ some)`), `card_ge_sep` (a linked set holding `a, b` has
  `≥ separation a b + 1` sites), `coverNumber 0 X ≥ |X|` (`coverNumber_realized`, `halo_zero`).
* Note: `graph.py` stops while another session's uncommitted `YMGap/OddFromEven.lean` has no compiled output; the
  TorusClusters commits did not regenerate the dag graph (regenerate once that module is compiled or committed).

## Step 4 done and joined (2026-11-19, `DualStart`)

`share` (one definition for every share: the earlier `if P z` with an arbitrary `P` against the `if` of a specific
condition timed out in `whnf` on the decidability instances), `logSum_split`, `nearEquiv`, `anear_proj`, `card_fibre`,
`sum_projF`, `sum_anear_double`, `bfar_le`, **`closedSum_defect_le`**, `Zs_dual_eq`, **`dDual_eq`**,
`twistKept_defect_le_dual` / `_ge_dual`, `twistKeptDefect₂_le_dual` / `_ge_dual`. Receipt `axioms.out` (standard).
Logs: `check_split.log`, `check_near.log`, `check_join.log`, `olean.log`. Next on this thread: the door from a
twist-kept start (read `PenaltyOne`, `BoxDoor`, `ChessBound` first; Tom's colour-plane reading above).
