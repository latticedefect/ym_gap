# S5 against what we have: rh-lean, openai-math, and our own stiffness door (2026-11-23)

Tom, 2026-11-23: "I doubt you have looked at everything that could solve s5 .. challeng the assumptions"; "why are you
not modeling this an brinding it into the kernal.. again YOU ARE NOT sersiouly looking at rh-lean"; "or seriously
looking at what we have"; "not just that but all the dimensional stuff is in here". A reading and a model, not a
proof. Nothing here is in Lean yet.

## Read in full

* rh-lean `dag/YM_MAP.md`; intake `plans_2026-11-15/hecke_blocking`, `hecke_walk`; `plans_2026-11-19/heat_step`;
  `plans_2026-11-18/overlap_gap`.
* openai-math `overview.tex`, families 215 (planar O(n)), 265, 268, 270, 271, 282, 216; the paper
  `Exponential-decay-in-two-dimensional-classical-On-models` (`main.tex`, `rotation.tex`, `annulus.tex`; `clusters.tex`
  not yet).
* ours: `PenaltyOne.doublingDefect_eq_levelZero`, `StiffnessIteration` (header), `ProofPath` P1–P3, `CommutatorForm`
  (header), `FourthWard` (header), the spec (`ChallengeSpec.lean`, `PublicWilson.lean`).

## What they give S5

1. **The time defect is rh-lean's home/swap count.** `hecke_walk`: `(Tr Bᵏ)²` counts two walkers both coming home,
   `Tr B²ᵏ` counts them swapping homes, and `home_ge_swap` is `D ≥ 0`. Our defect `2 log Z(n) − log Z(2n)` is
   `log(home/swap)` for the transfer kernel. `cloud_forgets167` is S5's shape at level 167: one-step contraction `8/9`
   off the photon, and the walk forgets its start. Brought to the lattice, the same bound reads
   `D(n) ≤ 2 log(1 + Σ_{i≥1} r_iⁿ)`, with `Σ_{i≥1} r_i^{2t} = ∫ χ²(Pᵗ(a,·) ‖ π) dπ(a)` for the ground-state walk `P`.
   So S5 is mixing of the vacuum walk in half its period. The factor rh-lean carries, `M/m_s` (fixed at 15 states), is
   `e^{O(n³)}` on a torus: that is the volume obstruction, in rh-lean's own formula.
2. **Their kernel already carries the cutoff to level 0.** `History.partition_eq` (used in
   `PenaltyOne.doublingDefect_eq_levelZero`): each Wilson partition function at the cutoff is the integral of the
   level-0 effective density on the torus of spacing one, at `bar`. S5 is then a statement about level-0 densities at
   one fixed coupling, once the two volumes share their bare coupling (F6 of PLAN: not known for their families).
3. **openai-math family 215 is the two-dimensional twin of the whole problem.** It proves exponential decay for the 2D
   O(n) model, n ≥ 3, at every temperature, and constructs the massive continuum limit of O(3). It also gives the exact
   O(4) mass, `m(β) ~ 32 e^{π/4−1/2} √β e^{−πβ}`. O(4) spins live on S³ = SU(2). The engine:
   * the Ward identities of spatially varying rotations about two non-commuting axes, at fourth order, give the
     family inequality `R(Q, Q̄) ≤ K_rot(β) ‖T‖²_HS + β Σ min(…)`, uniform in the graph and in the pins;
   * on an annulus pinned at relative angle `t`, `R_t = −Z''/Z` is the twist stiffness. Modes with shell `r` weighted
     `r^{−3/2}` give the commutator response `λ_N ≥ ½ log N`, at cost `O(log N)`. So `R_t ≤ C_β/log N`, and
     `Z(π)/Z(0) ≥ 1 − C_β/log N` at every β;
   * the crossing probability of a sign cluster is exactly `1 − Z(π)/Z(0)`. Disjoint pinned annuli are independent,
     and coarse paths give exponential decay.
4. **Our ProofPath P1–P3 is that architecture, transcribed on 2026-11-18** (from the O(3) paper's stiffness iteration).
   * `StiffAt` is the twist stiffness of a pinned cell; P2 is the annulus bound; P3 is the cluster step.
   * The Ward identities are proved through fourth order: `CommutatorForm.ward_wedge`, `FourthWard.fourth_noncommuting`,
     `fourth_plane`. The gauge commutator of two link functions is their wedge at the plaquette's base corner,
     `½ (f ∧ h) [A, B]`.
   * The record left open the inequality on commutator forms, hence the gain: "in four dimensions the counterpart has
     to be re-derived".

## The model: where 4D differs from 2D

* **2D O(n).** The commutator signal `S(f, f̄)` and the twist directions `df` are both first order in the momentum.
  Over shells, the gain is `Σ r · r^{−3} · r = log N` and the Hilbert–Schmidt cost is `Σ_p r_p^{−2} = log N`. The cross
  terms `S(f_i, f_j)` become derivative-small by the gradient adjustment `S(f,g) ± ½ d(fg)`.
* **4D gauge, link tests.** The wedge signal is zeroth order: constant non-commuting potentials already make field
  strength, `F = [A, A]`.
  * With one common polarization `ε`, the unconjugated cross wedges vanish identically (`ε ∧ ε = 0`), so every cross
    term of the O(n) proof drops out.
  * If the twist directions were the exterior derivative `dF` (first order), the count would be gain
    `Σ r³ · r^{−4} = log N` and cost `log N`: the same log as in 2D, because 4D is the gauge field's marginal
    dimension.
  * But in the exact corner bookkeeping (`FourthWard`: `F₁ − F₄` at the base corner, `F₂`, `−F₃` at the other two),
    the twist directions are zeroth order component by component. Only their sum around the plaquette is `dF`. So
    the Hilbert–Schmidt cost is as large as the gain, and the bound gives nothing.
  * Collecting the corners at the base conjugates by partial holonomies: the covariant derivative `d_U F`. Its error
    `[log U, F]` is of order `g`, and it does not shrink with `N`.
* **So the 4D gain needs a background in which the links are smooth at the scale of the annulus.** That is what a
  renormalisation-group step supplies. Their kernel has an exact probability kernel from each level to the next, with
  bounds on the effective action at every level (P2 of PLAN §"their proof"). The model: run the O(n) annulus estimate
  on their level-m effective densities, where the field is small and smooth on blocks, instead of on the Wilson weight.
  This is untested. The first check is the cost of the covariant family on a smooth background, against `λ_N²`.

## The test (Tom: "Yes, test it")

**What it computes.** Deterministic quantities only: the family against three frozen backgrounds. The family
inequality itself is not tested under the measure.
* **The family:** link functions `c_p φ ε e^{iP·x}` along one su(2) axis, for `1 ≤ |p|∞ ≤ N`, on a 4D torus of side
  `L = 4N`. They share one polarization `ε = (e₁ + i e₂)/√2`.
* **The twist directions:** the four corner pieces of each plaquette, carried to the base point by the background, as
  in `FourthWard`.
* **The cost:** `‖G‖²_F`, where `G` is the Gram matrix of the twist directions, computed through the FFT of the corner
  correlations.
* **The figure of merit:** `Γ = λ² ‖h̃‖² / ‖G‖²_F`. It is the factor by which the family bound beats the trivial bound
  `R ≤ β ‖h̃‖²`, up to `K_rot` and `β`.
* **Structural facts used:** the unconjugated cross wedges vanish identically, since only links 1 and 4 enter the base
  word and `ε ∧ ε = 0`. The gain `λ = ½ Σ w_p` does not depend on the background.

**Checked.** On the trivial background, `G` is diagonal (off-diagonal share `2·10⁻¹⁶`). `Γ` equals the closed form to
every printed digit (`twist4d.py`).

**First run: the torus with nothing pinned (`twist4d.out`, `twist4d_opt.out`). The wrong target.**
* There, a uniform twist can be removed by constant non-commuting link shifts.
* The pure-gauge mode `p = (N, −N, 0, 0)`, whose polarization is parallel to `e^{iP} − 1`, carries the signal at zero
  cost (`Γ_opt ~ 10²⁸`).
* The O(n) paper pins its boundaries for this reason. The correct target is `StiffAt`'s: the uniform twist inside a
  pinned cell.

**The pinned cell (`twist4d_cell.py`, `twist4d_cell.out`).** Each link function carries a profile
`φ = Π cos²(π x_k/(4N))` that vanishes on the boundary layer. The target is `h̃ = φ²` on the (1,2) plaquettes.
`Γ_opt` uses the best weights for the diagonal cost, `Γ_opt = (‖h̃‖²/4) Σ_p 1/d_p²`.

| background | N = 2 | 4 | 6 | 8 | 10 | 12 |
|---|---|---|---|---|---|---|
| trivial | 0.091 | 0.152 | 0.196 | 0.229 | 0.254 | 0.275 |
| smooth (`2π/L` per link) | 0.029 | 0.062 | 0.108 | 0.144 | 0.157 | 0.186 |
| rough, `g = 0.05` | 0.088 | 0.136 | 0.164 | 0.179 | 0.188 | 0.193 |
| rough, `g = 0.1` | 0.079 | 0.107 | 0.116 | 0.120 | 0.121 | 0.122 |
| rough, `g = 0.2` | 0.060 | 0.061 | 0.060 | 0.060 | 0.059 | 0.058 |
| rough, `g = 0.4` | 0.033 | 0.026 | 0.024 | 0.022 | 0.022 | 0.021 |
| rough, `g = 0.8` | 0.018 | 0.012 | 0.010 | 0.009 | 0.009 | 0.009 |

* **Trivial and smooth backgrounds:** the gain grows like `log N`. On the trivial background `Γ_opt/H_N` rises from
  0.061 to 0.089.
* **Rough backgrounds (independent link noise `g`, a stand-in for lattice-scale fluctuation):** the gain is capped in
  `N`, and the cap rises as `g` falls. The cap holds for every choice of weights, because
  `‖G‖²_F ≥ Σ_p G_pp²`: the diagonal bounds the full `Γ` from above. The cap is where the first-order signal of a
  shell, `r/N`, meets the noise `g`.

**The off-diagonal terms (`twist4d_offdiag.out`, `twist4d_offdiag_N6.out`, `twist4d_shells.py`,
`twist4d_shells_N8.out`).**
* With the profile they are about 85% of the cost. The full-to-diagonal ratio, trivial background, N = 2 … 6:
  6.04, 6.52, 6.82, 7.05, 7.23.
* Shell by shell at N = 8, with 200 sampled rows, the factor `Σ_q |G_pq|²/G_pp²` is 5.2 at `r = 1`, from 12.5 to 13.9 on
  `r = 2 … 7`, and 11.0 on the edge shell.
* It is bounded: the profile couples a mode only to neighbours within distance 2. Every shell contributes about
  equally to the cost, so the ratio converges, and the log gain survives the full Gram matrix.

**Reading.**
* The O(n) log gain carries over to 4D gauge theory in the pinned cell, on backgrounds smooth at the cell's scale.
* On a background rough at the lattice scale, one cell gives a bounded improvement, not the decay. That is the shape of
  P2 as stated (`OneDoublingAt`: a fixed drop per doubling).
* For that to iterate, each level must be smooth at its own block scale. Their kernel's levels are such a sequence, at
  couplings with `g ≤ 1/√bar ≈ 1.2·10⁻³`.
* **Open, and now concrete:** the family inequality under the measure on such a level, and whether the levels compound
  the bounded drops into P2.

## The gauge family inequality: the gain is a gauge artifact for fixed tests (Tom: "Gauge family inequality")

**What the record has.** The family inequality of the O(n) proof (`rotation_family_bound`, in their Lean
`RotationInequality.lean`) is algebra over four inputs: the bilinear response, the paired fourth-order Ward
identity, the lower bound `fourth_family_lower`, and the cross bound `commutatorForm_bound`. The record carries it
over in two forms.
* **Two-sided twists** (`TwoSidedWard`, `MixedWard`, `CommutatorBound`). The record has `mixed_ward`,
  `mixed_paired`, `family_split`, `family_lower_of_mixed` and `comm_bound`; only Part 2 (`fourth_family_lower`) is
  missing. Constant twists are symmetries, as in O(n). But the tests are scalar functions on the links, so they count
  like spins in 4D. In 4D that counting gives an O(1) improvement over the trivial bound, not a log: the log is
  special to two dimensions for scalar tests.
* **Left twists** (`CornerTwist`, `FourthWard`). Link functions as 1-forms, the setting of the lab above. Its log
  gain used the cancellation of the four corner pieces, each carried to the base point by a holonomy close to 1.

**The test (`twist4d_gauge.py`, `twist4d_gauge.out`).** The trivial background after a Haar-random gauge
transformation, `U(x, k) = g(x) g(x + e_k)^{-1}`. It is the same physical configuration as `U = 1`.

| N | 2 | 3 | 4 | 6 | 8 | 10 |
|---|---|---|---|---|---|---|
| `Γ_opt`, trivial gauge | 0.091 | 0.124 | 0.152 | 0.196 | 0.229 | 0.254 |
| `Γ_opt`, random gauge | 0.0146 | 0.0116 | 0.0099 | 0.0085 | 0.0079 | 0.0075 |

**So the log gain of fixed test link functions is a property of the gauge, not of the configuration.**
* The family inequality is an estimate under the gauge-invariant measure. Its cost bounds are pointwise in the links:
  `secondResp_lower` sums the corners in absolute value.
* The measure cannot prefer a smooth gauge. Each corner sits in its own frame, the cancellation is lost, and the cost
  is zeroth order. **The direct transcription gives no gain at any coupling.** It may still be true, closing Part 2,
  but it would not give P2.

**What the gain needs.**
1. **Covariant tests**, link functions that rotate with the gauge, `F(U)(x, k) = Ad(frame_U(x)) f(x, k)`. Equivalently,
   a gauge fixed as a function of the configuration. A maximal-tree gauge is exact, with no Jacobian, but rough at the
   scale of the cell (`g √distance`). A smooth (Landau) gauge brings the Faddeev–Popov Jacobian into the Ward identity
   and is unique only in a small-field region.
2. **Suppression of the lattice-scale fluctuation** relative to the cell. Even in a perfect smooth gauge, the
   `rough, g` rows above cap the gain of one cell.

Both together are the gauge-fixed renormalisation group with small and large fields: Balaban's programme. It is not in
the record. Whether their kernel fixes a gauge at each level is the next thing to read.

## Their kernel, read for a gauge fixing (Tom: "Yes, read it")

Read in full: `YM/RG/Block.lean` (one step), `YM/RG/Patch.lean` (frames, predictors), `YM/RG/History.lean`
(calendar, levels, representation, `partition_eq`).

* **One step.** For each coarse site, a frame on its patch of radius `(J + 3) L` (`frames`). The connector of a coarse
  bond is that frame, times the transport along the straight path of length `L`, times the next frame inverse
  (`connector`). The coarse link is the block average (`best`, which minimises a weighted `bondCost`). The noise
  weight is `exp(−β · penalty · price(V Q⁻¹))` (`noise`).
* **The frames: a gauge fixing, in two branches.**
  * Small field (`usesMin`: every transport in the patch, in the axial frame from the centre, is within `frame_cut`
    of 1). The frame is the minimiser of `score(U, h)`, the average distance from 1 of `h_x · travel(x → y) · h_y⁻¹`,
    with `h(centre) = 1`: a Landau-type gauge on the patch. A unique minimiser is the proof obligation
    `Branches.frame_unique`, which their `Levels` carry.
  * Large field: an axial gauge, drawn uniformly from the tags whose axial cost is bounded by the face sum.
* **The levels are gauge invariant** (`BlockControl.gauge`). At level `m` the density is
  `exp(v · #sites − inChannels(β_m) − activities) · gas`, with activities below `hatCoupling^{11/5}` (`Conv.good`).
  `β_m ∈ [hatBeta_m / 2, 2 hatBeta_m]` and `hatBeta_m = bar + slope · scale m`. So every level from the cutoff down
  to level 0 is at weak coupling, `g_m ≤ 1/√bar ≈ 1.2 · 10⁻³`, and the RG stops at level 0, pinned at `bar`.

**What this means for the gauge family inequality.**
1. **Covariant frames exist, but only on a patch.** The tests can be `Ad(frame)`-covariant on cells of the patch's
   size.
2. **The constant of the family bound grows like `β²`.** In O(n), `K_rot(β) = 6β² + 4β^{3/2} + β`. Against the trivial
   bound `β ‖h̃‖²`, the family bound wins only when `Γ ≳ 6β`. In O(n) this is fine, since `log N` can be as large as
   needed; it is why their constants "deteriorate as β → ∞". It cannot be better than `β · const`, or the O(n)
   correlation length would stay bounded as `β → ∞`.
3. **In 4D the lattice-scale noise caps `Γ`.** In the pinned cell, `Γ_opt` saturates near `0.09 log(1/g)` for link
   noise `g` (the `rough, g` rows). At `g = 1/√bar` that is about 0.6, against the 4·10⁶ needed: short by six orders
   or more, even in a perfect smooth gauge.
   * The noise is irreducible: the plaquette holonomy itself fluctuates by `g`.
   * The O(n) proof has no such cap. Its twist direction `df` is first order whatever the spins do, and its costs are
     deterministic. A 1-form twist is first order only through corner cancellations that the plaquette field spoils.

**The structural point (a reading, not a theorem).**
* **Scalar tests:** first order intrinsically (two-sided twists), but they give the log only in two dimensions.
* **1-form tests:** give the log in four dimensions, but are first order only up to the plaquette noise `g`.

So in 4D the commutator mechanism acts only where `g` is of order one. That is strong coupling, where the cluster
expansion already works.

**The weak-to-strong passage has to come from the running itself.** Their kernel runs the coupling
(`Transfer: β_{m+1} − β_m = slope · log L + drift`) from the cutoff down to `bar` only. Continuing it below level 0,
through `g ~ 1`, with the small-field control kept, is the crossover: the same open core. The family inequality does
not shorten it.

## The comparison with the Ramanujan triple, tried (Tom: "Yes, try it")

**Read for it:** `SpectralTriple`, `TripleRatio`, `TripleJoin`, `KreinPencil`, and the docstrings of `ClassClock`,
`ClassCount`, `ClassField`, `LatticeClasses`, `HalfStepHaar`. PLAN rows Γ5, Γ12, M4, M5 and R3′.

**What the comparison has to deliver.**
* Γ5 is `ContractsAt V ℓ w` with `w = 2√q/(q+1)`: the transfer step at one physical time `ℓ`, off the vacuum, inside
  the Ramanujan bound (`KreinPencil`: pencil `≥ 0`, Krein index one, contraction of areas).
* Reflection positivity makes the Gram matrix `[[K, τ], [τ, V]]` positive, so `τ² ≤ K V`. With `V = ‖E_t u‖²`, the
  two-point function at doubled time, its decay `e^{−2Δt}` gives the three-point terms at the full rate `e^{−Δt}`
  (Tom, 2026-11-23, from the joint project `ym-2026-11`). Log-convexity of `t ↦ ⟨u, E_t u⟩` (the converter being
  ported into `YMGap/LogConvexGap.lean` by another session) turns a contraction at one time into the gap.
* So a comparison must give `ContractsAt` at one time, with a constant independent of the volume. That is the gap
  itself, not something weaker.

**What a comparison of Dirichlet forms can transfer.**
* A comparison `E_step(f) ≥ c · E_ref(f)` transfers a Poincaré constant only between walks with the same stationary
  measure, or comparable ones with explicit constants. In the triple, the stationary measure is the vacuum's `Ω²`.
* **The reference is the icosian Iwasawa tower, not the Brandt towers** (Tom, 2026-11-21: "now build the Iwasawa
  towers instead of brandt"; corrected here 2026-11-23 after "we're not using brandt class walks anymore should be
  the iwasawa towers"). It lives in `IcosianTower`, `IcosianEveryLevel`, PLAN B4ᵗ, and rh-lean's `icosian_tower`,
  `iwasawa_node` and `tower_doors`. It is the icosian algebra `(−1, −1)` over the layers of the cyclotomic
  `ℤ₅`-tower over `ℚ(√5)`.
  * **One structure.** It is totally definite and unramified at every finite place of every layer, and governed by
    finitely many invariants (`IwasawaZero`: the 5-part of the class number never grows, `μ = λ = ν = 0`; a `sorry`
    in `IcosianEveryLevel`). The Brandt towers had a new spectrum at each level.
  * **Ramanujan on every page.** Base-changed eigenvalues are inside `2√N(𝔭)` at every prime of every layer
    (`towerRungAt_sq_le`, from the every-level input `WeilEveryLevel`).
  * **Its pages form a projective system.** In rh-lean's `IcosianIwasawa`, page `n` is the icosian level `𝔭ⁿ⁺¹`, with
    degeneracy maps `page (n+1) → page n`, and the total mass of page `n` is `N𝔭ⁿ` times that of page 0
    (`totalMass_eq`). That is the shape of their RG kernel, whose `Transfer` pushes the density of level `m + 1` to
    level `m`.
  * **Up the cyclotomic tower the class walk stops limiting.** The contraction is `κ ≤ 4/N(𝔭) → 0` at the inert prime
    above 2, `N(𝔭) = 2^{2·5ⁿ}` (`kappa_le_four_div`). Beyond some layer the rate is the holonomy floor within a class
    (`exists_layer_rate_eq_floor`). So the tower removes the class part of the comparison, and what is left is the
    holonomy within a class.
* **The comparison against the tower, as a statement.**
  * Maps `Π_m` from the configurations of their level `m` to the classes of a page, intertwining their kernel's push
    with the tower's degeneracy maps, and carrying the level's vacuum to the page's masses.
  * The Ramanujan contraction of every page would then act on the class profiles of Yang–Mills observables at every
    level, uniformly in the volume.
  * In the record this is `ClassTimeInputTower` (a Ramanujan family at a layer's prime and a class model on it; open).
    The door is proved: `classTimeInput_of_tower`, `jointExistenceWithGap_of_classTimeTower`.
  * So the open input is consistency along two projective towers, not a comparison with a foreign stationary measure.
  * Still not in the record: no `Π_m` is constructed. Their `ℤ⁴` has one class (`oneClass_ramanujan`); the icosians
    carry the classes, as the `E₈` lattice in `ℍ ⊕ ℍ` (`E8Block`, `H4Fold`). The consistency of laws is proved only at
    `β = 0` (`HalfStepHaar.haarField`).
* **What is left inside a class: the holonomy, under the icosian half-steps on SU(2)** (`IcosianOperators`; the
  Lubotzky–Phillips–Sarnak operator over `ℤ[φ]`). Its gap is Ramanujan's.
  * The class profile contracts by the tower, but the fluctuation within a class does not
    (`ClassField.sqNorm_of_agree`), and up the tower this part limits everything.
  * Per link, the kinetic step dominates the half-step walk with a constant of order `1/β`, uniformly in the volume by
    tensorization: the free gap, the letter `1 − O(1/β)` of `RepLetter`.
  * Its stationary measure is the Haar product. The vacuum `Ω²` of `D · kin · D` is not comparable to it uniformly in
    the volume: Holley–Stroock loses `e^{β · #plaquettes}`. A move-by-move comparison keeps the volume but costs
    `e^{−Cβ}` per move, and asks the half-step walk's gap in `Ω²`.
* **The scale.** At weak coupling the lattice step's ratio is `e^{−m a}`, which tends to 1. So `w = 2√q/(q+1)` can hold
  only at a physical time `ℓ_q = log((q+1)/(2√q))/Δ`: about `0.06/Δ` for `q = 2`, `0.14/Δ` for `q = 3`, `0.29/Δ` for
  `q = 5`. This is consistent with Γ5 as stated (physical time), but no comparison made at the lattice scale can give
  it.

**Result.** Against the Iwasawa tower the comparison splits in two.
* **The class part** is supplied by the tower, uniformly on every page and improving up it, once the levels of their
  kernel are intertwined with the tower's pages (`ClassTimeInputTower`, open; no map `Π_m` exists yet).
* **The within-class part**, the holonomy under the icosian half-steps, is where the vacuum's measure enters. That is
  where the comparison still asks an input of the problem's own strength.

The triple is the right form of the statement: a Poincaré inequality in `Ω²`. The tower is the right reference for its
class part.

## The holonomy within a class (Tom: "Yes, the holonomy")

**Read for it:** `ClassHolonomy`, `IcosianOperators`, `RepLetter`, `scratch_halfturn/RESULTS.md`.
**Computed:** `scratch_holonomy/rates.py`, `rates.out`, by quadrature on the class angle.

**Three within-class rates per half-step, SU(2):**

| β | `1 − floor` (`ClassHolonomy`, the tower door now) | `1 − a_½` (`RepLetter`'s letter) | half-steps to `1/e` at spin ½ |
|---|---|---|---|
| 1 | `10^{−0.49}` | 0.76 | 0.7 |
| 2.3 | `10^{−1.26}` | 0.52 | 1.4 |
| 10 | `10^{−7.07}` | 0.146 | 6.3 |
| 10⁴ | `10^{−8680}` | `1.50·10⁻⁴` | 6.7·10³ |
| 6.5·10⁵ (`bar`) | `10^{−564574}` | `2.31·10⁻⁶ = 1.5/β` | 4.3·10⁵ |

The icosian half-steps (`IcosianOperators`) act by zero on spins ½ … 11/2, and at spin 6 by at most 0.31, 0.12 and
0.37 for the norms 2, φ√5 and 3 + φ (Ramanujan allows 0.80, 0.75 and 0.55).

**What follows.**
* **The tower door's within-class rate should be the letter, not the Doeblin floor.**
  `IcosianTower.rate_eq_floor` and `ClassHolonomy.holonomyStep_contracts` use `(1 − e^{−2β}/linkZ)²`. The kinetic
  step acts on spin `j` by exactly `a_j = I_{2j+1}(β)/I_1(β)` (`RepLetter.kinetic_rep_entry`), and `a_j` decreases in
  `j`. So the zero-spatial-coupling model contracts within a class by `a_½² = 1 − 3/β + …` per half-step, not by
  `1 − 10^{−564574}`.
  * In Lean this needs Peter–Weyl for SU(2), which is not in Mathlib, to cover every observable. Without it, it holds
    for finite sums of matrix coefficients.
* **The comparison with the icosian half-steps, per link.** The kinetic Dirichlet form dominates the icosian Hecke
  form on `L²(SU(2))` with constant `min_j (1 − a_j)/(1 − ico_j) ≥ 1 − a_½ ≈ 1.5/β`, uniformly in the volume by
  tensorization. The icosian rate itself, 0 to 0.37 with no `β` in it, is not the Yang–Mills step's: it would need the
  step to multiply the holonomy by icosian units, which the Wilson theory does not do.
* **With the spatial plaquettes on, the within-class rate is not the letter.**
  * The half-turn lab: on tori of fixed `N_t` at weak coupling, the time holonomy leaves Haar for the centre, with the
    jump at `β ≈ 1.88` (`N_t = 2`) and `2.30` (`N_t = 4`), the literature's deconfinement points.
  * There the within-class states split into centre sectors, and the step mixes them only by tunnelling. Along their
    family the torus at level 0 has side the period at `β = bar`, deep in that regime until the period reaches
    `e^{1.75·10⁶}`.
* **So the zero-spatial-coupling model overestimates the gap.** Its gap is `1.5/β` per lattice step. The Yang–Mills
  gap is `~e^{−cβ}` in lattice units (asymptotic freedom). Any comparison of the step with the tower model must
  therefore have a constant `≲ β e^{−cβ}`: the dimensional transmutation sits in the comparison constant.
* **The tower has no magnetic term to compare with.** On the tower's pages the class graphs are Ramanujan graphs
  whose girth grows up the tower. This is classical for the rational supersingular graphs; it is not checked for the
  icosian pages. They have few short cycles to carry plaquettes, and that is why the gauge field on them is the
  zero-spatial-coupling theory (`ClassHolonomy`: "There is no plaquette"). The 4-cycles of `ℤ⁴` have no counterpart
  there.

**Result.** The holonomy within a class is the centre (flux) sector of the Polyakov loop. Its contraction at the
letter rate holds only without the magnetic term. With it, the rate is set by the splitting of the centre sectors at
physical size `L`, which is 't Hooft's electric flux energy. That is where S5 lives (the record's R7, `TwistKept`,
`FluxCost`). The tower supplies the class part and the free letters; the magnetic part is the open core.

## The letter rate in Lean (`YMGap/HolonomyLetter.lean`; Tom: "Yes, prove it")

Axioms receipt: `scratch_holonomy/axioms.out`, nine theorems on `propext`, `Classical.choice`, `Quot.sound`.

* **The bound.** `LetterBound G β a`: the one-link bound with any rate `a`. `letterBound_floor` (the Doeblin floor
  is one); `letterBound_mono`.
* **Below.** `letter_sq_le`: every rate is at least every nontrivial irreducible letter, with the character as the
  test function. `letter_defining_sq_le`: for the defining representation, `LatticeLetter.letter² ≤ a²`.
* **The chain.** `holonomyStep_sq_le_of_letter` and `holonomyStep_contracts_of_letter`: the half-step with a holonomy
  at rate `max κ a²`. `rateL_le_rate`: no worse than the floor. `exists_layer_rateL_eq`: up the icosian tower the
  rate is `a²`.
* **The named input.** `PeterWeylBound` (classical; not in Mathlib) and `letterBound_iff`: under it, the one-link
  rates are exactly the bounds of the letters, so the best rate within a class is the top nontrivial letter. For
  SU(2) that is the spin ½ letter `I₂/I₁`, `1 − 2.31·10⁻⁶` at `bar`, against the floor's `1 − 10^{−564574}`.
* **Wired** (Tom: "why isn't it being wired up and tested?").
  * `sqNorm_iterate_le_of_letter`, `abs_pair_iterate_le_of_letter`: the iterates and the covariance.
  * **`referenceClusters_of_classTime_letter`**: reading A of `ClassClock` clusters at
    `Δ = −½ log max(max κ a², ½)`.
  * `decayRate_le_decayRateL`: never below the floor's `Δ`.
  * At `bar` with the spin ½ letter, `Δ ≈ 2.3·10⁻⁶` per half-step, against about `½·10^{−564574}`.
* **Tested** (`scratch_holonomy/step_spectrum.py`, `.out`). The one-link step on SU(2) class functions is discretised
  from its exact kernel and diagonalised, with no Peter–Weyl used. Its eigenvalues are the letters to eight digits at
  `β = 1 … 100`, so the top nontrivial eigenvalue is the spin ½ letter, as `letterBound_iff` gives. The floor is far
  off at every coupling: 0.674 against 0.240 at `β = 1`.
* **Not proved.** That the SU(2) letters decrease in the spin (true in `rates.out` and in the spectrum). Peter–Weyl
  itself.
* **What it leaves.** The doors and `ClassTimeInputTower` are unchanged. This is the free letter, with no spatial
  plaquette.

## Not done

* `clusters.tex` and the Lean `ClassicalON` (117 files, Lean 4.34.1, another Mathlib) are not read file by file.
* rh-lean `plans_2026-11-22/hecke_touch/NOTES.md` (1413 lines) is not read.
* Families 268 (Haldane gap, 1D), 265 (2D area law), 271 (3D Bloch), 270 (SU(N) BFSS), 282 (4D scale to conformal) are
  read at the summary only.
