# PLAN — the mass gap for the OpenAI existence statement

> **Map.** `dag/ROUTES.md` is the generated graph of this project (statements, computed status, routes to the
> terminal, the levels). Read it before this plan; regenerate with `python3 scripts/graph.py`.

Written 2026-11-15 (Tom: "All of this needs to be put into plan"). It covers the Yang–Mills work in this folder,
what was found in Turok's papers, in rh-lean and in the OpenAI collection, and the order of what comes next. The
record of what is proved is `README.md`; the thesis-side account is
`thesis_final/09_strong_yangmills_qed_precision/OPENAI_YM_THESIS_MECHANISMS_2026-11-14.md` (§3.21 for this pass).
This file says what to do. Nothing in it is a claim that the gap is proved.

Rules of work that apply here: check one Lean file at a time with `lake env lean` (no `lake build` until Tom asks);
rh-lean is changed only from a session rooted there; nothing is committed until Tom asks. Another session is
working in this folder (`LadderGap.lean`, `OAI/`), so shared files (`README.md`, `YMGap.lean`, `lakefile.toml`,
the mechanisms note) get small edits only.

## The OpenAI proof, point by point, and what this plan uses of it (2026-11-17)

Tom, 2026-11-17: "we should seriously be updating the plan here with the proof, it's not being used or integrated,
it's just lost when we work, the key points of the OpenAI proof". This section is that. Every track below stands
on one of these points; a track is worked from its point, with the Lean names in hand.

Sources: the assessment (`rh-lean/intake/raw/yangmills_ym/docs/assessment-1.pdf`, pages 1–18); their Lean as named
in each row (each name checked to exist on 2026-11-17; bodies read only where an earlier session's record says
so); the mechanisms note §1, §3A, §3.13–§3.18; `YMGap/ReferenceLevel.lean` (header); `docs/OPENAI_SUBMISSION.md`.

| # | What they prove | Where, in their Lean | What is built on it here | What a gap still needs from it |
|---|---|---|---|---|
| P1 | **The lattice law and its transfer step.** Wilson's measure on a periodic lattice; reflection positivity through a link or a site; the transfer kernel on a time slice, `heat = D · kin · D`, positive for `β ≥ 0`; the partition function is the cyclic integral of `n` kernels | `YM/Wilson/Law.lean`, `Symmetry.lean`; `YM/Slice/Reflection.lean` (`reflected_positive`), `Mirror.lean` (`level`, `repaint`), `Positive.lean` (`heat`, `step_positive`), `Calendar.lean` (`partition_seen`); `YM/TimeKernel/` | the lattice-law area (reflection positivity of `wilsonLaw`, centre symmetry, twists); the transfer-kernel area (Gauss's law, the letter, `kineticContraction`, `finite_volume_gap`); T1–T2 of the trace route | a bound on the second eigenvalue against the first that does not tend to 1 with the volume. What is proved has the whole-slice floor `e^{−2β·#links}` |
| P2 | **The renormalisation group.** An exact probability kernel from each level to the next coarser one; the coupling drops by the one-loop step up to a bounded drift; bounds on the effective action at every level, uniform in the cutoff and the volume; at level 0, a lattice of spacing one, the coupling is one fixed number `clock.bar` | `YM/RG/Block.lean` (`StepData.density`, `IsKernel`), `Activities.lean` (small-field `E`, large-field gas `K`, `Valid`), `History.lean` (`Selected`: `starts`, `steps`, `represents`, `reaches`); `YM/Source/Construction.lean` (`Family.Makes`); Ward closure at each step in `YM/AnalyticNext/CUBIC_MATCH/Ward.lean`, `QUARTIC_MATCH/Ward.lean`; the square in `YM/AnalyticBridge/VERIFIED_RESET_STEP/Squares.lean` | the levels area: `levelLaw`, `exists_blocked` (the level law is the blocked Wilson law), `reference_weak`, `covariance_descent` (truncated correlation = projected term + conditional term, exact), `two_point_formula`, `LevelEntropy.lean` | decay of the two terms: `ProjectedDecay`, `ConditionalDecay`; and `ReferenceGap`. Their exported multi-insertion bound (`Rolling.accepts`, an `Afield`) has no dependence on the distance between points; the decay is inside their proof, in `fare = exp(−2·coverNumber)` (`YM/Next/MULTISOURCE/Bulk.lean`) |
| P3 | **Renormalised insertions.** Each local field is read at the level `C.ref d` and finer, never at level 0; one insertion is pushed exactly through the levels; several insertions by a sum over groupings when the points are spaced by the level's cover size | `YM/Source/Insertion.lean` (`TransferData.Based`), `Preservation.lean`; `YM/Next/MULTISOURCE/Journey.lean` (`YM.Multi.Rolling`) | `condC_readout`, `condC_modeReadout`, `cross_pair`, `clustersUniformly_of_descent` | `SourceBridge`: from decay at the level where an insertion is read to decay of the insertions |
| P4 | **The ultraviolet limit at fixed volume.** Along the chosen spacings the renormalised correlations converge; `β / log(1/a) → 2b₀ > 0` | `WilsonRegularity.running` (`ChallengeSpec.lean`), proved in `HierarchyBridge.lean` (`regular`) from `YM/Pert/Asymptotics/RawAxis.lean` (`zeroUp_bound`); `YM/Extraction/Limits.lean` (`Ordered.reads` smeared limits, `PointLimits` pointwise limits at configurations with no coordinate ties); `YM/Dash/Regular.lean` (`full`); `YM/Euclid/RPPeak.lean` | `hierarchy_timeClusters` (uniform lattice clustering gives clustering of the mixed limit), `contractsAt_of_lattice` and its converse: the lattice-family form of the open statement is equivalent to the limit form | nothing more: this transport is done, in both directions |
| P5 | **The infinite volume, by compactness.** Local bounds and equicontinuity uniform in the volume (reflection positivity, chessboard, transfer operator); a subsequence converges | `YM/Cells/Chess.lean`, `YM/Extraction/Equicontinuity.lean`, `Lipschitz.lean`, `YM/FullVolume/` (accumulation on compact patches; not exponential clustering) | nothing is built on this step; the terminal keeps their `∃ q` | **a rate.** This is the step where their proof has none |
| P6 | **The Osterwalder–Schrader space of the mixed limit.** A self-adjoint contraction semigroup `E t`, its fixed space `ground`, the projection `orth`, and `emerges`: `E t x → orth x` as `t → ∞`, with no rate | `YM/OS/Core.lean` | every form of the open statement: `ContractsAt`, `GapAbove`, `UniqueHeat`, the pencil, the area form, the loss of a word are statements about `E t`; `hasMassGap_of_contractsAt` | "a mass gap is that convergence with a rate `e^{−Δt}`" (mechanisms note §1) |
| P7 | **The phases.** The limit is a mixture over a compact space of characters of an algebra on the ground space; each phase clusters, with no rate, and has a unique vacuum; the mixed state is not shown to cluster | `YM/Phase/Mixture.lean` (`Spread.atom`, `Resolution.character`, `Selection.Certificate.chosen`); `YM/EveryPhase/` | `uniqueHeat_of_timeClusters`, `subsingleton_phases` (clustering of the mixed state leaves one phase); `PhaseGap.lean` (the gap inequality alone gives the terminal, by the characters) | nothing more once the gap inequality holds |
| P8 | **Reconstruction.** A Wightman theory for each phase; spectrum condition; covariance | `YM/Paley/Half.lean` and the reconstruction folders; public axioms in `PublicTheory.lean` | `GapSupport`, `EnergyGap`, `LorentzGap` (`LorentzInput` proved), `ZeroMomentumGap` | nothing more |
| P9 | **That it is Yang–Mills.** A conserved stress tensor and Ward identity; the trace law `r⁸ log²(1/r)⟨ΘΘ⟩ → 3 dim 𝔤/π⁴`; the operator product expansion; quarter turns of the lattice | `TraceTest` in `ChallengeSpec.lean`; `YM/Trace/`, `YM/OPE/`, `YM/Next/MAXWELL/Quarters.lean` | nothing on a route (track F is unscheduled) | short-distance statements; they do not bear on the gap |

**In one line.** Their proof controls the theory from the finest lattice down to the level of spacing one (P2–P4),
takes the volume to infinity by compactness (P5), and reconstructs a field theory from whatever comes out
(P6–P8). The gap is a rate at P5/P6, and nothing in P1–P9 supplies one.

**On the reference coupling.** `reference_weak` (ours, for a family with `Makes`) proves `1 < bar` and
`(√bar)⁻¹ exp((log log bar)²) ≤ 1`, and nothing else; that inequality holds on two branches (about `1.8 ≤ bar ≤ 84`
and `bar ≥ 8.9·10⁵`). For the families their theorem delivers, which carry `Spec.Calibrated`, their `Bar.threshold`
asks the inequality at every `x ≥ bar`, which forces the upper branch: `bar ≥ 8.9·10⁵` (fact F3 of "The attack",
read 2026-11-17; in Lean, `ReferenceCoupling.final_bar_gt`: `bar > 6.5·10⁵` for every `Final`). The
strong-coupling theorems here need `|β| < 0.0039`.

## What the record says the gap is, geometrically (2026-11-17; collected, nothing new)

Tom, 2026-11-17: "we sort of know geometrically what the gap is". It is written down in several places, each with
its own verdict on the Wilson theory. Collected here so that the tracks aim at it.

| | The statement | Where | What the record says it gives for the Wilson theory |
|---|---|---|---|
| Γ1 | **The gap is an angle away from π/4.** On the `(q+1)`-regular tree the walk steps back with probability `cos²θ = 1/(q+1)`; the spectral radius is `sin 2θ = 2√q/(q+1)`; `(√q − 1)² = 2(q+1) sin²(θ − π/4)`. At `q = 2`, `θ` is the magic angle; at `q = 3`, `θ = π/3` and the gap is `2 tan(π/12)` | `WILSON_LOOP_RG_COMPARISON_2026-10-27.md` §7; rh-lean sealed `RH.WalkAngle.gap_eq_angle`, `gap_three` | `π/4` is the unbiased walk, spectral radius one, which by Kesten is every amenable graph. `ℤ⁴` is amenable. The angle "gives no reason … to stay away from π/4 on a lattice that approximates flat spacetime, which is where a Yang–Mills gap has to be generated by the interaction" |
| Γ2 | **Rotation, Wick rotation, fold.** A rotation by `θ` costs `q + 1 − 2√q cos θ ≥ (√q − 1)²`; the gap is the end of the rotation ladder, `n = ∞`; the vacuum is the Wick rotation of that point by `½ log q`; the contraction off the vacuum is `1/cosh(½ log q)`. In the plane: `s(1 − s)`, fold `s ↦ 1 − s`, value `¼` on the fixed point. The decay rate is the Wick distance and the gap is its square in the scaling limit | mechanisms note §3.20; `YMGap/LadderGap.lean` (`gap_le_rotEnergy`, `wickEnergy_photon`, `contraction_eq_sech`, `tree_gap_scaling`) | a description of the gap on the tree and in the hyperbolic plane |
| Γ3 | **Curvature.** On the `(2,3,n)` ladder the gap is `\|K\|/4` (`mckean_halfplane`, `ladder_massGap`), zero at `n = 6` only | mechanisms note §3.20 | four meeting points, as written there: (1) space-time `ℤ⁴` is flat, `n = 6`, "the geometry of space-time gives no gap", which is why weak coupling is hard: links near the identity see only the flat tangent space of the group; (2) the gauge group is on the sphere side (`SU(2) = S³`, `Ric = 2`), and that curvature is what the strong-coupling argument uses (`β < 1/12`); (3) Bolza and the Hurwitz units; (4) the hyperbolic side "would enter through a map from the Yang–Mills states off the vacuum to a space where a gapped operator of this kind acts and dominates their transfer operator", giving `ContractsAt V ℓ w` with `w = 2√q/(q+1)`: `0.866` at `q = 3`, gap `0.144/ℓ`. No such map exists in either repository |
| Γ4 | **Extremality and the horizons.** `(√q − 1)² = 4(M − a)`; the spin `a/M` is the contraction factor; the gap is positive exactly when the horizons are distinct. The gap polynomial is the horizon function: `GapAbove V ℓ (1/q)` iff the fold rung's horizon function of `(q/2)T` is nonnegative. Two constants, not to be conflated: `κ = r₋/r₊ = 1/q` (no state between the horizons) and `κ = (a/M)² = 4q/(q+1)²` (what a Hecke step gives); the first is the stronger. The flip `r ↦ 2M − r` is their reflection through a link | `YMGap/HorizonFlip.lean` (`gapAbove_iff_foldHorizon`, `flip_is_level`, `spin_sq`); thesis `lean/Framework/Substrate/SpinlessBootstrap.lean` (`deligne_gap_is_extremality`, `gap_pos_iff_horizons_distinct`) | the open statement written on the eigenvalue of the transfer step as a radius: `r₊ = 1` the vacuum, `r₋` the edge of the excited spectrum |
| Γ5 | **The Krein pencil.** The open statement is Ramanujan at one prime for the transfer step, term for term with the Brandt tower's `pen_cusp_nonneg`; it is "Krein index at most one"; it is the absence of spectrum between the two roots of the vacuum's own pencil | mechanisms note §3.23; `YMGap/KreinPencil.lean`, `WilsonPencil.lean` (`second_difference_eq`) | "In the thesis it is Deligne's theorem. For Yang–Mills it is open." The index and the swap are linear algebra on top |
| Γ6 | **The window.** `d(q)` is the Perron value minus the Ramanujan bound; at `q = 2` and `3` it is the window between the Hawking–Page temperature and the minimum black-hole temperature of AdS₅ and AdS₄ | thesis Ch14 §14.4.3, first addendum of 2026-11-16 (Ch5 §5.5.5 item (xxiii)(g), not read for this section) | "At weak coupling the paper finds the corresponding window to be of order `λ²` and so to close in the free theory" |
| Γ7 | **The slice is where the two halves touch.** The time slice is the fixed plane of the reflection, the counterpart of `r = M`. Reflection positivity makes the transfer step self-adjoint and positive, so "the angle is real for free. What is open for Yang–Mills is therefore not the reality but the size of the gap." The letter is the partial flip `1 − 2t₀`; as `β → ∞` the flip fraction goes to zero and the gap in lattice units closes, as a continuum limit requires | thesis Ch14 §14.4.3, addendum "the letter through the potential"; `YMGap/LetterFlip.lean` | the reality half, which for `ζ` is missing, is P1 here |
| Γ8 | **The gap lives in the vacuum's frame.** The Haar letter bounds the second eigenvalue and misses the vacuum's free energy `e^{fP}`. What a gap needs is `r₀ = λ₂/λ₁`. On exact `ℤ₂` tori `r₀` is stable in the volume away from the transition, close to `ℓ⁴` at small coupling, above `ℓ⁴` from about `β = 0.4`, and rises to one at a transition | thesis Ch14 §14.4.3, addendum of 2026-11-17; `scratch_small_torus/RESULTS.md` | "A bound on it is a letter in the vacuum's law, with a constant that is not the Haar letter: that is the open statement of the programme's route (contraction off the vacuum), seen exactly on small tori" |
| Γ9 | **The continuum limit is critical hopping.** `K = I − uB = (1 − 3u)I + uH`; the mass is the distance from `κ_c = 1/3`, which is the photon `x = 3`, where the lattice-unit gap closes | mechanisms note §3.11(d); thesis Ch5 §5.5.1, Ch10 §10.3.2 | "a gap fixed in lattice units is the wrong shape for a continuum theory" |
| Γ10 | **Curvature summed along the flow.** An edge dies relative to another exactly when a sum of curvature terms along the flow diverges (Lemma B, Theorem P); strict negativity at each step is not enough | thesis Ch4 §4.6.7; mechanisms note §3.1 item 4, §3.2; `review_checks_2026-10-30/` | the recorded shape for a gap bound over blocking steps. The 30 October runs: curvature gets worse over the first blocking steps; Migdal–Kadanoff reaches strong coupling after 5 to 11 steps and is exact only in two dimensions |
| Γ11 | **The prime is a blocking scale.** `T_q` sends a four-dimensional lattice to its `q + 1` coarser sublattices `αΛ`; Deligne is a uniform contraction of that half-step, by `2√q/(q+1)` off the photon | mechanisms note §3.25; status in the section below ("Where (1) and (2) stand") | their block step is the scalar one, the identity on lattice shapes; the bound reaches the class part of an observable and nothing within a class |
| Γ12 | **The gap as confinement of the holonomy.** On a compact space Gauss's law admits only singlets, and the projection onto them is an integral over the holonomy of the gauge field round the time circle. With letter function `z_n`, `Z = ∏_n (1 − z_n)⁻¹` while every `z_n < 1` (confined); the first factor diverges at the Hagedorn point `z₁ = 1`; below it the trace sits on the vacuum, and the gap is the lowest letter energy. In the thesis's model, one Polyakov loop per curve with form `1 − zB`: the Hagedorn point is the Perron point `z = 1/3`, and there the Hessian of the effective action is the Brandt Laplacian `⅓(3 − B)`; past it, in the ordered phase, `H = 3I − B` is exactly the stiffness of the relative phases at every `z`, the centre rotation is its zero mode, and the other modes have a gap bounded below by Ramanujan | hexagon:2611.00175 §2; thesis Ch5 §5.5.5 "What the comparison changes" items (i), (ii), (viii), (xiii), (xxix), (xxx); `YMGap/HolonomyTrace.lean`, `SliceGaussLaw.lean`, `PolyakovClasses.lean`, `LinkHolonomy.lean` | in their Lean the temporal link is that holonomy integral (`heat_eq_gauge_average`), and only the singlet part of a function propagates (`transfer_gaugeAverage`). A trace `Dominated` by a confined holonomy integral has a small doubling defect and a gap (`ratio_le_of_dominated`, `ratio_le_z_one`). `Dominated` is not proved for the Wilson theory; "the paper's own statement is at zero coupling on a small sphere". The thesis's model places the holonomies on the classes by hand: "no plaquette term appears anywhere, and nothing here bears on the Yang–Mills mass-gap programme" (item (xxx)) |

**What these have in common.** Each gives the value and the shape of the gap on the tree, in the hyperbolic plane
or on the rung, and each records the same missing piece from a different side: the reason the Wilson theory on
flat, amenable `ℤ⁴` is gapped at all (Γ1, Γ3). The record names three places where that reason could be carried:
a map from the Yang–Mills states off the vacuum to a space with a gapped operator that dominates the transfer
step (Γ3, point 4); the half-step of the blocking (Γ11); a letter in the vacuum's own law (Γ8).

## Each track, on its point of the proof (2026-11-17)

| Track | Stands on | Aims at | Its open input | Calibration on record |
|---|---|---|---|---|
| Trace route (§1) | P1: the transfer kernel in each direction; T6 is still construction | the doubling defect below the threshold at one box (T8; `2⁻¹⁴` in four directions, `TraceDoublingFour`); the defect is the second Rényi entropy of the thermal state, "a central charge of the box" | T8 | it fails wherever the theory is scale invariant (`Δ ≥ (π/2)c`; `delta_scale_invariant`); in four dimensions a free massive scalar needs a box of `12.4` correlation lengths (Ch14 §14.4.3) |
| Holonomy | P1: Gauss's law on the slice kernel (`heat_eq_gauge_average`, `transfer_gaugeAverage`); centre symmetry (`integral_polyakovLine_eq_zero`) | Γ12: the trace over singlets dominated by a confined holonomy integral, which gives the defect of the trace route and the gap together | `Dominated` for the Wilson transfer operator, uniformly along the family (T6, then an input of the kind of T8) | on exact `ℤ₂` tori the tops of the flux sectors fall with the shortest period on the confined side (a tension times a length) and tend to one on the deconfined side: "the states that close the gap of all sectors in a small box" (Ch14 §14.4.3, 2026-11-17, point 4) |
| The limit forms (§2 A, G) | P6, P7 | `ContractsAt`: Γ4 and Γ5 are its forms | itself (`WordLossContraction` and its equivalents) | none; these are equivalences |
| The levels | P2, P3 | decay at level 0 carried to the insertions | `ReferenceGap`; `ProjectedDecay`; `ConditionalDecay` | the exported bounds carry no distance; the decay sits in `fare` inside their proof |
| The transfer kernel | P1 | Γ8: `r₀` in the vacuum's frame | a constant that does not tend to 1 with the volume | exact `ℤ₂` tori to 20 and 24 plaquettes (`scratch_small_torus/`) |
| Blocks and lattice classes | P2: their block step (`StepData`, block side odd and at least 3) | Γ11 | the fluctuation within a class; a half-step kernel with a measure at `β ≠ 0` | the class part contracts by `4q/(q+1)²`; `within` does not increase; for one holonomy per class at zero spatial coupling `within` contracts by `(1 − e^{−2β}/linkZ)²` (`ClassHolonomy.lean`) |
| Twists and loops (§2 C) | P1: centre symmetry, reflection positivity on tori | the free energy of a centre twist | the Tomboulis–Yaffe inequality (not formalised); C5 | none |
| Entropy and curvature (§2 E) | P1, P2 | Γ3 point 2 and Γ10 | control of the Hessian term past `β < 1/12` | the 30 October blocking runs |
| Certificates (§2 H) | P6: the gap form on the Osterwalder–Schrader space; P1 for the exact tori | a completion of the gap form on single words; a certified box for the trace route | an exact sum rule that words satisfy and a free massless field's words do not | rh-lean's certificates: `ℚ(i)` level 4 proved from one, golden level 4 found numerically |

**The holonomy thread, in one place** (Tom, 2026-11-17: "what about holonomy stuff"). Seventeen files, none on a route:

| File | What it has | Its limit, as the file says |
|---|---|---|
| `SliceGaussLaw.lean` | on their kernel: the temporal link is the gauge average; the transfer operator is gauge invariant and annihilates a function whose gauge average vanishes; finite spectra with `Z N = Tr Aᴺ` | no gap |
| `HolonomyTrace.lean` | `Letters`, `z`, `confined`, `Dominated`; a dominated trace has defect at most `2 z/(1 − z)²` and gap at least the lowest letter energy | `Dominated` is a hypothesis |
| `CenterSymmetry.lean`, `TwistedTrace.lean` | the twist of one sheet of links leaves the law unchanged at every `β`; the Polyakov loop has expectation zero; the twisted partition function modulo coboundaries | the expectation vanishes in both phases (the phase is integrated over), so it "cannot be used as a test of which phase one is in" (Ch5 item (ii)) |
| `WilsonSelection.lean`, `RectangleSpans.lean` | the selection rule for Wilson loops; a rectangle needs its area in plaquettes, so the loop vanishes to the order of its area in `β` | the constant depends on the volume: not the area law |
| `LinkHolonomy.lean` | flat links maximise every closed-walk sum (`re_trace_phased_pow_le`); the diamagnetic inequality; the index pair is nonnegative | abelian phases on a finite graph |
| `WordHolonomy.lean` | the map from a word to an observable of a holonomy (Tom: "Its holonomy"): for a word `γ` with different links and any `φ` on the group, the kinetic step of the slice is `P (φ ∘ hol γ) = linkZ^{#links − \|γ\|} (K^{\|γ\|} φ) ∘ hol γ` (`prodStep_word`); the holonomy is Haar distributed (`integral_word`); the word contracts once for each of its links (`word_sq_le`); on their kinetic kernel, every invariant function of a plaquette's holonomy (`kinR_plaquette_word`) | no spatial coupling (the half-step between classes: `WordHalfStep.lean`) |
| `WordHalfStep.lean` | the word across the half-step (Tom: "Yes, the half-step"): a coarse word on the half-stepped field has the holonomy of the fine word made of the paths of its links (`hol_block`; on `ℤ⁴` with the staircases, `hol_halfStepF`); the kinetic step of the finer slice on it is the one-link step once for each fine link (`prodStep_block_word`); over the classes, for words on finite lattices of links with half-steps by paths, the class means move by the walk (`integral_fieldStep_word`) and the step contracts the part between classes by `4q/(q+1)²` and the part within by `((1 − e^{−2β}/linkZ)²)^n` (`fieldStep_word_sq_le`), at 167 with no hypothesis; with one link per class it is `ClassHolonomy.holonomyStep` (`oneLink_fieldStep`); for the staircase half-step by `1 + i + j`, four planes give plaquettes of twelve different fine links and the planes `(1, 2)`, `(2, 3)` use one link twice (`plaquette_α₃`, `plaquette_α₃_12`, `plaquette_α₃_23`) | no spatial coupling; no member with lattices beyond one link per class; the part within is by convexity over the half-steps; no loss form (the step is not symmetric); one step only |
| `SpatialFirstOrder.lean` | the spatial coupling to first order (Tom: "Spatial coupling"): the kinetic step factorises over functions of different links (`prodStep_mul`, `prodStep_two_words`); the covariance of a potential `Σ_p v_p` with a word is the sum over the plaquettes that share a link with it, bounded by their number in every volume (`kinCov_potential`, `abs_kinCov_potential_le`); that covariance, times `−½`, is the derivative at `s = 0` of the one-step mean of the word in the kinetic law tilted by `e^{−s V/2}` (`hasDerivAt_tilt`, `hasDerivAt_tilt_potential`); on the submission's slice: `weight2` over its mass is that tilt for each temporal gauge field (`weight2_ratio`), the derivative for their `potential` (`hasDerivAt_tilt_slice`), two plaquettes with no common link independent under `kinR` (`kinR_two_plaquettes`) | first order only: nothing at a fixed `s > 0`; the second order is where a far plaquette acts through a near one (the cluster expansion); a one-step mean, not a spectrum |
| `SpatialCluster.lean` | the half-step at first order and all orders (Tom: "try the half step then all orders in s"): in the Haar law a word is uncorrelated with every function that does not read one of its links (`kinCov_zero_word`), so at first order the half-stepped field is moved only by fine plaquettes all of whose links lie on its paths, and a coarse word only by fine plaquettes inside its fine word (`hasDerivAt_tilt_haar_block`, `hasDerivAt_tilt_haar_block_word_zero`); for the half-step by `1 + i + j` no fine plaquette lies inside the coarse plaquette at the origin, in all six planes (`no_inner_plaquette_α₃`), so it is not moved at first order; at every coupling, with a coupling `t_p` on every plaquette, the mean of a word depends only on the couplings of a closed set of plaquettes around it (`tilt_add_far`, `tilt_cluster_couplings`): connected clusters, without cumulants; in the Haar law, at every coupling, a plaquette with a link nothing else reads drops out (`tilt_haar_free_link`, `tilt_haar_drop`), so only sets of fine plaquettes that close up with the fine loop move a coarse word | exact, but no expansion: the series is not written, no bound on its coefficients, no radius; the first order allowed for a coarse plaquette is in `SpatialClosedSet.lean`; finite families of links, the torus not set up |
| `SpatialClosedSet.lean` | the smallest closed set on the coarse loop (Tom: "find the smallest closed set on the coarse loop"): a set of plaquettes is closed on a word when no link is read once (`ClosedOn`); in the Haar law, couplings that contain no closed set leave the mean of the word at its Haar mean (`integral_prod_mul_sub`, `tilt_haar_of_no_closed`), and with one coupling `s` the word moves at the order of the smallest closed set or later (`abs_tilt_haar_sub_le`); for the fine loop of the coarse plaquette of `1 + i + j`, in each of the six planes, the smallest closed set has seven plaquettes (`seven_le_card`, `exists_closed_seven`; the lower bound is a search run by the kernel, `noClosed_sound`); on every finite region the mean of the coarse plaquette is within `K\|s\|⁷` of its Haar mean (`abs_tilt_coarseLoop_sub_le`) | one-sided: that the seventh order is not zero is not proved; the constant grows with the number of plaquettes; Haar law only (zero temporal coupling) and small `s`; no coarse law, so no coupling of it; the loop at the origin |
| `CoarseLoopPairs.lean` | the 144 pairs of links of the coarse loop (Tom: "12^2 - 144 modes and 7 are blocked"; "Pairs of its 12 links"): the staircase loop of the coarse plaquette of `1 + i + j` has twelve steps in every plane; of the nine pairs (step of one side, step of the next) two are along a common axis and seven span a plaquette (`parallel_card`, `blocked_card`); those seven plaquettes are a smallest closed set on the loop, one to one with the seven pairs (`closedOn_surface`, `surface_smallest`, `pairFace_injOn`); the other `144 − 7 = 137` pairs are not plaquettes (`not_blocked_card`); over all pairs `i < j` of the steps `Σ s_i ∧ s_j = 2 (a ∧ b)`, whose six components add to seven and are all nonzero (`pairs_area`, `area_seven`, `area_all_planes`); the surface has a plaquette in each of the six coordinate planes (`surface_all_planes`) | a count on one loop; that the seven pairs are the blocked modes of the thesis's `144 − 7 = 137` is Tom's reading, not a theorem: nothing relates the kissing number `Z_A = 12` or the walk count `N_{B_6}` to this loop; the pairs are taken between the first two sides (a choice) |
| `HalfStepPairs.lean` | the same count for other half-steps (Tom: "Yes, count them"): a loop reduced by a function, with the holonomy of a class function unchanged (`reduce`, `hol_reduce_class`, `loopOf`; for `1 + i + j` it is `coarseLoop`, `loopOf_three`); for `1 + i` (norm 2): 8 steps, 64 pairs, smallest closed set 2, 4, 4, 4, 4, 2 by plane (`counted_two`, `smallest_two`); for `2 + i` (norm 5): 12 steps, 144 pairs, smallest closed set 5, 9, 9, 9, 9, 5 (`counted_five`, `smallest_five`); for `1 + i + j`: 7 in each (`counted_three`, `smallest_three`); in each case the smallest closed set is the plaquettes of the non-parallel pairs (step of one side, step of the next), and its size is the sum of the six projected areas | one half-step of each norm in Lean (all 12, 16, 24 quaternions of norms 2, 3, 5 by the script); norms 4, 6, 7 by the script only (`1 + i + j + k`: ten, and there the pairs' plaquettes are not always closed); no general theorem for why |
| `ProjectedAreas.lean` | where the projected areas sit (Tom: "the projected area should give 8 in d8 e8 it should be 2Xeach gauge field plus ergent time fwd and back"): on `ℤ⁴` the six coordinate planes are three pairs of complementary planes; for `1 + i + j` the area is `1` on every plane and `2` on the plane of the coarse plaquette or its complement, so `7 = 2 · 3 + 1` over the three pairs (`seven_is_six_and_one`, `seven_by_pairs`); for `1 + i + j + k` (a root of `D₄` in doubled coordinates) it is `2` on four planes, two of the three pairs, and `0` on the third: eight (`root_two_pairs`, `root_area`); on `ℤ⁸` with the octonion product, for the 224 roots of `E₈` with four entries `±1` and all 28 coarse planes: eight on four planes of area two when the two sides have the same four axes, fourteen (one plane of area two, twelve of area one) with two common axes, sixteen with none (`root_kinds`, `kinds_occur`) | projections on the coordinate planes of the cubic lattices only; the lattices `D₈`, `E₈` with their own links and plaquettes are not set up; no closed sets on `ℤ⁸`; which planes are gauge fields and which is time is not in any statement: the split `2 · 3 + 2` is Tom's reading, what is proved is `2 · 3 + 1` for norm 3 and `2 + 2 + 2 + 2` for a root |
| `ClassHolonomy.lean` | a gauge field whose links are the half-steps, with their kinetic weight: at fixed holonomies the integral over the links is a product over the links, so the partition function is a model of one holonomy per class (`graph_partition`, the paper's (10), (11)); the link weight `edgeKernel` has the same mass at every holonomy and acts on invariant functions as the one-link kinetic step; the Polyakov loop of `R` hops between classes with the letter of `R`; the half-step with a holonomy contracts the part between classes by `4q/(q+1)²` and the part within by `(1 − e^{−2β}/linkZ)²` (`holonomyStep_sq_le`), and the loss of every observable contracts at every half-step, the inequality of `WordLossContraction` for this theory (`holonomyStep_loss_le`), at 167 for norms 2 and 3 with no hypothesis | no spatial plaquette; no map from the words of the mixed theory to these observables; time period one; the field within a class is one group element; the half-step averages over half-steps, the Gibbs weight is a product over all links |
| `PolyakovClasses.lean`, `TwoPlaces.lean` | the Polyakov phases on the lattice classes: centre rotation exact; stiffness `(√q − 1)²/(q + 1)` with Ramanujan, proved at 167 for norms 2 and 3; with letters at two norms the constant mode goes soft first, at `z = 1/7` | holonomies placed by hand; no gauge field, no transfer in time |

Two uses of the holonomy are on record and they sit on opposite sides of the transition. In the Wilson theory in
the time direction, a gap is the *confined* side: the trace sits on the vacuum below the Hagedorn point
(`HolonomyTrace.lean`). In the thesis's model the working reading (Tom, 2026-11-16, Ch5 item (xiii)) is that the
vacuum is the *ordered* phase past the pole, where `3I − B` is the phase stiffness and matter is the relative
phases. Ch5 item (xxiii) records the open disagreement between the two orientations (hopping as fugacity, or as
`β/2πR`); it is not resolved here. Also on record and not built: mechanisms note §2.1 item 3, the non-abelian
form of the holonomy inequality for a massive matter field inducing the gauge action.

**Read for these three sections.** In full: this plan; the mechanisms note; thesis Ch9 §9.1; Ch14 §14.4 with its
addenda; `WILSON_LOOP_RG_COMPARISON_2026-10-27.md` §3–§7; `experiments/sage/ch13_engagements/THE_GAP_precise_2026-05-31.md`;
the headers of `LadderGap.lean`, `HorizonFlip.lean`, `ReferenceLevel.lean`, `LetterFlip.lean`, `KineticSlice.lean`,
`FirstEigenvalue.lean`, `EigenRatio.lean`, `FiniteVolumeGap.lean`. For the holonomy rows: Ch5 §5.5.5 "What the comparison changes", its opening and items
(i)–(viii), (xiii), (xxvii)–(xxx), and the headers of `HolonomyTrace.lean`, `LinkHolonomy.lean`, `PolyakovClasses.lean`,
`SliceGaussLaw.lean`. **Not read:** thesis Ch4 §4.6.7; Ch5 §5.5.5 items (ix)–(xii), (xiv)–(xxvi), (xxxi); (the paper
hexagon:2611.00175 itself is read in §2 I); the 30 October review notes; rh-lean's
`hawking_page` notes (the `modular_bootstrap` notes are read in §2 H); the bodies of their Lean files.

## The attack (2026-11-17)

Tom: "we need a plan of an attack and connections". This section is the plan. The three sections above are what
it stands on; §1 and §2 below are the tracks in detail; §7 "Order" (2026-11-15) is superseded by "The order" here.

### The object

A rate. Their proof takes the volume to infinity by compactness (P5), and its semigroup converges to the vacuum
projection with no rate (P6, `emerges`). Every open statement of this project is that rate in one form.

### Two arenas, and a theorem of theirs that separates them

| Arena | What crosses their renormalisation group for free | What has to be carried by hand | Routes that live there |
|---|---|---|---|
| **Partition functions** | everything: `YM.RG.History.partition_eq` (`YM/RG/History.lean`): for a selected history and `m ≤ N`, the integral of the level-`m` effective density is the Wilson partition function at the cutoff `N`. The partition function is one number at every level | nothing | the trace route (T8); the holonomy trace (`Dominated`); twisted partition functions; a certified box |
| **Correlations** | one insertion, exactly (`condC_readout`); groups of insertions, exactly (`condC_modeReadout`); the split of a truncated correlation into a projected and a conditional term (`covariance_descent`) | the decay of those two terms: `ProjectedDecay`, `ConditionalDecay` | the levels; blocks and lattice classes; the letter in the vacuum's law; a certificate on words |

`partition_eq` was read on 2026-11-17 for this section. It is why the trace route needs no bridge: it has no
observables to transport.

### The connections that are theorems

Progress on any one form moves all the forms joined to it.

| Between | The connection | Where |
|---|---|---|
| the forms of the limit statement | `OneScaleInequality ↔ OneScaleGap ∧ VacuumUnique`; `MixedWordDecay ↔ WordLossContraction ↔ WordCompressionRate`; `WordLossContraction ↔ WordDyadicDrop` (2026-11-17, `OpeningWord`: for each word, one correlation at the two times `t` and `2t`, `Re C(t) − Re C(2t) ≤ K e^{−Δt}`, only along `t = 2ᵏt₀` for arbitrarily large `k`, with a constant of the word's own and no limit subtracted; the rate `Δ` must be uniform over the words. Equivalent, not weaker: the open statement in the form a correlator fit reports. Mechanism: a loss sequence is log-convex, so one failure of the contraction keeps it above a faster geometric sequence for ever, `lower_of_not_contract`); `ContractsAt` ↔ no negative plane ↔ area contraction of every pair; lattice form ↔ limit form, both ways | `SecondDifference`, `LossContraction`, `KreinPencil`, `ReplicaArea`, `SmearedVectors` |
| the trace route and the swap | the doubling defect is the swap-odd trace of two copies over the swap-twisted trace: `Z(n)² − Z(2n) = Σ_{i≠j} λ_iⁿ λ_jⁿ` | `TraceConcentration` (`Z_sq_sub_Z_two_mul`); `EvenOddTrace` (`odd_div_even`: odd over even is `tanh` of half the defect); mechanisms note §3.23(f) |
| the horizons and the orbits; the doubling and the tripling | Tom, 2026-11-17: "its cubic and hexagonal that are both there the real and the imaginary and they swap"; "the horizons and the orbits of the kerr". For two eigenvalues `x, y` of the step to the power of the period, `2M = x + y`, `a² = xy`: the horizons are the eigenvalues, the odd trace is the spin squared, and with `s = 4M²/a²` the even trace is `(s − 1)·O`, the doubled trace `(s − 2)·O` (the square form, the horizon quadratic, order 4) and the tripled trace `(s − 3)·O·Z` (the hexagonal form, the photon-orbit cubic, order 6): `Z(2N)/Z(N)² = 1 − ½(a/M)²`, `Z(3N)/Z(N)³ = 1 − ¾(a/M)²`, `a/M = 1/cosh(Nm/2)`. The orbit solves `u³ − 3u = ∓2a/M` at a real angle and the tripled trace is the same cubic at the imaginary angle. At zero spin the horizon is at `2M` and the orbit at `3M`; at `a = M` (coinciding eigenvalues, no gap) they meet at `M`. For any finite spectrum the tripling defect `p₃ = 3 log Z(n) − log Z(3n)` satisfies `1 − e^{−p} ≤ 1 − e^{−p₃} ≤ (3/2)(1 − e^{−p})`. Not obtained: a recursion for `p₃` (the counterpart of `p_double_le`), and nothing on input (a) | `KerrOrbits` (`square_form`, `cubic_form`, `double_ratio`, `triple_ratio`, `spin_param`, `photonOrbit_of_angle`, `triple_param`, `extremal_meet`, `triple_ge`, `triple_le`, `defect_between`); `HorizonFlip` (the horizons as eigenvalues); rh-lean `shell_ladder` (`hecke_forms`), `Midpoint.lean` |
| the trace route and their blocks | their lattice side is `period · blocks` with `4 ∣ period` and every block odd and `≥ 3`: doublings move along the period, windings by a block along the cutoff; the doubling defect after a winding by `b` is at most `2(p e^p)^b`, on their kernel at every `β ≥ 0`; the route with their blocks as factors reaches the terminal through `FamilySliceGapInput` and T7 | `BlockRoute` (`p_mul_le`, `defect_wind_le`, `block_iterate`, `sliceRatio_of_block`, `side_eq_blocks`, `jointExistenceWithGap_of_blockDefect`); `YM/Lattice/Scale.lean` |
| the transfer step as a spectral triple; the gap as a Poincaré inequality | Tom, 2026-11-17: "so this is like the spectral triple from connes"; "what if it was.. the same thing". Read in full: Connes–Consani–Moscovici, *Zeta spectral triples* (`thesis_final/Refs/_inbox/ccm2025_zeta_spectral_triples.md`) and the thesis's two notes (`05_brandt_hamiltonian/spectral_triple_propagation_2026-09-12.md`, `16_riemann_hypothesis/SPECTRAL_TRIPLE_REENTRY_2026-09-12.md`). The thesis's Brandt-graph triple (functions on vertices, functions on vertices plus oriented edges, the incidence differential, `D² = 3 − B₂` on the vertices) and its assembly of the Weil form from a positive ground state (the weighted jump energy; RH ⇔ `D_Φ(f) ≥ ⅛ Var_ν(f)`) have the same form as the transfer step in the vacuum's frame: with `Ω > 0`, `transfer Ω = λΩ`, the jump energy `½∬ Ω(X) heat(X,Y) Ω(Y) (f(Y) − f(X))²` equals `λ∫Ω²f² − (form of the step at fΩ)`, the commutator of the differential with a function is its jump, and the gap of the step with ratio `κ` on the functions orthogonal to `Ω` is exactly `(1 − κ)λ∫Ω²f² ≤ energy` on `∫Ω²f = 0`. The paper's first missing step ("simple, even" least eigenvector) is on this side the positive vacuum, proved in every finite volume. A restatement of the gap, not a weaker statement. **Proved in finite volume and joined to the ratio (2026-11-17, `TripleRatio`):** `slice_poincare`: for `β ≥ 0`, in every finite volume, `e^{−2β·#links}·λ∫Ω²f² ≤ energy` (from `finite_volume_gap`); `eigenvalue_le_of_poincare`: on a Hermitian matrix with real entries the Poincaré inequality with ratio `κ` gives every other eigenvalue at most `κ` times the largest; `sliceRatio_of_defect_decay`: `defect N ≤ Cκ^{N−1}` gives `SliceRatio` for every `r` with `κ < r ≤ 1`; `sliceRatio_finite_volume`: `SliceRatio G β n r` for `1 − e^{−2β·#links} < r ≤ 1` with no hypothesis; `sliceRatio_of_quadPoincare`: the Poincaré inequality on the quadrature matrices of `heat` (`QuadPoincare`, in the frame of a nonnegative eigenvector of each matrix) gives `SliceRatio`; **the door** `jointExistenceWithGap_of_quadPoincare` from `FamilyQuadPoincare` and T7. Not obtained: the join is made on the quadrature matrices, where the Lean knows the trace, not from the inequality on the slice. **Corrected 2026-11-17, and written (`TripleJoin`):** that passage is provable and not of the kind of T7a (their quadrature is integration against `Quad.map`; for a vector `w` the continuous function `g_w = Σ_j H(·, x_j)√m_j w_j` has sample `Mw` and `∫g_wΩ = λ⟨w, v⟩` exactly, so the slice inequality gives `⟨w, M³w⟩ ≤ κλ⟨w, M²w⟩ + o(1)‖w‖²` on `w ⟂ v`). `eventually_ratio`: the gap of the form on the slice with ratio `κ` gives every other eigenvalue of the quadrature matrices at most `r` times the largest, eventually, for every `r > κ`; `sliceRatio_of_slicePoincare`: `SlicePoincare G n β κ` (the inequality on the slice, no quadrature in it) gives `SliceRatio G β n r` for `κ < r ≤ 1`; `sliceRatio_of_finite_volume_poincare`: the finite-volume ratio derived from `slice_poincare`; **the door** `jointExistenceWithGap_of_slicePoincare` from `FamilySlicePoincare` (open, of the strength of `FamilySliceGap`) and T7. On these matrices `QuadPoincare` is equivalent to the ratio of the eigenvalues (no Perron theorem needed; the converse direction not written), so `FamilyQuadPoincare` is `FamilySliceGap` on the quadrature spectra in other words. The constants are finite-volume ones. The triple is not packaged as a structure; that the paper's operator and this one are the same is not claimed | `SpectralTriple` (`energy_eq`, `d_mul`, `gap_iff_poincare`, `poincare_variance`, `sliceEnergy_eq`, `slice_gap_iff_poincare`); `TripleJoin` (`quad_err`, `cubic_le`, `eigenvalue_le_of_cubic`, `eventually_ratio`, `sliceRatio_of_slicePoincare`, `sliceRatio_of_finite_volume_poincare`, `jointExistenceWithGap_of_slicePoincare`); `TripleRatio` (`slice_poincare`, `eigenvalue_le_of_poincare`, `sliceRatio_of_defect_decay`, `sliceRatio_finite_volume`, `sliceRatio_of_quadPoincare`, `jointExistenceWithGap_of_quadPoincare`); `FiniteVolumeGap` (`exists_positive_eigenfunction`) |
| the running coupling and the Ricci flow of the group; the dilation as flow time | Tom, 2026-11-17: "it gives us a hint on what is going on meaning gravity dilation and the feils are being ricci flowe". Exact for the leading term, from their own definitions: `trace_adjoint` (minus the Killing form is `casimir` times the colour metric) makes the group Einstein, `Ric = casimir/4` in Milnor's form (`ricciForm_eq`; `2` for SU(2), the number of Γ3); `slopeConstant = 11/(6π²)·Ric`; and `hatBeta m = flow (hatBeta (m+1)) Ric (11/(12π²)·log block)` with `flow β₀ ρ t = β₀ − 2ρt` the size of an Einstein metric under `∂_t g = −2 Ric` (`hatBeta_coarse`): one block step toward the coarser lattice is the Ricci flow of the group's metric for the time `11/(12π²)` times the logarithm of the dilation. Their `Transfer` and `Running` say the coupling of a history follows it within the drift (`transfer_ricci`, `running_ricci`). The linear flow ends after a further dilation of `exp(bar/slopeConstant)` below the reference level (`flow_extinction`), more than `exp(650000/slopeConstant)` for every family their theorem delivers (`extinction_gt`): the stretch of Line B. The curvature of the field space in the metric of the action is `Ric/hatBeta m` per link, whatever the volume, larger toward the coarse lattices (`curvature_anti`), and its sum over the levels weighted by `log block` is at least `6π²/11·log(hatBeta M/bar)`, unbounded as the cutoff is removed (`accumulated`, `accumulated_tendsto`: the sum of Γ10 for the Ricci term alone). Not obtained: the Ricci form is Milnor's formula taken as the definition (no Riemannian geometry of the group at the pin); the `11` is not geometric; the other term of a Bakry–Émery bound, the Hessian of minus the logarithm of the vacuum's density, is not bounded, so no gap follows; not on a route. The gravity side (the dilation between the horizons) is the row above on the surface gravity | `RicciFlow`; `YM/Gauge/Casimir.lean` (`trace_adjoint`, `minusKilling_sq`), `YM/Gauge/Colors.lean` (`slopeConstant`), `YM/RG/History.lean` (`hatBeta`, `Transfer`, `Running`); `ReferenceCoupling` (`final_bar_gt`) |
| the transfer step on the (2,3,∞) triangle: the ladder, the corners, Hartnoll–Yang's function | Tom, 2026-11-17: "the gap is below the curvature is the pure time 111 its 2 vs 2sqrt2"; "yeah like a bolsa surface 2,3 infinity"; "should look at the turok, sean hartnoll corner stuff we have". One ladder variable: `KerrOrbits.ladder x y = (x+y)²/(xy)` is `LadderGap.photonS (x/y)`, equal to `4cosh² τ` for a pair of rapidity `τ`; for a step with eigenvalues `a, b` at the period `N` the rapidity is `N(log a − log b)/2`, half the gap times the period (`ladder_pow`). By trace `σ` and determinant `p`, with `s = σ²/p`: the even, the doubled and the tripled trace and the discriminant are `(s−1)p`, `(s−2)p`, `(s−3)pσ`, `(s−4)p`. So the corners `i` and `ρ` of the modular triangle and its cusp are `s = 0, 1, 4` (the trace vanishes; the form `x²+xy+y²` vanishes; the eigenvalues coincide), and the doubling and the tripling of the trace route are `s = 2, 3`, which are not corners of `(2,3,∞)` but the third corners of the rungs `(2,3,4)` and `(2,3,6)` (`ladderS_two` … `ladderS_six`, `corner_i`, `corner_rho`, `corner_four`, `corner_six`). `2` against `2√2`: at `q = 2` the rotation by `π/4` has the term `2` and the energy `1`, the cusp the term `2√2` and the energy `3 − 2√2` (`rotEnergy_two_corner`, `rotEnergy_two_cusp`). Hartnoll and Yang's function on the same triangle, `g = (x² − x + 1 + y²)/y` (as recorded in `thesis_final/DERIVATION_FROM_HARTNOLL_PRIMON_2026-09-07.md` §C(i) and Ch4 seam items (x), (xvi): `ρ` the space corner, `i` the time corner): `g − √3 = ((x−½)² + (y−√3/2)²)/y`, so the minimum `√3` is taken only at `ρ` (`hyG_sub`, `hyG_eq_iff`), and `g(i) = 2`. On the imaginary axis `g(0, e^τ) = 2cosh τ`, so `g²` there is the ladder value of the pair (`hyG_axis_sq`): a step with gap `m` at the period `N` has the value `g²` takes at `i·e^{Nm/2}`; the corner `i` is the point with no gap, and lengthening the period moves the point up the axis toward the cusp. `g(ρ)² = 3 = ladderS 6`, `g(i)² = 4` the edge, and `g(ρ)/g(i) = 2√3/(3+1)`, the contraction factor of `contraction_eq_sech` at `q = 3` (`hyG_rho_sq`, `hyG_i_sq`, `hyG_ratio`). Not obtained: that the thesis's time axis `[111]` is this imaginary axis and the direction of gravity the direction to the cusp are the thesis's identifications (Ch4 §4.6.2), not proved here; that Hartnoll and Yang's eq. (3) gives `g` is taken from the thesis note; `g = √3·cosh d(·, ρ)` and the side `½ log 3` from `i` to `ρ` are in the docstring, not in Lean; the match is for two eigenvalues, gives no bound on the gap, and the map of the mechanisms note §3.20 point 4 is not supplied; not on a route | `LadderBridge`; `KerrOrbits` (`ladder`, `ladder_eq_four_iff`); `LadderGap` (`photonS`, `ladderS`, `rotEnergy`, `contraction_eq_sech`) |
| the holonomy and the trace route | a trace dominated by a confined holonomy integral has defect at most `2z/(1 − z)²`, hence a gap | `HolonomyTrace` (`p_le_of_dominated`, `ratio_le_of_dominated`) |
| the holonomy and their kernel | the temporal link is the holonomy integral; only singlets propagate | `SliceGaussLaw` (`heat_eq_gauge_average`, `transfer_gaugeAverage`) |
| their kernel and the letters | `heat = D · kin · D`; the kinetic step is a product of one-link steps whose eigenvalues are letters; the second eigenvalue is bounded by the letter for every potential | `LetterFlip`, `KineticSlice` (`heat_form_le`), `FiniteVolumeGap` |
| the letter and the flip | the letter is the partial flip `1 − 2t₀`; the gap polynomial is the horizon function | `LetterFlip`, `HorizonFlip` (`gapAbove_iff_foldHorizon`) |
| a gap and a Hecke step | being a Hecke step at `q` at some time is exactly having a gap, for every `q` | `HeckeStep` (`exists_isHeckeStep_iff`) |
| the levels and the lattice classes | both split a variance into a part within and a part between: `covariance_descent` (conditional + projected) and `totalVar_eq` (within + between). Deligne contracts the part between classes; the part within "has to come from the field's own law" | `ReferenceLevel`, `ClassSplit`. That the two splits are one statement is a reading of 2026-11-17, not a theorem |
| the level lattices and the terminal | uniform clustering at sites on the level lattices (`ClustersOnLevels`, what `clustersOnLevels_of_descent` gives from the descent restricted to those sites) gives the terminal: the on-level sites of a level-`j` point keep its physical position (`embeds_place`), so they are exact approximants, and configurations on the level lattices are dense | `LevelRoute` (`hierarchy_timeClusters_level`, `jointExistenceWithGap_of_levelClustering`, `jointExistenceWithGap_of_descentOn`) |
| the half-step on two clocks | one contraction of the half-step with a holonomy gives the reference-level gap if a half-step is a unit of Euclidean time (A) and the two decay statements of the descent if the number of half-steps between two insertions grows linearly with their distance (B); on the blocking clock (logarithmic in the distance) it gives only a power | `ClassClock` (`referenceGapAbove_of_classTime`, `projectedDecay_of_classBlock`, `conditionalDecay_of_classBlock`, `power_of_log_clock`) |
| the supersingular curves and the classes | at the Leech prime 23 the Brandt table is the 2-isogeny correspondence `Φ₂` on the three supersingular `j`'s, and off the constants it is the golden pair, so the walk contracts by `(φ/3)²` instead of Ramanujan's `8/9` | `Level23` (`fibrePoly_phiTwo_ssJ23`, `brandt23_golden`, `level23_two_contracts`, `level23_two_ramanujan`) |
| the reference coupling and the level route | their families start the renormalisation group above `6.5·10⁵`, so the reference-level gap is needed only there | `ReferenceCoupling` (`final_bar_gt`, `ReferenceGapAbove`, `jointExistenceWithGap_of_descentAbove`) |
| the time doubling and their kernel | along the slice spectra a defect below `1/4` squares when the time period is doubled | `SliceDoubling` |
| the time transfer spectra and the terminal | a gap `Δ` of the slice spectra along the family (`FamilySliceGap`) and T7 (`SliceTransferBridge`) give the terminal; the time-defect inputs (row A4′, `FamilyTimeDefect`) and a confined holonomy integral (I1, `FamilyDominated`) each give that gap | `TimeDefectRoute` (`jointExistenceWithGap_of_sliceGap`, `jointExistenceWithGap_of_timeDefect`, `jointExistenceWithGap_of_dominated`; T7 from T7c: `sliceTransferBridge_of_thermalVanishes`, doors `jointExistenceWithGap_of_*_thermal`) |
| the doubling and the winding (one side grows faster) | the same amplification on both sides. For `ζ`: the two roots of a prime have product `ℓ`; on the line both have size `√ℓ` and differ by an angle; off the line one exceeds `√ℓ` and its `k`-th winding outgrows every multiple of `(√ℓ)^k`, so a bound at every winding of one prime is RH; two copies minus winding two is `2ℓ`. Here: `k` copies with the cyclic swap are one copy wound `k` times, `Z(kn) ≤ Z(n)^k`; a decay rate that holds for large times holds from time zero with constant one (`φ(t)^{2ᵏ} ≤ φ(2ᵏt)`); a defect below the threshold squares at each doubling. **The mechanism is done on both sides. What it amplifies is not:** for `ζ` the bound at one prime, here the defect at one box (T8, row A5) and the construction that puts the Wilson tori under the recursion (A2–A4) | rh-lean `modular_bootstrap/Winding.lean` (`unbounded_winding`, `hecke_copies_two`, `riemannHypothesis_of_winding_bound`, `rh_iff_winding_bound`); here `WindingCopies` (`winding_trace`, `winding_le_copies`), `BlockContraction` (`norm_E_le_of_eventually`), `TraceDoubling` (`delta_iterate`, `gap_of_delta`), `SliceDoubling` (`defect_pow_two_le`) |

### The even and the odd trace: sign, count, magnitude (2026-11-17)

Tom: "didn't we have the mass gap as a 2nd or 1st eigenvalue"; "it will be even odd trace and some weight count
sign magnitude that ensures it's positive"; "write it in". In Lean: `YMGap/EvenOddTrace.lean`.

The gap is the ratio of the second eigenvalue of the transfer step to the first. In every finite volume it is
below one with no hypothesis (`FiniteVolumeGap.finite_volume_gap`), with a constant that tends to one as the volume
grows. The trace route bounds the same ratio uniformly in the volume (`TraceFamily.gap_of_traces`), and it does so
through an even and an odd trace:

| | The swap of two copies | The winding of a letter |
|---|---|---|
| **The split** | `Z(n)² = E + O` (two copies), `Z(2n) = E − O` (the swap inserted: one copy of twice the period) | `z_n = z_B(n) − (−1)ⁿ z_F(n)`: the two statistics add on the odd windings and subtract on the even ones |
| **Sign** (proved) | `O = ½ Σ_{i≠j} λ_iⁿ λ_jⁿ ≥ 0`, because every eigenvalue is nonnegative (reflection positivity); `O < E` (`oddTr_nonneg`, `oddTr_lt_evenTr`) | below the Hagedorn point of the bosonic count every factor `1 − z_n` is positive, whatever the statistics; the confined partition function with the signs is positive (`one_sub_zs_pos`, `confinedS_pos`) |
| **Count** (proved) | the pair (vacuum, vacuum) is in the even part and in no term of the odd part; `λ₁^{2n} s(n) ≤ O ≤ ½ (Z(n)² − λ₁^{2n})` (`oddTr_ge`, `oddTr_le`). Vector by vector this is "exactly one negative direction, the vacuum" (`KreinPencil.contractsAt_iff_no_negPlane`), and its size is paid back by `contractsAt_iff_pencil_paid` | a fermionic letter lowers the even windings (`zs_even_le`); with the signs the confined partition function is at most the one with every letter counted as bosonic (`confinedS_le`) |
| **Magnitude** | **`O / E = tanh(p(n)/2)`** with `p(n) = 2 log Z(n) − log Z(2n)` the doubling defect (`odd_div_even`). The fraction squares at each doubling (`Spectrum.p_double_le`). **That it is small at one box is T8: open** | `|z_n| ≤ z_B(n) + z_F(n)` (`abs_zs_le`); a trace dominated with the signs is dominated by the bosonic count, so `HolonomyTrace` applies (`dominated_of_dominatedS`). **`Dominated` itself is I1: open** |

The time reflection has the same shape: the reflection form is the even square minus the odd square, and
reflection positivity is "the odd part is dominated by the even part" (`KreinSquares.odd_le_even`).

So: the sign and the count are theorems. The magnitude, at one box, is the open input, in either column. Pure
Yang–Mills has no fermionic letters; the second column is stated for both statistics because the source
(hexagon:2611.00175, eq. (11)) is.

### Three lines of attack

Each line has construction steps (no new idea needed) and one input (where the rate has to come from).

**Line A: partition functions.** Stands on P1 and `partition_eq`.

| | Step | State |
|---|---|---|
| A1 | the recursion and the concentration of a trace | done (`TraceDoubling`, `TraceConcentration`); time direction on their kernel done (`SliceDoubling`) |
| A2 | join them for a family of spectra in two directions; countably many eigenvalues (T3, T4) | **done (2026-11-17)**: `TraceFamily` (`positivity_of_traces`, `gap_of_traces`), `TraceCountable` (`CSpectrum`, `gap_of_ctraces`). What stays a hypothesis: that `Z` is a trace in both directions (`hZ`, `hZ'`), which is A3 |
| A3 | Wilson tori with unequal periods and the transfer operator in each direction; the four-direction defect (T5, T6) | the recursion in any number of directions is **done (2026-11-17)**: `TraceDoublingFour` (`box_double`, `delta_double_four`, `delta_iterate_four`, `gap_of_delta`), threshold `2⁻¹⁴` in four directions. The tori and their transfer operators (T6) are construction, the largest piece, and now the next step of this line |
| A4 | from the gap of the transfer operators at every volume to `LatticeGapAbove`, then the terminal (T7) | **stated and on the route (2026-11-17, `TimeDefectRoute`)**: T7 is the closed statement `SliceTransferBridge`: for a family with `Makes` and a `Final`, a gap `Δ` of the time transfer spectra along the family (`FamilySliceGap`: at all large lattices `(N, p)` of the order, every non-top eigenvalue of the slice spectra at `C.beta N p`, side `C.side N p`, is at most `exp(−Δ a_N)` times the top one) gives `LatticeGapAbove` at some `ℓ + ℓ > 0` with `κ < 1`. Door `jointExistenceWithGap_of_sliceGap` (the proof of `jointExistenceWithGap_of_gap`, asked only for the family `constructed` returns, which has `Makes`). **T7 split in three and proved from its third part (2026-11-17, same file).** The first version (commit `d8bf74944`) called T7 construction; that was wrong: on a torus of finite period a pair is `Σ_{m,n} w_{mn} μ_nᵘ μ_mᵛ` over pairs of states, the ratio bounds `μ_n` only against the top state, and a term with an excited `m` can make the gap combination negative. **T7a** `TransferForm` (construction, not proved): at all large lattices the reflected pairs at the shifts 0, 1, 2 are limits of transfer forms with weights `w ≥ 0` over spectra with the Wilson traces (`PairRep`; `k = denominator N` steps per unit time, `a_N = 1/denominator N`, so with `ℓ = 1/2` no shift falls off the lattice); tools: their `closed_eval`, `TimeKernel.learns`, reflection positivity. **T7a split (2026-11-17, `TransferTrace`):** T7a-i **proved**, the linear algebra: for a Hermitian `H`, `tr(A* Hᵘ A Hᵛ) = Σ |B_{nm}|² λ_nᵘ λ_mᵛ`, `B = U* A U` (`trace_pair`), so quadrature pairs give a transfer form with `w = |B_{nm}|² λ_top^{R+2k}/z ≥ 0` (`QuadPairs.toPairRep`); T7a-ii `QuadratureForm` **open**: their reflected pairs as limits of `re tr(A* Hᵘ A Hᵛ)/z` for quadrature matrices of `heat` and of the insertions (`closed_eval`, `learns`, the time reflection taking the future slab operator to the adjoint of the past one); `transferForm_of_quadrature`, `QuadThermal`, `thermalVanishes_of_quadThermal`, door `jointExistenceWithGap_of_timeDefect_quad`. **T7b** `gap_form_ge` (**proved**): `κP₀ − (1 + κ)P₁ + P₂ ≥ −Θ/4` with `Θ` the excited-state part of the pair at shift zero (top state: `(a − 1)(a − κ) ≥ 0`; excited: `a² − (1 + κ)ab + κb² ≥ −b²/4`); `PairRep.gap` in the limit. **T7c** `ThermalVanishes` (**open; analysis**): a transfer form whose excited-state part is eventually at most `ε`; contains T7a. **`sliceTransferBridge_of_thermalVanishes`: T7 from T7c**, with `ℓ = 1/2`, `κ = e^{−Δ}` (the ratio `exp(−Δ a_N)` over `denominator N` steps). `thermalPart_le` (`Θ ≤` row weight `·` excited trace) and `Spectrum.s_le` give `thermalVanishes_of_byDefect`: T7c from `ThermalByDefect` (row weight times `D e^D` small, `D` the time defect at the torus's remaining period), sufficient, not necessary (the row weight is that of their renormalised insertions; whether it stays bounded as the cutoff is removed is not known). Doors `jointExistenceWithGap_of_*_thermal`, `jointExistenceWithGap_of_timeDefect_byDefect` |
| A4′ | **the input split, in the time direction only (2026-11-17, `OpeningTrace`, `OpeningTraceWilson`).** With `D(N, n)` the time defect at time period `N` and spatial side `n`: (b) **size**, `4c·D(N₀, n₀) ≤ ρ < 1` at one box (`TimeDefectSmall`); (a) **shape**, `D(2N, 2n) ≤ c·D(2N, n)` along the one diagonal `N = 2ᵏN₀`, `n = 2ᵏn₀` (`DiagonalGrowth`: doubling the space multiplies the time defect by at most a constant). Then `4c·D(2ᵏN₀, 2ᵏn₀) ≤ ρ^{2ᵏ}` and every eigenvalue ratio at side `2ᵏn₀` is at most `e^{log ρ/N₀}` (`diag_iterate`, `gap_of_timeDefect`). **On their kernel today, no T6:** the time half of the positivity is proved for every `β ≥ 0` (`OpeningTraceWilson.timeConcentrates`), and the space is doubled in all three directions at once, which their lattice allows; `wilson_gap` is the volume-uniform ratio of the slice spectra from (a) and (b), `wilson_gap_strong` from (a) alone at `8cβE ≤ ρ`. Against T8: (b) is weaker than T8's input (`timeDefectSmall_of_delta`; in four directions the threshold is `1/32` against `2⁻¹⁴`), but (a) is asked at every scale, which T8 does not ask: **a split of the difficulty, not a weaker statement**. (a) alone is empty (`k` degenerate vacua satisfy it with `c = 1`). Under `PairGrowth` (each one-direction defect at most doubles when another direction is doubled) the box defect and the one-direction defects agree up to `2^{d+1}` (`delta_le_sum`, `D_le_delta`). Calibration (`scratch_opening_trace/`): growth at every box is false (2D Ising, β = 0.3: ratio 188 at `N = 32`), which is why (a) is on one diagonal; on diagonals of small aspect ratio the ratio is below the extensive value away from the transition and up to 2.8 times it near it, at the sizes computed; **corrected by `scratch_opening_growth/` (row A4″):** on taller diagonals the `c` that (a) needs is larger, 6.9 times the extensive value at β = 0.30 on the diagonal `(8, 2)` and about 20 times near `β_c`. On the exact `ℤ₂` gauge tori the time defect at the smallest box is below the three-direction threshold `1/16` up to about β = 0.29, where the box defect met no threshold. **On the route (2026-11-17, `TimeDefectRoute`):** `FamilyTimeDefect` asks (a) and (b) at every large lattice `(N, p)` of the family, at a box `(N₀, n₀)` with `C.side N p = 2ᵏn₀` and `log ρ / N₀ ≤ −Δ a_N` (time extent at most `|log ρ| / Δ` in physical units: the box of fixed physical size), at the family's coupling; `sliceRatio_of_timeDefect` is `wilson_gap` there, and `jointExistenceWithGap_of_timeDefect` gives the terminal from `FamilyTimeDefect` and T7. `beta_nonneg` (the family's coupling is positive, from `Selected.represents` and `Fits.delayed`) is proved, not asked | (a) and (b) open; the reduction and the door proved |
| A4″ | **input (a), the shape, worked (2026-11-17, `OpeningGrowth`).** (i) **In space-defect form.** With `S(M; n) = s·log Z(M; n) − log Z(M; 2n)` the spatial doubling defect (`s` copies; `s = 8` on their kernel): `D(N; 2n) − s·D(N; n) = S(2N; n) − 2·S(N; n)` (`mixed_time_space`), so (a) ⇔ `S(4M; n) − 2·S(2M; n) ≤ (c − s)·D(2M; n)` on the diagonal boxes (`diagonalGrowth_iff_space`, `wilsonDiagonalGrowth_iff_space`); at `c = s` (a) says that doubling the time period at most doubles the space defect (`diagonalGrowth_extensive_iff`). (ii) **What the recursion uses is less.** `DiagonalSquare D K N₀ n₀`: on the diagonal, once `K·D(M, n) < 1`, `D(2M, 2n) ≤ K·D(M, n)²`. (a) and `TimeConcentrates` give it with `K = 4c` (`diagonalSquare_of_growth`; the converse is not claimed), and `wilson_gap_of_square` is `wilson_gap` with (a) and (b) replaced by `WilsonDiagonalSquare a β K` and `K·D(N₀, n₀) ≤ ρ`. (iii) **A model class where (a) holds at every box with `c = 2^d`:** a time defect that is an image sum of a nonnegative kernel, `D(N, n) = n^d Σ_x κ_N(nx)` (`ImageSum`, `growth_of_imageSum`); independent bosonic modes whose mode functions `log coth(N E(θ)/2)` have nonnegative summable cosine coefficients are in it (`fock_timeDefect`, `torus_sum_cosSeries`: Poisson summation on `(ℤ/n)^d`, `fock_growth`). That the free lattice scalar is in the class is numerical only (ratios never above `2^d` for `d = 1, 3`); the Wilson theory is not known to be, and 2D Ising is not. Receipt `scratch_opening_growth/` (2D Ising exact by Kaufman's formula, 7 couplings × 10 diagonals): the route through (a) closes on 16 of 70, the route through the square on 33, never the reverse; at `β_c` both fail, as they must (`D(2M, 2n) = D(M, n)` at a scale-invariant point). **What did not work:** reflection positivity gives only `D ≥ 0`, `S ≥ 0` and the squaring in time, and (a) needs an upper bound on the defect of the larger box; exchanging time with a spatial direction leads to tori with unequal spatial periods (T6) and does not close; no universal `c` follows from positivity and the lattice symmetry alone (2D Ising has both and needs `c ≥ 188` on the diagonal `(16, 2)` at β = 0.3) | (a) and `WilsonDiagonalSquare` open on their theory in every regime; `TimeDefectRoute.FamilyTimeDefect` still asks (a), a family version with the square is not written |
| A4‴ | **input (b), the size, proved at a tall box (2026-11-17, `OpeningSize`).** For every `β ≥ 0`, every side `n₀ > 0`, every `c ≥ 0` and `ρ > 0`, (b) holds at `(N₀, n₀)` for all large `N₀` (`exists_tall`); a sufficient period is `(N₀ − 1)·e^{−2β·#links} ≥ 2βE + log(8c/ρ)` (`timeDefectSmall_of_period`), exponential in the spatial volume. How: the Doeblin floor of `EigenRatio` applied to each quadrature matrix of `heat`, so every quadrature spectrum has non-top over top at most `1 − e^{−2β·#links}` (`sample_eigenvalue_le`, `slice_spectrum_ratio`: the `FiniteVolumeGap` constant on the spectra `wilson_gap` uses), and the bound survives the limit that defines `periodZ`: `defect(N) ≤ 2e^{2βE}·ratioR^{N−1}` (`defect_le_explicit`). `wilson_gap_tall` is `wilson_gap` with (a) as the only input. **What it costs:** the ratio delivered is `exp(log ρ/N₀)`, about the finite-volume Doeblin ratio of the starting side, a gap exponentially small in the starting volume; it holds at fixed `β` and does not supply `FamilyTimeDefect`, whose box has fixed physical size; and at a tall box (a) reads as: the finite-size gap does not decrease under spatial doubling up to `O(1/N₀)` and the number of low states grows by at most `c` (a reading, not a theorem). Receipt `scratch_opening_size/` (exact `ℤ₂` tori, slices 2×2, 3×3, 4×4, `c = 4`, `ρ = 1/2`): the smallest `N₀` for (b) at side 2 is 2, 2, 5 at β = 0.10, 0.25, 0.50 and 19, 59, 482 at β = 0.76, 1.00, 1.50; on the confined side (b) and the first step of (a) hold together from that `N₀`; at and past the transition no `N₀ ≤ 2000` satisfies both, and `λ₂/λ₁` rises with the side (0.92, 0.98, 0.995 at β = 1): the flux sectors | (b) closed as a statement at one box at fixed `β`. **(a) and (b) are tied through `c` and `N₀`:** what is open is (a) at a box where (b) holds, or `WilsonDiagonalSquare` with its size condition (row A4″) |
| A4ᵇ | **the route along their own blocks (2026-11-17, `BlockRoute`; Tom: "can you use it in the proof and wire").** **Fact, read in `YM/Lattice/Scale.lean` (`Schedule`):** `side m p = period p · denominator m`, `denominator m = block 0 ⋯ block (m−1)`, every block odd and at least 3 (`block_odd`, `block_large`), `4 ∣ period p` (`period_four`), spacing `a m = 1/denominator m`. So the power of two in the side is fixed by the physical period and does not grow with the cutoff: the doubling route (`FamilyTimeDefect` asks `side = 2ᵏn₀`) can move along the period only, and removing the cutoff multiplies the side by odd numbers `≥ 3`. The step that fits a block is the winding of the trace by the block's size (`b = 3`: the tripling of `KerrOrbits`). **Proved:** for a spectrum `p(bN) ≤ 2(p(N)e^{p(N)})^b` for every `b ≥ 1` (`p_mul_le`, from `s(bN) ≤ s(N)^b`), so the doubling defect serves every block size; on their kernel at every `β ≥ 0` (`defect_wind_le`, `blockConcentrates`); the recursion with any factors `b_k ≥ 2`, growth constants `c_k` and one constant `A` with `2c_k e^{b_k} ≤ A^{b_k−1}`: `A·D(W_kN₀, W_kn₀) ≤ ρ^{W_k}` (`block_iterate`), hence the ratio `exp(log ρ/N₀)` at the side reached (`sliceRatio_of_block`); `side_eq_blocks`: the side at the level `m + q` is the side at the level `m` times `block m ⋯ block (m+q−1)`, so the factors may be the family's own blocks; **the doors** `jointExistenceWithGap_of_blockDefect` (with T7), `…_thermal` (with T7c), `…_byDefect`, from `FamilyBlockDefect` (`FamilyTimeDefect` with the factors free). **Not obtained:** either input. The diagonal is at one coupling (that of the lattice it ends at), so its smaller boxes are not the family's coarser levels; `partition_eq` is not used and the step from one level's coupling to the next is not here. With all factors two the constant is `2e²c` against `4c`, so the doubling door is kept | inputs (a) `BlockGrowth`, (b) `BlockDefectSmall` along the family, and T7c, open; the reduction and the doors proved |
| A5 | **the input (T8):** the defect below the threshold at one box. Two sources on record: a trace `Dominated` by a confined holonomy integral (track I, I1); a certified box (track H, H2). **The first is on the route (2026-11-17, `TimeDefectRoute`):** `FamilyDominated` (at every large lattice of the family, the slice spectra dominated by a confined holonomy integral whose letters weigh at most `exp(−Δ a_N)`) gives the ratio by `HolonomyTrace.ratio_le_max_letter` (`sliceRatio_of_dominated`), door `jointExistenceWithGap_of_dominated` with T7. Bosonic letters only (pure Yang–Mills) | open |
| lab | the exact `ℤ₂` tori: compute the defect against `2⁻¹⁰`; the calibration says a box of about twelve correlation lengths in four dimensions | **run (2026-11-17)**, `scratch_small_torus/RESULTS.md`, second part. The three-direction defect at the smallest box (2³ → 4³) is `2.99·10⁻⁴` at β = 0.05: below the two-direction yardstick `2⁻¹⁰ = 9.8·10⁻⁴` but above the three-direction threshold `2⁻¹² = 2.4·10⁻⁴` proved the same day (`TraceDoublingFour`), and it grows with β (`4.7·10⁻³` at 0.10). So at the smallest box no coupling of the table meets the proved threshold. At β = 0.10 the box is 18.5 no-flux correlation lengths wide and still fails: the scalar calibration does not carry over, and the reading (not tested) is that the flux states round a period carry the defect. On the deconfined side the time defect sits at `log 4`, the number of flux sectors of the slice: the defect counts degenerate vacua |

**Line B: correlations.** Stands on P2, P3.

| | Step | State |
|---|---|---|
| B1 | `ConditionalDecay`: the fluctuation of one step given the coarser field. Their small-field bounds are the input; the tensorised contraction of `SliceTensor` is the shape of the estimate | open; "heavy, of a known kind" |
| B2 | `ProjectedDecay` from `ReferenceGap`: locality of the conditional expectations up to tails | open |
| B3 | with B1 and B2 the project's `sorry` is `ReferenceGapAbove`: one lattice theory at unit spacing, no continuum limit, asked only at a reference coupling above `6.5·10⁵` (`jointExistenceWithGap_of_descentAbove`, `ReferenceCoupling.lean`: their family carries a `Final`, so `final_bar_gt` bounds its coupling). **On the level lattices (2026-11-17, `LevelRoute`, plan B2 of the wiring list):** the passage from `ClustersOnLevels` to the terminal is proved (`read_clusters_level_generic` with on-level approximants, `dense_levelGen`, `read_clusters_level`, `hierarchy_timeClusters_level`, phases by `phasesAgree_of_uniqueHeat`), so the same door holds with both decay statements asked only at the sites their descent covers: `ProjectedInputRefOn`, `ConditionalInputOn`, `jointExistenceWithGap_of_descentOn` (with `ReferenceGapAbove`), and `jointExistenceWithGap_of_levelClustering` from `ConstructedLevelClustering` | follows; the door is proved |
| B4 | **the input (`ReferenceGapAbove`; weaker than `ReferenceGap`, `referenceGapAbove_of_referenceGap`):** the gap of the reference-level theory at a coupling above `6.5·10⁵` (sharp threshold `896677.2`), more than `10⁸` times the window of the cluster bound, and without reflection positivity of the level law (F2). Two sources on record: Deligne on the part between classes (the fifteen classes at zero coupling are the first object to build) together with a contraction within a class (both proved for one holonomy per class with no spatial plaquette, `ClassHolonomy.lean`; for words of a gauge field on a lattice of each class, the square norm but not the loss, `WordHalfStep.lean`, with no spatial plaquette and no lattices entered); the letter in the vacuum's law (`r₀`) | open |
| B4′ | **the classes on two clocks (2026-11-17, `ClassClock`; Tom: "try both", "blocking is on the way to the proof are they the same thing consider complex time").** One proved core: `t` half-steps with a holonomy contract a mean-zero observable by `ρᵗ`, `ρ = max(4q/(q+1)², ℓ²)` (`sqNorm_iterate_le`), so `\|⟨f, Sᵗh⟩\| ≤ a b e^{−Δ₀ t}`, `Δ₀ = −½ log max(ρ, ½)` (`abs_pair_iterate_le`). **Reading A** (the half-step is the time step): `ClassTimeModel` (the reference-level two-point function at time distance `t` is `⟨EΦ, Sᵗ E₀Ψ⟩`) gives `ReferenceClusters` (`referenceClusters_of_classTime`), so `ClassTimeInput ⟹ ReferenceGapAbove`, door `jointExistenceWithGap_of_classTime`. **Reading B** (the half-step is the blocking step): `ClassBlockModel` (the projected and conditional terms at distance `r` bounded by `⟨f, S^{J(r)} h⟩` with a clock `J(r) ≥ c r − c₀`) gives `ProjectedDecay` and `ConditionalDecay`, door `jointExistenceWithGap_of_classBlock` with no other input. The family is a parameter of both models (`ClassTimeModel A F`, `ClassBlockModel C F`); the inputs ask for some family with the bound and `κ < 1` and a model on it (B4″ fixes it at 23). **The two are one contraction on two clocks:** in complex time `log α = log √q + (angle)`, the real part is the logarithm of the scale; on that clock (`J(r) ≥ log r / log b − 1`) the contraction is only `e^{Δ₀} r^{−Δ₀/log b}` (`power_of_log_clock`), a scaling dimension, so B reaches the terminal only if blocking acts as a step of Euclidean time (the linear clock), which is A. Why each model may be empty: their level-0 lattice is `ℤ⁴`, one class, where the bound is empty; the proved contraction has no spatial plaquette; the within-class rate is the Doeblin floor `≈ 1 − 10^{−564000}` at `β > 6.5·10⁵` | open; the reductions proved |
| B4″ | **the classes at the Leech prime 23 (2026-11-17, `Level23`; Tom: "at d-24 don't we have the monster leech and the invariants and the primes set", "and d8 as well", "Yes, port 23").** Ported from rh-lean `MonsterFlip.lean` (section "p = 23") with FLT's `Φ₂` restated at this pin. The three supersingular `j`'s mod 23, `0, 1728, 19`, all fixed by Frobenius (23 is a Monster prime: the flip is trivial); **`B₂(23)` is the `Φ₂`-correspondence on them** (`fibrePoly_phiTwo_ssJ23`), so the classes are curves and the half-steps their 2-isogenies; masses `2, 3, 6`, total `11`. **Golden identity** `B₂² + B₂ = 1 + 𝟙mᵀ` (`brandt23_golden`): off the constants the table is `(−1 ± √5)/2`. **Proved, no hypothesis:** the walk contracts by `(3 + √5)/18 = (φ/3)² ≈ 0.291` (`level23_two_contracts`, `rate23_eq`), hence the Ramanujan bound (`level23_two_ramanujan`), the loss contraction at every half-step (`level23_two_sqLoss`), Poincaré and entropy at `(5 − √5)/6 ≈ 0.460` against `(√2 − 1)²/3 ≈ 0.057` from the bound (`level23_two_poincare`, `level23_two_dissipation`), and with a holonomy the rate `max(8/9, ℓ²)` (`level23_two_holonomy`; `ClassHolonomy` states the between part with Ramanujan's κ). **Doors:** `ClassTimeInput23 ⟹ ClassTimeInput` and `ClassBlockInput23 ⟹ ClassBlockInput` (the bound and `κ < 1` supplied), `jointExistenceWithGap_of_classTime23`, `jointExistenceWithGap_of_classBlock23`. Not in Lean: that the three `j`'s are supersingular (classical; Sage receipt `scratch_level23/`), Deuring's correspondence with the quaternion order. The map from their `ℤ⁴` to the three curves is still the open model | the family, the bound and the doors done; the models open |
| B4‴ | **the flip of the fifteen classes at 167 and its golden plane (2026-11-17, `Flip167`; Tom: "Trust it for now.. we can build the model and see if its close and then chase that in lean", "Yes, the flip first").** The level's own operator at 167 is a permutation of the classes (Sage `hecke_matrix(167)`): it exchanges two pairs and fixes eleven (`flip167`, `flip167_involutive`, `flip167_fixed`). The tables of norm 2 and 3 are unchanged when both classes are flipped, so the half-steps commute with the flip (`brandt167_flip`, `step_two_flip`, and the same for 3). The observables that change sign under the flip are a plane, of weighted sum zero, kept by the half-steps; on it `B₂² + B₂ = 1`, `B₃² + B₃ = 1` and `B₃ = −1 − B₂` (`golden_two`, `golden_three`, `two_three_conjugate`), and one half-step contracts the square norm by `(φ/3)² = (3 + √5)/18` at norm 2, the rate of the three classes at 23, and by `(φ/4)²` at norm 3 (`odd_two_contracts`, `odd_three_contracts`). With LMFDB taken as given (`scratch_lmfdb/`): this plane is the newform `167.2.a.a` over `ℚ(√5)`, the flip's sign is the sign of the functional equation, and its two L-functions are the two that vanish at the centre. | proved on the tables; that the table is the level's operator, that the plane is the newform, and everything about L-functions are not in Lean |
| B4⁗ | **the bound of Ramanujan at level 167 at 25 norms (2026-11-17, `Ramanujan167a`, `Ramanujan167b`; Tom: "Ramanujan at more primes").** With the norms 2 and 3 of `LatticeClasses`, the bound is now proved for the half-steps of every prime norm below 100: for each of the 23 norms from 5 to 97 the table `B_q(167)` of the fifteen classes and an exact certificate, checked by the kernel through `ramanujan_of_certificate` (`level167q<q>_ramanujan`, `ramanujan_5_to_43`, `ramanujan_47_to_97`). So at each of these norms the loss of every class observable contracts by `4q/(q + 1)²` and the entropy is dissipated at the rate `(√q − 1)²/(q + 1)`, with no hypothesis. The modules are written by `scripts/ramanujan167.sage`. | each norm has its own certificate: the bound for all primes at once is Deligne's theorem, not in Mathlib; the tables are Sage's and are not tied in Lean to the Brandt matrices or to LMFDB's polynomials (compared in `scratch_lmfdb/model.sage` only) |
| lab | the exact `ℤ₂` tori: `r₀` against the box and the coupling (done to 20 and 24 plaquettes) | partly run |

**Line C: certificates.** Stands on P6. Tracks H and I.

| | Step | State |
|---|---|---|
| C1 | the four abstract steps of the bootstrap paper, here (H0a) | not started; Mathlib only |
| C2 | the lift, the approximate lift and slackness for a positive form (H0b) | not started |
| C3 | the word-certificate door to the terminal (H1) | not started |
| C4 | **the input:** an exact sum rule that words satisfy and a free massless field's words do not | open; the design question of track H |

**Not steps: research questions**, each with the place it would enter. The method of the `O(n)` proof for plaquettes
(C5; it would give `ReferenceGap` directly). Curvature summed along the flow (Γ10; it would enter at B1 and B4).
The annulus identity (H3; flux sectors and the area law). Extremality of the transfer spectrum (H4).

### Facts still to settle, each a reading of their Lean

| | Question | Why it matters | State |
|---|---|---|---|
| F1 | Does the partition function cross the levels | whether Line A needs a bridge | **settled: yes**, `partition_eq` |
| F2 | Is the law at a level reflection positive (does their block step commute with the time reflection) | whether transfer-operator arguments can run at the reference level, or only on the fine lattices | **partly read (2026-11-17).** The block density is covariant under the signed permutations of the axes about a coarse site (`YM/Branch/Covariant.lean`: `channel`, with `prediction_channel`, `noise_channel`) and under gauge transformations (`covary`), so a level law is invariant under the lattice reflections. Reflection *positivity* at a level was not found (searched `reflect` in `YM/RG`, `YM/Branch`, `YM/Pressure`, `YM/Lattice`), and it does not follow at once: the kernel's frames read a patch around each coarse site, which straddles a reflection plane through that site. Until it is shown, transfer-operator arguments run on the fine lattices (P1). **Second reading, same day (`scratch_reading_F2_F3/NOTES.md`, commit `21a39a3ff`), agrees and settles the use:** `BlockControl.symmetric` over `Signed` gives the invariance; the frames read boxes of half-width `(J+3)L ≥ 21` fine sites that straddle the plane, so positivity of a level law does not follow and is not in their library. It blocks a transfer step run on a level's law; it does not block Line A, whose positivity is on the fine tori and crosses the levels by `partition_eq` |
| F3 | How large is the reference coupling | the distance between the proved window and the reference level | **settled for their construction (2026-11-17).** For a family with `Makes` alone, `Fits` gives `1 < hatBeta m` and the small-field inequality at each level, with `hatBeta m = bar + slope · scale m`, `slope = 11·casimir/(24π²)`; `schedule.Gentle` is an asymptotic condition and does not stop one block from stepping over the window where the inequality fails. For the families their theorem delivers it is stronger: `Spec.Calibrated` carries a `Bar` (`YM/Price/Intent.lean`) with `threshold : ∀ x, value ≤ x → (√x)⁻¹ exp((log log x)²) ≤ 1`, the inequality at **every** `x` above the value, and `Paid.bar : clock.bar = Y.value` (the calendar is `book`, `YM/Price/Waits.lean`). The inequality fails between about `84` and `e^{13.7} ≈ 8.9·10⁵` (it is `(log log x)² ≤ ½ log x`), so `bar ≥ 8.9·10⁵` for a calibrated family. Every `Final` carries `calibration`. **Receipt (`scratch_reading_F2_F3/`, Sage, 25 digits):** the inequality holds on `[1.7911, 83.769]` and on `[896677.2, ∞)` and nowhere else; a history whose `bar` is in the lower branch must cross the gap in one block and its blocks never decrease after (`sameFactor`, `monotoneL`, `mono`). Their colours are orthonormal for `−(1/N) tr(XY)` (`YM/Gauge/Colors.lean`), so `casimir = 2N²` for SU(N) and `slope = 11·2N²/(24π²)`, the one-loop coefficient for `β = 2N/g²` (derived from the definitions, not in Lean): the crossing block has `log(block) ≥ 2.41·10⁶` (SU(2)), `1.07·10⁶` (SU(3)). **In Lean (`YMGap/ReferenceCoupling.lean`, 2026-11-17):** `smallField_fails` (the inequality fails at `exp(exp(13/5))`), `Bar.value_gt` (every `Bar` exceeds `6.5·10⁵`), **`calibrated_bar_gt`**, **`final_bar_gt`**: the reference coupling of every family their theorem delivers exceeds `6.5·10⁵`, the chain traced in Lean (`Calibrated` gives `C.path = B.bake.make F`, which is `⟨B.a, F⟩` by `Recipe.make`; `B.valid.bar`); `Levels.smallField_bar` for any history. **On the route (2026-11-17):** `ReferenceGapAbove` (the reference-level gap asked only above `6.5·10⁵`) with `jointExistenceWithGap_of_referenceAbove` and `jointExistenceWithGap_of_descentAbove`; Line B's input is now that statement. Not done: the sharp `896677.2` in Lean; `casimir = 2N²` in Lean |
| F4 | The threshold of the four-direction recursion | the size of the box in T8 | **settled (2026-11-17), `TraceDoublingFour`.** In `d` directions: box defect at most `θ_d = 4^{−(d+3)}` gives the defect of the doubled box at most `4^{d+1}` times its square, and `4^{d+1} θ_d = 1/16`. `θ₂ = 2⁻¹⁰` (the two-direction file's number, recovered exactly: `delta_double_two`), `θ₃ = 2⁻¹²`, `θ₄ = 2⁻¹⁴`. Each direction costs a factor 4 in the threshold. The proof is an induction over the set of doubled directions, and needs the doubling statement for every subset. The papers' propositions (`prop:trace-doubling`, `prop:criterion`) are for two directions only. Sufficient thresholds: nothing says they are sharp |

### The order

1. F2 and F3: two readings of their Lean. They fix the arena and the distances.
2. The laboratory, on the `ℤ₂` code that exists: the doubling defect (Line A; **run**, see the lab row of Line A), and the extremality test (not run).
3. Line A construction: A2 (**done**), then A3 (the recursion **done**; next: join `TraceFamily` to `TraceDoublingFour`, then the Wilson tori with unequal periods, T6). Since `OpeningTrace` (row A4′) the time-direction split needs no T6: its next step is T7 for the slice spectra, and the two inputs (a), (b). T7 is stated (`SliceTransferBridge`) and the route to the terminal is written (`TimeDefectRoute`, 2026-11-17); T7 is proved from T7c (the excited-state part of the pairs vanishes along the family), with T7b proved; what is left on this line is T7a (construction), T7c (analysis) and the inputs.
4. Line C: C1 and C2 (short, Mathlib only), then C3.
5. Line B: B1.
6. The classes at zero coupling (B4's first object): the three supersingular curves at 23 (`Level23`, row B4″: the family, its bound and the doors done) and the fifteen at 167.
7. The inputs A5, B4, C4 are the open mathematics. Whichever the laboratory favours goes first.

## Status, 2026-11-15 evening: progress and where we are

**In one line.** The mass gap of the OpenAI theory rests on one open inequality. Nothing proves it. Today's work
stated that inequality in the thesis's terms and pinned down what is missing.

**Proved, in Lean** (no `sorry` outside `Challenge.lean`; each file checked alone with `lake env lean`):

- the OpenAI theory exists (their theorem, built here);
- if the one-scale inequality holds, the theory has a mass gap and a unique vacuum (`TheirTheorem.lean`);
- if the gap inequality alone holds (`OneScaleGap`: reflected two-point pairs, no vacuum subtraction), the theory
  has a mass gap (`PhaseGap.lean`, `jointExistenceWithGap_of_gap`); the unique vacuum is not needed for the terminal;
- if each single word's reflected two-point function in the mixed state converges exponentially at one rate
  (`MixedWordDecay`: no linear combinations, no uniformity, any limit), the theory has a mass gap (`WordDecay.lean`,
  `jointExistenceWithGap_of_mixedWordDecay`); the gap inequality implies it (`mixedWordDecay_of_gap`);
- the single-word statement without its constants (`LossContraction.lean`): with `D_k = Re C(ks) − Re C((k+1)s)` the
  loss of a word's reflected two-point function over one step, `D_{m+1} ≤ κ D_m` at arbitrarily late steps for
  every word (`WordLossContraction`) is equivalent to `MixedWordDecay` (`wordLossContraction_iff_mixedWordDecay`).
  The loss is logarithmically convex in the step, so the late steps are the hard ones. In nats: every word's loss
  is compressed by at least `Δ` per unit time at arbitrarily late steps (`WordCompressionRate`,
  `wordCompressionRate_iff_lossContraction`), and the compression per step never increases
  (`wordCompression_succ_le`);
- the thesis's entropy on the walk, for every reversible walk (`WalkEntropy.lean`, from the Turok correspondence):
  `dR/dt = −½ Σ c_ij (f_i − f_j)²/(f_i f_j)` for `R(f) = −Σ π_i log f_i`, the second law for one step, and the
  entropy's rate at least the loss of `log f`. The Yang–Mills transfer step in time is not yet stated as such a
  walk;
- the same at every level of their renormalisation group (`LevelEntropy.lean`): the step down and back is a
  reversible walk for the level law, its loss is the mean conditional variance, and for `a₀ ≤ f ≤ M` the entropy
  `−⟨log f⟩` drops by at least the loss over `4M²` at each step and through every level (`levelR_step`,
  `levelR_descent`). No rate, and nothing in the time direction at a level;
- a block step on `E₈` by its two multiplications (`E8Block.lean`): the octonion half-step (`ᾱ(αx) = N(α)x`, the
  eight-dimensional form of `HalfBlock.lean`) and the icosian step by `φ` (a bijection of the lattice; one
  four-dimensional space stretched by `φ`, the other shrunk by `1/φ`; the field norm kept; the `E₈` form
  log-convex in the level). Lattice algebra only: no gauge field, no kernel, no contraction;
- the half-step between lattice classes (`LatticeClasses.lean`): for a reversible walk that contracts by `κ` off
  the constants, the loss of every observable contracts by `κ` at every step (`Walk.sqLoss_step_le`: the shape of
  `WordLossContraction`), with a Poincaré inequality and a rate for the entropy. For a family of lattice classes
  with the bound of Ramanujan and Deligne, `κ = 4q/(q+1)²`. Proved with no hypothesis at level 11 (two classes)
  and at level 167 (fifteen classes) for the norm 2 (`8/9`) and the norm 3 (`3/4`), by exact certificates
  (`ramanujan_of_certificate`). Observables of the class only;
- a field over the lattice classes (`ClassField.lean`): under a consistency hypothesis on the laws, the class
  profile of every observable of the field is carried by the family's walk, so with the bound its variance over
  the classes contracts by `4q/(q+1)²` per half-step (`classProfile_contracts`). An observable on which the
  half-steps agree loses nothing (`sqNorm_of_agree`), so the contraction does not hold for all observables of the
  field. No gauge theory is constructed;
- the lattice letter and the plaquette letter (2026-11-16; `LatticeLetter.lean`, `PlaquetteLetter.lean`,
  `UnitaryCommutant.lean`, `SpecialUnitary.lean`, `PlaquetteDecay.lean`): from the submission's slice kernel, the
  one-link weight gives a vacuum weight `linkZ` and a letter `letter β = ⟨Re tr g/d⟩_β`; every matrix entry of a link
  is an eigenfunction of the one-link kinetic step with eigenvalue `letter` relative to the vacuum; the trace of a
  spatial plaquette is an exact eigenfunction of the kinetic step with eigenvalue `letter⁴`; Schur's lemma for
  `U(d)` and `SU(d)` removes the hypothesis on the representation; after `t` steps the plaquette carries
  `letter^{4t}` in any volume (`plaquette_decay`). Zero spatial coupling only. `LetterCoupling.lean` then gives the
  coupling with `letter⁴ = 1/q` (see "Where (1) and (2) stand" below);
- the letter as a flip and through the potential (`LetterFlip.lean`, 2026-11-16, from the thesis): the letter is `1 − 2·(flip fraction)`; for the full step `T = D K D` the second eigenvalue is at most the letter for every potential and volume (`letter_through_potential`, abstract form), while the first eigenvalue is bounded below only by `⟪D e, e⟫²`, an extensive quantity, so the ratio is not controlled; and a scale-invariant `L` has doubling defect `3L` (`delta_scale_invariant`), so T8 can hold only past the scaling regime (thesis calibration: about 9.4 correlation lengths in two dimensions, 12.4 in four, in free models); on the submission's kernel itself: `heat = D · kin · D` (`heat_eq_evenPart_mul_kin`), the dressed plaquette is carried to `letter⁴` times itself (`heat_dressed_plaquette`), and the letter bound holds for `heat` under one named hypothesis, `KineticContraction` (`heat_form_le_of_kineticContraction`); the tensorisation over the links is proved abstractly (`TensorContraction.lean`, `form_list_prod_le`, `form_gauge_le`: commuting one-link contractions with commuting averages give the same contraction on the slice, gauge average included); the one-link contraction is proved (`KineticDoeblin.lean`: `linkStep_sq_le`, constant `1 − e^{−2β}/linkZ`, with `linkStep_const`, `linkStep_sq_le_all`, `linkStep_symm`); the steps on a slice are built and tensorised (`SliceTensor.lean`: `norm_prodOp_le`), and **`KineticContraction` is proved** with the constant `1 − e^{−2β}/linkZ` for every `β ≥ 0` and every volume (`KineticSlice.lean`: `kineticContraction`), so the letter bound on `heat` holds with no hypothesis (`heat_form_le`); in the same units the first eigenvalue is at least `linkZ^{#links} exp(−β ∫ V)` (`FirstEigenvalue.lean`: `heat_vacuum_ge`) and the second at most `linkZ^{#links} (1 − e^{−2β}/linkZ)` in min–max form (`heat_second_le`), so there is a gap in the window `1 − e^{−2β}/linkZ < exp(−β ∫ V)` (`heat_gap_window`), which closes as the volume grows: the kinetic vacuum is the wrong unit at large volume; measured against the first eigenvalue directly: relative to a positive continuous eigenfunction `Ω` of the transfer operator, `λ₁ ≤ (1 − e^{−2β·#links}) λ₀` at every `β ≥ 0` (`EigenRatio.lean`: `heat_form_le_of_eigenfunction`, `heat_second_le_of_eigenfunction`, by the Schur test on the kernel above its floor); the eigenfunction exists (`PositiveEigenfunction.lean`: `exists_pos_eigenfunction`, Jentzsch for a kernel with a Doeblin floor, by power iteration), so the finite-volume gap holds with no hypothesis (`FiniteVolumeGap.lean`: `finite_volume_gap`, `second_eigenvalue_le`); **open: a constant that does not tend to 1 with the volume — the floor `e^{−2β·#links}` is a whole-slice Doeblin constant, and replacing it by a per-link one is the tensorisation relative to the true ground state, which is the mass gap itself** (the sharp constant, the largest nontrivial letter, needs Peter–Weyl);
- the mass gap in complex time (`ComplexTime.lean`): for every state `‖∫ e^{−τE} dμ_ψ − μ_ψ{0}‖ ≤ μ_ψ(univ) e^{−Δ·Re τ}`
  for `Re τ ≥ 0`, uniformly in `Im τ`; on the imaginary axis the function is the real-time evolution; and for the
  construction's hierarchies the gap is exactly diagonal decay of words in the selected phase
  (`hasMassGap_iff_diagonalDecay`). A restatement and a converse, not a proof of decay;
- the inequality holds at strong coupling, `|β|` below about `0.004`, with the infinite-volume limit
  (`TimeClustering.lean`, `InfiniteVolume.lean`);
- the inequality is equivalent to: a gap above the ground space together with a unique vacuum
  (`SecondDifference.lean`); the thesis's pencil having Krein index one, pole-paid positivity, the swap by sector, the
  area of every pair of vectors (`KreinPencil.lean`); the area statement on two copies of Wilson's law
  (`ReplicaArea.lean`); a Hecke step at any `q`, at its own time (`HeckeStep.lean`).

**Open.**

| Statement | Where | Kind |
|---|---|---|
| `WordLossContraction` | `Challenge.lean`, the one `sorry` | the mass gap, in the form with the fewest constants here: for each single word, the loss of its reflected two-point function in the mixed state over one time step contracts by `κ < 1` in the next, at arbitrarily late steps (`LossContraction.lean`, 2026-11-15 evening). Equivalent to `MixedWordDecay` (exponential convergence of each word, constants free; `WordDecay.lean`). Before that the `sorry` was `MixedWordDecay`, `OneScaleGap` (`PhaseGap.lean`), and before that `OneScaleInequality` |
| `ReferenceGap` | `ReferenceLevel.lean` (the other session) | physics: the blocked Wilson theory at their reference lattice has a gap. Nothing touches it |
| `ProjectedDecay`, `ConditionalDecay` | `ReferenceLevel.lean` | bounds inside their library; heavy, of a known kind |
| `Δ ≤ 2⁻¹⁴` at one physical box (T8; four directions, `TraceDoublingFour`) | §1 below | the trace route's input |

**The thesis's idea, as it stands** (Tom, confirmed: "`q` is the blocking scale, `P` the family of lattices").

- A Hecke step `T_q` is a blocking: a sum over the `q + 1` coarser sublattices `αΛ`, `α` a quaternion of norm `q`, a
  rotation and a dilation by `√q`. Deligne is a uniform contraction of that step.
- The submission's block step is the scalar one, `L·ℤ⁴`. It is two half-steps, `α` then its conjugate
  (`HalfBlock.lean`). A gauge-covariant half-step block map exists on `ℤ⁴` (`HalfBlockKernel.lean`).
- rh-lean already had the half-step: `GammaHalfStep` and its chain, now compiling here (`RHClose/`).
- **Missing, in order of weight.** (1) Any statement that carries Deligne's bound from functions on the 15 lattice
  classes to functions of gauge fields on those lattices. This is the real gap in the idea. (2) A half-step kernel
  with a measure, on the tori a half-step lands on (`ℤ⁴/βℤ⁴`, not cubic).
- **Where (1) and (2) stand, 2026-11-16 evening** (Tom: "All, 1a first"; commits `49c5ff474` to `98ccc9d89`).
  - (1), the class route: the bound carries to the class part of every observable of a field over the classes and to
    nothing else. `ClassSplit.lean`: `totalVar = within + between`; one half-step contracts `between` by
    `4q/(q+1)²` and does not increase `within` (`within_step_le`, no hypothesis); an agreeing observable keeps
    `within` exactly (`within_of_agree`). A contraction of the fluctuation within a class has to come from the
    field's own law.
  - (1), the letter route: the `q`-weight reaches a gauge-field observable in Euclidean time. `LetterCoupling.lean`:
    for `SU(d)`, `d ≥ 2`, and `U(d)`, every `q > 1` has a coupling `β_q` with `letter⁴ = 1/q`; there `t` kinetic
    steps multiply every spatial plaquette by exactly `q^{−t}` and the plaquette word's loss contracts by `1/q` at
    every step. Zero spatial coupling only; the spatial coupling is the open piece of this route.
  - (2): `HalfStep.lean` (any sublattice, gauge covariant; the torus, coarse period `kᾱℤ⁴`, not cubic),
    `HalfStepNoise.lean` (the noise kernel around it, a gauge-covariant probability density),
    `HalfStepHaar.lean` (the half-step carries the Haar product over the links of `ℤ⁴` to itself for the four
    sublattices of norm 3; `haarField`, the first member of `FieldFamily` with a gauge field and consistency proved,
    at `β = 0`).
  - The factorisation asked for in the mechanisms note §3.25 fails for the staircase: `straight_not_determined_two`
    (for `α = 1 + i + j` the submission's straight coarse link is not a function of two half-steps).
  - Not done: the fifteen classes' lattices and half-step bases (from the Brandt module) and their certificates; the
    noisy kernel at Haar measure; any coupling `β ≠ 0` for `consistent`. `WordLossContraction` is untouched.

**Learned today, including what does not work.**

- The prime alone fixes a unit of time and does not select a theory: any gapped theory is a Hecke step at every `q`
  (`exists_isHeckeStep_iff`).
- `T_3/4` at level 167 cannot be the transfer step: six of its fourteen cusp eigenvalues are negative. Only
  `4 − T_3` as a Hamiltonian is consistent with reflection positivity.
- 167 is not about glueballs (Tom). The comparison in `review_checks_2026-11-15/hecke_spectrum/` is a record only.
- rh-lean's `PFLevel` is a statement about the Weil form and does not correspond to the one-scale inequality.
- The half-step bound on the Wilson weight's Bessel coefficients (`WilsonBessel.lean`) controls one link for
  couplings up to about `3.5` and is empty at large coupling. It does not bound the four-dimensional transfer step.
- "Some map into the Brandt module exists" is equivalent to its conclusion; only a particular map would mean
  something.

**State of the tree.** `ym_gap` is committed in new-physics (`ab6ea1673`, `3dfdf645d`), not pushed. rh-lean has a
copy of five files (`intake/raw/plans_2026-11-15/ym_krein_pencil/`, commits `465cf2bf`, `04afd0a9`, `a9202741`), not
pushed. No whole-project build was run (Tom: no full builds). `RHClose/` is not in `lakefile.toml`. Compiled modules
for the files added today were written by `lake env lean -o`.

**Next. Not started; each needs Tom's direction.** The two missing items above; the two decay statements in
`ReferenceLevel.lean` (the other session's file); the rest of track G (§2).

## 0. Where it stands

| | |
|---|---|
| Terminal | `YangMills.JointExistenceWithGap` (`YMGap/MassGap.lean`): their existence statement with `HasMassGap Δ` |
| Proved | `jointExistenceWithGap_of_inequality : OneScaleInequality → JointExistenceWithGap` (`TheirTheorem.lean`), on their `YangMills.constructed` |
| Open | one `sorry`, `wordLossContraction : WordLossContraction` (`Challenge.lean`); the terminal from it is `jointExistenceWithGap_of_lossContraction` (`LossContraction.lean`). Chain: `OneScaleInequality → OneScaleGap → MixedWordDecay ↔ WordLossContraction → JointExistenceWithGap`, each arrow proved |
| Split (new) | `OneScaleInequality ↔ OneScaleGap ∧ VacuumUnique` (`SecondDifference.lean`): the gap above the ground space, with no vacuum subtraction, and the unique vacuum. These are the assessors' open items 1 and 2 |

Added 2026-11-15 in this pass, each checked alone, standard axioms, not yet built by `lake`:

| File | Content |
|---|---|
| `YMGap/SecondDifference.lean` | the split; `GapAbove`; `LatticeGapAbove` (reflected two-point pairs only) equivalent to the limit form |
| `YMGap/CenterSymmetry.lean` | the twist of one sheet of links by a scalar group element leaves the lattice law unchanged; the Polyakov loop has expectation zero at every coupling |
| `YMGap/KreinSquares.lean` | the Wilson energy as a sum of squares; reflection positivity as "odd part ≤ even part" |
| `YMGap/TwistedTrace.lean` | the partition function with a twisted action; it depends on the twist only modulo coboundaries; moving the twist across a Wilson loop multiplies the loop by a phase; the free energy of a twist is at most `2|β|` per twisted plaquette |
| `YMGap/TraceDoubling.lean` | the doubling criterion for torus partition functions, as a recursion on a function `L n w` (no measure, no operator): `Δ ≤ 2⁻¹⁰` at one box gives `Δ(2ᵏn, 2ᵏw) ≤ 2^{−2ᵏ}/64` and a gap `log 2 / n` at every larger volume |
| `YMGap/TraceConcentration.lean` | the hypotheses of the criterion in one direction, proved for a finite spectrum: `p ≥ 0`, `1 + s ≤ e^p`, `(λ_j/λ₁)ⁿ ≤ 2p`, `p(2n) ≤ 4p(n)²` |
| `YMGap/KreinPencil.lean` | the thesis's pencil form for the transfer step (`pen ℓ` of the Brandt tower, with the vacuum for the photon): the one-scale inequality is "Krein index one" (`contractsAt_iff_no_negPlane`), is pole-paid positivity, splits by sector under a swap, and is contraction of the area of every pair of vectors (`contractsAt_iff_area`: the swap-odd part of two copies, where there is no vacuum); the terminal from either form. `TraceConcentration` gained `Z_sq_sub_Z_two_mul`: the doubling defect is the trace on that swap-odd part |
| `YMGap/ReplicaArea.lean` | the area statement on two copies of Wilson's law (`LatticeAreaContraction`: antisymmetrised reflected pairs, no expectation value subtracted), equivalent to the one-scale inequality of the limit in both directions; the terminal from it |
| `YMGap/WilsonPencil.lean` | the Wilson pencil's companion transfer and invariant metric at any `q`; the vacuum is the indefinite direction |
| `YMGap/HeckeStep.lean` | the thesis's identification of the gauge theory with `T_q`, for the transfer step; true at strong coupling; equivalent to a gap at every `q` |
| `YMGap/HalfBlock.lean`, `HalfBlockKernel.lean` | the scalar block is two quaternion half-steps; a gauge-covariant half-step block map on `ℤ⁴` |
| `RHClose/` (four modules) | rh-lean's half-step chain, copied and compiling at this pin |
| `YMGap/WilsonBessel.lean` | the half-step bound for the Bessel coefficients of the Wilson weight |

## 1. The route this plan puts first: the trace route

**Where it comes from.** The OpenAI collection (`openai-math/`, result family 215) proves, for the two-dimensional
`O(3)` and `O(4)` models, which are asymptotically free: a unique vacuum, a gap of the full transfer operator on the
whole vacuum complement, uniform in the volume and fixed in physical units, and for `O(3)` the continuum limit. The
method is in `preprints/The-canonical-massive-continuum-limit-of-the-two-dimensional-O3-model-October-4-2026/build/sections/trace.tex`
and `preprints/Sharp-mass-bounds-for-the-two-dimensional-O4-model-September-23-2026/build/sections/finite-volume.tex`:

1. With `Z(n, w)` the partition function of the torus with periods `n`, `w`, the defect
   `Δ(n, w) = 4 log Z(n, w) − log Z(2n, 2w)` cancels every term of `log Z` proportional to the area.
2. Transfer positivity in each direction makes the one-direction defects nonnegative and makes each square when
   its direction is doubled ("concentration of the transfer trace").
3. So `Δ ≤ 2⁻¹⁰` at one box propagates to all doublings, and the ratio of the second to the first transfer
   eigenvalue at every larger volume is at most `e^{−(log 2)/n}` ("rectangular doubling criterion").
4. The physics input is one statement: at a box of fixed physical size, `Δ` is small at every fine cutoff. In
   their papers it comes from the exact renormalisation and an endpoint comparison.
5. A slab estimate then gives decay for all bounded local observables, hence the gap of the full transfer
   operator (`trace.tex`, "A uniform physical gap"; `os.tex`).

This is the same shape as the open statement here, with the input moved from correlators to partition functions:
no observable, no vacuum subtraction, and it yields the gap and the unique limit together.

**Steps.**

| # | Step | Status |
|---|---|---|
| T1 | The recursion, two directions, on an abstract `L n w` | **done** (`TraceDoubling.lean`: `delta_double`, `delta_iterate`, `gap_of_delta`) |
| T2 | Concentration of the trace for a finite spectrum | **done** (`TraceConcentration.lean`) |
| T3 | Join T1 and T2: a family of finite spectra indexed by the spatial period, with `Z(n, w) = Σ λ_i(w)ⁿ` and the same in the other direction, satisfies `Positivity` | **done** (`TraceFamily.lean`: the interface `Concentrates`, `positivity_of_concentrates`, `positivity_of_traces`, `ratio_le_of_delta`, `gap_of_traces`: defect at most `2⁻¹⁰` at the square of side `n` gives every non-top ratio at side `2ᵏn` at most `e^{−log 2/n}`). That the two directions give the same `Z` is the hypothesis pair `hZ`, `hZ'`. Found on the way: `TraceDoubling.gap_of_delta` asks its eigenvalue bound at time period 0 as well, where it fails for a spectrum with one element; `ratio_le_of_delta` asks it only at the period used, with the same constants. `gap_of_delta` is left as it is |
| T4 | Countably many eigenvalues (a trace-class positive operator) in T2 | **done** (`TraceCountable.lean`: `CSpectrum` with `Summable lam`, the statements of T2 with `tsum`, `concentrates`, `positivity_of_ctraces`, `gap_of_ctraces`). No operator is built: that a positive trace-class operator has such a spectrum is not here |
| T5 | Four directions in T1. The defect is `16 log Z(n) − log Z(2n)` on the hypercubic torus, with four one-direction defects | **done, for any number of directions** (`TraceDoublingFour.lean`: `box_double` for every set of directions, `delta_double`, `delta_iterate`, `gap_of_delta`; written out for four: `delta_double_four`, `delta_iterate_four`, threshold `1/16384 = 2⁻¹⁴`, constant `1024`). Both papers' propositions are for two directions. Not yet joined to T3/T4: a `Concentrates` in each of `d` directions giving this file's `Positivity` is a short step, not written |
| T6 | Wilson tori with four different periods, and the transfer operator in each direction: positive, trace class, `Z = Tr Kⁿ`. The submission's lattice has one side length, so this is new lattice code here; reflection positivity in every direction is `reflection_positive_wilsonLaw` after a relabelling of axes | to do; the largest piece of construction. In their library: `YM.Slice.reflected_positive`, and the transfer-operator representation used in their Theorem 5.1 (locate) |
| T7 | From the gap of the transfer operators at every volume to `LatticeGapAbove` and `VacuumUnique` for their family (the slab estimate and the plane limit of `trace.tex` §"Local insertions and the volume limit"), then `OneScaleInequality` by the split | to do; this is where the two halves of the split are both produced. Since `PhaseGap.lean`, `LatticeGapAbove` alone is enough for the terminal |
| T8 | **The input**: `Δ ≤ 2⁻¹⁴` (four directions, `TraceDoublingFour`; `2⁻¹⁰` was the two-direction number) at one box of fixed physical size along the family. Stated as a named open statement on the Wilson partition functions, replacing `wordLossContraction` | open (physics). Nothing here proves it. In two dimensions it came from exact renormalisation; here it would have to come from control of `log Z` at the physical scale |

After T7 the project's single `sorry` would be T8: an inequality between five partition functions.

## 2. The other tracks

### A. The gap inequality (`OneScaleGap`)
- Done: `GapAbove` and its three forms; equivalence with the lattice form; `contracts_off_ground_of_gapAbove`.
- Next: A1, the count of negative directions of `u ↦ ⟪u, (1 − T)(κ − T)u⟫` on a finite-dimensional space equals the
  number of eigenvalues in `(κ, 1)` (the index Tom asked about; compare rh-lean's sealed
  `pencilRealisation_card_negEigen_le_one`).
- Done (2026-11-15, `KreinPencil.lean`; mechanisms note §3.23): A1b. The thesis's Krein index and swap were read in
  full (`brandt_bridge/BrandtBridge/{KreinLanger,BrandtTower,PontryaginPencil,PencilGaps,LocalWeil}.lean`; rh-lean's
  `KreinHeckeTwistedMoment.lean`, `Phi4Scalar.lean`). `ContractsAt V ℓ w` is the Brandt tower's `pen_cusp_nonneg`
  (Ramanujan at `ℓ`) for the transfer step, term for term. Carried over: index one (an equivalence here), pole-paid
  positivity, the swap-odd sector, and the two-copy form `contractsAt_iff_area`. In the thesis the positivity is
  Deligne's theorem, a field; here it is the open statement, so these are forms of it and not proofs.
- Next: A3, the lattice form of the area statement: for two observables `F`, `G` on two independent copies of the
  Wilson law, antisymmetrised under the swap of the copies (`Replica.lean`), the reflected pair at separation `2ℓ`
  is at most `w²` times the pair at separation zero. No means are subtracted. Then its limit, as
  `latticeGapAbove_iff_gapAbove` does for the single copy.
- Next: A4, a swap of the chamber from a lattice symmetry (charge conjugation, a spatial reflection), to instantiate
  `Swap`.
- Done (2026-11-15 evening, `PhaseGap.lean`): A2. `OneScaleGap` alone gives the terminal
  (`jointExistenceWithGap_of_gap`), with no `VacuumUnique`. The gap inequality is localised in every phase through
  the characters of their compression algebra (`YM/Phase/Mixture.lean`: `Spread.atom`, `Resolution.character`,
  `Selection.Certificate.chosen`) and the composition of slab operators (`Spread.concatenate`, `blank`).
  `Challenge.lean`'s `sorry` became `OneScaleGap`, and then `MixedWordDecay` (`WordDecay.lean`, same evening):
  decay of each single word in the mixed state, which `OneScaleGap` implies. Then `WordLossContraction`
  (`LossContraction.lean`, same evening): the same statement as a contraction of each word's loss, with no
  constants.

### B. The unique vacuum (`VacuumUnique`)
- Next: B1, its lattice form: the connected reflected pair of `F` with `F_t` tends to zero as `t → ∞`, with no
  rate, uniformly along the family; equivalent to `UniqueHeat` by their `emerges` and the density of the smeared
  vectors (the density needs `tendsto_mean_bulb` once more).
- To read: B2, the `O(3)` paper's `uniqueness.tex` ("two descriptions of one cutoff", two incommensurable periods)
  and the `O(4)` paper's "unique periodic local limit".
- Picture (literature, not formalised): with `N` coexisting phases the transfer matrix has `N` top eigenvalues
  split by a surface tension times the cross-section, then a gap (Borgs–Imbrie).

### C. Twists, loops and the area law (the assessors' open item 4)
- Done: `CenterSymmetry.lean`, `TwistedTrace.lean`.
- Next: C1, the twisted partition function as a trace: for the twist on one sheet in a time direction,
  `Z_twisted = Tr(κ Kⁿ)` with `κ` the twist acting on the states of a spatial torus; then `|Z_twisted| ≤ Z` and the
  flux sectors. Needs T6.
- Next: C2, the doubling criterion with a twist inserted (the "twisted trace" of the `O(4)` paper,
  `04-bethe-transfer.tex`, `06-comparison.tex`: "Cauchy–Schwarz bounds a twisted pairing by the geometric mean of
  its two untwisted doubled-half pairings").
- To do: C3, the Tomboulis–Yaffe inequality (Wilson loop ≤ a power of `(1 − Z_twisted/Z)/2`) by reflection
  positivity; Kanazawa's form for SU(N) (arXiv:0808.3442). Check the exact statement against the paper first.
- To do: C4, `periodic_ode_ratio` (`openai-math/lean/OAI/Probability/ClassicalON/PeriodicODE.lean`): a positive
  periodic `F` with `F'' ≥ −δF` has `F(x)/F(y) ≥ 1 − δP²/2`. It is calculus only; copy it adapted to this pin
  (their pin is Lean 4.34.1) once the other session has finished with `OAI/`.
- Open: C5, the analytic step of the `O(n)` proof for plaquettes. In `ClassicalON` the bound on the twisted
  partition function comes from a fourth variation in two rotation directions that do not commute
  (`RotationInequality.lean`, `rotation_family_bound`; `MixedWard.lean`; `MatrixSquare.lean`). The twist there is
  a field of rotations on the edges and the Ward identity is its invariance under gradients. For a gauge theory
  the corresponding exact symmetry is the centre twist, which is discrete; a continuous twist of the plaquettes is
  not a symmetry. Whether a fourth-order inequality survives is not known.
- Link to rh-lean and the thesis: the trace with `(−1)^F` inserted (`MobiusFermion.lean`, notebook 159: the finite
  form of `ζ(s) · Σ μ(n) n^{−s} = 1` is `det(I − uB) · det(I − uB)⁻¹ = 1`; sealed `RH.Thesis.MoebiusDoor`), and
  `KreinHeckeTwistedMoment.twistedTraceMoment_eq_zero_of_swap` (a swap that reverses the character and preserves
  the trace Gram forces the twisted moment to vanish). The second has the same shape as
  `integral_wilsonLoop_eq_zero_of_crossing`. A common statement is not written.

### D. The O(n) proof as a template for decay (the Lean-verified one)
`openai-math/lean/OAI/Probability/ClassicalON/` (117 files; comparator `lean/ComparatorChallenges/ClassicalON.lean`):
exponential decay of the spin two-point function for the two-dimensional `O(n)` model, `n ≥ 3`, at every
temperature, uniformly over finite subgraphs and over edge strengths in `[0, β]`.
- Architecture: Ward identities for local rotations; the fourth-variation family inequality; the twisted partition
  function `Z(t)` with the two boundary layers of an annulus pinned at relative angle `t`; `Z(π)/Z(0) ≥ 1 − ε` at
  one scale; the crossing probability of a sign cluster is exactly `1 − Z(π)/Z(0)`; disjoint annuli are
  independent after pinning; coarse paths.
- D1 (to read, then decide): the slab reduction of Durhuus and Fröhlich (thesis reference
  `15_self_energy_synthesis/refs/2509.04688_dynamical_area_law.md`, and the mechanisms note §3.11b) turns a
  `d`-dimensional gauge theory into a `(d − 1)`-dimensional model with values in the group, in the environment of
  the horizontal links. For SU(2) in three dimensions that is an `O(4)` model in two dimensions with a rotation on
  each edge, which is the object `W(A)` of the `O(n)` paper's `rotation.tex`. Their theorem is uniform in the edge
  strengths, not in a field of rotations. For four dimensions the reduced model is three-dimensional and can
  order.

### E. Entropy and curvature
- Literature, not formalised: a logarithmic Sobolev inequality gives a gap and does not degrade with volume;
  Bakry–Émery gives it from curvature; Shen–Zhu–Zhu carry it out for lattice Yang–Mills at `|β| < 1/(16(d − 1))`
  in their normalisation (`β < N²/48` in the normalisation of `wilsonLaw`, `1/12` for SU(2), against `3.9·10⁻³`
  for the cluster bound here).
- E1 (possible): replace the cluster bound's range by theirs. It needs Riemannian geometry on products of the
  group that Mathlib does not have; not scheduled.
- Area: the family 265 of the collection proves an entropy area law from a spectral gap in two dimensions. Not
  used.

### F. The trace of the stress tensor
- Their proved law `r⁸ log²(1/r) ⟨Θ(r)Θ(0)⟩ → 3 dim g/π⁴` is the short-distance end of the channel that Turok's
  dimension-zero scalar couples to.
- F1 (possible): the long-distance end as a consequence of `HasMassGap Δ`: `traceTwo r` decays like `e^{−Δr}`.
  It needs the Euclidean vectors of `ConstructedVectors.lean` for the one-point word. Not scheduled.

### G. The Krein index, the swap and the Grassmann levels: the list (Tom, 2026-11-15)

Tom: "Krein index + swap"; "we also have level with the Grassmannian but yes Wilson's law, make a list to do all of
these"; "it should be in rh-lean formalized as well"; "Corner.lean relates to the Turok work".

Where the thesis has it (read in full 2026-11-15 unless marked):

| Thesis / Bridge / rh-lean | What it says | For the transfer step |
|---|---|---|
| `brandt_bridge/BrandtBridge/PontryaginPencil.lean` (`pen`, `pen_cusp_nonneg`, `pen_noNegPlane`) | the pencil is `≥ 0` off the photon and has no negative plane | `KreinPencil.lean` (done) |
| rh-lean sealed `RH.Thesis.Fib.PFLevel` (definition read; nothing else) | positivity of the Weil form on photon-free windows at a level `x` | **no correspondence.** I first wrote that `ContractsAt` is this statement at the level `ℓ`; that was an analogy of shape (positivity off the pole), stated as more than it is. The rh-lean session that checked the sealed statements reports that `PFLevel`, a Weil-form input, does not map onto the transfer-step contraction. The exact correspondence is the pencil's (`pen_cusp_nonneg` ↔ `ContractsAt`, rate `2√ℓ/(ℓ+1)`) and only that |
| `LocalWeil.lean` (`pen_frickeOdd_nonneg`), `KreinHeckeTwistedMoment.lean` | the swap-odd sector has no ghost; a swap kills the twisted moment | `Swap` (done, as a hypothesis); G5 |
| `openai-math/lean/OAI/Bridge/Corner.lean` (`collective_plucker`, `wardProduct_ne_zero`, `wardConvergence_iff_bounded`) | the levels' collective kernel is rank one, so every 2×2 minor vanishes; every finite Grassmann product is zero-free; the open input is exactly a bound uniform in the level | the transfer kernel `⟪u, e^{−tH}v⟫` tends to the rank-one kernel `⟪u,Ω⟫⟪Ω,v⟫` (clustering), and its 2×2 minors are the area form; G1, G3 |
| `openai-math/lean/OAI/Bridge/WardGrassmann.lean` (lines 1–120 read) | the Grassmann product over the primes with the Ward counterterm that removes the photon's pole | the antisymmetric part of two copies removes the vacuum with no counterterm; G4 |
| `openai-math/lean/OAI/Bridge/WilsonPencil.lean` | the D4 Wilson time kernel is the Hecke pencil at 2; `T_λᵀ M_λ T_λ = 2 M_λ`, `det M_λ = (8 − λ²)/4`: the metric is positive exactly in the Ramanujan range, and indefinite at the photon | G6 |
| rh-lean `LIVE_PROOF.md` §7.12.11 (first 60 lines read) | the positive Grassmannian is positivity of all minors, order by order | G4 |

The list, in order:

| | Step | State |
|---|---|---|
| G0 | The pencil, index one, pole-paid positivity, the swap by sector, the area of every pair of vectors; the terminal from each | **done** (`KreinPencil.lean`) |
| G1 | **Wilson's law, two copies.** The area statement on the lattice measures: for two observables on two independent copies of the Wilson law, antisymmetrised, the reflected pair at separation `2ℓ` is at most `κ` times the pair at separation zero, in the limit along the family | **done** (`ReplicaArea.lean`: `LatticeAreaContraction`, `latticeAreaContraction_of_contractsAt`, `contractsAt_of_latticeArea`, `constructedLatticeArea_iff_block`, `jointExistenceWithGap_of_latticeArea`). Not done, G1b: the definition is the product of single-copy pairs; the identity with the expectation on the product of two copies of the lattice law (independence) is not formalised |
| G2 | **Levels.** The one-scale inequality at one level `ℓ` gives it at every level with the same rate | **done** (`KreinPencil.lean`: `contractsAt_level`, `pencil_nonneg_level`) |
| G3 | **Plücker.** The 2×2 minor `⟪u,E_t u'⟫⟪v,E_t v'⟫ − ⟪u,E_t v'⟫⟪v,E_t u'⟫` of the transfer kernel is bounded by `w^{t/ℓ}` times the two areas; so the kernel tends to rank one at the rate of the gap (Corner's `collective_plucker` in the limit) | part: the principal minor (`u' = u`, `v' = v`) is the area form (`contractsAt_iff_area`, `gramDet_E_eq`), and the convergence to rank one on the diagonal is `norm_inner_E_sub_le` (`BlockContraction.lean`). The general minor needs the Cauchy–Schwarz inequality for the Gram determinant form; to do |
| G4 | **Higher Grassmann levels.** The Gram determinant of `k` vectors, the `k`-th exterior power, and the trace identity `e_k(λⁿ)` from `Z(n), …, Z(kn)` (Newton); `det(1 − uT) · det(1 − uT)⁻¹ = 1` | to do |
| G5 | **A swap of the chamber** from a lattice symmetry (charge conjugation, a spatial reflection), to instantiate `Swap` | to do |
| G6 | **The Wilson pencil's 2×2 metric** at any `q`: `Tᵀ M T = q M`, `det M = (4q − λ²)/4`, negative at the vacuum's eigenvalue `λ = q + 1` (`−(q−1)²/4`, the number in `pen_photon`), positive exactly when the normalised eigenvalue is at most `2√q/(q+1)`; the gap form `κ − (1+κ)T + T²` is `κ` times the vacuum's pencil `(1 − T)(1 − T/κ)` | **done** (`WilsonPencil.lean`, Mathlib only) |
| G9 | **The thesis's identification, as a statement** (Tom, 2026-11-15: "the thesis sort of has this with the q and P weightings"; "try it in lean"). Ch9 §9.1: the gauge theory is `T_q`, `q = 2, 3, 5, 7` for EM, Yang–Mills, weak, gravity, gap floor `(√q − 1)²`. For the transfer step: `IsHeckeStep V ℓ q` | **done as a statement** (`HeckeStep.lean`): it is `ContractsAt` at `w = 2√q/(q+1)`; proved at strong coupling for the plaquette action (`hecke_plaquette_gap`, `|β| ≤ 0.0034` at `q = 3`, by the cluster expansion); `ConstructedHeckeStep 3` gives the terminal with gap `0.144/ℓ`. **Putting the prime in** (`exists_isHeckeStep_iff`, `isHeckeStep_change`): a transfer step with any gap is a Hecke step at every `q`, at the time `log((q+1)/(2√q))/Δ`; so the prime fixes the unit of time and does not select a theory. The identification with `T_q` says more than a gap only through the rest of `T_q`'s spectrum, which is not used. **Open:** `ConstructedHeckeStep 3` itself, along the continuum family. A map from the Wilson states to the Brandt module is not constructed here or in the thesis, and "some map exists" is equivalent to the conclusion |
| G10 | **The full spectrum** (Tom: "chase and compare full spectrum"). All 15 eigenvalues of `T_q` at level 167 for `q = 2, 3, 5, 7`; the 14 cusp eigenvalues at `q = 3` against the 15 lattice glueball masses (Morningstar–Peardon), three fixed readings, a Kesten–McKay null | **done** (`thesis_final/09_strong_yangmills_qed_precision/review_checks_2026-11-15/hecke_spectrum/`): no reading fits better than three quarters of random draws; six of the fourteen cusp eigenvalues are negative, so `T_3/4` is not a reflection-positive transfer step and only `4 − T_3` as a Hamiltonian is consistent |
| G11 | **`q` is the blocking scale, `P` the family of lattices** (Tom, 2026-11-15: "Yes, that's it"). A Hecke step is a sum over the sublattices `αΛ`, `α` a quaternion of norm `q`: a rotation and a dilation by `√q`. Deligne is a uniform contraction of that step. Compared with the submission's block step | **compared** (mechanisms note §3.25; `HalfBlock.lean`). The submission blocks to the scalar sublattice `L·ℤ⁴`, `L` odd and at least 3, the same lattice shape; that is two half-steps `α` then `ᾱ` (`conj_mul_mul`), and there are `q + 1` half-steps up to units for `q = 3, 5, 7` (`count_three/five/seven`). **Missing:** a block kernel for one half-step. With it the submission's step at `L = q` would factor into two Hecke-type steps; without it Deligne's bound is about a move the submission never makes. The thesis's D4 note has the time transfer of the free D4 Wilson kernel as the Hecke pencil at `q = 2`; rh-lean's Hurwitz–Wilson file has the lattice and the positivity of its crossing weight; neither has a blocking |
| G12 | **The half step** (Tom, 2026-11-15: "just search rh-lean, it has it"; "half step"). | **found in rh-lean**, not built by me: `intake/raw/thesis_rh/lean_rh_final/RHClose/GammaHalfStep.lean` and its chain `GammaHalfStep → BesselGamma → BudgetMellin → BudgetQuadratic → BudgetZeroFree → BudgetInitialStrip` (101 declarations, no `sorry`; `PROOF-PATH.md` lines 2951–3038 read): `B(ν)·B(ν+½)·ν = π` (two half-steps make a step), the ratio of consecutive half-steps `|B(ν+½)/B(ν) − 1| ≤ 2/Re ν` uniformly in `Im ν`, the Bessel-type integrals `J(ν) = ∫ t^{ν−1} e^{−a(t+1/t)} dt` at half-integer shifts, and a uniform zero-free half-plane for their shifted sums (`sum_J_ne_zero`). In the thesis's variable `u = q^{−s}` a half-step in `s` is a factor `√q`, the step of a quaternion of norm `q`. Built here the same day, before looking: `HalfBlockKernel.lean` (a gauge-covariant half-step block map on `ℤ⁴`; two half-steps land on `q·ℤ⁴`; they differ from the submission's straight link by a closed loop). **Done after Tom's "Yes" (same day):** the chain's four analytic modules copied to `ym_gap/RHClose/` and compiling at this pin (`GammaHalfStep`, `BesselGamma` with pin diffs of 44 and 57 lines; `BudgetQuadratic`, `BudgetZeroFree` byte-identical; no `sorry`; standard axioms for `Bh_mul`, `ratio_le`, `J_eq`, `norm_E_le`, `sum_J_ne_zero`). They are not in `lakefile.toml`; the compiled modules were written by `lake env lean -o`. `YMGap/WilsonBessel.lean`: the compact side, `I_{n+1}(x) ≤ x/(2(n+1)) I_n(x)` (`besselI_succ_le`), and `I_2 ≤ (√3/2) I_1` for `x ≤ 2√3` (`besselI_two_le_hecke`). **What it shows:** both sides are the regime of large order against the coupling, so the half-step bounds one link at moderate coupling and says nothing as the coupling grows; it is not a bound on the four-dimensional transfer operator. **Not done:** the expansion of the Wilson weight in `besselI` in Lean; the change of variables `t = e^u` identifying `J` with the Wick-rotated weight |
| G7 | The Gram-matrix form of index one (the thesis's `gram_noNegPlane`, `card_negEigen_le_one`, stated for a general form) | to do |
| G8 | rh-lean: the transfer-step forms as intake there | **done** as a copy (`rh-lean/intake/raw/plans_2026-11-15/ym_krein_pencil/`, commits `465cf2bf`, `04afd0a9`, not pushed): three Mathlib-only files compile there, two are copies only |

### H. Certificates: the method of the bootstrap paper (2026-11-17)

Tom: "we need some innovative attack angles for YM letters and words"; "read the new anthropic paper"; "look at rh
repo for a lean file with a bunch of equations"; "is this in the plan or routes" (it was in neither).

**Source.** *The spinless modular bootstrap at large central charge* (hexagon:2611.00174v1, 131 pages),
`rh-lean/literature/papers/bootstrap.pdf`; written out page by page in
`rh-lean/intake/raw/plans_2026-11-16/modular_bootstrap/paper/`. Lean there: `Paper.lean` (59 theorems of the
paper's own statements, its main theorems as `Prop`s), `Bootstrap.lean` (the application; sealed there),
`StepThree.lean`, `Winding.lean`, `FarDual.lean`, `Midpoint.lean`, `GoldenChain.lean`, and `NOTES.md`. Thesis
record: Ch5 §5.5.5 item (xxxi); Ch14 §14.4.3, the addenda of 2026-11-16.

**What the paper is.** An upper bound on a gap. One function (the torus partition function) has two expansions
with nonnegative coefficients, and they agree. A functional with the right signs turns that into a contradiction
if every state is heavy. The vacuum, the one term with no sign, is traded for a positive continuum (the Cardy
density), so a feasible functional must carry half its weighted mass below its last sign change; potential theory
on a strip shows that no functional has weight there below a threshold; an explicit functional, with finitely
many inequalities certified by computer, attains it. The record's verdict (Ch14): "The paper proves an **upper**
bound on a gap … [its] kind of argument therefore does not give this theorem or anything in its direction."

**What rh-lean did with it: a certificate method.** This, not the bound, is what transfers.

| Step there | Lean there (`RH.Bootstrap`) | The same step for a word here | State here |
|---|---|---|---|
| Define the class of certificates by what one does, not by a construction: a sum rule and a nonnegative lift of the kernel | `FarCompletion x`: `∫ ĝ² F = 0` on every window, and `Ex x + F ≥ 0` | a completion of the gap form: a function `F` of the transfer eigenvalue `r` with `∫ F dμ_W = 0` for every single word `W`, and `(1 − r)(κ − r) + F(r) ≥ 0` on `(0, 1)` | not written |
| The door: a certificate gives the positivity, in two lines | `pfLevel_of_far`, `riemannHypothesis_of_far` | a completion gives the gap form on every single word, then the loss contraction of that word (`loss_contract_of_form`, `LossContraction.lean`), then the terminal | not written; to be checked against `loss_contract_of_form` |
| Slackness: a null vector's spectral mass sits where the lift vanishes; analyticity then removes it | `slack`, `limit_slack`, `cosTransform_eq_zero_of_ae_ray`, `no_null_of_lift` | a word with no loss has its spectral measure where the lift vanishes | not written |
| Approximate certificates are enough (Fatou) | `ApproxLift`, `no_null_of_approxLift` | the same | not written |
| What a certificate gives beyond positivity, and a test that rules one out | `FarDual.lean`: `far_monotone`, `no_far_of_translation_fail` | the test here (a reading, not in the record): the words of a free massless field satisfy every sum rule that follows from positivity and locality alone, so a completion has to use a sum rule special to the gauge theory | not written |
| Certificates found by linear programming and then checked by the kernel | `ℚ(i)` level 4 (496 pieces); golden level 4 (numerical so far); here `cert167` | exact `ℤ₂` tori (`scratch_small_torus/`) | not run |

**The open design question.** Which exact sum rules do single words satisfy? There the sum rule comes from support
(a window of bounded length kills the far cosines). On record here, none yet stated on the spectral measure of a
word: the selection rule `∫ W_γ Eⁿ = 0` for `n` below the area (`integral_wilsonLoop_mul_energy_pow_eq_zero`,
`WilsonSelection.lean`); Gauss's law, which kills the non-singlet part (`transfer_eq_zero_of_gaugeAverage_eq_zero`);
and the winding inequalities `Z(kn) ≤ (Z n)^k` (`winding_le_copies`), which are inequalities, not sum rules.

**The dictionary there that touches letters and words** (each a theorem there; rh-lean's pin, not importable here).

| There | What it says | Here |
|---|---|---|
| `loop_boltzmann`, `winding_mul`, `kerrRung_pow`, `hecke_winding` | a loop of `k` turns at the prime `p` weighs `(1/√p)^k = e^{−½·k log p}`: energy `k log p` at inverse temperature `½`; `k` windings on rung `D` are one winding on rung `kD`; the Hecke value at the level `ℓ^k` is the winding-`k` trace of the two roots | `WindingCopies.lean` (read there end to end and reconciled); `HolonomyTrace.lean`, `z (k n) ≤ (z n)^k` |
| `Ex_low_wick`, `pfLevel_four_of_wilson_loops` | at levels `3 ≤ y < 5` the certificate kernel is the continuous kernel, minus the flip, minus the Wilson loops of the primes up to 3; a certificate is weights on the loops beyond the level and a multiple of the photon kernel | no counterpart |
| `euler_term_kerr`, `Ex_neg_inside_horizon` | each prime's term is `(r₋ − a cos θ)/(M − a cos θ)` for the Kerr hole of rung `p + 1`; it is negative exactly inside the inner-horizon window, so a far part is needed only there | the gap polynomial is negative exactly between the horizons (`gapAbove_iff_foldHorizon`, `HorizonFlip.lean`) |
| `flip_is_half_period`, `kerr_range_flip_disjoint` | the flip is the shift by `i/2` in the paper's strip; it is not a symmetry of the zero condition, and what it fixes is the pole | `flip_is_level`: the flip is their reflection through a link |

**The bootstrap Lean, file by file, and what is teed up to carry here** (Tom, 2026-11-17: "what about the
bootstrap lean as well, is that teed up in the plan"). Two sets of files. Those in rh-lean are at its pin (Lean
4.33.1) and cannot be imported; a file that imports only Mathlib can be copied and adapted, as `GoldenResidue.lean`
was (ten lines). The thesis file is already checked at this pin.

| File | Theorems | Imports | Can it come here | What of it serves the certificate track |
|---|---|---|---|---|
| rh-lean `Paper.lean` (`RH.Bootstrap.Paper`) | 59 | Mathlib only | yes, by copy and adaptation; not tried | the four abstract steps, none tied to the paper's kernel: `gap_of_feasible` (a sum rule with positive weights and a feasible functional forces a state below `T`), `no_bound_below_threshold`, `half_mass`, `optimality_of_concentration`. Also the constants and the fold (`unif_fold`, `foldMap_fixed_iff`, `spectral_curve`), and the paper's objects and Theorems 1–5 as `Prop`s |
| rh-lean `Bootstrap.lean`, `RH.Bootstrap` and `RH.Bootstrap.NullWire` | 15 + 19 of its 69 | Mathlib and 22 sealed statements of rh-lean (the Weil form, the kernel `Ex`, the null-window door) | no. The statements are about the Weil form `W_n` | the pattern only: `FarCompletion`, `pfLevel_of_far`, `slack`, `Lift`, `ApproxLift`, `limit_slack`, `no_null_of_approxLift`. To use it here it has to be written again for a general positive form and then for the gap form |
| rh-lean `Bootstrap.lean`, `RH.Bootstrap.Kerr` and `RH.Bootstrap.Duality` | 18 + 17 | the same file | the algebra, yes, once `poissonK` is written here (it is one formula); the doors, no | `kerr_poisson`, `kerr_one_sub_poisson`, `kerr_term_neg_iff`, `rung_horizons`, `rung_subextremal`: each prime's term as a Kerr hole, negative exactly inside the inner horizon. Counterpart here: `HorizonFlip.lean` |
| rh-lean `StepThree.lean`, `Winding.lean` | 22, 19 | Mathlib and the sealed `Bootstrap` | the Mathlib-only identities, yes (`winding_mul`, `loop_boltzmann`, `kerrRung_pow`, `hecke_winding`, `prime_not_winding`); the doors, no | the loop weight as a Boltzmann factor and windings as rungs. Counterpart here: `WindingCopies.lean`, `HolonomyTrace.lean` |
| rh-lean `FarDual.lean`, `Midpoint.lean`, `GoldenChain.lean` | 9, 30, 48 | sealed statements of rh-lean | no | `FarDual`: what a certificate gives beyond positivity and the test that rules one out. The pattern only |
| thesis `lean/Framework/Substrate/SpinlessBootstrap.lean` | 96 | Mathlib only; checked from `ym_gap` | it is at this pin already | carried so far, under their own names here: `letter_through_potential` (`LetterFlip.lean`), the flip fraction and extremality (`LetterFlip.lean`: `letter_eq_flip`, `gap_is_extremality`), the flip and the shells (`HorizonFlip.lean`). Not carried: the paper's constants and band (`sinh_tip`, `band_edges`, `band_relation_is_hecke`, `sheet_exchange_is_functional_equation`), `holonomy_trace_at_best_slope`, `deligne_gap_is_extremality` in its own form, `gap_pos_iff_horizons_distinct`, `touching_is_spectral_angle` |

Order of carrying, none started:

| | What | From | Gives |
|---|---|---|---|
| H0a | the four abstract steps, as one Mathlib-only file here | `Paper.lean` | the base of H1: a sum rule and a sign give a bound; half mass; concentration gives optimality |
| H0b | the lift, the approximate lift and slackness, stated for a positive form given by a spectral measure | written new, after `RH.Bootstrap.NullWire` | the certificate class with no reference to the Weil form |
| H0c | `gap_pos_iff_horizons_distinct`, `holonomy_trace_at_best_slope`, the band relation | the thesis file | the horizon form of the gap and the holonomy trace on the paper's variable, next to `HorizonFlip.lean` and `HolonomyTrace.lean` |

**Proposals from this reading** (Claude's, 2026-11-17; none is in the record and none is started).

| | Proposal | First step | What it needs to become a theorem |
|---|---|---|---|
| H1 | The word-certificate door: the class, the door to the terminal, slackness, approximate certificates | H0a and H0b, then one Lean file on `LossContraction.lean` | a sum rule for words (the design question above) |
| H2 | A certified box with the doubling recursion: the paper's pattern of finitely many certified inequalities, on the trace route | compute the doubling defect exactly on the `ℤ₂` tori already coded and compare with `2⁻¹⁰` | T3–T6 of §1; the four-direction threshold of T5 |
| H3 | The annulus identity: two Polyakov loops expand in flux states one way and in states with two static charges the other, both with positive weights. A crossing equation native to the gauge theory, in letters with sources | state the two expansions on their slice kernel | recalled from Lüscher and Weisz, not looked up; bears on the area law and the flux sectors, not directly on the gap |
| H4 | Extremality: the Hecke step is pinned (Deligne from below, walk positivity from above; Ch14). Is the lattice transfer spectrum extremal for its own two-channel problem? | a test on the `ℤ₂` code | nothing follows unless the test is positive |

**Read for this.** The paper: §1–§2, §3.1–§3.4, §6.1–§6.4, §8.1, §9.1, §10, §11 in full; the rest by headings.
`Paper.lean` to line 470. `NOTES.md` §0–§4g, §4i, §4j, §5. **Not read:** the paper's §4, §5, §6.5–§6.8, §7,
§8.2–§8.4, §9.2–§9.5 and appendices; `NOTES.md` §4h; the bodies of `Bootstrap.lean`, `StepThree.lean`,
`Winding.lean`, `FarDual.lean`, `Midpoint.lean`, `GoldenChain.lean`; Ch5 item (xxxi) beyond its opening.

### I. Letters, words and Gauss's law: the Hawking–Page paper (2026-11-17)

Tom: "what about the other anthropic paper as well". The holonomy rows above (Γ12, the holonomy thread) cite this
paper through the thesis. This section is from the paper itself.

**Source.** *The Hawking–Page transition at weak coupling* (Claude (Anthropic), hexagon:2611.00175v1, 42 pages),
`rh-lean/literature/papers/2611.00175v1.pdf`. Lean in rh-lean: `intake/raw/plans_2026-11-16/hawking_page/`
(`HawkingPage.lean`, 112 theorems, sealed there; `HawkingPageTests.lean`; `NOTES.md`) and
`intake/raw/plans_2026-11-16/thesis_holonomy/` (`BrandtSeries.lean`, `HorizonWindow.lean`, `LetterConvergence.lean`,
`LightCone.lean`, `NOTES.md`). Thesis: Ch5 §5.5.5 items (i)–(xxx); `lean/Framework/Substrate/HagedornGibbsBias.lean`.

**What the paper is.** A gauge theory on a small three-sphere, at large `N` and weak coupling. Its words are the
paper's own:

| | In the paper | Equation |
|---|---|---|
| Letter | one oscillator mode of a free field on `S³`; the single-letter partition function is `z(x)`, `x = e^{−1/T}` | §2.1, (8)–(9) |
| Word | a state made of letters; physical states are colour singlets, traces of products of letters | §2.2 |
| Gauss's law | "physical states are singlets … the one effect of the gauge field that survives at zero coupling"; the projection is an average over the group, `Z(x) = ∫ dU Tr(x^H Û)`, and the same `U` is the holonomy round the time circle, "the one mode of the gauge field that has no quadratic action, which is why it must be integrated exactly" | (10) |
| Windings | a letter contributes through every number of turns round the time circle: `z_n(x) = z_B(xⁿ) + (−1)^{n+1} z_F(xⁿ)`; the thermal propagator of a letter in the background `U` is `Σ_n (±1)^{n+1} x^{nE} Uⁿ ⊗ U^{−n}` | (11), (30) |
| The matrix model | `S_eff = N² Σ_n (1 − z_n(x)) \|u_n\|²/n`, `u_n = tr Uⁿ/N`: the `1` is the repulsion of the eigenvalues (Haar measure), the `−z_n` the attraction produced by the matter | (13) |
| Confined | every `z_n < 1`; `Z = ∏_n (1 − z_n)⁻¹`, a gas of multi-trace words, free energy of order one | §2.3 |
| Hagedorn point | `z(x) = 1`: the first winding goes soft. The number of single-trace words grows like `x_H^{−E}` | (14)–(15) |
| The wall | the `u_n` are Fourier coefficients of a density, which cannot be negative: `\|u₁\| ≤ ½`; beyond it the Gross–Witten–Wadia potential `¼ − ½ log 2(1 − u)` | (16), (19) |
| With coupling | `Z[U] = Tr(x^D Û)` with `D` the Hamiltonian on the sphere; `S_eff = m₁²\|u₁\|² + b\|u₁\|⁴ + …` after the second winding is integrated out; `m₁² = 1 − z + G d₁ + …` counts single-trace words; `b` needs the parts of the Hamiltonian that split and join traces | (3), (27), (38), (44) |
| The result | `b = −36.94(1) g⁴ < 0`: one first-order transition slightly below the Hagedorn temperature, with three saddles (confined, unstable, deconfined) | (63), Table 2 |

**What it says about pure Yang–Mills.** The same computation restricted to gluons is in §8.2: Hagedorn point
`x_c = 2 − √3`, cubic coupling `c₃(x) = −(4/3) z_V(x²)` in closed form, and `b = −4.3·10⁻⁴ λ_A²` against
`−5.7·10⁻⁴ λ_A²` of Aharony, Marsano, Minwalla, Papadodimas and Van Raamsdonk (one class of diagrams disagrees and
is not resolved; either way `b < 0`). So on a small sphere pure Yang–Mills at large `N` has a confined phase whose
states are words of gluon letters, and it leaves that phase by a first-order transition. That is a statement at
weak coupling in a small volume. The paper claims nothing about infinite volume, and the thesis's own note on
this material stands: "nothing here bears on the Yang–Mills mass-gap programme" (Ch5 item (xxx)).

**Four points of method that this project can use.**

| | In the paper | For this project |
|---|---|---|
| 1 | The Hamiltonian acts on words: degenerate perturbation theory in Coulomb gauge gives an effective Hamiltonian inside each level (`h₂`, `h₄`, the hermitian form of Bloch and des Cloizeaux), and its thermal average with twisted propagators gives the effective action. "No time integrals and no integrals over the sphere are left" (§4.1, §6.2) | the form in which `Dominated` (`HolonomyTrace.lean`) would be proved: the trace over singlets at time period `n` as a holonomy integral whose effective action has a positive mass in every winding |
| 2 | The effective action at fixed holonomy is not unique: adding a multiple of the Gauss-law generator changes `Z[U]` by a total derivative, a change of variables `u₂ → u₂ + γ u₁²`. `c₃`, `Q₄` change, even in sign; the combination `I` does not (§5.5, (49)) | any statement here about the action of a holonomy has to be one that survives that change of variables |
| 3 | A cut-off on the modes breaks boosts and supersymmetry; it induces finite terms that have to be found and removed by imposing the broken symmetries, among them a relative renormalisation of time against space derivatives, the factor `4/3` (§9) | the transfer kernel here is taken with equal couplings in time and space (`heat = D · kin · D`); a Hamiltonian treatment is free to renormalise the two differently |
| 4 | The exchange of a massive mode always lowers the quartic term: `m\|u₂\|² + 2κ Re(u₁² ū₂) = m\|u₂ + (κ/m)u₁²\|² − (κ²/m)\|u₁\|⁴` (18) | a Schur complement, the same algebra as removing the vacuum direction from the gap form |

**The Lean, file by file, and what is teed up to carry here.**

| File | Theorems | Imports | Can it come here | What of it serves letters and words |
|---|---|---|---|---|
| rh-lean `hawking_page/HawkingPage.lean` | 112 | Mathlib and sealed statements of rh-lean (the Kerr file, the dimension ladder) | not as a file; its Mathlib-only identities can be proved again here | the letters: `z_twisted_lt_one`, `z_mono`, `confined_all_windings` (below the Hagedorn point every winding is massive; the even windings never go soft). The wall and the saddles: `density_nonneg_iff` (`1 + 2u cos θ ≥ 0` iff `\|u\| ≤ ½`), `gww_join`, `landau_thresholds`, `landau_barrier`, `transition_windows`. The exchange: `exchange_complete_square`, `exchange_lower_bound`. The duality `kw_duality` (`sinh τ · sinh τ* = 1`) |
| the same file, lattice letters | within the 112 | the same | no (it uses rh-lean's theta functions) | `e8_glue_three`: `Θ_{E₈} = Θ_{D₄}² + 3 Θ_{D₄+v}²` for every `t > 0`, with `triality` proved: `E₈` is two copies of `D₄` and three times the glue, on every shell. This is where the count `240 = 48 + 192` behind `PlaquetteCell.lean` (two plaquettes as an octonion) is a theorem |
| rh-lean `thesis_holonomy/` (`LightCone.lean`, `LetterConvergence.lean`, `BrandtSeries.lean`, `HorizonWindow.lean`) | 8, 27, 21, 10 | sealed statements of rh-lean | not read; not assessed | — |
| thesis `lean/Framework/Substrate/HagedornGibbsBias.lean` | 49 | Mathlib only | here already, as `YMGap/HagedornGibbsBias.lean` | the ring identities of the Hagedorn points |
| here: `HolonomyTrace.lean`, `LinkHolonomy.lean`, `PolyakovClasses.lean`, `TwoPlaces.lean`, `WindingCopies.lean`, `SliceGaussLaw.lean` | — | — | — | the holonomy thread above; `HolonomyTrace.lean` counts every letter as bosonic and has no wall, no saddles and no coupling |

Order of carrying, none started:

| | What | From | Gives |
|---|---|---|---|
| I0a | letters with statistics and every winding: `z_n = z_B(xⁿ) + (−1)^{n+1} z_F(xⁿ)`, `confined_all_windings` | the paper (11); `HawkingPage.lean` | `HolonomyTrace.lean` with the fermion sign it lists as missing. **The sign is done (2026-11-17)**: `EvenOddTrace.lean` part 2 (`zs`, `abs_zs_le`, `confinedS_le`, `dominated_of_dominatedS`). Not carried: `confined_all_windings` (the product over every winding as a limit) |
| I0b | the wall and the three saddles: `density_nonneg_iff`, `gww_join`, `landau_thresholds`; the exchange square | the paper (16), (19)–(25), (18); `HawkingPage.lean` | the Polyakov-loop potential next to `PolyakovClasses.lean`, which cites that measure by name only |
| I0c | Gauss's law on the graph of lattice classes: the integral over the links at fixed holonomies, the link weight, the half-step with a holonomy and its contraction in two parts | the paper (10), (11), (13) | **done 2026-11-17**, `ClassHolonomy.lean`: the holonomy model on the classes is derived from a gauge field (zero spatial coupling, time period one), no longer placed by hand |
| I0d | the map from a word of the Wilson theory to an observable of a holonomy: the word's own holonomy; it intertwines the kinetic step of the slice with the one-link step | Tom, 2026-11-17: "Its holonomy"; `SliceTensor.lean`, `KineticSlice.lean` | **done 2026-11-17** at zero spatial coupling, `WordHolonomy.lean`. The spatial coupling: row I0f |
| I0e | the word across the half-step between classes: a coarse word is the fine word of its paths, with the same holonomy; the kinetic step of the finer slice on it; the contraction in two parts for words on lattices over the classes | Tom, 2026-11-17: "Yes, the half-step"; `HalfStep.lean`, `HalfStepHaar.lean`, `ClassHolonomy.lean` | **done 2026-11-17** at zero spatial coupling, `WordHalfStep.lean`. Open: the spatial coupling; a member with lattices (the fifteen classes, or finite tori; for levels 11 and 23 the lattices themselves, with their neighbours, are in `scratch_lmfdb/` from LMFDB: each is a pair of classes, and the neighbour graph is the Brandt graph on pairs; level 167 is not in LMFDB's lattice table); the walk at 167 against LMFDB's Hecke data (`scratch_lmfdb/model.sage`, no Lean): the tables have LMFDB's polynomials at the 25 primes below 100, the flip `B₁₆₇` swaps two pairs of classes and is `−1` on the golden plane, and the walk with the flip gives the zeros of the fourteen L-functions as LMFDB has them; the loss form (the step is not symmetric); the two planes where the staircase by `1 + i + j` uses a link twice |
| I0f | the spatial coupling to first order: words on different links step independently; the derivative at `s = 0` of the one-step mean of a word is `−½` the covariance with the plaquettes that share a link with it | Tom, 2026-11-17: "Spatial coupling"; `SliceTensor.lean`, `PlaquetteLetter.weight2` | **done 2026-11-17**, `SpatialFirstOrder.lean`. Open: the second order and beyond (chains of plaquettes: the cluster expansion, at the coupling where it converges and not at the reference coupling); a statement at a fixed `s > 0`; the gauge average at `s ≠ 0`; the same for the gap of the transfer operator rather than the one-step mean |
| I0g | the coupling through the half-step at first order (Haar law: only fine plaquettes inside the fine word of a coarse word; none for the coarse plaquette of `1 + i + j`), and all orders (the mean of a word depends only on the couplings of the cluster around it) | Tom, 2026-11-17: "try the half step then all orders in s"; `SpatialFirstOrder.lean`, `WordHalfStep.lean` | **done 2026-11-17**, `SpatialCluster.lean`. Open: the expansion with bounds (coefficients, radius, a volume-uniform statement at a fixed small coupling); the smallest set of fine plaquettes with no free link on the loop of `1 + i + j` (I0h: seven), that its size is the first nonzero order of the coarse plaquette, and the coupling of the half-stepped law (how the coupling moves under a half-step); the same on a finite torus |
| I0h | the smallest closed set of fine plaquettes on the coarse loop of `1 + i + j`, and the order at which the coarse plaquette first moves | Tom, 2026-11-17: "find the smallest closed set on the coarse loop"; `SpatialCluster.lean` (peeling) | **done 2026-11-17**, `SpatialClosedSet.lean`: seven plaquettes in each of the six planes (no closed set of six or fewer, by a search the kernel runs; a closed set of seven exhibited); fewer than seven nonzero couplings leave the coarse plaquette at its Haar mean, and with one coupling `s` its mean is within `K\|s\|⁷` of it, on every finite region. Open: that the seventh order is not zero (the group and the price enter); a constant uniform in the volume (with `tilt_cluster_couplings`); a coarse law with a coupling, so that "the coupling moves as `s⁷`" is a statement about laws; nonzero temporal coupling |
| I0i | the pairs of the twelve links of the coarse loop: which are the seven | Tom, 2026-11-17: "okay that is really important because 12^2 - 144 modes and 7 are blocked"; "Pairs of its 12 links"; the thesis's `cavity_backbone` (`144 − 7 = 137`) and Chapter 8 ("the modes that cannot close in 3D") | **done 2026-11-17 as a count**, `CoarseLoopPairs.lean`: seven of the 144 ordered pairs of steps are the plaquettes of a smallest closed set (a step of one side with a step of the next, nine pairs less two parallel), 137 are not; all pairs together give the area seven; the surface uses all six coordinate planes. Open: a statement in which the 137 pairs do something (a coupling, a mode count of an operator on the loop); the same count for another half-step (I0j); the thesis's `Z_A` and `N_{B_6}` on this loop |
| I0j | the pair count for other half-steps: what is special to `1 + i + j` | Tom, 2026-11-17: "Yes, count them" (norm 2, norm 5) | **done 2026-11-17**, `HalfStepPairs.lean`: norm 2 has 8 steps and 64 pairs, with 2 or 4 by plane; norm 5 has 12 steps and 144 pairs like norm 3, with 5 or 9 by plane; norm 3 has 7 in every plane and is the only one of the three whose coarse plaquette projects on all six coordinate planes. By the script, the same for every quaternion of each norm; `1 + i + j + k` (norm 4) has 16 steps and ten in every plane. Open: a general theorem (the smallest closed set as the number of non-parallel pairs, or as the sum of the projected areas, and when it fails); norms 6 and 7; other paths than the staircase |
| I0k | the projected areas in `D₈`, `E₈`: is it eight, as two for each gauge field and time forwards and back | Tom, 2026-11-17: "the projected area should give 8 in d8 e8 it should be 2Xeach gauge field plus ergent time fwd and back"; the thesis's eight-dimensional cell (Chapter 4: three equal rotation planes, an unrotated direction, time) | **counted 2026-11-17**, `ProjectedAreas.lean`: for a root (norm 4 in doubled coordinates) the projected areas add to eight, as four planes of area two: `1 + i + j + k` on `ℤ⁴` in every plane; the roots of `E₈` on `ℤ⁸` when the coarse plaquette lies in the four axes of its sides (otherwise fourteen or sixteen). For norm 3 on `ℤ⁴` the seven is two for each of the three pairs of complementary planes and one more on the coarse plaquette's pair. Open: what the three gauge fields and time are in these counts (the three pairs of complementary planes in four dimensions? in eight?); the count on the lattices `D₈`, `E₈` themselves (links along roots, their plaquettes), if that is what is meant; closed sets in eight dimensions |
| I1 | `Dominated` as a statement about the action of the temporal holonomy on their slice kernel: a positive mass in every winding, uniformly in the volume | method point 1; `SliceGaussLaw.lean` (`heat_eq_gauge_average`) | the confined phase stated on their Lean. It is an input of the strength of T8 |

**Read for this.** The paper §1–§10 in full; not its appendices. `hawking_page/NOTES.md` §5c–§8; not §0–§5b.
`thesis_holonomy/` not read. The bodies of `HawkingPage.lean` not read.

## 3. Where things live

| What | Here (`new-physics`) | rh-lean | OpenAI collection |
|---|---|---|---|
| Their Yang–Mills proof | `ym_gap/YM/` (copied, 9,467 modules) | `intake/raw/yangmills_ym/` | — |
| Ward identities and the square inside their proof | `ym_gap/YM/AnalyticNext/CUBIC_MATCH/Ward.lean`, `QUARTIC_MATCH/Ward.lean`, `AnalyticBridge/VERIFIED_RESET_STEP/Squares.lean` | same files in the intake | — |
| The doubling criterion | `ym_gap/YMGap/TraceDoubling.lean`, `TraceConcentration.lean` | — | papers of family 215 (`trace.tex`, `finite-volume.tex`); no Lean of theirs |
| Decay for `O(n)`, verified | `openai-math/lean/OAI/Probability/ClassicalON/` | **not in the intake** (`intake/raw/openai_bridge/lean` has only `OAI/Bridge` and `OAI/Thesis`) | `lean/docs/215.md` |
| Twisted partition function | `ym_gap/YMGap/TwistedTrace.lean`, `CenterSymmetry.lean` | — | `ClassicalON/PeriodicPartition.lean` (`potential_partition_ratio`), `AnnulusCrossing.lean` |
| Twisted trace, thesis | `thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/` | `intake/raw/thesis_rh/lean_rh_final/RHClose/KreinHeckeTwistedMoment.lean`, `TwistedVEdgeTrace.lean`, `TwistedCuspSynthesis.lean` | — |
| Möbius / `(−1)^F` | `thesis_final/notes/Turok Correspondance/notebooks/159_…` | sealed `RH.Thesis.MoebiusDoor`; `intake/raw/thesis_lean_framework/Framework/Brandt/MobiusFermion.lean` | — |
| Reflection | `ym_gap/YMGap/ReflectionPositivity.lean`, `HalfEnergy.lean` | sealed `RH.KreinLanger` (`kernel_posSemidef`, `ham_comm_W`, `pencilRealisation_card_negEigen_le_one`), `RH.LocalWeil.pen_frickeOdd_nonneg`; intake `plans_2026-11-11/hurwitz_wilson` (reflection, crossing weight an `NNKernel`), `ym_positivity`, `plans_2026-11-03/sheet_swap` | `ClassicalON/TorusDouble.lean`; the reflection modules of the quasi-RH proof (`OAI/NumberTheory/DirichletL/Reflection/`) |
| Sheet swap | `thesis_final/09_…/review_checks_2026-10-29/sheet_swap_icosian/` | `intake/raw/plans_2026-11-03/sheet_swap/SheetSwap.lean` (`σ ≠ W`) | — |
| Turok's papers | `thesis_final/notes/Turok Correspondance/` | `intake/raw/thesis_other/notes/Turok Correspondance/` | — |
| The bootstrap paper and its certificate method | this file §2 H; thesis Ch5 §5.5.5 (xxxi), Ch14 §14.4.3 | `literature/papers/bootstrap.pdf`; `intake/raw/plans_2026-11-16/modular_bootstrap/` (`paper/`, `Paper.lean`, `Bootstrap.lean`, `NOTES.md`) | — |
| The Hawking–Page paper: letters, words, Gauss's law | this file §2 I; thesis Ch5 §5.5.5 (i)–(xxx); `YMGap/HolonomyTrace.lean` and the holonomy files | `literature/papers/2611.00175v1.pdf`; `intake/raw/plans_2026-11-16/hawking_page/`, `thesis_holonomy/` | — |
| Map of all of it | this file; the mechanisms note | `dag/YM_MAP.md` §8 (points here) | `openai-math/CONTENTS.md` |

## 4. The rh-lean side (from a session rooted there)

1. Take `openai-math/lean/OAI/Probability/ClassicalON/` and its comparator into the intake
   (`intake/raw/openai_bridge/`), with the three papers of family 215 that carry the trace argument.
2. An intake folder for the twisted trace at rh-lean's pin: the recursion and the concentration lemmas
   (`TraceDoubling.lean`, `TraceConcentration.lean` use Mathlib only and should compile there unchanged), and the
   statement joining `twistedTraceMoment_eq_zero_of_swap` with the centre twist.
3. `dag/YM_MAP.md` §8: add the split, the trace route and this plan.

## 5. Reading still owed

- The `O(3)` paper: `trace.tex` §"A fixed physical box" and §"Local insertions and the volume limit", `os.tex`,
  `uniqueness.tex`, `volume.tex`. The `O(4)` paper: `finite-volume.tex`, `rectangle-doubling`, `06-comparison.tex`.
- The `O(n)` paper: `rotation.tex` from "The family inequality" on, `annulus.tex`, `clusters.tex`.
- Their Yang–Mills library: the bodies of `CUBIC_MATCH/Ward.lean`, `QUARTIC_MATCH/Ward.lean`, `Squares.lean`; where
  the transfer-operator representation of Theorem 5.1 is.
- Turok: seven of the fifteen papers are known only through the digest; `3_synthesis_connections.md`,
  `4_writeup_for_turok.md` and the correspondence notebooks are unread; Ch4 §4.3.3.

## 6. Housekeeping

- The six files of §0 and `LadderGap.lean` are imported by `YMGap.lean` and have never been built by `lake`.
  `.lake/build/lib/lean/YMGap/` has hand-written outputs for `CenterSymmetry`, `TwistedTrace`, `TraceDoubling`,
  `TraceConcentration` (written with `lake env lean -o` so that later files can import them); the next build
  replaces them.
- The folder is committed in git (see the status section above); not pushed.
- `YMGap/MassGap.lean`'s header said the terminal rests on three `sorry`s; corrected 2026-11-15 to the one open
  statement. The `## Build` section of the README was empty on 2026-11-15 morning.
- The mechanisms note has two sections numbered around 3.20: the ladder is §3.20, the Turok pass is §3.21.

## 7. Order

*(2026-11-15. Superseded by "The attack", "The order", at the top of this file.)*

1. T3, T4 (close the abstract trace argument in two directions).
2. T5 (four directions).
3. A3 (the area statement on two copies of the lattice law), then B1 and A1.
4. T6, then C1 (Wilson tori with unequal periods; the twist as a trace).
5. T7 and the restatement of the open statement as T8.
6. C2–C4. C5 and D1 are research questions, not steps.
