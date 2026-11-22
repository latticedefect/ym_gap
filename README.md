# ym_gap — additions to the OpenAI Yang–Mills Lean, stated against its public specification

Started 2026-11-14 (Tom: "can we improve their lean", "Yes, set it up").

The OpenAI submission of 2026-10-28 proves `YangMills.JointExistence` (`ChallengeSpec.lean`). Its three public
statement files import only Mathlib, so statements about its conclusions can be written and checked without its
9,477 source files. This project holds such statements.

## Start here

| To know | Read |
|---|---|
| what the OpenAI Lean proves, what it leaves open, and exactly what this project is trying to add | [docs/OPENAI_SUBMISSION.md](docs/OPENAI_SUBMISSION.md) |
| the routes to the terminal: every closed statement with its computed status, the doors and their axioms, the modules on no route | [dag/ROUTES.md](dag/ROUTES.md) (generated) |
| every module, by area, with what a route uses of it | [dag/INVENTORY.md](dag/INVENTORY.md) (generated) |
| every theorem with its conclusion | [dag/THEOREMS.md](dag/THEOREMS.md) (generated) |
| their library: folders, sizes, and the files of theirs that ours import | [dag/THEIR_LIBRARY.md](dag/THEIR_LIBRARY.md) (generated) |
| **the plan of attack**: their proof point by point, what the gap is geometrically, the two arenas, the connections that are theorems, three lines of attack, the order; then the tracks, with the two Anthropic papers (§2 H, §2 I) | [PLAN.md](PLAN.md), "The attack" |
| each result in prose, in the order it was proved | the sections of this file, below |
| the session log (lettered entries) and the thesis-side account | `thesis_final/agents.md`; `thesis_final/09_strong_yangmills_qed_precision/OPENAI_YM_THESIS_MECHANISMS_2026-11-14.md` |

One `sorry` in the project: `YangMills.wordLossContraction` in `YMGap/Challenge.lean`, which no file imports and
which is outside the default target. Status is never typed in: it is computed by `scripts/graph.py` and printed in
`dag/`.

## The folder

| Path | What it is | Lake library |
|---|---|---|
| `PublicTheory.lean`, `PublicWilson.lean`, `ChallengeSpec.lean` | the submission's public statement files, byte for byte | `WilsonPublic` |
| `YM/` (9,456 files), `PublicView.lean`, `WilsonBridge.lean`, `HierarchyBridge.lean`, `TraceBridge.lean`, `ContactSpec.lean`, `ContactBridge.lean`, `Construction.lean`, `Solution.lean` | the submission's library and final theorem, byte for byte from yang-mills-group/YM @ 55ba9fc; hashes in `SPEC.sha256`; licence and notice in `LICENSE.openai-ym`, `NOTICE.openai-ym` | `YMVendor` |
| `OAI/` | three files of openai/math, byte for byte; hashes in `OAI.sha256` | `OAIVendor` |
| `Definitions/`, `GoldenResidue.lean`, `GoldenResidue.pin.diff` | two files from rh-lean, the second adapted to this pin (the diff records the ten lines) | `RHVendor` |
| `RHClose/` | rh-lean's half-step chain, adapted to this pin (`*.pin.diff`); each file checked alone | none: not in `lakefile.toml`, and no module imports it |
| `YMGap/`, `YMGap.lean` | this project's modules and the root that imports them | `YMGap` (default target) |
| `dag/` | the graph, generated from the compiled project; `dag/README.md` says how | — |
| `docs/` | `OPENAI_SUBMISSION.md` (their Lean and the open statement); `SUMMARY_2026-11-15.md` (the reference-level session) | — |
| `scripts/` | `graph.py` and `graph_body.lean` (the graph), `their_library.py` (the index of `YM/`), `cert167.sage` (the certificate at level 167) | — |
| `scratch_phase_gap/` | `#print axioms` files for the route and for the side files | — |
| `scratch_small_torus/` | the small-torus study of the transfer step: Sage script, receipts, `RESULTS.md` | — |

## Checks

    shasum -a 256 -c SPEC.sha256 | grep -v ': OK$'        # their files unchanged (prints nothing)
    shasum -a 256 -c OAI.sha256
    lake env lean YMGap/<Module>.lean                      # check one module (no whole build)
    python3 scripts/graph.py                               # read the compiled project, rewrite dag/
    python3 scripts/graph.py --derive                      # rewrite dag/ from the last reading
    python3 scripts/their_library.py                       # rewrite dag/THEIR_LIBRARY.md

A new module gets, in the commit that adds it: its `import` in `YMGap.lean`, its area in `scripts/graph.py`
(`AREAS`), and a regenerated `dag/`. `dag/INVENTORY.md` §Checks names any module that misses one of these.

## Layout, file by file (written by hand; kept as the record)

The generated table is `dag/INVENTORY.md`. This one is written as the files are added. The rows of the 98 modules of 2026-11-16 to 2026-11-18 that had none were drafted on 2026-11-18 from the
modules' docstrings and Lean, with the route status and the kind (rh-lean's tiers) from `dag/`; 64 of them also
have a section below that walks through the proof. Every module of `YMGap/` has a row.

| File | What it is |
|---|---|
| `PublicTheory.lean`, `PublicWilson.lean`, `ChallengeSpec.lean` | their public statement files, copied byte for byte from yang-mills-group/YM @ 55ba9fc, `submissions/openai-20261028/submission/`; hashes in `SPEC.sha256` (equal to their `SOURCES.sha256` entries); their licence and notice are `LICENSE.openai-ym`, `NOTICE.openai-ym` |
| `YMGap/MassGap.lean` | the mass gap stated in their language, with its elementary consequences; no `sorry` |
| `YMGap/PhaseUniqueness.lean` | clustering of the mixed state forces every phase to agree with it; no `sorry` |
| `YMGap/CentrelessGroup.lean` | on `PlaquetteAngle.lean` and their `YM/Gauge/Lie.lean`: **a simple group with no centre, `O(3) ⊕ 1₄ ⊂ U(7)`, and what the doors may ask of every simple group**. Theorem. `isSimple`, `scalar_eq_one`, `one_le_re_trace`, `not_familyScalarCentreHalves` (`FamilyScalarCentreHalves` is false), `norm_integral_walkWilson_ge` (no area law in the defining representation for this group), `familyCoarseAreaAll_holds`, `jointExistenceWithGap_of_coarseClass` (the coarse-area door needs `CoarseClassInput` alone), `coarseClassInput_models`. A door (`jointExistenceWithGap_of_coarseClass`); no `sorry` |
| `YMGap/CentrelessDoors.lean` | on `CentrelessGroup.lean`, `StartExact.lean`, `FluxTelescope.lean` and `SheetDoor.lean`: **the vortex doors at a group with no centre ask line A's start**. Theorem. `noFlux_one`, `deficit_one` (the trivial twist), `noFluxDecay_iff` (`NoFluxDecay ↔ TorusStartAt` for centre element `1`), `familyCentreHalves_of_ownStart`, `torusStart_of_noFluxDecay`, `isSimpleSO`, `noCentreSO` (`SO(3) ⊕ 1₄` is simple with no centre), `torusStartSO_of_familyCentreHalves` and the three like it. Not a door; no `sorry` |
| `YMGap/G2Group.lean` | on `CentrelessDoors.lean`: **`G₂ = Aut(𝕆)` as a gauge group: simple, no centre**. Theorem. `gaugeG2` (the real unitary `7 × 7` matrices preserving the octonion three-form), `mem_lie_iff` (Lie algebra = real skew derivations), `lie_eq` (coordinates in a root basis at `ℓ = e₆`), `isSimpleG2`, `noCentreG2`, `scalar_eq_one`, `stab_ell` (the stabiliser of `ℓ` in `g₂` is `su(3)`), `not_familyScalarCentreHalves`, `torusStartG2_of_familyCentreHalves` and the three like it. Not a door; no `sorry` |
| `YMGap/TorusStartConst.lean` | on `CentrelessDoors.lean`: **line A's start needs one constant, not every prefactor**. Theorem. `torusStartAt_iff_const`, `ownTorusStart_iff_const`, `ownStart_iff_torusStartConst` (`FamilyOwnStart ↔ FamilyTorusStartConst`: one `K` and one `Δ > 0` per family with the own torus's doubling defect at most `K e^{−ΔL}`), and the door `jointExistenceWithGap_of_torusStartConst`; no `sorry` |
| `YMGap/PenaltyOne.lean` | on `TorusStartConst.lean`: **line A's input is needed only at the families their construction returns**. Theorem. The chain of line A at one family (`ownStartAt_of_torusStartAt`, `periodRateAt_of_ownStartAt`, `sliceGapAt_of_periodRateAt`, `periodDefectAt_of_periodRateAt`, `chessDefectAt`, `quadThermalAt`, `thermalAt`, `bridgeAt`), the door `jointExistenceWithGap_of_torusStartConstOne` from `FamilyTorusStartConstOne` (penalty one), and `doublingDefect_eq_levelZero` (line A's defect at their level 0 when a volume and its double share the bare coupling, which their history does not say); no `sorry` |
| `YMGap/GolayTuryn.lean` | on `GolayQR.lean`, `E8Names.lean` and `Level23.lean`: **Golay is three Hamming blocks (Turyn), and the three classes at 23 are not read by the code's bits**. Theorem; Computation (`decide +kernel`). `hp_perm`, `hamming_meet`, `span_basisH`, `gen_mem`, `basis_eq`, `turyn_eq_golay`, `golay_eq_turyn`, `isExtendedBinaryGolayCode_turyn` (the `[8, 4, 4]` code three times gives the `[24, 12, 8]` code, so word → Hamming → Golay = QR mod 23 is a chain of theorems); `shift_at_classes`, `classes_restrict_onto` (the QR code restricted to the supersingular positions `0, 3, 19` is all of `𝔽₂³`). Not on a route; no `sorry` |
| `YMGap/ThetaBrandt23.lean` | on `Level23.lean`: **the 2-isogeny walk at 23 is the theta series of six lattices**. Theorem; Computation (`decide +kernel`). `len_G1` … `len_G6` (sums of squares), `theta_eq_boxCount`, `theta_brandt23` (`B₂(23) i j · |O_j^×|` = the number of `x ∈ ℤ⁴` of norm 4 in LMFDB's lattice `4.4.529.2.0.*` of the pair), `theta_units`, `theta_brandt23three`, `B2_mul_B3`, `B3_charpoly` (`(B₃ − 4)(B₃² − 5) = 0`). Not on a route; no `sorry` |
| `YMGap/Wilton23.lean` | on Mathlib: **Wilton's congruence, `Δ ≡ η(z)η(23z)` mod 23**. Theorem; Computation (`decide +kernel`). `one_sub_pow_23`, `wilton` (exact at every truncation, by Frobenius over `𝔽₂₃`), `tau_mod_23` (`τ(n) ≡ a_n` mod 23 for every `n`), `tau_lmfdb`, `etaEta_lmfdb` (LMFDB's `1.12.a.a` and `23.1.b.a` to `n = 30`), `etaEta_classGroup` (`2a_n = r_{Q₁}(n) − r_{Q₂}(n)`, the class group of ℚ(√−23), to `n = 30`). Not on a route; no `sorry` |
| `YMGap/WilsonLoop.lean` | paths, holonomy and the Wilson loop on their `Configuration`; gauge invariance, the bound by one, the Wilson energy as a sum over elementary loops; no `sorry` |
| `YMGap/WilsonLaw.lean` | their `wilsonLaw` is a probability measure at every β; loop expectations exist and are bounded by one; no `sorry` |
| `YMGap/ZeroCoupling.lean` | the exact results at β = 0: disjoint regions are uncorrelated; loops through a once-used link vanish; no `sorry` |
| `YMGap/ReflectionPositivity.lean` | reflection positivity of their `wilsonLaw` from a `WilsonReflection` (a reflection splitting); no `sorry` |
| `YMGap/TimeReflection.lean` | the time reflection on their lattice and the invariance of the Wilson energy under it; no `sorry` |
| `YMGap/LinkClasses.lean` | shared, positive and negative links on a lattice of even side; no `sorry` |
| `YMGap/ReflectionSplit.lean` | the splitting preserves the product measure; no `sorry` |
| `YMGap/HalfEnergy.lean` | the half energy, the assembled splitting, and `reflection_positive_wilsonLaw`; no `sorry` |
| `YMGap/Translation.lean` | translations of their lattice; the Wilson energy and `wilsonLaw` are translation invariant; how translations pass through the time reflection; no `sorry` |
| `YMGap/HankelLattice.lean` | observables of a time slab, reflection positivity for them, the time correlator, and its positivity as a kernel in the time shifts (positive Hankel matrices); no `sorry` |
| `YMGap/HankelGap.lean` | the thesis's Hankel criterion for a gap, copied byte for byte from `brandt_bridge/BrandtBridge/HankelGap.lean` (sha256 `25ab2a7f…8234`); it compiles unchanged at their pin; no `sorry` |
| `YMGap/ChannelGap.lean` | the correlator is real and satisfies Cauchy–Schwarz; the Hankel gap condition on their correlator, its consequences (exponential decay), and its relation to the thesis's criterion; no `sorry` |
| `YMGap/Replica.lean` | two copies of the lattice; the partial swap of the copies on a set of links preserves the doubled product measure; no `sorry` |
| `YMGap/Activity.lean` | the Wilson weight as a product of plaquette factors in `[1, e^{2|β|}]`; the weight of a set of plaquettes in two copies; no `sorry` |
| `YMGap/ClusterBound.lean` | the cluster induction: the estimate behind exponential clustering, independent of the lattice size; no `sorry` |
| `YMGap/Clustering.lean` | the covariance under `wilsonLaw` as a doubled integral, and the clustering theorem for a general distance; no `sorry` |
| `YMGap/PlaquetteCount.lean` | at most 6 plaquettes through a link and 21 sharing a link with a plaquette, the true counts in four dimensions, on their lattice of any size; no `sorry` |
| `YMGap/TimeClustering.lean` | **exponential clustering in the time direction at small `|β|`, uniform in the volume**, with explicit constants; the connected time correlator; no `sorry` |
| `YMGap/SlabClustering.lean` | clustering against observables of a time slab; the correlator of a mean-zero local observable decays in the torus distance; no `sorry` |
| `YMGap/SpectralGap.lean` | log-convexity of the even correlators, the finite-volume form of the gap, and **the gap in the infinite-volume limit**; no `sorry` |
| `YMGap/HankelLimit.lean` | the correlator of a combination of time translates is a Hankel sum; **the Hankel gap condition holds in the infinite-volume limit**; no `sorry` |
| `YMGap/VolumeComparison.lean` | the expectation with only a set `Q` of plaquettes in the action; it does not feel plaquettes far from the observable; no `sorry` |
| `YMGap/BoxPotential.lean` | a box `[0, R)⁴` in the torus, its depth function and the plaquettes of its interior; no `sorry` |
| `YMGap/BoxEmbedding.lean` | the same box in lattices of different sizes; the expectation over its interior plaquettes is the same number in all of them; no `sorry` |
| `YMGap/InfiniteVolume.lean` | **the infinite-volume limit exists and is unique among the periodic lattices**, at small `|β|`, with an exponential rate; no `sorry` |
| `YMGap/LimitGap.lean` | the time correlator of a box observable is the expectation of a box observable; **the infinite-volume limit has a mass gap**, with no hypothesis of convergence; no `sorry` |
| `YMGap/MomentOperator.lean` | from a moment sequence with the two Hankel conditions, a real Hilbert space, a vector and a self-adjoint operator of norm at most `λ` with those moments; imports only Mathlib; no `sorry` |
| `YMGap/ChannelOperator.lean` | positivity of the limiting correlators; **the transfer operator of the limit in the channel of an observable, self-adjoint with `‖T‖ ≤ λ`**; no `sorry` |
| `YM/` (9,456 files), `PublicView.lean`, `WilsonBridge.lean`, `HierarchyBridge.lean`, `TraceBridge.lean`, `ContactSpec.lean`, `ContactBridge.lean`, `Construction.lean`, `Solution.lean` | their library and their final theorem, copied byte for byte from yang-mills-group/YM @ 55ba9fc (taken from the copy in `~/Developer/rh-lean/intake/raw/yangmills_ym/`; hashes in `SPEC.sha256`, each checked against their `SOURCES.sha256`): the import closure of `Construction` and `Solution`, 9,467 modules. **Their existence theorem is in this project**: `YangMills.constructed` (`Construction.lean`) and `YangMills.jointExistence` (`Solution.lean`) build here and `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for both. Their `YM.lean` is not copied |
| `YMGap/GapSupport.lean` | `YM.Paley.supports_above`: their support lemma with a gap, the analytic core of `SpectralInput`; no `sorry` |
| `YMGap/EnergyGap.lean` | against the public axioms: decay in Euclidean time of the time translations gives the energy gap `σ(H) ⊂ {0} ∪ [Δ, ∞)`; no `sorry` |
| `YMGap/Reduction.lean` | uniform clustering of the lattice family and of the continuum correlations, stated on their public objects; **the terminal proved from three named inputs**; no `sorry` |
| `YMGap/Boost.lean` | boosts as elements of their public `ProperLorentz` (determinant one with no matrix computed); a nonzero momentum of the forward cone with `p² < Δ²` is carried by a boost to energy below `Δ`; no `sorry` |
| `YMGap/LorentzGap.lean` | covariance of the energy–momentum measure, from the public Poincaré action and `W0`; **under `W0` an energy gap is a mass gap: `LorentzInput` is proved**; no `sorry` |
| `YMGap/EuclideanGap.lean` | why the reconstruction input is not reached from the public fields; the Euclidean vectors stated on the public objects (`Hierarchy.EuclideanVectors`); **given them, clustering of the selected phase gives the mass gap**; no `sorry` |
| `YMGap/ConstructedVectors.lean` | on their copied library: **the hierarchies of the submission's construction have Euclidean vectors** (`hierarchy_euclideanVectors`); the terminal from the transfer input and the clustering input stated for their construction; no `sorry` |
| `YMGap/ConstructedTransfer.lean` | on their copied library: **the transfer step for the hierarchies of the submission's construction** (`hierarchy_timeClusters`: uniform clustering of the lattice family gives clustering of the mixed continuum state, from their point limits); **the terminal from the clustering input alone** (`jointExistenceWithGap_of_constructedClustering`); no `sorry` |
| `YMGap/ConstructedPhases.lean` | on their copied library: **clustering of the mixed state makes the vacuum of the mixed theory unique** (`uniqueHeat_of_timeClusters`), and then **there is one phase** (`subsingleton_phases`, `hierarchy_phasesAgree`); **the terminal from uniform clustering alone** (`jointExistenceWithGap_of_uniformClustering`); no `sorry` |
| `YMGap/BlockContraction.lean` | on their copied library: **one inequality at one block scale** (`ContractsAt V ℓ w`: one step of the transfer operator blocked to Euclidean time `ℓ` contracts everything orthogonal to the vacuum by `w < 1`); it gives decay at every time, a unique vacuum and **the mass gap `−log w / ℓ`** (`hasMassGap_of_contractsAt`); **the terminal from it** (`jointExistenceWithGap_of_blockContraction`); **uniform clustering implies it** (`constructedBlockContraction_of_uniform`); no `sorry` |
| `YMGap/LatticeContraction.lean` | on their copied library: **the one-scale inequality on the Wilson lattice measures of the family** (`LatticeBlockContraction C f s κ`: for every finite combination `F` of smeared words, `Re⟨(θF)^* F_s⟩ − |⟨F⟩|² ≤ κ (Re⟨(θF)^* F⟩ − |⟨F⟩|²) + ε` on all large volumes and fine lattices); **it gives the inequality of the limit** (`contractsAt_of_lattice`, through their smeared limits and their peaking argument); **the terminal from it** (`jointExistenceWithGap_of_latticeContraction`); no `sorry` |
| `YMGap/SmearedVectors.lean` | on their copied library: the vectors of smeared words in the Osterwalder–Schrader space (`smearedVec`, an integral of word vectors), their inner products, vacuum components and time translates; **the converse: the inequality of the limit gives the lattice inequality** (`latticeBlockContraction_of_contractsAt`); **the two open statements are equivalent** (`constructedLatticeContraction_iff_block`) and **uniform clustering gives the lattice statement** (`constructedLatticeContraction_of_uniform`); no `sorry` |
| `YMGap/TheirTheorem.lean` | on their final theorem: `OneScaleInequality` (every family with their data `Final` satisfies the one-scale inequality on its Wilson lattice measures); **their `YangMills.constructed` and `OneScaleInequality` give the terminal** (`jointExistenceWithGap_of_inequality`); no `sorry` |
| `YMGap/SecondDifference.lean` | the open statement split in two. `GapAbove V ℓ κ`: `κ‖u‖² − (1+κ)‖e^{−ℓH}u‖² + ‖e^{−2ℓH}u‖² ≥ 0` for every vector, the gap above the ground space with no vacuum subtraction; **`contractsAt_iff_gapAbove_and_uniqueHeat`**: the one-scale inequality is that gap inequality together with a unique vacuum; `LatticeGapAbove`, the same inequality on the Wilson lattice measures, using reflected two-point pairs only, equivalent to the statement on the limit (`latticeGapAbove_iff_gapAbove`); **`oneScaleInequality_iff_gap_and_vacuum`**: `OneScaleInequality ↔ OneScaleGap ∧ VacuumUnique`; `jointExistenceWithGap_of_gap_and_vacuum`; no `sorry` |
| `YMGap/CenterSymmetry.lean` | the centre symmetry: for a scalar matrix `z = ω·1` in the gauge group, the twist by `z` of every link in one direction that starts on one hyperplane (one sheet of links) leaves `wilsonEnergy` and `wilsonLaw` unchanged at every `β` (`wilsonEnergy_centerTwist`, `integral_wilsonLaw_centerTwist`); a Wilson loop is multiplied by `ω` to its net crossing number of the sheet (`wilsonLoop_centerTwist`); **the Polyakov loop has expectation zero at every coupling** for `ω ≠ 1` (`integral_polyakovLine_eq_zero`); no `sorry` |
| `YMGap/KreinSquares.lean` | two identities: the Wilson energy is a sum of squares, each plaquette term `‖1 − U_p‖²/(2N)` in the Frobenius norm (`wilsonEnergy_eq_sum_sq`); the reflection form is the square of the part even under the reflection minus the square of the odd part, and on observables of the positive half the odd part is dominated by the even part (`WilsonReflection.odd_le_even`); no `sorry` |
| `YMGap/TwistedTrace.lean` | the partition function with a twisted action (`twistedPartition`): on the plaquette `p` the holonomy is multiplied by `z^{n p}` for a scalar group element `z = ω·1`; it depends on `n` only modulo coboundaries (`twistedPartition_add_coboundary`); moving the twist across a Wilson loop multiplies the loop by a phase (`twistedLoop_add_coboundary`); the free energy of a twist is at most `2|β|` per twisted plaquette (`twistedPartition_ratio_bounds`); no `sorry` |
| `YMGap/TraceDoubling.lean` | the doubling criterion of OpenAI's `O(3)`/`O(4)` mass-gap papers, as a recursion on a function `L n w` (the logarithm of a torus partition function): with `Δ = 4L(n,w) − L(2n,2w)`, in which area terms cancel, `Δ ≤ 2⁻¹⁰` at one box gives `Δ(2ᵏn, 2ᵏw) ≤ 2^{−2ᵏ}/64` (`delta_iterate`) and a gap `log 2/n` at every larger volume (`gap_of_delta`); Mathlib only; the positivity of the transfer operators is a hypothesis; no `sorry` |
| `YMGap/TraceConcentration.lean` | that hypothesis in one direction for a finite spectrum `λ_i ≥ 0`, `Z n = Σ λ_iⁿ`, `p n = 2 log Z n − log Z(2n)`: `p ≥ 0`, `1 + s ≤ e^p` for the excited trace `s`, `(λ_j/λ₁)ⁿ ≤ 2p` and `p(2n) ≤ 4p(n)²` when `p ≤ 1/4`; Mathlib only; no `sorry` |
| `YMGap/KreinPencil.lean` | the thesis's pencil form for the transfer step, `pencil V ℓ w u = w²‖u‖² − ‖e^{−ℓH}u‖²` (the Brandt tower's `pen ℓ u u = 4ℓ‖u‖² − ‖T_ℓ u‖²`, with the vacuum for the photon and `ContractsAt` for Ramanujan at `ℓ`): `ContractsAt` is `pencil ≥ 0` off the vacuum, is pole-paid positivity for every vector (`contractsAt_iff_pencil_paid`), and is "no negative-definite plane", Krein index one (`contractsAt_iff_no_negPlane`); for a swap (a unitary involution commuting with the transfer step and fixing the vacuum, a hypothesis) the odd sector has no ghost and the statement splits by sector (`Swap.pencil_odd_nonneg`, `Swap.contractsAt_iff_even_odd`); for two copies, `ContractsAt` is contraction of the Gram determinant of every pair of vectors, with nothing subtracted (`contractsAt_iff_area`); the terminal from either form (`jointExistenceWithGap_of_kreinIndexOne`, `jointExistenceWithGap_of_areaContraction`); no `sorry` |
| `YMGap/ParitySwap.lean` | on `KreinPencil.lean` and `LossContraction.lean`: **the spatial reflections as unitaries of the chamber** (PLAN G5). Their axiom `RealSpin.mirror` makes the 48 signed permutations fixing the time axis a unitary representation of the chamber (`rep`, `rep_comp`, `rep_one`, `norm_rep`, `inner_rep`) commuting with the transfer semigroup (`rep_E`) and fixing the vacuum (`rep_omega`); the mirror of a spatial axis is a `Swap` (`swap`). The loss of a vector is the loss of its even part plus that of its odd part (`loss_even_add_odd`); a contraction in each sector at late steps is a contraction at every step (`contract_of_sectors`); doors `wordLossContraction_of_sectors`, `jointExistenceWithGap_of_sectors` from `SectorLossContraction` (open; a door, not weaker). Charge conjugation is not an axiom of their table; colour acts trivially on their letters; no `sorry` |
| `YMGap/OddFromEven.lean` | on `ParitySwap.lean`: **the odd sector from the even one, by doubling across a second mirror**. For a combination of words in `t > 0, c > 0`, its doubled vector (the mirror image across `c = 0` next to the word) has time correlation equal to a reflection-positive square in the direction `c` (`gram_pair`, `inner_pairVec`, their `RealSpin.mirror` turning `c` into time), whose vacuum component is the combination's correlation; so `|⟪u, e^{−sH}u⟫|² ≤ ⟪v, e^{−sH}v⟫` (`norm_inner_le_quadVec`). The double of an odd part is even (`pairVec_odd_even`); moving the copies apart along `c` removes its vacuum part when the vacuum is unique (`quadVec_along`, `orth_eq_of_uniqueHeat`). **`odd_bound`**: an even gap `κ` (`EvenGap`) gives the odd part of every word `√κ` per step. In the selected phase (`F.α.leaps`, unique vacuum by their certificate): `diagonalDecay_of_evenGap` (rate `−log κ/(2ℓ)`), `hasMassGap_of_evenGap`, door **`jointExistenceWithGap_of_selectedEvenGap`** from `SelectedEvenGap` (open; weaker than the selected phase's gap, `evenGap_of_gap`; not compared with the `sorry`, which is on the mixed state); no `sorry` |
| `YMGap/ThreeMirrors.lean` | on `OddFromEven.lean`: **all three spatial mirrors, every sector from the fully even one**. The mirror `c` swaps the two copies of a pair across `c = 0` and conjugates them (`act_pair_self`), so it fixes the double of a self-conjugate family (`pairVec_even_self`); every combination is `Re + i Im` with both parts self-conjugate families of words and their conjugates (`conjW`, `reF`, `imF`, `vec_re_im`); a mirror `b ≠ c` fixes the double of a `b`-eigenfamily (`pairVec_even_other`). `double_bound`: the doubling argument for any family whose doubles lie in a sector with a gap. A word placed in `x₀, x₁ > 0` (moved by their unitary translations, `word_bound1`) is its fully even part plus four pieces, doubled across the mirror `1` (`piece_bound1`) or `0` (`piece_bound0`); **`word_bound`**: the gap of the fully even sector (`FullEvenGap`) gives every word `κᴺ`. Door **`jointExistenceWithGap_of_selectedFullEvenGap`** from `SelectedFullEvenGap` (open; weaker than `OddFromEven.SelectedEvenGap`, `selectedFullEvenGap_of_selectedEvenGap`; the quarter turns of the cube not used; not compared with the `sorry`); no `sorry` |
| `YMGap/DiagonalPositivity.lean` | on `ThreeMirrors.lean`: **reflection positivity across the diagonal plane `x₀ = x₁`**, the first piece of the chessboard over the cube's nine planes. Their phases are covariant under every orthogonal map acting on the field classes (`Rotation.Oriented`, `Selection.Certificate.sym`; laws `Locals.spots`), and a register word is read through its classes (`at_project`), so a rotated word has the same expectation (`expect_rotW`). The half-step turn `kturn` (`x ↦ (−x₃, (x₀+x₁)/√2, x₂, (x₀−x₁)/√2)`) sends the side `x₀ > x₁` to positive time and the diagonal reflection to the time reflection (`kturn_comm`, `class_turn_reflect`), so the mirror pair across `x₀ = x₁` is the time Gram kernel of the turned words (`expect_reflectD`, `expect_reflectD_inner`). **`diagonalRP`**, **`selected_diagonalRP`**: positivity in the form of their `Table.RP`. Every diagonal plane `g(x₀ = x₁)` by their signed permutations (`reflectAcross`, `diagonalRP_moved`, `selected_diagonalRP_moved`); no chessboard yet; no `sorry` |
| `YMGap/CubeChessboard.lean` | on `DiagonalPositivity.lean`: **the chessboard estimate and the cube's chambers**. Abstract: for markings `B` of the chambers with the Schwarz inequality across each wall, `z(B)² ≤ z(B ∘ fold₊) z(B ∘ fold₋)`, and folds that carry every chamber to one, `z(B)^N ≤ c^{count B}` (**`chessboard`**, by a maximum: the folds keep the count on average, `count_fold`). The cube: their 48 spatial signed permutations, the walls `x₂ = 0`, `x₀ = x₁`, `x₁ = x₂` of `x₀ > x₁ > x₂ > 0`, and kernel checks over the 48 (`reflC_reflC`, `side_reflC`, **`comp_walls`**: three rounds of folds reach the fundamental chamber). The copies of a word (`copy`, `parity`) and **`tilde_copy`**: a wall's reflection carries the copy in one chamber to the copy in the reflected one. Not yet: the Schwarz inequality for the 48-copy words of the selected phase, the bound on a correlation, the vacuum part; no `sorry` |
| `YMGap/CubeSchwarz.lean` | on `CubeChessboard.lean`: **the chessboard for the 48 copies of a word in the selected phase**. A word near `a·(3, 2, 1)` has its 48 copies each on its chamber's side of every wall (`lamR_side`; the wall at the moved base point is a nonzero integer, `lam_ne`, kernel) and copies in different chambers apart (`chamber_eq`), so every marking is a distinct word (`distinct_confP`); across a wall the marked copies split into the positive side and the reflection of the rest (`confP_split`, `tilde_side`); each wall's mirror pairs are inner products in the chamber (`wall_inner`: `x₂ = 0` by the axis turn, `x₀ = x₁` by the half-step turn, `x₁ = x₂` by the cycle of the axes). So the Schwarz inequality holds for every marking (`schwarz_marking`), the chessboard gives `‖⟨X⟩‖⁴⁸ ≤ ‖⟨48 copies⟩‖` (`chessboard_word`), and **`corr_chessboard`** / **`selected_corr_chessboard`**: `|⟪z, e^{−τH}z⟫|⁴⁸ ≤ |⟪v, e^{−τH}v⟫|`, `v` the 48 copies. The clustering and the door are in `CubeCluster.lean` and `CubeGap.lean`; no `sorry` |
| `YMGap/CubeCluster.lean` | on `CubeSchwarz.lean`: **clustering of the 48 copies through their slab operators**. A slab followed by a future word moved forward and across is `place d Z ∘ e^{−tH} ∘ U_s` on the word's vector (`peel`). `e^{−tH} U_s ψ → ⟪Ω, ψ⟫Ω` uniformly in the translation (`tendsto_E_U`). A chain of slabs in time order, with offsets growing in time, tends to the product of the later groups' expectations times the first group's vector (**`chain_tendsto`**). The copies are put in time order by their rotation covariance, through the rational orthogonal map with time row `(2, 14, 23, 0)/27` (`qturn`); the 48 heights `(2, 14, 23)·g(3, 2, 1)` are distinct (`hZ_inj`, kernel). **`cube_cluster`**: 48 words moved to `a·g(3, 2, 1)` have expectation tending to the product of theirs as `a → ∞`; no `sorry` |
| `YMGap/CubeGap.lean` | on `CubeCluster.lean`: **the gap of the cube-invariant sector gives the terminal**. For a real word (every token its own conjugate) the 48 copies' vector is cube-invariant (`act_confP_perm`, `cubeFixed_confP`). The chessboard, the gap (`CubeGap`, through `sector_bound`) and the clustering of the copies and of their time pairs give `‖e^{−NℓH}z‖² ≤ |⟪Ω, z⟫|² + (κ^{1/24})^N K` (**`real_bound`**). Every word is a sum of real words at the same points: their table is multilinear in the token values, so the vector is additive in each token (`plantW_cons_add`, **`split_real`**, `bound_all`). Door **`jointExistenceWithGap_of_selectedCubeGap`** from `SelectedCubeGap` (open: the gap on the `A₁g` sector of the selected phase). **`selectedCubeGap_of_selectedFullEvenGap`**: it is weaker than `ThreeMirrors.SelectedFullEvenGap`. Compared with the `sorry` in `MixedToSelected.lean`; no `sorry` |
| `YMGap/MixedToSelected.lean` | on `CubeGap.lean` and `LossContraction.lean`: **the `sorry` against the cube-invariant gap**. The `sorry` contracts the mixed chamber off its ground space; through their characters of the compressed slab operators (`atom_sandwich_sub_le`) every future word of the selected chamber decays (`selected_plant_decay`); the planted vectors are dense, so one step contracts everything off the selected ground space (`contracts_off_ground_of_plants`), which is the vacuum's line (their `heat`): **`selectedGap_of_mixedLossContraction`**, the gap of the whole selected phase. **`selectedCubeGapRead_of_wordLossContraction`**: the `sorry` implies the cube-invariant gap on every family with a reader (`SelectedCubeGapRead`); `SelectedCubeGap` implies it too, and it is a door (**`jointExistenceWithGap_of_selectedCubeGapRead`**). The converse is not shown (the cube gap is about the selected phase, the `sorry` about the mixed state); no `sorry` |
| `YMGap/GroundCube.lean` | on `MixedToSelected.lean`: **the vacua of the mixed theory are fixed by the cube**. Every phase gives a word and its image under a spatial signed permutation the same character (`character_act`: their `chosen` and each phase's `RealSpin.mirror`), so the difference `B` of the two slots has `‖BΩ‖² = ∫ |χₓ(B)|² dμ = 0` (their `Out.ground`): a spatial move does not change the ground part of a word's vector (`orth_plant_move`). **`ground_fixed`**: every ground vector of the mixed chamber is fixed by every spatial signed permutation (the cubic symmetry is not broken among the vacua; `VacuumUnique` stays open); no `sorry` |
| `YMGap/CubeSector.lean` | on `GroundCube.lean`: **the gap of the mixed cube-invariant sector passes to the selected phase**. The gap inequality on a sector closed under the transfer contracts it (`contracts_of_gapAboveOn`); slab operators are covariant (`place_rep`), so on a ground vector the 48 moved slab operators are the images of one (`sum_place_ground`), and the selected correlation of the 48 images of a word converges at the sector's rate (`family_decay`, through a character bound on an abstract Hilbert space, `character_sum_bound`); the sums are dense in the selected cube-invariant sector (**`selected_fixed_contract`**, `cubeGap_of_gapAboveOn`). Door **`jointExistenceWithGap_of_mixedCubeGap`** from `MixedCubeGap` (open: the gap inequality on the cube-invariant vectors of the mixed theory); **`mixedCubeGap_of_oneScaleGap`**: weaker than `OneScaleGap`. Its lattice form is `CubeLattice.lean`; line A's bridge from the A₁g part of the slice spectrum is not written; no `sorry` |
| `YMGap/CubeLattice.lean` | on `CubeSector.lean`: **the lattice form of the cube-invariant gap**. A test moved by a spatial signed permutation, in the limit's coordinates (`moveTest`: the function composed with `g⁻¹`, the tokens moved); its vector is the moved vector (`smearedVec_move`, a change of variables by the componentwise isometry, which preserves their volume). The vectors of peaked tests converge to the word's vector (`tendsto_smearedVec_bulb`, with an approximate identity at the peak), so smeared vectors are dense (`mem_closure_smeared`). `LatticeCubeGapAbove`: their lattice gap inequality, word for word, on the 48 images of every family of tests (`orbitTests`); no symmetry of the lattice is used. **`latticeCubeGapAbove_iff`**: on their construction it is the gap inequality on the mixed cube-invariant vectors. Door **`jointExistenceWithGap_of_latticeCubeGap`** from `LatticeCubeGap` (open); **`latticeCubeGap_of_oneScaleGap`**: weaker than `OneScaleGap`. Line A's bridge to it is `CubeBridge.lean`; no `sorry` |
| `YMGap/CubeBridge.lean` | on `CubeLattice.lean` and `SectorBridge.lean`: **line A's bridge on the A₁g sector**. Line A's T7b with the ratio asked only on the states the top row of the weights reaches (`gap_form_ge_reach`); a transfer form labelled by such a set (`CubeRep`, `CubeRep.gap`), for the orbit families (`LatticeCubeRep`). **`latticeCubeGapAbove_of_cubeSliceGap`**: the ratio on the labelled states and the vanishing excited part give `LatticeCubeGapAbove`. Door at one group **`jointExistenceWithGapAt_of_cubeSliceGapAt`** and at all, **`jointExistenceWithGap_of_cubeSliceGap`** (`FamilyCubeSliceGap`, open); line A's inputs and line A's start give it with every state labelled (`cubeSliceGapFamily_of_pairs`, **`cubeSliceGapAt_of_startAt`**), so it asks no more than line A. Open: the transfer form on a spectrum adapted to the cube (`A` the A₁g states; their family is covariant on the lattice, `LatticeFamily.oriented`, but a cube move need not permute their quadrature's tiles: sector kernels as in `SectorSum`); the thermal part is unchanged; no `sorry` |
| `YMGap/ReplicaArea.lean` | **the area statement on two copies of Wilson's law**: `LatticeAreaContraction C f s κ` (for two finite combinations `F`, `G` of smeared words, `Re⟨F;F⟩_s · Re⟨G;G⟩_s − |⟨F;G⟩_s|² ≤ κ (Re⟨F;F⟩₀ · Re⟨G;G⟩₀ − |⟨F;G⟩₀|²) + ε` eventually along the family: the antisymmetrised reflected pair on two independent copies, as products of single-copy pairs; no expectation value); it follows from the one-scale inequality of the limit (`latticeAreaContraction_of_contractsAt`) and gives it back (`contractsAt_of_latticeArea`, with the empty word, whose vector is the vacuum, for `G`); `ConstructedLatticeArea ↔ ConstructedBlockContraction`; **`jointExistenceWithGap_of_latticeArea`**; no `sorry` |
| `YMGap/WilsonPencil.lean` | the thesis's Wilson pencil at any `q`, Mathlib only: companion transfer `T` and metric `M` of `1 − λz + qz²` with `Tᵀ M T = q M`, `det M = (4q − λ²)/4`; positive exactly in the Ramanujan range; at the vacuum's eigenvalue `λ = q + 1` it is `−(q − 1)²/4` (`vacuum_metric`); `metric_nonneg_iff_contract`: positive metric is contraction by `2√q/(q + 1)`; `second_difference_eq`: the gap form is the vacuum's pencil; no `sorry` |
| `YMGap/HeckeStep.lean` | the thesis's identification of the gauge theory with the Hecke operator `T_q` (Ch9 §9.1), stated for the transfer step: `IsHeckeStep V ℓ q` (`(q+1) e^{−ℓH}` has norm at most `2√q` off the vacuum), which is `ContractsAt` with `w = 2√q/(q+1)` (`isHeckeStep_iff_contractsAt`); `isHeckeStep_of_intertwiner` (domination through a linear map; as an existence statement it is equivalent to its conclusion); **`hecke_plaquette_gap`**: at `|β| ≤ heckeCoupling q` (`0.0034` at `q = 3`) the transfer operator of the infinite-volume limit of the plaquette action has norm at most `2√q/(q+1)` in every channel; **`exists_isHeckeStep_iff`**: being a Hecke step at `q` at some time is exactly having a gap, for every `q` (the prime fixes the unit of time); `ConstructedHeckeStep q` (open) and `jointExistenceWithGap_of_heckeStep`, with the gap `log((q+1)/(2√q))/ℓ` (`0.144/ℓ` at `q = 3`); no `sorry` |
| `YMGap/HalfBlock.lean` | the half-step of a block on `ℤ⁴` read as integer quaternions, Mathlib only: multiplication by `α` scales squared lengths by its norm (`normSq_mul`); `ᾱ(αx) = N(α)x`, so the scalar block `q·ℤ⁴` of the submission is two half-steps (`conj_mul_mul`); `8(q+1) = 32, 48, 64` quaternions of norm `3, 5, 7` (`count_three`, `count_five`, `count_seven`), that is `q + 1` half-step sublattices, the degree of `T_q`; no `sorry` |
| `YMGap/HalfBlockKernel.lean` | a half-step block map for gauge fields on `ℤ⁴`, Mathlib only: the coarse link is the transport along a staircase from `αy` by `αe_μ` (`halfBlock`); it commutes with gauge transformations (`halfBlock_gauge`); two half-steps, `α` then its conjugate, give links from `qy` to `q(y + e_μ)` (`two_halfBlocks`), which differ from the straight link of the submission by a closed loop (`two_halfBlocks_loop`); no measure, no noise, no periodic lattice; no `sorry` |
| `YMGap/E8Block.lean` | Mathlib and `HalfBlock.lean` only: **a block step on `E₈`**, by its two multiplications. Octonions: the norm is multiplicative and `ᾱ(αx) = N(α)x` (`Oct.normSq_mul`, **`Oct.conj_mul_mul`**), the half-step of `HalfBlock.lean` in eight dimensions (`ofQ4_mul`). Quaternions over `ℤ[φ]` (icosians): the step by `φ` is a bijection of the lattice, stretches one four-dimensional space by `φ` and shrinks the other by `1/φ` (`par_up`, `perp_up`), keeps the product of the two squared lengths (**`N_up`**, a sum of integer squares, `N_eq_sq`), and the `E₈` form obeys `A(φx) + A(φ⁻¹x) = 3A(x)` and `A(φx)A(φ⁻¹x) − A(x)² = N(x) ≥ 0` (**`three_term`**, **`A_up_mul_A_down`**); no gauge field, no measure; no `sorry` |
| `YMGap/LatticeClasses.lean` | Mathlib and `WalkEntropy.lean` only: **the half-step between lattice classes**. `HalfStepFamily`: classes, a norm `q`, the table of half-steps between classes (a Brandt matrix), masses; Ward (rows sum to `q + 1`) and Eichler (balance). Its walk; the bound of Ramanujan and Deligne as `HalfStepFamily.Ramanujan`. For a reversible walk that contracts by `κ` off the constants, the loss of every observable contracts by `κ` at every step (**`Walk.sqLoss_step_le`**: the shape of `WordLossContraction`), with a Poincaré inequality and a rate for the entropy (`Walk.poincare`, `Walk.dissipation_ge`); for a family `κ = 4q/(q+1)²` and the gap is `(√q − 1)²/(q + 1)`. Families: one class (`ℤ⁴`, `E₈`: the bound is empty); level 11 (two classes; proved: `8/9`, `3/4`); **level 167, the fifteen classes, with the bound proved from exact certificates** for the norm 2 (`level167_two_ramanujan`, **`level167_two_sqLoss`**: `8/9`) and for the norm 3, the strong sector of the thesis (`level167_three_ramanujan`, **`level167_three_sqLoss`**: `3/4`); `HalfStepFamily.ramanujan_of_certificate` turns any such certificate into the bound. Observables of the class only; no lattice, no gauge field; no `sorry` |
| `YMGap/ClassField.lean` | Mathlib and `LatticeClasses.lean` only: **a field over the lattice classes**. `FieldFamily`: for each class a space of fields and, at each depth of blocking, a law; the half-steps as maps of fields; `consistent` (each half-step carries the law to the law of the class it lands on). What carries: the class profile of every bounded observable of the field is carried by the family's walk (**`classMean_step`**), so with the bound its variance over the classes contracts by `4q/(q+1)²` at every half-step (**`classProfile_contracts`**; `level167_classProfile`: `8/9`, `level167_three_classProfile`: `3/4`, no hypothesis on the bound). What does not: an observable on which the half-steps agree loses nothing (**`sqNorm_of_agree`**), so no contraction holds for all observables of the field. No gauge theory is constructed; no `sorry` |
| `RHClose/GammaHalfStep.lean`, `BesselGamma.lean`, `BudgetQuadratic.lean`, `BudgetZeroFree.lean` | rh-lean's half-step chain, copied from `rh-lean/intake/raw/thesis_rh/lean_rh_final/RHClose/` (written at Lean 4.28): the first two adapted to this pin (`*.pin.diff`, 44 and 57 lines), the other two byte-identical. `B(ν)B(ν+½)ν = π`, `|B(ν+½)/B(ν) − 1| ≤ 2/Re ν`, `J(a,ν) = a^{−ν}Γ(ν)(1 − a²E)` with `|E| ≤ 1/(Re ν − 1)`, and `sum_J_ne_zero`. Not in `lakefile.toml` |
| `YMGap/WilsonBessel.lean` | the half-step for the coefficients of the Wilson weight, Mathlib only: `besselI n x = Σ_k (x/2)^{2k+n}/(k!(k+n)!)`; `besselI_succ_le`: `I_{n+1}(x) ≤ x/(2(n+1)) I_n(x)`; `besselI_le`; `besselI_two_le_hecke`: `I_2 ≤ (√3/2) I_1` for `0 ≤ x ≤ 2√3`. One link, large order against the coupling; no `sorry` |
| `YMGap/PlaquetteActivity.lean` | the cluster induction for any plaquette activity (`PlaqActivity`: for each plaquette a measurable function of its four links with values in `[1, bound]`): `PlaqActivity.cluster_bound`, with `bound² − 1` in place of `e^{4|β|} − 1`; no `sorry` |
| `YMGap/PlaquetteWeightClustering.lean` | **exponential clustering in time for any plaquette weight**: for a measurable weight `w` of the plaquette holonomy with `0 < lower ≤ w ≤ upper`, under the law with density `∝ Π_p w`, `‖⟨AB⟩ − ⟨A⟩⟨B⟩‖ ≤ 2‖A‖‖B‖ (63((upper/lower)² − 1))ᵐ (1 + 1/21)^{6|X|}` (`PlaquetteWeight.time_clustering`); the Wilson weight as an instance, giving back the bound of `time_clustering` (`time_clustering_of_activity`); no `sorry` |
| `YMGap/ReferenceLevel.lean` | **the open statement on the reference level of their renormalisation group**: their library has an exact blocking kernel and a history of levels (`YM/RG/Block.lean`, `History.lean`), returned by their final theorem as `C.Makes`; `History.levelLaw N p m` is the law of the level-`m` field, a probability measure, the Wilson law at the top level, and one step down is the image under the kernel; `exists_blocked`: every reference-level expectation is a Wilson expectation of a blocked observable with the same bound; `reference_weak`: the reference coupling is large; `ReferenceGap` (open) and `ReferenceBridge` (not done) with `jointExistenceWithGap_of_reference : ReferenceGap → ReferenceBridge → JointExistenceWithGap` |
| `YMGap/LadderGap.lean` | the (2,3,n) ladder, Mathlib only, off the route: the angle excess `π(1/n − 1/6)` and its sign (sphere `n < 6`, plane `n = 6`, hyperbolic `n > 6`); `ladderGap n A = π(1/6 − 1/n)/(4A)`, zero at 6, increasing, tending to `π/(24A)` as `n → ∞`; the rotation of order `n` on the `(q+1)`-regular tree tends to the gap `(√q − 1)²`, the vacuum is its Wick rotation at `½ log q`, the contraction factor is `1/cosh(½ log q)`; the Casimir `s(1 − s)` under the fold and the Wick rotation; **Hardy's inequality on the half-line and McKean's bound `¼ ∫ f²/y² ≤ ∫ (f_x² + f_y²)` on the upper half-plane** (`hardy_halfline`, `mckean_halfplane`, `ladder_massGap`); the half-plane metric `(dx² + dy²)/(κ y²)` has curvature `−κ`, by Liouville's formula and from the Riemann tensor with OpenAI's `gaussianCurvature` (`gaussianCurvature_hyperbolic`, `halfPlane_pullback`); **Gauss–Bonnet for the (2,3,n) triangle** (`gaussBonnet_triangle`, `triArea_ladder`) and the gap with the triangle's own area (`ladder_gap_of_triangle`) |
| `OAI/Geometry/IsometricImmersion/{Calculus/CoordinateDerivatives,Metric,Metrics/WarpedMetric}.lean`, `OAI.sha256` | three files of OpenAI's mathematics library (openai/math), copied unchanged: coordinate derivatives; Christoffel symbols, Riemann tensor and Gaussian curvature of a two-dimensional metric; the warped metric and its curvature |
| `YMGap/GoldenTree.lean` | the thesis's golden tree kernel: on the `(q+1)`-regular tree `C u^{d}` is the Green's function of `(u⁻¹ + qu) − A`; reflection positivity of the two-point function; the transfer eigenvalue `u`; the φ box (the reflected form as physical minus internal, internal contracted by `√u`); at `q = 3`, `u = φ⁻²`: `β = 6 − √5`, amplitude `1/√5`, gap `2 log φ`, contraction `φ⁻¹`; imports only Mathlib and `MomentOperator.lean`; no `sorry`; not a statement about a gauge theory |
| `Definitions/Def_RH_Golden_Chi5.lean`, `GoldenResidue.lean`, `GoldenResidue.pin.diff` | from the rh-lean repository (latticedefect/rh-lean, Lean 4.33.1): its definition of `χ₅`, copied unchanged (sha256 `a93c0f54…ec5ab`), and `intake/raw/plans_2026-11-08/golden_residue/GoldenResidue.lean` (sha256 there `0e0270d9…e9679`) **adapted to this pin: ten lines**, listed in the `.diff` (three renamed Mathlib identifiers at six lines, `Ideal.mul_le_left`/`mul_le_right` swapped at three, one cast step). 107 theorems, standard axioms: `ℚ(√5)` has discriminant 5, class number 1, regulator `log φ`; `ζ_K = ζ·L(χ₅)` for `Re s > 1`; the residue at 1 and `L(1, χ₅)` are `2 log φ/√5` |
| `YMGap/PrimeTrees.lean` | the three frequencies: the tree at `q` with weight `q^{−s}` is the Green's function of `(q^s + q^{1−s}) − A`; at the photon point `s = 1` the gap is `log q`; the cell `{2, 3, 5}` has kernel `(5/96)/N`, transfer rates `log 2, log 3, log 5`, and these are independent; no `sorry` |
| `YMGap/PlaquetteTree.lean` | the tree kernel and the plaquette action: the kernel inverts the Ihara (Kazakov–Migdal) operator `1 − uA + qu²`; the connected correlations of `wilsonLaw` are bounded by the tree kernel along a ray with weight per step `63(e^{4|β|} − 1)`; **at `|β|` up to the golden coupling the plaquette action clusters at the rate `φ⁻²` and the transfer operator of its infinite-volume limit has norm at most `φ⁻²`**; no `sorry` |
| `YMGap/GoldenArithmetic.lean` | the tie: the gap of the golden tree kernel is twice the regulator, its amplitude `1/√|d|`, and amplitude × gap is the residue of `ζ_{ℚ(√5)}` at 1 and `L(1, χ₅)`; no `sorry` |
| `YMGap/Challenge.lean` | one named open statement, a `sorry` (`wordLossContraction`: for each single word, the loss of its reflected two-point function in the mixed state over one time step contracts by `κ < 1` in the next, at arbitrarily late steps; before that `mixedWordDecay`, `oneScaleGap` and `oneScaleInequality`), and `YangMills.jointExistenceWithGap` proved from it and their theorem by `YMGap/LossContraction.lean`; not in the default target |
| `YMGap/WordDecay.lean` | on their copied library: **the terminal from decay of single words in the mixed state**. `Hierarchy.MixedDiagonalDecay` (`DiagonalDecay` for the mixed state `none`, on the public correlations); a word whose diagonal heat kernel converges exponentially has its part orthogonal to the ground space decaying (`mem_groundDecaying_of_inner`); if every word does, one step contracts everything orthogonal to the ground space (`contracts_off_ground_of_groundDecaying`); **`jointExistenceWithGap_of_mixedWordDecay : MixedWordDecay → JointExistenceWithGap`** and **`mixedWordDecay_of_gap : OneScaleGap → MixedWordDecay`**; no `sorry` |
| `YMGap/LossContraction.lean` | on their copied library: **the open statement as a contraction of the loss**. For a word, `C(t) = S(θW · τ_t W)` and `D_k = Re C(ks) − Re C((k+1)s)`; `Hierarchy.MixedLossContraction`: `D_{m+1} ≤ κ D_m` for arbitrarily large `m`. The loss is logarithmically convex in the step (`loss_sq_le`), so a late contraction is an early one; the ground space drops out of the loss (`loss_offGround`); **`wordLossContraction_iff_mixedWordDecay`**, `jointExistenceWithGap_of_lossContraction`. The entropy form: `Hierarchy.wordCompression` (`log D_k − log D_{k+1}`, in nats) never increases (`wordCompression_succ_le`), and a rate of compression `Δ` is the contraction with `κ = e^{−Δs}` (**`wordCompressionRate_iff_lossContraction`**); no `sorry` |
| `YMGap/WalkEntropy.lean` | Mathlib only: **entropy on a reversible walk**, from the thesis's Turok correspondence. `Walk`: positive weights, a nonnegative kernel with row sums one (Ward) and detailed balance. For a positive density `f`, `R(f) = −Σ π_i log f_i` obeys `dR/dt = −½ Σ c_ij (f_i − f_j)²/(f_i f_j)` along `df/dt = (P − 1)f` (**`sum_rate_eq_dissipation`**, `hasDerivAt_R`); `R(Pf) ≤ R(f)` (`R_step_le`); the quadratic loss is `½ Σ c_ij (u_i − u_j)²` (`loss_eq`); the entropy's rate is at least the loss of `log f` (`loss_log_le_dissipation`); no `sorry` |
| `YMGap/LevelEntropy.lean` | on their copied library: **the loss and the entropy at every level** of the submission's renormalisation group. For a history `A` and each level `k`: the walk of the level, `levelWalk = lift ∘ cond` (one step down and back), fixes the constants and is self-adjoint for the level law (`levelWalk_const`, `integral_mul_levelWalk`); `levelLoss` is the mean conditional variance and the loss of that walk (`levelLoss_eq`, `levelLoss_eq_walk`); the entropy `levelR m f = −⟨log f⟩_m` obeys `levelR k (cond f) + levelLoss k f/(4M²) ≤ levelR (k+1) f` (**`levelR_step`**) and the same through any number of levels (**`levelR_descent`**); no `sorry` |
| `dag/`, `scripts/graph.py`, `scripts/graph_body.lean` | **the graph of this project**, read from the compiled Lean: `dag/ROUTES.md` (every closed statement, its computed status, its route to the terminal, the diagram, which statement gives which, the level statements), `dag/INVENTORY.md`, `dag/graph.jsonl` (one line per theorem), `dag/statements.jsonl`; regenerate with `python3 scripts/graph.py` (one file with `lake env lean`, no build) |
| `YMGap/ComplexTime.lean` | against the public axioms: **the mass gap in complex time**. For a state `ψ`, `F_ψ(τ) = ∫ e^{−τE} dμ_ψ` on `Re τ ≥ 0` is within `μ_ψ(univ) e^{−Δ·Re τ}` of the vacuum weight, uniformly in `Im τ` (`HasMassGap.complexTime`); on the imaginary axis it is the real-time evolution (`W0.complexTime_imaginary`); for a hierarchy with Euclidean vectors the gap is exactly diagonal decay of words in the selected phase (**`hasMassGap_iff_diagonalDecay`**); no `sorry` |
| `YMGap/PhaseGap.lean` | on their copied library: **the gap inequality alone gives the mass gap of the selected phase**. Contraction off the ground space of the mixed theory makes `e^{−tH}` converge to the ground projection at the rate of the gap (`norm_E_sub_orth_le`); the compression of "word, time `t`, word" then differs from the product of the two compressions by a term of that size (`atom_sandwich_sub_le`); a phase is a continuous multiplicative character of the compression algebra, so every phase has diagonal decay (`diagonalDecay_of_off_ground`); **`jointExistenceWithGap_of_gap : OneScaleGap → JointExistenceWithGap`**, with no `VacuumUnique`; no `sorry` |
| `YMGap/LatticeLetter.lean` | on their slice kernel: **the lattice letter, the weight of one unit of flux on one link**. From the one-link kinetic weight `w_β(g) = e^{−β·price g}`: the vacuum weight `linkZ β = ∫ w_β`, in `[e^{−2β}, 1]`; the letter `letter β = ⟨Re tr g/d⟩_β`, in `[−1, 1]` (`letter_mem`) and within `2(e^{2β} − 1)` of its Haar value (`abs_letter_sub_le`); the one-link matrix `∫ w_β ρ` commutes with the representation and has trace `d · linkZ · letter` (`linkMatrix_comm`, `trace_linkMatrix`); under `ScalarCommutant` it is `linkZ · letter · 1` (`linkMatrix_eq`), and every matrix entry of a link is an eigenfunction of the one-link kinetic step with eigenvalue `linkZ · letter` (**`kinetic_entry`**); no `sorry` |
| `YMGap/PlaquetteLetter.lean` | on `LatticeLetter.lean` and their slice kernel: **a spatial plaquette is a letter of weight `letter⁴`**. The kinetic step of a product over links factorises (`kinetic_monomial`); the trace around four different links is an eigenfunction with eigenvalue `linkZ^{#links} · letter⁴` (`kinetic_loop`); the transfer weight with separate spatial and temporal couplings (`weight2`, the submission's at equal couplings, `weight2_same`); on a torus of side at least two the trace of a spatial plaquette is an exact eigenfunction of the kinetic step for every temporal gauge field (**`kinetic_plaquette`**) and with it integrated (**`kin_plaquette`**). Zero spatial coupling only; under `ScalarCommutant`; no `sorry` |
| `YMGap/UnitaryCommutant.lean` | Mathlib and the letter files: **Schur's lemma for `U(d)`**: a matrix commuting with every unitary matrix is a scalar (`scalar_of_commute_unitary`: reflections make it diagonal, transpositions make the diagonal constant); `ScalarCommutant` for any gauge group containing every unitary matrix up to a scalar (`scalarCommutant_of_projectively_full`); `unitaryGauge n`; the letter and the plaquette letter for `U(d)` with no hypothesis (`kinetic_entry_unitary`, **`kin_plaquette_unitary`**); no `sorry` |
| `YMGap/SpecialUnitary.lean` | on `UnitaryCommutant.lean`: **`SU(d)` as a gauge group**: every unitary matrix is a modulus-one scalar times one of determinant one (`exists_scalar_det_one`); `suSubgroup`, closed in `U(d)`; `suGauge n`; only scalars commute with it (**`scalarCommutant_suGauge`**); the letter and the plaquette letter for `SU(d)` with no hypothesis (`kinetic_entry_su`, **`kin_plaquette_su`**). That `suGauge` satisfies the submission's `G.Simple` is not proved; no `sorry` |
| `YMGap/PlaquetteDecay.lean` | on `SpecialUnitary.lean`: **the plaquette over `t` time steps**. The kinetic step on functions of a slice (`kinStep`), linear, constants to `vacuumWeight = linkZ^{#links}` times themselves; after `t` steps the plaquette is `letter^{4t}` times the vacuum's weight times itself, in any volume (**`plaquette_decay`**); at a coupling with `letter⁴ = 1/q`, `q^{−t}` (`plaquette_decay_flip`, conditional; the condition is met in `LetterCoupling.lean`); `plaquette_decay_su` for `SU(d)`. Zero spatial coupling only; no `sorry` |
| `YMGap/LetterCoupling.lean` | on `PlaquetteDecay.lean`: **the coupling of the flip**. The letter is continuous and does not decrease in `β` (`letter_mono`, by two copies of the link), comes as close to `1` as one likes (`exists_letter_ge`), and is `0` at `β = 0` when the group holds a scalar `ω·1 ≠ 1` (`letter_zero_eq_zero`; `SU(d)`, `d ≥ 2`, and `U(d)`); so for every `q > 1` there is `β_q ≥ 0` with `letter⁴ = 1/q` (**`exists_letter_su`**), and `t` kinetic steps multiply every spatial plaquette by exactly `q^{−t}` relative to the vacuum with no hypothesis (**`plaquette_decay_flip_su`**). The loss of the plaquette word contracts by `letter⁴` at every step (**`plaqLoss_succ`**), by `1/q` at `β_q` (`plaqLoss_su`). Zero spatial coupling only; no `sorry` |
| `YMGap/LetterFlip.lean` | on `LetterCoupling.lean`, `HorizonFlip.lean` and `TraceDoubling.lean`: **the letter as a flip, the letter through the potential, the defect of a scale-invariant theory** (carried from the thesis, Chapter 14 §14.4.3 addenda of 2026-11-16). `flipFraction = (1 − letter)/2` lies in `[0, 1]`, the letter is `1 − 2·flipFraction` and is the scale of `flipAt` about the mass (`letter_scales_flipAt`); it is `1/2` for `SU(d)` at zero coupling and does not increase with the coupling; `plaquette_decay_flip_fraction`. **`letter_through_potential`**: for `T = D K D` with `K` between the projection on `e` and that plus `ℓ` times the rest and `D` a symmetric contraction, the form of `T` is at most `ℓ‖f‖²` on `D f ⟂ e` and at least `⟪D e, e⟫²` on `e`: the second eigenvalue is bounded by the letter for every potential and volume, the first only by an extensive quantity; abstract, not applied to `YM.Slice.heat`. `delta_scale_invariant`, `delta_not_small`: if `L (2n) (2w) = L n w` then `Δ = 3L`, so the doubling criterion's input fails where `L > 2⁻¹⁰/3`. `gap_is_extremality`: `(√q − 1)² = 4(M − a)` for the rung of `q`. **On the submission's kernel**: `heat_eq_evenPart_mul_kin` (`YM.Slice.heat = D · kin · D` with `D = e^{−βV/2} ∈ (0, 1]`), **`heat_dressed_plaquette`** (the real kernel sends `e^{βV/2}·tr` of a plaquette to `letter⁴` times the vacuum's weight times `e^{−βV/2}·tr`, equal couplings, any volume), `heat_form_eq_kin_form`, and **`heat_form_le_of_kineticContraction`**: under the named hypothesis `KineticContraction β ℓ` (the kinetic kernel contracts mean-zero functions by `ℓ`; not proved) the real kernel's form on every `f` with `D f` of mean zero is at most `ℓ·Z·‖D f‖²`. `flip_fraction_real_angle`, `letter_imaginary_angle` (the link's real angle, the time step's rapidity). Not a gap; no `sorry` |
| `YMGap/TensorContraction.lean` | Mathlib only: **a contraction on each link is a contraction on the slice**. For commuting operators `K v` and commuting self-adjoint idempotents `E v` (the average over the link `v`), each `K v` a contraction that commutes with every `E w`, fixes the range of `E v` and contracts its kernel by `ℓ`: `⟪h, (∏ K v) h⟫ ≤ ℓ‖h‖² + (1 − ℓ)‖(∏ E v) h‖²` for every list of links (**`form_list_prod_le`**, by induction on the list), hence `≤ ℓ‖h‖²` when the full average of `h` vanishes (`form_le_of_average_eq_zero`), also with a gauge average `A` inserted (**`form_gauge_le`**). The norm version: `‖(∏ K v) h‖² ≤ ℓ²‖h‖² + (1 − ℓ²)‖(∏ E v) h‖²` (**`normSq_list_prod_le`**, `norm_le_of_average_eq_zero`). The tensorisation behind `LetterFlip.KineticContraction`; the operators are in `KineticDoeblin.lean` and `SliceTensor.lean`; no `sorry` |
| `YMGap/KineticDoeblin.lean` | on `LetterCoupling.lean`: **the one-link kinetic step contracts mean-zero functions (Doeblin)**. `linkStep β f x = ∫ linkWeight β (x⁻¹ y) f(y) dy`; its kernel has mass `linkZ` in each variable (`integral_linkWeight_left`, `integral_linkWeight_right`) and the floor `e^{−2β}` (`exp_le_linkWeight`). Schur's test for a continuous nonnegative kernel on the link (`kernel_sq_le`, from a weighted Cauchy–Schwarz `weighted_cs`) gives: the step multiplies constants by `linkZ` (`linkStep_const`), has norm at most `linkZ` on every continuous function (`linkStep_sq_le_all`), is symmetric (`linkStep_symm`), and on continuous functions of mean zero `∫ (linkStep f)² ≤ (linkZ − e^{−2β})² ∫ f²` (**`linkStep_sq_le`**), i.e. a contraction by `ℓ = 1 − e^{−2β}/linkZ ∈ [0, 1)` relative to the vacuum (**`linkStep_contraction`**). These are the one-link hypotheses of `TensorContraction.form_list_prod_le` in integral form; carried to the slice in `SliceTensor.lean` and `KineticSlice.lean`; no `sorry` |
| `YMGap/SliceTensor.lean` | on `KineticDoeblin.lean`, `TensorContraction.lean`: **the product of the one-link steps over a finite family of links contracts mean-zero functions, with the same constant in every volume**. Resampling one link preserves the product measure (`measurePreserving_update`, **`integral_resample`**). `coordStep v β` is the one-link step on the link `v` (at `β = 0` the average over `v`): it preserves continuity, has norm at most `linkZ` (`coordStep_sq_le_all`), contracts functions with zero average over `v` by `linkZ − e^{−2β}` (`coordStep_sq_le`), commutes with the steps on other links (`coordStep_comm`), and the average is symmetric (`integral_average_mul`). `Fn G ι` is the space of continuous functions with the `L²` form; the steps are bounded operators on it (`step`, `avg`, `nstep`) and satisfy the hypotheses of the tensorisation (**`norm_list_nstep_le`**). The product over all links is one integral against the product weight (**`list_step_apply`**, **`prodOp_apply`**), and **`norm_prodOp_le`**: `‖P h‖ ≤ linkZ^{#links} (1 − e^{−2β}/linkZ) ‖h‖` for `β ≥ 0` and `h` of mean zero; no `sorry` |
| `YMGap/KineticSlice.lean` | on `LetterFlip.lean`, `SliceTensor.lean`, `SliceGaussLaw.lean`: **the kinetic contraction, proved**. The kinetic weight is the product of the one-link weights at the gauge-transformed earlier slice (`exp_transition_repaint`), so `∫ kin(X, Y) h(Y) dY = ∫ du (P h)(repaint X u⁻¹)` (**`integral_kinR_mul`**); a gauge transformation preserves the measure, and Cauchy–Schwarz gives **`kineticContraction`**: `LetterFlip.KineticContraction G a β (1 − e^{−2β}/linkZ β)` for every `β ≥ 0` and every volume. Hence **`heat_form_le`**: for continuous `f` whose dressed function `e^{−βV/2} f` has mean zero, `Re ∬ f heat f ≤ linkZ^{#links} (1 − e^{−2β}/linkZ) ∫ (e^{−βV/2} f)²`, with no hypothesis left. This bounds the second eigenvalue of the submission's kernel in units of the kinetic vacuum; the first eigenvalue is not bounded below, so it is not a gap; the constant tends to 1 as `β → ∞`; no `sorry` |
| `YMGap/FirstEigenvalue.lean` | on `KineticSlice.lean`: **the first eigenvalue of the submission's kernel from below, the second from above, in units of the kinetic vacuum**. The kinetic kernel is nonnegative with mass `linkZ^{#links}` in each variable (`integral_kinR`, `integral_integral_kinR_mul`). **`heat_vacuum_ge`** (Jensen, by the tangent line of the exponential at the mean): `linkZ^{#links} · exp(−β ∫ V) ≤ Re ∬ heat` for every `β`; the right side is the form at the constant function. **`heat_second_le`** (min–max, no spectral theory): any two continuous functions have a combination, coefficients not both zero, on which the form is at most `linkZ^{#links} (1 − e^{−2β}/linkZ)` times the square norm. **`heat_gap_window`**, `heat_gap_of_small`: the two are separated when `1 − e^{−2β}/linkZ < exp(−β ∫ V)`, in particular when `< exp(−2β · #plaquettes)`. The window closes as the volume grows at fixed `β`: the first eigenvalue is exponentially smaller than `linkZ^{#links}`, so these units cannot give a volume-uniform gap; no `sorry` |
| `YMGap/EigenRatio.lean` | on `FirstEigenvalue.lean`: **the second eigenvalue against the first, relative to a positive eigenfunction**. For `β ≥ 0` the kinetic kernel lies in `[e^{−2β·#links}, 1]` (`kinR_ge`, `kinR_le_one`), so the kernel `heat` lies between `c · D⊗D` and `D⊗D`, `c = e^{−2β·#links}` (`heatR_le`, `remR_nonneg`). The Schur test on a compact space with a positive test function (`schur_form_le`). **`heat_form_le_of_eigenfunction`**: if `Ω` is a positive continuous function with `transfer Ω = λ Ω`, then on every continuous `f` orthogonal to the half weight `Re ∬ f heat f ≤ (1 − e^{−2β·#links}) λ ∫ f²`; `eigenfunction_rayleigh`: the form at `Ω` is `λ ∫ Ω²`; **`heat_second_le_of_eigenfunction`**: the min–max form. So `λ₁ ≤ (1 − e^{−2β·#links}) λ₀` at every `β ≥ 0` in every finite volume. The eigenfunction is a hypothesis in this file; it is supplied by `PositiveEigenfunction.lean` and `FiniteVolumeGap.lean`; the constant tends to 1 as the volume grows; no `sorry` |
| `YMGap/PositiveEigenfunction.lean` | on `SliceTensor.lean` (two helper lemmas), otherwise Mathlib only: **a positive kernel with a Doeblin floor has a positive continuous eigenfunction** (Jentzsch's theorem in that case, by power iteration; no spectral theory). On a compact space with a probability measure, for a continuous kernel with `c · d(x) d(y) ≤ k(x, y) ≤ d(x) d(y)`, `d > 0` continuous, `0 < c ≤ 1` (`Doeblin`): the iterates `w_{j+1} = T w_j` of `d` satisfy `lo j · w_j ≤ w_{j+1} ≤ hi j · w_j` with `hi j − lo j = (1 − c)^{j+1} ∫ d²` (**`invariant`**, `hi_sub_lo`); the normalised iterates are Cauchy in the supremum norm at a geometric rate (`dist_nw_le`); **`exists_pos_eigenfunction`**: there are a continuous `Ω > 0` and `λ > 0` with `∫ k(x, y) Ω(y) dν(y) = λ Ω(x)`; no `sorry` |
| `YMGap/FiniteVolumeGap.lean` | on `EigenRatio.lean`, `PositiveEigenfunction.lean`: **the spectral gap of the submission's transfer kernel in finite volume, with no hypothesis**. `doeblin_heat`: for `β ≥ 0` the kernel has the Doeblin floor `e^{−2β·#links}`; **`exists_positive_eigenfunction`**: the transfer operator has a positive continuous eigenfunction with a positive eigenvalue; `heat_form_le_top`: that eigenvalue is the top of the form; **`finite_volume_gap`**: for `β ≥ 0` there are `Ω > 0` continuous and `λ > 0` with `transfer Ω = λ Ω`, form `≤ λ ∫ f²` on every continuous `f`, and form `≤ (1 − e^{−2β·#links}) λ ∫ f²` on every continuous `f` orthogonal to the half weight; **`second_eigenvalue_le`**: the min–max form. Not uniform in the volume: the constant tends to 1 as the number of links grows (the infinite-volume gap at strong coupling is `SpectralGap.lean`, a different statement); no `sorry` |
| `YMGap/RepLetter.lean` | on `PlaquetteLetter.lean`, `KineticDoeblin.lean`: **the numerators: the letter of every irreducible representation**. For a finite-dimensional unitary representation `R` given by continuous matrix entries (`Rep`): `repMatrix R β = ∫ w_β(g) R(g) dg` commutes with `R` (`repMatrix_comm`); `numC R β = tr(repMatrix)/d` is the weighted normalised character, and it is real (`numC_conj`); for irreducible `R` (only scalars commute) **`kinetic_rep_entry`**: every matrix entry is an eigenfunction of the one-link kinetic step with eigenvalue `numC R β`, so relative to the vacuum the eigenvalue is `numC / linkZ`; the defining representation gives `linkZ · letter` (`numC_defining`); **`kinetic_rep_monomial`**: on a family of links the numerators multiply; `numC_zero_of_nontrivial`; **`abs_num_le_doeblin`**: for `β ≥ 0` every nontrivial irreducible numerator has `\|num R β\| ≤ linkZ − e^{−2β}`, so the Doeblin constant bounds every letter. Not here: completeness (Peter–Weyl), the representations themselves beyond the defining one, and anything about the potential; no `sorry` |
| `YMGap/ClassSplit.lean` | on `ClassField.lean`: **the class part and the fluctuation within a class**. For an observable of a field over the classes, `totalVar = within + between` (`totalVar_eq`: the variance in each class, weighted by the masses, plus the variance over the classes of the class profile); in one half-step the class part contracts by `4q/(q+1)²` with the bound (`between_step_le`) and the fluctuation does not grow, with no hypothesis (**`within_step_le`**); **`totalVar_step_le`**; `level167_totalVar_step_le` (`8/9`), `level167_three_totalVar_step_le` (`3/4`); an observable on which the half-steps agree keeps its fluctuation exactly (**`within_of_agree`**). The bound reaches the class part and nothing else; no gauge field; no `sorry` |
| `YMGap/HalfStep.lean` | Mathlib and `HalfBlockKernel.lean` only: **the half-step onto any sublattice, on the torus, and what it forgets**. The transport reads only the links of its path (`transport_congr`); the half-step onto the sublattice spanned by any four vectors `M μ` (`halfStep`, **`halfStep_gauge`**, `two_halfSteps`), of which the quaternion half-step is a case (`halfBlock_eq_halfStep`); the half-step of a field periodic under `Λ` is periodic under `{y : lin M y ∈ Λ}` (**`halfStep_periodic`**); for `N(α) = q` and fine period `qk ℤ⁴` the coarse period is `k ᾱ ℤ⁴` (**`coarsePeriod_mul`**), not cubic for `α = 1 + i + j` (`coarsePeriod_not_cubic`); for `α₃ = 1 + i + j` the fine link from `e₀` to `2e₀` is on the submission's straight coarse link `0 → 3e₀` and on no staircase (`halfBlock_α₃_indicator`), so no function of one half-step's field, or of two (`α₃` then `ᾱ₃`, landing on `3ℤ⁴`), gives the straight link (**`straight_not_determined`**, **`straight_not_determined_two`**); no measure; no `sorry` |
| `YMGap/HalfStepNoise.lean` | Mathlib and `HalfStep.lean` only: **the noise kernel around the half-step**, built as the submission's `StepData.noise`: `noise μ w Q V = ∏_b Z⁻¹ w(V_b Q_b⁻¹)` on a finite set of coarse links, a probability density against the Haar product for every prediction (**`integral_noise`**, right invariance) and unchanged by the same transformation of prediction and field for a class function `w` (`noise_conj`); the transport is measurable in the fine field (`measurable_transport`); the half-step kernel `halfStepDensity` (noise around the half-step's prediction) is a probability density for every fine field (**`halfStepDensity_total`**), jointly measurable, and gauge covariant (**`halfStepDensity_gauge`**); no frames; no `sorry` |
| `YMGap/HalfStepHaar.lean` | on `HalfStepNoise.lean` and `ClassField.lean`: **the half-step carries Haar measure to Haar measure**. The private-link criterion on finitely many links (**`map_eq_pi_of_private`**: if each coarse link is `A_c · W_{p c}^{±1} · B_c` with distinct private fine links not read by any `A`, `B`, the image of the product of an invariant probability measure is the product); with `PrivateLinks M` the half-step carries the infinite Haar product over the links of `ℤ⁴` to itself (**`map_halfStepF`**); decidable certificates for the four half-step sublattices of norm 3 (`cert3`, by `decide`) and **`map_halfStep_three`**; the member of `FieldFamily` with a gauge field, law the Haar product at every depth, consistency proved (**`haarField`**, `haarField_gauge` for the submission's groups). Zero coupling, one class (the bound is empty); no `sorry` |
| `YMGap/ClassHolonomy.lean` | on `ClassField.lean` and `RepLetter.lean`: **a gauge field on the lattice classes: Gauss's law gives the holonomy model, and the holonomy contracts** (from hexagon:2611.00175 §2). For a gauge field on a finite graph with a weight on each temporal plaquette and no spatial plaquette, the integral over the links at fixed holonomies is a product over the links (**`graph_partition_fixed`**, **`graph_partition`**); the link weight `edgeKernel β g h = ∫ w_β(U h U⁻¹ g⁻¹) dU` is symmetric, a class function of each holonomy, between `e^{−2β}` and `1`, of mass `linkZ β` at every holonomy (**`integral_edgeKernel`**), and on invariant functions it is the one-link kinetic step (**`integral_edgeKernel_mul`**); the character of an irreducible representation is an eigenfunction of that step (`linkStep_character`); the half-step with a holonomy (`holonomyStep`) carries `u_j · χ_R` to `letter_R · (P u)_i · χ_R` (**`holonomyStep_character`**), is the normalised link weight averaged over the half-steps (`holonomyStep_eq_edge`), and with the bound of Ramanujan and Deligne contracts the part between the classes by `4q/(q+1)²` and the part within by `(1 − e^{−2β}/linkZ β)²` (**`holonomyStep_sq_le`**, `holonomyStep_contracts`, `rate_lt_one`); at level 167 with no hypothesis (`level167_two_holonomy`, `level167_three_holonomy`); the half-step is symmetric (`pair_holonomyStep`) and keeps the constants, so the loss of every observable contracts at every half-step, the inequality of `WordLossContraction` for this theory (**`holonomyStep_loss_le`**, `level167_two_holonomy_loss`, `level167_three_holonomy_loss`). No spatial plaquette; time period one; one group element per class; no map from the words of the mixed theory |
| `YMGap/WordHolonomy.lean` | on `KineticSlice.lean` and `ClassHolonomy.lean`: **a word is carried by its holonomy**. For a word `γ` (oriented links, each used once) on a family of links and any continuous `φ` on the group: the kinetic step on a link of the word acts on `φ ∘ hol γ` as `(K φ) ∘ hol γ`, on any other link as `linkZ` (**`coordStep_hol_mem`**, `coordStep_hol_not_mem`); so the kinetic step of the slice is `P (φ ∘ hol γ) = linkZ^{#links − |γ|} (K^{|γ|} φ) ∘ hol γ` (**`prodStep_word`**); the holonomy of a non-empty word is Haar distributed (**`integral_word`**); a word of mean zero contracts by `((1 − e^{−2β}/linkZ)²)^{|γ|}` per normalised step in every volume (**`word_sq_le`**); on the submission's kinetic kernel, every conjugation-invariant function of a plaquette's holonomy goes to four steps of the one-link walk (**`kinR_plaquette_word`**; `kin_plaquette` is the case of the trace). No spatial coupling; the half-step between the classes is `WordHalfStep.lean` |
| `YMGap/WordHalfStep.lean` | on `WordHolonomy.lean` and `HalfStepHaar.lean`: **a word across the half-step between the classes**. A half-step reads a coarse link as a path of fine links; `fineWord paths γ` replaces every link of a coarse word by its path, `block paths X` is the coarse field. **`hol_block`**: `hol γ (block paths X) = hol (fineWord paths γ) X`; on `ℤ⁴` the half-step of `HalfStepHaar.lean` is of this kind with the staircases (**`transport_eq_hol`**, **`hol_halfStepF`**). The kinetic step of the finer slice on a coarse word is the one-link step once for each link of the fine word (**`prodStep_block_word`**, `block_word_sq_le`). `WordFamily F L`: finite lattices of links over the classes with half-steps by paths; `fieldStep` (half-step average, then kinetic step) on words: the explicit form (**`fieldStep_word`**), the class means move by the walk (**`integral_fieldStep_word`**), and with Ramanujan the part between classes contracts by `4q/(q+1)²`, the part within by `((1 − e^{−2β}/linkZ)²)^n` (**`fieldStep_word_sq_le`**; `level167_two_word`, `level167_three_word` with no hypothesis); with one link per class it is `ClassHolonomy.holonomyStep` (**`oneLink_fieldStep`**). For the staircase half-step by `1 + i + j`: four planes give plaquettes of twelve different fine links (**`plaquette_α₃`**), the planes `(1, 2)` and `(2, 3)` use one link twice (`plaquette_α₃_12`, `plaquette_α₃_23`). No spatial coupling; no member with lattices beyond one link per class; no loss form |
| `YMGap/SpatialFirstOrder.lean` | on `WordHolonomy.lean` and `SliceTensor.lean`: **the spatial coupling to first order**. The kinetic step of the slice factorises over functions of different links, `P (f g) · linkZ^{#links} = P f · P g` (**`prodStep_mul`**; two words with no common link, **`prodStep_two_words`**). `kinStep = P / linkZ^{#links}` is a mean and `kinCov` its covariance; for a potential `V = Σ_p v_p` and a function `w`, `kinCov V w` is the sum over the `p` whose links meet those `w` reads (**`kinCov_potential`**), of size at most their number times `2 sup|v| sup|w|` in every volume (**`abs_kinCov_potential_le`**). `tilt β s V h X`: the mean of `h` on the next slice in the kinetic law tilted by `e^{−s V/2}`; its derivative at `s = 0` is `−½ kinCov V h` (**`hasDerivAt_tilt`**), so to first order only the plaquettes that share a link with a word act on it (**`hasDerivAt_tilt_potential`**, `hasDerivAt_tilt_words`). On a slice of the submission: their potential is a sum of plaquette words (`potential_eq`); `weight2` divided by its mass is `tilt` at the repainted slice, for each temporal gauge field (**`weight2_ratio`**); the derivative for their potential (**`hasDerivAt_tilt_slice`**); under their `kinR`, two plaquettes with no common link are independent (**`kinR_two_plaquettes`**). First order only: nothing at a fixed `s > 0`, no cluster expansion, no gap |
| `YMGap/SpatialCluster.lean` | on `SpatialFirstOrder.lean`: **the coupling through the half-step at first order, and at all orders through the cluster of a word**. At zero temporal coupling the kinetic law is the Haar product; there a word that uses every link once is uncorrelated with every function that does not read one of its links (**`integral_word_mul`**, **`kinCov_zero_word`**), so to first order a function is moved only by the plaquettes all of whose links it reads (**`hasDerivAt_tilt_haar`**), the half-stepped field only by the fine plaquettes on its paths (**`hasDerivAt_tilt_haar_block`**), a coarse word only by the fine plaquettes inside its fine word, and not at all if there are none (**`hasDerivAt_tilt_haar_block_word_zero`**); for the half-step by `1 + i + j` the fine loop of the coarse plaquette at the origin contains no fine plaquette, in all six planes (**`no_inner_plaquette_α₃`**). All orders: a part of the potential on links that neither the word nor the rest of the potential reads drops out at every coupling (**`tilt_add_far`**); with a coupling `t_p` on every plaquette the mean of a word depends only on the couplings of a closed set of plaquettes around it (**`tilt_cluster_couplings`**, `tilt_cluster_congr`): connected clusters, without cumulants. In the Haar law, at every coupling, a plaquette with a link that nothing else reads drops out (**`tilt_haar_free_link`**, `tilt_haar_drop`): only sets of plaquettes with every link read twice move a word. No expansion written, no bound on its coefficients, no radius of convergence; the order at which a coarse plaquette first moves is not found |
| `YMGap/SpatialClosedSet.lean` | on `SpatialCluster.lean`: **the smallest closed set of fine plaquettes on the coarse loop: seven**. `ClosedOn`: a set of plaquettes is closed on a word when every link of the word lies on one of them and every link of each lies on the word or on another of them. In the Haar law a set with no closed subset integrates to zero against the centred word (`integral_prod_mul_sub`), so couplings that contain no closed set leave the mean of the word at its Haar mean (`tilt_haar_of_no_closed`, `tilt_haar_of_card_lt`), and with one coupling `s` the word moves at the order of the smallest closed set or later (`abs_tilt_haar_sub_le`). On `ℤ⁴`, for the fine loop of the coarse plaquette of `1 + i + j` at the origin, in each of the six planes: every closed set has at least seven plaquettes, and there is one of seven (`seven_le_card`, `exists_closed_seven`; the lower bound is a search run by the kernel, `noClosed_sound`). On every finite region: `tilt_coarseLoop_of_card_lt`, `abs_tilt_coarseLoop_sub_le` (the mean of the coarse plaquette is within `K\|s\|⁷` of its Haar mean). Not here: that the seventh order is not zero (since: `SevenNonzero`); a constant uniform in the volume (since: `SevenUniform`); a coarse law and its coupling; nonzero temporal coupling. |
| `YMGap/FirstFlip.lean` | on `SpatialCluster.lean`: **the first flip with the plaquettes on**. In the tilted kinetic law the density of one link, the others held, is at any value at least `e^{−2β − sΩ/2}` times its value anywhere else (`density_floor`); a function whose mean over the link vanishes has mean at most `(1 − e^{−2β − sΩ/2}) sup|h|` from every slice (`abs_tilt_le_of_link_mean_zero`), a word that uses the link once among them (`abs_tilt_word_le`); on their slice, every volume: `abs_weight2_word_le_uniform`. A first-step bound; no door |
| `YMGap/CoarseLoopPairs.lean` | on `SpatialClosedSet.lean`: **the 144 pairs of links of the coarse loop, and the seven that are plaquettes**. The staircase loop of the coarse plaquette of `1 + i + j` has twelve steps (`steps_length`), 144 ordered pairs. Of the nine pairs (step of the first side, step of the second side) two are along a common axis (`parallel_card`); the other seven span plaquettes (`pairFace`, `blocked_card`), which are different, closed on the coarse loop and a smallest closed set, one to one with the seven pairs (`surface_spec`, `closedOn_surface`, `surface_smallest`, `mem_surface_iff`, `pairFace_injOn`); the other `144 − 7 = 137` pairs are not plaquettes (`not_blocked_card`). Over all pairs `i < j` of the steps `Σ s_i ∧ s_j = 2 (a ∧ b)` (`pairs_area`); the six components add to seven and none is zero (`area_seven`, `area_all_planes`); the surface has a plaquette in each of the six coordinate planes (`surface_all_planes`). Not here: that these are the blocked modes of the thesis's `144 − 7 = 137` (Tom's reading). |
| `YMGap/HalfStepPairs.lean` | on `CoarseLoopPairs.lean`: **the pair count for other half-steps**. `reduce` cancels a step followed by the same link backwards and trims a word that leaves and returns by the same link; a function invariant under conjugation does not see it (`hol_reduce_class`, `hol_loopOf`); for `1 + i + j` the reduced loop is `coarseLoop` (`loopOf_three`). `Counted`, `SearchedTo`, `smallest_of`: the plaquettes of the non-parallel pairs (step of one side, step of the next) are a smallest closed set. `1 + i` (norm 2): 8 steps, 64 pairs, 2 or 4 by plane (`counted_two`, `smallest_two`). `2 + i` (norm 5): 12 steps, 144 pairs, 5 or 9 by plane (`counted_five`, `smallest_five`). `1 + i + j` (norm 3): 7 in each plane, all six projections (`counted_three`, `smallest_three`). Not here: every quaternion of each norm, and norms 4, 6, 7 (script); a general theorem. |
| `YMGap/ProjectedAreas.lean` | on `HalfStepPairs.lean` and `E8Block.lean`: **where the projected areas of a coarse plaquette sit**. On `ℤ⁴` (three pairs of complementary coordinate planes, `dual`): for `1 + i + j` the area is `1` on every plane and `2` on the coarse plaquette's plane or its complement, `7 = 2 · 3 + 1` (`seven_is_six_and_one`, `seven_by_pairs`); for `1 + i + j + k` it is `2` on four planes, two of the three pairs, and `0` on the third, eight (`root_two_pairs`, `root_area`). On `ℤ⁸` with the octonion product: for the 224 roots of `E₈` with four entries `±1` and the 28 coarse planes, eight (four planes of area two, the two sides on the same four axes), fourteen (one of area two, twelve of area one) or sixteen (`root_kinds`, `kinds_occur`, `roots_norm`). Not here: the lattices `D₈`, `E₈` with their own links; closed sets on `ℤ⁸`; which planes are gauge fields and which is time (Tom's reading). |
| `YMGap/E8Names.lean` | on `PlaquetteCell.lean`, `ProjectedAreas.lean` and `NormTwo.lean`, data by `scratch_e8_appendix/gen_lean.py`: **the names of `E₈`, Moxness's appendix B** (256 rows: word, quantum bits, doubled vector, root, height, 41 named structures, octonions). `rows`, `norm_cases`, `root_count`, `ortho8_iff`, `vecs_nodup`, `bits_all`, `root_shapes`, `half_bits`, `name_counts`; **`hamming_code`**, **`hamming_half`**, `idempot_code`, **`support_code`**, **`support_relabel`** (`ProjectedAreas.supports` is the appendix's Hamming code with axes 3, 4 exchanged); **`paperFano_eq`** (the paper's octonion is `PlaquetteCell`'s Fano plane), `fanoTable_fano`, `fanoTable_eleven`, **`fanoTable_seven`**; `thesisFano_eq`, `thesisCode_weights`, `thesisKernel`, **`hamming_puncture`**, **`hamming_extend`** (the appendix's code is the thesis's Hamming code of Ch 8 §8.5.3b with a parity digit, no relabelling), **`codeLabellings_length`** (168 orderings carry the one to the other); **`slots_nodup`** (480 octonions, one to each root and flip bit); **`pascal_row_nine`**, **`nine_bits`**; `cell24_split`, `H4_split`, `H4_partition`; `D8_norm_two`, **`D8_split`**, `D8_count_eq_normTwo`, `D4_iff`, `cube6_half`; **`root_eq_combo`**, `height_eq`. No door |
| `YMGap/E8Paths.lean` | on `E8Names.lean`: **the paths of `E₈`, Moxness's appendix A**: every positive root a word in the eight simple roots. `cartan_eq_srm`, `posRoots_norm`, `simple_mem`, **`path_word`**, **`path_length`**, **`path_steps`** (every prefix a root), **`height_counts`**, **`exponents`** (`29, 23, 19, 17, 13, 11, 7, 1`), **`highest`**, `rows_on_paths`, `rows_positive`, `hamming_heights`. No door |
| `YMGap/H4Fold.lean` | on `E8Block.lean`, `E8Names.lean` and `HalfStepLetters.lean`: **the fold of `E₈` onto `H₄` (the paper's eq. (1))**. `fold_symm`, **`fold_mul_foldInv`** (invertible, against the paper's remark), **`fold_eigen`**, `top_bottom`, `top_twin`; `foldIco`, **`fold_top`**, `twin_coord`, **`par_foldIco`**, `perp_foldIco`; **`unfold_fold`**, `foldIco_injective`, `golden_int_eq`, **`fold_top_injective`** (four golden coordinates determine the vector of `ℤ⁸`); **`images_nodup`**, `shells`, `shell_counts`, **`small_eq_down_big`** (the small shell is `Ico.down` of the big one), **`shell_ratio`**, `par_big`, `par_small`; `big_halves`, **`cell24H4_hurwitz`** (the Hurwitz units), **`H4_shells`**; `icoTr`, **`ico_design`** (letters zero up to spin `11/2`), **`ico_spin_six`**, `ico_after`, **`tetra_vs_ico`**; **`esR_eq_fold`**, **`esRbar_eq_twin`** (the thesis's Elser–Sloane `R` is `φ` times eq. (1) after a signed permutation of `E₈`, `R̄` is `ψ` times the twin), `esR_mulVec`, `esR_sq`, `esPerm_roots`; `quarter`, `quarter_quarter`, `quarter_roots`, `U3_orth`, **`twin_quarter`**, `quarter_AB`, **`quarter_par`**, **`quarter_shells`** (a quarter turn of `E₈` carries the fold to its Galois partner and exchanges the two shells). No door |
| `YMGap/IcosianOperators.lean` | on `H4Fold.lean`: **the icosian half-steps on `SU(2)` as operators**. Computation (by `decide +kernel`, in chunks); Theorem (the representation is multiplicative, the units are a group, the half-step sums from the cosets). `rep_mul`, `units_mul`, `unitSum_zero`, `unitSum_twelve`, `P_sq`, `P_hecke_two`, `P_hecke_sqrt5`, `P_hecke_eleven`, `halfSteps_nodup`, `halfSteps_sum_zero`, `halfSteps_sum_twelve`, `ramanujan_eleven`. Not on a route |
| `YMGap/IcosianBaseChange.lean` | on `Level167Curves.lean` and `E8Block.lean`: **the level quaternions as icosian quaternions, at every prime level**. Theorem (the second rung of any Ramanujan family; the loops of every level over three CM curves, from `Φ₂(X, X)`; the every-level door, proved); statements at every level (`WeilEveryLevel`, the closed traces in Dirichlet coins, the shadow); the guide levels 23 and 167, proved. `rung_two`, `eigen_rung_two`, `phiTwo_diag`, `loop_cm`, `icoTrace_closed`, `icosian_rung_of_weil`, `jointExistenceWithGap_of_classTimeEveryLevel`, `icosian_rung_level167`, `shadow167`, `bc23_poly`. Door, open inputs `WeilEveryLevel` and a class model |
| `YMGap/IcosianEveryLevel.lean` | on `IcosianBaseChange.lean`, **not imported by the root**: the open inputs at every prime level as `sorry` (`weil_every_level`, `mass_every_level`, `trace_two_every_level`, `ico_trace_every_level`, `shadow_every_level`) and their consequences (`icoTrace_every_level`, `icosian_rung_every_level`, `jointExistenceWithGap_of_classTime_every_level`) |
| `YMGap/IcosianTower.lean` | on `IcosianBaseChange.lean`: **the Iwasawa tower of the icosians, the cyclotomic `ℤ₅`-tower over `ℚ(√5)`, every layer**. Theorem (definite over every layer; 2 a primitive root mod `5^{n+1}`, inert up the tower; the one-layer step `dk_comp`; Ramanujan at every layer of every level); `IwasawaZero` stated. `icosian_definite`, `two_order`, `two_inert`, `dk_comp`, `towerRung_succ`, `towerRung_sq_le`, `tower_of_weil`, `iwasawa_invariants_zero`; every prime `ℓ ≠ 5`: `card_galLayer`, `resDeg_dvd`, `resDeg_dvd_succ`, `towerRungAt_succ`, `towerRungAt_sq_le`, `tower_of_family_at`; the class door at every layer: `rate_eq_floor`, `exists_layer_rate_eq_floor`, `jointExistenceWithGap_of_classTimeTower`. Door, open input `ClassTimeInputTower` |
| `YMGap/IcosianLadder.lean` | on `IcosianTower.lean`, `BraidTime.lean`: **the icosian ladder: the rungs of the tower on the braid ladder of the time steps**. Theorem (the braid ladder is the rung sequence of `λ = 3`, `q = 1`; one layer up the tower is the ×5 step; a pair at the period `kN` is rung `k`; the ticks of their kernel compose, every period `2ᵃ`); Refutation (the tick of period 5 below the edge); `PeriodTick`, `FinitePeriodTick`, `SORungTowerAt` stated. `braid_eq_dk`, `braid_mul`, `braid_five_pow`, `braid_layer_succ`, `braid_cosh`, `dk_one_mono`, `pair_rung_pow`, `periodTick_mul`, `periodTick_two_pow`, `periodTick_of_finite`, `not_tick_five_below_edge`, `soBraidRungAt_of_tower`, `jointExistenceWithGapAt₂_of_dyadic`, `jointExistenceWithGapAt₂_of_quinary`. Door at `SO(3) × ℤ/2`, open inputs `FinitePeriodTick 5` and the start `SORungTowerAt` |
| `YMGap/GolayCode.lean` | Mathlib only; copied from rh-lean (the sphere-packing project's dimension-24 layer, `GolayConcrete.lean` and what it uses), changes in `GolayCode.pin.diff`: **the extended binary Golay code `[24, 12, 8]`**. The systematic encoder `m ↦ (m \| m X)` from 12 letters to 24, `X` the `12 × 12` matrix of the Paley biplane on `ℤ/11`; `squareSet_eq_squares` (added: its blocks are the translates of the nonzero squares mod 11); **`isExtendedBinaryGolayCode_extendedBinaryGolayConcrete`** (linear, `2¹²` words, minimum distance `8` by the kernel). Not on a route |
| `YMGap/GolayQR.lean` | on `GolayCode.lean`: **the Golay code is the extended quadratic-residue code mod 23**. `qrSet_eq_squares`, `qrCode` (the span of the 23 cyclic shifts of the indicator of the nonzero squares mod 23), `extendL` (parity), `sigma` (a relabelling of the 24 coordinates, `sigma_bijective`); `shift_mem`, `basis_eq` (by the kernel); **`extQRCode_eq_golay`**, **`golay_eq_extendedQR`**, `isExtendedBinaryGolayCode_extQR`. Not on a route |
| `YMGap/GolayOctads.lean` | on `GolayCode.lean`: **the 759 octads**. `msgOfNat`, `countFrom` (counting by recursion on `ℕ`), `chunk0` … `chunk15` (`decide +kernel`, 256 messages each), `countFrom_step`, **`count_total`**; `msgEquiv`, `msgOfNat_val`, `weight8_messages`; **`weight8Words_card`** (759 words of weight 8), `support_injective`, **`octads_card`** (759 supports). Not on a route |
| `YMGap/TimeDefectRoute.lean` | on `OpeningTraceWilson.lean`, `HolonomyTrace.lean` and `PhaseGap.lean`: **the time transfer spectra on the route to the terminal**. T7 stated as `SliceTransferBridge` (a gap `Δ` of the slice spectra along the family, `FamilySliceGap`, gives `LatticeGapAbove`); the time-defect inputs of row A4′ along the family at a box of fixed physical size (`FamilyTimeDefect`) and a confined holonomy integral (`FamilyDominated`) each give that gap (`familySliceGapInput_of_timeDefect` from `wilson_gap`, `familySliceGapInput_of_dominated` from `ratio_le_max_letter`); doors `jointExistenceWithGap_of_sliceGap`, `_of_timeDefect`, `_of_dominated`; `beta_nonneg`; T7 split in three, T7b proved (`gap_form_ge`), T7 from T7c (`sliceTransferBridge_of_thermalVanishes`), doors `_of_*_thermal`, `_of_timeDefect_byDefect` |
| `YMGap/TransferTrace.lean` | on `TimeDefectRoute.lean`: **T7a, first half: a transfer form from quadrature matrices**. `trace_pair` (`tr(A* Hᵘ A Hᵛ) = Σ |B_{nm}|² λ_nᵘ λ_mᵛ` for Hermitian `H`, `B = U* A U`), `trace_pow`, `specOf` (the spectrum of a positive semidefinite matrix of positive trace), `QuadPairs`, `QuadPairs.toPairRep`; `QuadratureForm` (T7a-ii, open), `transferForm_of_quadrature`; `QuadThermal`, `thermalVanishes_of_quadThermal`; door `jointExistenceWithGap_of_timeDefect_quad` |
| `YMGap/BrickPairs.lean` | on `TransferTrace.lean`: **T7a, second half: the reflected pair of a slab observable is a trace of the kernel**. `pair_trace_tendsto` (`tr(A* Hᵘ A Hᵛ)` of the quadrature matrices converges to the cyclic integral of `P*, Tᵘ, P, Tᵛ`), `pair_closed` (for their `Brick` on a torus of period `2·width + u + v`, that integral is the partition function times the expectation of `(θD)(b) · D(b + width + u)`), `brickQuad` (quadrature pairs at the separations `0, k, 2k`; so every slab observable has a transfer form with `w ≥ 0`). `SlabPairs` (the family's smeared insertions are one slab observable) is proved in `SlabPairs.lean`. Open: `SlabThermal`. Door `jointExistenceWithGap_of_timeDefect_slab` |
| `YMGap/SlabPairs.lean` | on `BrickPairs.lean`: **T7a proved: the family's smeared insertions are one slab observable**. `flipValue_oneSided` (the reflection of a slab on one side of a cut), `pairRe_eq_form` (the reflected pair of a combination is one cut form, their `Banks.at_cut`), `stem_shift` (a shift of the test by whole units of time is a translation of the field, the seam included), `seen_window` (an insertion reads only the first `half − 2k` time steps), `slabPairs : BrickPairs.SlabPairs`; **`YangMills.transferForm : TransferForm`**, `YangMills.quadratureForm`. Open on this line: T7c (the excited-state part) and the gap of the spectra |
| `YMGap/ChessThermal.lean` | on `SlabPairs.lean`: **the excited-state part of a pair is at most the chessboard expectation times the time defect**. `thermalPart_sq_le` (Cauchy–Schwarz), `gram_diag_sq_le`, `QuadPairs.thermal_sq_le` (`Θ² ≤ (re tr((A*A)²)/z)·(Z(2P)/z)·(p e^p)`), `ChessPairs.thermal_le` (quarter slab: `Ch · D e^D < ε²` gives `Θ ≤ ε`), `chess_closed`, `brickChess` (the four-fold trace of a quarter slab is its chessboard column) |
| `YMGap/ChessRoute.lean` | on `ChessThermal.lean`: **T7c reduced**. `quarterSlab` (the family's combination is a quarter slab with its pairs), `chess` and `chessOf_eq_chess` (its chessboard expectation is the pair density times its translate by half the period), `FamilyChessDefect` (open), `sliceTransferBridge_of_chessDefect`, the split `FamilyChessBound` + `FamilyPeriodDefect` (`familyChessDefect_of_bound`), doors `jointExistenceWithGap_of_timeDefect_chess`, `…_chessBound` |
| `YMGap/CubicChess.lean` | on `ChessRoute.lean` and `CubicRoute.lean`: **one door from the cubic start and the chessboard bound**. `familyPeriodDefect_of_cubicStart`, `sliceTransferBridge_of_cubicStart_chessBound`, `jointExistenceWithGap_of_cubicStart_chessBound`; `quarter_le_of_dyadic`, `cubicStart_bounds_odd_quarter`: the dyadic cubic start cannot hold on their lattices (sides four times odd numbers), so these doors are empty there |
| `YMGap/BlockPeriod.lean` | on `ChessRoute.lean` and `BlockRoute.lean`: **the time defect at the torus's own period from the block route**. `defect_le_of_ratio` (`D(N') ≤ 2 r^{N'−N} D(N) e^{D(N)}`), `periodDefect_le_of_block`, `periodDefect_le_exp` (`≤ e^{−Δ·period}`), `FamilyBlockStart`, `familyPeriodDefect_of_blockStart`; `periodZ_own_eq_level` (their `History.partition_eq`: the partition function at the torus's own period is the integral of their level-`m` density); door **`jointExistenceWithGap_of_blockStart_chessBound`** |
| `YMGap/PointBound.lean` | on `ChessRoute.lean` and their `YM/Extraction/Held.lean`: **their chessboard bound on point functions, along the family and wherever the points are**. `expanding_of_cells`, `imageBudget_of_cells` (their budgets from the cell hypothesis alone), `pointBound`, `pointBound_of_final` (from a `Final`: every lattice point function at points separated by `r` modulo the period is bounded by one constant at all large lattices). The estimate `FamilyChessBound` needs; the expansion of `chess` into point functions is not written |
| `YMGap/ChessBound.lean` | on `PointBound.lean` and `BlockPeriod.lean`: **the chessboard expectation is bounded along the family: `FamilyChessBound` proved**. `moment_prod_sum_le` (an expectation of a product of sums), `weight_sum_le` (the Riemann sums of a test are bounded), `fac_eq`, `density_eq_prod` (the four copies as weighted sums of products of insertions), `moment_ins_eq` (a product of four terms is one lattice point function), `time_sep`, `slot_sep`, `sep_uT` (its points are separated modulo the period), `chess_bounded`; **`YangMills.familyChessBound`**; doors **`jointExistenceWithGap_of_blockStart`** (the block start alone), `sliceTransferBridge_of_blockStart`, `jointExistenceWithGap_of_sliceGap_periodDefect` |
| `YMGap/HodgeIndex.lean` | on `ChessBound.lean`: **the Hodge index of the transfer form is the gap of the spectra**. `shiftForm` (the form of `T − κ`), `HasIndex`, `hasIndex_iff_gap`, `hodge_reverse_cauchy` (Lorentzian under the gap), `top_ne_zero_of_pos`, `pair_hodge` (on a time circle, up to the excited-state part), `vacuum_le_form`; `SliceHodge`, `FamilyHodge` (open), `familyHodge_iff_sliceGapInput`; **`hasIndex_iff_polePaid`** (`polePaid_of_gap`, `gap_of_polePaid`): the index is the record's pole-paid certificate (`GapCertificate.PolePaid`) with the top state as the photon and payment `1 − κ`; doors `jointExistenceWithGap_of_hodge`, `familyHodge_of_blockStart`. For the Wilson spectra no sum of squares is exhibited |
| `YMGap/PinnedStiffness.lean` | on `TwistedTrace.lean`: **the stiffness of a pinned cell of the lattice law, and its starting bound**. `rtr`, `twistEnergy` (a twist of the plaquettes by group elements), `twistEnergy_one`, `twistEnergy_scalar`, `fieldEnergy`, `cellZ`, `pin`, `pinnedLaw`, `cellZ_pinned`, `cellZ_torus_scalar`, `stiffness` (the second difference of the free energy in the twist); `unitary_second_diff`, `rtr_second_diff`, `twistEnergy_second_diff`; **`stiffness_le`, `pinned_stiffness_le`** (`stiffness ≤ 2β · fieldEnergy τ`, the counterpart of `H_Q ≤ b` in OpenAI's O(3) paper); the Ward identities of the pinned cell, from `TwistedTrace` and `WilsonLoop`: `twistEnergy_linkTwist`, **`cellZ_pinned_coboundary`**, `stiffness_pinned_coboundary`, `stiffness_pinned_coboundary_one` (central), `twistEnergy_gaugeAct`, `measurePreserving_gaugeAct`, **`cellZ_pinned_gauge`**, `cellZ_pinned_gauge_one`, `stiffness_pinned_gauge` (gauge, conjugating the twist). The gain and the iteration are not written; no door |
| `YMGap/CornerTwist.lean` | on `PinnedStiffness.lean`: **twists at the corners of plaquettes: the exact identity behind OpenAI's mixed Ward identity, for the lattice law**. `Corners`, `cornerPlaquette`, `cornerEnergy`, `cornerZ`, `cornerZ_base`; `biTwist` (a twist of the links on both sides), `Corners.move` (their `gauge`), `cornerEnergy_biTwist`, `measurePreserving_biTwist`; **`cornerZ_biTwist`** (their `Z_gauge`), **`cornerZ_free`**, **`cornerZ_exact`** (their `Z_gauge_of_fixes_pins`: an exact twist costs nothing), `cellZ_eq_cornerZ_moved`; `Corners.move_move`, `Corners.exact_mul` (where the commutator enters). The mixed Ward identity (a fourth derivative) and the inequality are not written; no door |
| `YMGap/TwistCalculus.lean` | on `CornerTwist.lean`: **the derivatives of the partition function in the corner twists, to second order**. `ward_of_const` (a family of partition functions that does not change: `∫E′e^{−βE} = 0`, `∫(E″ − βE′²)e^{−βE} = 0`); `Pf`, `plaqM`, `plaqT`, `plaqm`, `hasDerivAt_plaqM`, `hasDerivAt_plaqm`, `iter`, **`hasDerivAt_iter`** (every order), `abs_iter_le`, `abs_plaqm_le`; `expAt` (the exponential of the Lie algebra in the group), `expAt_add`, `expAt_neg`, `axisCorners`, `speeds`, **`move_axis`**, `rtr_axis`; `axisE0`, `axisE`, `axisE0_zero`, `hasDerivAt_axisE0`, `hasDerivAt_axisE`, `abs_axisE_le`; **`ward_axis`** (the two Ward identities of the one-axis twist of a pinned cell). Two axes, the fourth derivative and the mixed Ward identity are not written; no door |
| `YMGap/TwoAxis.lean` | on `TwistCalculus.lean`: **two axes: the mixed derivatives of the partition function along an exact twist, to the fourth**. `exists_bound_cont`, `integral_deriv_eq_zero`, **`ward_two_of_const`** (two parameters: `∫(E₁₁ − βE₁₀E₀₁)e^{−βE} = 0` and the fourth mixed derivative of the weight); `T2` (the word with twists along two axes), `T2_cyc`, `hasDerivAt_T2_s`, `hasDerivAt_T2_t`, `J`, `I`, `hasDerivAt_I_s`, `hasDerivAt_I_t`, `abs_I_le`; `speedsB`, `twoTwist`, `twoCorners`, **`move_two`**, `rtr_two`, `twoE`, `abs_twoE_le`; **`ward_two_axis`** (the mixed Ward identities of the two-axis twist of a pinned cell). The reorganisation into commutator forms and the inequality are not written; no door |
| `YMGap/CommutatorForm.lean` | on `TwoAxis.lean`: **the commutator form at the base corner: the wedge of two functions on the links**. `T2_zero`, `plaqm_zero`, `I_one_one`; **`I11_shift`** (moving the second axis across the first at the base corner leaves `[A, B]`), **`I11_swap`** (exchanging the two axes), `I10_eq`, `I01_eq`; `speedsS`, `symE` (the naive mixed second derivative), `wedge`, `commBase`, `wedgeE`; `plaq_wedge`, `twoE_sum`, `twoE_zero`; **`ward_wedge`** (naive mixed second response − β · product of first derivatives = ½ · mean of the wedge times the commutator), **`ward_commutator`** (the first Ward identity along `[A, B]`). The fourth order is in `FourthWard.lean`; the inequality is not written; no door |
| `YMGap/FourthWard.lean` | on `CommutatorForm.lean`: **the fourth-order identity of a twist of the links, and the plane of an su(2) triple**. `Family`, `Gint`, `hasDerivAt_Gint`, `Gint_eq_of_eq` (two families with the same partition function have the same first four derivatives of it); `wordM`, `wordm` (a word with its own axis at each of four places), `iter_base`; `tm`, `tm_one`, `tm_two`, **`tm_four`** (the fourth moment of `e^{tP} e^{t(Q−P)} e^{−tQ}`, in any ring), `Triple`, **`tm_four_plane`**, `su2_triple`; `naiveE`, `baseE`, `move_naive`, `Z_naive_eq_base`; **`fourth_noncommuting`** (their `fourthResponse_gauge`), **`fourth_axis`** (their `fourthResponse_axisGradient`), **`fourth_plane`**, **`fourth_plane_even`** (their `fourthResponse_plane_even`: the fourth response of `(f, h)` plus that of `(f, −h)` is six times the second response to the commutator form). The polarised mixed Ward identity is not written; the bound is in `CommutatorBound.lean`; no door |
| `YMGap/CommutatorBound.lean` | on `FourthWard.lean`: **the bound on the second response to a commutator form**. `norm_entry_le_opNorm`, `abs_tr6_le` (`|Re tr M| ≤ N‖M‖`), `abs_iter_ones_le`; `axE`, `secondResp` (a corner twist along one axis with a real speed at each corner, and the second derivative of its partition function), **`secondResp_lower`** (their `complexSecondResponse_upper`), `exactSp`, `move_axis_two`, `Z_axis_add_exact`, **`secondResp_add_exact`** (their `secondAxisResponse_gradient_diag`), **`exact_base_only`** (no exact twist lives at the base corner alone); `baseSp`, `secondResp_wedge`, **`fourth_plane_even_lower`**, `sum_wedge_sq_le`; `crossSp`, `commSp`, `comm_adjust`, `comm_bound_left`, `comm_bound_right`, **`comm_bound`** (their `commutatorForm_bound`, for the commutator form at every corner). The fourth-order identity of the two-sided twist is in `TwoSidedWard.lean`; the bound for a family is not written; no door |
| `YMGap/TwoSidedWard.lean` | on `CommutatorBound.lean`: **the fourth-order identity of the two-sided twist**. `iter_one_eq`, `iter_two_eq`, **`iter_four_of_first_zero`**; `q4`, `sing`, `pairs`; `tj` (three exponentials side by side and their derivatives), `tj_zero`, `jwordm` (a word of jets), `iter_jet_four`; `prevL`, `nextL`, `naiveE2`, `imgE2`, `move_naive2`, `Z_naive2_eq_img`; **`fourth_two_sided`** (their `fourthResponse_gauge`, for `U_e ↦ e^{tF_e} U_e e^{−tF_e}`), `fourth_two_axis`, `fourth_two_plane`, **`fourth_two_plane_even`**, `fourth_two_plane_even_comm` (their `fourthResponse_plane_even`: `6 · secondResp` of the cross form at every corner), **`fourth_two_plane_even_lower`** (joined to `comm_bound`: the bound with the minimum). The Ward identity in four functions is in `MixedWard.lean`; the gain is not written; no door |
| `YMGap/MixedWard.lean` | on `TwoSidedWard.lean`: **the mixed Ward identity in four functions, and the second response of a family**. `alt_quadratic`; `Lg`, `Bg` (the first and second derivatives of the energy of a corner twist as a linear and a bilinear form of the speeds), `secondBil`, `secondResp_eq_bil`; `FR2`, **`mixedR`**, **`mixed_ward`** (their `mixedResponse_ward`), `mixedR_diag`; `mixedC`, **`mixed_paired`** (their `complexMixedResponse_paired`), **`family_split`**, **`family_lower_of_mixed`** (their `rotation_family_bound` up to `fourth_family_lower`). The lower bound on the mixed responses of the family is not written; no door |
| `YMGap/CurrentMoment.lean` | on `MixedWard.lean`: **the second moment of the current of an exact twist**. `integrable_cont_bdd`; `secondBil_exact_right` (their `secondAxisResponse_gradient_right`), **`ward_current`**, **`current_moment`** (their `row_current_moment`): the Ward input of their `fourth_family_lower`. The estimate itself is not written (the explicit mixed observable is in `MixedObservable.lean`; the contraction over the family and the eleven bounds are not); no door |
| `YMGap/MixedObservable.lean` | on `MixedWard.lean`: **the mixed fourth response as the mean of an explicit observable**. `alt_epsZ`, `alt_tuples`, `bell4`, `bell_tuples`, `alt_bell`, `sym2`, `sym3`, `sym4`, **`fourObs`** (the fifteen terms, their `MixedAlgebra.four`), `symB_eq_four`; **`ordw`** (a plaquette with a list of matrices put on its corners in every way), `iter_eq_ordw`, `ordw_entry_add`, `ordw_entry_smul`, `abs_ordw_le`; `ordE`, `naiveE2_ordE`, `dirY`, `ord1`…`ord4`, **`mixedObs`**, **`alt_fourthObs2`** (the alternating sum over the signs of the fourth-order observables is `384 · mixedObs`), **`mixedR_eq_mean`**, `integrable_mixedObs`, `ord1_eq_Lg`, `abs_ordE_le`. The contraction over the family is in `FamilyContraction.lean`; the eleven bounds are not written; no door |
| `YMGap/FamilyContraction.lean` | on `MixedObservable.lean`: **the contraction over a family**. `Coef`, `lin1`…`lin4`, `four`, `paired`, `famKernel`, `remK`, `remK_outer`, `remK_add_left`, `remK_add_right`, **`four_family_contraction`** (their `four_family_contraction`, for coefficient tensors); `expand1`…`expand4`; `Cn`, `fld`, `dS`, `ordE_entry_add`, `ordE_entry_smul`, `g1`…`g4`, **`latC`** (the coefficient tensors of a configuration on the corners of the plaquettes), **`mixedObs_eq_four`**; `mixedCObs`, `mixedC_eq_mean`, `kRe`, `kIm`, `pRe`, `pIm`, **`family_contraction`** (their `familyObservable_contraction`, in real and imaginary parts), **`family_mean`**. The eleven bounds are in `RemainderBound.lean`; no door |
| `YMGap/RemainderBound.lean` | on `FamilyContraction.lean` and `CurrentMoment.lean`: **the eleven bounds, and the lower bound for a family**. `bs`, `abs_S2_le`, `abs_S3_le`, `abs_S4_le`, `abs_g2_le`, `abs_g3_le`, `abs_g4_le`, `bs_unit`; `Xr`, `Yc`, `r1_form`…`r11_form` (the eleven sums as forms on the currents of the rows and columns of the kernel); `rsq`, `rowSq`, `colSq`, `abs_r1_le`…`abs_r11_le`, `remBd`, **`abs_remK_le`**; `g1_eq_Lg`, `IsExact`, **`moment_g1`** (their `row_current_moment`), `integral_remBd_le`, **`remK_mean_le`** (their `norm_familyRemainder_le`, with `32β² + 6β`); `kRe_row`, `kRe_col`, `kIm_row`, `kIm_col`, `famSize`, **`fourth_family_lower`** (their `fourth_family_lower`), **`family_response_lower`** (their `rotation_family_bound`, the pair terms not traded; traded in `PairTrade.lean`). The gain is not written; no door |
| `YMGap/PairTrade.lean` | on `RemainderBound.lean`: **the trade for the pair terms**. `gS`, `reC`, `imC`, `reC_adjust`, `imC_adjust`, `reC_adjust'`, `imC_adjust'`, `speedSq_le_of`, `pair_bound_left`, `pair_bound_right`, **`pair_bound`** (their `commutatorForm_bound`, for a complex pair), `quarter_pair`, **`family_response_min`** (their `rotation_family_bound`, with the minimum). The gain from a family is in `ModeGain.lean`; no door |
| `YMGap/ModeGain.lean` | on `PairTrade.lean`: **the gain from a family of modes, and why their modes give none in four dimensions**. `familyCost`, **`gain_of_family`** (the family-independent part of their `profile_response_bound`: commutator forms adding up to `r · P` give `−secondResp P ≤ familyCost / r²`). The docstring has the scale count of their family in `d` dimensions: the ratio of cost to trivial bound is at least `β L^{d−2}/Σ_{j<k} 2^{(d−2)j}`, `β/k` in two dimensions, of order `β` in four. No family with a gain is written; no door |
| `YMGap/StiffnessDoor.lean` | on `BoxDoor.lean` and `PinnedStiffness.lean`: **the door from the stiffness of a pinned cell to the start**. `StiffnessBound`, **`stiffnessBound_two_beta`** (the hypothesis of the O(3) paper's preliminary mixing, a theorem with `b = 2β`), `doublingDefect`, `PinnedMixing` (open: the doubling defect beyond the mixing length `X(b)` decays on that scale), `MixingLength` (open: `a · X(2β)` bounded along the family), `exp_chain`, **`ownStart_of_mixing`** (gives `FamilyOwnStart`), **`jointExistenceWithGap_of_pinnedMixing`**. Of the stiffness line only `PinnedStiffness` enters; the pair factors `FamilyOwnStart`, it does not reduce it |
| `YMGap/StiffnessIteration.lean` | on `StiffnessDoor.lean` and `CurrentMoment.lean`: **the stiffness iteration for Yang–Mills, stated per gauge group**. `inBox`, `inInterior`, `cellLinks`, `unitTwist`, `gibbsMean`, **`cellStiff`** (the paper's `𝓗_Q`: contact minus the variance of the current), **`cellStiff_le`**, `card_box_le`, `speedSq_unitTwist_le`, `StiffAt`, **`stiffAt_initial`**; `StiffIterationAt`, `StiffDecorrelationAt`, `CoupledMixingAt`, `CoupledLengthAt`, `IterationByGroup` (open), **`coupledMixingAt_of_iteration`**, **`ownStart_of_coupledByGroup`**, **`jointExistenceWithGap_of_iterationByGroup`**, `coupledMixingAt_of_pinnedMixing`, `coupledLengthAt_of_mixingLength`. Under their running `CoupledLengthAt` leaves no slack: it can hold only at `κ = 24π²/(11C_A)` exactly (`ReferenceStiffness.lean` asks no rate); neither open input is proved |
| `YMGap/ReferenceStiffness.lean` | on `StiffnessIteration.lean`: **the iteration started at the reference scale, with no rate against the running**. **`ownStart_of_familyScale`** (a mixing scale per lattice with `a · X` bounded along the family gives `FamilyOwnStart`), `ReferenceCellStiffnessAt`, `IteratesFrom` (open), **`iteratesFrom_of_iteration`**, `ReferenceIterationByGroup` (open), **`ownStart_of_reference`**, **`jointExistenceWithGap_of_referenceIteration`**. The constants must be uniform in the bare coupling; the passage below `bar` is open |
| `YMGap/MixingExponent.lean` | on `StiffnessDoor.lean`: **the mixing length against their running coupling**. `eventually_cutoff_ge`, **`running_at_cutoff`** (the family's coupling runs: `|β − hatBeta(N)| ≤ ε·scale N` at all large lattices), `hatBeta_eq`, `a_eq_exp`, `scale_nonneg`, `eventually_scale_ge`; `expLength` (`C₀e^{κb}`); **`bounded_below_exponent`**, **`unbounded_above_exponent`**, `not_bounded_above_exponent` (`a·X(2β)` bounded iff `2κ·slope ≤ 1`, sharp up to the boundary: `κ* = 12π²/(11 C_A)`); `PinnedMixingAt`, `MixingLengthAt`, `MixingByGroup` (the stiffness door with the mixing length chosen per gauge group), **`ownStart_of_mixingByGroup`**, **`jointExistenceWithGap_of_mixingByGroup`**, `mixingByGroup_of_uniform`, `mixingLengthAt_exp`, `not_mixingLengthAt_exp`, **`slope_le_of_uniform`** (one mixing length for all groups forces `2κ·slope_g ≤ 1` for every group with a family). Door: `MixingByGroup` |
| `YMGap/FluxSplit.lean` | on `FluxSectors.lean` and `StiffnessDoor.lean`: **the start split by the centre**. `sum_chi_mul`, **`sum_twisted`** (`Σ_k w_k = q s₀`), `deficit` (the mean vortex deficit `Φ`), **`excited_eq`** (`S − s₀ = S Φ`), `log_sub_le`, `log_sub_nonneg`, **`defect_split`**, `ratio_eq`; on their lattice `sector`, `noFlux`, `twisted`, `sector_ofReal`, `sector_nonneg`, **`twisted_eq_sum`**, **`sum_sector`**, **`excited_wilson`** (`Z − Z₀ = Z·Φ`), `noFlux_le`, `noFlux_pos`, **`doublingDefect_split`**, **`doublingDefect_le_split`** (the start's defect = no-flux defect + at most `Φ/(1 − Φ)`). No door |
| `YMGap/SplitDoor.lean` | on `FluxSplit.lean` and `BoxDoor.lean`: **the door from the two halves of the start**. `FamilySplitStart` (open: on the family's own torus the vortex deficit at most `min(½, (c/4)e^{−ΔL})` and the no-flux defect at most `(c/2)e^{−ΔL}`), `ratio_le`, **`ownStart_of_split`** (gives `FamilyOwnStart`), **`jointExistenceWithGap_of_split`**. Door: `FamilySplitStart` |
| `YMGap/VortexDecay.lean` | on `SplitDoor.lean` and `TomboulisYaffe.lean`: **the confinement criterion gives the flux half of the start**. **`deficit_eq_vortexDeficit`** (the flux half is the Tomboulis–Yaffe base), `CentreData`, `phiAt`, `noFluxDefect`, `physSide`, `VortexArea` (open: `Φ ≤ K e^{−ρL²}`), `NoFluxDecay` (open), `FamilyCentreHalves`, `area_le_min`, `side_even`, **`splitStart_of_halves`**, **`jointExistenceWithGap_of_halves`**. Door: `FamilyCentreHalves` |
| `YMGap/BoxFromDirections.lean` | on `TraceDoublingFour.lean`, `HolonomyTrace.lean` and `VortexDecay.lean`: **the box defect from the one-direction defects, and the no-flux half by letters**. **`B_le_of_directional`**, `delta_le_of_directional`, **`delta_four_le`** (`Δ ≤ 15 max D`, the converse of `D_le_delta`), **`D_le_of_dominated`**, **`delta_four_le_letters`** (`Δ ≤ 30 max B` under domination by letters in every direction), `cube`, `delta_cube`, `NoFluxDirections` (open), **`noFluxDecay_of_directions`**. No door |
| `YMGap/DirectionalStart.lean` | on `BoxFromDirections.lean` and `TorusExtension.lean`: **the start from the four one-direction defects of their tori**. `x1`, `x2`, `x3`, `x4_eq`, **`delta_chain`** (`Δ = 8D₀ + 4D₁ + 2D₂ + D₃`), `delta_le_of_chain`, `torusL_cube`, `torusL_cube_double`, **`start_le_directional`** (the start at most `15/16` of the largest), `FamilyDirectionalStart` (open), **`ownStart_of_directional`**, **`jointExistenceWithGap_of_directional`**; `DirectionalMixingAt` (open: the defects at one coupling, on every torus above a mixing length), `chain_ge`, **`directionalStart_of_mixing`** (with `MixingLengthAt`), **`jointExistenceWithGap_of_directionalMixing`**. Doors: `FamilyDirectionalStart`, `DirectionalMixingAt` with `MixingLengthAt` |
| `YMGap/FamilyDoubling.lean` | on `ReferenceLevel.lean`, `BlockPeriod.lean` and their `YM/Price/Waits.lean`: **how their family relates its own volumes, on the reference level**. Uses `History.reference_coupling`, `periodZ_own_eq_level`. **`beta_sub_le`** (couplings of two volumes within `2Σ drift` at level `m`), `family_beta_sub_le`, **`level0_shared`** (one coupling and one path at level 0), `page_double`, **`book_period_double`** (doubling a period stays in their schedule), **`side_double`**, `nativeDefect`, **`nativeDefect_eq_level0`**. No door |
| `YMGap/LevelRoute.lean` | on `LevelLatticeTransfer.lean`, `ConstructedPhases.lean` and `ReferenceCoupling.lean`: **the level route on the level lattices**. `levelAt` (the on-level site of a level-`j` site at every cutoff, by their embedding; `place_levelAt`), `OnLevelAt`, `LevelBody`, `levelBody_of_clusters`; `read_clusters_level_generic`, `isOpen_generic`, `dense_levelGen`, `read_clusters_level`, `hierarchy_timeClusters_level`; `ConstructedLevelClustering`, `jointExistenceWithGap_of_levelClustering`; `ProjectedInputRefOn`, `ConditionalInputOn`, `jointExistenceWithGap_of_descentOn` |
| `YMGap/ClassClock.lean` | on `ClassHolonomy.lean` and `ReferenceCoupling.lean`: **the half-step on two clocks, time and blocking**. `sqNorm_iterate_le`, `abs_pair_iterate_le`, `decayRate`, `decay_of_clock`, `power_of_log_clock`; reading A: `ClassTimeModel`, `referenceClusters_of_classTime`, `ClassTimeInput`, `referenceGapAbove_of_classTime`, `jointExistenceWithGap_of_classTime`; reading B: `ClassBlockModel`, `projectedDecay_of_classBlock`, `conditionalDecay_of_classBlock`, `ClassBlockInput`, `jointExistenceWithGap_of_classBlock` |
| `YMGap/Level23.lean` | on `ClassClock.lean`: **the Leech prime, the three supersingular curves mod 23**, ported from rh-lean `MonsterFlip.lean` with FLT's `Φ₂` restated. `ssJ23`, `fibrePoly_phiTwo_ssJ23` (`B₂(23)` is the `Φ₂`-correspondence), `level23_two`, `brandt23_golden`, `level23_two_contracts` (rate `(φ/3)²`), `level23_two_ramanujan`, `level23_two_sqLoss`, `level23_two_poincare`, `level23_two_holonomy`; doors `jointExistenceWithGap_of_classTime23`, `jointExistenceWithGap_of_classBlock23` | `YMGap` |
| `YMGap/Flip167.lean` | on `Level23.lean` and `LatticeClasses.lean`: **the flip of the fifteen classes at 167, and its golden plane**. `flip167` exchanges the classes `4, 6` and `7, 8` and fixes eleven (`flip167_involutive`, `flip167_fixed`); the tables of norm 2 and 3 are unchanged when both classes are flipped (`brandt167_flip`, `brandt167_three_flip`), so the half-steps commute with the flip (`step_two_flip`, `step_three_flip`). On the observables that change sign under the flip, a plane: `B₂² + B₂ = 1`, `B₃² + B₃ = 1`, `B₃ = −1 − B₂` (`golden_two`, `golden_three`, `two_three_conjugate`), and a half-step contracts the square norm by `(φ/3)²` at norm 2, the `rate23` of `Level23.lean`, and by `(φ/4)²` at norm 3 (`odd_two_contracts`, `odd_three_contracts`). Not here: that the table is the level's operator; that the plane is the newform `167.2.a.a`; anything about L-functions (LMFDB, `scratch_lmfdb/`). |
| `YMGap/Level167Curves.lean` | on `Flip167.lean` and `Level23.lean`: **the fifteen supersingular curves mod 167**, ported from rh-lean `Brandt167Isogeny.lean` onto ym_gap's `brandt167`. `F167 = 𝔽₁₆₇[i]`, `ssJ167`, `brandt167_eq_card_isoNbr`, `fibrePoly_phiTwo_ssJ167` (`B₂(167)` is the `Φ₂`-correspondence), `flip167_is_frobenius` (the flip of `Flip167.lean` is `j ↦ j¹⁶⁷`), `flip167_fixed_iff`, `level167_two_flipOdd_iterate`, `level167_two_kappa_lt`; doors `jointExistenceWithGap_of_classTime167`, `jointExistenceWithGap_of_classBlock167` | `YMGap` |
| `YMGap/Ramanujan167a.lean`, `YMGap/Ramanujan167b.lean` | on `LatticeClasses.lean`, written by `scripts/ramanujan167.sage`: **the bound of Ramanujan at level 167 for the half-steps of every prime norm from 5 to 97**. For each of the 23 norms: the table `brandt167q<q>` of the fifteen classes, the family `level167q<q>`, an exact certificate checked entry by entry by the kernel, and **`level167q<q>_ramanujan`**; `ramanujan_5_to_43`, `ramanujan_47_to_97`. With the norms 2 and 3 already in `LatticeClasses.lean`: the 25 primes below 100. Not here: all primes at once (Deligne); that the tables are the Brandt matrices; LMFDB's polynomials. |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | their pins: Lean 4.32.0, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`, their Lean options |
| `YMGap/SliceGap.lean` | on `SliceGaussLaw.lean`: **a gap in time for the Wilson transfer kernel at small `β`, one box**. Theorem. `quadZ_mem`, `closed_replicate_bounds`, `periodZ_bounds`, `periodZ_defect_one`, `gap_of_bounds`, `slice_spectrum_gap`. On a route (14 of its 18 theorems are used by a door's proof) |
| `YMGap/SliceDoubling.lean` | on `SliceGap.lean`: **the doubling defect of the Wilson partition functions**. Theorem. `closed_defect_double_le`, `defect_double_le`, `defect_one_le`, `defect_pow_two_le`, `periodZ_pow_two_ge`. On a route (4 of its 8 theorems are used by a door's proof) |
| `YMGap/WindingCopies.lean` | on `TraceConcentration.lean`: **copies, winding, and why a prime cannot be folded**. Theorem; Computation; Reading. `copies_trace`, `winding_trace`, `winding_le_copies`, `prime_no_fold`, `flip_three`, `flip_four`. Not on a route |
| `YMGap/ChargeConjugation.lean` | on `SliceGaussLaw.lean` and `SpecialUnitary.lean`: **charge conjugation on the lattice**. Theorem; Reading. `Conjugation.preserve`, `Conjugation.law_conj`, `Conjugation.heat_conj`, `Conjugation.transfer_conj`, `suConjugation`, `heat_conj_su`. Not on a route |
| `YMGap/WilsonSelection.lean` | on `TwistedTrace.lean`: **a selection rule for Wilson loops, the order of vanishing at strong coupling**. Theorem. `integral_wilsonLoop_mul_eq_zero`, `integral_wilsonLoop_mul_plaqProd_eq_zero`, `integral_wilsonLoop_mul_energy_pow_eq_zero`, `norm_integral_wilsonLoop_mul_exp_le`. Not on a route |
| `YMGap/RectangleSpans.lean` | on `WilsonSelection.lean`: **a planar rectangle needs its area in plaquettes**. Theorem. `linkPairing_strip_rect`, `plaqCoboundary_strip_eq_zero`, `spans_rect`, `norm_integral_wilsonLoop_rect_le`. Not on a route |
| `YMGap/ZeroMomentumGap.lean` | on `LorentzGap.lean`: **the rigidity of the light cone, at zero momentum**. Theorem (conditional). `nearZero_cover`, `WightmanTheory.hasMassGap_of_zero_momentum_gap`, `WightmanTheory.hasMassGap_iff_zero_momentum_gap`. Not on a route |
| `YMGap/PlaquetteCell.lean` | on Mathlib and their `YM.Slice.Hamilton`: **plaquettes, the three planes and the Fano plane: counts**. Computation; Theorem; Reading. `card_pair_eq_spinCount`, `card_union_two_plaquettes`, `one_of_two_plaquettes_is_a_line`, `line_iff_sum`, `quaternion_is_line`, `doubled_is_not_line`. Not on a route |
| `YMGap/NormTwo.lean` | on `HalfBlock.lean`, `E8Block.lean` and `PlaquetteCell.lean`: **the half-step of norm two: three planes, the `D₄` roots, the octonion product**. Computation; Theorem; Identification (proved). `count_two`, `three_classes`, `class_planes`, `unit_product`, `norm_two_split`, `count_oct_two`. Not on a route |
| `YMGap/PolyakovClasses.lean` | on `LatticeClasses.lean`: **Polyakov-loop phases on the lattice classes**. Theorem; Imported (not used by a proof). `Walk.phaseEnergy_shift`, `Walk.phaseExcess_le_loss`, `Walk.loss_le_phaseExcess_add`, `HalfStepFamily.loss_mul`, `HalfStepFamily.phase_stiffness`, `level167_two_phase_stiffness`. Not on a route |
| `YMGap/LinkHolonomy.lean` | on `PolyakovClasses.lean`: **link holonomies on a walk: flat links are extremal, and the index pair**. Theorem; Reading; Imported (not used by a proof). `norm_phased_pow_le`, `re_trace_phased_pow_le`, `index_pair_term_nonneg`, `Walk.linkEnergy_le_norm`, `Walk.boson_form_ge`, `Walk.linkEnergy_gauge`. Not on a route |
| `YMGap/TwoPlaces.lean` | on `LatticeClasses.lean`: **letters at two places: the constant mode goes soft first**. Theorem. `Walk.ip_step_le`, `HalfStepFamily.hecke_form_le`, `two_place_form_ge`, `two_place_hagedorn`, `level167_two_three_hagedorn`. Not on a route |
| `YMGap/HagedornGibbsBias.lean` | on Mathlib only: **the free Hagedorn points on `S³` as the two Gibbs biases**. Theorem; Imported (not used by a proof); Identification (not proved). `letter_poly_gauge`, `letter_tanh_form`, `gibbs_odds_111`, `hagedorn_root_golden`, `letter_reflection`, `quartic_closed_form`. Not on a route |
| `YMGap/LadderBridge.lean` | on `KerrOrbits.lean` and `LadderGap.lean`: **the transfer step on the (2,3,∞) triangle**. Theorem; Identification (proved); Reading. `ladder_pow`, `four_lt_ladder`, `corner_six`, `rotEnergy_two_corner`, `hyG_sub`, `hyG_axis_sq`. Not on a route |
| `YMGap/TraceLadder.lean` | on `LadderBridge.lean`: **the ladder value of a trace and Hartnoll–Yang's table**. Theorem; Identification (proved); Reading. `exp_p_ladder`, `card_le`, `le_of_top`, `top_simple`, `table_iff`, `traceLadder_eq_hyG`. Not on a route |
| `YMGap/QuaternionLadder.lean` | on `NormTwo.lean` and `LadderBridge.lean`: **the half-step on the ladder**. Theorem; Computation; Identification (proved); Reading. `rotEnergy_eq_normSq`, `ladderOf_le_four`, `one_le_normSq_sub_one`, `tr_lt_edge_of_norm_two`, `hurwitzUnits_ladder`, `unit_corner`. Not on a route |
| `YMGap/HalfStepClock.lean` | on `HurwitzOrder.lean` and `HorizonFlip.lean`: **the half-step of the torus as the clock**. Theorem; Computation; Identification (proved); Reading. `trace_zero_cuboctahedron`, `trace_two_octahedron`, `two_halfSteps`, `ladder_tick`, `tick_stays`, `tick_grows`. Not on a route |
| `YMGap/HalfStepOperators.lean` | on `HalfStepLetters.lean`: **the half-steps on `SU(2)` as operators**. Computation; Identification (proved, and by receipt); Imported (not used by a proof). `design`, `units_projection`, `hecke_spin_three`, `hecke_spin_six`, `hecke_spin_seven`, `trace_link`. Not on a route |
| `YMGap/FrobeniusPoints.lean` | on `HurwitzOrder.lean` and `Level167Curves.lean`: **`N(π − 1)` as a number of points**. Computation; Theorem; Identification (proved); Imported (Deuring, `N(π − 1)` as the number of points). `points_two`, `points_two_hurwitz`, `points_four_hurwitz`, `points_1728`, `points_0`, `trace_167`. Not on a route |
| `YMGap/SupersingularCounts.lean` | on `FrobeniusPoints.lean`: **the two curves with trace zero over every field of the right size**. Theorem. `card_j1728`, `cube_bijective`, `card_j0`, `points_ofJ1728`, `points_ofJ0`, `trace_zero`. Not on a route |
| `YMGap/GoldenJacobian.lean` | on `GoldenCurve.lean` and `Ramanujan167a.lean`: **the golden curve at 167 and its Frobenius at 5, 7, 11, 13**. Computation; Theorem; Identification (in number and sign); Imported (Deligne–Rapoport, Ribet, Eichler–Shimura). `sextic_factor`, `nodes_nonsplit`, `nodes_eq_pairs`, `frobenius_of_quad`, `walk_five_frobenius`, `walk_thirteen_frobenius`. Not on a route |
| `YMGap/EvenOddTrace.lean` | on `HolonomyTrace.lean`: **the even and the odd trace: sign, count, magnitude**. Theorem. `oddTr_nonneg`, `oddTr_ge`, `odd_div_even`, `abs_zs_le`, `confinedS_le`, `p_le_of_dominatedS`. Not on a route |
| `YMGap/KerrOrbits.lean` | on `EvenOddTrace.lean`: **the horizons and the orbits: doubling and tripling**. Theorem; Reading (`PhotonOrbit`). `horizon_factor`, `cubic_form`, `photonOrbit_of_angle`, `orbit_param`, `triple_le`, `defect_between`. Not on a route |
| `YMGap/OpeningGrowth.lean` | on `OpeningTraceWilson.lean`: **input (a), the shape: reductions and a model class**. Theorem; Conjecture (`WilsonDiagonalGrowth`, `WilsonDiagonalSquare`). `diagonalGrowth_iff_space`, `diagonalSquare_of_growth`, `square_iterate`, `wilson_gap_of_square`, `growth_of_imageSum`, `fock_growth`. Not on a route |
| `YMGap/OpeningSize.lean` | on `EigenRatio.lean` and `OpeningTraceWilson.lean`: **input (b) at a tall box, at every coupling**. Theorem; Conjecture (`WilsonDiagonalGrowth`); Reading (the tall-box reading of (a)). `eigenvalue_le_of_floor`, `p_le_of_ratio`, `sample_eigenvalue_le`, `defect_le_explicit`, `exists_tall`, `wilson_gap_tall`. On a route (8 of 23 theorems used by a door's proof) |
| `YMGap/CubicClock.lean` | on `TraceDoublingFour.lean`, `TraceLadder.lean` and `WilsonPencil.lean`: **the clock from a cubic start, and the pole as its threshold**. Theorem; Identification (`det_metric_ladder`, `traceLadder_eq_ladderOfDefect`); Conjecture (`CubicStart`). `tick_le`, `ratio_pow_le_exp`, `gapForm_nonneg_of_ladder`, `positivity_of_time`, `cube_above_pole`, `gap_every_cube`. On a route (1 of 36 theorems used by a door's proof) |
| `YMGap/BlockAndCurve.lean` | on `CubicRoute.lean` and `QuaternionLadder.lean`: **the block and the curve: the diagonal half-step and its tick on their kernel**. Theorem; Computation (`diag_norm`, `diag_tr`); Reading (the half-step readings). `sin_sq_two_angle_of_diag`, `ladderOf_sq_of_diag`, `diagThree_magic`, `wilsonOdd_double_le`, `wilson_tick`, `wilson_pole_double`. Not on a route |
| `YMGap/SpaceTick.lean` | on `CubicRoute.lean`: **the tick for any transfer kernel, and along every axis**. Theorem. `odd_double_le`, `dfc_double_le`, `lineL_sq`, `axisOdd_double_le`, `axis_tick`, `axis_defect_double_le`. Not on a route |
| `YMGap/SpectralTriple.lean` | on `FiniteVolumeGap.lean`: **the transfer step as a spectral triple in the vacuum's frame**. Theorem; Reading (the Connes dictionary). `energy_eq`, `gap_iff_poincare`, `poincare_variance`, `sliceEnergy_eq`, `slice_gap_iff_poincare`. On a route (3 of 11 theorems used by a door's proof) |
| `YMGap/TripleRatio.lean` | on `SpectralTriple.lean`, `OpeningSize.lean` and `TimeDefectRoute.lean`: **the Poincaré inequality in finite volume, joined to the ratio**. Theorem; Conjecture (`FamilyQuadPoincare`). `slice_poincare`, `eigenvalue_le_of_poincare`, `sliceRatio_of_defect_decay`, `sliceRatio_finite_volume`, `sliceRatio_of_quadPoincare`. Doors `jointExistenceWithGap_of_quadPoincare`, `jointExistenceWithGap_of_quadPoincare_thermal` |
| `YMGap/TripleJoin.lean` | on `TripleRatio.lean`: **the Poincaré inequality on the slice gives the ratio**. Theorem; Conjecture (`FamilySlicePoincare`). `quad_err2`, `cubic_le`, `eigenvalue_le_of_cubic`, `eventually_ratio`, `sliceRatio_of_slicePoincare`, `sliceRatio_of_finite_volume_poincare`. Doors `jointExistenceWithGap_of_slicePoincare`, `jointExistenceWithGap_of_slicePoincare_thermal` |
| `YMGap/ConfinedTrace.lean` | on `ChessBound.lean`: **the confined trace: letters and words on the thermal door**. Theorem; Identification (`own_z`, `familyConfined_iff`); Conjecture (`FamilyConfined`). `own_z`, `dominated_own`, `defect_le_of_confinedAt`, `confinedAt_of_defect`, `familyConfined_iff`. Door `jointExistenceWithGap_of_confined` |
| `YMGap/OpeningWord.lean` | on `LossContraction.lean`: **the open statement read off a dyadic drop of one word**. Theorem; Conjecture (`WordDyadicDrop`, `WordLossRate`). `lower_of_not_contract`, `contract_of_frequently_le_pow`, `wordLossRate_iff_lossContraction`, `wordDyadicDrop_iff_lossContraction`. Door `jointExistenceWithGap_of_dyadicDrop` |
| `YMGap/RicciFlow.lean` | on `ReferenceCoupling.lean`: **the running coupling as a Ricci flow of the gauge group**. Theorem; Imported (`ricciForm`, Milnor's formula). `ricciForm_eq`, `hatBeta_coarse`, `transfer_ricci`, `extinction_gt`, `accumulated_tendsto`. Not on a route |
| `YMGap/TorusLeaf.lean` | on `SpaceTick.lean`: **the transfer kernel on a cross-section with three periods**. Theorem; Identification. `gheat_cont`, `gstep_positive`, `gZ_bounds`, `gL_nonneg`, `gL_sq`, `gZ_const`. On a route (34 of 39 theorems used by a door's proof) |
| `YMGap/TorusLattice.lean` | on `TorusLeaf.lean`: **the lattice with four periods and its cyclic identity along each axis**. Theorem; Identification. `closed_eq_integral_circle`, `xcalendar`, `xtotal`, `xtotalWeight`, `boxZ_eq_gZ`. On a route (34 of 35 theorems used by a door's proof) |
| `YMGap/BoxWinding.lean` | on `SpaceTick.lean` and `BlockRoute.lean`: **the box recursion for a factor `b` in every direction**. Theorem. `box_wind`, `nd_wind`, `nd_wind_iterate`, `exchange`, `wb_pow`, `dfc_le_wind`. On a route (53 of 61 theorems used by a door's proof) |
| `YMGap/TorusWinding.lean` | on `TorusExtension.lean` and `BoxWinding.lean`: **the clock on their lattice for any factor `b`**. Theorem; Identification; Conjecture. `torus_windPositivity`, `nd_cube`, `windStart_iff`, `wilson_wind_clock`, `wilson_wind_ratio`. On a route (6 of 9 theorems used by a door's proof) |
| `YMGap/FactorChange.lean` | on `BoxWinding.lean`: **the change of factor**. Theorem. `tile`, `dens_le`, `dens_pow_le`, `change_of_factor`, `nd_change_of_factor`. On a route (19 of 19 theorems used by a door's proof) |
| `YMGap/TorusFactor.lean` | on `TorusWinding.lean` and `FactorChange.lean`: **the change of factor on their lattice and the recursion along changing blocks**. Theorem; Computation. `torus_subadd`, `torus_lower`, `torus_change_of_factor`, `block_chain`, `reserveBudget_of_log_le`, `wilson_block_ratio`. On a route (21 of 25 theorems used by a door's proof) |
| `YMGap/StartExact.lean` | on `FluxCost.lean` and `VortexDecay.lean`: **the start is one statement**. Theorem; Conjecture. `own_doubling_le`, `ownStart_iff_ownTorusStart`, `splitStartEvery_of_ownTorusStart`, `ownStart_iff_splitStart`, `ownStart_iff_splitStartEvery`, `jointExistenceWithGap_of_ownTorusStart`. Door: `jointExistenceWithGap_of_ownTorusStart` |
| `YMGap/PeriodRate.lean` | on `ChessBound.lean` and `CubicRoute.lean`: **the own-period defect with a rate**. Theorem; Conjecture. `familyPeriodRate_of_blockStart`, `PeriodRate.sliceRatio_of_rate`, `familySliceGapInput_of_periodRate`, `familyPeriodDefect_of_periodRate`, `jointExistenceWithGap_of_periodRate`. Door: `jointExistenceWithGap_of_periodRate` |
| `YMGap/LatticeBridge.lean` | on `FluxSectors.lean` and `TwistedTrace.lean`: **the public twisted partition function as their twisted trace**. Identification; Theorem. `faceValue_eq`, `twistedEnergy_eq`, `twistedPartition_eq_twistZ`, `twistedPartition_sheet_eq_twTrace`, `abs_twistedPartition_sheet_le`. Not on a route |
| `YMGap/ReflectionSchwarz.lean` | on `HalfEnergy.lean`: **the Schwarz inequality of reflection positivity, fibre by fibre**. Theorem. `integral_mul_conj_reflected₂`, `integral_mul_sq_le`, `WilsonReflection.integral_pos_neg`, `WilsonReflection.schwarz_sum`, `schwarz_sum_wilsonLaw`, `schwarz_sum_one`. Not on a route |
| `YMGap/WilsonDoubling.lean` | on `ReflectionSchwarz.lean`, `Translation.lean` and `TomboulisYaffe.lean`: **the Tomboulis–Yaffe doubling on the joined lattice**. Theorem; Identification; Conjecture. `doubling_step`, `time_doubling`, `space_doubling`, `chessboard_rpow`, `rect_filled`, `tyInequality_iff_filled`. Not on a route |
| `YMGap/VortexSquare.lean` | on `FluxCost.lean`: **the vortex deficit squares when the period doubles**. Theorem; Identification; Imported; Reading. `excited_double_le`, `excited_share_double_le`, `periodDeficit_double_le`, `periodDeficit_side`, `periodDeficit_cubic_double_le`. Not on a route |
| `YMGap/TorusTwist.lean` | on `TorusLeaf.lean` and `VortexSquare.lean`: **the 't Hooft twist on the tori with four periods**. Theorem; Reading. `gheat_sheet`, `xtwistZ_eq_twTrace`, `xvortexDeficit_eq_period`, `xvortexDeficit_swap`, `xvortexDeficit_double_i`, `xvortexDeficit_chain`. Not on a route |
| `YMGap/VortexLetter.lean` | on `PlaquetteAngle.lean`: **the vortex area law is the area letter on the twist's sheet**. Theorem; Conjecture. `vortexArea_iff_letter`, `vortexArea_of_letter`, `vortexArea_of_plaquetteLetter`, `tensionLetter_pow_four`, `familyWilsonArea_of_letter`. Not on a route |
| `YMGap/VortexBlock.lean` | on `TorusTwist.lean` and `WilsonAreaLaw.lean`: **the vortex chain on their blocks**. Theorem; Identification; Conjecture. `closed_replicate_mul_le`, `xvortexDeficit_sheet_le`, `sheetDefect_le_of_twist`, `block_letter_chain`, `xvortexDeficit_cube_chain`, `vortexArea_of_blocks`. On a route (39 of 44 theorems used by a door's proof, through `SheetDoor`) |
| `YMGap/FluxTelescope.lean` | on `VortexBlock.lean`: **the chain's defects telescope; the start is the flux sectors below the vacuum**. Theorem; Conjecture. `defect_sum_eq`, `margin_eq`, `prod_telescope`, `deficit_le`, `rate_antitone`, `below_iff_letter`, `sectors_le_card`, `timeChain`, `areaChain`, `xvortexDeficit_chain_eq`, `vortexArea_of_areaStart`, `jointExistenceWithGap_of_areaStart`. Door from an open hypothesis |
| `YMGap/JointFlux.lean` | on `FluxTelescope.lean`: **the flux sectors along all three directions, the action of `(ZMod q)³`**. Theorem. `sector_invariant`, `Triple.nn_joint`, `joint_nonneg`, `joint_mul_le`, `marginal`, `sum_joint`, `excited_eq`, `time_sectors_le`, `gtriple`, `gPeriodDeficit_eq_joint`, `gPeriodDeficit_sectors_le`. Not on a route |
| `YMGap/SheetKernel.lean` | on `VortexBlock.lean`: **the twisted kernel along the twist's sheet**. Theorem; Conjecture. `gtwHeat_positive`, `xtwistZ_eq_sheet`, `xtwistZ_mul_le`, `twistDefect_le_twistWind`, `neg_wind_le_twistDefect`, `vortexArea_of_twists`. On a route (14 of 20 theorems used by a door's proof, through `SheetDoor`) |
| `YMGap/SheetPurity.lean` | on `SheetKernel.lean`: **`ω ≤ 0` from the excited weight**. Theorem; Conjecture; Reading. `wb_eq_s`, `wb_le_of_weight`, `wind_le_of_weightBelow`, `twistDefect_nonpos`. On a route (5 of 6 theorems used by a door's proof, through `SheetDoor`) |
| `YMGap/SheetArea.lean` | on `SheetPurity.lean` and `EvenOddTrace.lean`: **`ω ≤ 0` as the contraction of two-copy areas**. Theorem; Reading. `oddPair_div_evenPair`, `defect_le_iff_area_le`, `twistDefect_two_nonpos_iff`, `twistDefect_nonpos_iff_purity`, `wb_two_le_iff_area`. Not on a route |
| `YMGap/SheetColour.lean` | on `SheetArea.lean`: **the exchange of the sheet's colour**. Theorem; Conjecture; Reading. `exchange_iff`, `colourExchange_identity`, `colourExchange_iff`, `xtwistZ_colour_eq`, `colourExchangeAt_iff`, `sheetColourExchange_iff`. Its exchange is false through `ℓ` for `Q8`, `2T`, `Δ(27)` on tori with four periods (`TwistFano`, header), so it is no input. Not on a route |
| `YMGap/SheetDoor.lean` | on `SheetPurity.lean`: **the doors of the sheet: the vortex line at the terminal**. Theorem. `jointExistenceWithGap_of_vortexTwists` (`FamilyVortexTwists` and `NoFluxDecay` along every family, through `VortexDecay.jointExistenceWithGap_of_halves`), `familyVortexTwists_of_purity`, `jointExistenceWithGap_of_sheetPurity` (`SheetWeightBelow` along the sheet, the start cube and `NoFluxDecay`; the last is the gap on the states with no flux). On a route (4 of 4 theorems used by a door's proof) |
| `YMGap/PlaquetteAngle.lean` | on `LetterFlip.lean`, `LadderGap.lean`, `ClassClock.lean`, `CoarseLoopPairs.lean` and `WilsonAreaLaw.lean`: **the plaquette's angle, the two areas of a coarse plaquette, and the coupling of the class walk**. Theorem; Computation; Identification; Conjecture (`AreaClassInput`, `FamilyCoarseAreaAll`, `CoarseClassInput`, `FamilyCoarseArea`, open); Reading (the angle and the corner, Tom's). `block_gap`, `curve_ratio_sq_le_kappa`, `normSq_pow_le_latticeArea`, `familyWilsonArea_iff_letter`, `coarseSmall_of_area`, `areaClassInput_of_coarse`. Doors: `jointExistenceWithGap_of_area`, `jointExistenceWithGap_of_coarseArea` |
| `YMGap/CoarseSpans.lean` | on `RectangleSpans.lean` and `PlaquetteAngle.lean`: **`Spans` for the coarse loop of `1 + i + j` on their torus**. Theorem; Computation (the certificate `cert`). `plaqCoboundary_stripP`, `linkPairing_coarseSteps`, `cert_pair`, `cert_disj`, `spans_coarse`, `norm_integral_wilsonLoop_coarse_le`. Not on a route |
| `YMGap/CoarseFano.lean` | on `CoarseSpans.lean`, `E8Names.lean`, `NormTwo.lean`, `ProjectedAreas.lean` and `HalfStepOperators.lean`: **the coarse plaquette's surface as the Fano plane, its code and its octonion units**. Computation; Identification (`surface_eq_thesisFano`, `surface_code`); Theorem (Tom's reading of 2026-11-16, proved here). `surface_fano`, `surface_eq_thesisFano`, `surface_code_eq_hamming_puncture`, `surface_lines_mul`, `line_iso`, `q8_design`. Not on a route |
| `YMGap/ClosedSeven.lean` | on `CoarseFano.lean`: **every closed set of seven on the coarse loop, nineteen Fano spheres**. Theorem; Computation; Identification (`closedSeven_fano`). `allClosed_complete`, `closedSeven_length`, `closed_seven_eq`, `closedSeven_fano`, `closedSeven_sphere`. Not on a route |
| `YMGap/SevenTerm.lean` | on `ClosedSeven.lean`: **the term of order seven through `D` as a sum over the closed sets**. Theorem. `abs_tilt_sub_term_le`, `termA_eq_closed`, `coarse_seven_term`, `coarse_term_fano`. Not on a route |
| `YMGap/LinkFusion.lean` | on `LatticeLetter.lean`: **the second moment of one Haar link: fusion and splitting**. Theorem; Imported (`ScalarCommutant`, a hypothesis). `conjAvg_comm`, `second_moment`, `integral_entry_mul_entry`, `integral_trace_conj`, `integral_trace_mul_trace`. Not on a route |
| `YMGap/SphereFusion.lean` | on `LinkFusion.lean` and `WordHalfStep.lean`: **fusion and splitting under the product law**. Theorem; Imported (`ScalarCommutant`, a hypothesis). `integral_update`, `trW_rotate`, `integral_fuse`, `integral_split`. Not on a route |
| `YMGap/SphereRun.lean` | on `SphereFusion.lean`: **a checked run of fusions and splittings and its value**. Theorem; Imported (`ScalarCommutant`, a hypothesis). `Step.sound`, `prodTr_perm`, `Chain.sound`, `Chain.value`. Not on a route |
| `YMGap/SphereCerts.lean` | on `SphereRun.lean` and `ClosedSeven.lean`: **the kernel-checked runs of the nineteen Fano spheres**. Computation. `autoRun`, `orientOf`, `CertOk`, `sphere_certs`. Not on a route |
| `YMGap/SphereValue.lean` | on `SphereCerts.lean`: **a run carried to any finite set of links, and the orientations the centre kills**. Theorem; Imported (`ScalarCommutant`, a hypothesis). `chain_map`, `value_map`, `prodTr_shift`, `integral_shift`, `integral_prodTr_eq_zero`. Not on a route |
| `YMGap/SphereOrient.lean` | on `SphereCerts.lean`: **the orientations of the nineteen Fano spheres**. Computation. `signs`, `certFlip`, `OrientOk`, `sphere_orients`. Not on a route |
| `YMGap/FluxCost.lean` | on `BoxDoor.lean`, `TomboulisYaffe.lean`, `TorusExtension.lean` and `StiffnessDoor.lean`: **the start pays for the flux: the doubling defect bounds the vortex deficit from below**. Theorem (`closed_sector`, `sector_nn`, `double_le_noFlux`, `vortexDeficit_le`); Reading (the start as the 't Hooft–Tomboulis–Yaffe criterion of confinement at bounded physical size). `closedF_twisted`, `double_le_noFlux`, `periodZ_double_le`, `timeDefect_ge`, `doublingDefect_ge_time`, `familyVortexStart_of_ownStart`. Not on a route |
| `YMGap/FluxSectors.lean` | on `SliceGaussLaw.lean`: **the twisted trace and the flux sectors**. Theorem (`heat_sheet`, `twTrace_eq_sum_flux`, `flux_nonneg`, `norm_twTrace_le`, `wilson_flux_nonneg`); Identification (`twistZ_eq_twTrace`: the twisted partition function of the whole torus is the twisted trace of their kernel; `twistZ_one`). `heat_sheet`, `sum_flux`, `flux_nonneg`, `wilson_sum_flux`, `twistZ_eq_twTrace`, `abs_twistZ_le`. On a route (44 of 63 theorems used by a door's proof) |
| `YMGap/KanazawaEndgame.lean` | on `KanazawaTheorem2.lean`: **the endgame of the Tomboulis–Yaffe chain: the inequality for every gauge group**. Theorem (`half_schwarz`, `re_deficit_poly_le`, `deficit_area_law`, `tomboulis_yaffe`). `rect_half`, `half_schwarz`, `re_deficit_poly_le`, `deficit_chain_half`, `deficit_area_law`, `tomboulis_yaffe`. Not on a route |
| `YMGap/KanazawaTheorem2.lean` | on `VortexChain.lean`: **Kanazawa's Theorem 2 (the Tomboulis–Yaffe inequality), assembled around the chain**. Theorem (`deficit_chessboard_rpow`, `integral_electric_move`, `doubling_step_sep`, `kanazawa_theorem2_with`, `kanazawa_theorem2_comm`); Conjecture (`DeficitClosing` for a nonabelian group: open for `SU(N)`, found false for `Q8` in the docstring's counts). `deficit_chessboard_rpow`, `integral_electric_move`, `doubling_step_sep`, `kanazawa_theorem2`, `deficitClosing_of_comm`, `kanazawa_theorem2_comm`. Not on a route |
| `YMGap/TomboulisYaffe.lean` | on `FluxSectors.lean`: **the Tomboulis–Yaffe inequality: the statement, and its vortex lemma on their lattice**. Theorem (`vortex_pos`, `vortex_le_one`, `electric_nonneg`, `sum_electric`: Kanazawa's Lemma 2 and (12)); Identification (`electric_eq_flux`: Kanazawa's electric flux is the flux sector of `FluxSectors`); Conjecture (`TYInequality`, open here). `vortex_pos`, `vortex_le_one`, `electric_eq_flux`, `electric_le_one`, `sum_electric`, `vortexDeficit_mem`. Not on a route |
| `YMGap/VortexChain.lean` | on `VortexMerge.lean`: **the Tomboulis–Yaffe chain with the vortex carried through**. Theorem (`vortex_time_step`, `vortexLoop_symm`, `vortex_space_step`, `vortex_chessboard_rpow`). `shiftTwist_sheet`, `vortex_time_step`, `vortexLoop_symm`, `vortex_space_step`, `vortex_chessboard`, `vortex_chessboard_rpow`. Not on a route |
| `YMGap/VortexMerge.lean` | on `WilsonDoubling.lean` and `TwistedTrace.lean`: **the vortex merge: Kanazawa's Lemma 1 with an observable inserted, and the doubling with a vortex**. Theorem (`integral_vortexObs_coboundary`, `integral_electric_mul_electric`, `twistedEnergy_reflectConfig`, `vortex_doubling_step`). `integral_electric_coboundary`, `integral_electric_mul_electric`, `sheet_move`, `conj_electricObs_reflect`, `doubled_avoids_slabs`, `vortex_doubling_step`. Not on a route |
| `YMGap/WilsonAreaLaw.lean` | on `KanazawaEndgame.lean`, `VortexDecay.lean`, `LatticeBridge.lean` and `FluxCost.lean`: **the area law for Wilson loops along the family, from the vortex area law**. Theorem (`wilson_le_vortexDeficit`, `familyWilsonArea_of_vortexArea`, `wilson_le_doublingDefect`, `wilson_at_start_of_ownStart`); Identification (`vortexDeficit_eq_public`: their `TomboulisYaffe.vortexDeficit` is `1 − Re ⟨F⁰[V]⟩` on the public lattice); Conjecture (`VortexDecay.VortexArea`, `FamilyScalarCentreHalves`, open). `vortexDeficit_eq_public`, `wilson_le_vortexDeficit`, `familyWilsonArea_of_vortexArea`, `jointExistenceWithGap_and_wilsonArea`, `wilson_le_doublingDefect`, `wilson_at_start_of_ownStart`. Not on a route |
| `YMGap/BoxDoor.lean` | on `TorusFactor.lean` and `PeriodRate.lean`: **the door from a box start along changing blocks**. Theorem (`two_pow_stage_lt_block`, `block_gt`, `log_block_le`, `family_reserveBudget`: their blocks, read, and the budget their calendar pays); Conjecture (`FamilyOwnStart`, `FamilyBoxStart`, open). `block_gt`, `tendsto_block`, `family_reserveBudget`, `familyPeriodRate_of_ownStart`, `jointExistenceWithGap_of_ownStart`, `jointExistenceWithGap_of_boxStart`. Doors: `jointExistenceWithGap_of_boxStart`, `jointExistenceWithGap_of_ownStart`; open hypotheses `FamilyBoxStart`, `FamilyOwnStart` (status hypothesis) |
| `YMGap/TorusExtension.lean` | on `TorusLattice.lean`: **the four-period extension of their partition functions, and the clock on their lattice**. Theorem (`torusL_line`, `torus_positivity`, `torus_cubicExtension`, `wilson_clock`, `wilson_ratio`); Identification (`torus_agrees`: on the boxes with a cubic cross-section the extension is the logarithm of their `periodZ`; `cubicStart_iff`); Conjecture (`CubicRoute.WilsonCubicStart`, not proved at any coupling of their family). `torusL_line`, `torus_positivity`, `torus_agrees`, `torus_cubicExtension`, `wilson_clock`, `wilson_ratio`. On a route (4 of 10 theorems used by a door's proof) |
| `YMGap/SliceGaussLaw.lean` | on `TraceConcentration.lean`: **Gauss's law on the Wilson transfer kernel, and its finite spectra**. Theorem (`heat_eq_gauge_average`, `transfer_eq_zero_of_gaugeAverage_eq_zero`, `eventually_spectrum`, `closed_replicate_double_le`, `slice_spectrum`); Identification (`periodZ_side`: at the time period `n` the cyclic integral is their Wilson partition function); Reading (the gauge average of the kernel as the holonomy integral of the Hawking–Page count: an open letter does not propagate). `heat_eq_gauge_average`, `transfer_gaugeAverage`, `quadZ_tendsto`, `eventually_spectrum`, `periodZ_double_le`, `slice_spectrum`. On a route (13 of 28 theorems used by a door's proof) |
| `YMGap/TwistFano.lean` | on `CoarseFano.lean` and `SheetColour.lean`: **the twists' Fano plane is the coarse plaquette's**. Computation (`even_card`, `line_iff_sum`, `unit_mul_iff_sum`, `colourVec_inj`, `colourVec_onto`, `exchange_third`, by `decide +kernel`); Identification (`colour_line`, `exchange_line`, `test_line`: the two Fano planes joined as incidence structures by planes of `ℤ⁴`, no identity of weights); Theorem (`xsheetTwist_plane`, `mulTwist_plane`). `line_iff_sum`, `unit_mul_iff_sum`, `colour_line`, `exchange_line`, `exchange_third`, `test_line`; Computation (`kappa_pair`, `matching_kappa`, `exchange_kappa`: of the three exchanges of the sheet's colour only the one through `ℓ` lands in odd 't Hooft intersection). The tests of its header (`scratch_vortex_letter/ell_*`): the exchange through `ℓ` fails for `Q8`, `2T`, `Δ(27)`, holds with equality for `ℤ₂`, `ℤ₃`; red equals anti-red; a forward tilt splits them only where it cuts the sheet's colour. Not on a route |
| `YMGap/TwistMirror.lean` | on `SheetColour.lean`: **the mirror: red with red is red with anti-red**. Theorem. `star_twTrace` (for a Hermitian kernel the conjugate of a twisted trace is the trace with the inverse twist: the circle run backwards), `twTrace_neg`, `gtwHeat_sheet`, `gtwHeat_star`, `xtwistZ_colour_neg` (the colour `zᵏ` and `z⁻ᵏ` give the same torus with the sheet's colour, every torus with four periods, every `β ≥ 0`), `red_eq_antired`, `colourExchangeAt_inv`. Not on a route |
| `YMGap/BlockRoute.lean` | on `TimeDefectRoute.lean`: **the time-defect route along the submission's own blocks**. Theorem (`p_mul_le`, `block_iterate`, `defect_wind_le`, `sliceRatio_of_block`); Conjecture (`FamilyBlockDefect`, open). `p_mul_le`, `block_iterate`, `defect_wind_le`, `blockConcentrates`, `sliceRatio_of_block`, `side_eq_blocks`. Doors `jointExistenceWithGap_of_blockDefect`, `jointExistenceWithGap_of_blockDefect_byDefect`, `jointExistenceWithGap_of_blockDefect_thermal`; open: `BlockRoute.FamilyBlockDefect` with `SliceTransferBridge`, `ThermalByDefect` or `ThermalVanishes` (all hypothesis) |
| `YMGap/CubicRoute.lean` | on `TimeDefectRoute.lean` and `CubicClock.lean`: **the cubic start to the terminal, and the pole on their kernel**. Theorem (`sliceRatio_of_defect`, `sliceRatio_of_pole`, `cubicStart_iff_wilson`, `sliceRatio_of_cubicStart`, `ownPeriodDefectVanishes_of_cubicStart`); Conjecture (`FamilyCubicStart`, `WilsonCubicStart`, open). `sliceRatio_of_pole`, `cubicExtension_of_time`, `cubicStart_iff_wilson`, `sliceRatio_of_cubicStart`, `familySliceGapInput_of_cubicStart`, `defect_own_period_le`. Doors `jointExistenceWithGap_of_cubicStart`, `jointExistenceWithGap_of_cubicStart_byDefect`, `jointExistenceWithGap_of_cubicStart_thermal`; open: `CubicRoute.FamilyCubicStart` with `SliceTransferBridge`, `ThermalByDefect` or `ThermalVanishes` (all hypothesis). PLAN row A4ᶜ (corrected 2026-11-18): these dyadic doors are vacuous for every family their builders can produce (their `AsDivisors`); the one-lattice statements stand |
| `YMGap/GapCertificate.lean` | on `PhaseGap.lean`, `RicciFlow.lean`, `SpectralTriple.lean`, `KreinPencil.lean` and `LatticeClasses.lean`: **certificates: the photon's payment, the Bochner form, the commutator sum rule, the spectral triple**. Theorem (`certificate_identity`, `poincare_identity`, `gapForm_identity`, `sum_sq_second_ge`, `gapAbove_iff_gapForm`, `constructedCertificate_iff`); Computation (`level167_two_polePaid`, on the `decide +kernel` certificate `cert167_entry` of `LatticeClasses.lean`); Reading (the constant `g₋` in the role of a Ricci curvature, not shown); Conjecture (`ConstructedCertificate`, `ConstructedPolePaid`, open). `polePaid_of_certificate`, `level167_two_word_poincare`, `poincare_identity`, `Bochner.gapForm`, `sum_sq_second`, `constructedBlockContraction_iff_polePaid`. Doors `jointExistenceWithGap_of_certificate`, `jointExistenceWithGap_of_polePaid`; open: `GapCertificate.ConstructedCertificate` (equivalent to `OneScaleGap`), `GapCertificate.ConstructedPolePaid` (equivalent to `ConstructedBlockContraction`), both hypothesis |
| `YMGap/HolonomyTrace.lean` | on `TraceConcentration.lean`: **the holonomy trace: a confined partition function gives a gap**. Theorem (`mode_factor`, `confined_le_exp`, `p_le_of_dominated`, `ratio_le_of_dominated`); Conjecture (`Dominated`, not proved for any transfer operator of the Wilson theory). `confined_le_exp`, `s_le_of_dominated`, `p_le_of_dominated`, `ratio_pow_le_of_dominated`, `ratio_le_max_letter`, `ratio_le_z_one`. On a route (15 of 20 theorems used by a door's proof) |
| `YMGap/LevelLatticeTransfer.lean` | on `ConstructedTransfer.lean`: **the continuum transfer on lattice approximants of one's choice**. Theorem (`tendsto_grid_of`, `mesh_step_of_approximants`). `tendsto_grid_of`, `mesh_step_of_approximants`. On a route (2 of 2 theorems used by a door's proof) |
| `YMGap/OpeningTrace.lean` | on `TraceDoublingFour.lean`: **the trace route opened by one direction: the time defect on the diagonal**. Theorem (`diag_iterate`, `gap_of_timeDefect`, `mixed_symm`, `delta_le_sum`, `timeDefectSmall_of_delta`); Conjecture (`DiagonalGrowth`, `TimeDefectSmall`, the open inputs). `diag_iterate`, `gap_of_timeDefect`, `two_mul_B_le_sum`, `transverseGrowth_of_pairGrowth`, `timeConcentrates_of_positivity`, `timeDefectSmall_of_delta`. On a route (4 of 19 theorems used by a door's proof) |
| `YMGap/OpeningTraceWilson.lean` | on `OpeningTrace.lean` and `SliceDoubling.lean`: **the time-defect route on their Wilson kernel**. Theorem (`timeConcentrates`, `wilson_defect_iterate`, `wilson_gap`, `timeDefectSmall_of_strong`, `wilson_gap_strong`); Conjecture (`WilsonDiagonalGrowth`, `WilsonTimeDefectSmall` beyond strong coupling of one box, open). `wilsonD`, `timeConcentrates`, `wilson_defect_iterate`, `wilson_gap`, `timeDefectSmall_of_strong`, `wilson_gap_strong`. On a route (3 of 6 theorems used by a door's proof) |
| `YMGap/ReferenceCoupling.lean` | on `ReferenceLevel.lean` (and their `YM.Spec.Closed`, `YM.Shoot.Race`): **how large the reference coupling is**. Theorem (`smallField_fails`, `exp_exp_gt`, `Bar.value_gt`, `calibrated_bar_gt`, `final_bar_gt`, `referenceGapAbove_of_referenceGap`); Conjecture (`ReferenceGapAbove`, open). `smallField_fails`, `Bar.value_gt`, `final_bar_gt`, `referenceGapAbove_of_referenceGap`, `constructedUniformClustering_of_referenceAbove`. Doors `jointExistenceWithGap_of_descentAbove`, `jointExistenceWithGap_of_referenceAbove`; open: `ReferenceGapAbove` with `ConditionalInput` and `ProjectedInputRef`, or with `ReferenceBridge` (all hypothesis) |
| `YMGap/SurfaceGravity.lean` | on `KerrOrbits.lean`, `HorizonFlip.lean` and `TimeDefectRoute.lean` (and their `YM.Mink.Boost`): **the surface gravity of the hole of two eigenvalues: the dilation between the horizons**. Theorem (`kappa_ratio`, `gap_eq_log_dilation`, `velocity_sq_add_spin_sq`, `defect_double`, `velocitySq_nonpos_iff_ramanujan`, `familySliceGapInput_iff_velocity`); Identification (`double_ratio_velocity`, `fold_velocity`, `velocity_walk_angle`: the same number elsewhere in the folder); Reading (the surface gravities and the boost on two eigenvalues: formulas with these symbols, no metric, not a boost of the transfer step); Conjecture (`FamilySliceVelocityInput`, open). `gap_eq_log_dilation`, `defect_double`, `velocity_walk_angle`, `boost_lightcone`, `velocity_boosted`, `sliceRatio_iff_sliceVelocity`. Door `jointExistenceWithGap_of_surfaceGravity`; open: `SurfaceGravity.FamilySliceVelocityInput` (equivalent to `FamilySliceGapInput`) with `SliceTransferBridge` (both hypothesis) |
| `YMGap/TraceCountable.lean` | on `TraceFamily.lean`: **concentration of a trace with countably many eigenvalues**. Theorem (`CSpectrum.p_nonneg`, `CSpectrum.p_double_le`, `CSpectrum.ratio_pow_le`, `positivity_of_ctraces`, `gap_of_ctraces`). `CSpectrum.summable_pow`, `CSpectrum.p_double_le`, `CSpectrum.ratio_pow_le`, `CSpectrum.Z_zero_cases`, `positivity_of_ctraces`, `gap_of_ctraces`. Not on a route |
| `YMGap/TraceDoublingFour.lean` | on `TraceDoubling.lean`: **the doubling criterion in any number of directions**. Theorem (`box_double`, `delta_double`, `delta_iterate`, `gap_of_delta`, `D_le_delta`). `B_insert_last`, `box_double`, `delta_double`, `delta_iterate`, `gap_of_delta`, `delta_double_four`. On a route (20 of 33 theorems used by a door's proof) |
| `YMGap/TraceFamily.lean` | on `TraceConcentration.lean`: **a partition function that is a trace in both directions**. Theorem (`positivity_of_concentrates`, `positivity_of_traces`, `ratio_le_of_delta`, `gap_of_traces`). `positivity_of_concentrates`, `positivity_of_traces`, `ratio_le_of_delta`, `gap_of_concentrates`, `gap_of_traces`. Not on a route |
| `YMGap/GoldenCurve.lean` | on `FrobeniusPoints.lean` and `Flip167.lean`: **the golden plane at 167 as the Frobenius of a genus-two curve**. Computation (`points_two`, `points_four`, `points_three`, `points_nine`, `euler_two`, `euler_three`, `sumTwo_eq`, `prodTwo_eq`, by `decide +kernel`); Theorem (`walk_two_frobenius`, `walk_three_frobenius`, `golden_weil`); Identification, by data (the Euler factors at 2 and 3 are LMFDB's for `27889.a.27889.1`); Imported, not proved (Eichler–Shimura for the Jacobian; Weil's characteristic equation and bound). `points_two`, `euler_two`, `euler_three`, `walk_two_frobenius`, `walk_three_frobenius`, `golden_weil`. Not on a route |
| `YMGap/HalfStepLetters.lean` | on `HurwitzOrder.lean`: **the letters of the half-step weight on `SU(2)`, by spin**. Theorem (`symTr_eq_hsum`, `symTr_scale`, `symTr_two`, `letter_values`); Computation (`counts`, `low_spins`, `spin_three`, …, `spin_seven`, `odd_spins`, `sum_zero`, `ramanujan_checked`, by `decide +kernel`); Identification, by receipt (each `heckeTr n p` is `24` times the sum of LMFDB's `a_p` at level 2, weight `n + 2`); Imported, not proved (Eichler, Jacquet–Langlands: the sums are Hecke traces; Deligne's bound). `symTr_eq_hsum`, `low_spins`, `spin_three`, `spin_seven`, `sum_zero`, `letter_values`. Not on a route |
| `YMGap/HorizonFlip.lean` | on `WilsonPencil.lean`, `PlaquetteLetter.lean`, `SecondDifference.lean` and `HeckeStep.lean` (and their `YM.Slice.Mirror`): **the flip `r ↦ 2M − r` as the reflection through a link**. Theorem (`horizon_flip`, `flip_is_level`, `two_mul_horizon`, `horizon_eq_gap`, `gapAbove_half_iff_horizon`, `gapAbove_iff_foldHorizon`, `gapAbove_of_heckeStep`, `inv_le_spin_sq`, `loopTr_rev`, `real_horizon_iff`); Computation (`shell_counts`, `shell_eight_eq_two_mul`, `shell_quartic_sums`, by `decide`); Identification, not proved (the thesis's lepton horizons, `muon_horizons`, `tau_horizons`; the flip as the reflection of reflection positivity for a physical reason); the gap statements restate the open gap inequality at particular `κ` and do not prove it. `horizon_flip`, `flip_is_level`, `gapAbove_half_iff_horizon`, `gapAbove_iff_foldHorizon`, `inv_le_spin_sq`, `loopTr_rev`. Not on a route |
| `YMGap/HurwitzOrder.lean` | on `QuaternionLadder.lean` and `LatticeClasses.lean`: **the Hurwitz order with its product: units, half-steps by trace, Hasse's argument**. Theorem (`double_mul`, `mul_assoc`, `norm_mul`, `conj_mul`, `norm_sub_one`, `hasse_iff`, `tr_sq_le`, `defect_eq`, `halfSteps_three_oneClass`); Computation (`length_one`, `units_orders`, `count_one`, `count_two`, `count_three`, `mean_ladder`, by `decide +kernel`); Imported, not proved (Eichler–Shimura: the eigenvalues of the walk at 167 as Frobenius traces). `double_mul`, `norm_mul`, `units_orders`, `count_two`, `mean_ladder`, `hasse_iff`. Not on a route |
| `YMGap/Ramanujan167a.lean` | on `LatticeClasses.lean`: **the bound of Ramanujan at level 167 for the norms 5 to 43** (generated by `scripts/ramanujan167.sage`). Computation (the tables' `brandt167q5_ward`, `brandt167q5_balance`, … and the certificates `cert167q5_entry`, …, `cert167q43_entry`, by `decide +kernel`); Theorem (`level167q5_ramanujan`, …, `level167q43_ramanujan`, by `HalfStepFamily.ramanujan_of_certificate`); Identification, not in Lean (the tables as Sage's `BrandtModule(167).hecke_matrix(q)`); Imported, not proved (Deligne with Jacquet–Langlands for all primes). `level167q5_ramanujan`, `level167q7_ramanujan`, `level167q13_ramanujan`, `level167q43_ramanujan`, `cert167q5_entry`, `brandt167q5_ward`. Not on a route |
| `YMGap/Ramanujan167b.lean` | on `LatticeClasses.lean`: **the bound of Ramanujan at level 167 for the norms 47 to 97** (generated by `scripts/ramanujan167.sage`). Computation (the tables' `ward` and `balance` and the certificates `cert167q47_entry`, …, `cert167q97_entry`, by `decide +kernel`); Theorem (`level167q47_ramanujan`, …, `level167q97_ramanujan`, by `HalfStepFamily.ramanujan_of_certificate`); Identification, not in Lean (the tables as Sage's Brandt matrices); Imported, not proved (Deligne with Jacquet–Langlands for all primes). `level167q47_ramanujan`, `level167q53_ramanujan`, `level167q83_ramanujan`, `level167q97_ramanujan`, `cert167q47_entry`, `cert167q97_entry`. Not on a route |
| `YMGap/TriangleHodge.lean` | on `HodgeIndex.lean` and `TriangleLattice.lean`: **the Hodge index of the transfer form and of the triangle's lattice**. Theorem (`hasIndex_of_isometry`, `hasIndex_iff_isometry`, `star7_hodgeHyp`, `hodgeHyp_of_oneNeg`, `starN_hodgeHyp`, `starN_neg_iff`, `starIsometry_of_hasIndex`, `familyIsometry_iff_familyHodge`, `familyStarIsometry_iff_familyHodge`); Identification, proved (`hasIndex_iff_hodgeHyp`: the transfer form's index is rh-lean's `HodgeHyp` with the top state as the ample class); Conjecture (`FamilyIsometry`, `FamilyStarIsometry`, each equivalent to the open `FamilyHodge`, so the doors restate line A's input). `hasIndex_iff_hodgeHyp`, `hasIndex_iff_isometry`, `starN_neg_iff`, `starIsometry_of_hasIndex`, `familyStarIsometry_iff_familyHodge`. Doors: `jointExistenceWithGap_of_isometry` (assumes `FamilyIsometry`, `FamilyPeriodDefect`) and `jointExistenceWithGap_of_starIsometry` (assumes `FamilyPeriodDefect`, `FamilyStarIsometry`); all three hypotheses are open |
| `YMGap/TriangleLattice.lean` | on `LadderGap.lean` and `E8Paths.lean`: **the triangle makes the lattice: the ladders merged**. Theorem (`pathForm_eq`, `starForm_eq`, `star_23n`, `star_posDef`, `star_affine_null`, `star_lorentzian`, `e8_star`, `e10_hodge`, `e10_ample`, `code_klein`); Imported, not proved (Hurwitz's theorem and `GL(3, 2) ≅ PSL(2, 7)` for the 168; only the arithmetic is here); Reading (the rung of dimension `D` as the triangle `(2, 3, D − 3)`). `starForm_eq`, `star_23n`, `star_posDef`, `star_lorentzian`, `e8_star`, `e10_hodge`. On a route (5 of its 24 theorems are used by a door's proof: `pathForm_eq`, `pathSquares_nonneg`, `arm_end`, `starForm_eq`, `star_23n`) |
| `YMGap/SevenNonzero.lean` | on `SphereOrient.lean`, `SphereValue.lean` and `SevenTerm.lean`: **the coefficient of order seven is not zero**. Theorem (`hol_revW`, `trW_revW`, `ret_hol_eq`, `prod_ret_eq`, `sphere_integral`, `sphere_integral_self`, `found_integral`, `term_closed_of`, `coefficient_eq_of`, `coefficient_ne_zero_su`, `coefficient_eq_su2`, `coefficient_eq_u`, `coarse_loop_seven_su`, `coarse_loop_seven_su2`, `coarse_loop_seven_u`); Computation (`signs_eight_nodup`, by `decide +kernel`, on top of the kernel-checked sphere certificates of `SphereCerts.lean`). `prod_ret_eq`, `sphere_integral`, `coefficient_eq_of`, `coefficient_ne_zero_su`, `coarse_loop_seven_su2`, `coarse_loop_seven_u`. Not on a route |
| `YMGap/SevenUniform.lean` | on `SevenNonzero.lean` (and their `YM.Push.ABSOLUTE_SUMS.Animals`): **the term of order seven with a constant uniform in the volume**. Theorem (`cl_cl`, `sdiff_cl_subset_Q`, `cl_union`, `sum_regroup`, `card_linked_le`, `integral_mul_ignores`, `integral_split`, `ratio_bound`, `abs_tilt_sub_term_le_uniform`, `card_touch_le`, `card_adj_le`, `coarse_seven_term_uniform`, `coarse_loop_seven_uniform_su`, `coarse_loop_seven_uniform_su2`, `coarse_loop_seven_uniform_u`), with the count of linked sets from their `YM.Push.AbsoluteSums.Animals.animals`; the constants are uniform, not sharp. `sum_regroup`, `card_linked_le`, `ratio_bound`, `abs_tilt_sub_term_le_uniform`, `coarse_seven_term_uniform`, `coarse_loop_seven_uniform_su`. Not on a route |
| `YMGap/SevenTree.lean` | on `SevenUniform.lean`: **the term of order seven, uniform in the volume, by the cluster induction** (sharper constants than `SevenUniform`). Theorem (`tree_bound`: the tree inequality for a set function that grows with the set, by removing one touching plaquette at a time; `linkedX_erase`, `linkedX_insert`). Another session's work in progress on 2026-11-18: not yet in the Lean reading of `dag/`, so no status |

## What `YMGap/MassGap.lean` proves

- `WightmanTheory.HasMassGap Δ`: `0 < Δ` and the energy–momentum projection of `{p ≠ 0, p² < Δ²}` is zero.
- `EnergyMomentumMeasure.projection_eq_zero_iff_diagonal`: a region has zero projection iff every state's diagonal
  measure gives it mass zero.
- `HasMassGap.mono`: a gap is a gap at every smaller positive value.
- `HasMassGap.energy`: with the spectrum condition (`W0`), the projection of `{p ≠ 0, time p < Δ}` is zero, which
  is `σ(H) ⊂ {0} ∪ [Δ, ∞)`.
- `JointExistenceWithGap` and `JointExistenceWithGap.toJointExistence`.

## What `YMGap/PhaseUniqueness.lean` proves

The assessment's §6.2 remark ("a short calculation shows ∫|S^ξ(A) − S^mix(A)|² dν = 0. Continuity and full support
would then identify every component"), against the public fields `mixture`, `characterContinuity`, `fullSupport`
and `normalized`.

- `eq_integral_of_integral_conj_mul_eq`: on a compact space with a probability measure of full support, a continuous
  complex `f` with `∫ conj f · f = conj (∫ f) · ∫ f` equals its mean everywhere.
- `Hierarchy.phase_eq_mixed`: given a squaring sequence for a word (correlations tending, in every phase and
  boundedly, to `conj S^ξ · S^ξ`) along which the mixed state clusters, `S^ξ = S^mix` for that word and every `ξ`.
- `Hierarchy.phases_agree`: if that holds for every word, any two characters have the same correlations.

The two hypotheses are not proved for the submission's hierarchy. The conjugate word is not in the public
specification, so the squaring sequence is a hypothesis; clustering of the mixed state is open.

## What `YMGap/WilsonLoop.lean` and `YMGap/WilsonLaw.lean` prove

Their observables are local (a fixed finite stencil per insertion), so a Wilson loop of fixed physical size is not
among them. These files define it on their configurations and prove what holds at every coupling.

- `holonomy_gaugeAct`: along a path from `a` to `b`, the holonomy transforms to `t a * holonomy U γ * (t b)⁻¹` under
  the gauge transformation of their `WilsonRegularity.invariant`.
- `wilsonLoop_gaugeAct`: the Wilson loop of a closed path is gauge invariant.
- `norm_wilsonLoop_le_one`: it has norm at most one.
- `holonomy_square`, `wilsonEnergy_eq_sum_wilsonLoop`: the elementary square has holonomy `plaquette`, and their
  `wilsonEnergy` is `Σ (1 − Re W(square))`; `wilsonEnergy_nonneg`, `wilsonEnergy_le`: it lies in
  `[0, 2 · (number of plaquettes)]`.
- `isProbabilityMeasure_wilsonLaw`: their `wilsonLaw g l β haar` is a probability measure at every real `β`, for a
  probability `haar`; `wilsonLaw_zero`: at `β = 0` it is the product measure.
- `integrable_wilsonLoop`, `norm_integral_wilsonLoop_le_one`: the expectation of a Wilson loop exists and has norm at
  most one.

Not proved: any decay of the expectation with the loop (perimeter bound, area law), gauge invariance of the law, a
continuum limit of loops.

## What `YMGap/ZeroCoupling.lean` proves

At β = 0 their law is the product measure, and the β = 0 forms of a mass gap and of an area law are exact.

- `integral_mul_of_disjoint_links`: two observables that read disjoint sets of links are uncorrelated. The
  correlation length is zero.
- `integral_wilsonLoop_pi_eq_zero`: for a `haar` of mean zero (`HaarMeanZero`: every entry of the defining
  representation integrates to zero), a Wilson loop that runs along some link exactly once has expectation zero.
- `integral_wilsonLoop_square_eq_zero`: in particular the elementary square, on a lattice of side at least two.

`HaarMeanZero` is a hypothesis. It holds for normalised Haar measure when the defining representation has no
invariant vector; that is not proved here and does not follow from the public `GaugeGroup.IsSimple`. Nothing is
proved for β ≠ 0.

## Reflection positivity

Reflection positivity is what gives a lattice measure a transfer operator. For the Wilson action it is a theorem of
Osterwalder and Seiler; the submission uses it internally and it is not in the public specification.

Proved (`ReflectionPositivity.lean`):

- `integral_mul_conj_reflected`: on `X₀ × X₁ × X₁` with measure `ν₀ ⊗ ν₁ ⊗ ν₁`,
  `∫ f(x₀, x₁) · conj f(x₀, x₂) = ∫ ‖∫ f(x₀, ·)‖² dν₀`.
- `WilsonReflection.reflection_positive`: given a `WilsonReflection` (a splitting of the configurations into shared
  links and two halves exchanged by the reflection, carrying the product measure to `νShared ⊗ νHalf ⊗ νHalf` and
  writing `wilsonEnergy` as half energy plus reflected half energy), for every real β and every bounded measurable
  observable φ of the positive half, `∫ φ(positive) · conj φ(negative) d(wilsonLaw)` is a nonnegative real.

Proved (`TimeReflection.lean`), the first piece of that splitting:

- `reflectSite`, `reflectConfig`: the reflection `t ↦ −t`; spatial links are read at the reflected site, time links
  one step below it and inverted.
- `plaquette_reflect_spatial`, `plaquette_reflect_time`: what the reflection does to each plaquette.
- `wilsonEnergy_reflectConfig`: the Wilson energy is invariant under the reflection.

Proved, the rest of the splitting, on a lattice of side `2 L`:

- `LinkClasses.lean`: `reflectLink` and its involutivity; the time coordinate as a number and its values after
  reflection; `IsFixedLink` (spatial links in the hyperplanes `t = 0` and `t = L`) and `IsPosLink` (time links
  starting at `t < L`, spatial links at `0 < t < L`); `link_trichotomy`, `not_fixed_and_pos`,
  `not_pos_and_reflect_pos`: every link is shared, positive, or the reflection of a positive link, and exactly one
  of the three; `linkEquiv : shared ⊕ (positive ⊕ positive) ≃ links`.
- `ReflectionSplit.lean`: `measurePreserving_reflectionSplit`: the map
  `U ↦ (U on shared, U on positive, reflectConfig U on positive)` carries the product of `haar` over the links to the
  product of the three product measures, for a `haar` invariant under inversion.
- `HalfEnergy.lean`: `links_of_pos_or_fixed` (a shared or positive plaquette reads only shared and positive links);
  `halfEnergy` (the positive plaquettes plus half of the shared ones); `wilsonEnergy_eq_halfEnergy_add`;
  `wilsonReflection`, the assembled `WilsonReflection`.

**`reflection_positive_wilsonLaw`** (`HalfEnergy.lean`): on a lattice of even side, for a probability `haar`
invariant under inversion and every real β, if φ is a bounded measurable function of the shared and positive links,
then `∫ φ(U) · conj φ(reflected U) d(wilsonLaw)` is a nonnegative real number. No other hypothesis.

Not proved: that normalised Haar measure on the gauge group is invariant under inversion (true for a compact
group; here it is the instance argument `haar.IsInvInvariant`).

## Time correlators, Hankel positivity and the gap condition

A transfer operator `T` would give, for an observable `F` of the positive half, the correlator
`C(n) = ⟨Tⁿ F, F⟩`, with `⟨Tⁱ F, Tʲ F⟩ = C(i + j)`. On a finite torus translations move observables out of the half,
so `T` is not an operator on a fixed Hilbert space there. What is proved is the form-level content, for shifts that
fit in the half lattice. Throughout: a lattice of side `2 L`, a probability `haar` invariant under inversion, any
real β, and a bounded measurable `F` that reads only the links of the time slab `[0, a]` (`DependsOnSlab a F`).

Proved (`Translation.lean`):

- `wilsonEnergy_shiftConfig`, `integral_wilsonLaw_shiftConfig`: the Wilson energy and expectations under
  `wilsonLaw` are invariant under lattice translations (`integral_wilsonLaw_comp`: under any map preserving the
  product measure and the energy).
- `reflectConfig_shiftConfig`: reflecting a translated configuration is translating the reflected one by the
  reflected vector.

Proved (`HankelLattice.lean`):

- `reflection_positive_slab`: for an observable of the slab `[0, L]`, `∫ F(U) · conj F(reflected U)` is a
  nonnegative real.
- `timeCorrelator β haar F n = ∫ F(U shifted n steps in time) · conj F(reflected U)`, and
  `integral_shiftTime_mul_conj`: `∫ F(shift i) · conj F(shift j of reflected) = C(i + j)`.
- **`timeCorrelator_psd`**: for any finite family of shifts `n` with `a + nᵢ ≤ L` and any complex `x`,
  `Σᵢ Σⱼ xᵢ conj xⱼ C(nᵢ + nⱼ)` is a nonnegative real. `hankel_timeCorrelator_psd`: in particular the Hankel
  matrices `[C(i + j)]`, `i, j ≤ N`, `a + N ≤ L`, are positive semidefinite. `timeCorrelator_even_nonneg`:
  `C(2k) ≥ 0`.

Proved (`ChannelGap.lean`):

- `timeCorrelator_im_eq_zero`, `timeCorrelator_sq_le`: `C(i + j)` is real and `C(i + j)² ≤ C(2i) · C(2j)`.
- `HankelGapCondition β haar F a L r`, the gap of the channel of `F` at rate `r` per lattice step: for every family
  of shifts with `a + nᵢ + 1 ≤ L` and every complex `x`,
  `Σᵢ Σⱼ xᵢ conj xⱼ (C(nᵢ + nⱼ) − r² C(nᵢ + nⱼ + 2))` is a nonnegative real. In operator language
  `⟨u, (1 − r² T²) u⟩ ≥ 0` on the span of the time translates of `F`. Two steps, because the reflection is through
  a site hyperplane and makes `T²` positive, not `T`.
- `hankelGapCondition_zero`: at `r = 0` the condition is reflection positivity and holds.
  `HankelGapCondition.mono`: a gap at rate `r` is a gap at every smaller rate.
- **`HankelGapCondition.decay`**: under the condition, `|r|ⁿ · |C(n)| ≤ C(0)` for every `n = i + j` with
  `a + i ≤ L`, `a + j ≤ L` (`.step`, `.even_decay`: `r² C(2k+2) ≤ C(2k)`, `r^{2k} C(2k) ≤ C(0)`).
- `HankelGapCondition.thesis_form`: under the condition, the shifted Hankel form of the thesis's criterion, for the
  sequence `m ↦ C(2m)` with parameter `r²`, is nonnegative on every window that fits.
- `gap_iff_hankel_sq`: the thesis's `gap_iff_hankel` applied to `T²`. For a symmetric `T` on a finite-dimensional
  real inner product space, every eigenvalue of `T²` that `v` meets is at most `1/r²` iff that same form, with
  `⟪v, T^{2m} v⟫` in place of `C(2m)`, is nonnegative on every window.

**The condition does not fit the torus** (found and proved the same day, after the statements above were written).
`HankelGapCondition.correlator_zero_of_one_lt`: time is periodic, so `C(2L) = C(0)`; for an observable of the
time-zero hyperplane the window of the condition reaches `2L`, the decay gives `r^{2L} C(2L) ≤ C(0)`, and for
`r² > 1` that forces `C(0) = 0`. The correlator of a periodic lattice decays from both sides and turns back up past
the midpoint, so `⟨u, (1 − r² T²) u⟩ ≥ 0` with `r > 1` is not a property of the submission's finite lattice. The
implications above are correct as stated, but their hypothesis is not satisfiable there for `r² > 1`. The condition
is the right statement on a lattice with an open time direction, where the thesis's criterion makes it equivalent
to a spectral gap; that lattice is not in the public specification and is not built here. On the torus the
statement that holds is exponential clustering in the torus distance, which is the next section.

Not built: a transfer operator on a Hilbert space (it needs an infinite or open time direction).

## Strong coupling: exponential clustering, uniform in the volume

For small `|β|` the connected correlations of `wilsonLaw` decay exponentially, at a rate and with constants that do
not depend on the size of the lattice. This is the finite-volume content of a mass gap at strong coupling
(Osterwalder–Seiler). It is proved for every lattice size `l`, every probability `haar` (no invariance is used) and
either sign of `β`. Write `δ = e^{4|β|} − 1`.

**`time_clustering`** (`TimeClustering.lean`): if `A` is bounded by `cA` and reads only a finite set `X` of links
at time distance at least `m` from the hyperplane `t = 0` (distance on the torus), and `B` is bounded by `cB` and
reads only links based at time zero, then

    ‖⟨A B⟩ − ⟨A⟩⟨B⟩‖ ≤ 2 · cA · cB · (63 δ)ᵐ · (1 + 1/21)^(6 |X|).

**`timeCorrelator_connected_bound`**: for an observable `F` of finitely many spatial links `X₀` at time zero, and
`n < l`,

    ‖C(n) − ⟨F⟩ · conj ⟨F⟩‖ ≤ 2 · ‖F‖² · (63 δ)^min(n, l − n) · (1 + 1/21)^(6 |X₀|).

The bounds decay when `63 δ < 1`, that is `|β| < log(1 + 1/63) / 4 ≈ 3.9 · 10⁻³`. The exponent `min(n, l − n)`
is the torus distance. At `β = 0` the bound is zero at every nonzero distance.

How it is proved:

- `Activity.lean`: `exp(−β · wilsonEnergy) = const · Π_p boost`, with `1 ≤ boost ≤ e^{2|β|}`. The activity
  `boost − 1` is nonnegative for either sign of `β`. Because of that no estimate on ratios of partition functions is
  needed anywhere: removing a plaquette never increases the integral of the weight (`clusterNorm_erase_le`).
- `Replica.lean`, `Clustering.lean`: `⟨A B⟩ − ⟨A⟩⟨B⟩ = ½ ∫∫ (A(U) − A(U'))(B(U) − B(U')) · weight · weight / Z²`
  over two copies (`replica_integral`, `integral_wilsonLaw_eq_boost`); exchanging the copies on a set of links
  preserves the doubled product measure (`measurePreserving_swapOn`).
- `ClusterBound.lean`, `cluster_bound`: induction on the number of plaquettes. One plaquette touching the support of
  `A − A'` is removed at a time; its weight is `1 + (dw − 1)` with `0 ≤ dw − 1 ≤ δ`. The first term has one
  plaquette fewer on the support; the second gains `δ`, enlarges the support by four links and brings it at most
  one step closer. When no plaquette touches the support the integral vanishes by the partial swap
  (`integral_cluster_eq_zero`). The induction closes when `λ + δ θ^κ ≤ λ θ`, with `κ` the number of plaquettes
  meeting a plaquette. There are no polymers, no counting of connected sets and no convergence of a series.
- `covariance_bound` (`Clustering.lean`): the theorem for any potential `d` on the links that changes by at most one
  across a plaquette. The time distance on the torus is one such potential (`timeDist_plaq`); a spatial distance
  would be another.
- `PlaquetteCount.lean`: `κ ≤ 21`, and at most 6 plaquettes through a link. These are the true values in four
  dimensions (a link lies in two plaquettes for each of the three other axes; a plaquette shares a link with itself
  and five others through each of its four links). An earlier version had the crude counts 320 and 80; sharpening
  them (2026-11-15) enlarged the admissible `|β|` by a factor of about fifteen.

Not proved, and the limits of this result:

- It is a statement at small `|β|`, the strong-coupling end. The continuum limit of the submission is at large
  `β`. Nothing here bears on the mass gap of the continuum theory, and the constants give no control as `β` grows.
- The admissible range `|β| < 3.9 · 10⁻³` is still below the true radius of the strong-coupling expansion (the
  factor 3 in `63 = 3 · 21` and the one-plaquette-at-a-time recursion are not sharp).
- The prefactor grows exponentially in the number of links `A` reads. It is uniform in the volume for local
  observables, not for observables of a whole time slab.
- The passage from uniform clustering to a spectral gap in the infinite-volume limit is the next section.
- Clustering is proved in the time direction. The general theorem covers any direction; the spatial case is not
  written out.

## The gap in the infinite-volume limit, at strong coupling

Uniform clustering and reflection positivity together give the spectral gap of the transfer operator in the
infinite-volume limit, in the form of an inequality between correlators. Here the lattice has even side `2 L`, `haar`
is a probability measure invariant under inversion, `δ = e^{4|β|} − 1` and `λ = 63 δ`.

The argument (`SpectralGap.lean`):

- Reflection positivity makes the even correlators `sₙ = C(2n) = ⟨Tⁿ G, Tⁿ G⟩` log-convex, `sₙ₊₁² ≤ sₙ sₙ₊₂`
  (`timeCorrelator_sq_le`), so the ratios `sₙ₊₁ / sₙ` do not decrease and `s₁^{k+1} ≤ s_{k+1} · s₀ᵏ`
  (`logConvex_ratio`, `logConvex_pow`).
- Clustering bounds `s_{k+1}` for a mean-zero local observable `G` of a slab `[0, a]`
  (`timeCorrelator_meanZero_bound`, from `time_clustering_slab` in `SlabClustering.lean`).
- **`timeCorrelator_pow_le`**, the finite-volume form of the gap: for a window `k + 1` that fits in the lattice,
  `C(2)^{k+1} ≤ 2 ‖G‖² · λ^{min(2(k+1), l − a − 2(k+1)) − a} · (1 + 1/21)^{6 |X₀|} · C(0)ᵏ`. The constants do not
  depend on the lattice.
- `le_mul_of_pow_bound`: if `c₂ᴺ ≤ K μ^{N − s} c₀^{N − 1}` for all large `N`, then `c₂ ≤ μ c₀`.

**`gap_in_limit`**: take lattices of sides `2 L k` with `L k → ∞` and `λ ≤ 1`. On each lattice take an observable
`G k` of mean zero, bounded by `c`, reading at most `M` links, all in the time slab `[0, a]`. If along the sequence
`C(0) → c₀` and `C(2) → c₂`, then

    c₂ ≤ λ² · c₀.

`C(0) = ⟨G, G⟩` and `C(2) = ⟨T G, T G⟩` in the reflection inner product, so this is `‖T G‖ ≤ λ ‖G‖` in the limit,
for local vectors orthogonal to the vacuum: a mass gap of at least `−log λ` per lattice step.

**`hankel_gap_in_limit`** (`HankelLimit.lean`): if `C(t) → cor t` for every `t`, then for every family of shifts `n`
and every complex `x`,

    Re Σᵢ Σⱼ xᵢ conj xⱼ cor(nᵢ + nⱼ + 2) ≤ λ² · Re Σᵢ Σⱼ xᵢ conj xⱼ cor(nᵢ + nⱼ).

With `r = 1/λ` this is the Hankel gap condition `⟨u, (1 − r² T²) u⟩ ≥ 0` of `ChannelGap.lean` for the limiting
correlator, on all combinations `u = Σ xᵢ T^{nᵢ} G`. The periodic lattice cannot satisfy it for `r > 1`; the limit
does. It follows from `gap_in_limit` applied to `u`, whose correlators are the Hankel sums (`timeCorrelator_comb`).

Not proved, and the limits of this result:

- These two theorems are stated for any sequence of lattices and observables along which the correlators converge.
  That the expectation of every local observable does converge is the next section.
- The Hilbert space and the operator `T` are built in the last section, channel by channel.
- The thesis's `gap_iff_hankel` is for a finite-dimensional symmetric `T`. The inequality proved here is the
  limiting form of its hypothesis; the restatement in the thesis's exact form (even shifts, powers of `r` absorbed
  into `x`, as in `HankelGapCondition.thesis_form`) is not written out for the limit, and its conclusion about
  eigenvalues is not transported to the infinite-dimensional limit.
- Strong coupling only: `|β| < 3.9 · 10⁻³`. The submission's continuum limit is at large `β`, and nothing here
  reaches it.
- The observables are functions of finitely many links in a time slab; gauge invariance plays no role and is not
  used.

## The infinite-volume limit exists and is unique, at strong coupling

Fix a bounded measurable observable `a` of the links of a box `[0, R₀)⁴`. It can be read in the lattice of every
side (`placed l R₀ 0 a`); `torusMean β haar R₀ a l` is its expectation under `wilsonLaw g l β haar`. With
`λ = 63 (e^{4|β|} − 1)`, for every probability `haar`:

- **`torusMean_sub_le`**: for lattices of sides `l, l' ≥ R₀ + 2m`,
  `‖⟨a⟩_l − ⟨a⟩_{l'}‖ ≤ 4 ‖a‖ λ^{m−1} (1 + 1/21)^{6 · #links of the box}`.
- **`exists_infiniteVolume_limit`**: for `λ < 1` the limit `ω(a) = lim_{l → ∞} ⟨a⟩_l` exists. The limit is over all
  lattice sizes, so every sequence of lattices whose sides tend to infinity gives the same value.
- **`torusMean_sub_limit_le`**: `‖⟨a⟩_l − ω(a)‖ ≤ 4 ‖a‖ λ^{m−1} (1 + 1/21)^{6 · #links}` for `l ≥ R₀ + 2m`: the
  convergence is exponential in the side of the lattice.

How it is proved:

- `ClusterBound.lean`, `cluster_bound_weighted`: the cluster induction with the second observable dominated by a
  bounded nonnegative weight, the bound being in terms of the integral of that weight. With a constant weight it is
  the earlier `cluster_bound`.
- `VolumeComparison.lean`, `gibbsMean_sub_le`: for sets of plaquettes `Q ⊆ Q'` and an observable at distance `m`
  from the plaquettes of `Q' \ Q`, `‖⟨A⟩_{Q'} − ⟨A⟩_Q‖ ≤ 2 ‖A‖ λᵐ θ^…`. In two copies the difference is
  `∫∫ (A(U) − A(U')) · weight_{Q' \ Q}(U) · weight_Q(U) weight_Q(U') / (Z_{Q'} Z_Q)`, which is the weighted estimate
  with the weight of `Q' \ Q` in the first copy. No ratio of partition functions is estimated.
- `BoxPotential.lean`: the depth of a site in the box `[0, R)⁴` of a torus of side at least `R`; it changes by at
  most one across a plaquette, including across the wrap of the torus (`boxPot_plaq`), and the plaquettes outside
  the interior of the box sit at potential zero.
- `BoxEmbedding.lean`: the marginal of a product measure on a subfamily of coordinates
  (`measurePreserving_comp_of_injective`); an interior plaquette has the same weight in two lattices for
  configurations that agree on the box (`boost_castSite`); hence the expectation over the interior plaquettes of an
  observable of the box is the same number in both (`gibbsMean_interior_cast`).
- `InfiniteVolume.lean`: move the observable `m` steps along every axis, by translation invariance, so that it sits
  at depth `m` in the box `[0, R₀ + 2m)⁴`; in each lattice remove the plaquettes outside the interior of the box;
  what is left is common to the two lattices.

Not proved, and the limits of this result:

- Uniqueness is among the periodic lattices of the submission: all sizes give one limit. Other boundary conditions
  are not treated, so this is not uniqueness of the Gibbs state in the sense of Dobrushin, Lanford and Ruelle.
- The limit is a number for each observable. The state as a functional on an algebra of local observables, its
  positivity and its invariance are not packaged.
- Strong coupling only, `|β| < 3.9 · 10⁻³`. The submission's uniqueness question is at weak coupling, along its
  continuum sequence, and is untouched.

## The infinite-volume limit has a mass gap, at strong coupling

The last two sections join (`LimitGap.lean`). The time correlator of an observable of a box is itself the
expectation of an observable of a larger box, so it converges; the gap inequality then holds for the limit with no
hypothesis of convergence.

- `timeCorrelator_placed`: for `F = placed l R₀ 0 a`, `C_F(t) = torusMean β haar (2 R₀ + t + 1) (corObs R₀ t a) l`,
  where `corObs` is the forward copy times the conjugate of the reflected copy, written in the coordinates of the
  box `[0, 2 R₀ + t + 1)⁴` after a translation by `R₀` in time. `integral_placed_reflect`: likewise for the
  expectation of the reflected observable. The identities hold in the lattice of every side.
- `timeCorrelator_sub_const`: `C_{F − ⟨F⟩}(t) = C_F(t) − ⟨F⟩ · conj ⟨F reflected⟩`.

**`limit_has_gap`**: let `haar` be a probability measure invariant under inversion, `λ = 63 (e^{4|β|} − 1) < 1`,
and `a` a bounded measurable observable of the links of a box `[0, R₀)⁴`. There is `cor : ℕ → ℂ` such that, along
the lattices of even side, the time correlator of `a − ⟨a⟩` at separation `t` converges to `cor t` for every `t`,
and for every family of shifts `n` and every complex `x`

    Re Σᵢ Σⱼ xᵢ conj xⱼ cor(nᵢ + nⱼ + 2) ≤ λ² · Re Σᵢ Σⱼ xᵢ conj xⱼ cor(nᵢ + nⱼ).

In operator language: on the vectors `u = Σ xᵢ T^{nᵢ} (a − ⟨a⟩)` of the limit, `⟨T u, T u⟩ ≤ λ² ⟨u, u⟩`, a mass gap
of at least `−log λ` per lattice step. There is no remaining hypothesis: the statement is about the submission's
`wilsonLaw` on its own lattices, for every gauge group of its `GaugeGroup` type whose `haar` is a probability
measure invariant under inversion.

Not proved, and the limits of this result:

- Strong coupling only, `|β| < 3.9 · 10⁻³`. The continuum limit of the submission is at large `β`. This is the
  classical strong-coupling mass gap of lattice gauge theory (Osterwalder and Seiler), in a small range of `β`, and
  it says nothing about the gap of the continuum theory.
- The limit along even sides only is used for the correlators (the reflection needs an even side); the expectations
  themselves converge along all sides.
- The Hilbert space and the operator `T` are built in the next section, channel by channel.
- Observables are functions of finitely many links; gauge invariance is not used and not needed.
- `haar.IsInvInvariant` is a hypothesis; it holds for Haar measure on a compact group and is not proved from the
  submission's `GaugeGroup`.

## The transfer operator of the limit, as an operator on a Hilbert space

The Hankel inequalities are turned into an operator.

**`exists_moment_operator`** (`MomentOperator.lean`, Mathlib only). Let `c` be a real sequence and `L` the linear
functional on real polynomials with `L(Xⁿ) = c n`. If `L(p²) ≥ 0` and `L((X p)²) ≤ λ² L(p²)` for every polynomial
`p` (in coefficients: `Σ pᵢ pⱼ c(i + j) ≥ 0` and `Σ pᵢ pⱼ c(i + j + 2) ≤ λ² Σ pᵢ pⱼ c(i + j)`), then there are a
real Hilbert space `H`, a vector `v` and a bounded operator `T` with

    T self-adjoint,   ‖T‖ ≤ λ,   |s| ≤ λ for every s in the spectrum of T,   ⟪Tᵐ v, Tⁿ v⟫ = c(m + n).

`H` is the completion of the polynomials for the semi-inner product `⟪p, q⟫ = L(p q)`, `T` is multiplication by
`X`, and `v` is the polynomial `1`. This is the direction of the thesis's Hankel criterion that produces the
operator from the Hankel condition, without the restriction to finite dimension.

**`limit_channel_operator`** (`ChannelOperator.lean`). Let `haar` be a probability measure invariant under
inversion, `λ = 63 (e^{4|β|} − 1) < 1`, and `a` a bounded measurable observable of the links of a box. Let `cor t`
be the limit, along the lattices of even side, of the time correlator of `a − ⟨a⟩` at separation `t`. Then there
are a real Hilbert space `H`, a vector `v` and a bounded operator `T` on `H` with

    T self-adjoint,   ‖T‖ ≤ λ,   |s| ≤ λ for every s in the spectrum of T,   ⟪Tᵐ v, Tⁿ v⟫ = Re cor(m + n).

`H` is the closure of the span of the time translates of `a − ⟨a⟩` in the reflection inner product of the limit,
`v` is the class of `a − ⟨a⟩`, and `T` is translation by one step in time. Its spectrum lies in `[−λ, λ]`: every
state that `a` reaches is transferred with a factor of absolute value at most `λ`, an energy of at least `−log λ`
per lattice step above the vacuum. `hankel_psd_in_limit` supplies the positivity: the Hankel sums of the limiting
correlators are nonnegative, as limits of the reflection-positive finite-volume sums.

Not proved, and the limits of this result:

- The space is the cyclic space of one observable. A single Hilbert space carrying all observables at once, with one
  operator `T` and a vacuum vector, is not built. Each vector of the form `a − ⟨a⟩` of that larger space is the
  cyclic vector of its own channel, and the bound `λ` is the same in every channel; the bundling is not written.
- The Hilbert space is real, built from the real parts of the correlators (they are real in finite volume; that
  the limits are real is not separately stated).
- No spectral measure is produced: the statement is about the norm and the spectrum of `T`, not a representation
  `cor(n) = ∫ sⁿ dν(s)`.
- Strong coupling only, `|β| < 3.9 · 10⁻³`. Nothing here bears on the continuum limit of the submission, which is
  at large `β`.

## The terminal, reduced to three named inputs (2026-11-15)

Everything above is at small fixed `|β|`. The submission's sequence has `β → ∞`: its public
`WilsonRegularity.running` says `β / log(1/mesh)` tends to a positive slope. So none of the theorems above applies
along that sequence, and the terminal `JointExistenceWithGap` is as open as before. What changed is where the gap
is recorded: `Reduction.lean` states three inputs on the submission's public objects and proves the terminal from
them, and `Challenge.lean` leaves exactly those three open.

Definitions (`Reduction.lean`):

- `WilsonFamily.ClustersUniformly C Δ`: for two nonempty groups of insertions, of physical shapes `(M, η)` (each
  group within distance `M` of its centre, distinct sites at distance at least `η`), with centres at physical
  torus distance `d ≥ 2M + η`, the connected lattice expectation `⟨v w⟩ − ⟨v⟩⟨w⟩` of `C.finiteMoment` is at most
  `K · exp(−Δ d)`. `K` depends on the insertions and the shapes, not on the spacing or the volume. Required for
  all large volumes and, in each, all fine lattices.
- `Hierarchy.TimeClustersAt T s Δ`: the same for the continuum correlations `T.correlation s`, with the second
  group moved by `t ≥ 2M + η` in Euclidean time and the bound `K · exp(−Δ t)`.
- `Hierarchy.PhasesAgree T`: every phase has the correlations of the mixed state at separated points.
  `phasesAgree_of_squaring`: this follows from the hypotheses of `PhaseUniqueness.lean`.

The three inputs:

| Input | Kind | Statement |
|---|---|---|
| `ClusteringInput` | **physics; this is the open problem** | the submission's existence theorem, for a family `C` with `C.ClustersUniformly Δ` for some `Δ > 0` and hierarchies with `PhasesAgree` |
| `TransferInput` | analysis, not carried out | `T.Properties order` and `C.ClustersUniformly Δ` give `T.TimeClustersAt none Δ` |
| `SpectralInput` | analysis, not carried out | `T.Properties order` and `T.TimeClustersAt (some T.selected) Δ` give `T.theory.HasMassGap Δ` |

Proved, with no `sorry`:

- **`jointExistenceWithGap_of_inputs`**: `SpectralInput → TransferInput → ClusteringInput → JointExistenceWithGap`.
- `ClusteringInput.toJointExistence`: the clustering input contains the target the submission proves.
- `Hierarchy.TimeClustersAt.of_phasesAgree`, `.mono`.

`Challenge.lean` at that point had `clusteringInput`, `transferInput`, `spectralInput`, each `by sorry`, and
`jointExistenceWithGap` proved from them. The spectral one has since been reduced further (below); the file now
has `clusteringInput`, `transferInput`, `euclideanInput`.

Progress on the spectral input (2026-11-15, `GapSupport.lean`). The submission's `YM.Paley.supports` says: if
`F(p) = ∫ e^{i x(y) p} dμ(y)` on the real line and `F` is bounded and holomorphic on the upper half-plane, then `μ`
lives on `{x ≥ 0}`. Applied to `e^{−iΔz} F(z)` and `x − Δ` it gives **`YM.Paley.supports_above`**: if in addition
`‖F z‖ ≤ C e^{−Δ · Im z}` on the upper half-plane, then `μ` lives on `{x ≥ Δ}`. With `x` the energy and `μ` the
spectral measure of a vector, exponential decay at rate `Δ` in Euclidean time puts the spectrum above `Δ`. This is
the Paley–Wiener step of `SpectralInput`. Not done: producing that bounded holomorphic function, for the vectors of
the reconstructed theory, from `TimeClustersAt` and the public fields `analytic`, `root`, `boundary`. `SpectralInput`
is still open.

The energy gap against the public axioms (2026-11-15, `EnergyGap.lean`). Their proof gets positive energy by applying
`YM.Paley.supports` to the diagonal energy–momentum measure of each vector (`YM/Heat/Lift.lean`, `nonneg`), the bound
coming from contraction of the heat semigroup. The public axiom `W0.spectralRepresentation` states the Fourier
representation that argument uses, so the argument with `supports_above` runs against the public statement.

- `WightmanTheory.TimeDecay theory ψ Δ`: the matrix element `p ↦ ⟪ψ, U(p e₀) ψ⟫` of the time translations extends to
  the upper half-plane with `‖F z‖ ≤ C e^{−Δ · Im z}`.
- `diagonal_time_lt_eq_zero`: under `W0`, such a state has no energy below `Δ`.
- **`energy_gap_of_timeDecay`**, **`energy_gap_of_timeDecay_dense`**: under `W0`, if every vector (or every vector
  of a dense set) with its zero-momentum part removed has that decay, the projection of `{p ≠ 0, time p < Δ}` is
  zero. That is the energy gap.

So the spectral input is no longer open on its own. `spectralInput_of_parts` (`Reduction.lean`) proves it from two
smaller statements:

| Statement | Status | Content |
|---|---|---|
| `ReconstructionInput` | analysis, not carried out | clustering of the selected phase gives a dense set of vectors with `TimeDecay` after the zero-momentum part is removed |
| `LorentzInput` | **proved** (next paragraph) | under the public axioms, the energy gap gives `HasMassGap Δ` |

The Lorentz statement, proved (2026-11-15, `Boost.lean`, `LorentzGap.lean`). For a theory satisfying the public
axioms, `projection {p ≠ 0, time p < Δ} = 0` gives `projection {p ≠ 0, p² < Δ²} = 0`.

1. The public `PoincareAction` has a homeomorphism `coordinates` onto `ProperLorentz × Spacetime` carrying the
   product to the semidirect product. So `g · T(a)` and `T(Λ a) · g` have the same coordinates and are equal, and
   with `translationCompatibility`: `U(g) U(a) = U(Λ a) U(g)` (`onStates_comp_translation`).
2. `U(g)` preserves norms, hence inner products (`inner_onStates`).
3. `W0.spectralRepresentation` gives the characteristic function of each diagonal measure as a matrix element of
   the translations. So the diagonal measure of `U(g) ψ` is the image of that of `ψ` under the transpose of `Λ⁻¹`,
   by uniqueness of characteristic functions (**`diagonal_onStates`**).
4. Boosts are built as elements of the public `ProperLorentz` (`boostLorentz`): the map
   `x ↦ x + (c − 1)(t e₀ + a n) + s(t n + a e₀)` for a unit vector `n` orthogonal to time. It is symmetric, composes
   by the addition law, preserves `minkowskiSquare` and the forward cone, and has determinant one
   (`det_lorentzBoost`: `det B(θ) = det B(θ/2)²` and `det B(φ)² = 1` by conjugation with time reversal; no matrix
   is computed).
5. A nonzero momentum of the forward cone with `p² < Δ²` has energy below `Δ` or is carried there by a boost
   (**`belowGap_forwardCone_cover`**; with `t` the energy and `r` the spatial length, `e^θ = Δ/(t + r)` gives
   energy `(Δ + (t² − r²)/Δ)/2 < Δ`, light cone included). The preimages are open and null for every state, so
   the region is locally null, hence null; the rest of `{p ≠ 0, p² < Δ²}` is outside the forward cone, null by
   `W0.positiveEnergy`.

- **`WightmanTheory.hasMassGap_of_energy_gap`**: under `W0`, an energy gap `Δ > 0` is a mass gap `Δ`.
- `WightmanTheory.hasMassGap_iff_energy_gap`: under `W0` the two forms are equivalent.
- **`lorentzInput_holds : LorentzInput`**, `spectralInput_of_reconstruction`,
  `jointExistenceWithGap_of_three_inputs` (clustering, transfer, reconstruction give the terminal).

Used: `W0` (`spectralRepresentation`, `positiveEnergy`) and the structure fields `coordinates`,
`productCoordinates`, `translationCoordinates`, `composition`, `unitary`, `translationCompatibility`. `W1`, `W2`,
`W3` are not used. Not proved: that any theory has an energy gap. This step converts one form of the gap into the
other; it produces no gap.

The reconstruction input: not proved; what is proved instead (2026-11-15, `EuclideanGap.lean`).
`ReconstructionInput` asks that clustering of the selected phase give decay of the time translations on a dense
set of vectors. The attempt to prove it from the public fields stopped at a definite point.

- The public `Reconstructed` ties the Euclidean correlations to the Wightman theory by three fields only:
  `analytic` (`continuation` is holomorphic in the complex times on the ordered tube, for each spatial
  configuration), `root` (at purely imaginary ordered times it is the correlation of the selected phase),
  `boundary` (smeared against product test functions, its limit at real times is the vacuum expectation).
- No vector of the Hilbert space is attached to a Euclidean configuration, and no bound on `continuation` near
  the real boundary is given. The correlations reach the Hilbert space only as boundary values at real times.
- Decay of the correlations bounds `continuation` at purely imaginary times. To turn that into a statement about
  the spectrum one needs vectors `Ψ(x) = φ(x₁)⋯φ(xₙ)Ω` at Euclidean points with `⟪Ψ(x), e^{−tH}Ψ(x)⟫` a
  correlation. Getting them from the three fields is the Wightman-to-Euclidean direction of the
  Osterwalder–Schrader dictionary: analytic continuation of the vector-valued Wightman functions from the spectrum
  condition, and uniqueness of a holomorphic function on a tube with given distributional boundary values.
  Neither is in Mathlib; neither is a public statement of the submission. I expect the statement to be true; I
  did not find a short route, and a formalisation would be long.
- The submission has these vectors inside its construction. Its Hilbert space is the Kolmogorov space of the
  reflected correlation kernel on future words (`YM.Kernel.Gram.plant`, `.dense`, `.measure`), and its heat
  semigroup moves them (`atBirth : plant (travel v t) = E t (plant v)`, `YM/OS/Dynamics.lean`). They are not
  exported through `Reconstructed`.

Proved, with no `sorry`:

- `measure_energyBelow_eq_zero_of_laplace`: a finite measure on the forward cone whose Laplace transform in the
  energy is within `K e^{−Δt}` of a constant for large `t` gives no mass to `{p ≠ 0, time p < Δ}`.
- `Hierarchy.EuclideanVectors T`, a definition on the public objects: a conjugation of tags and, for each word at
  strictly increasing positive times, a vector `Ψ a x`, such that (1) the vectors span a dense subspace, (2) for
  `t ≥ 0` the Laplace transform of the energy–momentum measure of `Ψ a x` is the correlation of the selected phase
  at the reflected configuration followed by the configuration moved forward by `t`, (3) those correlations are
  invariant under forward time translation.
- **`Hierarchy.hasMassGap_of_euclideanVectors`**: for a hierarchy with the submission's properties and Euclidean
  vectors, `TimeClustersAt (some T.selected) Δ` gives `HasMassGap Δ`. (Clustering makes each Laplace transform
  converge at rate `Δ`; the lemma above gives the energy gap on each vector; density and the Lorentz step finish.)
- `EuclideanInput` (every hierarchy with the public properties has Euclidean vectors), `spectralInput_of_euclidean`,
  `jointExistenceWithGap_of_euclidean`.
- `ClusteringInputWithVectors`, `jointExistenceWithGap_of_vectors`: the terminal with the vectors carried by the
  existence statement, and no universal statement about hierarchies. This is the form in which the submission's
  own construction would supply them.

Not proved: `EuclideanVectors` for any hierarchy, and `ReconstructionInput` itself. The definition of
`EuclideanVectors` is written here. Its conventions (order of the word, reflection, sign of the time shift) were
checked by hand against `root`, `boundary`, `spectralRepresentation` and `fieldCovariance`, and against the
submission's `plant`/`measure`/`atBirth`; that their heat semigroup is the Laplace transform of the public
energy–momentum measure, and the passage from their words to the public tags, were not traced at that point (they
are traced in the next paragraph). At that point `Challenge.lean` had three named `sorry`s: `clusteringInput`,
`transferInput`, `euclideanInput`, the third containing no clustering and no gap. It has one now (below).

The Euclidean vectors, traced through their construction (2026-11-15; by reading their source in
`~/Developer/rh-lean/intake/raw/yangmills_ym/submissions/openai-20261028/submission/`, nothing compiled here).
Their library has every part of `EuclideanVectors` for the hierarchy it builds, as separate proved lemmas. None is
public, and they are not assembled into one statement.

- The Wightman space and the Euclidean space are identified. `YM/Next/BOUNDARY/Core.lean`: `Attachment F V U` is an
  isometry `U` from the Hilbert space of a field model `F : Boundary.Wightman S` into the Osterwalder–Schrader space
  of a chamber `V`, intertwining the translations and sending vacuum to vacuum, with
  `Attachment.measures : F.momentum.diagonal x = V.flow.ℚmeasure.diagonal (U x)`. `YM/EveryPhase/Surjective.lean`:
  `onto`, the map `U` is surjective. `YM/EveryPhase/Compatibility.lean`: `onFinal` gives, for every `Spec.Final`,
  the attachment of `F.action` into the chamber `F.α.leaps` of the selected phase (`Compatible.attachments`).
- The public objects are these. `PublicView.lean`: `energyMomentum.diagonal := A.momentum.diagonal`.
  `HierarchyBridge.lean`: `correlation s v x := S.useAt (spectator F s) x v`, with
  `spectator F (some i) = F.α.ensemble i`, and `H := stateSpace F.action`.
- Field (2), the Laplace identity. `YM/EveryPhase/Projection.lean`:
  `boltzmann : ⟪x, E s x⟫ = ∫ exp(−s · p₀) d(ℚmeasure.diagonal x)`. With `Chamber.atBirth`, `Gram.measure` and
  `Table.gram a w v = expect (reflect w a ++ v)` (`YM/Euclid/Words.lean`), the Laplace transform of the
  energy–momentum measure of `U⁻¹ (plant b)` is the expectation of the reflected word followed by the word moved
  forward by `t`. Their `reflect` reverses the word, flips the time of each point and applies `reflectedToken`.
  This is the convention of `EuclideanVectors` (`reflected`, `i.rev`, `star`), with `star` the class of the
  reflected token of a representative (`quoteTag`, `classTokens`, `Table.at_project`).
- Field (1), density. `Kernel.Gram.dense` for the plants, `onto`, and the reduction to strictly increasing times
  that is carried out inside the proof of `onto` (`same_plant`, `Table.order`, `Work.B14.plant_cont`).
- Field (3), invariance under forward time shifts. `OS.invariance`, from `Table.Homogeneous` of the selected table
  (`Selection.Certificate.states`).

What follows from the trace, and what does not.

- The statement their construction supports is `(hierarchy F Q).EuclideanVectors` for every `Spec.Final`. On the
  route to the terminal that is the existential form (`ClusteringInputWithVectors`,
  `jointExistenceWithGap_of_vectors`). The trace gives nothing for `EuclideanInput`, which quantifies over every
  hierarchy with the public properties; that one still needs the Wightman-to-Euclidean dictionary.
- At the time of the trace it was not assembled in Lean, and the identifications of types (their `E4` and `timeAxis`
  with the public `Spacetime` and `timeAxis`, the hypotheses of `onto`) were read from the source. It is assembled now
  and those identifications are checked by Lean: see "The Euclidean vectors of their hierarchies, proved" below.
- Their library has a heat-decay result of its own, used for uniqueness of the vacuum in every phase.
  `YM/EveryPhase/Light.lean`, `light_bound`: for a compactly smeared word the energy–momentum measure gives mass at
  most `M u²` to the energies in `(0, u]`, `u ≤ 1` (from locality). `YM/EveryPhase/Decay.lean`, `inverse_square`:
  `⟪A, (e^{−sH} − P₀) A⟫ ≤ M / s²` for `s ≥ 1`. The rate is a power of `s`. A mass gap is the exponential rate,
  and nothing in their library gives it. `boltz_zero_atom` in `Projection.lean` is the same dominated-convergence
  step as the first half of `measure_energyBelow_eq_zero_of_laplace` here.

The Euclidean vectors of their hierarchies, proved (2026-11-15, `ConstructedVectors.lean`). Their library is now a
dependency of this project: 6,579 modules copied unchanged at that point (9,467 since their final theorem was
imported, below). The first build took about 80 minutes on this machine and `.lake/build` was 25 GB.

- **`YangMills.hierarchy_euclideanVectors`**: for every `F : YM.Spec.Final C p S` and reader `Q`,
  `(hierarchy F Q).EuclideanVectors`. The vector of a word at strictly increasing positive times is the preimage, under
  the attachment, of the plant of the word of class representatives. Standard axioms.
- Used from their library: `onFinal`, `Compatible.attachments`, `Attachment.measures`, `onto`, `boltzmann`,
  `Chamber.atBirth`, `Kernel.Gram.measure`, `Kernel.Gram.dense`, `Table.at_project`, `Table.Homogeneous`,
  `Work.B14.plant_cont`.
- Added: `exists_attachment` (the attachment of a `Final` is onto); `plant_mem_of_ordered` (plants at strictly
  increasing times are total; the argument inside their `onto`, with two of their private lemmas restated);
  `gram_travel_eq_useAt` (the Gram kernel of a word with its forward translate is the correlation at the reflected
  configuration followed by the translated one; their `reflect` is `timeFlip` in reversed order); `laplace_plant`;
  `dense_euclideanVector`.
- `ConstructedClusteringInput`, `clusteringInputWithVectors_of_constructed`, **`jointExistenceWithGap_of_constructed`**:
  the terminal from `TransferInput` and the clustering input stated for their construction (a family with its `Final`
  and the hierarchy built from it, clustering uniformly, phases coinciding).
- `Challenge.lean` at that point had two named `sorry`s, `constructedClusteringInput` and `transferInput` (one now,
  below). `EuclideanInput` (every hierarchy with the public properties) is no longer on the route and is not proved.
- At that point it was not checked in Lean that `ConstructedClusteringInput` without its two additions is what
  their `constructed` proves. Their `Construction.lean` is now copied and used (`TheirTheorem.lean`, below).

The transfer step for their hierarchies, proved (2026-11-15, `ConstructedTransfer.lean`).

- **`YangMills.hierarchy_timeClusters`**: for every `F : YM.Spec.Final C p S` and reader `Q`,
  `(wilsonFamily C).ClustersUniformly Δ → (hierarchy F Q).TimeClustersAt none Δ`. Standard axioms. No condition on
  `Δ`.
- Used from their library: `Seed.generic : f.PointLimits C S` (tables `P p` at fixed period with `Meshes`, the
  lattice moments at lattice points converge to `P p`; and `VolumePoints`, `P (f.per i)` converges to `S`, both on
  configurations with no coordinate ties), `Order.evaluated`, `room`, `no_wrap_tie`, `YM.Dash.full` (configurations
  with no coordinate ties are dense), `Table.smooth_read`, `Table.at_project`.
- The proof, in three steps. `mesh_step`: at a fixed large period take the lattice points below the continuum
  points (`near`); their torus positions converge to the continuum positions (`place_wrap`, `tendsto_place_sub`), so
  the lattice shape conditions hold on fine lattices and the bound passes to `P p` as the mesh goes to zero.
  `read_clusters_generic`: the period goes to infinity, giving the bound for `S` at configurations with no
  coordinate ties. `read_clusters`: those are dense and `S` is continuous at separated configurations, so the bound
  holds at all separated configurations.
- The lattice bound is used at the shape `(M + η/8, η/2)` to give the continuum bound at the shape `(M, η)`.
- **`jointExistenceWithGap_of_constructedClustering`**: `ConstructedClusteringInput → JointExistenceWithGap`.
  `Challenge.lean` at that point had one named `sorry`, `constructedClusteringInput` (it is weaker now, below).
  `TransferInput` (the transfer step for every hierarchy with the public properties) is off the route and is not
  proved.

One phase for their hierarchies, proved (2026-11-15, `ConstructedPhases.lean`).

- Their phases are the characters of an abelian algebra of operators on the ground space `D` of the mixed theory:
  the vectors of the Osterwalder–Schrader space of the mixed table fixed by the heat semigroup
  (`YM/Phase/Mixture.lean`). The correlation of a word in a phase is the character's value on the compression of
  the word's operator to `D` (`Certificate.chosen`); the mixed correlation is the vacuum expectation of that
  compression (`Spread.insertValue`). Their library proves a unique vacuum only for the selected phase
  (`Certificate.heat`), not for the mixed theory.
- **`YangMills.uniqueHeat_of_timeClusters`**: for every `F : YM.Spec.Final C p S`, if the mixed state clusters in
  Euclidean time at a rate `Δ > 0`, then `F.α.room.UniqueHeat`: `D` is the vacuum line. For a word at strictly
  increasing positive times with vector `v`, `⟪v, e^{−tH} v⟫` is the mixed correlation at the reflected
  configuration followed by the forward translate (`gram_travel_eq_useAt`); clustering makes it tend to
  `|⟪Ω, v⟫|²` (`tendsto_heat_plant`); their `Semigroup.emerges` makes it tend to `⟪v, P_D v⟫`; so
  `P_D v = ⟪Ω, v⟫ Ω` (`orth_eq_smul_omega`) on a total set (`plant_mem_of_ordered`).
- `character_eq_ground`: with `D` a line every operator on it is a scalar, so every character is the vacuum
  expectation. **`subsingleton_phases`**: the space of phases is a point. **`phasesAgree_of_uniqueHeat`**,
  **`hierarchy_phasesAgree`**: `(wilsonFamily C).ClustersUniformly Δ` with `Δ > 0` gives
  `(hierarchy F Q).PhasesAgree`.
- `ConstructedUniformClustering` is `ConstructedClusteringInput` without the coincidence of the phases.
  **`jointExistenceWithGap_of_uniformClustering`**: `ConstructedUniformClustering → JointExistenceWithGap`.
  `Challenge.lean` at that point had one named `sorry`, `constructedUniformClustering` (replaced below by a
  statement it implies).
- Only the limit is used, not the rate: any decay to zero of the connected mixed correlations in time would give
  one phase.

One inequality at one block scale (2026-11-15, `BlockContraction.lean`).

- **The inequality.** Block the theory in Euclidean time by a length `ℓ`: what is left between two time slices a
  distance `ℓ` apart is one step of the blocked transfer operator, `e^{−ℓH}`, on the Osterwalder–Schrader space of
  the mixed table (their `Chamber.flow.E ℓ`). `ContractsAt V ℓ w` says `‖e^{−ℓH} u‖ ≤ w ‖u‖` for every `u`
  orthogonal to the vacuum. It suffices to check it on finite combinations of words (`contractsAt_of_stems`),
  where it reads `S(θΨ · τ_{2ℓ}Ψ) − |S(Ψ)|² ≤ w² (S(θΨ · Ψ) − |S(Ψ)|²)`.
- **It gives the gap.** `norm_E_le_exp`: `‖e^{−tH} u‖ ≤ w⁻¹ e^{−Δt} ‖u‖` for all `t`, with `Δ = −log w / ℓ`.
  `uniqueHeat_of_contractsAt`: the vacuum is unique, so there is one phase (`phasesAgree_of_uniqueHeat`).
  **`hasMassGap_of_contractsAt`**: for a hierarchy of the construction, `HasMassGap (−log w / ℓ)`, through
  `Hierarchy.hasMassGap_of_diagonalDecay` (`EuclideanGap.lean`: the spectral step needs only the decay of
  `⟪Ψ, e^{−tH} Ψ⟫` for each word, not clustering of two arbitrary groups).
- **`jointExistenceWithGap_of_blockContraction`**: `ConstructedBlockContraction → JointExistenceWithGap`.
  `Challenge.lean` at that point had one named `sorry`, `constructedBlockContraction` (now the lattice statement,
  below).
- **Uniform clustering implies it.** `contractsAt_of_timeClusters`: clustering of the mixed state at the rate `Δ`
  gives `ContractsAt V ℓ e^{−Δℓ}` for every `ℓ`. The step is `norm_E_le_of_eventually`: because the semigroup is
  self-adjoint, `‖e^{−sH} u‖² ≤ ‖u‖ ‖e^{−2sH} u‖`, so decay at the rate `Δ` for large times is decay at the rate
  `Δ` from time zero with constant one. `constructedBlockContraction_of_uniform`:
  `ConstructedUniformClustering → ConstructedBlockContraction`. So the statement now left open is no stronger than
  the previous one, and `w = e^{−Δℓ}` returns the same rate.
- **What it is not.** It is not a statement about an effective plaquette weight in all four directions (the
  Migdal–Kadanoff picture, `thesis_final/09_strong_yangmills_qed_precision/review_checks_2026-10-30/blocking_curvature/`).
  Blocking in time is exact; an effective plaquette weight is not an exact description of the family's
  correlations. The cluster bound of `ClusterBound.lean` is still stated for the Wilson weight only. A bound of
  the blocked transfer operator by an effective weight per step at the block scale is the missing link, and it is
  not proved here.

The one-scale inequality on the lattice family (2026-11-15, `LatticeContraction.lean`).

- **The objects.** A past test `W` (their `Table.PastTest`) is a word of tokens with a smooth compactly supported
  function of the positions, supported at distinct points of positive Euclidean time. On the lattice `(N, p)` it
  is the smeared observable `F_W` (their `stem`). `latticePair C N p Q V` is their
  `smears C N p (tied Q.v V.v) (withOther Q V)`, which their `Banks.at_cut` identifies with the reflection form
  `⟨(θF_Q)^* · F_V⟩` under the Wilson law of that lattice; `latticeMean C N p W` is `⟨F_W⟩`. `shiftTest s W` is `W`
  moved forward in time by `s`.
- **`LatticeBlockContraction C f s κ`.** For every finite family `W i`, `c i` and every `ε > 0`, on all large
  volumes and in each all fine lattices (their `f.fuse`):
  `Re Σ c̄ᵢcⱼ latticePair (W i) (shift (W j)) − |Σ cⱼ latticeMean (W j)|² ≤ κ (Re Σ c̄ᵢcⱼ latticePair (W i) (W j) − |Σ cⱼ latticeMean (W j)|²) + ε`.
  With `F = Σ cᵢ F_{W i}`: `Re⟨(θF)^* F_s⟩ − |⟨F⟩|² ≤ κ (Re⟨(θF)^* F⟩ − |⟨F⟩|²) + ε`.
- **It gives the inequality of the limit.** `smeared_contraction_of_lattice`: the lattice quantities converge to
  the smeared correlations of the limit table (their `Ordered.reads`, `along`, `at_integral`), so the inequality
  holds for those, without `ε`. `pointwise_contraction_of_smeared`: peaking the tests at the configurations of
  words gives the inequality for finite combinations of words (their `Bulb`s and the proof of their private
  `kernel`, restated as `tendsto_smeared_bulbs`; `bulbShift` and `tendsto_mean_bulb` are added for the shifted
  test and the expectation). **`contractsAt_of_lattice`**: `LatticeBlockContraction C f (ℓ + ℓ) κ` with `0 ≤ κ`
  gives `ContractsAt F.α.room ℓ √κ`. The mass gap is then `−log κ / (2ℓ)`.
- **`jointExistenceWithGap_of_latticeContraction`**: `ConstructedLatticeContraction → JointExistenceWithGap`.
  `Challenge.lean` has one named `sorry`, `constructedLatticeContraction`.
- **Why smeared.** Their pointwise limits (`PointLimits`) are given only at configurations with no coordinate
  ties, and a configuration with its time reflection always has ties in the spatial coordinates. Their smeared
  limits (`Ordered`) hold for all tests on separated configurations, so the lattice statement is made with tests.
- **The converse** is proved in `SmearedVectors.lean` (next paragraph).
- **Not proved.** That for `s` a multiple of the lattice spacing the shifted smeared observable is the translate
  of `F` by `s / a` lattice steps, and the restatement with their `form` and `stem` (their `at_cut` holds on all
  large volumes and fine lattices; it is cited, not applied).
- **The strong-coupling results against this form.** At fixed `|β|` with `λ = 63(e^{4|β|} − 1) < 1`,
  `limit_channel_operator` above is an inequality of this kind: translation by one lattice step has norm at most
  `λ` on the space generated by one bounded observable, in the infinite-volume limit of the lattice. That is
  `κ = λ²` at the block size 2, one observable at a time, at a fixed lattice spacing. It is not on the family's
  sequence and is not written as an instance of `LatticeBlockContraction`.

The vectors of smeared words, and the converse (2026-11-15, `SmearedVectors.lean`).

- **`smearedVec V W`**: for a past test `W`, the integral `∫ W.f x • (vector of the word W.v at x) dx` in the
  Osterwalder–Schrader space. The vector of a word is continuous in the positions (their `Work.B14.plant_cont`),
  so the integrand is continuous with compact support (`continuous_smearedIntegrand`).
- `inner_smearedVec`: `⟪smearedVec Q, smearedVec W⟫ = smearedPair S Q W`. `inner_omega_smearedVec`:
  `⟪Ω, smearedVec W⟫ = smearedMean S W`. `E_smearedVec`: `e^{−sH} (smearedVec W) = smearedVec (shiftTest s W)`.
- **`smeared_contraction_of_contractsAt`**: `ContractsAt V ℓ w` applied to a finite combination of these vectors
  is the smeared inequality at the time `2ℓ` with the factor `w²`. `latticeBlockContraction_of_smeared`: the
  smeared inequality gives the lattice inequality, because the lattice quantities converge to the smeared ones and
  the lattice statement allows any `ε > 0`.
- **`latticeBlockContraction_of_contractsAt`**: `ContractsAt F.α.room ℓ w` gives
  `LatticeBlockContraction C p (ℓ + ℓ) w²`. **`constructedLatticeContraction_iff_block`**:
  `ConstructedLatticeContraction ↔ ConstructedBlockContraction`.
  **`constructedLatticeContraction_of_uniform`**: `ConstructedUniformClustering → ConstructedLatticeContraction`.
- So the open statement of `Challenge.lean` is no stronger than uniform clustering of the lattice family, and is
  the same statement as the one-scale inequality of the limit.

Their final theorem, imported and used (2026-11-15, `TheirTheorem.lean`).

- **Copied.** The import closure of their `Construction.lean` and `Solution.lean`: 2,888 more files, 9,467 modules
  in all, each checked against their `SOURCES.sha256`. `lake build Solution` succeeds here (18,121 jobs, about an
  hour for the new files; `.lake/build` is 41 GB). `#print axioms YangMills.constructed` and
  `#print axioms YangMills.jointExistence` give the three standard axioms.
- **`OneScaleInequality`.** For every simple group, every family `C`, order `o` and table `S` with a
  `Final C o S`: there are `ℓ > 0` and `0 ≤ κ < 1` with `LatticeBlockContraction C o (ℓ + ℓ) κ`.
- **`constructedLatticeContraction_of_inequality`**: their `YangMills.constructed` gives the family, its regularity
  and, along every refinement, the table, the `Final`, the reader and the public properties; `OneScaleInequality`
  gives the inequality for that family. **`jointExistenceWithGap_of_inequality`**:
  `OneScaleInequality → JointExistenceWithGap`. `Challenge.lean` has one named `sorry`, `oneScaleInequality`, and it
  has no existence part.
- **The quantifier.** Their theorem says there is a family. To use it, the inequality is asked of every family
  with their data. That is stronger than the earlier form, which asked for one family with the data and the
  inequality. The earlier form and its equivalents (`constructedLatticeContraction_iff_block`,
  `constructedLatticeContraction_of_uniform`) are still theorems here.

The cluster bound for any plaquette weight (2026-11-15, `PlaquetteActivity.lean`, `PlaquetteWeightClustering.lean`).

- **What the induction uses.** The cluster induction of `ClusterBound.lean` uses four facts about the weight of a
  plaquette: it reads only the four links, it is measurable, and after division by its minimum it lies in
  `[1, bound]`. `PlaqActivity g l` is that data. `PlaqActivity.cluster_bound_weighted` and
  `PlaqActivity.cluster_bound` are the estimate with `bound² − 1` in place of `e^{4|β|} − 1`.
- **`PlaqActivity.law`, `covariance_bound`, `time_clustering`.** For the law with density proportional to the
  product of the activities: `‖⟨AB⟩ − ⟨A⟩⟨B⟩‖ ≤ 2 ‖A‖ ‖B‖ (63 (bound² − 1))ᵐ (1 + 1/21)^{6|X|}`, uniformly in the
  lattice size, with the same counts 6 and 21.
- **`PlaquetteWeight g`, `plaquetteLaw`, `PlaquetteWeight.time_clustering`.** A weight `w` of the plaquette
  holonomy with `0 < lower ≤ w ≤ upper` (an effective single-plaquette action `S` gives `w = e^{−S}`). The weight
  per lattice step is `63 ((upper/lower)² − 1)`. It is below one when `upper/lower < √(64/63) ≈ 1.0079`; for a
  weight of the Wilson form `e^{β cos θ}` that is `β < log(64/63)/4 ≈ 3.9·10⁻³`.
- **The Wilson weight is an instance.** `wilsonActivity β` (the activity `boost β`, bound `e^{2|β|}`),
  `wilsonLaw_eq_law` (its law is the submission's `wilsonLaw`), and `time_clustering_of_activity`: the general
  theorem gives the bound of `time_clustering`, `63 (e^{4|β|} − 1)`.
- **The proofs** are those of `Activity.lean`, `ClusterBound.lean`, `Clustering.lean` and `TimeClustering.lean`
  with the Wilson weight replaced by the activity; the Wilson files are unchanged.
- **Not done.** Reflection positivity and the transfer operator for a general plaquette weight: the files after
  `TimeClustering.lean` (the Hankel inequalities, the infinite-volume limit, `limit_channel_operator`) are stated
  for the Wilson weight only. Nothing here says that blocking the Wilson weight produces a weight within the
  threshold; Migdal–Kadanoff blocking is not exact in four dimensions. The weight is real and positive: a complex
  weight (complex `β`, real time) is not covered.

The reference level (2026-11-15, `ReferenceLevel.lean`).

- **What their library already has.** A block-spin renormalisation group: an exact probability kernel from a fine
  lattice to a coarser one (`YM.RG.StepData.density`, `isKernel`), the effective action at every level with bounds
  uniform in the cutoff and the volume (`History.Selected.represents`), the coupling dropping by the one-loop step
  per level and arriving at a fixed reference coupling `bar` at level 0, the lattice of spacing one
  (`Transfer`, `reaches`). Their final theorem returns it as `C.Makes`; `TheirTheorem.lean` had discarded that.
- **The reference-level theory.** `History.levelLaw N p m` is the law of the level-`m` field at cutoff `N`. Proved:
  it is a probability measure; at `m = N` it is the Wilson law; one step down is the image under the kernel
  (`integral_levelLaw_step`); and `exists_blocked`: every expectation at level `m` is a Wilson expectation of a
  measurable observable with the same bound. So the level-0 theory is the blocked Wilson theory, one lattice gauge
  theory at unit spacing.
- **It is at weak coupling.** `reference_weak`: `bar > 1` and `(√bar)⁻¹ · exp((log log bar)²) ≤ 1`. That inequality
  holds at `bar = 10⁶` and fails at `10⁵` (arithmetic, not Lean). The cluster bound here needs coupling below `0.0039`.
- **The two named statements.** `ReferenceGap`: the reference-level theory clusters exponentially in time at some
  rate, uniformly in cutoff and volume; it mentions no continuum limit. `ReferenceBridge`: that clustering carries to
  the family's own renormalised insertions. `jointExistenceWithGap_of_reference` takes both to the terminal.
- **The level step.** `History.cond` is the conditional expectation of a level-`(k+1)` observable given the level-`k`
  field; `integral_levelLaw_cond` is the tower property; **`covariance_step`**: the truncated two-point function at
  level `k + 1` equals the one at level `k` of the conditional expectations plus the mean conditional covariance.
  That second term is the cross term of the step. rh-lean has the level transfer for the Weil form in the same
  shape (`RH.Connections.allLevels_iff_rh`, `RH.LevinsonStep.statPos_iff_cross`, `RH.Stitch.TransferStep`, and the
  Grassmann determinant at every level in `plans_2026-11-15/wilson_cycles/GrassmannLoops.lean`); those are about the
  Weil form's levels, and this is the same construction for the renormalisation-group levels. Not proved: that the
  cross term decays and that the conditional expectations stay local, which is what `LevelTransfer` still needs.
- **The cross term.** The kernel's finite range does not bound it: the kernel gives the coarse field given the fine
  one, and the cross term is the covariance of the fine field given the coarse one, the fluctuation of one
  renormalisation-group step. Proved instead: the kernel and the density at every level are strictly positive
  (`StepData.density_pos`, `History.eval_pos`); the conditional expectation and tower property for complex
  observables (`condC`, `integral_levelLaw_condC`); and `YM.Source.TransferData.condC_readout`: the conditional
  expectation of an insertion's readout at level `k + 1` is its readout at level `k`, exactly, up to the step's
  scaling factor (their `Based.unnormalized` in the language of the step). For their insertions only the cross term
  is left; their library carries it for several insertions in `YM.Multi.Rolling`, not yet matched in Lean here.
- **The cross term matched to their grouped pushes.** For their multi-insertion descent `YM.Multi.Rolling`:
  `YM.Multi.modeReadout` (the readout of a group of insertions), `condC_modeReadout` (every group passes the level
  step exactly: `Rolling.exacts` in the language of the step), `History.integral_cross` and `covariance_stepC` (the
  step for complex observables; the cross term is a difference of two means), and `YM.Multi.cross_pair`: for two
  groups the cross term is the scaled mean of the connected readout `K = (pair) − (single)(single)` at the coarser
  level minus its mean at the finer level. Hypotheses: the three readouts at the finer level are measurable and
  bounded; these now hold at every level of the descent (`modeReadout_regular`, next item).
- **The exact two-point formula.** `modeReadout_top`: at the finest level the readout of a group is the product of
  its insertions, each with the factor `a_N^d` (their `first_prepare` and `Single.cache_full`), so `K` vanishes
  there. `modeReadout_regular`: the readouts are measurable and bounded at every level. `scaleTo C d i N` is the
  product of the steps' scaling factors from level `i` to `N`, and `integral_modeReadout_telescope` is the mean of
  a group's readout carried over all the steps. **`two_point_formula`**: for two disjoint groups `a`, `b` of
  insertions,
  `(a_N^d · scaleTo)^{|a|+|b|} · (truncated Wilson correlation of ∏_a O and ∏_b O)`
  `= (truncated correlation at level i of the readouts of a and b) + (mean at level i of K)`.
  The only hypotheses are `C.Makes`, their descent `Rolling` from `N` to `i`, and `C.ref d ≤ N`. Their `rolling`
  provides the descent for `C.ref d ≤ i ≤ N` at points spaced by each level's cover size, so the formula reaches
  the level `C.ref d`, not level 0. It is an identity: no decay is proved. Not done: decay of the first term
  (clustering at level `i` for the readouts, which depend on the level-`i` field through tails as well as near
  the points); the bound on the mean of `K` from their `Afield`; the passage from the formula to
  `WilsonFamily.ClustersUniformly`, so `SourceBridge` is still unproved. Checked: `lake env lean
  YMGap/ReferenceLevel.lean` alone, no build; no errors, no warnings, no `sorry`; standard axioms for the four
  theorems named here.
- **The descent to any level, and the bridge on it.** Their `Rolling` needs the insertion points on the lattice of
  the level where it stops; `WilsonFamily.ClustersUniformly` asks for every site of the finest lattice. So the
  connection is made on the general descent. `History.condDown`: the conditional expectation of an observable of
  the level-`(j + k)` field given the level-`j` field, for any `j`, `0` included. **`History.covariance_descent`**:
  for bounded measurable observables, truncated correlation = `projectedTerm` (truncated correlation at level `j`
  of the conditional expectations) + `conditionalTerm` (mean conditional covariance). `YM.Multi.condDown_modeReadout`
  ties it to their library: the conditional expectation of a readout is their readout further down. Two named
  statements, neither proved: `ProjectedDecay` (the projected term decays at some level) and `ConditionalDecay`
  (the conditional term decays at every level). Proved from them: **`clustersUniformly_of_descent`**,
  `sourceBridge_of_descent` (`SourceBridge` from `ProjectedInput` and `ConditionalInput`), and
  `referenceBridge_of_descent`, `jointExistenceWithGap_of_descent`: the terminal from `ReferenceGap`,
  `ProjectedInputRef` and `ConditionalInput`, with no separate `LevelTransfer`. The two decay statements carry
  what `LevelTransfer` and `SourceBridge` carried: the projected one contains the locality, up to tails, of a
  conditional expectation given the coarser field. Checked as above (single file, no build, standard axioms).
  rh-lean's `RH.NaturalHodge.NatData.hodge_descends` was read for this and is not used (Tom: "natural hodge
  didn't work out").
- **The Elser–Sloane descent (Tom: "Elser–Sloane descent").** Read in full: thesis receipt
  `experiments/sage/ch13_engagements/129_elser_sloane_positivity_descent.sage` and
  `07_mass_spectrum/sage/68_elser_sloane_mass_gap.sage`; read by its notes and declarations: rh-lean
  `plans_2026-11-01/e8fold/E8Fold.lean`. Theorem grade there: the E₈ Gram form is positive definite, the fold splits
  the space into two complementary 4-spaces by projections self-adjoint for the form, each projected form is
  positive, and the positivity persists through every step of the cascade 24 → 8 → 4. Identification grade, by
  the receipts' own labels: the mass gap as the angular gap `1/φ` and the link to RH. `History.covariance_descent`
  is the same sum rule for the renormalisation-group levels (form = covariance, projections = conditional
  expectation and fluctuation); its docstring records this. Not in Lean: positivity of the two parts (needs the
  conditional Jensen inequality for their kernel; proved in the next item). Not read: the other Elser–Sloane
  scripts (ch4 `11`, `31`, `56`; ch7 `43`; ch13 `38`, `70`, `74`, `162`; thesis_rh `27`, `222`) and Ch4 §4.5.
- **The positivity descent, proved (Tom: "Yes, prove positivity").** `History.condC_sq_le`: Jensen's inequality for
  one step of their kernel, pointwise in the coarse configuration. `integral_norm_sq_condDown_le`: the descent
  contracts the mean square over any number of levels. **`variance_descent`**: variance at the finer level
  `= projectedVar + conditionalVar`; **`projectedVar_nonneg`**, **`conditionalVar_nonneg`**: both parts are
  nonnegative at every level, `0` included; `projectedVar_le`. `projectedTerm_conj`, `conditionalTerm_conj`: they
  are the two terms of `covariance_descent` on an observable and its conjugate. So both projections of the
  covariance form are positive forms and they add up, as in the Elser–Sloane descent. It carries bounds from the
  finer level to the coarser one and gives no decay: `ProjectedDecay`, `ConditionalDecay` and `ReferenceGap` stay
  open. Checked: `lake env lean YMGap/ReferenceLevel.lean` alone, no build; no errors, no warnings; standard
  axioms.
- **Where separation enters their bounds (Tom: "Yes, the Afield bound").** Read: `Accrue.lean` (`Afield`,
  `earned`, `unblock`), `Collateral.lean` (`Credit`), `Bulk.lean` (`fare`, `burn`, `Banked`), `Evaluate.lean`
  (`Pulse`, `many`, `composeAt`), `YM/Lattice/Support.lean` (`coverNumber`: least number of `B`-balls with
  connected union covering a set), `YM/Corona/Fit.lean` (`extent`). Finding: the bound their descent exports
  (`Rolling.accepts`, an `Afield`) prices each group of insertions at rate `0` and keeps a sum over the groups
  through a point; it does not depend on the distance between the points. The dependence is inside their proof:
  `unblock` prices a group of two or more insertions with `earned`, which contains
  `fare P 2 X = exp(−2 · coverNumber B X)`. Proved here: `YM.Multi.fare_le_of_separation`, `fare_group_le`,
  **`earned_le_of_separation`**: that price is at most `exp(−2 (dist − 2B)/(4B + 2))` times the rest, for any two
  points of the group. `ConditionalDecay` is still open. Needed for it and not done: (1) their `rolling` rerun
  with the fare kept in the exported bound; (2) a bound on the truncated correlations of their polymer sum
  (`composeAt`), which their exports do not contain; (3) the mean over the level-`j` field. Checked as above
  (single file, no build, standard axioms).
- **Their descent with the fare kept (Tom: "Yes, keep the fare").** Item (1) is done. `Afield.balance_keep` and
  `move_book_keep` are their `Afield.balance` and `move_book` with the prices of the groups of two or more
  insertions kept in the conclusion (their proofs; the added clause is a step of their proof). `FareRolling` is
  their `Rolling` with one family of prices for all levels and, below the top level, price of a group `= earned`.
  **`fareRolling`**: their `rolling` with the same hypotheses, rerun. **`FareRolling.price_le`**: at level `j` the
  price of a group is at most `(touch · neighboring)^{|x|} · exp(−2 (dist − 2B)/(4B + 2)) · Σ ∏ (prices at level
  j + 1)`, for any two points of the group. Items (2) and (3) are not done and `ConditionalDecay` is still open.
  Checked: `lake env lean YMGap/ReferenceLevel.lean` alone, no build; no errors, no warnings; standard axioms.
- **The connected readout, split (Tom: "Yes, split it").** Their grouped density is
  `exp(exponent) · bulkPoly · gasPoly` (`many_eq_bulk_gas`): the bulk factor is the truncated exponential of the
  bulk parts of the pulses, the polymer sum runs over compatible families of polymers with the pulses' polymer
  parts added to the activities. On their marker polynomials: `cutTo`, `part_mul_cutTo`, `part_mul_within`,
  **`connected_split`** (an exact identity for any product `X * Y` and disjoint groups). **`many_connected_split`**:
  `(readout of ab) − (readout of a)(readout of b)` = a bulk term, in which the bulk factor is replaced by what in
  it joins `a` and `b`, + a polymer term, in which the normalised polymer sum is replaced by its truncated
  correlation between `a` and `b`. Exact, no hypothesis. Not done: the bound of the bulk term from
  `FareRolling.price_le`; the bound of the polymer term (their exports have none); the mean over the level field.
  `ConditionalDecay` is still open. Checked: single file, no build, no errors, no warnings, standard axioms.
- **The bulk part of a joined pulse (Tom: "Yes, bound the bulk").** `Banked.norm_le` and `Credit.bulk_norm_le`:
  from their `Credit` (a budget on a sum of masked local functions with derivative bounds) to a bound at every
  field configuration: on a set of two or more sites the bulk part of the pulse is at most its price.
  **`FareRolling.bulk_pulse_le`**: so in the descent with the fare kept, the bulk part of the pulse of a group
  joining two points is at most `(touch · neighboring)^{|x|} · exp(−2 (dist − 2B)/(4B + 2)) · Σ ∏ (prices one
  level up)`, uniformly in the field. This is the small factor of the bulk term. Not done: the bulk term of
  `many_connected_split` itself (the bulk factor as a sum over partitions into groups, and the size of the parts
  of the normalised polymer sum), the polymer term, the mean over the level field. `ConditionalDecay` is still
  open. Checked: single file, no build, no errors, no warnings, standard axioms.
- **Their bounds on the marked logarithm (Tom: "can you look please for things to help us", "Yes, read them").**
  Correction: the truncated correlations of their polymer sum are not new work for the combinatorics or the
  weights. `YM/Extra/MULTISOURCE_BOUNDS` (23 files, 4,200 lines; read: every header and the statements of
  `LogTerms.estimates`, `Layers.logs`, `Scheme.raw_cost`, the definitions `Rooted`, `Ac.Hit`, `Pool`; proofs not
  read) has the Ursell tree estimate (`Ursell.tree_estimate`) and estimates for the terms of the marked logarithm,
  exported as rooted budgets: for each marker, the sum over the terms carrying it of
  `exp(a · coverNumber B (support)) · weight` is bounded. `LogTerms.estimates`: a rooted budget at exponent
  `a + 2` and a hit budget with `8 (2B + 1)⁴ γ ≤ 1` for the input terms give a rooted budget at exponent `a` for
  the terms of the logarithm. Proved here: **`YM.Extra.Multi.Rooted.term_le_of_separation`**: each term of a
  rooted budget is at most the budget times `exp(−a (dist − 2M)/(4M + 2))` for two sites of its support. By their
  own headers the folder proves no logarithm identity and does not claim that the data of the
  renormalisation-group map satisfy its hypotheses. Still needed for the polymer term: that identity for their
  polymer sum (`AnalyticNext/CONNECTED_LOG_IDENTITY`, unread), the input budgets for the actual activities with
  insertions, and that a joining term has both clusters in its support. Other folders found and unread:
  `MultiNext/VACUUM_STABILITY`, `AnalyticNext/CONNECTED_ACTIVITY_BOUNDS`, `Primitives/CONNECTED_GAUSSIAN_CUMULANTS`,
  `AnalyticBridge/NONFLAT_COVARIANCE_LOCALITY`, `SectorNext/RECONNECTED_LOCALITY`, `TimeKernel/`, `Trace/`,
  `Pressure/`. Checked: single file, no build, no errors, no warnings, standard axioms.
- **The logarithm identity (Tom: "Yes, find the identity").** Found, for a hard-core gas with real weights:
  `price_log` in `YM/Push/ABSOLUTE_SUMS/Log.lean` (31 files in that folder: `Gas`, `Clusters`, `Coef`, `Ursell`,
  `Forest`, `FiniteLog`, `Log`, …): under the criterion `Ready X B ‖w‖ a γ δ q`,
  `Real.log (total R w) = logSum R w`, with `total` the sum over finite compatible families and `logSum` the
  cluster series with Ursell coefficients, and budgets for both. `AnalyticNext/CONNECTED_LOG_IDENTITY`
  (`Exponential.mayer`, `Exponential.exponential`, `Covered.unforce`, `Covered.exclusion`) has the exponential
  side and the gas with forced polymers: full sum `= exp (logSum of the unforced gas) ·` (residual sum over the
  forced families). Read: headers and these statements; proofs not read. Not found in what was read: the identity
  for the marked polymer sum `gasPoly` at a fixed field (weights in the marker polynomials). Two obstacles are
  recorded in the docstring of `YangMills.ConditionalDecay`: the proved identity is for unmarked real weights, and
  at a field with large-field flags the polymer sum is a covered sum whose logarithm their library does not claim
  to be the cluster series. No Lean was added for this item.
- **The marked identity, tried (Tom: "okay try it").** Not obtained for the polymer sum. Their real identity
  (`price_log`) is proved through an ordinary differential equation on a real interval (`FiniteLog.lean`) and has
  no version over a general commutative ring, so marker-polynomial weights cannot be substituted into it; the
  marked identity needs their cluster series differentiated term by term in real parameters, with the budgets
  uniform near the base point. Not done. Proved instead, exact, for the bulk factor: `pass_lit_eq_prod` and
  **`bulkPoly_eq_prod`**: `bulkPoly = ∏ over groups T of (1 + send T (bulk part of the pulse of T))`, from their
  `pass_sum_send` (`Next/MULTISOURCE/Formal.lean`, which also has `pass_map` and `append_pass`). This is the
  partition form of the bulk factor that the bulk term needed. Checked: single file, no build, no errors, no
  warnings, standard axioms.
- **The joined part of the bulk factor (Tom: "Yes, bound it").** Restriction to the sub-modes of a group is
  multiplicative on their marker polynomials (`cutTo_mul`, with `cutTo_one`, `cutTo_add`, `cutTo_send`,
  `cutTo_prod`). **`bulkPoly_joined`**: for disjoint `a`, `b`,
  `bulkPoly − cutTo a bulkPoly · cutTo b bulkPoly = cutTo a bulkPoly · cutTo b bulkPoly · (joinProd a b − 1)`,
  with `joinProd a b` the product over the groups of insertions lying inside neither `a` nor `b` of
  `1 + send T (bulk part of the pulse of T)`. So the first factor of the bulk term of `many_connected_split` is
  the unjoined part times a factor every term of which contains the bulk pulse of a group inside neither cluster;
  for a group joining a point of `a` to a point of `b`, `FareRolling.bulk_pulse_le` bounds that pulse by
  `exp(−2 (dist − 2B)/(4B + 2))` times prices. Exact identity; the numerical inequality (a norm on the marker
  polynomials, the sizes of the other factors and of the normalised polymer sum) is not written, so the bulk term
  is still not bounded as a number. Checked: single file, no build, no errors, no warnings, standard axioms.
- **The bulk term, bounded (Tom: "Yes, the inequality").** `markSize P` is the sum of the norms of the parts of a
  marker polynomial (their `Poly.price` with unit weights; submultiplicative by their `Poly.multiplication`).
  `markSize_prod_sub_one_le`: a product of factors `1 + send x c`, minus one, has size at most `∏ (1 + κ) − 1`
  when `‖c‖ ≤ κ`. **`bulk_term_le`**: for disjoint `a`, `b` and any bounds `κ T` on the bulk parts of the pulses
  of the groups `T` inside neither `a` nor `b`,
  `‖bulk term‖ ≤ markSize (cutTo a bulkPoly) · markSize (cutTo b bulkPoly) · markSize (gasUnit) · (∏_T (1 + κ T) − 1)`.
  With `FareRolling.bulk_pulse_le` the `κ T` of a group joining a point of `a` to a point of `b` is
  `exp(−2 (dist − 2B)/(4B + 2))` times prices. What it does not give: the three sizes are not bounded (they need
  their bounds on the unjoined pulses and on the polymer sum), and the product runs over every group inside
  neither cluster, including groups that contain insertions outside `a ∪ b`; when the census has only the
  insertions of `a ∪ b` these are exactly the joining groups. The polymer term and the mean over the level field
  are untouched; `ConditionalDecay` is still open. Checked: single file, no build, no errors, no warnings,
  standard axioms.
- **The decay statements restated on the level lattice (Tom: "Restate on the lattice").** Their descent takes
  insertion points that are embeddings of sites of the level where it stops; `ProjectedDecay` and
  `ConditionalDecay` asked for every site of the finest lattice. `YangMills.OnLevel C p j k x`: the site `x` of
  the lattice at cutoff `j + k` is reached from a level-`j` site by the embeddings of the steps (the hypothesis of
  their `rolling`, as a predicate). `ProjectedDecayOn`, `ConditionalDecayOn`: the two statements for insertions
  on the lattice of level `j`, at every level from some `j₀` on, with a constant independent of the level (the
  level lattices together are needed to reach all continuum points). `connected_moment_eq_descent` (exact, any
  sites), `ClustersOnLevels`, **`clustersOnLevels_of_descent`**: the two restated statements give uniform
  clustering for insertions on the level lattices. **Not done, and it is a real gap:** from `ClustersOnLevels` to
  the terminal. The proved transfer to the continuum (`hierarchy_timeClusters`) takes
  `WilsonFamily.ClustersUniformly` and uses it at the lattice points just below arbitrary continuum points
  (`mesh_step`), which are not on a level lattice; it has to be proved again with approximants on the level
  lattices and the continuity of the limit correlations (their `smooth_read`), unchecked. So the route to the
  terminal still goes through the old statements; the restated ones are what the work with their descent can
  reach. Checked: single file, no build, no errors, no warnings, standard axioms.
- **Can the continuum transfer run on level-lattice points? (Tom: "Yes, check the transfer").** Yes, by reading;
  not written in Lean. Read: `mesh_step` (`ConstructedTransfer.lean`), their `Meshes` and `VolumePoints`
  (`YM/Extraction/Limits.lean`), `embed` (`YM/Lattice/Subdivision.lean`). (1) The embedding of a coarse site is
  `wrap (count • lift x)`: the same physical point, so a level-`j` lattice point is an on-level site at every
  finer cutoff. (2) `Meshes.onK` is uniform over all lattice tuples with configuration in a compact set of
  tie-free configurations, not only the floor points `mesh_step` uses, so the cutoff limit can be taken at a fixed
  on-level configuration. (3) Volume limit by `VolumePoints` at a fixed level; the order level, period, cutoff
  matches the quantifiers of `ClustersOnLevels`. (4) Density of the level lattices, the level-independent
  constant, and continuity of the limit correlations (`Meshes.continuous`, `smooth_read`) extend the bound to all
  configurations. To do: the rerun of `mesh_step` and `hierarchy_timeClusters` with on-level configurations and
  the density step. Not read: the second half of `ConstructedTransfer.lean` (lines 262–470).
- **The rerun, first part (Tom: "Yes, rerun it").** New file `YMGap/LevelLatticeTransfer.lean` (174 lines, imports
  `ConstructedTransfer.lean`; added to the root `YMGap.lean`). `tendsto_grid_of`, and
  **`mesh_step_of_approximants`**: the mesh step of the continuum transfer for any sequences of lattice points
  converging to the continuum points, with the lattice bound asked only along those sequences. Its proof is
  `mesh_step`'s with the floor points replaced by the given sequences (the helper lemmas `tendsto_place`,
  `tendsto_place_sub` and their `YM.Extraction.Order.evaluated` were already for arbitrary sequences). Checked
  alone with `lake env lean` (no errors, no warnings, standard axioms); no build. Not done, the rest of the rerun:
  (a) the approximants on a level lattice and that they are `OnLevel` (needs the composition of their embeddings);
  (b) the volume limit at a fixed level; (c) density of the level lattices and continuity of the limit
  correlations; (d) the terminal from `ClustersOnLevels`.
- **The trace route's open input, read at its source (Tom: "look at the trace route in PLAN.md").** Read:
  `PLAN.md` §1; `TraceDoubling.lean` (header and statements); the O(3) paper's `trace.tex` lines 1–109
  (Proposition "A uniform reference-box test" and its proof) and the statement of Proposition "Preliminary mixing
  and rectangular doubling" in `preliminary.tex`. In two dimensions the input `Δ ≤ 2⁻¹⁰` at a fixed physical box
  (T8 of the plan) is proved from two separate things. (i) A preliminary estimate that needs no renormalisation:
  at every bond strength `b ≥ b₀`, local mixing and rectangular doubling hold on every torus of side at least
  `C X(b)`, `X(b) = C exp((4π − η) b)`. The true correlation length is of order `exp(2π b)`, so this asks for a
  length with exponent anything below twice the true one. (ii) The exact renormalisation: the partition functions
  at cutoffs `N ≥ K`, run to the same terminal rectangle with the bulk scalars removed, differ in logarithm by at
  most `C · (volume) · δ_K`, `δ_K = L^{−(2−υ)K}`. The reference box is taken larger than `X` (so it mixes) and
  small enough that (ii) carries the test to every finer cutoff. For Yang–Mills: (ii) is weak-coupling
  renormalisation of the kind in their library (whether it has this comparison for partition functions is not
  checked); (i) is exponential decay of the lattice theory at every coupling with a correlation length up to nearly
  the square of the asymptotic-freedom one. (i) is not known for four-dimensional lattice gauge theory; it is the
  plan's item C5. It is a weaker statement than `ReferenceGap`: any rate within a factor two in the exponent, for
  the Wilson theory at a fixed coupling. Not read: the proof of the preliminary estimate (`preliminary.tex`, its
  stiffness argument), `os.tex`, `uniqueness.tex`, `volume.tex`, the O(4) paper.
- **The bridge in two parts.** `ReferenceBridge` follows from `LevelTransfer` (clustering at level 0 gives clustering
  at every level, in physical units: `History.LevelClusters`) and `SourceBridge` (clustering at the levels `C.ref d`
  gives uniform clustering of the insertions): `referenceBridge_of_parts`. Their library reads an insertion of
  dimension `d` only at the level `C.ref d` and finer (`YM.Source.TransferData.Based`), never at level 0, which is
  why the first part is needed. For several insertions it has the descent `YM.Multi.Rolling`
  (`YM/Next/MULTISOURCE/Journey.lean`, `rolling`): exact pushes of every grouping of the insertions, with bounds, for
  points spaced by the level's cover size. Neither part is proved; the second is a formalisation on about seventy
  of their files, the first has no counterpart in their library as a statement about truncated correlations.
- **Status.** `ReferenceGap` is open: what is missing is the levels below the reference level, on coarser lattices,
  from coupling about `10⁶` down to the threshold; their method needs small fields at each step and stops at level 0.
  `ReferenceBridge` is not proved: their library transfers each insertion through the levels (`Family.factory`), but
  has no statement that the transfer keeps exponential decay. `Challenge.lean` is unchanged, with its one `sorry` at
  `OneScaleInequality`; this file is a second route with two hypotheses and no `sorry`.

The (2,3,n) ladder (2026-11-15, `LadderGap.lean`; Mathlib only, not on the route to the terminal).

- **What it is for.** Tom's picture of the triangle ladder in the Riemann visualizer: sphere for `n ≤ 5`, plane at
  `n = 6`, hyperbolic plane for `n ≥ 7`, a cusp at `n = ∞`, with a gap created toward `n = ∞`; and his pointer to the
  rotation, the Wick rotation and the fold. The record is §3.20 of
  `thesis_final/09_strong_yangmills_qed_precision/OPENAI_YM_THESIS_MECHANISMS_2026-11-14.md`.
- **The ladder.** `excess n = π(1/n − 1/6)`, its sign on the three sides, `ladderGap n A = π(1/6 − 1/n)/(4A)`: zero at
  `n = 6`, increasing in `n`, below `π/(24A)` and tending to it (`ladderGap_tendsto`).
- **Rotation, Wick rotation, fold.** On the `(q+1)`-regular tree a rotation by `θ` has energy `q + 1 − 2√q cos θ`,
  at least `(√q − 1)²`; the corner of order `n` tends to exactly that as `n → ∞` (`rotEnergy_tendsto`). With
  `θ = iu` the cosine becomes `cosh` and the energy is zero at `u = ½ log q`, the vacuum (`wickEnergy_photon`). The
  contraction factor off the vacuum is `2√q/(q+1) = 1/cosh(½ log q)` (`contraction_eq_sech`). In the plane the same
  is `s(1 − s)`: `¼ + r²` on the fold's fixed line, `¼ − u²` after the Wick rotation, zero at `u = ½`.
- **The bound.** `hardy_halfline`, `mckean_halfplane`, `ladder_massGap`: for `n > 6` the Dirichlet energy on the
  half-plane of curvature `−κ`, `κ·A = π(1/6 − 1/n)`, is at least `ladderGap n A` times the squared norm.
- **The curvature.** `conformalCurvature` is Liouville's formula `−(1/(2λ)) Δ log λ` for a conformal metric
  `λ(dx² + dy²)`; `halfPlane_curvature`: for `λ = 1/(κ y²)` it is `−κ` wherever `y > 0`. `energy_conformal` is the
  conformal invariance of the energy density, and `ladder_massGap'` the bound with the norm written `∫ f² λ`.
- **From the Riemann tensor.** OpenAI's `gaussianCurvature` (their mathematics library, openai/math) is defined
  from the Riemann tensor of a two-dimensional metric. Three of their files are copied unchanged into `OAI/`
  (lib `OAIVendor`, hashes in `OAI.sha256`) and compile at this pin. `gaussianCurvature_hyperbolic`: the warped
  metric `ds² + e^{2√κ s} dv²` has curvature `−κ`; `halfPlane_pullback`: the half-plane metric is that warped metric
  in the coordinates `(s, v) ↦ (√κ v, e^{−√κ s})`.
- **Gauss–Bonnet for the triangle.** For `0 < θ < π/6` the triangle bounded by the line `x = 0`, the unit circle
  and the circle of centre `(triCen θ, 0)`, radius `triRad θ`, has angles `π/2`, `θ`, `π/3` (`tri_vertices`,
  `tri_angles`) and area `π/6 − θ` in the metric `(dx² + dy²)/y²` (**`gaussBonnet_triangle`**); for `θ = π/n` that
  is `π(1/6 − 1/n)` (`triArea_ladder`). **`ladder_gap_of_triangle`** is the gap statement with the triangle's own
  area and no hypothesis left on curvature or area.
- **The area as a 2D integral, and the sides as geodesics.** `setIntegral_between` (Fubini on the region between
  two graphs, by the method of rh-lean's `one_sided_riesz/TailPrimitive.lean`) and `triArea_eq_setIntegral`: the
  area is the integral of `1/y²` over the triangle's region. `vertical_isGeodesic`, `circle_isGeodesic`: in Mathlib's
  upper half-plane a vertical line and a half-circle centred on the boundary carry the hyperbolic distance as the
  parameter difference; `tri_sides_geodesic`: each pair of the triangle's vertices lies on one of them.
- **Not in Lean.** That Mathlib's hyperbolic distance is the distance of the metric `(dx² + dy²)/y²` (Mathlib
  defines it by formula); that OpenAI's `gaussianCurvature` is independent of the coordinates. The sphere side and
  the sharpness of `¼`. The statement is about the tiled plane, not a compact quotient (Klein quartic, Bolza
  surface). An earlier version of this paragraph said Mathlib has no Riemannian curvature; that was written
  without checking.
- **It does not touch the open statement.** Wilson's lattice is flat, the `n = 6` rung. Using the hyperbolic side
  would need a map from the Yang–Mills states off the vacuum to a space where such an operator dominates their
  transfer operator; none is here.

Where more of their Lean is. The whole submission (9,564 files) is in `~/Developer/rh-lean/intake/raw/yangmills_ym/`,
and `~/Developer/rh-lean/dag/YM_MAP.md` indexes what bears on Yang–Mills there. The part this project imports is in the Layout table. Their
`YM/Hilbert/Kolmogorov.lean` (`YM.Kernel.host`: a positive kernel gives a Hilbert space) is the general form of the
construction in `MomentOperator.lean`. Their `YM/Compact/State.lean` (a spectral measure for each vector, by
Riesz–Markov) is what a spectral measure for the operator of `ChannelOperator.lean` would use; it is in the copied
closure and `YMGap` does not use it.

The 2D test (2026-11-15). The thesis's curvature functional followed along exact blocking in 2D is recorded in
`thesis_final/09_strong_yangmills_qed_precision/review_checks_2026-11-15/blocking_curvature_2d/`. It does not test the
open step (blocking is exact in 2D and clustering of local observables is trivial there). It shows that the
functional's threshold is the condition that the coarse fundamental character coefficient is small, and that the
functional rises along an exact flow toward strong coupling.

What to keep in mind:

- `ConstructedLatticeContraction` is the mass gap problem. Its one addition to the submission's theorem is the
  one-scale inequality on the Wilson lattice measures of the family. It is equivalent to the inequality of the
  limit (`ConstructedBlockContraction`: one step of the blocked transfer operator of the mixed theory contracts by
  `w < 1` off the vacuum; `constructedLatticeContraction_iff_block`), it gives the mass gap, and it follows from
  uniform clustering (`constructedLatticeContraction_of_uniform`); all proved. Not proved: that a mass gap of the
  mixed theory gives the inequality of the limit back (standard spectral theory). It is not known for any gauge
  group in four dimensions, and nothing here bears on it.
- The open statement of `Challenge.lean` is now `OneScaleInequality`: the inequality for every family with their
  data `Final`, with no existence part. Their theorem `YangMills.constructed`, built here, supplies the family.
  `OneScaleInequality` is universal in the family, because their theorem is an existence statement; it implies
  `ConstructedLatticeContraction` (`constructedLatticeContraction_of_inequality`) and is stronger than it in its
  quantifier.
- No analysis input remains on the route. `TransferInput` and `EuclideanInput` are off it: the transfer step
  (`hierarchy_timeClusters`) and the Euclidean vectors (`hierarchy_euclideanVectors`) are proved for the hierarchies
  of their construction. For an arbitrary hierarchy with the public properties the first would need pointwise
  limits, which the public `wilson` field does not give (it gives convergence after smearing; their library's
  `PointLimits` gives the pointwise form), and the second the Wightman-to-Euclidean dictionary.
- The definitions of clustering are written here. The lattice one (`ClustersUniformly`) and the continuum one
  (`TimeClustersAt`) are now joined by a proof (`hierarchy_timeClusters`) and the continuum one is used by the
  spectral step, so the two fit each other and the route. Whether `ClustersUniformly` is the right statement of
  the physics is still a judgement: it asks for a bound pointwise in the positions, with a constant depending on
  the insertions and the shape. `PhasesAgree` is no longer an input: it is derived from clustering through their
  phase decomposition (`hierarchy_phasesAgree`). From the public specification alone it could not be derived,
  because that does not say what the phases are. The open statement no longer uses either definition of
  clustering: `ContractsAt` is stated on their chamber, with their heat semigroup and their vacuum.
- No family of the strong-coupling theorems above satisfies `WilsonRegularity`, so none of them supplies an
  instance of `ClustersUniformly` on the submission's sequence.

Checked 2026-11-15: `lake build YMGap` succeeds (18174 jobs, about 9,470 of them their library); `#print axioms` on the
theorems of the thirty-six earlier files of the default target, and on the theorems named in the headers of
`ConstructedVectors.lean`, `ConstructedTransfer.lean`, `ConstructedPhases.lean`, `BlockContraction.lean`,
`LatticeContraction.lean`, `SmearedVectors.lean`, `TheirTheorem.lean`, `PlaquetteActivity.lean`,
`PlaquetteWeightClustering.lean`, `GoldenTree.lean`,
`GoldenArithmetic.lean`, `PrimeTrees.lean` and `PlaquetteTree.lean`, gives `propext`, `Classical.choice`, `Quot.sound`.
The only `sorry` in the project is the one named open statement in `Challenge.lean` (`lake build YMGap.Challenge`
reports exactly one, at `oneScaleInequality`). Since the evening of 2026-11-15 that `sorry` is `wordLossContraction`
(see "The terminal from the gap inequality alone", "The terminal from decay of single words" and "The open
statement as a contraction of the loss" below). `Challenge.lean` and `LossContraction.lean` were compiled alone with
`lake env lean`; `PhaseGap.lean` and `WordDecay.lean` have since been compiled by `lake` as imports of a
single-file check. No whole build has been run since 13:56 on 2026-11-15.

Added after that build and not yet built by `lake`: `LadderGap.lean` and the three `OAI/` files (new lib `OAIVendor` in `lakefile.toml`). Checked without a build: the three `OAI/` files compiled with `lean -o` into a scratch directory, and `LadderGap.lean` checked against them with `lean` (no errors, no warnings; `#print axioms` on its main theorems gives the same three axioms). `ReferenceLevel.lean` was checked alone with `lake env lean` against the built project (no errors, no warnings, same three axioms). `LadderGap.lean` and `ReferenceLevel.lean` are in the root import list; the whole project has not been rebuilt since.

## The open statement as a gap inequality and a unique vacuum (2026-11-15)

Tom: read Turok's papers and see what applies here ("the ward, perfect squares, sheets swap", "the Krein index and
the φ⁴ scalar field", "his entropy and loop stuff"), then "start getting the stuff you found into the ym lean". The
reading is recorded in `thesis_final/09_strong_yangmills_qed_precision/OPENAI_YM_THESIS_MECHANISMS_2026-11-14.md`
§3.21, and the plan is `PLAN.md` in this folder. Six files came out of it (three here, three in the next section).
None of them proves the open statement.

**The split (`SecondDifference.lean`).** Write `T = e^{−2ℓH}` on the Osterwalder–Schrader space of the mixed table.

- `GapAbove V ℓ κ`: for every vector `u`, `κ‖u‖² − (1+κ)‖e^{−ℓH}u‖² + ‖e^{−2ℓH}u‖² ≥ 0`. This is
  `⟪u, (1 − T)(κ − T)u⟫ ≥ 0`: the spectrum of `T` lies in `[0, κ] ∪ {1}`. No vacuum component is subtracted, because
  the polynomial vanishes at the eigenvalue 1 of the vacuum and that eigenvalue is exact (`E_omega`).
- `gapAbove_iff_dissipation`: the same as `‖e^{−ℓH}u‖² − ‖e^{−2ℓH}u‖² ≤ κ(‖u‖² − ‖e^{−ℓH}u‖²)`: the loss in one step
  contracts by `κ` in the next. `gapAbove_iff_squares`: the same as `‖(T − c)u‖² ≥ r²‖u‖²`, `c = (1+κ)/2`,
  `r = (1−κ)/2`, a difference of two squares. In the continuum these read `‖Hu‖² ≥ Δ⟪u, Hu⟫`.
- **`gapAbove_of_contractsAt`**: `ContractsAt V ℓ w` gives `GapAbove V ℓ w²` (Cauchy–Schwarz, `norm_E_sq_le`).
- **`contracts_off_ground_of_gapAbove`**: `GapAbove V ℓ κ` gives `‖e^{−ℓH}v‖² ≤ κ‖v‖²` for every `v` orthogonal to
  the ground space (the vectors fixed by the semigroup). Their `Semigroup.emerges` and a monotone sequence; no
  spectral theory. This is the step listed above as not proved ("a mass gap of the mixed theory gives the
  inequality of the limit back").
- **`contractsAt_iff_gapAbove_and_uniqueHeat`**: for `0 < ℓ`, `0 ≤ w < 1`:
  `ContractsAt V ℓ w ↔ GapAbove V ℓ w² ∧ V.UniqueHeat`.
- `LatticeGapAbove C f s κ`: for every finite combination `F` of smeared words and every `ε > 0`, on all large
  volumes and fine lattices, `κ Re⟨(θF)^* F⟩ − (1+κ) Re⟨(θF)^* F_s⟩ + Re⟨(θF)^* F_{2s}⟩ ≥ −ε`. Only reflected
  two-point pairs enter; the expectation `⟨F⟩` does not. **`gapAbove_of_lattice`**,
  **`latticeGapAbove_of_gapAbove`**: for the submission's construction it is equivalent to `GapAbove F.α.room ℓ κ`
  with `s = 2ℓ`. **`latticeBlockContraction_iff_gap_and_uniqueHeat`**:
  `LatticeBlockContraction C p (2ℓ) κ ↔ LatticeGapAbove C p (2ℓ) κ ∧ F.α.room.UniqueHeat`.
- `OneScaleGap` (every family with the data `Final` satisfies `LatticeGapAbove` at some `ℓ > 0`, `κ < 1`),
  `VacuumUnique` (for every family with the data `Final`, the ground space of the mixed theory is the vacuum line).
  **`oneScaleInequality_iff_gap_and_vacuum`**: `OneScaleInequality ↔ OneScaleGap ∧ VacuumUnique`.
  `jointExistenceWithGap_of_gap_and_vacuum`.

What this says about the open statement. It is two statements, the first two open items of the assessment of the
submission: the mass gap and the uniqueness of the vacuum. `OneScaleInequality` would be false if the mixed state
had more than one phase, even with a gap in each phase. `Challenge.lean` is unchanged: it still has the one
`sorry`, `oneScaleInequality`.

Not proved. That `OneScaleGap` alone gives the terminal. The route uses the unique vacuum to identify the selected
phase with the mixed state (`phasesAgree_of_uniqueHeat`); the Euclidean vectors are those of the selected phase;
the lattice measures see only the mixed state. A lattice form of `VacuumUnique` (the connected reflected pair of
`F` with `F_t` tends to zero as `t → ∞`, with no rate, uniformly along the family) is not written.

**The centre symmetry (`CenterSymmetry.lean`).** If the gauge group contains a scalar matrix `z = ω·1`, multiply by
`z` every link in the direction `a` that starts on the hyperplane `x_a = t₀`. A plaquette meets that sheet of links
twice with opposite orientation or not at all, so `wilsonEnergy` is unchanged; `haar` is taken invariant under left
multiplication. Then `wilsonLaw` is invariant at every real `β` on every lattice
(`integral_wilsonLaw_centerTwist`). A Wilson loop along `γ` is multiplied by `ω ^ crossing a t₀ γ`
(`wilsonLoop_centerTwist`), so it has expectation zero unless that power is one
(`integral_wilsonLoop_eq_zero_of_crossing`); the straight line winding once around the torus crosses once
(`crossing_polyakovLine`): **the Polyakov loop has expectation zero at every coupling**
(`integral_polyakovLine_eq_zero`). Hypotheses: `IsScalar z ω` and `haar.IsMulLeftInvariant`; that a simple
`GaugeGroup` has such a `z`, and that normalised Haar measure is left invariant, are not proved from the public
structure. Not formalised: the sectors of the space of states under the twist, the partition function with twisted
boundary conditions as a trace with the twist inserted, any bound on a loop that does not wind.

**Squares (`KreinSquares.lean`).** `wilsonEnergy_eq_sum_sq`: for a unitary matrix `Σ|δ_ij − M_ij|² = 2N − 2 Re tr M`,
so `wilsonEnergy U = Σ_p ‖1 − U_p‖²/(2N)`. `WilsonReflection.odd_le_even`: with `4 Re(a b̄) = |a+b|² − |a−b|²`,
reflection positivity is `∫|φ(pos) − φ(neg)|² ≤ ∫|φ(pos) + φ(neg)|²` for an observable `φ` of the positive half.

Checked 2026-11-15, each file alone with `lake env lean` against the existing build (no `lake build` was run, so
there are no compiled outputs for these three files yet): no errors, no warnings; the axioms of
`oneScaleInequality_iff_gap_and_vacuum`, `jointExistenceWithGap_of_gap_and_vacuum`,
`integral_polyakovLine_eq_zero`, `wilsonEnergy_eq_sum_sq` and `WilsonReflection.odd_le_even` are `propext`,
`Classical.choice`, `Quot.sound`. `YMGap.lean` imports the three files, so the next `lake build YMGap` compiles
them.

## The twisted partition function and the trace route (2026-11-15)

Tom: "twisted trace should be done … canvass rh-lean with the reflection … or might be in the openai bridge",
"mobius". The plan that came out of it is `PLAN.md`. Three more files; none proves the open statement.

**The twisted partition function (`TwistedTrace.lean`).** For an integer function `k` on the links, `linkTwist z k`
multiplies the link `e` by `z^{k e}`; a Wilson loop along `γ` is multiplied by `ω` to the pairing of `k` with `γ`
(`wilsonLoop_linkTwist`). For an integer function `n` on the plaquettes, `twistedEnergy ω n` is
`Σ_p (1 − Re(ω^{n p} W_p))` and `twistedPartition β haar ω n` its partition function; at `n = 0` it is the Wilson
one (`twistedEnergy_zero`). Twisting the links by `k` adds the coboundary of `k` to `n`
(`twistedEnergy_linkTwist`), so **`twistedPartition_add_coboundary`**: the twisted partition function depends on
the twist only modulo coboundaries (the sheet of twisted plaquettes can be moved), and
**`twistedLoop_add_coboundary`**: moving it across a loop multiplies the loop by `ω` to minus the pairing.
**`twistedPartition_ratio_bounds`**: `e^{−2|β|A} Z ≤ Z_twisted ≤ e^{2|β|A} Z` with `A` the number of twisted
plaquettes. Hypotheses as in `CenterSymmetry.lean`. Not formalised: the twisted partition function as the trace of
the transfer operator with the twist inserted; any bound that makes the ratio tend to one.

**The doubling criterion (`TraceDoubling.lean`, `TraceConcentration.lean`).** OpenAI's proofs of a mass gap for the
two-dimensional `O(3)` and `O(4)` models (`openai-math/`, result family 215; no Lean of theirs for this part) get a
gap uniform in the volume from one inequality between partition functions of tori. With `L n w` the logarithm of
the partition function of the torus with periods `n`, `w`:

- `p = 2L(n,w) − L(2n,w)`, `q = 2L(n,w) − L(n,2w)`, `Δ = 4L(n,w) − L(2n,2w)`; `Δ = 2p(n,w) + q(2n,w) = 2q(n,w) + p(n,2w)`;
  an area term `c·n·w` cancels in `Δ` (`delta_add_area`).
- `Positivity L` (a hypothesis): `p, q ≥ 0`, and each squares when its own direction is doubled.
- **`delta_double`**: `Δ(n,w) ≤ 2⁻¹⁰` gives `Δ(2n,2w) ≤ 64 Δ(n,w)²`. **`delta_iterate`**:
  `Δ(2ᵏn, 2ᵏw) ≤ (1/64)(1/2)^{2ᵏ}`. **`gap_of_delta`**: with `r w` the ratio of the second to the first transfer
  eigenvalue at spatial period `w`, `r(2ᵏn) ≤ e^{−(log 2)/n}` for every `k`.
- `TraceConcentration.lean` proves the one-direction hypotheses for a finite spectrum: `Spectrum.p_nonneg`,
  `one_add_s_le_exp`, `ratio_pow_le`, `p_double_le`.

Not done, in the order of `PLAN.md` §1: the two directions joined; countably many eigenvalues; four directions;
Wilson tori with unequal periods and their transfer operators; the passage from the gap of the transfer operators
to `LatticeGapAbove` and `VacuumUnique`; and the input itself, `Δ ≤ 2⁻¹⁰` at one box of fixed physical size along
the family, which is open.

Checked 2026-11-15 as the three files of the previous section were (each alone, no build): no errors, no warnings;
standard axioms for `twistedPartition_add_coboundary`, `twistedLoop_add_coboundary`,
`twistedPartition_ratio_bounds`, `delta_iterate`, `gap_of_delta`, `Spectrum.p_double_le`, `Spectrum.ratio_pow_le`,
`Spectrum.one_add_s_le_exp`. To let later files import them without a build, `.lake/build/lib/lean/YMGap/` has
outputs written by `lake env lean -o` for `CenterSymmetry`, `TwistedTrace`, `TraceDoubling` and
`TraceConcentration`; the next `lake build` replaces them.

## The Krein index and the swap (2026-11-15)

Tom: "Krein index + swap". The thesis's proofs under those names were read in full
(`brandt_bridge/BrandtBridge/KreinLanger.lean`, `BrandtTower.lean`, `PontryaginPencil.lean`, `PencilGaps.lean`,
`LocalWeil.lean` §0–§2; rh-lean's `RHClose/KreinHeckeTwistedMoment.lean`, `RiemannHypothesis/Phi4Scalar.lean` and its
note). The record is the mechanisms note §3.23.

The Brandt tower's pencil form is `pen ℓ u v = 4ℓ⟪u,v⟫ − ⟪T_ℓ u, T_ℓ v⟫`. It is nonnegative off the photon
(Ramanujan at `ℓ`, Deligne's theorem, a field of the structure), negative on the photon, so its Krein index is at
most one; the Fricke swap fixes the photon, so the odd sector has no ghost. `ContractsAt V ℓ w` is the same
statement for the Wilson transfer step with the vacuum in place of the photon and `w` in place of `2√ℓ`: the open
statement of this project is Ramanujan at one prime for the transfer step.

`KreinPencil.lean` carries over what the thesis proves on top of that field. For the transfer step every
implication reverses, so each is a form of the open statement:

- `contractsAt_iff_pencil_paid`: `w²‖u‖² − ‖e^{−ℓH}u‖² + (1 − w²)|⟪Ω,u⟫|² ≥ 0` for every `u`.
- `contractsAt_iff_no_negPlane`: the pencil has no negative-definite plane (`0 ≤ w < 1`).
- `Swap.contractsAt_iff_even_odd`: with a swap, the odd sector (nothing subtracted) and the even sector off the
  vacuum. No swap of the chamber is constructed.
- `contractsAt_iff_area`: `G(e^{−ℓH}u, e^{−ℓH}v) ≤ w² G(u, v)` for all `u`, `v`, with
  `G(u,v) = ‖u‖²‖v‖² − |⟪u,v⟫|²` (`0 ≤ w ≤ 1`). This is the swap of two copies: `G(u,v)` is the squared norm of
  `u ∧ v`, and the antisymmetric part of two copies contains no vacuum.
- `TraceConcentration.Spectrum.Z_sq_sub_Z_two_mul`, `exp_p_sub_one`: the trace on that antisymmetric part is
  `(Z(n)² − Z(2n))/2`, and the defect of the doubling criterion is that trace over `Z(2n)`, the trace with the swap
  inserted.

**On Wilson's law, and the levels (same day).** Tom: "we also have level with the Grassmannian but yes Wilson's law,
make a list to do all of these"; "Corner.lean relates to the Turok work". The list is `PLAN.md` §2 G. Done from it:

- `ReplicaArea.lean`: the area statement on the lattice measures, `LatticeAreaContraction`, equivalent in both
  directions to the one-scale inequality of the limit, with the terminal (`jointExistenceWithGap_of_latticeArea`).
  It is stated with products of single-copy reflected pairs; that these are the expectation on two independent
  copies is not formalised.
- `KreinPencil.contractsAt_level`: the inequality at one level gives it at every level with the same rate
  (rh-lean's `PFLevel` is a different statement, about the Weil form; no correspondence is claimed).
- `WilsonPencil.lean`: the thesis's Wilson pencil metric at any `q`; the vacuum is its one indefinite direction.

Read for it: `openai-math/lean/OAI/Bridge/Corner.lean`, `WilsonPencil.lean`, `WardGrassmann.lean` (lines 1–120),
rh-lean's `research/notes/2026-10-24_grassmann_determinant_cluster.md`, `grassmann_ward/RESULTS.md`, and
`LIVE_PROOF.md` §7.12.11 (first 60 lines). Not done from the list: the general 2×2 minor (G3), higher Grassmann
levels (G4), a swap from a lattice symmetry (G5), the Gram-matrix form (G7), the rh-lean side (G8).

Nothing here proves the one-scale inequality. Checked 2026-11-15, each file alone, no build: no errors, no
warnings; standard axioms for the theorems named above and for `constructedBlockContraction_iff_kreinIndexOne`,
`constructedBlockContraction_iff_areaContraction`. `.lake/build/lib/lean/YMGap/KreinPencil.olean` was written by
`lake env lean -o`.

## The golden tree kernel (2026-11-15)

`GoldenTree.lean` proves the kernel statements of the thesis note
`thesis_final/15_self_energy_synthesis/paper/GOLDEN_KERR_TREE_ZETA_BRIDGE_2026-09-26.md` (§2–§3), which claimed no Lean.
The kernel itself is not a gauge theory; `PlaquetteTree.lean` connects it to the submission's plaquette action at
strong coupling. None of it bears on `ConstructedLatticeContraction`.

- The `(q+1)`-regular tree is cut at an edge: a vertex is a side of the edge and a word over `Fin q`.
- `greens_function`: for `0 < u < 1`, `K = (u/(1 − u²)) u^{d}` satisfies
  `(u⁻¹ + qu) K(x, y) − Σ_{z ∼ x} K(z, y) = δ_{xy}`.
- `reflection_positive`: across the edge the kernel has rank one,
  `Σ conj(f v) K(θ v, w) f w = C u |Σ f v u^{|v|}|²`.
- `transfer_eigenvalue`: moving the second argument one step deeper multiplies the reflected form by `u`.
  `exists_ray_transfer` feeds the ray correlator `C uⁿ` to `exists_moment_operator` and gets a self-adjoint `T` with
  `‖T‖ ≤ u`.
- The golden values, `q = 3` and `u = φ⁻² = 3 − φ²`: `golden_greens_function` (`β = 6 − √5`, `C = 1/√5`), `golden_gap`
  (`−log u = 2 log φ`), `golden_residue` (amplitude × gap `= 2 log φ/√5`), `golden_line` (on the line the same kernel
  is the Green's function of `−Δ + 1`), `amplitude_fixed_point` (with `u = (1 − κ)/(1 + κ)` the amplitude returns `κ`
  exactly at `κ = 1/√5`), `exists_golden_transfer` (`‖T‖ ≤ φ⁻²`).
- Not proved: the Gaussian measure with this covariance and reflection positivity of all its cylinder observables;
  that `dist` is Mathlib's graph distance for this adjacency.
- The φ box (rh-lean's golden fold, `RH.Window.zeta_ne_zero_of_golden_fold`: a form written as `‖A g‖² − ‖K (A g)‖²`
  with `K` contracted by `φ⁻¹` is at least `φ⁻¹‖A g‖²`). `tree_fold`: the reflected form of `f` minus its reflected form
  against the one-step translate is `‖A f‖² − ‖K (A f)‖²`, `A` linear and `K` multiplication by `√u`. **`golden_fold`**:
  at the golden weight `K` contracts by exactly `φ⁻¹` and physical minus internal is exactly `φ⁻¹` times physical.
  `sqrt_eq_one_sub_iff`: the contraction equals the gap, `√u = 1 − u`, exactly at `u = φ⁻²` (the golden orbit's local
  weight one, rh-lean's `golden_halfTrace_unique`).
- Orbits and tilts. `kernel_reflect_tilt`, `reflection_null`: the reflected form depends on the two words through their
  depths only, and a difference of two vertices at one depth on different branches is null; the reflected two-point
  form has one frequency, the radial one. `goldenClass_physical`, `goldenClass_internal`, `tilt_orthogonal`: the class
  `[[2,1],[1,1]]` of trace 3 stretches the direction of slope `1/φ` by `φ²` and shrinks the perpendicular one by `φ⁻²`.
  `double_tilt`: twice that tilt has tangent 2. `golden_spectral_parameter`: the golden point is the tree eigenvalue
  `3^σ + 3^{1−σ}` at `σ = 2 log φ/log 3 ≈ 0.876`, strictly between the balance point `1/2` and the photon `1`.
- The golden point against `7/8` (Tom: "that 7/8 is the upper bound in Riemann, now in d4"). `seven_eighths_lt_goldenSigma`:
  `σ > 7/8`, because `φ¹⁶ = (2207 + 987√5)/2 > 3⁷ = 2187`. The value is `σ = 0.8760357590`. In the Riemann record
  (`brandt_bridge/LIVE_PROOF.md` §0) `7/8` is the edge of OpenAI's zero-free region, lowered there to `0.87495702`
  (unconditional) and `0.873879` (golden conditional); `σ` is `0.00104` above `7/8` and `0.00108` above the record.
  `7/8` is the continued-fraction convergent `[0; 1, 7]` of `σ` (next partial quotient 14). Of the trees, only degree 4
  gives this: `2 log φ/log q` is `1.39, 0.876, 0.694, 0.598` at `q = 2, 3, 4, 5`, and `u + u⁻¹ = 3 = q` only at `q = 3`.
  Not established: any derivation of one number from the other. On the tree the golden point is a point of the
  resolvent set, on the zero-free side of the bound.
- The three frequencies (`PrimeTrees.lean`; Tom's cell `{2, 3, 5}`). `spectral_greens_function`: for `q ≥ 2`, `s > 0` the
  kernel with weight `q^{−s}` is the Green's function of `(q^s + q^{1−s}) − A`, the tree eigenvalue of spectral
  parameter `s`. `photon_greens_function`: at `s = 1` the weight is `1/q`, the amplitude `q/(q² − 1)`, the eigenvalue
  the photon's `q + 1`, and the gap `log q` (`photon_gap`, `photon_transfer`). The cell is the product of the trees at
  2, 3, 5 at their photon points: `cellKernel_eq` (the kernel is `(5/96)/N`, `N = 2^{d₂} 3^{d₃} 5^{d₅}`),
  `cell_greens_function`, **`cell_transfer`** (steps `(n₂, n₃, n₅)` multiply the reflected kernel by
  `exp(−(n₂ log 2 + n₃ log 3 + n₅ log 5))`), **`log_two_three_five_independent`** (the three rates are
  incommensurable). `golden_gap_eq_sigma_mul`: on the tree at 3 the golden gap is `σ` times the photon gap.
- The plaquette action (`PlaquetteTree.lean`; Tom: "this should connect to plaquette action"). Two connections.
  (1) `GoldenTree.ihara_form`: the tree kernel inverts `1 − uA + qu²` up to the factor `u`. That operator is the one of
  the Bass determinant and of the Kazakov–Migdal lattice gauge model at its tuning (rh-lean
  `intake/raw/plans_2026-11-11/ihara_km/`, `extended_ihara_regular`, `gKM_det_eq_ihara`); with gauge links its
  determinant generates the Wilson loops along reduced cycles at weight `u` per step, the plaquette at `u⁴` (the cited
  expansion, not proved here or there). (2) For the submission's Wilson plaquette action, `time_clustering_tree`: a
  connected correlation at time distance `m` is at most a constant times the tree kernel along a ray with weight per
  step `plaquetteWeight β = 63(e^{4|β|} − 1)`, the plaquette activity times three times the number of plaquettes
  meeting a plaquette. `goldenCoupling = ¼ log(1 + φ⁻²/63) ≈ 1.5·10⁻³` is where that weight is `φ⁻²`.
  **`time_clustering_golden`**: for `|β| ≤ goldenCoupling` the plaquette action clusters at the rate `φ^{−2m}`.
  **`golden_plaquette_gap`**: the transfer operator of its infinite-volume limit has norm at most `φ⁻²` in every
  channel; `golden_plaquette_gap_regulator`: the gap per step is at least twice the regulator of `ℚ(√5)`. These are
  upper bounds (the constant 63 uses the true plaquette counts 6 and 21 and the factor `3 ≥ e`), at strong coupling; they do not identify the true weight per step of the
  plaquette action with `φ⁻²`, and they do not apply along the continuum sequence (`β → ∞`).
- The arithmetic (`GoldenArithmetic.lean`, on the adapted `GoldenResidue.lean`): `golden_gap_eq_regulator` (the gap is
  twice the regulator of `ℚ(√5)`), `golden_amplitude_eq_discr`, `golden_residue_eq_dedekind` (amplitude × gap is the
  residue of `ζ_{ℚ(√5)}` at 1), `golden_residue_eq_LFunction` (and is `L(1, χ₅)`).

## The terminal from the gap inequality alone (2026-11-15, evening)

Tom: "why don't you look for ways to close this for me and explore ways to reduce"; "Yes, promote it".

`YMGap/PhaseGap.lean`. The open statement was `OneScaleInequality`, which is the gap inequality together with a
unique vacuum of the mixed theory (`oneScaleInequality_iff_gap_and_vacuum`). The unique vacuum was used only to
identify the selected phase with the mixed state. It is not needed:

- `norm_E_sub_orth_le`: if one step `e^{−ℓH}` contracts everything orthogonal to the ground space by `w < 1`
  (which the gap inequality gives, `contracts_off_ground_of_gapAbove`), then `‖e^{−tH}y − P_D y‖ ≤ 2w⁻¹e^{−Δt}‖y‖`
  for every vector, `Δ = −log w/ℓ`.
- `place_sandwich`, `atom_sandwich_sub_le`: their slab operators compose and an empty slab is the heat semigroup
  (`Spread.concatenate`, `Spread.blank`), so the compression to the ground space of "word, time `t`, word" is the
  product of the two compressions up to an operator of norm at most `‖A‖‖B‖ · 2w⁻¹e^{−Δt}`.
- `character_bound`, `character_sub_mul_le`: a continuous character of a star subalgebra of operators is bounded
  by a multiple of the operator norm (abstract Hilbert space; on the chamber's own types the instance search
  times out, as in their `Mixture.lean`).
- `diagonalDecay_of_off_ground`: the correlation of a phase is the value of its character on the compression
  (`Selection.Certificate.chosen`), so every phase has diagonal decay at the rate `Δ`; for the selected phase this
  is `Hierarchy.DiagonalDecay`.
- `hasMassGap_of_gapAbove`, **`jointExistenceWithGap_of_gap : OneScaleGap → JointExistenceWithGap`**.

`Challenge.lean` now leaves `oneScaleGap : OneScaleGap` open in place of `oneScaleInequality`. What this does and
does not change: the open statement is weaker (reflected two-point pairs only, no expectation value, no statement
about the vacuum; the assessors' open item 2 is no longer an input to the mass-gap terminal), and it is still the
mass gap. Nothing here proves it. Checked: `PhaseGap.lean`, `SecondDifference.lean` and `Challenge.lean` each
alone with `lake env lean`; `#print axioms jointExistenceWithGap_of_gap` gives `propext`, `Classical.choice`,
`Quot.sound`; `#print axioms jointExistenceWithGap` adds `sorryAx`. No `lake build` was run. The development file
is gone from `scratch_phase_gap/`, which keeps the axiom-check files.

## The terminal from decay of single words (2026-11-15, evening)

Tom: "are you going to find something useful to do"; "Yes, promote it".

`YMGap/WordDecay.lean`. `OneScaleGap` asks an inequality of every finite combination of smeared words. The
terminal needs less.

- `Hierarchy.MixedDiagonalDecay star Δ`: for every word `W` at strictly increasing positive times,
  `‖S(θW · τ_t W) − c‖ ≤ K e^{−Δt}` for `t ≥ t₀`, with `S` the mixed correlations `T.correlation none` and `K`,
  `t₀`, `c` depending on the word. It is `DiagonalDecay` for the mixed state.
- `inner_E_offGround`: `‖e^{−tH}(z − P_D z)‖² = ⟪z, e^{−2tH} z⟫ − ⟪z, P_D z⟫`. `mem_groundDecaying_of_inner`: if
  `⟪z, e^{−tH} z⟫` converges exponentially to any limit, the limit is `⟪z, P_D z⟫` and the part of `z` orthogonal to
  the ground space decays at that rate.
- `contracts_off_ground_of_groundDecaying`: if every word decays so, one step `e^{−ℓH}` contracts everything
  orthogonal to the ground space by `e^{−Δℓ}` (decay for large times is decay from time zero with constant one;
  the words are total; the inequality is closed).
- `hasMassGap_of_mixedDiagonalDecay`, **`jointExistenceWithGap_of_mixedWordDecay : MixedWordDecay →
  JointExistenceWithGap`**, through `PhaseGap.lean`.
- **`mixedWordDecay_of_gap : OneScaleGap → MixedWordDecay`**: the new open statement is implied by the previous
  one. The converse is not written.

`Challenge.lean` now leaves `mixedWordDecay : MixedWordDecay` open. Chain, each arrow proved:
`OneScaleInequality → OneScaleGap → MixedWordDecay → JointExistenceWithGap`. The open statement is weaker and is
still the mass gap; nothing here proves it. Checked: `PhaseGap.lean`, `WordDecay.lean`, `Challenge.lean` and
`MassGap.lean` each alone; `#print axioms` on the two new theorems gives `propext`, `Classical.choice`,
`Quot.sound`; on `jointExistenceWithGap` it adds `sorryAx`. No `lake build` was run.

## The mass gap in complex time (2026-11-15, evening)

Tom: "complex time"; "Yes, promote it".

`YMGap/ComplexTime.lean`, on the public objects (it imports only `EuclideanGap.lean`). rh-lean's
`kerr_complex_time` has the boost that becomes a rotation at imaginary time. Here, for a state `ψ` with
energy–momentum measure `μ_ψ`, `F_ψ(τ) = ∫ e^{−τE} dμ_ψ` for `Re τ ≥ 0`.

- `WightmanTheory.HasMassGap.complexTime`: a mass gap `Δ` and the spectrum condition give
  `‖F_ψ(τ) − μ_ψ{0}‖ ≤ μ_ψ(univ) e^{−Δ·Re τ}` for every state, uniformly in `Im τ`.
- `WightmanTheory.W0.complexTime_imaginary`: `F_ψ(is) = ⟪ψ, U(−s e₀)ψ⟫`, the real-time evolution.
- `Hierarchy.diagonalDecay_of_hasMassGap`, **`Hierarchy.hasMassGap_iff_diagonalDecay`**: for a hierarchy with
  Euclidean vectors the mass gap `Δ` is exactly `DiagonalDecay` of the selected phase at the rate `Δ`.

What it is: a restatement of the gap and the converse of `hasMassGap_of_diagonalDecay`. What it is not: a proof of
decay, a statement about the mixed state (`MixedWordDecay` is untouched), or anything built on the two fixed
points and the sheet swap of the Kerr notes. Checked alone; `#print axioms` on `HasMassGap.complexTime` and
`hasMassGap_iff_diagonalDecay` gives `propext`, `Classical.choice`, `Quot.sound`. No `lake build` was run.

## The open statement as a contraction of the loss (2026-11-15, evening)

Tom: "now perfect squares, ward, phi krien should make more sense"; "and the proof should reduce now"; "and just
tweak the born rule"; "Yes, promote it".

`YMGap/LossContraction.lean`. For a word `W` write `C(t) = S(θW · τ_t W)` in the mixed state and, for a time step
`s`, `D_k = Re C(ks) − Re C((k+1)s)`, the loss of step `k`.

- `Hierarchy.MixedLossContraction star s κ`: for every word, `D_{m+1} ≤ κ D_m` for arbitrarily large `m`.
  `WordLossContraction`: every family with the data `Final` has it for some `s > 0`, `0 < κ < 1`.
- **`wordLossContraction_iff_mixedWordDecay`**: it is `MixedWordDecay` without the constant, the starting time and
  the limit. `jointExistenceWithGap_of_lossContraction`: the terminal. `wordLossContraction_of_gap`: `OneScaleGap`
  implies it.

How, in the chamber of the mixed table, with `z` the vector of the word and `h = s/2`, where
`D_k = ‖e^{−khH}z‖² − ‖e^{−(k+1)hH}z‖²` (`wordLoss_eq_loss`):

- The Born rule at two times: `⟪e^{−pH}z, e^{−qH}z⟫ = ‖e^{−rH}z‖²` for `p + q = 2r` (`inner_E_E`).
- Perfect squares: `D_{k+1}² ≤ D_k D_{k+2}` (`loss_sq_le`, from the Cauchy–Schwarz inequality of the form
  `‖y‖² − ‖e^{−hH}y‖²`, `sq_re_inner_sub_le`), so a contraction at a late step holds at every earlier one
  (`contract_of_later`).
- Ward: the ground space is fixed exactly, so `D_k` is the same for `z` and for its part off the ground space
  (`loss_offGround`).
- Krein, φ⁴: `D_{m+1} ≤ κ D_m` is the gap form of `SecondDifference.lean` at the vector `e^{−mhH}z`
  (`loss_contract_of_form`); off the ground space it follows from one step of contraction (`gapForm_off_ground`).
- Then `‖e^{−khH}(z − P_D z)‖² ≤ D_0 κ^k/(1 − κ)` (`norm_E_nsmul_offGround_sq_le`) and the word is in
  `groundDecaying` at the rate `−log κ / s` (`mem_groundDecaying_of_loss`).

**The entropy form.** Tom: "yeah but wordloss is compresion the AI is thinking entropy with words". One step
`e^{−sH}` compresses the word, and `Hierarchy.wordCompression = log D_k − log D_{k+1}` is the compression of step
`k` in nats: minus the logarithm of the fraction of the loss that survives the step.

- `wordCompression_succ_le`: the compression never increases from one step to the next (`loss_sq_le` in nats).
  `loss_succ_le`: neither does the loss (the square `‖(1 − e^{−2hH})e^{−khH}z‖² ≥ 0`).
- `Hierarchy.MixedCompressionRate star s Δ`: at arbitrarily late steps every word's loss has vanished or is
  compressed by at least `Δs` nats. `mixedCompressionRate_iff`: it is `MixedLossContraction` with `κ = e^{−Δs}`.
  `mixedDiagonalDecay_of_compressionRate`: the rate of compression is the rate of decay.
- `WordCompressionRate`, **`wordCompressionRate_iff_lossContraction`**, `wordCompressionRate_iff_mixedWordDecay`,
  `jointExistenceWithGap_of_compressionRate`.

Not formalised: the entropy of a measure. With `C(t) = ∫ e^{−tE} dμ_W(E)` the correlation is a partition function
at inverse temperature `t`, `d²/dt² log C` is the variance of the energy, and the relative entropy of the cooled
word against the original is `−log(C(t)/C(0)) − t⟨E⟩_t`. The chamber of the mixed table has no spectral measure in
this project; what is formalised is the logarithm of the loss ratio.

`Challenge.lean` now leaves `wordLossContraction : WordLossContraction` open; `mixedWordDecay` is proved from it.
Chain: `OneScaleInequality → OneScaleGap → MixedWordDecay ↔ WordLossContraction ↔ WordCompressionRate`, and
`WordLossContraction → JointExistenceWithGap`.

What it is not: a proof of the contraction; a weaker statement (it is equivalent to `MixedWordDecay`); a finite
check (the ratio `D_{k+1}/D_k` never decreases, so the late steps are the hard ones). Read for it and not carried
over as theorems: rh-lean `intake/raw/plans_2026-11-11/born_floor`, `plans_2026-11-12/born_photon` (the Born
witness; the photon at its exact imaginary angle, zero on pole-free windows) and
`plans_2026-11-07/kerr_complex_time/NOTES.md`.

Checked 2026-11-15: `LossContraction.lean` and `Challenge.lean` each compiled alone with `lake env lean -o` (no
errors; one `sorry` warning, at `wordLossContraction`). `#print axioms` (`scratch_phase_gap/AxiomsRoute.lean`) gives
`propext`, `Classical.choice`, `Quot.sound` for `wordLossContraction_iff_mixedWordDecay`,
`jointExistenceWithGap_of_lossContraction`, `wordCompression_succ_le`, `wordCompressionRate_iff_lossContraction`
and `jointExistenceWithGap_of_compressionRate`. No `lake build` was run.

## Entropy on the walk (2026-11-15, evening)

Tom: "look at turok work please and the correspondance grep the entropy please"; "Yes, promote it". Before that:
"you're not reading the right thing", "I don't know why you keep looking at openAI". The source is the thesis, not
the submission.

Read for it, in `thesis_final/notes/Turok Correspondance/`: every line with "entropy" (grep over the
correspondence, the fifteen READ notes and the paper texts); in full `4_writeup_for_turok.md` §2c ("The five, on
one object": the `φ⁴` field, the Ward identity, the Born rule, the Krein space and the entropy on `B₂(167)`) and
§7, `8_letter_to_send.md` "Entropy on the walk", `3_synthesis_connections.md` §1–§2; and
`thesis_final/experiments/sage/ch13_engagements/THE_GAP_precise_2026-05-31.md`,
`RH_equals_YangMills_unification_2026-05-31.md`.

`YMGap/WalkEntropy.lean` (Mathlib only). A `Walk` is positive weights `π`, a nonnegative kernel `P` with row sums
one, and detailed balance `π_i P_ij = π_j P_ji`; `c_ij = π_i P_ij`.

- **`sum_rate_eq_dissipation`**, **`hasDerivAt_R`**: for a positive `f`, with `R(f) = −Σ π_i log f_i` (the letter's
  reverse relative entropy), `dR/dt = −½ Σ c_ij (f_i − f_j)²/(f_i f_j)` along `df/dt = (P − 1)f`. The thesis has
  this on `B₂(167)` (receipt `04_substrate/sage/64`, five exact trials); here it is a theorem for every reversible
  walk.
- `R_step_le`: one step does not increase `R` (Jensen and stationarity).
- `loss_eq`: `Σ π_i u_i² − Σ π_i u_i (Pu)_i = ½ Σ c_ij (u_i − u_j)²`. This is the loss of `LossContraction.lean`
  for a walk; the entropy's rate is the same sum with each square divided by `f_i f_j`.
- **`loss_log_le_dissipation`**: the entropy's rate is at least the loss of `log f`
  (`(x − y)²/(xy) ≥ (log x − log y)²`, `log_sub_log_sq_le`). A gap bounds the dissipation of entropy from below.
- `Walk.ofRowSum`: a nonnegative matrix with constant row sum that is self-adjoint for positive masses gives a
  walk. That is the shape of a Hecke operator with the Eichler masses.

What it is not: a proof of a gap (the identity gives the arrow, the rate is the gap); Münch's `W = tI + N` (a
computation in the thesis, and the write-up says its chain of theorems does not compose); the Yang–Mills transfer
step as a `Walk` (on the lattice the step between time slices is a conditional expectation; not written; the limit
space has no positive functions); `B₂(167)` itself (its matrix is not in this project).

Checked 2026-11-15: compiled alone with `lake env lean -o`, no errors, no warnings; `#print axioms` for the five
main theorems gives `propext`, `Classical.choice`, `Quot.sound`. No `lake build` was run.

## The graph (2026-11-15, evening)

Tom: "I don't think you really undrestnd the graph for YM you are lost"; "this repo needs its own graph here".

`dag/` is the project's graph, generated from the kernel environment by `scripts/graph.py` (the reading is
`scripts/graph_body.lean`, modelled on `rh-lean/scripts/intake_graph_body.lean`). Read `dag/ROUTES.md` first and
`dag/README.md` for the rules. No status is typed in: proved, open and hypothesis are computed.

What the first reading shows (1,274 theorems in 71 modules, 29 closed statements, 51 predicates, one `sorry`):

- **Three families of routes to the terminal.** The limit: one statement about the limit theory in its forms
  (`OneScaleInequality`, the four `Constructed…` equivalents, `OneScaleGap` with `VacuumUnique`, and the class
  `MixedWordDecay ↔ WordLossContraction ↔ WordCompressionRate`, where the `sorry` is). The levels:
  `ReferenceGap` with `ReferenceBridge`, or with `LevelTransfer` and `SourceBridge`, or with `ConditionalInput` and
  `ProjectedInputRef` (`ReferenceLevel.lean`). The inputs of the first reduction (`Reduction.lean`,
  `EuclideanGap.lean`).
- **The levels feed the limit and not the reverse.** `ReferenceGap` and `ReferenceBridge` give
  `ConstructedUniformClustering`, which gives `ConstructedBlockContraction`; no theorem goes from a limit statement
  to a level statement.
- **The levels are there at every level.** For a history `A` of the submission's renormalisation group,
  `A.levelLaw N p m` is the law of the field at level `m` (cutoff `N`, volume `p`), and `A.LevelClusters m Δ` is
  exponential clustering of that law in physical units, at the rate `Δ`; `ReferenceClusters` is its level `0`
  (`referenceClusters_iff_level_zero`). The loss, compression and entropy statements of this evening exist only
  for the limit; none is stated at a level.
- Of the 29 closed statements, two are proved (`JointExistence`, their theorem, and `LorentzInput`); 27 reach the
  terminal.

To build it, the five modules that had no compiled output were compiled alone with `lake env lean -o`
(`ComplexTime`, `KreinSquares`, `LevelLatticeTransfer`, `ReferenceLevel`, `LadderGap`): no errors, no warnings.
No `lake build` was run.

## The loss and the entropy at every level (2026-11-16)

Tom: "yeah I think we want all levels"; "dones't the YM have all levels"; "Yes, every level".

`YMGap/LevelEntropy.lean`, on the levels of `ReferenceLevel.lean`. For a history `A` of the submission's
renormalisation group, `A.levelLaw N p m` is the law of the field at level `m`, from the Wilson lattice (`m = N`) to
the reference level (`m = 0`); `A.cond N p k` is the step down (the conditional mean of an observable of level
`k + 1` given the field of level `k`) and `lift` the step up (the blocking kernel).

- **The walk of a level.** `levelWalk N p k Φ = lift (cond Φ)` is a reversible walk on the fields of level `k + 1`
  with the level law as weights: it fixes the constants (`cond_const`, `levelWalk_const`: Ward), and
  `⟨Ψ · walk Φ⟩_{k+1} = ⟨cond Ψ · cond Φ⟩_k`, symmetric (`integral_mul_levelWalk`, from `integral_lift_mul`: the
  step up and the step down are adjoint).
- **The loss.** `levelLoss N p k Φ = ⟨Φ²⟩_{k+1} − ⟨(cond Φ)²⟩_k` is the mean conditional variance
  (`levelLoss_eq`), nonnegative (`cond_sq_le`, `levelLoss_nonneg`), and equal to `⟨Φ²⟩ − ⟨Φ · walk Φ⟩` at level
  `k + 1` (`levelLoss_eq_walk`). `descentLoss`, over the levels from `j + k` to `j`, is the sum of the losses of the
  steps (`descentLoss_succ`).
- **The entropy.** `levelR N p m f = −⟨log f⟩_m` (the letter's reverse relative entropy, with the level law as the
  weights). For `0 < a₀ ≤ f ≤ M`:
  `levelR k (cond f) + levelLoss k f / (4M²) ≤ levelR (k + 1) f` (**`levelR_step`**), and through every level
  `levelR j (condDownR k f) + descentLoss j k f / (4M²) ≤ levelR (j + k) f` (**`levelR_descent`**). So the entropy
  does not increase down the levels (`levelR_condDownR_le`), it is nonnegative for a density (`levelR_nonneg`), and
  the entropy lost in a step is at least the loss of that step over `4M²`. The pointwise fact is
  `−log x ≥ −log a − (x − a)/a + (x − a)²/(4M²)` for `0 < x, a ≤ M` (`neg_log_tangent`).

What it is not: a rate (nothing bounds the loss of a level step from below); the time direction at a level
(`LevelClusters m Δ` is not touched, and no transfer step in time is defined at a level: that would need reflection
positivity of the level law); any change to the open statements of the level route. The loss of
`LossContraction.lean` is per step of time and is still stated for the limit only; the loss here is per step of
the renormalisation group.

Checked 2026-11-16: compiled alone with `lake env lean -o`, no errors, no warnings; `#print axioms`
(`scratch_phase_gap/AxiomsSide.lean`) gives `propext`, `Classical.choice`, `Quot.sound` for `levelR_step`,
`levelR_descent`, `levelLoss_eq_walk`, `integral_mul_levelWalk` and `levelWalk_const`. `dag/` regenerated. No
`lake build` was run.

## A block step on E₈ (2026-11-16)

Tom: "can you use quanterion or octoanion here on e8"; "Yes, promote it".

`YMGap/E8Block.lean`. `HalfBlock.lean` reads `ℤ⁴` as the integer quaternions; `E₈` carries two multiplications of the
same kind. Found before writing: rh-lean `intake/raw/plans_2026-11-01/connect_groups/Octavians.lean` (the octonion
product from the thesis's cross product, the 240 unit octavians, their lattice closed under the product),
`plans_2026-10-31/golden_icosian/` (`NOTES.md` read in full; `IcosianGroup.lean`: the icosians, the `E₈` form as a
twisted trace, multiplication by `φ`), `plans_2026-11-01/e8fold/E8Fold.lean` (header).

- **Octonions.** `Oct.normSq_mul` (the eight-square identity): multiplication by `α` is a similarity of scale
  `√N(α)`. **`Oct.conj_mul_mul`**: `ᾱ(αx) = N(α)x`, so two half-steps are the scalar block; no associativity is
  used. `ofQ4_mul`: the quaternion half-step of `HalfBlock.lean` is this one on a quaternion line.
- **Quaternions over `ℤ[φ]`.** A point of `ℤ[φ]⁴` has reduced norm `A + Bφ`; `A` is the sum of the eight squares
  (the `E₈` form in these coordinates) and `N = A² + AB − B²` the field norm. The step up a level is multiplication
  by `φ`: a bijection of the lattice (`down_up`, `up_down`); it multiplies the squared length in one
  four-dimensional space by `φ²` and in the other by `φ⁻²` (`par_up`, `perp_up`); `N` is the same at every level
  (**`N_up`**) and is `(Σ nᵢ)² + 5 Σ_{i<j}(aᵢbⱼ − aⱼbᵢ)²` (`N_eq_sq`); `A(φx) + A(φ⁻¹x) = 3A(x)`
  (**`three_term`**); `A(φx)A(φ⁻¹x) − A(x)² = N(x) ≥ 0` (**`A_up_mul_A_down`**), the shape of `loss_sq_le`. For a
  general `α`: `A_mul`, `B_mul`, `N_mul`, `conj_mul_mul` (`ᾱ(αx) = nrd(α)x`), `mul_phi`.

What it is not: `E₈` itself (the identities are on the ambient rings; that the octavian and icosian sublattices
are closed under the products is rh-lean's and is not ported); the closed form `h₁φ²ⁿ + h₂φ⁻²ⁿ`; a gauge field, a
measure or a block kernel on these lattices; a contraction. The submission's levels are scalar blocks of odd side
on `ℤ⁴`, and the only block map for gauge fields here is the quaternion half-step of `HalfBlockKernel.lean`.

Checked 2026-11-16: compiled alone with `lake env lean -o`, no errors, no warnings; `#print axioms`
(`scratch_phase_gap/AxiomsSide.lean`) gives a subset of `propext`, `Classical.choice`, `Quot.sound` for
`Oct.conj_mul_mul`, `Ico.N_up`, `Ico.three_term`, `Ico.A_up_mul_A_down`, `Ico.par_up`, `Ico.conj_mul_mul`. `dag/`
regenerated, with `ROUTES.md` listing every theorem of this file; the graph no longer counts the lemmas Lean
generates for a structure (`inj`, `injEq`, `sizeOf_spec`, `ext`, `ext_iff`), so its count at that reading was 1,316
theorems in 73 modules. No `lake build` was run.

## The half-step between lattice classes (2026-11-16)

Tom: "so what does it unlock fo rus here"; "Yes, build it".

`YMGap/LatticeClasses.lean`. On `ℤ⁴` and `E₈` there is one lattice class, so the average over the half-steps is a
number and no gap can be stated. This file has the families with several classes.

- `HalfStepFamily ι`: classes, a norm `q`, the table `count i j` of half-steps from class `i` to class `j`, masses;
  `ward` (rows sum to `q + 1`), `balance` (Eichler). `walk`: its `Walk`. `Ramanujan`: the bound
  `Σ mᵢ (Σⱼ count i j uⱼ)² ≤ 4q Σ mᵢ uᵢ²` off the constants, a hypothesis in general.
- For any reversible walk with `Walk.Contracts κ` (one step contracts the square norm by `κ` off the constants):
  **`Walk.sqLoss_step_le`**, `sqLoss_iterate_le`: the loss of the square norm of every observable contracts by `κ`
  at every step, with nothing subtracted (`sqLoss_add_const`: the constants drop out). This is the statement
  `WordLossContraction` asks of the mixed theory, proved for a walk from its gap. **`Walk.poincare`**,
  **`Walk.dissipation_ge`**: with `κ = r²`, loss `≥ (1 − r)` variance, and the entropy is dissipated at
  `(1 − r)` times the variance of `log f`.
- For a family: `contracts` (`κ = 4q/(q+1)²`), `one_sub_r` (`1 − r = (√q − 1)²/(q + 1)`), `sqLoss_step_le`,
  `poincare`, `dissipation_ge`.
- `oneClass q` (the bound is empty, `oneClass_ramanujan`). `level11_two`, `level11_three` (two classes;
  `B₂(11) = (1 2; 3 0)`, `B₃(11) = (2 2; 3 1)`, masses `3 : 2`; the bound proved; `level11_two_sqLoss`: `8/9`,
  `level11_three_sqLoss`: `3/4`).
- **Level 167.** `brandt167` (`B₂(167)`, fifteen classes), `mass167`; `brandt167_ward`, `brandt167_balance` by the
  kernel. **`level167_two_ramanujan`**: the bound, proved from the certificate `cert167N`, `cert167a`, `cert167V`
  (`N · G = Σ a_k v_k v_kᵀ` with `G = 83(8M − BᵀMB) + mmᵀ`, checked entry by entry by the kernel, `cert167_entry`).
  **`level167_two_sqLoss`**: the loss of every observable of the fifteen classes contracts by `8/9` at every
  half-step. `level167_two_dissipation`: the entropy is dissipated at the rate `(√2 − 1)²/3`. No hypothesis.

The tables are Sage's (`BrandtModule(11)`, `BrandtModule(167)`: `hecke_matrix`, `monodromy_weights`); the
certificate is `sage scripts/cert167.sage` (rational `LDLᵀ` of `G`; its output was compared with the file). Sage's
largest eigenvalue of `B₂(167)` off the constants is `2.6393`, against `2√2 = 2.8284`.

What it is not: the lattices (the tables are tables; that they are the Brandt matrices is Sage's computation;
no quaternion order of level `p` and no half-step map between classes is constructed); Deligne's theorem (a
hypothesis in general; proved for these three tables by computation); a gauge field (the observables see the class
only; nothing here bears on `WordLossContraction` for the Yang–Mills construction). rh-lean has the bound at 167
sealed (`ramanujan167_form_nonneg`); this is a separate proof at this project's pin.

Checked 2026-11-16: compiled alone with `lake env lean -o`, no errors, no warnings; `#print axioms`
(`scratch_phase_gap/AxiomsSide.lean`) gives a subset of `propext`, `Classical.choice`, `Quot.sound` for
`Walk.sqLoss_step_le`, `Walk.dissipation_ge`, `HalfStepFamily.contracts`, `cert167_entry`,
`level167_two_ramanujan`, `level167_two_sqLoss`, `level11_two_sqLoss`. `dag/` regenerated. No `lake build` was run.

## A field over the lattice classes (2026-11-16)

Tom: "now carry it to the gauge field"; "why at 167?".

`YMGap/ClassField.lean`. `LatticeClasses.lean` is about observables of the lattice class. Here a field lives on the
lattices: `FieldFamily F X` has, for each class `i`, a space `X i` of fields and at each depth `n` of blocking a law
`μ n i`; the `q + 1` half-steps of a lattice as maps of fields (`target`, `block`, counted by the table of `F`); and
`consistent`: each half-step carries the law of depth `n` to the law of depth `n + 1` of the class it lands on.
`step Φ` averages an observable over the half-steps; `classMean n Φ` is its mean in the law of each class.

**What carries.**

- `step_class`: on an observable of the class, `step` is the walk of the family.
- **`classMean_step`**, `classMean_iterate`: the class profile of the step of any bounded observable of the field
  is one step of the family's walk on its class profile.
- **`classProfile_contracts`**: with the bound of Ramanujan and Deligne, the variance over the classes of the
  class profile of every observable of the field is multiplied by at most `4q/(q + 1)²` at every half-step. The
  dependence of a mean on the class of the lattice dies at the rate of the thesis's gap.
  `level167_classProfile`: `8/9` at level 167, no hypothesis on the bound.

**What does not.**

- **`sqNorm_of_agree`**, `step_of_agree`: an observable that reads the same value on all the `q + 1` blocked fields
  loses nothing in a step. So no contraction of the square norm of all observables of the field is a theorem of
  this setting; a blocking is made to keep the observables of long distances. The bound controls the class
  profile of an observable and not its fluctuation within a class.

**Why 167.** Nothing depends on it. The theorems are for every family with the bound; 167 is the instance whose
tables and bounds are proved in `LatticeClasses.lean`, and it is the level the thesis calls the vacuum level.
Level 11 is proved there too, for the norms 2 and 3. In the thesis the strong sector is the norm 3; it was added
the same day (next section).

What it is not: a gauge theory (no member with a gauge field is constructed; `FieldFamily.passive` only shows the
structure has members); a proof of `consistent` for Wilson's theory; anything about decay in Euclidean time.
`WordLossContraction` is untouched.

Checked 2026-11-16: compiled alone with `lake env lean -o`, no errors, no warnings; `#print axioms`
(`scratch_phase_gap/AxiomsSide.lean`) gives `propext`, `Classical.choice`, `Quot.sound` for `classMean_step`,
`classProfile_contracts`, `sqNorm_of_agree`, `level167_classProfile`. `dag/` regenerated. No `lake build` was run.

## The norm 3 at level 167 (2026-11-16)

Tom: "why at 167?"; "Yes, norm 3".

The first certificate at 167 was for the half-steps of norm 2. In the thesis the strong sector is the norm 3.
Added to `LatticeClasses.lean`:

- **`HalfStepFamily.ramanujan_of_certificate`**: for a family on `Fin n` with integer masses, a certificate
  `N · (T (4q M − BᵀMB) + (q − 1)² m mᵀ) = Σ a_k v_k v_kᵀ` (entry by entry, `N, T > 0`, `a_k ≥ 0`) gives the bound.
  The norm-2 proof at 167 is now an instance of it.
- `brandt167_three` (`B₃(167)`), `brandt167_three_ward`, `brandt167_three_balance`, `level167_three`; the
  certificate `cert167N3`, `cert167a3`, `cert167V3`, `cert167_three_entry` (by the kernel);
  **`level167_three_ramanujan`**; **`level167_three_sqLoss`** (the loss of every observable of the fifteen classes
  contracts by `3/4` at every half-step of norm 3); `level167_three_dissipation` (the entropy is dissipated at the
  rate `(√3 − 1)²/4`: the thesis's gap `(√3 − 1)²` over the four half-steps). No hypothesis.
- `ClassField.lean`: `level167_three_classProfile` (`(3/4)^k` for the class profile of an observable of a field).

`scripts/cert167.sage` now takes the norm as an argument (`sage scripts/cert167.sage 3`) and prints the table, the
masses and the certificate; its output for the norms 2 and 3 was compared with the file. Sage's largest
eigenvalue of `B₃(167)` off the constants is `3.3646`, against `2√3 = 3.4641`.

As before: tables, not lattices; observables of the class; no gauge field; `WordLossContraction` untouched.

Checked 2026-11-16: `LatticeClasses.lean` and `ClassField.lean` each compiled alone with `lake env lean -o`, no
errors, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for
`ramanujan_of_certificate`, `level167_two_ramanujan`, `level167_three_ramanujan`, `level167_three_sqLoss`,
`level167_three_classProfile`. `dag/` regenerated. No `lake build` was run.

## The lattice letter, the plaquette letter and its decay (2026-11-16)

Written up 2026-11-16 evening (Tom: "Yes, add them"); the files were committed the same day without a README entry:
`f68824ea8` (`LatticeLetter.lean`), `e416ed423` (`PlaquetteLetter.lean`), `6a0240d31` (`UnitaryCommutant.lean`),
`52822155b` (`SpecialUnitary.lean`), `223159f8c` (`PlaquetteDecay.lean`).

Where it comes from: *The Hawking–Page transition at weak coupling* (hexagon:2611.00175v1, §2) counts open letters,
each with a weight `x^E`, and then imposes Gauss's law. `HolonomyTrace.lean` turns a trace dominated by a confined
holonomy integral into a gap; `SliceGaussLaw.lean` proves Gauss's law for the submission's transfer kernel. These
files supply the letter on the lattice, from the submission's slice kernel (`YM/Slice/Hamilton.lean`, `transition`),
which has no character expansion.

- **One link** (`LatticeLetter.lean`). Each spatial link of a slice carries the kinetic factor
  `w_β(g) = e^{−β·price g}`, `g` the temporal plaquette through it. `linkZ β = ∫ w_β dg` (the vacuum: no flux on
  the link), `letter β = ⟨Re tr g/d⟩_β` (`letter_mem`: in `[−1, 1]`; `letter_zero`: the Haar mean of the
  normalised trace; `abs_letter_sub_le`: within `2(e^{2β} − 1)` of it). The one-link matrix `∫ w_β ρ` commutes with
  the representation and has trace `d · linkZ · letter`. `ScalarCommutant G` (only scalars commute with the defining
  representation) makes it `linkZ · letter · 1`, and then **`kinetic_entry`**: for the one-link step
  `(K f)(h) = ∫ w_β(h g⁻¹) f(g) dg`, every matrix entry of a link has eigenvalue `linkZ · letter`. One unit of
  fundamental flux on one link survives one time step with weight `letter` relative to the vacuum.
- **One plaquette** (`PlaquetteLetter.lean`). By Gauss's law flux closes into loops, and the smallest loop is a
  spatial plaquette. `kinetic_monomial`: the kinetic step of a product of one-link functions is the product of their
  one-link steps, times `linkZ` for every other link. `kinetic_loop`: the trace around four different links has
  eigenvalue `linkZ^{#links} · letter⁴`. The transfer weight is written with separate spatial and temporal couplings
  (`weight2 βs βt`; `weight2_same`: the submission's at equal couplings; `weight2_zero`: the kinetic step alone at
  `βs = 0`); the temporal link acts as a gauge transformation of the earlier slice and the trace of a plaquette is
  gauge invariant, so on a torus of side at least two **`kinetic_plaquette`** (every temporal gauge field) and
  **`kin_plaquette`** (the temporal field integrated) hold exactly.
- **No hypothesis on the representation** (`UnitaryCommutant.lean`, `SpecialUnitary.lean`). `ScalarCommutant` does
  not follow from the submission's `G.Simple`, a condition on the Lie algebra. `scalar_of_commute_unitary` is
  Schur's lemma for `U(d)` (reflections, then transpositions); `scalarCommutant_of_projectively_full` gives it for
  any group containing every unitary matrix up to a scalar; `exists_scalar_det_one` puts `SU(d)` in that class.
  So `kinetic_entry_unitary`, `kin_plaquette_unitary`, `kinetic_entry_su`, `kin_plaquette_su` hold with no
  hypothesis. That `suGauge n` satisfies `G.Simple` for `n ≥ 1` is not proved here.
- **Many steps** (`PlaquetteDecay.lean`; Tom: "isn't it a flip, it's ħ"). `kinStep`, the kinetic step on functions
  of a slice; `kinStep_iterate_one`: the vacuum after `t` steps is `vacuumWeight^t`; **`plaquette_decay`**:
  `(Kᵗ plaq)(X) = (Kᵗ 1)(X) · letter^{4t} · plaq(X)`, independent of the size of the slice; `plaquette_decay_flip`:
  if `letter⁴ = 1/q`, `t` steps give `q^{−t}`, the Born weight `1/q` per flip of the thesis (Ch 11 §11.4.1);
  `plaquette_decay_su`.

What it is not: anything with the spatial coupling (with `βs > 0` the plaquette is not an eigenfunction and
`letter⁴` is the leading term of its decay; no bound on the correction is proved, and `TimeClustering.lean` keeps
its cruder rate `63(e^{4|β|} − 1)`); larger loops or other representations; an identification of one lattice time
step with the thesis's flip beyond both multiplying by a fixed weight; anything on `WordLossContraction`. The
existence of the coupling with `letter⁴ = 1/q` is the next section.

Checked 2026-11-16 evening, for this entry: `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for
`letter_mem`, `abs_letter_sub_le`, `linkMatrix_comm`, `trace_linkMatrix`, `linkMatrix_eq`, `kinetic_entry`,
`kinetic_monomial`, `kinetic_loop`, `kinetic_plaquette`, `kin_plaquette`, `scalar_of_commute_unitary`,
`scalarCommutant_unitaryGauge`, `kin_plaquette_unitary`, `exists_scalar_det_one`, `scalarCommutant_suGauge`,
`kin_plaquette_su`, `plaquette_decay`, `plaquette_decay_flip`, `plaquette_decay_su`, read from the compiled modules
of those commits. The files were not recompiled for this entry. No `lake build` was run.

## The coupling of the flip and the loss of the plaquette word (2026-11-16)

Tom: "All, 1a first". Items 1a and 1c of the list of the same day.

`PlaquetteDecay.lean` had `plaquette_decay_flip`, the Born weight `q^{−t}` over `t` steps, under the condition
`letter β ^ 4 = 1/q`, and recorded that nothing showed such a coupling exists. `YMGap/LetterCoupling.lean`:

- **Continuity**: `continuous_linkZ`, `continuous_num` (parametric integrals over the compact group),
  `continuousOn_letter` on `β ≥ 0`.
- **Monotonicity**: `num_mul_linkZ_le`, **`letter_mono`**. Twice `num β₂ · Z β₁ − num β₁ · Z β₂` is the integral
  over two copies of the link of `(ret x − ret y)(w₂(x)w₁(y) − w₁(x)w₂(y))`, which is pointwise nonnegative for
  `β₁ ≤ β₂` (`two_copy_nonneg`). No derivative is taken.
- **Strong coupling end**: **`exists_letter_ge`**: for `t < 1` some `β ≥ 0` has `letter β ≥ t`. With
  `δ = (1 − t)/2`: the set where the price is below `δ/2` is open, holds the identity, so has positive Haar measure
  `m`; the vacuum weight is at least `e^{−βδ/2} m`; the integral of price against the weight is at most
  `δ Z + 2e^{−βδ}`; at `β = (2/δ) max(0, log(2/(δm)))` the second term is at most `δ Z`.
- **Zero coupling end**: **`letter_zero_eq_zero`**: a scalar `ω·1` in the group with `ω ≠ 1` makes the Haar mean of
  the trace `ω` times itself, so zero. `letter_zero_su` (`ω = e^{2πi/d}`, `d ≥ 2`), `letter_zero_unitary` (`ω = −1`).
- **The coupling**: `exists_letter_eq` (intermediate values), **`exists_letter_pow_four_eq_inv`** (`letter = q^{−1/4}`),
  `exists_letter_su`, `exists_letter_unitary`.
- **The flip without its condition**: **`plaquette_decay_flip_su`**, `plaquette_decay_flip_unitary`: for every
  `q > 1` a coupling at which `t` kinetic steps multiply the trace of every spatial plaquette by exactly `q^{−t}`
  relative to the vacuum, on every torus of side at least two, for every slice.
- **The loss of the plaquette word** (1c): `relPlaq` (relative to the vacuum, **`relPlaq_eq`**: `letter^{4k}` times
  the plaquette); `plaqLoss k = Re relPlaq k − Re relPlaq (k + 1)`, the `D_k` of `LossContraction.lean` for this word
  and kernel; **`plaqLoss_succ`**: `plaqLoss (k + 1) = letter⁴ · plaqLoss k`, with equality at every step;
  **`plaqLoss_su`**, `plaqLoss_unitary`: by exactly `1/q` at `β_q`.

Not here: uniqueness of `β_q` (monotone, not shown strictly); its value; the spatial coupling (everything is the
kinetic kernel at zero spatial coupling); anything on `wordLossContraction`, which is for every word, in the mixed
state of the submission's family, with the spatial plaquettes in the action. No theorem here reaches the terminal.

Checked 2026-11-16: compiled alone with `lake env lean -o`, no errors, no warnings; `#print axioms` gives `propext`,
`Classical.choice`, `Quot.sound` for `num_mul_linkZ_le`, `exists_letter_ge`, `letter_zero_su`, `letter_zero_unitary`,
`exists_letter_su`, `plaquette_decay_flip_su`, `plaquette_decay_flip_unitary`, `plaqLoss_succ`, `plaqLoss_su`.
`dag/` regenerated. No `lake build` was run.

## The class part and the fluctuation within a class (2026-11-16)

Item 1b of the same list. `ClassField.lean` listed as not done "the splitting of the square norm of an observable
into its class profile and its fluctuation, with the loss of each". `YMGap/ClassSplit.lean`:

- `classVar n Φ j`, the variance of `Φ` in the law of class `j`; `within n Φ = Σ m_j classVar n Φ j`;
  `between n Φ = F.walk.var (classMean n Φ)`; `totalVar n Φ`, the square norm with the square of the family's mean
  removed. **`totalVar_eq`**: `totalVar = within + between`.
- **`between_step_le`**: with the bound, the class part of the step is at most `4q/(q+1)²` times the class part one
  depth further.
- **`classVar_step_le`**, **`within_step_le`**: with no hypothesis, the fluctuation does not grow. The variance of
  an average over the `q + 1` half-steps is at most the average of their variances (pointwise,
  `(Σ_s Z_s/(q+1))² ≤ Σ_s Z_s²/(q+1)`, by `sq_sum_le_card_mul_sum_sq`); `consistent` carries each variance to the
  class the half-step lands on; the walk keeps the masses.
- **`totalVar_step_le`**: `totalVar n (step Φ) ≤ 4q/(q+1)² · between (n+1) Φ + within (n+1) Φ`;
  `level167_totalVar_step_le` (`8/9`, norm 2), `level167_three_totalVar_step_le` (`3/4`, norm 3).
- **`classVar_of_agree`**, **`within_of_agree`**: an observable on which the half-steps agree keeps its fluctuation
  exactly, `within n Ψ = within (n+1) Φ`, while its class part contracts. `sqNorm_of_agree`, part by part.

What it says: the bound of Ramanujan and Deligne contracts the class part of every observable of a field over the
classes and nothing else. A contraction of the fluctuation within a class would have to come from the field's own
law. What it is not: a gauge theory; anything in Euclidean time; anything on `WordLossContraction`.

Checked 2026-11-16: compiled alone with `lake env lean -o`, no errors, no warnings; `#print axioms` gives `propext`,
`Classical.choice`, `Quot.sound` for `totalVar_eq`, `between_step_le`, `classVar_step_le`, `within_step_le`,
`totalVar_step_le`, `within_of_agree`, `level167_totalVar_step_le`, `level167_three_totalVar_step_le`. `dag/`
regenerated. No `lake build` was run.

## The half-step onto any sublattice, the torus, and what it forgets (2026-11-16)

Items 2a, 2b and 2e of the same list. `HalfBlockKernel.lean` had the quaternion half-step on `ℤ⁴`, with no torus
and no answer to whether two half-steps make the submission's step. `YMGap/HalfStep.lean`:

- **Links of a path**: `stepLink`, `pathLinks`; **`transport_congr`** (the transport reads only the links of its
  path); `pathLinks_add` (translation).
- **Any sublattice** (2a): `lin M y = Σ y_μ M μ`; `halfStep M`, the coarse link `(y, μ)` the transport along the
  staircase from `lin M y` by `M μ`; `halfStep_transporter`, **`halfStep_gauge`**, `Transporter.halfStep`,
  `two_halfSteps` (two half-steps are a block map onto the sublattice of the composite basis);
  `halfBlock_eq_halfStep` (`lin_mul`: the basis `α e_μ` spans `α ℤ⁴`). The lattices of the fifteen classes and
  their half-steps as integer bases are not entered; `halfStep` takes any basis.
- **The torus** (2b): `Periodic Λ U`; `transport_periodic`; **`halfStep_periodic`**: the half-step of a field periodic
  under `Λ` is periodic under `{y | lin M y ∈ Λ}`. **`coarsePeriod_mul`**: for `N(α) = q ≠ 0` and fine period
  `qk ℤ⁴`, `α y ∈ qk ℤ⁴ ↔ y ∈ k ᾱ ℤ⁴`. **`coarsePeriod_not_cubic`**: for `α = 1 + i + j`, `ᾱ ℤ⁴ ≠ m ℤ⁴` for every
  `m`. The coarse torus of a half-step is `ℤ⁴/kᾱℤ⁴`.
- **What it forgets** (2e): `pathLinks_α₃` (the four staircases of `α₃ = 1 + i + j`, computed); `spike g`, the
  field `g` on the link from `e₀` to `2e₀` and `1` elsewhere; **`halfBlock_α₃_indicator`**: its half-step is the
  half-step of the trivial field (`α₃ y` is never `e₀` or `2e₀`, `mul_α₃_ne`); `straight_spike`: its straight
  coarse link from `0` to `3e₀` is `g`. **`straight_not_determined`**: for `g ≠ 1`, no function of the half-step's
  coarse field gives the straight link; **`straight_not_determined_two`**: nor of the two half-steps `α₃`, `ᾱ₃`,
  which land on `3 ℤ⁴`.

What it means: the mechanisms note (§3.25) asked for a half-step kernel whose square is the submission's step at
`L = q`. The submission's coarse link is built from the straight transport; the staircase half-step loses it. So
the staircase half-step cannot be composed into their step. That their noise density depends on the straight
transport in a way no frame removes is not formalised; what is proved is that its input is lost.

Checked 2026-11-16: compiled alone with `lake env lean -o`, no errors, no warnings; `#print axioms` gives at most
`propext`, `Classical.choice`, `Quot.sound` for `transport_congr`, `halfStep_gauge`, `two_halfSteps`,
`halfBlock_eq_halfStep`, `halfStep_periodic`, `coarsePeriod_mul`, `coarsePeriod_not_cubic`, `halfBlock_α₃_indicator`,
`straight_not_determined`, `straight_not_determined_two`. `dag/` regenerated. No `lake build` was run.

## The noise kernel around the half-step (2026-11-16)

Item 2c of the same list. The submission's block step is an exact probability kernel: a prediction of the coarse
links and noise around it, a density against the Haar product (`YM/RG/Block.lean`: `noise`, `noise_mass`,
`IsKernel`). `YMGap/HalfStepNoise.lean` builds that kind of kernel with the half-step as the prediction, for any group
with a right-invariant probability measure `μ` and any weight `w` (theirs is `w = e^{−β·c·price}`):

- `noiseZ`, `noise`; `noise_nonneg`; **`integral_noise`**: `∫ noise(Q, V) dV = 1` for every prediction `Q`;
  **`noise_conj`**: a class function `w` makes the noise unchanged by `Q_b ↦ a_b Q_b c_b⁻¹`, `V_b ↦ a_b V_b c_b⁻¹`;
  `measurable_noise`.
- `measurable_link`, `measurable_stepVar`, **`measurable_transport`**, `measurable_halfStep`: with the product
  σ-algebra on fields.
- `prediction rep M U` (the half-step's coarse links at representatives `rep : E → Q4 × Fin 4`),
  `halfStepDensity`; `halfStepDensity_nonneg`; **`halfStepDensity_total`** (a probability density in `V` for every
  `U`); `measurable_halfStepDensity` (jointly); `coarseGauge`; **`halfStepDensity_gauge`**: the fine
  transformation by `g` with the coarse transformation by `g` at the sites `lin M y` leaves the density unchanged.

These are the properties of the submission's `IsKernel` except its uniform bound (which needs a bounded weight). No
frames: the half-step's prediction is a transport and is covariant without them. That the coarse law is the Haar
product when the fine law is: `HalfStepHaar.lean`.

Checked 2026-11-16: compiled alone with `lake env lean -o`, no errors, no warnings; `#print axioms` gives `propext`,
`Classical.choice`, `Quot.sound` for `integral_noise`, `noise_conj`, `measurable_transport`,
`halfStepDensity_total`, `measurable_halfStepDensity`, `halfStepDensity_gauge`. `dag/` regenerated. No `lake build`
was run.

## The half-step carries Haar measure to Haar measure (2026-11-16)

Item 2d of the same list. `ClassField.lean`'s `consistent` was a hypothesis, with only a member that the half-steps
leave alone. `YMGap/HalfStepHaar.lean` proves it for a gauge field at zero coupling.

- **Paths**: `transport_append`, `pathLinks_append`; **`split_of_count_eq_one`**: a path that reads a link exactly
  once is (before) · (that step) · (after), neither part reading it.
- **The criterion** (finite; any group with a probability measure invariant on both sides and under inversion):
  `twist`, `measurePreserving_twist` (`x ↦ a x^{±1} b` keeps the measure); **`map_eq_pi_of_private`**: if each coarse
  link `c` is `A_c · W_{p c}^{±1} · B_c`, the `p c` distinct and `A_c`, `B_c` reading none of them, the image of
  the product measure is the product measure. Proof: split the fine links into the private ones and the rest
  (`measurePreserving_piEquivPiSubtypeProd`, `Measure.prod_apply_symm`); with the rest frozen every slice is a box
  of translated private links.
- **The lattice**: `LinkField G` (fields as functions of links), `halfStepF`, `measurable_halfStepF`, `coarsePath`;
  `PrivateLinks M` (each coarse link reads its private fine link once, no other coarse link reads it);
  **`map_halfStepF`**: the half-step carries `Measure.infinitePi` of `μ` over the links of `ℤ⁴` to itself
  (`Measure.eq_infinitePi`: on a finite set of coarse links, through the finite set of fine links their staircases
  read, `Measure.infinitePi_map_restrict`, and the criterion).
- **Norm 3**: `DivAll`, `divAll_of_mul` (a point of `αℤ⁴` times `ᾱ` is divisible by `N(α)`); `PrivCert α d ν`, a
  decidable certificate; **`privateLinks_of_cert`**; `reps3 = 1+i+j, 1+i+k, 1+i−k, 1+i−j` (the four sublattices),
  `d3`, `ν3` (private links found by search); **`cert3`** (by `decide`); **`map_halfStep_three`**.
- **The member**: `oneClass3` (one class, four half-steps, `q = 3`); **`haarField μ`**: `FieldFamily oneClass3` with
  field a gauge field on all the links of `ℤ⁴`, law the Haar product at every depth, block maps the four
  half-steps, `consistent := map_halfStep_three`; `haarField_gauge G` with `G.probHaar` for the submission's groups.

What it is: the first member of `FieldFamily` with a gauge field, its consistency proved rather than assumed. What it
is not: a coupling (the law is the Wilson law at `β = 0`; at `β ≠ 0` a deterministic half-step does not carry Wilson
to Wilson, which is the renormalisation group, and `consistent` is open); the fifteen classes at 167 (their bases
and certificates are not entered); the noisy kernel at Haar measure (not stated); anything on `WordLossContraction`.
For one class the bound of Ramanujan and Deligne is empty, so `ClassSplit.lean` gives only `within_step_le`.

Checked 2026-11-16: compiled alone with `lake env lean -o`, no errors, no warnings; `#print axioms` gives `propext`,
`Classical.choice`, `Quot.sound` for `map_eq_pi_of_private`, `map_halfStepF`, `cert3`, `map_halfStep_three`,
`haarField`. `dag/` regenerated. No `lake build` was run.

## How large the reference coupling is, and positivity at a level (2026-11-17)

Tom: "Plan order: F2, F3", "finish it up please properly". Facts F2 and F3 of `PLAN.md` "The attack", read in their
Lean; receipt and notes in `scratch_reading_F2_F3/` (`F3_small_field_branches.sage`, `NOTES.md`).

**F3, the reference coupling.** Their small-field condition (`Calendar.threshold`, asked by `Fits.smallField` at
every level) is `(√β)⁻¹ · exp((log log β)²) ≤ 1` at `β = hatBeta m = bar + slope · scale m`, and `hatBeta 0 = bar`.
In Sage, to 25 digits, it holds on `[1.7911…, 83.7689…]` and on `[896677.19…, ∞)` and fails in between and below
`1.7911`. Their `Bar` (`YM/Price/Intent.lean`) asks it at every point above its value, and every `Final` carries a
`Bar` through `Calibrated` and `Paid`. `YMGap/ReferenceCoupling.lean`:

- `smallField x = (√x)⁻¹ · exp((log log x)²)`; **`smallField_fails`**: `1 < smallField (exp (exp (13/5)))` (there
  `log log x = 13/5` exactly; `e < 2.7183` gives `exp(13/5) < 338/25`); `lt_of_threshold`.
- `exp_exp_gt`: `6.5·10⁵ < exp (exp (13/5))` (from `e > 2.718`).
- **`Bar.value_gt`**: every `Bar` of their library has value above `6.5·10⁵`.
- **`calibrated_bar_gt`**, **`final_bar_gt`**: for every calibrated family, so every family their theorem delivers,
  `6.5·10⁵ < C.path.levels.clock.bar` (`Calibrated` gives `C.path = B.bake.make F = ⟨B.a, F⟩`; `Paid.bar`).
- `Levels.smallField_bar`: for any history (`Fits` only), the condition holds at `bar`.

A history with `Makes` alone may have `bar` on the lower branch: `Fits.mesh` (`Gentle`) is a limit and lets one
block step cross the gap, at the cost `log(block) ≥ (896677.2 − 83.77)/slope`. Their colours are orthonormal for
`−(1/N) tr(XY)`, so `casimir = 2N²` for SU(N) and `slope = 11·2N²/(24π²)` (the one-loop coefficient for `β = 2N/g²`;
derived from the definitions, not in Lean): `log(block) ≥ 2.41·10⁶` for SU(2), `1.07·10⁶` for SU(3); and by
`sameFactor`, `monotoneL`, `mono` every later block is at least as large.

**F2, positivity at a level.** Their block density is invariant under the time reflection about a coarse site
(`BlockControl.symmetric`, over `Signed`, the signed permutations of the axes, asked of every history). Reflection
positivity of a level's law does not follow and is not in their library: a coarse site's frame reads the fine field
on `box ((J + 3)·L)` around it, half-width at least 21, which straddles every reflection plane through the site, so
the density is not a product over the two half-spaces. This blocks transfer-operator arguments on a level's law. It
does not block the doubling route: its positivity is on the fine tori (P1), and `partition_eq` carries the partition
functions to every level.

What it means: the families their theorem delivers start their renormalisation group above `6.5·10⁵` (threshold
`896677.2`), more than `10⁸` times the coupling `0.0039` of the cluster bound here; `ReferenceGap` lives there.

**On the route.** `ReferenceGapAbove` (closed statement, open): `ReferenceGap` asked only for histories whose
reference coupling exceeds `6.5·10⁵`; weaker than `ReferenceGap` (`referenceGapAbove_of_referenceGap`).
`constructedUniformClustering_of_referenceAbove`, `jointExistenceWithGap_of_referenceAbove`,
**`jointExistenceWithGap_of_descentAbove`**: the level route to the terminal with it in place of `ReferenceGap`. The
level route uses the reference-level gap only at the family `YangMills.constructed` returns, which carries a `Final`,
so `final_bar_gt` supplies the bound. A proof of the reference-level gap need only work above `6.5·10⁵`. Line B of
`PLAN.md` "The attack" now ends at this statement.
Not here: the sharp threshold in Lean; `casimir = 2N²` in Lean.

Checked 2026-11-17: `ReferenceCoupling.lean` compiled alone with `lake env lean -o`, no errors, no warnings;
`#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for `smallField_fails`, `Bar.value_gt`,
`calibrated_bar_gt`, `final_bar_gt`, `Levels.smallField_bar`. `dag/` regenerated. No `lake build` was run.

## A gauge field on the lattice classes: the holonomy (2026-11-17)

Tom, on the sessions that read *The Hawking–Page transition at weak coupling* (hexagon:2611.00175v1): "you compacted
after reading the paper vs. trying to use it". The paper was read again in full (§1–§10). Its §2 runs: open letters;
Gauss's law as an integral over the holonomy round the time circle (10); at a fixed holonomy the trace of free
letters is a product over the letters (11); a model of the holonomy alone is left, with a `1` from the Haar measure
and a `z` from the letters (13). `PolyakovClasses.lean` had that model on the lattice classes placed by hand.
`YMGap/ClassHolonomy.lean` derives it from a gauge field whose links are the half-steps between the classes, with
the submission's kinetic weight `exp(−β · price)` on each temporal plaquette and no spatial plaquette:

- **`graph_partition_fixed`**, **`graph_partition`**: on a finite graph (`src tgt : E → V`), for any weight, the
  integral over the links at fixed holonomies is the product over the links of
  `∫ W(u · v_{tgt} · u⁻¹ · v_{src}⁻¹) du`. The partition function is a model of one holonomy per vertex.
- `edgeKernel β g h = ∫ w_β(U h U⁻¹ g⁻¹) dU`: symmetric (`edgeKernel_symm`), a class function of each holonomy
  (`edgeKernel_conj_left`, `edgeKernel_conj_right`), between `e^{−2β}` and `1`, of mass `linkZ β` at every holonomy
  (**`integral_edgeKernel`**: the paper's `1`).
- **`integral_edgeKernel_mul`**: on a continuous function of the holonomy invariant under conjugation, the link
  weight is the one-link kinetic step of `KineticDoeblin.lean`. `linkStep_character`: the real part of the character
  of an irreducible representation is an eigenfunction, with the numerator of `RepLetter.lean` (the paper's `z`).
- `holonomyStep`: from a class and its holonomy, go to one of the `q + 1` half-step sublattices and carry the
  holonomy through one normalised kinetic step. **`holonomyStep_character`**: on `u_j · χ_R(holonomy)` it is
  `(num R β / linkZ β) · (P u)_i · χ_R`. `holonomyStep_eq_edge`: on invariant functions it is the link weight of the
  gauge field, averaged over the half-steps and normalised.
- **`holonomyStep_sq_le`**: with the bound of Ramanujan and Deligne, for a continuous observable of mean zero,
  `sqNorm (step f) ≤ 4q/(q+1)² · between f + (1 − e^{−2β}/linkZ β)² · within f`; `sqNorm = between + within`
  (`sqNorm_eq`). **`holonomyStep_contracts`**: one rate, the larger of the two, below one (`rate_lt_one`).
- `level167_two_holonomy` (`max (8/9) ℓ²`), `level167_three_holonomy` (`max (3/4) ℓ²`), `ℓ = 1 − e^{−2β}/linkZ β`:
  no hypothesis.
- **`holonomyStep_loss_le`**: the inequality of the open statement, for this theory. The half-step `M` is symmetric
  for the pairing (**`pair_holonomyStep`**: detailed balance of the walk and symmetry of the one-link step) and
  keeps the constants (`holonomyStep_add_const`). With the time step `E_s = M²` the losses of `LossContraction.lean`
  are `D_k = ‖M^k f‖² − ‖M^{k+1} f‖² = loss (M^k f)`, and `loss (M f) ≤ κ · loss f` for every continuous observable,
  with `κ = max (4q/(q+1)²) ℓ²`; nothing is subtracted from the observable (`loss_add_const`, Ward).
  `level167_two_holonomy_loss`, `level167_three_holonomy_loss`: no hypothesis.

What it means: `ClassSplit.lean` records that the bound reaches the class part and nothing else, and that a
contraction within a class has to come from the field's own law. For one holonomy per class it does, and it is the
letter (here through its floor `e^{−2β}`).

Not here: a spatial plaquette; time periods above one (the weight is then an `n`-fold convolution, and the collapse
of the cyclic integral to one holonomy per class is not proved); the identification of the half-step (an average
over the half-steps of one class) with the Gibbs weight of `graph_partition` (a product over all links); a gauge
field on the lattice of a class; completeness of the characters; a map from the words of the submission's mixed
theory to observables of the class and its holonomy, which is what would make `holonomyStep_loss_le` bear on
`WordLossContraction`. The direct use
of the paper for the gap, a bound of the trace over singlets by a confined holonomy integral (`HolonomyTrace.Dominated`),
is not obtained: the pointwise bound of the Wilson kernel by the kinetic one loses the vacuum's free energy (Γ8 of
`PLAN.md`).

Checked 2026-11-17: `ClassHolonomy.lean` compiled alone with `lake env lean -o`, no errors, no warnings;
`#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for `graph_partition`, `integral_edgeKernel`,
`integral_edgeKernel_mul`, `holonomyStep_character`, `holonomyStep_eq_edge`, `holonomyStep_sq_le`,
`level167_two_holonomy`, `level167_three_holonomy`, `pair_holonomyStep`, `holonomyStep_loss_le`,
`level167_two_holonomy_loss`, `level167_three_holonomy_loss`. `dag/` regenerated. No `lake build` was run.

## A word is carried by its holonomy (2026-11-17)

`ClassHolonomy.lean` ends with what it lacks: a map from the words of the Wilson theory to observables of a class
and a holonomy. Asked what should carry a word there, Tom: "Its holonomy". A word on a slice is a function of the
holonomy of the gauge field round a closed curve of links. `YMGap/WordHolonomy.lean` takes that holonomy as the
map: for a word `γ` (a list of oriented links, each link used once) and a function `φ` on the group, the observable
is `φ ∘ hol γ`.

- `linkStep_shift`, `linkStep_shift_inv`: `∫ w(x⁻¹ g) φ(A g^{±1} B) dg = (K φ)(A x^{±1} B)` for every `φ`.
- **`coordStep_hol_mem`**, `coordStep_hol_not_mem`: the kinetic step on one link of the slice acts on `φ ∘ hol γ`
  as `(K φ) ∘ hol γ` if the link is in the word, and as multiplication by `linkZ` if it is not.
- **`prodStep_word`**: the kinetic step on all the links (temporal gauge) is
  `P (φ ∘ hol γ) = linkZ^{#links − |γ|} · (K^{|γ|} φ) ∘ hol γ`. In one time step the holonomy of a word of `|γ|`
  links takes `|γ|` steps of the one-link walk on the group. No hypothesis on `φ` or on the group.
- **`integral_word`**: the holonomy of a non-empty word is Haar distributed, so `φ ↦ φ ∘ hol γ` keeps integrals and
  square norms.
- **`word_sq_le`**: for `φ` of mean zero, the square norm of the word contracts under the normalised kinetic step by
  `((1 − e^{−2β}/linkZ β)²)^{|γ|}`, in every volume: the rate of `ClassHolonomy.holonomyStep_sq_le` within a class,
  once for each link of the word.
- **`kinR_plaquette_word`**: on the submission's kinetic kernel `kinR` (temporal gauge field integrated), on a
  torus of side at least two, for `φ` continuous and invariant under conjugation,
  `∫ kin(X, Y) φ(smallLoop Y f) dY = linkZ^{#links − 4} · (K⁴ φ)(smallLoop X f)`. `kin_plaquette` is the case of
  the trace in the defining representation.

Not here: the spatial coupling (with the potential, `D · (φ ∘ hol γ)` is not a function of the holonomy of `γ`
alone); the class (that the holonomy of a coarse word under the half-step of `HalfStep.lean` is the holonomy of the
fine word made of its paths is not stated, so the walk on the classes is not joined to this map); words longer than
a plaquette on the submission's kernel; words that use a link twice; anything on `WordLossContraction`.

Checked 2026-11-17: `WordHolonomy.lean` compiled alone with `lake env lean -o`, no errors, no warnings;
`#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for `prodStep_word`, `integral_word`,
`word_sq_le`, `kinR_plaquette_word`. No `lake build` was run.

## A word across the half-step between the classes (2026-11-17)

Tom: "Yes, the half-step". `WordHolonomy.lean` carries a word by its holonomy through the kinetic step of one
slice; `ClassHolonomy.lean` has the half-step between the lattice classes with one holonomy on each class. A
half-step reads a link of the coarser lattice as a path of links of the finer one. `YMGap/WordHalfStep.lean` joins
the two.

- **`hol_block`**: for `paths c` the path of the coarse link `c`, `block paths X` the coarse field (its link `c` is
  the holonomy of `X` along `paths c`) and `fineWord paths γ` the word `γ` with every link replaced by its path,
  `hol γ (block paths X) = hol (fineWord paths γ) X`. A word of the coarser lattice, read on the finer one, is the
  word of its paths, with the same holonomy. `hol_rev`: the reversed word has the inverse holonomy.
- **`transport_eq_hol`**, **`halfStepF_eq_block`**, **`hol_halfStepF`**: on `ℤ⁴` the half-step of
  `HalfStepHaar.lean` is of this kind, with the staircases as paths.
- **`prodStep_block_word`**, `integral_block_word`, `block_word_sq_le`: the kinetic step of the finer slice on a
  coarse word `φ ∘ hol γ ∘ block` is the one-link step on `φ`, once for each link of the fine word; its holonomy is
  Haar distributed; a word of mean zero contracts by `((1 − e^{−2β}/linkZ β)²)^{|fine word|}`. The hypothesis is
  that the fine word uses every link once.
- `WordFamily F L`: finite sets of links `L i` over the classes of a family `F`; the half-step `s` from the class
  `i` lands on `target i s` (counted by the table of `F`) and reads each link there as a path in `L i`. `fieldStep`
  is the average over the half-steps of an observable read on the half-stepped field, followed by the normalised
  kinetic step of the class.
  - **`fieldStep_word`**: on the words `f j ∘ hol (γ j)`,
    `fieldStep i X = (1/(q+1)) Σ_s (K^{n_s} f_{target i s} / linkZ^{n_s})(hol (fine γ i s) X)`, `n_s` the length of
    the fine word.
  - **`integral_fieldStep_word`**: the class means move by one step of the walk of the family.
  - **`fieldStep_word_sq_le`**: with the bound of Ramanujan and Deligne, for `f` of mean zero,
    `Σ_i m_i ∫ (fieldStep i)² ≤ 4q/(q+1)² · between f + ((1 − e^{−2β}/linkZ β)²)^n · within f`, `n` a lower bound
    of the lengths of the fine words. It is `ClassHolonomy.holonomyStep_sq_le` with a gauge field on a lattice of
    every class in place of one group element. `fieldStep_word_contracts`: one rate against `sqNorm f`;
    `level167_two_word`, `level167_three_word`: `8/9` and `3/4` at level 167, no hypothesis on the bound.
  - **`oneLink_fieldStep`**: with one link on every class, `fieldStep` on the words is
    `ClassHolonomy.holonomyStep`.
- **The plaquettes of the half-step by `1 + i + j`** (`plaquette_α₃`, `plaquette_α₃_12`, `plaquette_α₃_23`). In
  four of the six planes (the three that contain the direction `0`, and `(1, 3)`) a coarse plaquette is a fine loop
  of twelve different links, at every site. In the planes `(1, 2)` and `(2, 3)` the staircase loop uses one link
  twice, in opposite directions, and ten other links, all different: the two staircases begin, or end, with the
  same step. `hol_backtrack`, `hol_ends`, `hol_ends_class`: that link drops out of the holonomy, exactly in the
  plane `(2, 3)` and up to a conjugation in the plane `(1, 2)`. A first statement, that all six planes give twelve
  different links, was refuted by `decide`.

Not here: the spatial coupling; a member of `WordFamily` with lattices (only `oneLink` is constructed: the lattices
of the fifteen classes are not entered, `ℤ⁴` has infinitely many links, the half-step between finite tori is not
set up); the cancellation between half-steps inside a class (the part within is bounded by convexity over the
half-steps; the bound of Ramanujan and Deligne acts on the class means only); the loss form (`fieldStep` is not a
symmetric operator on one space); the second step; the kinetic statements in the two planes where the staircase
uses a link twice; anything on `WordLossContraction`.

Checked 2026-11-17: `WordHalfStep.lean` (921 lines, 52 theorems and lemmas, no `sorry`) compiled alone with
`lake env lean -o`, no errors, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for
its fifteen theorems listed in `scratch_phase_gap/AxiomsSide.lean`. No `lake build` was run.

## The spatial coupling to first order (2026-11-17)

Tom: "Spatial coupling". The files on words are at zero spatial coupling. The submission's transfer weight is
`e^{−s V(X)/2} · (kinetic weight) · e^{−s V(Y)/2}`, `V` the potential of a slice: the sum over the spatial
plaquettes of the price of their holonomy (`PlaquetteLetter.weight2`). `YMGap/SpatialFirstOrder.lean` takes the
first step in `s`.

- **`prodStep_mul`**: the kinetic step of the slice factorises over functions of different links. If `f` reads only
  the links of a set `S` and `g` only the links outside it, `P (f · g) · linkZ^{#links} = P f · P g`.
  **`prodStep_two_words`**: two words with no common link step independently, for any functions of their
  holonomies.
- `kinStep = P / linkZ^{#links}`: the mean of a function of the next slice given this one (`kinStep_one`,
  `abs_kinStep_le`). `kinCov f g = kinStep (f g) − kinStep f · kinStep g`; it vanishes on different links
  (`kinCov_eq_zero`).
- **`kinCov_potential`**: for `V = Σ_p v_p`, each `v_p` reading the links of `S p`, and `w` reading the links of
  `A`, `kinCov V w = Σ_{p : S p meets A} kinCov (v_p) w`. **`abs_kinCov_potential_le`**: its size is at most the
  number of such `p` times `2 · sup|v| · sup|w|`. The number of links of the slice does not enter.
- `tilt β s V h X`: the mean of `h` on the next slice, given `X`, in the kinetic law tilted by `e^{−s V/2}`.
  **`hasDerivAt_tilt`**: its derivative in `s` at `s = 0` is `−½ · kinCov V h`. **`hasDerivAt_tilt_potential`**,
  `hasDerivAt_tilt_words`: for a potential that is a sum over plaquettes, the derivative is `−½` times the sum of
  the covariances with the plaquettes that share a link with the word.
- On a slice of the submission: `potential_eq` (their potential is a sum of words, one for each spatial
  plaquette); **`weight2_ratio`** (for every temporal gauge field `u`, `weight2` integrated against a function of
  the next slice and divided by its mass is `tilt` at the repainted slice: the factor `e^{−s V(X)/2}` cancels);
  **`hasDerivAt_tilt_slice`** (the derivative at `s = 0` for their potential: `−½` times the sum over the spatial
  plaquettes that share a link with what the function reads); **`kinR_two_plaquettes`** (under their kinetic
  kernel `kinR`, the temporal gauge field integrated, two spatial plaquettes with no common link are independent,
  for functions invariant under conjugation).

Not here: the second order and beyond (at order `s²` a plaquette that does not touch the word acts through one
that does; the sum over such chains is the cluster expansion, and nothing bounds it); any statement at a fixed
`s > 0`; the gap (the derivative is of the one-step mean of a word given the slice, not of a spectrum, and the
vacuum of the coupled theory is not constructed); the gauge average at `s ≠ 0` (`weight2_ratio` and
`hasDerivAt_tilt_slice` are for a fixed temporal gauge field); the values of the covariances of the touching
plaquettes; anything on `WordLossContraction`.

Checked 2026-11-17: `SpatialFirstOrder.lean` (635 lines, 37 theorems and lemmas, no `sorry`) compiled alone with
`lake env lean -o`, no errors, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for
its ten theorems listed in `scratch_phase_gap/AxiomsSide.lean`. No `lake build` was run.

## The coupling through the half-step, and all orders through the cluster of a word (2026-11-17)

Tom: "try the half step then all orders in s". `YMGap/SpatialCluster.lean`, on `SpatialFirstOrder.lean`.

**The half-step at first order.** At zero temporal coupling the kinetic law is the Haar product (`kinStep_zero`),
and `tilt G 0 s V h` is the mean of `h` in the law with density proportional to `e^{−s V/2}` against it: a Wilson
law on a finite family of links.

- **`integral_word_mul`**, **`kinCov_zero_word`**: in the Haar law a word that uses every link once is
  uncorrelated with every function that does not read one of its links. Integrating that one link makes the
  holonomy Haar distributed, whatever the other links are.
- **`hasDerivAt_tilt_haar`**: so to first order in the coupling a function is moved only by the plaquettes all of
  whose links it reads. In the kinetic law of a slice one common link is enough (`SpatialFirstOrder.lean`); in the
  Haar law all four are needed.
- **`hasDerivAt_tilt_haar_block`**: the half-stepped field is moved, at first order, only by the fine plaquettes
  all of whose links lie on the paths of the half-step. **`hasDerivAt_tilt_haar_block_word`**: a coarse word only
  by the fine plaquettes inside its fine word; **`hasDerivAt_tilt_haar_block_word_zero`**: if there are none, the
  derivative is zero.
- **`no_inner_plaquette_α₃`**: for the half-step by `1 + i + j` on `ℤ⁴`, the fine loop of the coarse plaquette at
  the origin contains no fine plaquette, in each of the six planes (`decide`). A coarse plaquette of that half-step
  is not moved at first order: the coupling of the coarse field begins at a higher order of the fine one.

**All orders.**

- **`tilt_add_far`**: at every coupling `s`, a part of the potential on links that neither the word nor the rest
  of the potential reads drops out of the mean of the word, exactly (`kinStep_pos` for the division).
- **`tilt_cluster`**, **`tilt_cluster_couplings`**, `tilt_cluster_congr`: for a potential `Σ_p t_p v_p` with a
  coupling on every plaquette, and a set `C` of plaquettes such that no plaquette outside `C` with `t ≠ 0` shares a
  link with the word or with a plaquette of `C`: the mean of the word is the mean for the potential restricted to
  `C`, at every value of the couplings, and it does not depend on the couplings outside `C`. So in the expansion
  of the mean in the `t_p`, a monomial has a nonzero coefficient only if its plaquettes together with the word are
  connected. This is the statement of connected clusters, proved from the factorisation and without cumulants.

**The Haar law at every coupling.**

- **`tilt_haar_free_link`**: in the Haar law, at every coupling, a plaquette with a link that neither the rest of
  the potential nor the word reads drops out of the mean of the word, exactly. **`tilt_haar_drop`** (peeling): with
  a coupling `t_p` on every plaquette, a plaquette with a link read by no other plaquette with `t ≠ 0` and not by
  the word can be left out. Applied again and again, the mean of a word depends only on sets of plaquettes in which
  every link is read twice. For a coarse word these are the sets of fine plaquettes that close up with its fine
  loop: the first order is the case of one plaquette, and there is none.

Not here: the expansion itself (the series in the couplings is not written, its coefficients are not bounded, no
radius of convergence; with every `t_p ≠ 0` on a connected lattice the cluster of a word is everything, and how
fast the dependence on a far plaquette decays is not proved); a volume-uniform statement at a fixed small
coupling; the smallest set of fine plaquettes with no free link for the loop of `1 + i + j` (found since: seven,
the next section), that its size is the order at which the coarse plaquette first moves, and the coupling of the
half-stepped law; the
half-step on a finite lattice (the measure statements are for finite families with paths, the plaquette statement
is combinatorics on `ℤ⁴` at the origin); the gap; anything on `WordLossContraction`.

Checked 2026-11-17: `SpatialCluster.lean` (480 lines, 22 theorems and lemmas, no `sorry`) compiled alone with
`lake env lean -o`, no errors, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for
its thirteen theorems listed in `scratch_phase_gap/AxiomsSide.lean`. No `lake build` was run.

## The smallest closed set on the coarse loop: seven plaquettes (2026-11-17)

Tom: "find the smallest closed set on the coarse loop". `YMGap/SpatialClosedSet.lean`, on `SpatialCluster.lean`.

The section above ends with peeling: in the Haar law a plaquette with a link that nothing else reads drops out of
the mean of a word, at every coupling. What peeling leaves is a set of plaquettes in which no link is read once.

**Closed sets.**

- **`ClosedOn π γ C`**: the set `C` of plaquettes is closed on the word `γ` when every link of `γ` lies on a
  plaquette of `C`, and every link of a plaquette of `C` lies on `γ` or on another plaquette of `C`.
- **`integral_prod_mul_sub`**: for a set `S` of plaquettes with no closed subset, the Haar integral of any product
  `∏_{p ∈ S} g_p(hol π_p)` against the centred word `φ(hol γ) − ∫ φ` is zero. Either a plaquette of `S` has a free
  link and its factor comes out, leaving a smaller set; or none has one, and then, `S` not being closed, the word
  has a link that no plaquette reads, and integrating it makes the word Haar distributed.
- **`tilt_haar_of_no_closed`**: with a coupling `t_p` on every plaquette, if the plaquettes with `t_p ≠ 0` contain
  no closed set on the word, the tilted Haar mean of the word is its Haar mean, at every value of the couplings.
  **`tilt_haar_of_card_lt`**: if every closed set has at least `k` plaquettes, fewer than `k` couplings do not
  move the word.
- **`abs_tilt_haar_sub_le`**: with one coupling `s` on all `n` plaquettes, `|v_p| ≤ M`, `|φ| ≤ Mφ`, `|s| ≤ 1`:
  `|⟨φ(hol γ)⟩_s − ∫ φ| ≤ 2 Mφ (1 + (M/2) e^{M/2})ⁿ e^{nM/2} |s|^k`. The word moves at order `k` or later. The
  weight is `∏_p (1 + f_p)` with `f_p = e^{−s v_p/2} − 1`; expanded over the sets of plaquettes, only the sets
  that contain a closed set meet the centred word.

**Seven.** On `ℤ⁴` a plaquette is its lowest corner and one of the six planes (`Face`). `coarseLoop k` is the fine
loop of the coarse plaquette of `1 + i + j` at the origin in the plane `k`, as a word that uses every link once:
twelve links in four planes, ten in the planes `(1, 2)` and `(2, 3)`, where the staircase loop uses one link
forwards and backwards and that link is left out (`hol_coarseLoop`: a function invariant under conjugation does
not see the difference).

- **`seven_le_card`**: every set of fine plaquettes closed on `coarseLoop k` has at least seven plaquettes, in
  each of the six planes.
- **`exists_closed_seven`**: in each plane there is a closed set of seven.

The lower bound is a search that the kernel runs (`decide +kernel`, no `native_decide`). Given plaquettes already
chosen, take a link that shows they are not closed; a closed set that contains them must contain one of the six
plaquettes around that link; try each. A branch stops when the links of the loop still uncovered are more than
the remaining plaquettes can cover (a plaquette has at most two or three links of the loop). **`noClosed_sound`**
proves that a search that returns `true` excludes every closed set of the given size. Depth six from the empty
list, 1,322 nodes over the six planes (counted by `scratch_closed_set/count_nodes.py`, which mirrors the
search).

**On a finite region.** For a finite set `L` of links of `ℤ⁴` that contains the coarse loop and a finite set `F`
of plaquettes on `L` (`restrictWord`, `regionWord`, `closedOn_region`, `seven_le_card_region`):

- **`tilt_coarseLoop_of_card_lt`**: with a coupling on every plaquette of `F`, fewer than seven nonzero couplings
  leave the mean of every continuous function of the loop's holonomy at its Haar mean.
- **`abs_tilt_coarseLoop_sub_le`**: with one coupling `s` on all of them and `|s| ≤ 1`, the mean is within
  `2 Mφ (1 + (M/2) e^{M/2})^{|F|} e^{|F| M/2} |s|⁷` of the Haar mean.

So a coarse plaquette of the half-step by `1 + i + j` is not moved by the fine coupling before its seventh order.

**From the scripts, not in Lean** (`scratch_closed_set/`, `receipt.txt`). The two sides `a = α e_μ`, `b = α e_ν`
of the coarse plaquette are orthogonal of length `√3`, so the flat square has area 3. The six components of
`a ∧ b`, the areas of the six coordinate projections of the loop, have absolute values 2, 1, 1, 1, 1, 1 in every
plane: they add to seven. The smallest closed sets are 2, 2, 3, 5, 2, 5 in number in the six planes, and each is
a surface: every link of the loop on one of its plaquettes, every other link on two. The order found is the
lattice area of the tilted coarse plaquette, seven, and not its flat area, three.

Not here: that the seventh order is not zero (the bound is one-sided; the coefficient depends on the group and
the price; done since for every `SU(N)`, `N ≥ 2`, and `U(N)`, `N ≥ 1`, with the Wilson price: `SevenNonzero.coarse_loop_seven_su`, `coarse_loop_seven_su2`, `coarse_loop_seven_u`); a constant uniform in the volume (it grows with `|F|`; done since in
`SevenUniform.coarse_seven_term_uniform`, by the linked sets and their count, with a radius `≈ 4.9 · 10⁻¹⁶`; by the
cluster induction in `SevenTree.coarse_seven_term_tree`, radius `1/452 ≈ 2.2 · 10⁻³` and constant `≈ 4.3 · 10²¹`;
optimised in `SevenOpt.coarse_seven_term_opt`, radius `1/60` and constant `≈ 1.48 · 10¹⁵`; with the tail counted
through the closed sets and the exact touching counts in `SevenClosedTail.coarse_seven_term_closed`,
`≈ 798 |s|⁸ + 5.8 · 10¹⁶ |s|⁹`, a Fano surface with one plaquette more paid by the touching count
(`SevenClosedTail.rooted_bound_split`); rooted to depth nine, the 79 closed sets of nine with the Fano
surfaces (`ClosedNine.closed_holds_root`), in `SevenNine.coarse_seven_term_nine`, `≈ 798 |s|⁸ + 3.1 · 10⁵ |s|⁹ + 3.3 · 10¹⁸ |s|¹⁰`); a coarse law, so "the coarse coupling begins at the seventh power of the fine one" is a statement about
the mean of one coarse plaquette and not yet about a coupling; nonzero temporal coupling, where one common link
already correlates a plaquette with a word and these closed sets are not the right notion; other coarse sites
(translation, not written) and the blocked field on a finite lattice; the reference coupling of the submission,
which is at the other end; the gap; anything on `WordLossContraction`.

Checked 2026-11-17: `SpatialClosedSet.lean` (951 lines, 45 theorems and lemmas, no `sorry`) compiled alone with
`lake env lean -o`, no errors, no warnings, 11.5 seconds, 2.1 GB at peak; `#print axioms` gives `propext`,
`Classical.choice`, `Quot.sound` (or fewer) for its fourteen theorems listed in
`scratch_phase_gap/AxiomsSide.lean`. No `lake build` was run.

## The 144 pairs of links of the coarse loop: seven are plaquettes, 137 are not (2026-11-17)

Tom, on the seven plaquettes of the section above: "okay that is really important because 12^2 - 144 modes and 7
are blocked". Asked what the 144 modes are on this loop: "Pairs of its 12 links". `YMGap/CoarseLoopPairs.lean`, on
`SpatialClosedSet.lean`.

The staircase loop of the coarse plaquette of `1 + i + j` has twelve steps in every plane, three for each of its
four sides (`steps_length`): `12² = 144` ordered pairs of steps.

**The seven plaquettes are seven pairs.** The loop is a commutator: the first side, the second side, the first
backwards, the second backwards. A step of the first side and a step of the second side along different axes span
a plaquette (`pairFace`), and carried over the two sides these plaquettes fill the loop.

- **`parallel_card`**: of the nine pairs (step of the first side, step of the second side), exactly two are along a
  common axis and span nothing, in each of the six planes.
- **`blocked_card`**, **`not_blocked_card`**: seven pairs span a plaquette; the other `144 − 7 = 137` pairs of
  steps do not.
- **`surface_spec`**, **`closedOn_surface`**, **`surface_smallest`**: the seven plaquettes are different and form
  a set closed on the coarse loop, so one of the smallest closed sets. **`mem_surface_iff`**, **`pairFace_injOn`**:
  they correspond one to one to the seven pairs.

**All the pairs measure the same seven.**

- **`pairs_area`**: summed over the pairs `i < j` of the twelve steps, `s_i ∧ s_j = 2 (a ∧ b)`, with `a`, `b` the
  two sides.
- **`area_seven`**, **`area_all_planes`**: the six components of `a ∧ b` have absolute values that add to seven,
  and none is zero.
- **`surface_all_planes`**: the surface has a plaquette in each of the six coordinate planes. A three-dimensional
  sublattice has three.

**Beside the thesis.** `thesis_final/lean/Framework/Bedrock/Constants.lean` has `Z_A = 12 = n_c (n_c + 1)`,
`N_{B_6} = Z_A² = 144`, `b = 7` and `cavity_backbone : N_{B_6} − b = 137`; Chapter 8 reads it as the cavity "minus
the modes that cannot close in 3D". On this loop: twelve is the four sides times the norm three; the pairs are
144; seven of them are the plaquettes that close the loop, nine less the two that are parallel; and the closing
surface needs all six coordinate planes. That the two are the same thing is Tom's reading. No statement here
relates the kissing number of the FCC lattice or the walk count `N_{B_6}` to this loop, and the 137 other pairs
do nothing yet: they are counted, not used.

**From the script, not in Lean** (`scratch_closed_set/pairs.py`, in `receipt.txt`). In every plane the 144 ordered
pairs are 12 of a step with itself, 8 parallel, 20 antiparallel and 104 along different axes. In the four planes
where the loop has twelve different links, each smallest closed set has 7 plaquettes, 12 links on the loop, 8
inside and 14 vertices; in the other two, 10, 9 and 13. Every smallest closed set uses all six coordinate planes.

Not here: the identification with the thesis's blocked modes; a statement in which the 137 pairs act; the pairs
between the other two sides (the same plaquettes; the set of pairs is a choice, the count is not); that every
smallest closed set, and every spanning surface, needs all six planes; the count for another half-step.

Checked 2026-11-17: `CoarseLoopPairs.lean` (217 lines, 16 theorems and lemmas, no `sorry`) compiled alone with
`lake env lean -o`, no errors, no warnings, 1.7 GB at peak; `#print axioms` gives `propext`, `Classical.choice`,
`Quot.sound` (or fewer) for its thirteen theorems listed in `scratch_phase_gap/AxiomsSide.lean`. No `lake build`
was run.

## The pair count for other half-steps: seven in every plane is norm 3 (2026-11-17)

Tom, to "Run the same pair count for other half-steps (norm 2, norm 5)?": "Yes, count them".
`YMGap/HalfStepPairs.lean`, on `CoarseLoopPairs.lean`.

**Reducing a loop.** `cancel` takes out a step followed by the same link backwards (`hol_cancel`: same
holonomy); `trim` takes both ends off a word that leaves and returns by the same link (`hol_trim_class`: a
function invariant under conjugation has the same value); `reduce`, **`hol_reduce_class`**. `stepsOf α k` is the
staircase loop of the coarse plaquette of the half-step by `α` in the plane `k`, `loopOf α k` the reduced loop
(**`hol_loopOf`**). For `1 + i + j` it is the `coarseLoop` that `SpatialClosedSet.lean` cut by hand
(**`loopOf_three`**).

**The count.** `Counted` (steps, parallel pairs, the plaquettes of the other pairs closed on the loop, the
projected areas), `SearchedTo` (the kernel's search finds nothing smaller), **`smallest_of`**: the plaquettes of
the pairs are a smallest closed set.

| half-step | norm | steps | pairs | parallel pairs, by plane | smallest closed set, by plane | pairs left | planes with area |
|---|---|---|---|---|---|---|---|
| `1 + i` | 2 | 8 | 64 | 2, 0, 0, 0, 0, 2 | 2, 4, 4, 4, 4, 2 | 62 or 60 | 1, 4, 4, 4, 4, 1 |
| `1 + i + j` | 3 | 12 | 144 | 2 in each | 7 in each | 137 | 6 in each |
| `2 + i` | 5 | 12 | 144 | 4, 0, 0, 0, 0, 4 | 5, 9, 9, 9, 9, 5 | 139 or 135 | 1, 4, 4, 4, 4, 1 |

(`counted_two`, `smallest_two`; `counted_three`, `smallest_three`; `counted_five`, `smallest_five`. The planes are
in the order `(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)`.)

What the table says:

- **Twelve steps is not enough.** Norm 5 also has a loop of twelve steps and 144 pairs, and it gives five or nine,
  not seven.
- **Norm 3 is the one that is the same in every plane.** For norms 2 and 5 two of the six coarse plaquettes lie in
  a coordinate plane (one projection, all pairs along the two axes of that plane or parallel) and the other four
  project on four planes. For norm 3 every coarse plaquette projects on all six.
- **In every row** the smallest closed set is the number of pairs (step of one side, step of the next) that are
  not parallel, and it is the sum of the six projected areas: `4 − 2`, `4`; `9 − 2`; `9 − 4`, `9`.

**From the script, not in Lean** (`scratch_closed_set/halfsteps.py`, in `receipt.txt`). The same numbers for
every quaternion of each norm, up to sign: all 12 of norm 2, all 16 of norm 3, all 24 of norm 5. Norm 4:
`1 + i + j + k` has 16 steps, 256 pairs and ten in every plane, while its projected areas add to eight and the
plaquettes of its pairs are not always closed; the scalar `2` has 8 steps and four. Norms 6 and 7 (`2 + i + j`,
`2 + i + j + k`): 16 and 20 steps, all six projections, projected areas 12 or 14 and 15; the search stops above
ten.

Not here: a general theorem for why the smallest closed set is the number of non-parallel pairs (it fails for
`1 + i + j + k`); every quaternion of a norm in Lean; norms above 5; other paths than the staircase for a coarse
link; the reading beside the thesis, which is Tom's.

Checked 2026-11-17: `HalfStepPairs.lean` (335 lines, 20 theorems and lemmas, no `sorry`) compiled alone with
`lake env lean -o`, no errors, no warnings, 19 seconds, 2.4 GB at peak; `#print axioms` gives `propext`,
`Classical.choice`, `Quot.sound` for its twelve theorems listed in `scratch_phase_gap/AxiomsSide.lean`. No
`lake build` was run.

## Where the projected areas sit: two for each pair of planes and one more; a root gives eight (2026-11-17)

Tom, on the pair count: "the projected area should give 8 in d8 e8 it should be 2Xeach gauge field plus ergent
time fwd and back". `YMGap/ProjectedAreas.lean`, on `HalfStepPairs.lean` and `E8Block.lean`.

The thesis's eight-dimensional cell (Chapter 4) is three equal rotation planes, an unrotated direction and time:
`2 · 3 + 2 = 8`. The counts of the two sections above are sums of projected areas; this section says on which
coordinate planes the areas are.

**Four dimensions.** The six coordinate planes of `ℤ⁴` are three pairs of complementary planes, `(0,1), (2,3)`;
`(0,2), (1,3)`; `(0,3), (1,2)`.

- **`seven_is_six_and_one`**, **`seven_by_pairs`**: for `1 + i + j`, in each of the six coarse planes, the
  projected area is `1` on every coordinate plane except one, where it is `2`, and that one is the plane of the
  coarse plaquette or its complement. Each of the three pairs carries two and the pair of the coarse plaquette one
  more: `7 = 2 · 3 + 1`.
- **`root_two_pairs`**, **`root_area`**: for `1 + i + j + k` (norm 4, twice a Hurwitz unit: a root of `D₄` in
  doubled coordinates), in each coarse plane, the area is `2` on four coordinate planes, which are two of the
  three pairs, and `0` on the third pair, which is never the pair of the coarse plaquette: `8 = (2 + 2) + (2 + 2)`.

**Eight dimensions.** On `ℤ⁸` with the octonion product of `E8Block.lean`, for the 224 unit octavians with four
entries `±½` (in doubled coordinates: four entries `±1` on one of fourteen sets of four axes; the roots of `E₈`
other than `±eₖ`) and each of the 28 coarse planes:

- **`root_kinds`**, **`kinds_occur`**: the 28 projected areas add to **eight**, on four planes of area two, when
  the two sides have the same four axes; to **fourteen**, one plane of area two and twelve of area one, when they
  have two axes in common; to **sixteen**, sixteen planes of area one, when they have none.
- By the script: 1152, 3072 and 2048 of the `224 · 28` cases; 96 roots have eight in twelve planes and sixteen
  in the other sixteen, 128 roots have fourteen in twenty-four planes and sixteen in four. Octonions of norm 3
  give seven or nine, of norm 2 (the roots `eᵢ ± eⱼ` of `D₈`) two or four.

**Beside what Tom says.** Eight does come out for a root, in four dimensions and in eight, and it is four
planes of area two. Read as he says, three of the planes are the gauge fields with two each and the fourth is
time, one forwards and one back. The counts do not make that split: the four planes are alike (they join two
pairs of axes, and when the real axis is one of the four, two of the planes pass through it), and in four
dimensions they are two of the three pairs of complementary planes with the third pair empty. What does have
the form "two for each of three, plus something" is norm 3 on `ℤ⁴`: `2 · 3 + 1`, with the one on the coarse
plaquette's own pair.

Not here: the lattices `D₈` and `E₈` with their own links (their roots) and plaquettes, which is another
computation if "in d8 e8" means that; the smallest closed set on `ℤ⁸` (on `ℤ⁴` for `1 + i + j + k` it is ten,
not eight); a statement that says which planes are gauge fields and which is time.

Checked 2026-11-17: `ProjectedAreas.lean` (341 lines, 33 theorems and lemmas, no `sorry`) compiled alone with
`lake env lean -o`, no errors, no warnings, 68 seconds, 3.4 GB at peak (a first version of the eight-dimensional
check took 28 GB and did not finish; see the file); `#print axioms` gives `propext`, `Quot.sound` and for one
`Classical.choice`, for its nine theorems listed in `scratch_phase_gap/AxiomsSide.lean`. No `lake build` was
run.

## The lattices of the classes at levels 11 and 23, from LMFDB (2026-11-17)

Tom: "isn't it possible to pull from lmfdb"; "okay I put an mcp connector on it"; "Yes, pull them".
`scratch_lmfdb/`: `lattices_level_11_23.json` (the rows and the query), `check.sage`, `receipt.txt`. No Lean.

LMFDB's table of lattices (`lat_lattices_new`, read through the LMFDB MCP connector) has the even lattices of
rank 4, determinant `p²` and level `p` for the prime levels up to 31: three at level 11, six at level 23, each with
its Gram matrix, theta series and 2-, 3-, 5-neighbours. The check, in Sage with nothing from the network:

- each of them is the lattice `I_i · conj(I_j) / (N(I_i) N(I_j))` of exactly one pair `i ≤ j` of right ideal
  classes of a maximal order of the quaternion algebra ramified at `p` and infinity (2 classes and 3 lattices at
  11; 3 classes and 6 lattices at 23);
- the Brandt matrices at 11 are `B₂ = (1 2; 3 0)`, `B₃ = (2 2; 3 1)`, the tables of `YMGap/LatticeClasses.lean`;
- for `l = 2, 3, 5` the `l`-neighbours LMFDB lists for the lattice of `(i, j)` are the lattices of the pairs
  `(i', j')` with `B_l[i, i'] ≠ 0` and `B_l[j, j'] ≠ 0`: the neighbour graph of the lattices is the Brandt graph on
  pairs.

So for these two levels the classes of `LatticeClasses.lean` have actual lattices on file, one for every pair of
classes. Not here: multiplicities (LMFDB lists neighbours without them); level 167 (determinant 27,889 is past the
table's bound of 1000); any Lean; a gauge field on these lattices.

## The class walk at 167 as a model of the Hecke L-functions, against LMFDB (2026-11-17)

Tom: "now we can do crazy math on them to figure out the model on the hecke L function and primes"; "Trust it for
now.. we can build the model and see if its close and then chase that in lean". `scratch_lmfdb/`: `hecke_167.json`
(LMFDB's data and the queries), `model.sage`, `model_receipt.txt`. No Lean; LMFDB is taken as given.

The model is the thesis's (Chapter 14, §14.3 to §14.5.2): for each prime `l` the half-steps of norm `l` between
the 15 lattice classes, with table `B_l`, and the level's own operator `B₁₆₇`. Nothing else goes in.

- **The spectrum.** At each of the 25 primes below 100 the characteristic polynomial of `B_l` is
  `(x − (l + 1))` times LMFDB's polynomials of `T_l` on the newforms `167.2.a.a` and `167.2.a.b`. Exactly, 25 of 25.
- **The gap.** At each of those primes every eigenvalue off the constants is inside `2√l`; the nearest approach
  is `0.971` of the bound, at `l = 3`. From LMFDB's side, over the first 100 good primes it is `0.997` (at
  `l = 173`), and over the 73 prime levels below 400 the nearest anywhere is `0.9998`, at level 251.
- **The flip.** `B₁₆₇` is an involution of the 15 classes with trace 11: eleven classes fixed, two pairs swapped.
  It commutes with every `B_l`. On the 14 common eigenvectors off the constants it is `−1` on the two golden ones
  (`a₂ = −φ, 1/φ`) and `+1` on the other twelve.
- **The zeros.** For each of the 14 eigenvectors: the Dirichlet series with the walk's eigenvalues at the primes
  up to 131, completed multiplicatively, with the eigenvalue of the flip as the sign of its functional equation.
  Its first three zeros are LMFDB's, for all fourteen L-functions, to `5·10⁻¹⁵`. The two with flip `−1` are the two
  that vanish at the centre.

So the model is not merely close: with LMFDB trusted, the walk and the flip carry the fourteen L-functions.
That is what the theorems of Eichler and Jacquet–Langlands say must happen if the tables are the Brandt
matrices; the run checks the tables, the flip and the completion, and is not a new fact about zeros. Nothing
here predicts a zero from fewer data than the eigenvalues, and the constants' eigenvalue `l + 1` gives
`ζ(s) ζ(s − 1)` as the thesis says.

What can be chased in Lean, as finite statements on the tables: the flip (a permutation of the 15 classes that
commutes with `brandt167` and `brandt167_three`), its `−1` plane with `B₂² + B₂ = 1` there (the rate
`(3 + √5)/18` of `Level23.lean`), the polynomials of the tables at more primes, and the bound of Ramanujan at
more norms by `ramanujan_of_certificate`. Not here: any of that; the L-functions themselves in Lean.

## The flip of the fifteen classes at 167 and its golden plane (2026-11-17)

Tom: "Trust it for now.. we can build the model and see if its close and then chase that in lean"; to "Chase the
flip and its golden plane in Lean first?": "Yes, the flip first". `YMGap/Flip167.lean`, on `Level23.lean` and
`LatticeClasses.lean`.

The model run of the section above found that the level's own operator at 167 is a permutation of the fifteen
classes, and that it is `−1` on exactly the two golden eigenvectors. This file proves, on the tables, what can be
said without an L-function.

- **The flip.** `flip167` exchanges the classes `4, 6` and the classes `7, 8` and fixes the other eleven
  (`flip167_involutive`, `flip167_fixed`, `flip167_pairs`); it keeps the masses (`mass167_flip`).
- **The half-steps commute with it.** The tables of norm 2 and norm 3 are unchanged when both classes are
  flipped (**`brandt167_flip`**, **`brandt167_three_flip`**), so `P (u ∘ flip) = (P u) ∘ flip`
  (**`step_two_flip`**, **`step_three_flip`**).
- **The odd plane.** An observable that changes sign under the flip vanishes on the eleven fixed classes
  (`flipOdd_fixed`), so these observables are a plane; they have weighted sum zero (`flipOdd_wsum`) and the
  half-steps keep the plane (`flipOdd_step_two`, `flipOdd_step_three`).
- **It is golden.** On the plane `9 P₂² u + 3 P₂ u = u` (**`golden_two`**: `B₂² + B₂ = 1`),
  `16 P₃² u + 4 P₃ u = u` (**`golden_three`**) and `3 P₂ u + 4 P₃ u + u = 0` (**`two_three_conjugate`**:
  `B₃ = −1 − B₂`). The half-steps of norm 2 and norm 3 are the two roots of `x² + x − 1`, one each way round.
- **The rates.** On the plane a half-step of norm 2 contracts the square norm by `(3 + √5)/18 = (φ/3)²`
  (**`odd_two_contracts`**), which is `rate23`, the rate `Level23.lean` proves for the three classes at 23; of
  norm 3, by `(3 + √5)/32 = (φ/4)²` (**`odd_three_contracts`**, `rate_three_eq`).

With LMFDB taken as given (`scratch_lmfdb/`): the plane is the newform `167.2.a.a`, whose Hecke field is `ℚ(√5)`
and on which `T₂` and `T₃` both have `x² + x − 1`; the flip's eigenvalue is the sign of the functional equation;
and the two L-functions of the plane are the two of the fourteen that vanish at the centre. So the part of the
class walk that the flip turns over is the part with a zero at the centre, and it is the golden part.

Not here: that `flip167` is the operator of the level (it is a table read off Sage, like the Brandt tables);
that the plane is the newform; the sign of a functional equation, a central zero, any L-function; the other
twelve eigenvectors; other norms; the gap; anything on `WordLossContraction`.

Checked 2026-11-17: `Flip167.lean` (304 lines, 28 theorems and lemmas, no `sorry`) compiled alone with
`lake env lean -o`, no errors, no warnings, 7 seconds, 2.0 GB at peak; `#print axioms` gives `propext`,
`Classical.choice`, `Quot.sound` (or fewer) for its thirteen theorems listed in
`scratch_phase_gap/AxiomsSide.lean`. No `lake build` was run.

## The bound of Ramanujan at level 167 at every prime norm below 100 (2026-11-17)

Tom: "Ramanujan at more primes". `YMGap/Ramanujan167a.lean` (norms 5 to 43) and `YMGap/Ramanujan167b.lean`
(norms 47 to 97), written by `sage scripts/ramanujan167.sage`, on `LatticeClasses.lean`.

`LatticeClasses.lean` proves the bound for the half-steps of norm 2 and norm 3 between the fifteen classes, from
exact certificates. These two files do the same for the 23 primes from 5 to 97, with the same theorem
(`HalfStepFamily.ramanujan_of_certificate`) and the same method: for each norm `q`, the table `B_q(167)`, and
nonnegative integers `a_k` and integer vectors `v_k` with
`N · (83 (4q M − Bᵀ M B) + (q − 1)² m mᵀ) = Σ a_k v_k v_kᵀ`, which the kernel checks entry by entry.

- For each norm: `brandt167q<q>`, `level167q<q>`, **`level167q<q>_ramanujan`**: every eigenvalue of the table off
  the constants is at most `2√q` in absolute value.
- **`ramanujan_5_to_43`**, **`ramanujan_47_to_97`**: all of them. With `level167_two_ramanujan` and
  `level167_three_ramanujan`, the bound holds at the 25 primes below 100.
- By `HalfStepFamily.sqLoss_step_le` and `dissipation_ge`, at each of these norms the loss of every class
  observable contracts by `4q/(q + 1)²` at every half-step, and the entropy is dissipated at the rate
  `(√q − 1)²/(q + 1)`, with no hypothesis.

The largest eigenvalue off the constants against `2√q` is in each file's header; the nearest approach is
`0.971` at norm 3, and `0.949` at norm 97 among the new ones. The certificates' integers have up to 189 digits.

Why Sage and not LMFDB for this: Lean needs the table of the walk at each norm and a proof object. LMFDB stores
the eigenvalue data of `T_q` (polynomials, angles) and has no operator matrices at level 167, and a database row
is not a proof. LMFDB's polynomials agree with these tables at all 25 primes (`scratch_lmfdb/model.sage`); that
comparison is outside Lean.

Not here: the bound at all primes at once (Deligne's theorem with Jacquet–Langlands; not in Mathlib); that the
tables are the Brandt matrices of the maximal order at 167; LMFDB's polynomials as Lean statements; a gauge
field; the gap; anything on `WordLossContraction`.

Checked 2026-11-17: `Ramanujan167a.lean` (1,135 lines, 73 theorems) and `Ramanujan167b.lean` (1,044 lines, 67
theorems), no `sorry`, each compiled alone with `lake env lean -o`, no errors, no warnings, about 20 seconds and
3.4 GB at peak each (the 23 norms in one module took 5.9 GB, so they are two); `#print axioms` gives `propext`,
`Classical.choice`, `Quot.sound` for the two summary theorems. No `lake build` was run.

## The time transfer spectra on the route: T7 stated, two inputs (2026-11-17)

Tom: "go back to your list there is so much new lean in the ym gap have you been wiring it together". Before this
step 25 of the 121 modules were on a route to the terminal; the trace route stopped at `OpeningTraceWilson.wilson_gap`,
a ratio of the time transfer spectra uniform along a diagonal of spatial sides at a fixed coupling, and its
docstring said it was not on a route. `YMGap/TimeDefectRoute.lean` writes the missing joins and names what is not
proved.

* **`SliceRatio G β n r`**: the form `wilson_gap` returns (finite quadrature spectra whose traces converge to the
  Wilson partition functions over the spatial torus of side `n` at every time period, every non-top eigenvalue
  eventually at most `r` times the top one). **`FamilySliceGap C o Δ`**: at all large lattices `(N, p)` of the order,
  `SliceRatio` at the family's coupling and side with `r = exp(−Δ a_N)`: a gap `Δ` in physical units.
* **`SliceTransferBridge`** (T7, open, construction): for a family with `Makes` and a `Final`, `FamilySliceGap`
  gives `LatticeGapAbove C o (ℓ + ℓ) κ` with `ℓ > 0`, `0 ≤ κ < 1`. What it needs: the reflected pairs of their
  smeared insertions as matrix elements of powers of the transfer operator on each torus, the quadrature spectra as
  its eigenvalues, the time period to infinity along the order and the shift off the lattice inside the slack `ε`.
  For `x ∈ {1} ∪ [0, κ]`, `κ − (1 + κ)x + x² = (x − 1)(x − κ) ≥ 0`.
* **`FamilyTimeDefect`** (row A4′ along the family, open): (a) and (b) at a box `(N₀, n₀)` with `C.side N p = 2ᵏn₀`
  and `log ρ / N₀ ≤ −Δ a_N`, so the box has time extent at most `|log ρ| / Δ`: a box of fixed physical size.
  `familySliceGapInput_of_timeDefect` (by `sliceRatio_of_timeDefect`, which is `wilson_gap`). The family's coupling is
  positive at every lattice (`beta_nonneg`, from `Selected.represents` and `Fits.delayed`), so `β ≥ 0` is not asked.
* **`FamilyDominated`** (track I, I1, open): at every large lattice the slice spectra are dominated by a confined
  holonomy integral whose letters weigh at most `exp(−Δ a_N)`; `familySliceGapInput_of_dominated` (by
  `HolonomyTrace.ratio_le_max_letter` on each spectrum). Bosonic letters only.
* **Doors**: `jointExistenceWithGap_of_sliceGap`, **`jointExistenceWithGap_of_timeDefect`**,
  **`jointExistenceWithGap_of_dominated`**, each with `SliceTransferBridge`.

**T7, split and proved from its third part (2026-11-17).** Tom: "Prove T7 next", "Yes, split and prove". The first
version called T7 construction; it is not. On a torus of finite period a reflected pair is
`Σ_{m,n} w_{mn} μ_nᵘ μ_mᵛ` over pairs of states; the ratio bounds `μ_n` only against the top state, and a term with an
excited state `m` can make the gap combination negative. So:

* **T7a, `TransferForm`** (construction; not proved): at all large lattices, the reflected pairs at the shifts `0, 1,
  2` are limits of transfer forms (`PairRep`: spectra with the Wilson traces, weights `w ≥ 0`, a remaining period
  `R`). Their spacing is `a_N = 1/denominator N`, so with `ℓ = 1/2` the shifts are `denominator N` and twice that
  many lattice steps: no shift falls off the lattice. `SliceRatio` is now stated for every family of spectra with the
  Wilson traces, so that it applies to the spectra of a transfer form; `sliceRatio_of_timeDefect` proves that form
  (the argument of `wilson_gap` uses only the convergence of the traces).
* **T7b, `gap_form_ge`** (proved): `κP₀ − (1 + κ)P₁ + P₂ ≥ −Θ/4`, `Θ` the excited-state part of the pair at shift
  zero. Top state: `(a − 1)(a − κ) ≥ 0` because `a = μᵏ ≤ rᵏ ≤ κ`; excited state:
  `a² − (1 + κ)ab + κb² = (a − (1 + κ)b/2)² + κ(2 − κ)b²/4 − b²/4 ≥ −b²/4`. `PairRep.gap`: in the limit.
* **T7c, `ThermalVanishes`** (open; analysis): a transfer form whose excited-state part is eventually at most `ε`. It
  contains T7a. `thermalPart_le` (`Θ ≤` row weight `·` excited trace at the remaining period) with `Spectrum.s_le`
  gives `thermalVanishes_of_byDefect`: T7c from `ThermalByDefect`, the row weight times `D e^D` below `ε`, `D` the
  time defect of the Wilson partition functions at the torus's remaining period. Sufficient, not necessary: whether
  the row weight of their renormalised insertions stays bounded as the cutoff is removed is not known here.
* **`sliceTransferBridge_of_thermalVanishes`**: T7 from T7c, `κ = e^{−Δ}`. Doors
  `jointExistenceWithGap_of_sliceGap_thermal`, **`jointExistenceWithGap_of_timeDefect_thermal`**,
  `jointExistenceWithGap_of_dominated_thermal`, **`jointExistenceWithGap_of_timeDefect_byDefect`** (both inputs are
  time defects of the Wilson partition functions). Axioms `propext`, `Classical.choice`, `Quot.sound`.

After it (`dag/ROUTES.md`): 33 of 122 modules on a route (`OpeningTrace`, `OpeningTraceWilson`, `SliceDoubling`,
`SliceGap`, `SliceGaussLaw`, `TraceConcentration`, `HolonomyTrace` and this file joined), 34 closed statements reach
the terminal. Not wired, and why: `TraceFamily`, `TraceCountable`, `TraceDoublingFour` need the partition function as
a trace in each direction (T6, not built); `FiniteVolumeGap` has a constant that tends to one with the volume, and
its identification with the quadrature spectra is part of T7.

Checked 2026-11-17: `TimeDefectRoute.lean` compiled alone with `lake env lean -o`, no errors, no warnings;
`#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for the three doors and
`familySliceGapInput_of_timeDefect`. No `lake build` was run.

## T7a, first half: a transfer form from quadrature matrices (2026-11-17)

Tom: "go back to your list and get everything sorted". `YMGap/TransferTrace.lean` proves the linear algebra in T7a
and leaves one statement about traces of matrices.

* **`trace_pair`**: for a Hermitian `H` with eigenvalues `λ` and eigenvector unitary `U` (Mathlib's
  `spectral_theorem`: `H = U D U*`), and any `A`, `tr(A* Hᵘ A Hᵛ) = Σ_{m,n} |B_{nm}|² λ_nᵘ λ_mᵛ` with `B = U* A U`.
  `Hᵘ = U Dᵘ U*`, then the cyclicity of the trace. `trace_pow`: `tr Hᴺ = Σ λᴺ`.
* `specOf`: the spectrum of a positive semidefinite matrix with positive trace (a largest eigenvalue as the top,
  positive since the trace is).
* **`QuadPairs`**: positive semidefinite matrices `H_j` with `re tr H_jᴺ` converging to the Wilson partition
  functions, matrices `A_j`, normalisations `z_j > 0`, such that the pairs at the shifts `0, k, 2k` are the limits of
  `re tr(A_j* H_jᵘ A_j H_jᵛ)/z_j` with `u + v = R + 2k`. **`QuadPairs.toPairRep`**: a transfer form with
  `w_{mn} = |B_{nm}|² λ_top^{R+2k}/z_j ≥ 0` (`form_eq`). This is the reflection-positivity step of T7a: the weights are
  squares because the same `A` appears on both sides.
* **`QuadratureForm`** (T7a-ii, open): at all large lattices of the family the reflected pairs have quadrature pairs.
  `transferForm_of_quadrature`: T7a from it. What it needs from their library: `closed_eval` (the insertions as a
  chronological product of slab observables), `TimeKernel.learns` (the quadrature), and the time reflection taking
  the slab operator of the future insertions to the adjoint of the past one.
* `QuadThermal` (T7c on quadrature pairs), `thermalVanishes_of_quadThermal`, door
  `jointExistenceWithGap_of_timeDefect_quad`.

Checked 2026-11-17: `TransferTrace.lean` compiled alone with `lake env lean -o`, no errors, no warnings;
`#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for `trace_pair`, `QuadPairs.toPairRep`,
`transferForm_of_quadrature`, `thermalVanishes_of_quadThermal`, `jointExistenceWithGap_of_timeDefect_quad`.
No `lake build` was run.

## T7a, second half: the pairs of a slab observable are traces of the kernel (2026-11-17)

Tom: "we're not looking at their other seciotn and wiring"; "Build the bridge". `YMGap/BrickPairs.lean`.

**Why this file.** `dag/THEIR_WIRING.md` (plan fact F5) shows that their own proof uses the time-slice kernel once,
for reflection positivity, and that their limit semigroup never refers to it. The bridge from the kernel's spectrum
to the limit is therefore ours to build: `SliceTransferBridge`, reduced in the two sections above to
`QuadratureForm` (construction) and the excited-state part (analysis). This file proves the part of
`QuadratureForm` that is about the kernel, for every slab observable, from their own tools.

* **`pair_trace_tendsto`** (any compact space, continuous kernels `T`, `P`): `tr(A_k* H_kᵘ A_k H_kᵛ)` for the
  quadrature matrices `H_k` of `T` and `A_k` of `P` converges to the cyclic integral of `P*`, `u` copies of `T`,
  `P`, `v` copies of `T` (their `TimeKernel.learns`; `sample (op P) = (sample P)ᴴ` is their `oriented`).
* **`pair_closed`**: for a slab observable `D` (their `Brick`) on a torus whose time period is
  `2·width + u + v`: the partition function times the Wilson expectation of `(θD)(b) · D(b + width + u)` is that
  cyclic integral with `T = heat` and `P` the kernel of `D` (their `Time.closed_eval` on the braid
  `θD, u steps, D, v steps`; `Brick.reflect_pulse`: the kernel of the reflected slab is the adjoint kernel).
* **`brickQuad`**: quadrature pairs for the pairs of `D` at the separations `0, k, 2k` (`brickPair`): the matrices
  of `heat` are positive semidefinite (`step_positive`), their traces converge to the Wilson partition functions at
  every time period, the normalisation is the partition function. With `QuadPairs.toPairRep` of the section above:
  **the reflected pairs of every slab observable have a transfer form `Σ w_{mn} μ_nᵘ μ_mᵛ` with `w ≥ 0`**, on a
  torus of every side, at every `β ≥ 0`.
* **`SlabPairs`** (construction; **proved in the next section**): at all large lattices of the family, the reflected pairs of a combination
  of smeared words at the shifts `0, 1, 2` are the pairs of one slab observable at the separations `0, k, 2k`.
  `quadratureForm_of_slabPairs`, `transferForm_of_slabPairs`: T7a-ii and T7a from it.
* `SlabThermal` (T7c on the slab's own quadrature), `quadThermal_of_slabThermal`, door
  **`jointExistenceWithGap_of_timeDefect_slab`** (56 doors in the graph).

**What `SlabPairs` needs, each piece in their library** (read, not assembled): the pair is the cut form of the
smeared insertions (`YM.Extraction.Pairs.at_cut`); an insertion reads a fixed stencil of lattice offsets around its
site (`Family.localO`), so at all large lattices the smeared insertion of a past test is inside the half-torus
(`YM.Extraction.Banks.hair`, `kept`); a continuous function that reads a time window is a slab observable
(`YM.Slice.Time.selects`); a shift of the test by a whole unit of time is the same slab observable `k` steps later
(`Family.rotated` at a translation); the pull-back by the cut is the reflected slab observable
(`YM.Cells.Present.turns_ref`). The one thing to redo: `kept` puts the smeared insertion in the whole half-torus;
`SlabPairs` needs its time window bounded by the support of the test, so that both windows and `2k` further steps
fit in the period.

**What stays open after `SlabPairs`.** The excited-state part (T7c): analysis. The gap of the spectra along the
family (`FamilySliceGapInput`): the open mathematics. `WordLossContraction` is not reduced.

Checked 2026-11-17: `BrickPairs.lean` compiled alone with `lake env lean -o`, no errors, no warnings;
`#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for `pair_trace_tendsto`, `pair_closed`,
`brickQuad`, `quadratureForm_of_slabPairs`, `transferForm_of_slabPairs`, `quadThermal_of_slabThermal`,
`jointExistenceWithGap_of_timeDefect_slab`. Graph regenerated: 3,532 theorems, 162 statements, 56 doors, one
`sorry`. No `lake build` was run.

## T7a proved: the family's smeared insertions are one slab observable (2026-11-17)

Tom: "Yes, assemble it". `YMGap/SlabPairs.lean`: `SlabPairs.slabPairs : BrickPairs.SlabPairs`, and with the two
sections above **`YangMills.transferForm : TransferForm`** and `YangMills.quadratureForm : QuadratureForm`. The
graph computes `TransferForm`, `QuadratureForm` and `SlabPairs` as proved.

**The statement.** For every family with their history and every `Final`, for every combination of smeared words,
at all large volumes and, in each, all fine lattices: the reflected pairs at the shifts `0, 1, 2` have a transfer
form `Σ_{m,n} w_{mn} μ_nᵘ μ_mᵛ` with `w ≥ 0`, over spectra whose traces converge to the Wilson partition functions
at every time period. This is the statement that their lattice correlations in time are matrix elements of powers
of their kernel; their library does not contain it (`dag/THEIR_WIRING.md`).

**The chain, each line a theorem.**

1. `pairRe_eq_form`: the reflected pair of the combination `F = Σ c_j F_{W_j}` is one cut form,
   `Re ⟨F_shifted · (F ∘ θ)*⟩` (their `Banks.at_cut` for each pair of tests, summed).
2. `seen_window`: an insertion reads a fixed stencil of lattice offsets around its site (`Family.localO`). If the
   support of the test ends two units of time before the radius, then at all fine lattices every insertion reads
   only the first `half − 2k` time steps after the reflection plane. (Their `Banks.hair` gives the whole
   half-torus.) `comb_local`: so does `F`.
3. Their `Time.selects`: so `F` is a slab observable `D` whose window starts at the plane, of width `half − 2k`.
4. `stem_shift`: the smeared insertion of a test moved forward by `j` whole units of time is the smeared insertion
   on the field translated `j·k` steps (`seen_add`: their `Family.rotated` at the identity; `shift_weight`: the
   sum over sites reindexed, and at a site that crosses the seam of the torus both weights vanish, `lift_add_nat`).
   So the combinations of the tests moved by one and two units are `D` moved `k` and `2k` steps later (their
   `Time.translation`).
5. `flipValue_oneSided`: the pull-back of a slab observable whose window starts at a site cut is the reflected
   slab observable on the mirror window. (Their `Time.flipValue` is for a window centred on the cut.)
   `form_translate_eq_brickPair`: so the cut form of `D` against its translate by `u` steps is
   `BrickPairs.brickPair D` at separation `u`.
6. `slabPairs`: the three reflected pairs are `brickPair D` at the separations `0, k, 2k`, on a torus whose period
   is `2·width + 2k + 2k`. With `BrickPairs.brickQuad` and `QuadPairs.toPairRep`: the transfer form.

**What it does not do.** The bridge `SliceTransferBridge` is proved from T7c (`ThermalVanishes`), which asks more
than the transfer form: that the part of the pair carried by excited states in the remaining period is small at
all large lattices. That is ground-state dominance at the torus's own time period, uniformly in the mesh, a
statement about the Wilson partition functions (`ThermalByDefect`), and it is open. So is the gap of the spectra
along the family (`FamilySliceGapInput`). No door has lost a hypothesis; `WordLossContraction` is not reduced.
What changed is that the construction between the kernel and the lattice pairs is complete, and what is left on
this line is two statements about partition functions.

Checked 2026-11-17: `SlabPairs.lean` compiled alone with `lake env lean -o`, no errors, no `sorry`;
`#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for `flipValue_oneSided`,
`form_translate_eq_brickPair`, `stem_shift`, `seen_window`, `pairRe_eq_form`, `slabPairs`,
`YangMills.transferForm`, `YangMills.quadratureForm`. Graph regenerated: 3,576 theorems, 166 statements, 56 doors,
one `sorry`. No `lake build` was run.

## T7c reduced: the excited-state part from a chessboard expectation and the time defect (2026-11-17)

Tom: "Yes, reduce it". `YMGap/ChessThermal.lean`, `YMGap/ChessRoute.lean`, and `YMGap/CubicChess.lean` (the join
with `CubicRoute.lean`, written the same evening in another session).

**What T7c asks.** The bridge `SliceTransferBridge` is proved from T7c: the part of the pair at shift zero carried by
excited states in the remaining period, `Θ = Σ_{m ≠ top} Σ_n w_{mn} μ_m^{R+2k}`, is small at all large lattices.
The only bound so far was the largest row weight times the excited trace (`thermalPart_le`); the row weight is a
supremum norm of the insertion, not known to stay bounded as the mesh is removed.

**The inequality** (`ChessThermal.lean`). In the eigenbasis of the kernel, `Θ = (1/Z) Σ_{m ≠ top} ⟨e_m, A*A e_m⟩ λ_mᴾ`,
`A` the matrix of the slab, `P` the remaining period. Cauchy–Schwarz (`thermalPart_sq_le`), the diagonal of a Gram
matrix against its Frobenius norm (`gram_diag_sq_le`, `trace_conjB_sq`), and `s ≤ p e^p` give

    Θ_j² ≤ (re tr((A_j*A_j)²)/z_j) · (Z_j(2P)/z_j) · (p_j e^{p_j})        (QuadPairs.thermal_sq_le)

When the slab is a quarter of the torus, `2P` is the time period `n`, and in the limit of the quadrature
(`ChessPairs.thermal_le`): if `Ch · (D e^D) < ε²` then `Θ ≤ ε` eventually, where `D = 2 log Z(n) − log Z(2n)` is
the time defect of the Wilson partition functions at the torus's own time period and `Ch` is the limit of
`re tr((A*A)²)/Z`. That limit is the Wilson expectation of their chessboard column `θD · D · θD · D`
(`chess_closed`, from their `Time.column` and `Time.closed_eval`; `brickChess`).

**The family** (`ChessRoute.lean`). At all large volumes and all fine lattices in each, the combination of the
smeared insertions is a slab of width a quarter of the time period, with the three reflected pairs
(`quarterSlab`; `seen_window_gen`, `slab_at`). Its chessboard expectation is

    chess = ⟨ ρ(U) · ρ(τ U) ⟩,   ρ = (F ∘ θ)* · F  the pair density,   τ the translation by half the time period

(`chessOf_eq_chess`): four copies of the smeared insertion at the four quarters of the time circle.

**What is left of T7c.** `FamilyChessDefect`: `chess · (D e^D) → 0` along the family
(`quadThermal_of_chessDefect`, `thermalVanishes_of_chessDefect`, `sliceTransferBridge_of_chessDefect`, door
`jointExistenceWithGap_of_timeDefect_chess`). It follows from two inputs (`familyChessDefect_of_bound`):

* **`FamilyChessBound`** (**proved since**, `YangMills.familyChessBound`, section "The chessboard bound proved"
  below): `chess` stays bounded along the family. A correlation of smeared insertions at
  separated points; two of its four copies sit half a period away, so the points do not stay in a compact set and
  their compact-set bound (`Extraction.Bound`) does not apply as it stands. **Checked against their theorems
  (`YMGap/PointBound.lean`; Tom: "Yes, check it").** The proof of their bound does not use the compact set:
  `Around.fits_budget` bounds a lattice point function of `n` insertions by `Aⁿ` whenever the points are separated
  by `r` in some coordinate modulo the period, and the budgets it consumes follow from the cell hypothesis that
  every `Final` carries. So `PointBound.pointBound_of_final`: from a `Final`, for every tuple of tokens and every
  `r > 0`, one constant bounds every lattice point function at points separated by `r`, at all large volumes and
  all fine lattices, wherever the points are. `chess` is a sum of such point functions with the weights of four
  copies of the tests. That expansion, the separation of the four-copy configuration and the bound on the Riemann
  sums of the tests are written in `YMGap/ChessBound.lean`; no further estimate of their theory was needed.
* **`FamilyPeriodDefect`** (open): the time defect at the torus's own period tends to zero. Partition functions
  only: ground-state dominance at the physical time period of the box, uniformly in the mesh.

**Joined with the cubic start** (`CubicChess.lean`). `CubicRoute.lean` proves `FamilyPeriodDefect`
(`ownPeriodDefectVanishes_of_cubicStart`) and the gap of the spectra along the family
(`familySliceGapInput_of_cubicStart`) from one input, `CubicRoute.FamilyCubicStart`: at a cube of fixed physical
size, `16 log Z(n₀) − log Z(2n₀) ≤ 4⁻⁷`, with a four-period extension of their partition functions. So

    jointExistenceWithGap_of_cubicStart_chessBound : FamilyCubicStart → FamilyChessBound → JointExistenceWithGap

Two inputs: an inequality between partition functions at one box, and a bounded four-fold correlation. Everything
between is proved: the transfer form (`YangMills.transferForm`), the spectral core T7b, and the reduction of the
excited-state part.

**What this does not settle.** Both inputs are open, and **the cubic start cannot hold on their lattices** (checked
2026-11-17). It asks the family's side to be `2ᵏ · n₀` with `n₀ a` bounded. Their library builds a calendar in one
place (`YM/Price/Waits.lean`, `Program.book`): periods `4(M + i + 1)`, every multiple of four, and odd blocks. So
the side `4qK` has exactly two factors of two when the quarter `q` is odd, and a cube that reaches it by doublings
has physical side at least `q` (`quarter_le_of_dyadic`); under the cubic start every large period would have an
even quarter (`cubicStart_bounds_odd_quarter`), and the existence statement asks for every sequence of periods. So
the door above is empty for the family their theorem returns. The route that fits is `BlockRoute.lean` (the
family's own odd blocks as factors); `FamilyPeriodDefect` is derived from it in `BlockPeriod.lean` (next paragraph).

**The time defect at the torus's own period, from the block route** (`YMGap/BlockPeriod.lean`; Tom: "Yes, derive
it"). For time periods `N ≤ N'`, if every excited eigenvalue of the time transfer spectra is at most `r` times the
top one, then `D(N') ≤ 2 r^{N'−N} · D(N) e^{D(N)}` (`defect_le_of_ratio`: the excited trace decays at the ratio,
`s_le_ratio_pow`). The block route gives both ingredients at one lattice: the defect at the top of its diagonal,
`A · D(M) ≤ ρ^W` (`block_iterate`), and the ratio `r = exp(log ρ / N₀)` (`sliceRatio_of_block`). For a box no
taller than wide (`N₀ ≤ n₀`), `M ≤ n` and

    D(n) ≤ exp(n · log ρ / N₀) ≤ e^{−Δ · period}        (periodDefect_le_of_block, periodDefect_le_exp)

So the block start along the family (`FamilyBlockStart`: `BlockRoute.FamilyBlockDefect` with `N₀ ≤ n₀`) gives
`FamilyPeriodDefect` (`familyPeriodDefect_of_blockStart`) and the gap of the spectra, and

    jointExistenceWithGap_of_blockStart_chessBound : FamilyBlockStart → FamilyChessBound → JointExistenceWithGap

Its factors are free, so they may be the family's own odd blocks (`BlockRoute.side_eq_blocks`): this door is not
excluded by their schedule. Both inputs were open when this was written; the chessboard bound is proved in the
next paragraph. Compiled alone, no `sorry`, standard axioms; graph: 3,672 theorems, 178 statements, 64 doors, one
`sorry`. `WordLossContraction` is not reduced; this is a different door to the same terminal.

**The chessboard bound proved** (`YMGap/ChessBound.lean`; Tom: "boosh write it then hodge").
`YangMills.familyChessBound : FamilyChessBound` is a theorem. The chain, in order:

1. `fac_eq`: each of the four copies in `chess` (the combination, its time reflection, and the translates of both
   by half the time period `τ`) is a weighted sum of products of insertions. The reflected copies go through their
   `Banks.reflectedK`, the translated ones through `SlabPairs.seen_add`. `density_eq_prod`: the integrand of `chess`
   is the product of the four copies.
2. `moment_prod_sum_le`: an expectation of a product of sums is at most `A` times the product of the sums of the
   absolute values of the weights, if every expectation of a product of terms with non-zero weights is at most `A`.
3. `moment_ins_eq`: a product of four terms, one from each copy, is one lattice point function (their `lifted`) at
   the points `(θ r₁, r₂, θ r₃ + τ, r₄ + τ)`.
4. `sep_uT` (`slot_sep`, `time_sep`): where the weights do not vanish those points are separated in some
   coordinate, modulo the period. Inside one copy by the support of its test (their `Gaps.someGrows`); between two
   copies in time: the supports lie in times `[ε, T]`, so the four copies sit in `[−T, −ε]`, `[ε, T]`,
   `[R − T, R − ε]`, `[R + ε, R + T]` on a circle of length `2R`, apart by `ε` once `2T + ε ≤ R`.
5. `PointBound.pointBound_of_final` bounds each such point function by one constant, for each of the finitely
   many choices of four tests.
6. `weight_sum_le`: the Riemann sums of the absolute value of a test are bounded on every lattice (the support
   lies in a box, the test is bounded, a box of side `2R₀` holds at most `(2R₀/a + 1)⁴` lattice points).

So `chess ≤ A · (Σ_j |c_j| B_j)⁴` at all large volumes and all fine lattices (`chess_bounded`). The doors:

    jointExistenceWithGap_of_blockStart            : FamilyBlockStart → JointExistenceWithGap
    jointExistenceWithGap_of_sliceGap_periodDefect : FamilySliceGapInput → FamilyPeriodDefect → JointExistenceWithGap

The first has one open input, the block start: growth and smallness of the time defect of the Wilson partition
functions at a box of bounded physical time extent, no taller than wide, on their own lattices. Everything between
it and the terminal is proved: the gap of the spectra and the defect at the torus's own period (`BlockRoute`,
`BlockPeriod`), the transfer form of the pairs (T7a), the spectral core (T7b), the excited-state part (T7c, by the
chessboard expectation and the defect). The block start is the open mathematics of line A. `WordLossContraction`
is not reduced; this is a different door to the same terminal.

**The Hodge index of the transfer form** (`YMGap/HodgeIndex.lean`; Tom: "have we tried the hodge index as well
for a solution"). The Hodge index theorem says an intersection form has one positive direction, the ample class
`H`, and is negative on its complement: `(D·D)(H·H) ≤ (D·H)²`. Here the form is that of `T − κ` on a spectrum of
a transfer operator, `B(u, v) = Σ_i (μ_i − κ) u_i v_i` (`shiftForm`), and `H` is the top state, `B(H, H) = 1 − κ`.

* `hasIndex_iff_gap`: for `κ < 1` the index inequality holds for every vector exactly when every eigenvalue other
  than the top one is at most `κ`. So the Hodge index of the transfer form is the gap of the spectrum with a
  single top state (a second state of eigenvalue one would be a second positive direction).
* `hodge_reverse_cauchy`: under the gap the form is Lorentzian, `B(u,u) B(v,v) ≤ B(u,v)²` whenever `B(u,u) ≥ 0`;
  `top_ne_zero_of_pos`: a vector of positive square has a component on the top state.
* `pair_hodge`: on a time circle, for a transfer form of pairs with weights `w ≥ 0`: the pair at shift `k` less
  `κ` times the pair at shift zero is at most `(1 − κ)` times the vacuum part, plus the excited-state part. At a
  finite period every excited state `m` is a further positive direction, of size `μ_m^{period}`: the failure of
  the index on a circle is the excited-state part, which is what T7c bounds.
* `familyHodge_iff_sliceGapInput`: the Hodge index of the spectra with the Wilson traces, along the family, is the
  ratio input of line A. Doors `jointExistenceWithGap_of_hodge : FamilyHodge → FamilyPeriodDefect →
  JointExistenceWithGap` and `familyHodge_of_blockStart : FamilyBlockStart → FamilyHodge`.

**The ample class is the record's photon** (corrected the same day; Tom: "we've done that ample calss we can").
The first version of this section said that nothing here plays the part of the ample class. That was wrong: it was
written without reading `GapCertificate.lean` (line C of the plan) or rh-lean's `RH.Hodge`
(`photon_is_ample_class`, `HodgeHyp`, `hodge_inequality`, and `hodge_index_theorem_surface` from the facts of
OpenAI's Seshadri development). The index in the record's form is the pole-paid certificate
`GapCertificate.PolePaid`: a pencil plus the photon's payment is a sum of squares,
`P(u) + c · φ(u)² = Σ a_k l_k(u)²`.

* `hasIndex_iff_polePaid` (`polePaid_of_gap`, `gap_of_polePaid`): for a transfer spectrum the index at `κ` is a
  pole-paid certificate with pencil `κ − T`, photon part the component on the top state and payment `1 − κ`; the
  squares are the other states, with weights `κ − μ_i`.
* The certificate is exhibited with no hypothesis on the walk of the lattice classes at level 167
  (`GapCertificate.level167_two_polePaid`). On their chamber it is `ConstructedPolePaid`, with the door
  `jointExistenceWithGap_of_polePaid`.

What is open: for the Wilson spectra no sum of squares is exhibited. `FamilyHodge` is the same statement as
`FamilySliceGapInput`, and is line C's input on the spectra. The same shape is in `ZeroPair.pairSum_sq_le_iff` (a
discriminant at most zero exactly on the line) and in the core T7b (`gap_form_ge`, the form of
`(T − κ)(T − 1)`, which does not see a second top state; the index does).

**The block start, on their side** (Tom: "you're not looking at their openAI side"). (i) How their own O(3) paper gets the start of its doubling criterion, with no renormalisation group (`openai-math/preprints/The-canonical-massive-continuum-limit-of-the-two-dimensional-O3-model-October-4-2026/build/sections/preliminary.tex`, Prop. "Preliminary mixing and rectangular doubling", read this day): for bond strengths up to `b`, on tori of sides at least `C·X(b)`, `X(b) = C exp((4π − η)b)`, `0 ≤ 4 log Z(n,w) − log Z(2n,2w) ≤ C(1+b+n+w)^p e^{−c·min(n,w)/X(b)}`. Its proof: the stiffness `H_Q` of a pinned square (the response to slowly varying rotations: the mean second derivative of the action less the variance of the current), `H_Q ≤ b` at the start; the stiffness iteration (from `H_R ≤ h` to `H_{R*} ≤ B^{−D}` with `log(R*/R) ≤ 4πh + C√(B log B)`), driven by the Ward identity for rotations about axes that do not commute (its factor ½ is the gain); small stiffness gives decorrelation, decorrelation gives the doubling bound. The Lean of the decay half is `openai-math/lean/OAI/Probability/ClassicalON/` (pinned blocks, mixed Ward, matrix square, torus double); it is not in `ym_gap/OAI/`. `FamilyBlockStart` is the Yang–Mills statement in the place of that proposition. Its analogue of the stiffness was not stated in `ym_gap` when this was read. **Written (2026-11-17, `PinnedStiffness.lean`; Tom: "Yes, write it"): the stiffness of a pinned cell of the lattice law, with its starting bound.** In a gauge theory a rotation of the links that is a gauge transformation costs nothing; what costs is a twist of the plaquettes, the holonomy of `p` multiplied by a group element `τ p` (`twistEnergy`; for the powers of a scalar element it is the twist of `TwistedTrace.lean`, `twistEnergy_scalar`, `cellZ_torus_scalar`). A pinned cell is a set of free links with the others fixed (`pin`, `pinnedLaw`). `stiffness β ν τ = 2 log Z(1) − log Z(τ) − log Z(τ⁻¹)`: the second difference of the free energy in the twist, the finite-twist form of the stiffness. **`stiffness_le`, `pinned_stiffness_le`: for `β ≥ 0`, every pinned cell and every pins, `stiffness ≤ 2β · Σ_p (1 − rtr τ_p)`**, the coupling times the Wilson energy of the twist field: the counterpart of their `H_Q ≤ b`. It rests on `rtr_second_diff` (for unitary `τ`, `h`, the second difference in `τ` of `1 − rtr(τh)` is at most `2(1 − rtr τ)`: twice the real part of `tr(B*BK)` is `tr((BK)*(BK))`, `B = 1 − τ`, `K = 1 − h`). **The Ward identities joined (same day; Tom: "yes we should already have that").** They were in the record: `TwistedTrace.lean` (a central twist of the links adds its coboundary to the twist of the action; the partition function depends on the twist modulo coboundaries) and `WilsonLoop.lean` (gauge covariance of the holonomy). For the pinned cell, in finite form: the central part, `cellZ_pinned_coboundary`, `stiffness_pinned_coboundary`, `stiffness_pinned_coboundary_one` (the coboundary of a central twist of free links changes no partition function and has no stiffness, whatever the twist already there and whatever the pins); the part that does not commute, `cellZ_pinned_gauge`, `cellZ_pinned_gauge_one`, `stiffness_pinned_gauge` (a gauge transformation of the pins conjugates the twist at the base point of each plaquette; the free energy of a pinned cell depends on the pins only through their gauge class; the stiffness is covariant). **Their mixed Ward identity read, and its generating identity carried over (same day, `CornerTwist.lean`; Tom: "Yes, carry it over").** In their Lean (`openai-math/lean/OAI/Probability/ClassicalON/`: `FiniteVolume`, `RotationWork`, `MixedWard`, `RotationInequality`) everything comes from one exact identity, `Z_gauge`: a rotation of the sites moves the twist of the bonds, `U_x⁻¹ K_e U_y`, and rotates the pins. The mixed Ward identity `mixedResponse_ward` is its fourth-order term in a plane of rotations, the commutator form its second-order term, and the inequality (`commutatorForm_bound`, `rotation_family_bound`) bounds the second response of commutator forms. For the lattice law sites become links and bonds plaquettes; a twist of a link puts group elements between the links of a plaquette, so the twist is one element at each of its four corners (`Corners`, `cornerPlaquette`, `cornerEnergy`, `cornerZ`; with a twist at the base point only it is the twist of `PinnedStiffness`, `cornerZ_base`). `Corners.move` is the counterpart of their `gauge`; **`cornerZ_biTwist`** the counterpart of `Z_gauge`, for every element of the group; **`cornerZ_free`**, **`cornerZ_exact`** of `Z_gauge_of_fixes_pins` (an exact twist of the free links costs nothing); `cellZ_eq_cornerZ_moved` (a twist of the plaquettes has the partition function of any of its moves); `Corners.move_move`, `Corners.exact_mul` (moves compose; the exact twist of a product is the product of the exact twists after the first is conjugated by the second, which is where the commutator enters). **The derivatives in the corner twists, to second order, and the two Ward identities of the one-axis twist (same day, `TwistCalculus.lean`; Tom: "Yes, the derivatives").** (1) `ward_of_const`: for energies `E_t` on a finite measure space with two bounded measurable derivatives, if `∫ exp(−β E_t)` does not depend on `t` then `∫ E′ e^{−βE} = 0` and `∫ (E″ − β E′²) e^{−βE} = 0`. (2) A plaquette with exponential twists at its corners: `plaqM`, `plaqm`; its derivative is the sum over the corners of the speed times the same with one more `X` there (`hasDerivAt_plaqM`, `hasDerivAt_plaqm`); `iter k` is the `k`-th derivative for every `k` (`hasDerivAt_iter`), bounded uniformly in the parameter (`abs_iter_le`). (3) `expAt`: the exponential of the Lie algebra as elements of the group (their `generates`), with `expAt_add`, `expAt_neg`; `speeds f = (f₁ − f₄, f₂, 0, −f₃)`, the counterpart of the gradient; `move_axis`: twisting the links by `exp(t f X)` moves the trivial corner twist to the one-axis corner twist with those speeds. (4) **`ward_axis`**: for `X` in the Lie algebra, `f` vanishing off the free links, `β ≠ 0`, a measure invariant on both sides, under the law of the pinned cell with the Wilson weight: the mean of the first derivative of the energy along the twist vanishes, and the mean of the second derivative is `β` times the mean square of the first. The counterpart, to second order, of their `Z_gradient_line` and `fourthResponse_axisGradient`. **Two axes, to the fourth mixed derivative (same day, `TwoAxis.lean`; Tom: "Yes, two axes").** (1) `ward_two_of_const`: for an energy with mixed derivatives `E i j` (`i, j ≤ 2`, bounded, measurable), if `∫ exp(−βE)` does not depend on the two parameters then at the origin `∫ (E₁₁ − β E₁₀E₀₁) e^{−βE} = 0` and `∫ ∂₁²∂₂² e^{−βE} = 0`, the latter written out: `−βE₂₂ + β²(2E₁₁² + 2E₀₁E₂₁ + E₂₀E₀₂ + 2E₁₀E₁₂) − β³(E₂₀E₀₁² + 4E₁₀E₀₁E₁₁ + E₁₀²E₀₂) + β⁴E₁₀²E₀₁²`. (2) The plaquette with twists along two axes: the word `A₀B₀U₀A₁B₁U₁A₂U₂B₂A₃U₃B₃` (`T2`); read from its first `A`-twist it is the one-axis plaquette in `s`, read from its first `B`-twist (the trace is cyclic, `T2_cyc`) the one-axis plaquette in `t`; so both derivative rules hold and `I ka kb` is the mixed derivative of every order (`hasDerivAt_I_s`, `hasDerivAt_I_t`), bounded uniformly (`abs_I_le`). (3) `twoTwist`: `exp(s f A)·exp(t h B)` on the left of each link; `move_two`: it moves the trivial corner twist to one whose base corner is `e^{−t h₄B} e^{s(f₁−f₄)A} e^{t h₁B}` (the order of the factors is where the two axes fail to commute); **`ward_two_axis`**: for `A`, `B` in the Lie algebra, `f`, `h` vanishing off the free links, under the law of the pinned cell with the Wilson weight, at `s = t = 0`: the mean of the mixed second derivative of the energy is `β` times the mean of the product of the two first derivatives, and the mean of the fourth mixed derivative of the weight vanishes. That fourth-order identity is the one their `mixedResponse_ward` is read off (`fourthResponse_plane_even`). **The commutator form identified, and the identity at second order (same day, `CommutatorForm.lean`; Tom: "Yes, reorganise it").** In their Lean the commutator form of two functions on the sites is half their cross form on the bonds. Here: the exact twist has `e^{−t h₄B} e^{s(f₁−f₄)A} e^{t h₁B}` at the base corner of a plaquette, the naive gradient twist has `e^{s(f₁−f₄)A}` and `e^{t(h₁−h₄)B}` there; moving `B` across `A` leaves `[A, B]` at the base point (`I11_shift`), and after the part that is itself exact what is left is the **wedge** `(f ∧ h)(x; i, j) = f(x,i)h(x,j) − f(x,j)h(x,i)` times `½`. So the commutator form of two functions on the links is half their wedge at the base point of each plaquette (`wedge`, `commBase`, `wedgeE`). **`ward_wedge`**: under the law of the pinned cell with the Wilson weight, the mean of [the naive mixed second derivative of the energy (`symE`) − β · (first derivative along `A`) · (first derivative along `B`)] is half the mean of `Σ_p (f ∧ h)(p) · Re tr([A, B] · plaquette_p)/N`: the mixed second response of the naive gradient twists, which vanishes when the axes commute, is the first response to the commutator along the wedge. **`ward_commutator`**: the first Ward identity holds along `[A, B]` for the one-axis twist with the product `f·h`, without assuming `[A, B]` in the Lie algebra (from the two orders of the two-axis twist; `I11_swap`). **The fourth-order identity, for a general twist and for an su(2) triple (2026-11-18, `FourthWard.lean`; Tom: "Yes, su(2) triple").** Their route is followed (`fourth_noncommuting_identity`, `gaugeJet_plane_four_even`, `fourthResponse_plane_even`). For `F` on the links with values in the Lie algebra, the naive gradient twist `exp(t dF)` of the plaquettes, moved by the link twist `exp(−tF)`, leaves one twist, `exp(tF₄) exp(t(F₁−F₄)) exp(−tF₁)` at the base corner (`move_naive`; `1`, `4` the two links that leave the base point); so the two have the same partition function at every `t` (`Z_naive_eq_base`) and the same first four derivatives of it (`Gint_eq_of_eq`). **`fourth_noncommuting`** (their `fourthResponse_gauge`): under the law of the pinned cell the fourth response to the naive twist is the mean of `β · Σ_p Re tr(J₄(F₄,F₁) · plaquette_p)/N + 3β² (Σ_p Re tr([F₄,F₁] · plaquette_p)/N)²`. **`tm_four`** (in any ring): the fourth moment of `e^{tP} e^{t(Q−P)} e^{−tQ}` is `J₄(P,Q) = 3[P,Q]² + [P,[P,[P,Q]]] + [P,[Q,[P,Q]]] + [Q,[Q,[P,Q]]]`. **`tm_four_plane`**: for `A`, `B` with `[A,[A,B]] = −κ₁B` and `[B,[A,B]] = κ₂A` (`Triple`; `su2_triple`: the generators of su(2), `κ₁ = κ₂ = 1`) every nested bracket in the plane is a multiple of `C = [A,B]`, in every representation (theirs is checked on the 3 × 3 matrices). **`fourth_plane_even`** (their `fourthResponse_plane_even`): the fourth response of `fA + hB` plus that of `fA − hB` is six times the mean of `β · Σ_p (f∧h)(p)² Re tr(C² · plaquette_p)/N + β² (Σ_p (f∧h)(p) Re tr(C · plaquette_p)/N)²`: the second response to the commutator form of `CommutatorForm.lean`. **`fourth_axis`** (their `fourthResponse_axisGradient`): along one axis the fourth response vanishes. **The bound (same day, `CommutatorBound.lean`; Tom: "Yes, the bound").** Their bound has three steps (`complexSecondResponse_upper`, `secondAxisResponse_gradient_diag`, `commutatorForm_adjust`). A corner twist along one axis `C` is a real number at each corner of each plaquette (`axE`, `secondResp`: the second derivative of its partition function at no twist). The first step carries over as it stands, with no hypothesis on `C`: **`secondResp_lower`**, for `β ≥ 0`, `−S(u) ≤ β‖C‖² Σ_p (Σ_corners |u|)² · Z` (with `|Re tr M| ≤ N‖M‖`, `abs_tr6_le`). The second carries over for `C` in the Lie algebra: **`secondResp_add_exact`**, adding the speeds `(φ₁−φ₄, φ₂−ψ₁, ψ₃−ψ₂, ψ₄−φ₃)` of an exact twist (the links twisted by `exp(tφC)` on the left and `exp(tψC)` on the right; `move_axis_two`, `Z_axis_add_exact`) does not change the second response. The third needs the commutator form at every corner: for the cross form of `f`, `h` between the two links that meet at each corner (`crossSp`, `commSp`), commutator form + exact twist of `½fh` = (mean of `f` at the corner) × (difference of `h` at the corner) (`comm_adjust`), so **`comm_bound`** (their `commutatorForm_bound`): `−S(commSp f h) ≤ β‖C‖² · min(F² Σ_p (Σ_corners |dh|)², H² Σ_p (Σ_corners |df|)²) · Z` for `|f| ≤ F`, `|h| ≤ H`, both zero off the free links. **The form of `FourthWard.lean` is at the base corner alone** (it twists the links on the left only): `secondResp_wedge` (the right side of `fourth_plane_even` is `6 · secondResp` of the wedge at the base corner), **`fourth_plane_even_lower`**: `−(fourth response of (f,h) + of (f,−h)) ≤ 6β‖[A,B]‖² Σ_p (f∧h)(p)² · Z`, and `sum_wedge_sq_le`: `Σ_p (f∧h)(p)² ≤ 2(H² Σ_p (f₁−f₄)² + F² Σ_p (h₁−h₄)²)`, both terms and not the smaller. The trade of one term for the other is not available there: **`exact_base_only`**, an exact twist whose speeds vanish at the second, third and fourth corners of every plaquette vanishes at the base corner too. The minimum needs the two-sided twist (each link conjugated by its own element; constant, it is the global rotation that leaves the energy unchanged, which the left twist is not), whose naive twist has a difference at every corner and whose commutator form is `commSp`. **The fourth-order identity of the two-sided twist (same day, `TwoSidedWard.lean`; Tom: "Yes, two-sided").** The twist is `U_e ↦ e^{tF_e} U_e e^{−tF_e}`; a corner sits between two consecutive links of the plaquette (`prevL`, `nextL`). The naive twist has `exp(t(F_next − F_prev))` at every corner; moved by `exp(−tF)` on both sides (`move_naive2`) it has the word `exp(tF_prev) exp(t(F_next − F_prev)) exp(−tF_next)` at every corner (twelve exponentials on a plaquette; `tj`, `jwordm`), each `1` to first order and `[F_prev, F_next]` at second. **`iter_four_of_first_zero`**: with no first-order term at any place, the fourth derivative of a word with four places is the fourth-order terms of the places plus six times the second-order terms of two places. **`fourth_two_sided`** (their `fourthResponse_gauge`): the fourth response to the naive two-sided twist is the mean of `β · J4T + 3β² · K2T²` (the commutators and the fourth moments at the four corners, and six times the commutators at two corners). **`fourth_two_plane_even`**, `fourth_two_plane_even_comm` (their `fourthResponse_plane_even`): in the plane of a triple the fourth response of `(f,h)` plus that of `(f,−h)` is `6 · secondResp C (crossSp f h) = 24 · secondResp C (commSp f h)`, the second response to the commutator form at every corner. **`fourth_two_plane_even_lower`** (their `mixedResponse_diagonal` with `commutatorForm_bound`): for `β ≥ 0`, `[A,B]` in the Lie algebra, `|f| ≤ F`, `|h| ≤ H`, both zero off the free links, `−(fourth response of (f,h) + of (f,−h)) ≤ 24β‖[A,B]‖² · min(F² Σ_p (Σ_corners |dh|)², H² Σ_p (Σ_corners |df|)²) · Z`. `fourth_two_axis`: along one axis the response vanishes. **The Ward identity in four functions, and the family (same day, `MixedWard.lean`; Tom: "Yes, the family").** Their `rotation_family_bound` is put together from three statements: the Ward identity in four functions (`complexMixedResponse_ward`, `complexMixedResponse_paired`); a direct lower bound on the sum of the mixed fourth responses of the family (`fourth_family_lower`: `−(6β² + 4β√β + β)` times the Hilbert–Schmidt square of the gradients, an estimate of the naive observable term by term and not a Ward identity); and `commutatorForm_bound` for every pair. The first is carried over. The first and second derivatives of the energy of a corner twist are a linear and a symmetric bilinear form of the speeds (`Lg`, `Bg`), so the second response is a symmetric bilinear form (`secondBil`, `secondResp_eq_bil`). **`mixedR`**: the mixed fourth response in four functions, the coefficient of `s₁t₁s₂t₂` in the fourth response to the naive two-sided twist of `(s₁f + s₂h)A + (t₁g + t₂k)B`, written as the alternating sum over four signs divided by `4!·2⁴`. **`mixed_ward`** (their `mixedResponse_ward`): `4 · mixedR f g h k = secondBil(cross f g, cross h k) + secondBil(cross f k, cross h g)`; `mixedR_diag` (their `mixedResponse_diagonal`). **`mixed_paired`** (their `complexMixedResponse_paired`, with real and imaginary parts): `secondBil(cross a b, cross c d) = mixedC a b c d + ¼(secondResp(cross a c − cross b d) + secondResp(cross a d + cross b c))`, `mixedC` the real part of the mixed response of `a + ib` and `c + id`. **`family_split`**: the second response to the sum of the cross forms of a family of pairs `(a_i, b_i)` is the sum over the pairs of the family of `mixedC` plus a quarter of the two second responses of the pair. **`family_lower_of_mixed`**: for `β ≥ 0`, `−secondResp(Σ_i cross a_i b_i) ≤ Σ_{i,j} (−mixedC + ¼β‖[A,B]‖²(‖re_ij‖² + ‖im_ij‖²) · Z)`: the family bound reduced to the lower bound on `Σ_{i,j} mixedC`. **The Ward input of their estimate (same day, `CurrentMoment.lean`; Tom: "Yes, the estimate").** Their `fourth_family_lower` is a bound on an explicit observable: `familyObservable_contraction` writes the sum over the pairs of the family of the mixed observable as the square of a paired current plus eleven sums in the kernel `T(e,l) = Σ_i u_i(e) conj(u_i(l))`, and `norm_familyRemainder_le` bounds each of the eleven with one Ward input, `row_current_moment`: a row of the kernel is a gradient, so the second moment of its current is at most `β` times the square of the row. That input is carried over. **`secondBil_exact_right`** (their `secondAxisResponse_gradient_right`): the second response to an exact twist vanishes against every twist. **`ward_current`**: for `β ≠ 0` the mean of `β · (current of u) · (current of the exact twist)` is the mean of the second derivative of the energy in the two. **`current_moment`** (their `row_current_moment`): for `β ≥ 0`, `β · ∫ (current of the exact twist)² · weight ≤ ‖C‖² · Σ_p (Σ_corners |speed|)² · Z`. **The mixed response as the mean of an explicit observable (same day, `MixedObservable.lean`; Tom: "Yes, the observable").** Their `mixedObservable` is `MixedAlgebra.four` on the coefficients of the configuration: fifteen terms, one for each way of splitting the four functions into blocks, a block giving the derivative of the energy in its functions; their energy is a sum over the bonds with one twist on each, so that derivative is a number on the bond times the product of the functions there. On the lattice a plaquette has four corners: `ordw U [Z₁,…,Z_k]` is the sum, over the ways of giving each of `k` matrices a corner, of the trace of the plaquette with them at their corners (multiplied in the order of the list where they share a corner), and `ordE` is its sum over the plaquettes. `iter_eq_ordw`, `naiveE2_ordE`: the `k`-th derivative of the energy of a twist is `ordE` of `k` copies of its axes; `ordw_entry_add`, `ordw_entry_smul`: linear in each entry; `abs_ordw_le`, `abs_ordE_le`: bounded by the product, over the entries, of the sum of their norms at the four corners. The four directions `dirY` are `fA`, `hA`, `gB`, `kB`, each with the differences of its function at the corners; `ord1`,…,`ord4` are the ordered forms of the energy in them. **`mixedObs`** is `fourObs` on those forms; with `G_S = −β ·` (the symmetrised form of the directions in `S`) it is `G₀₁₂₃ + Σ_j G_j G_rest + G₀₁G₂₃ + G₀₂G₁₃ + G₀₃G₁₂ + Σ_{a<b} G_a G_b G_rest + G₀G₁G₂G₃`. **`alt_fourthObs2`**: the alternating sum over four signs of the fourth-order observables of `(ε₁f + ε₂h)A + (ε₃g + ε₄k)B` is `384 · mixedObs`, at every configuration (`alt_tuples`: the alternating sum of a sum over four indices keeps the tuples of four different indices, sixteen times; `bell_tuples`; `symB_eq_four`: the twenty-four orderings give the fifteen terms). **`mixedR_eq_mean`**: `mixedR` is the mean of `mixedObs` against the Wilson weight; `integrable_mixedObs`; `ord1_eq_Lg`: the first-order forms are the currents of `MixedWard.lean`, of the differences of the functions. **The contraction over the family (same day, `FamilyContraction.lean`; Tom: "Yes, the contraction").** Their `four_family_contraction` is for coefficients that are numbers on the bonds; on the lattice the coefficient of a derivative of order `k` is a tensor over `k` corners of plaquettes, so it is written for coefficient tensors. `Coef` (the tensors `a`, `b`, `aa`, `ab`, `bb`, `aab`, `abb`, `aabb` on a finite set, in any commutative ring), `lin1`…`lin4` (their forms), `four` (the fifteen terms), `paired`, `famKernel`, `remK` (the eleven sums in two kernels: a kernel enters through its entries, through the forms `b` of its rows and through the forms `a` of its columns). **`four_family_contraction`**: `Σ_i Σ_j four C p_i q_i r_j s_j = paired C p q · paired C r s + remK C (kernel p q) (kernel r s)` (`remK_outer`: on kernels of rank one the eleven sums are the eleven terms; `remK_add_left`, `remK_add_right`). On the cell: `Cn`, the corners of the plaquettes; `g1`…`g4`, the symmetrised forms of the energy in one to four speeds on the corners, with `−β`, linear in each speed (`ordE_entry_add`, `ordE_entry_smul`); **`latC`**, the coefficient tensors of a configuration, the forms on the unit speeds (`expand1`…`expand4`); **`mixedObs_eq_four`**: the mixed observable is `four` on them, at the differences of the four functions. For a family of pairs `(a_i, b_i)` (the complex profiles `a_i + i b_i`): `mixedCObs`, `mixedC_eq_mean`; **`family_contraction`** (their `familyObservable_contraction`, in real and imaginary parts), at every configuration: `Σ_i Σ_j mixedCObs(a_i, b_i, a_j, b_j) = P_re² + P_im² + remK C T_re T_re + remK C T_im T_im`, with `P_re + i P_im` the paired current of the family and `T_re + i T_im` its kernel; **`family_mean`**: the sum over the pairs of the family of `mixedC` is the mean of that against the Wilson weight. **The eleven bounds, and the lower bound for a family (same day, `RemainderBound.lean`; Tom: "Yes, the bounds").** Their `norm_familyRemainder_le` bounds the mean of each of the eleven sums: a coefficient on a bond is at most `β`, the current of a row of the kernel has second moment at most `β` times the square of the row (the row is a gradient), and the Cauchy–Schwarz inequality for the mean does the rest: `(6β² + 4β√β + β)` times the Hilbert–Schmidt square. On the lattice each of the eleven sums is a form of the energy evaluated on vectors made of the kernel: on the currents of its rows (`Xr`), on the currents of its columns (`Yc`) and on its rows themselves (`r1_form`…`r11_form`); a form is at most `β` times the sum over the plaquettes of the product of the sizes of its speeds there (`bs`, `abs_g2_le`, `abs_g3_le`, `abs_g4_le`, for axes of norm at most one), and a unit speed has size one on its own plaquette and zero elsewhere (`bs_unit`), which is where the coefficients vanish off a plaquette. **`abs_remK_le`**, at every configuration: `|remK C K K| ≤ 24β(Σ_e X_e² + Σ_e Y_e²) + (8β² + 6β) · rowSq K`. **`moment_g1`** (their `row_current_moment`, from `CurrentMoment.current_moment`): the mean of the square of the form on an exact speed is at most `β` times the square of its size. **`remK_mean_le`** (their `norm_familyRemainder_le`): for `β ≥ 0`, `A`, `B` in the Lie algebra with `‖A‖, ‖B‖ ≤ 1` and a kernel with exact rows and columns, `|mean of remK C K K| ≤ (32β² + 6β)(rowSq K + colSq K) · Z`. The rows and columns of the real and imaginary parts of the kernel of a family are exact (`kRe_row`, `kRe_col`, `kIm_row`, `kIm_col`), so **`fourth_family_lower`** (their `fourth_family_lower`): `Σ_i Σ_j mixedC ≥ −(32β² + 6β) · famSize · Z`, and **`family_response_lower`** (their `rotation_family_bound`): in the plane of a triple, `−secondResp(Σ_i cross a_i b_i) ≤ (32β² + 6β) · famSize · Z + ¼β‖[A,B]‖² Σ_{i,j}(‖re_ij‖² + ‖im_ij‖²) · Z`. The constant has no `β√β`: a product is bounded by half the sum of the squares at every configuration, where they use the Cauchy–Schwarz inequality for the mean; the orders in `β` at `0` and at infinity are the same. The size of the kernel is in the sizes of its rows and columns on the plaquettes (`rowSq`, `colSq`; each row at most four times its sum of squares, `rsq_le`). **The trade for the pair terms (same day, `PairTrade.lean`; Tom: "yes the trade").** The pair `(i, j)` of `family_split` is `f = a + ib`, `g = c + id` with `(a, b) = (a_i, b_i)`, `(c, d) = (a_j, b_j)`; its term is the second response of the halved real and imaginary parts of the cross form, `reC = commSp a c − commSp b d`, `imC = commSp a d + commSp b c` (`quarter_pair`). Their trade (`commutatorForm_adjust`) at every corner, for the real and the imaginary part of `½fg`: `reC + exact(½(ac − bd)) = avg(a)·dc − avg(b)·dd`, `imC + exact(½(ad + bc)) = avg(a)·dd + avg(b)·dc` (`reC_adjust`, `imC_adjust`), and with `−½fg` the parts of `−avg(g)·df` (`reC_adjust'`, `imC_adjust'`). **`pair_bound`** (their `commutatorForm_bound`, for a complex pair): for `β ≥ 0`, `C` in the Lie algebra, `a`, `b` zero off the free links (the exact twists are products with `a` or `b`), `|a|, |b| ≤ F`, `|c|, |d| ≤ G`: `−(secondResp reC + secondResp imC) ≤ 2β‖C‖² · min(F² gS c d, G² gS a b) · Z`, with `gS x y = Σ_p (Σ_corners (|dx| + |dy|))²`. **`family_response_min`** (their `rotation_family_bound`, the pair terms traded): in the plane of a triple with `‖A‖, ‖B‖ ≤ 1` and `[A,B]` in the Lie algebra, for `|a_i|, |b_i| ≤ F_i`: `−secondResp(Σ_i cross a_i b_i) ≤ (32β² + 6β) · famSize · Z + Σ_{i,j} 2β‖[A,B]‖² · min(F_i² gS a_j b_j, F_j² gS a_i b_i) · Z`. The factor `2` is because `speedSq` squares a sum over the four corners, so the real and imaginary parts are bounded one at a time; `gS` has `|dx| + |dy|` where theirs has the modulus of the complex gradient. **The gain from a family, and their modes counted in four dimensions (same day, `ModeGain.lean`; Tom: "Yes, the modes").** The part of their `profile_response_bound` that holds for any family: **`gain_of_family`**, if the cross forms of the family add up to `r · P` with `r > 0`, then `−secondResp P ≤ familyCost / r²` (`familyCost` the right side of `family_response_min`). Their family (`ModeCosts`, `LatticeModes`: plane waves of frequency `~2^j/L`, `j < k`, times a smooth profile, weights `W_j`) is not built here, because its scale count gives no gain in four dimensions: the trivial bound on the second response of the sum of its commutator forms is `β L^{d−2}(Σ_j W_j 2^{(d+1)j})²`, the Hilbert–Schmidt term of the cost is at least `β² L^{2d−4} Σ_j W_j² 2^{(d+4)j}` (the diagonal in the scales; each shell is a Gram kernel), so the ratio of cost to trivial bound is at least `β L^{d−2} / Σ_{j<k} 2^{(d−2)j}` for every choice of weights (Cauchy–Schwarz). In `d = 2` that is `β/k`, at their weights `2^{−3j}`, and the count gives their `λ_k ~ k`, `48a⁴k`, `576C²a²k`; in `d = 4` it is at least `3β/4`: no gain for any weights. The modes are slowly varying link functions, a two-sided twist by them is a gauge transformation up to its gradient, and the count is that of a four-dimensional spin model, the 2D capacity already named in `SCOUT_2026-11-18.md` (S6). The count is of orders and is in the docstring of `ModeGain.lean`, not a theorem. **The door of the stiffness line (same day, `StiffnessDoor.lean`; Tom: "Yes, write it", after the review found that no module from `PinnedStiffness` to `ModeGain` reached a door).** The O(3) paper's proposition "Preliminary mixing and rectangular doubling" for the Wilson law: `StiffnessBound g β b` (every pinned cell of every torus, under every twist of field energy at most one, has stiffness at most `b`) holds with `b = 2β` (**`stiffnessBound_two_beta`**, from `pinned_stiffness_le`); **`PinnedMixing X K`** (open): at every coupling, under the stiffness bound with `b`, the doubling defect `log Z(n) − log Z(2n)/16` of every cubic torus of side `n ≥ X(b)` is at most `K e^{−n/X(b)}` (asked only beyond the mixing length: on smaller tori at weak coupling the defect carries the `log β` of the flat directions); **`MixingLength X`** (open): along the family `a · X(2β) ≤ L`. **`ownStart_of_mixing`**: the two give `FamilyOwnStart` (the whole torus as the start cube, rate `1/(2L)`); door **`jointExistenceWithGap_of_pinnedMixing`**. Of the line only `PinnedStiffness` enters the statement; the Ward identities, the commutator bound and the family bound are tools inside the proof of `PinnedMixing` (the stiffness iteration), and a statement that uses them needs the stiffness of a cell of side `m` under twists spread at scale `m`, not defined. `MixingLength` is where asymptotic freedom enters: the paper's own `X(b) = C e^{(4π−η)b}` is too large for it in the exponent, and the paper runs its renormalisation group to one coupling first, which for Yang–Mills is line B. The pair factors `FamilyOwnStart` into a statement at each coupling and one about the family's spacings; it does not reduce its content. **The stiffness iteration, stated (same day, `StiffnessIteration.lean`; Tom: "Yes, state it", after a reading of the O(3) paper's Lemma "Stiffness iteration", `preliminary.tex` l. 185–603).** The paper's stiffness of a pinned square is contact minus the covariance of the current for a constant twist. Here **`cellStiff`** = `β · mean(Bg) − β² · Var(Lg)` under the Wilson weight of a pinned cell (free links: both ends strictly inside the box, `cellLinks`), for the unit constant twist (`unitTwist`: speed `A(i,j)/m²` at the base corner of every plaquette of the box, scale free in four dimensions). **`cellStiff_le`** (their `H_Q ≤ b`): `cellStiff ≤ β‖C‖² speedSq`; **`stiffAt_initial`**: `StiffAt g β m β` at every side (every place, boundary, axis of norm at most one, unit twist; `speedSq_unitTwist_le`). Open, for each gauge group: **`StiffIterationAt g θ κ E`** (their lemma, `κ = 4π` there): from `StiffAt g β R h`, a side `R' ≥ R` with `StiffAt g β R' (θ β)` and `log(R'/R) ≤ κh + E(β)`; **`StiffDecorrelationAt g θ Y K`**: small stiffness on cells of side `m` gives the doubling defect `≤ K e^{−n/(Y m)}` on tori of side `n ≥ Y m`; **`CoupledLengthAt g`**: along the group's families `a · Y(β) 2e^{κβ+E(β)}` bounded. Door **`jointExistenceWithGap_of_iterationByGroup`** (`IterationByGroup`: for every simple group constants with the three; through `coupledMixingAt_of_iteration`, `ownStart_of_coupledByGroup`, `FamilyOwnStart`); the door of `StiffnessDoor` factors through the same statement (`coupledMixingAt_of_pinnedMixing`). The constants are per group because one mixing length for every group forces the exponent to zero (another session's `MixingExponent.slope_le_of_uniform`). `CoupledLengthAt` leaves the rate no slack: their library runs the coupling at one loop, `β = bar + slope_g log(1/a) + o(·)`, `slope_g = 11C_A/(24π²)` (`History.Selected.running`, read in `MixingExponent`); above `κ = 24π²/(11C_A)` the length is unbounded along every family, below it the scale would be shorter than the correlation length (`MixingExponent`, physics, not Lean), so this door can hold only at that rate exactly, where the unpinned `o(·)` decides (corrected the same day: the first version stopped at `κ < 24π²/(11C_A)`). How the iteration would be proved (the reading): condition on the boundaries of the cells, add Gaussian noise so that `H = v − Var J` exactly, bound `Var J` below by integration by parts on the boundaries' rotation coordinates; for a gauge field the directions are link twists (a rotation of sites is a gauge transformation) and the nonabelian signal is the second-order commutator form of two link functions; the gain in the paper is the two-dimensional `Σ|k|^{-2} = (1/2π) log`. Neither open input is proved, here or in their Lean. **The iteration started at the reference scale** (same day, `ReferenceStiffness.lean`; Tom: "Yes, re-base it"). The scale is read in the family's own spacing instead of through `β`, so no rate is asked. **`ownStart_of_familyScale`**: a mixing scale `X` per lattice with `a · X` bounded along the family gives `FamilyOwnStart`. Open, for each gauge group: **`ReferenceCellStiffnessAt g`** (along every family, eventually, cells of side `R₀ ≥ 2` and physical size `a R₀ ≤ L₀` have stiffness at most `h₀`: their running to `bar` at the reference level, `History.reference_coupling`, read on our cells; not in Lean), **`IteratesFrom g h₀ θ M`** (stiffness `h₀` at side `R` gives `θ` at a side in `[R, MR]`, uniformly in `β` and `R`; **`iteratesFrom_of_iteration`**: `StiffIterationAt` with constant `θ`, `E` gives it with `M = e^{κh₀+E}`, at every rate `κ`), and `StiffDecorrelationAt` with constant `θ`, `Y`. Door **`jointExistenceWithGap_of_referenceIteration`** (`ReferenceIterationByGroup`, `ownStart_of_reference`; the scale is `Y R'`, with `a Y R' ≤ Y M L₀`), on line A: it uses neither `ReferenceGap` nor `ReferenceBridge`. What it asks instead: constants uniform in the bare coupling (`β` grows like `slope_g log(1/a)` along a family, so a power of `β` in the scale is unbounded; the paper's decorrelation cells have side `R_*⌈b^{D+C₀}⌉`, `preliminary.tex` l. 706). The open core is unchanged: `IteratesFrom` from `h₀` of the order of `bar` down to a small `θ` is the passage from weak to strong coupling. The fourth order vanishes on commuting twists (`fourth_two_axis`) and in a plane is the second response to the commutator form (`fourth_two_plane_even`), the form `ModeGain` counts, so the gain has to come from the fluctuations transverse to the commuting directions. Not written: a family, or another mechanism, with a gain in four dimensions; the scouting record (S7) points to the O(3) paper's stiffness iteration, with the plaquette twist (whose spreading is scale invariant in four dimensions) in place of the rotation of the sites. Also not written: that a gauge group of the public specification has such a pair of axes, and that `[A,B]` of a triple is in the Lie algebra; the gain; a lower bound; the passage from a small stiffness to decorrelation and the doubling bound. `FamilyBlockStart` is not reduced by it; no door uses it. In their Yang–Mills library `stiffness` is the Gaussian quadratic form of the small-field expansion (`YM/Primitives/SMALL_FIELD_EXTERIOR/Cloud.lean`, `Window.lean`), not the response of a pinned cell, and there is no stiffness iteration. (ii) Their exact renormalisation is joined to the route: **`periodZ_own_eq_level`** (`BlockPeriod.lean`, from their `History.partition_eq`): for a family with their history the partition function at the torus's own period is the integral of their level-`m` density over the level-`m` torus, every `m ≤ N` (at `m = 0`, one site per unit of length). The partition function at twice the time period is not a lattice of the family, so the time defect is not a quantity their renormalisation transports; the quantity it does transport compares two tori of the family.

Checked 2026-11-17: `ChessBound.lean` and `HodgeIndex.lean` compiled alone with `lake env lean -o`, no errors, no
`sorry`; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for `familyChessBound`, `chess_bounded`,
`jointExistenceWithGap_of_blockStart`, `sliceTransferBridge_of_blockStart`,
`jointExistenceWithGap_of_sliceGap_periodDefect`, `hasIndex_iff_gap`, `hodge_reverse_cauchy`, `pair_hodge`,
`familyHodge_iff_sliceGapInput`, `jointExistenceWithGap_of_hodge`, `familyHodge_of_blockStart`. Graph regenerated:
3,743 theorems, 184 statements, 68 doors, one `sorry`; `dag/ROUTES.md` computes `FamilyChessBound` as proved and
`FamilyBlockStart` as a hypothesis with the door `jointExistenceWithGap_of_blockStart`. No `lake build` was run.

Checked 2026-11-17: the three files compiled alone with `lake env lean -o`, no errors, no `sorry`; `#print axioms`
gives `propext`, `Classical.choice`, `Quot.sound` for `thermalPart_sq_le`, `thermal_sq_le`,
`ChessPairs.thermal_le`, `brickChess`, `quarterSlab`, `chessOf_eq_chess`, `quadThermal_of_chessDefect`,
`sliceTransferBridge_of_chessDefect`, `familyChessDefect_of_bound` and the three doors. Graph regenerated: 3,636
theorems, 173 statements, 62 doors, one `sorry`. No `lake build` was run.

## The level route on the level lattices (2026-11-17)

Tom: "go back to your list and get everything sorted". Item B2 of the wiring list. `ReferenceLevel.ClustersOnLevels`
(uniform clustering for insertions on the lattice of a level `j`, every level from some `j₀` on, one constant) is
what the descent gives from the decay statements restricted to the sites it covers (`clustersOnLevels_of_descent`);
its passage to the terminal was recorded as not done. `YMGap/LevelRoute.lean` proves it.

* **On-level sites.** `levelAt C p j z m` iterates their embedding from the level-`j` site `z`;
  `onLevelAt_levelAt` (it is on the level lattice), `place_levelAt` (their `embeds_place`: the physical position
  does not move), `gridPoint_lift_levelAt`.
* **`read_clusters_level_generic`**: at a configuration with no coordinate ties all of whose points lie on the
  lattice of a level `j ≥ j₀`, the approximants are those on-level sites, constant in physical position, and
  `LevelLatticeTransfer.mesh_step_of_approximants` takes the cutoff to infinity, then the volume (`tendsto_volume`).
  The second cluster's origin is the floor point (`near`), which `ClustersOnLevels` allows.
* **`dense_levelGen`**: configurations with no ties on the lattice of some level `j ≥ j₀` are dense (no ties is open,
  `isOpen_generic`, and dense, their `YM.Dash.full`; the lattice points below a configuration converge to it).
  **`read_clusters_level`**: the bound at all separated configurations, by continuity (`smooth_read`).
* **`hierarchy_timeClusters_level`**: time clustering of the mixed continuum state from `ClustersOnLevels`; the
  phases agree by `phasesAgree_of_uniqueHeat` (`hierarchy_phasesAgree` used only the time clustering).
* **Doors**: `jointExistenceWithGap_of_levelClustering` (`ConstructedLevelClustering`), and
  **`jointExistenceWithGap_of_descentOn`** from `ReferenceGapAbove`, `ProjectedInputRefOn`, `ConditionalInputOn`:
  the level route with both decay statements asked only at on-level sites. The "Not done" notes in the docstrings of
  `clustersOnLevels_of_descent` (`ReferenceLevel.lean`) and `LevelLatticeTransfer.lean` are superseded by this file
  (not edited, to avoid recompiling `ReferenceLevel.lean` and the modules on it).

Checked 2026-11-17: `LevelRoute.lean` compiled alone with `lake env lean -o`, no errors, no warnings;
`#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for `read_clusters_level_generic`,
`dense_levelGen`, `read_clusters_level`, `hierarchy_timeClusters_level`, `jointExistenceWithGap_of_levelClustering`,
`jointExistenceWithGap_of_descentOn`. No `lake build` was run.

## The half-step on two clocks: time and blocking (2026-11-17)

Tom: "Yes, draft it"; "try both"; "blocking is on the way to the proof are they the same thing consider complex
time". `YMGap/ClassClock.lean` wires the classes cluster to the route in both readings of the half-step.

* **The core (proved).** `t` half-steps with a holonomy contract a mean-zero observable of the class and its
  holonomy by `ρᵗ`, `ρ = max(4q/(q+1)², (1 − e^{−2β}/linkZ β)²)` (`sqNorm_iterate_le`, from
  `ClassHolonomy.holonomyStep_contracts`, the mean kept by `wmean_holonomyStep`); hence
  `|⟨f, Sᵗ h⟩| ≤ a b e^{−Δ₀ t}` for `‖f‖² ≤ a²`, `‖h‖² ≤ b²`, `h` of mean zero, `Δ₀ = −½ log max(ρ, ½) > 0`
  (`abs_pair_iterate_le`).
* **Reading A, the half-step is the time step.** `ClassTimeModel A`: an encoding of the bounded local observables of
  the level-`0` field with `cov_t(Φ, Ψ) = ⟨EΦ, Sᵗ E₀Ψ⟩` and sizes `θ^{2|X|}`. **`referenceClusters_of_classTime`**
  (`K = 1`), `ClassTimeInput` (families with `Makes` and reference coupling above `6.5·10⁵`),
  **`referenceGapAbove_of_classTime`**, door **`jointExistenceWithGap_of_classTime`** (with `ProjectedInputRef`,
  `ConditionalInput`).
* **Reading B, the half-step is the blocking step.** `ClassBlockModel C`: the projected and the conditional terms of
  the descent at distance `r` bounded by `K |⟨f, S^{J(r)} h⟩|`, with a clock `J(r) ≥ c r − c₀`.
  **`projectedDecay_of_classBlock`**, **`conditionalDecay_of_classBlock`** (rate `Δ₀ c`), `ClassBlockInput`, door
  **`jointExistenceWithGap_of_classBlock`** with no other input (`clustersUniformly_of_descent`).
* **The same thing on two clocks.** In complex time a half-step `α` of norm `q` is `log α = log √q + (angle)`: the
  real part is the logarithm of the scale, the imaginary part a phase (the Ramanujan bound: the eigenvalues are `√q`
  times a phase pair), as in `ComplexTime.lean`, where the gap bound does not depend on `Im τ`. A blocking step moves
  the logarithm of the scale by a fixed amount, so its natural clock is logarithmic in the distance, and on it the
  contraction is `e^{Δ₀} r^{−Δ₀/log b}` (**`power_of_log_clock`**): a scaling dimension, not a mass gap. B reaches
  the terminal only with a clock linear in the distance, i.e. if blocking acts as a step of Euclidean time, which
  is reading A.
* **Why each model may be empty.** Their level-0 lattice is a `ℤ⁴` torus, one class, where the bound is empty
  (`oneClass_ramanujan`): a model needs their theory mapped onto a family of several classes (the fifteen at 167),
  which nothing in the construction gives. The proved contraction is for the kinetic step only (no spatial
  plaquette). The rate within a class is the Doeblin floor, about `1 − 10^{−564000}` at `β > 6.5·10⁵`; the letter
  is the sharp one.

Checked 2026-11-17: `ClassClock.lean` compiled alone with `lake env lean -o`, no errors, no warnings; `#print axioms`
gives `propext`, `Classical.choice`, `Quot.sound` for `sqNorm_iterate_le`, `abs_pair_iterate_le`,
`power_of_log_clock`, `referenceClusters_of_classTime`, `jointExistenceWithGap_of_classTime`,
`projectedDecay_of_classBlock`, `conditionalDecay_of_classBlock`, `jointExistenceWithGap_of_classBlock`. No
`lake build` was run.

## The Leech prime: the three supersingular curves mod 23 (2026-11-17)

Tom: "okay so at d-24 don't we have the monster leech and the invariants and the primes set", "and d8 as well",
"Yes, port 23". `YMGap/Level23.lean` ports the section "p = 23, the Leech prime" of rh-lean
`Vendor/Whole/Nov07/MonsterFlip.lean`, with FLT's `phiTwo`, `phiTwoC2/C1/C0`, `fibrePoly` and the Vieta lemmas of
`Cert41.lean` restated at this pin (FLT is not a dependency here).

* **The invariants.** The supersingular `j`'s mod 23 are `0`, `1728 = 3`, `19`, all in `𝔽₂₃`, so Frobenius fixes
  each (`ssJ23_frobenius`): 23 is a Monster prime and the flip is trivial. **`fibrePoly_phiTwo_ssJ23`**: over `𝔽₂₃`,
  `Φ₂(jᵢ, Y) = ∏ⱼ (Y − jⱼ)^{B₂(23) i j}`. The three classes are curves and the half-steps of norm 2 are their
  2-isogenies; the table is no longer only a table.
* **The family** `level23_two`: `B₂(23) = (0 0 3; 0 1 2; 1 1 1)`, masses `2, 3, 6` (`12/|Aut E|`, total `11`).
  **`brandt23_golden`**: `B₂² + B₂ = 1 + 𝟙 mᵀ`, so off the constants the table is the golden pair `(−1 ± √5)/2`.
* **The sharp rate, proved with no hypothesis.** **`level23_two_contracts`**: one averaged half-step contracts the
  square norm off the constants by `(3 + √5)/18 = (φ/3)² ≈ 0.291` (`rate23_eq`), against Ramanujan's `8/9`; the
  proof is the golden identity, self-adjointness and Cauchy–Schwarz (`golden_bound`). From it the bound of
  Ramanujan and Deligne (`level23_two_ramanujan`), the loss contraction at every half-step (`level23_two_sqLoss`),
  Poincaré and the entropy rate `(5 − √5)/6 ≈ 0.460` (`level23_two_poincare`, `level23_two_dissipation`), and
  with a holonomy the rate `max (8/9) ℓ²` (`level23_two_holonomy`).
* **On the route.** `ClassClock.lean` now takes the family as a parameter of both models (`ClassTimeModel A F`,
  `ClassBlockModel C F`), and `ClassTimeInput`, `ClassBlockInput` ask for some family with the bound and `κ < 1`.
  `ClassTimeInput23`, `ClassBlockInput23` fix it at 23; `classTimeInput_of_level23`, `classBlockInput_of_level23`
  supply the bound; doors **`jointExistenceWithGap_of_classTime23`** (with `ProjectedInputRef`, `ConditionalInput`)
  and **`jointExistenceWithGap_of_classBlock23`**.
* **Not here.** Supersingularity of the three `j`'s in Lean (classical; Sage receipt `scratch_level23/`, where
  `supersingular_j_polynomial(23) = j + 4` and `BrandtModule(23).hecke_matrix(2)` agree with the table up to the
  order of the classes); Deuring's correspondence with the quaternion order; the map from their `ℤ⁴` to the three
  curves, which is what either model needs.

Checked 2026-11-17: `Level23.lean` and the changed `ClassClock.lean` compiled alone with `lake env lean -o`, no
errors, no warnings; `#print axioms` (`scratch_level23/axioms.lean`, output `axioms.out`) gives `propext`,
`Classical.choice`, `Quot.sound` for `fibrePoly_phiTwo_ssJ23`, `level23_two_contracts`, `level23_two_ramanujan`,
`level23_two_sqLoss`, `level23_two_poincare`, `level23_two_dissipation`, `level23_two_holonomy`, `rate23_eq`, the two
doors at 23 and the two doors of `ClassClock`. No `lake build` was run.

## The fifteen supersingular curves mod 167, and the flip as Frobenius (2026-11-17)

Tom: "Yes, port 167", after the three curves at 23. `YMGap/Level167Curves.lean` ports rh-lean
`Vendor/Nov01/Brandt167Isogeny.lean` (its `F167`, `ssJ`, `isoNbr` and the `Φ₂` fibre) onto ym_gap's own
`brandt167`, with the `Φ₂` and Vieta lemmas of `Level23.lean`; the flip and its odd plane are `Flip167.lean`'s.

* **The field and the invariants.** `F167 = 𝔽₁₆₇[i]`, `i² = −1` (Mathlib's `QuadraticAlgebra`; a field as `−1` is
  not a square mod 167, `factNotSquare` by the kernel). `ssJ167`: the fifteen supersingular `j`'s mod 167, in the
  row order of `brandt167`: `1728` (`ssJ167_zero`), `0` (`ssJ167_eleven`), nine more in `𝔽₁₆₇`, and the two
  conjugate pairs `88 ± 22i`, `79 ± 27i`; `ssJ167_injective`.
* **The table is the 2-isogeny correspondence.** `brandt167_eq_card_isoNbr`: row `i` of `brandt167` counts the
  three `Φ₂`-neighbours of `jᵢ`. **`fibrePoly_phiTwo_ssJ167`**: over `𝔽₁₆₇[i]`,
  `Φ₂(jᵢ, Y) = ∏ⱼ (Y − jⱼ)^{B₂(167) i j}` (Vieta for all fifteen fibres, by the kernel). The fifteen classes of
  `level167_two` are the supersingular curves and its half-steps are their 2-isogenies.
* **The flip is Frobenius.** **`flip167_is_frobenius`**: `j_{flip167 i} = jᵢ^{167}` for all fifteen, by the kernel;
  `flip167_fixed_iff`: the flip fixes a class exactly when its `j` is in `𝔽₁₆₇` (the eleven of
  `Flip167.flip167_fixed`). `Flip167.lean` read the flip off Sage's `B(167)`; now it is also the Frobenius of the
  curves. 167 is not a Monster prime (four `j`'s are not in `𝔽₁₆₇`), so unlike 23 the flip is not trivial.
* **So the golden plane is the Frobenius-odd plane.** The observables odd under Frobenius are the plane of
  `Flip167.lean`, where `B₂² + B₂ = 1` (`golden_two`) and one half-step contracts by `(φ/3)² = (3 + √5)/18`
  (`odd_two_contracts`), the rate of all of the part off the constants at 23. **`level167_two_flipOdd_iterate`**:
  `k` half-steps contract it by `((φ/3)²)^k`. On the flip-even part off the constants the largest eigenvalue of
  `B₂` is `2.63933` (Sage, `scratch_level167/level167.out`): rate `≈ 0.774` there, against the bound's `8/9`.
* **On the route.** `ClassTimeInput167`, `ClassBlockInput167`: the two clock models of `ClassClock.lean` on the
  fifteen curves. `classTimeInput_of_level167`, `classBlockInput_of_level167` supply the bound
  (`level167_two_ramanujan`) and `κ < 1` (`level167_two_kappa_lt`); doors
  **`jointExistenceWithGap_of_classTime167`** (with `ProjectedInputRef`, `ConditionalInput`) and
  **`jointExistenceWithGap_of_classBlock167`**.
* **Not here.** Supersingularity of the fifteen `j`'s and Deuring's correspondence in Lean (Sage receipt
  `scratch_level167/level167.sage`: the fifteen are the roots of `supersingular_j_polynomial(167)` with `0` and
  `1728`, `Φ₂` gives the table, Frobenius gives the flip, and `B₂` has `x² + x − 1` on the odd plane); that the
  flip is the operator `B(167)`; the norm 3 as the `Φ₃`-correspondence; rh-lean's Vélu count
  (`veluQuotient2_j_count`, on FLT); the map from their `ℤ⁴` to the fifteen curves, which either model needs.

Checked 2026-11-17: `Level167Curves.lean` (204 lines, 14 theorems, no `sorry`) compiled alone with
`lake env lean -o`, no errors, no warnings, 9 seconds, 1.6 GB at peak; `#print axioms`
(`scratch_level167/axioms.lean`, output `axioms.out`) gives `propext`, `Classical.choice`, `Quot.sound` for
`ssJ167_injective`, `brandt167_eq_card_isoNbr`, `fibrePoly_phiTwo_ssJ167`, `flip167_is_frobenius`,
`flip167_fixed_iff`, `level167_two_flipOdd_iterate`, `level167_two_kappa_lt` and the two doors at 167. No
`lake build` was run.

## The primes as a model: characters, levels, balance and mass, the graviton's sector, spin 2 (2026-11-17)

Tom, in order: "okay chase this lfmbd is a game changer for what is going on it has dicherlt and L can we model ?";
"Yes, Lean it"; "Yes, level 167"; "its the artetact, also see how it changes level to level and then 13"; "what does
this tell us.. is this jsut the inverse of the higggs field"; "the torus creates the higgs field around it"; "yeah and
the thesis foudn the graviton"; "yeah no when you break symetry you break color balance and you get mass.. that's it";
"write this down in detail please"; "but lets say this is corect what spin 2".

This section is the account of that thread in full: the model, the data, each test with its numbers, the Lean that
came out of it, the reading in Tom's terms, and what is and is not claimed. The page is `dag/viewer/lfun.html`; the
plan's record is in `PLAN.md`, "The mechanism the connections give" (the blocks on LMFDB's Dirichlet `L`-functions,
"One degree up, level by level", "Balance and mass", "The graviton's sector") and the row "a zero and its mirror" of
"The connections that are theorems".

### 1. The model

The exact small-torus laboratory of this folder (`scratch_small_torus/`, `dag/viewer/lab.html`) has four things: a
time step; sectors labelled by characters (the electric flux round the cycles of the torus); a vacuum, in the trivial
sector only; and a spectrum in every sector. The primes have the same four.

| | the torus lab | the primes mod `q` |
|---|---|---|
| time | the number of steps `N` | `t = log x`; the prime `p` is a step of length `log p`, its `k`-th winding `p^k` is at `k log p` |
| sectors | a character of the cycle group | a Dirichlet character `χ` mod `q` |
| Gauss's law | the projection onto a sector is the average over the group | the primes in the class `a` are the average over the characters: `ψ(x; q, a) = (1/φ(q)) Σ_χ χ̄(a) ψ(x, χ)` |
| trace | `Z(N) = Σ λᵢ^N` | `ψ(x, χ) = Σ_{n ≤ x} Λ(n) χ(n)`: the prime power `p^k` counts with `χ(p^k) log p` |
| vacuum | the largest eigenvalue | the pole of `ζ` at `s = 1`: the term `x` |
| other states | `λᵢ < λ₁` | the zeros `ρ = β + iγ`: each grows like `x^β` and turns at the rate `γ` |
| gap | `log(λ₁/λ₂)` | `1 − sup β`: one half if every zero is on the line `β = ½` |

The identity behind the right-hand column is the explicit formula (Davenport, *Multiplicative Number Theory*,
ch. 17 and 19). For a primitive character `χ` mod `q > 1`, with `𝔞 = 0` for even `χ` and `𝔞 = 1` for odd,

    ψ(x, χ) = − Σ_ρ x^ρ/ρ − (1 − 𝔞) log x − b(χ) + Σ_{m ≥ 1} x^(𝔞 − 2m)/(2m − 𝔞),

and for `ζ`, `ψ(x) = x − Σ_ρ x^ρ/ρ − log 2π − ½ log(1 − x⁻²)`. The sum over zeros is symmetric in the height. The
zeros of `L(s, χ)` below the real axis are the mirror images of the zeros of `L(s, χ̄)` above it, so a complex
character needs the list of its conjugate as well. The letters of `YMGap/HolonomyTrace.lean` (`Letters.z`, finitely
many there) are here the primes with weights `p^(−s)`: `ζ(s) = exp Σ_k z_k/k` with the letter function
`z_k = Σ_p p^(−ks)`, and `ψ` is its logarithmic derivative read in the time `t`.

### 2. The data

From LMFDB through the connector (read-only SQL; "trusted, not re-derived"), saved with the queries:

* `scratch_lmfdb/dirichlet_zeros.json`: `ζ` and the twelve primitive characters of conductor 3, 4, 5, 7, 8: the
  375 zeros below height 62 (LMFDB lists them to height about 200; 30 for `ζ`), and the values
  of each character from LMFDB's `a_n`, `n < 8`. Six controls on the copy: first zero against LMFDB's `z1`; zeros
  increasing; the count against `(T/2π) log(qT/2πe)`; the values multiplicative; conjugates; parity against the label.
  How to query it: filter in `lfunc_search` (degree, conductor), then fetch `positive_zeros` and `a2…a10` from
  `lfunc_lfunctions` by label; filtering `lfunc_lfunctions` by degree times out, and
  `lfunc_search.dirichlet_coefficients` is not the character.
* `scratch_lmfdb/newform_zeros.json`: the seventeen `L`-functions of degree 2 at the levels 11 (one), 23 (two) and
  167 (fourteen), labels `2-<N>-1.1-c1-0-k`: the ten zeros LMFDB lists of each (nine where there is also a zero at
  the centre), the order of vanishing, the sign, `a₂`. LMFDB has no row at level 13.
* `scratch_lmfdb/hecke_11_23.json`, `hecke_167.json` (the second is the other run's): the characteristic polynomials
  of `T_p` at the 25 primes below 100.

Computed here, not LMFDB's: the constants `b(χ)` and `L(1, χ)` (standard-library Python, from the character values);
at the levels 11, 23, 167 the eigenvalues `a_p` at the primes up to 20000 (Sage's modular symbols) and the
zeros up to height 32 (PARI's `lfunzeros` on the coefficients `a_n`, `n ≤ 6000`).

### 3. Zeros to primes

`scratch_lmfdb/dirichlet_model.py`, part 2. Both sides are smoothed by a Gaussian of width `δ` in `t = log x`. On the
zero side each term `e^(ρt)` becomes `e^(ρt + ρ²δ²/2)`, so the zero at height `γ` is weighted by `exp(−γ²δ²/2)`; at
`δ = 0.06` the last zero kept (height 62) has weight `9.9·10⁻⁴`, which is why a list cut at 62 is enough. On the
prime side the count is `Σ Λ(n) χ(n) Φ((t − log n)/δ)` with `Φ` the normal distribution function, from a sieve.

The constant is not fitted. For a primitive character of either parity the functional equation gives
`b(χ) = −log(q/2π) + γ_E − (L'/L)(1, χ̄)`, and `L(s, χ) = q^(−s) Σ_a χ(a) ζ(s, a/q)` gives
`L(1, χ) = −(1/q) Σ χ(a) ψ(a/q)` and `L'(1, χ) = −log q · L(1, χ) − (1/q) Σ χ(a) γ₁(a/q)`, with `ψ` the digamma
function and `γ₁(a)` the first generalised Stieltjes constant (Euler–Maclaurin). Controls: `γ₁(1)` is the Stieltjes
constant; `L(1, χ)` against the class number formula for the six real characters (`π/(3√3)`, `π/4`, `2 log φ/√5`,
`π/√7`, `π/(2√2)`, `log(1 + √2)/√2`); `(L'/L)(1, χ₄) = γ + 2 log 2 + 3 log π − 4 log Γ(¼)`; and for the eight odd
characters `b(χ) = (L'/L)(0, χ)` against Lerch's closed form with `log Γ`. One of those values is a theorem of this
folder: `L(1, χ₅) = 2 log φ/√5` is amplitude times gap of the golden tree kernel
(`GoldenTree.golden_residue_eq_LFunction`).

Result, for `x` from 3 to 2981 (`t` from 1.1 to 8, step 0.02), `δ = 0.06`: the rms of (sieve − zero side)/`√x` is
between 1.3e-05 and 3.0e-05 for the thirteen, where what is left of the sieve side after the vacuum is taken
out has rms 0.27 to 0.58 in the same units.

| `χ` | LMFDB label | parity | zeros below 62 | `L(1, χ)` | `b(χ)` | zeros → primes: rms difference/`√x` | primes → zeros: zeros below 44 found | largest \|peak − zero\| | mismatch at `ε = 0.01` over that at 0 |
|---|---|---|---|---|---|---|---|---|---|
| `1.1` | `1-1-1.1-r0-0-0` | even | 14 | pole | 1.837877 | 1.26e-05 | 8 of 8 | 0.0028 | 9.5 |
| `3.2` | `1-3-3.2-r1-0-0` | odd | 23 | 0.604600 | 0.948199 | 2.96e-05 | 14 of 14 | 0.0068 | 10.8 |
| `4.3` | `1-2e2-4.3-r1-0-0` | odd | 26 | 0.785398 | 0.783189 | 2.89e-05 | 16 of 16 | 0.0066 | 14.7 |
| `5.2` | `1-5-5.2-r1-0-0` | odd | 29 | 0.864806 + 0.204153i | 0.647790 − 0.088336i | 2.17e-05 | 18 of 18 | 0.0166 | 22.9 |
| `5.3` | `1-5-5.3-r1-0-0` | odd | 29 | 0.864806 − 0.204153i | 0.647790 + 0.088336i | 2.17e-05 | 18 of 18 | 0.0101 | 22.9 |
| `5.4` | `1-5-5.4-r0-0-0` | even | 28 | 0.430409 | -0.022025 | 2.97e-05 | 17 of 17 | 0.0092 | 13.2 |
| `7.2` | `1-7-7.2-r0-0-0` | even | 31 | 0.537747 − 0.105298i | -0.220788 + 0.072253i | 2.50e-05 | 20 of 20 | 0.0182 | 22.2 |
| `7.3` | `1-7-7.3-r1-0-0` | odd | 32 | 0.804206 + 0.398667i | 0.411782 − 0.244435i | 2.46e-05 | 20 of 20 | 0.0068 | 32.1 |
| `7.4` | `1-7-7.4-r0-0-0` | even | 32 | 0.537747 + 0.105298i | -0.220788 − 0.072253i | 2.50e-05 | 20 of 20 | 0.0140 | 22.2 |
| `7.5` | `1-7-7.5-r1-0-0` | odd | 32 | 0.804206 − 0.398667i | 0.411782 + 0.244435i | 2.46e-05 | 20 of 20 | 0.0170 | 32.1 |
| `7.6` | `1-7-7.6-r1-0-0` | odd | 32 | 1.187410 | 0.453547 | 2.72e-05 | 21 of 21 | 0.0121 | 22.9 |
| `8.3` | `1-2e3-8.3-r1-0-0` | odd | 34 | 1.110721 | 0.356363 | 1.85e-05 | 22 of 22 | 0.0118 | 34.3 |
| `8.5` | `1-2e3-8.5-r0-0-0` | even | 33 | 0.623225 | -0.296464 | 2.25e-05 | 21 of 21 | 0.0144 | 25.1 |

### 4. Primes to zeros

`dirichlet_model.py`, part 3. From the sieve alone,
`S(u) = Σ_{n ≤ X} Λ(n) χ(n) n^(−½ − iu) (1 − log n/log X)`. Weil's explicit formula with this window gives

    −Re S(u) = Σ_γ K_T(u − γ) − ½ log(q/π) − ½ Re ψ(¼ + 𝔞/2 + iu/2) − [for ζ: the pole at 1 and its mirror at 0],

with `T = log X` and `K_T(w) = (1 − cos wT)/(w²T)` the Fejér kernel: nonnegative, of height `T/2` at `w = 0`, of
width `2π/T`. So the prime sum has a peak of height `(log X)/2` at every zero and a smooth term from the Γ-factor.
For `ζ` the two extra terms are the poles of the completed zeta function at `s = 1` and at `s = 0`: the growing one
is the vacuum, of size about `4√X/log X` at `u = 0` against `(log X)/2` for a zero.

Result at `X = 20000` (`T = 9.903`, resolution `0.634`), `u` from 0.5 to 45: the rms of (sieve − formula) is
0.0043 to 0.0057 on a signal of rms 1.5 to 2.1; each of the 235 zeros below height 44
has a peak within 0.018 of it. The zeros are not used to draw the sieve's curve.

### 5. The zeros moved off the line

`dirichlet_model.py`, part 4: a model, not data. Each listed zero `½ + iγ` is replaced by the mirror pair
`(½ + ε) + iγ` and `(½ − ε) + iγ`, each with weight one half, which keeps the count and the symmetry of the
functional equation; `ε = 0` is LMFDB's list. The mismatch with the sieve is smallest at `ε = 0` for all thirteen and
grows as `ε²` (the pair contributes `cosh(εt) − 1`): for `χ = 4.3` it is 2.89e-05 at 0, 4.25e-04 at 0.01,
3.83e-03 at 0.03, 1.97e-01 at 0.2; at `ε = 0.01` it is 9.5 to 34.3 times its value at 0.
What this shows: the primes below 3000, at the resolution of the smoothing, place these zeros on the line. It is not
a test above height 62 or at a finer resolution, and no test of this kind is a proof.

### 6. The pair, in Lean: `YMGap/ZeroPair.lean`

The functional equation pairs a zero `β + iγ` with its mirror `1 − β + iγ`; in the sum over zeros the two grow like
`x^β` and `x^(1−β)`, two eigenvalues to the power `t = log x` with product `x`. `YMGap/SurfaceGravity.lean` has the
velocity of a pair of eigenvalues, `velocity x y = (x − y)/(x + y)`. `ZeroPair.lean` (34 theorems, no `sorry`)
states the model's pair on it, as real numbers.

**The pair.** For `x > 0`:

* `velocity_mirror`: `velocity (x^β) (x^(1−β)) = tanh((β − ½) log x)`. It is `SurfaceGravity.velocity_param` at
  `g = √x`, `τ = (β − ½) log x`. `mirror_mul`: the product is `x`.
* `velocity_mirror_eq_zero_iff`: for `x ≠ 1` it is zero exactly at `β = ½`: on the line the pair is the extremal hole
  (`SurfaceGravity.velocity_eq_zero_iff`). `velocity_mirror_pos_iff`: for `x > 1`, positive exactly for `β > ½`.
* `velocity_pole`: the pole pair `x`, `1` has `tanh(½ log x)`. `velocity_pole_eq_fold`, `tanh_half_log_eq_fold`: at
  `x = q` it is the velocity of the fold rung at `q` (horizons `q/2` and `½`, `SurfaceGravity.fold_velocity_q`),
  `(q − 1)/(q + 1)`: the vacuum of the walk at `q` is the pole pair at the time `log q`. At `q = 167` it is `166/168`.
  `velocity_pole_pow`: at `x^k` the rapidity is `k` times that at `x` (the prime power `p^k` is at `k log p`).
* `velocity_vacuum_state`: the vacuum against a state, `velocity x (x^β) = tanh((1 − β) log x / 2)`: in the time `t`
  the mass of a state at `β` is `1 − β`, one half on the line.
* `abs_velocity_mirror_lt_pole`: for `x > 1`, `|velocity (x^β) (x^(1−β))| < velocity x 1` exactly when `0 < β < 1`.
  Inside the strip, and only there, a mirror pair is slower than the pole pair. The proof is algebra: with `X = x^β`,
  `Y = x^(1−β)`, `XY = x`, the inequality `(X − Y)/(X + Y) < (XY − 1)/(XY + 1)` is `1 < Y`.

**The pair of an eigenvalue.** `pairSum q β = q^β + q^(1−β)` is the eigenvalue `λ` of a half-step of norm `q` whose
local factor `1 − λ q^(−s) + q^(1−2s)` is `(1 − q^(β−s))(1 − q^(1−β−s))`, with zeros at `Re s = β` and `1 − β`.

* `pairSum_one`: at `β = 1` it is `q + 1`, the vacuum. `pairSum_half`: on the line it is `2√q`.
* `pairSum_sq`: `(q^β + q^(1−β))² = 4q + (q^β − q^(1−β))²`. **`pairSum_sq_le_iff`**: for `q ≠ 1`,
  `(q^β + q^(1−β))² ≤ 4q` exactly when `β = ½`. A real pair meets the bound of Ramanujan only on the line.
* `velocitySq_pairSum`: the squared velocity of the Hecke pencil at a real pair is `tanh²((β − ½) log q)`.
  `velocitySq_vacuum_eq_pole`: at the vacuum it is the square of the pole pair's velocity.
* `exists_pairSum`: every `λ ≥ 2√q` is the sum of a real pair. The exponent is explicit:
  `β = log r / log q` with `r = (λ + √(λ² − 4q))/2`.

**A family on the line.** For a family of lattice classes with half-steps of norm `q` (`HalfStepFamily`), `OnLine`:
an observable off the constants whose half-step sum has the square norm of a real pair,
`Σ mᵢ (Σⱼ countᵢⱼ uⱼ)² = (q^β + q^(1−β))² Σ mᵢ uᵢ²`, is zero or has `β = ½`.

* **`HalfStepFamily.ramanujan_iff_onLine`**: for `q > 1` the bound of Ramanujan is the statement that the family is
  on the line. From the bound: the ratio of the two square norms is at most `4q`, so `pairSum_sq_le_iff` gives
  `β = ½`. To the bound: if it failed for an observable the ratio would exceed `4q`, `exists_pairSum` would give a
  real pair with that sum, and `OnLine` would put it on the line, where the sum is `2√q`. No spectral theorem is
  used; the statement is on the square norm of each observable.
* `HalfStepFamily.vacuum_pair`: the constants are the pair at `β = 1` (Ward). `HalfStepFamily.eigen_half`: on the
  line, an eigen-observable off the constants whose eigenvalue is a real pair has `β = ½`.
  `HalfStepFamily.eigen_velocitySq_nonpos`: with the bound, every eigen-observable off the constants has squared
  velocity at most zero (`SurfaceGravity.velocitySq_nonpos_iff_ramanujan`): a rotation. An eigenvalue strictly
  inside the bound has a complex pair, and for it this is the whole statement.
* At level 167, no hypothesis: `level167_two_onLine`, `level167_three_onLine`, `level167_onLine_5_to_43`,
  `level167_onLine_47_to_97` (from the certificates of `LatticeClasses.lean`, `Ramanujan167a/b.lean`).

**To the terminal.** `ClassTimeInputOnLine`, `ClassBlockInputOnLine`: the inputs of the class doors of
`ClassClock.lean` with the bound and `κ < 1` replaced by `q > 1` and `OnLine` (`kappa_lt_one_of_one_lt`). Doors:
**`jointExistenceWithGap_of_classTime_onLine`** (with `ProjectedInputRef`, `ConditionalInput`),
**`jointExistenceWithGap_of_classBlock_onLine`**. They are the class doors with their hypothesis written in the
model's variable. The class model of the Wilson theory that they ask for is open, as before.

**Not in that file.** No `L`-function and no zero of one; the pairs are the real numbers `x^β`, `x^(1−β)`. That the
zeros of a Dirichlet `L`-function are on the line is not stated or used. Not a proof of `WordLossContraction`.

### 7. One degree up, level by level

`scratch_lmfdb/newform_levels.sage`, `newform_levels_model.py`. The `L`-functions of the newforms of weight 2 and
prime level `N` are the eigen-observables off the constants of the walk on the lattice classes of level `N`
(`LatticeClasses.lean`, `Level23.lean`, `Level167Curves.lean`), and the sign of each is its eigenvalue `a_N`, the
flip of the classes. Each prime carries a pair: `a_p = 2√p cos θ_p`; in the normalisation with the line at
`Re s = ½` the local factor is `(1 − e^(iθ) p^(−s))(1 − e^(−iθ) p^(−s))`, the prime power `p^k` counts with
`2 cos(kθ_p) log p`, and the bound of Ramanujan is that the angle is real. At the level itself the local factor has
one root, `sign/√N`. Weil's formula has the Γ-term `½ log N − log 2π + Re ψ(1 + iu)`.

Controls on the Sage run: the characteristic polynomial of `a_p` on each orbit against LMFDB's at the 25 primes
below 100, exactly (100 of 100); the 168 zeros LMFDB lists
against PARI's, largest difference 5e-11; the functional equation of each of the seventeen to
67 bits or better; classes (Sage's `BrandtModule(N).dimension()`) = `L`-functions + 1 at every level.

| level | classes | `L`-functions | signs | lowest zero | zeros below 32, each (centre included) | `(T/π) log(√N·T/2πe)` | local pairs, all inside the bound | nearest to the bound | prime sum: rms difference |
|---|---|---|---|---|---|---|---|---|---|
| 11 | 2 | 1 | +1 (1) | 6.3626 | 19 | 18.6 | 2261 | 0.994020 | 0.0190 |
| 13 | 1 | 0 | | | | 19.5 | | | |
| 23 | 3 | 2 | +1 (2) | 3.6752 | 23 | 22.4 | 4522 | 0.997475 | 0.0194 |
| 167 | 15 | 14 | −1 (2), +1 (12) | 0.7757 | 32 to 33 | 32.5 | 31654 | 0.998429 | 0.0208 to 0.0214 |

* **What changes from level to level.** Classes = `L`-functions + 1: the constants, and the eigen-observables off
  them. The zeros get denser, as the formula says, and the lowest one comes down: 6.363 at 11,
  3.675 at 23, 0.776 at 167, where the two of sign −1 also have a zero at the
  centre. At 13 there is one class: no observable off the constants, no eigenvalue, no zero, no `L`-function. The
  walk is the vacuum alone, `p + 1` at every prime.
* **What does not change.** The bound. All 38437 values of `a_p/(2√p)` (seventeen `L`-functions,
  the good primes up to 20000) are inside it; the nearest is 0.998429 of it, at
  `p = 1373` (`2-167-1.1-c1-0-2`). The vacuum's `(p + 1)/(2√p)` is outside it at
  every prime: 1.06 at 2, 4.98 at 97, 70.7 at 19997. The second and fourth moments of `a_p/√p` are
  0.958 to 1.009 and 1.914 to
  2.048 (the law of Sato and Tate has 1 and 2).
* **The prime sum.** At `X = 20000`, compared for `u ≤ 26`: rms difference 0.019 to
  0.021 on a signal of 1.6 to
  2.1, for each of the seventeen.
* **The artefact.** 361 of the 371 zeros below height 25 have a peak
  within half the resolution. Each of the other 10, all at level 167,
  has another zero within 0.547, closer than the resolution
  0.634: two zeros under one peak. It is the resolution, not a missing zero; the curve
  itself agrees to one percent.
* **In Lean.** The bound is a theorem at 11 for the norms 2 and 3 (`level11_two_ramanujan`,
  `level11_three_ramanujan`), at 23 for the norm 2 (`Level23.level23_two_ramanujan`), at 167 for the primes below
  100; with one class it is empty (`oneClass_ramanujan`). The eigenvalues above 100, the zeros, and that the level
  13 has one class are computed, not Lean statements.

The same `L`-functions at 167, built from the walk's own tables at the primes up to 131, are the other run of
`scratch_lmfdb/` (`model.sage`, `model_receipt.txt`; section "The class walk at 167 as a model of the Hecke
L-functions" above).

### 8. Balance and mass

Tom: "when you break symetry you break color balance and you get mass.. that's it". On the walk of the classes this
is one inequality, and it is in the Lean.

* **Balance.** An observable of the classes is balanced when its value on each class is the mean over the `q + 1`
  half-step neighbours of the class. The loss is the imbalance:
  `(q + 1) · loss u = Σ mᵢ uᵢ ((q + 1) uᵢ − Σⱼ countᵢⱼ uⱼ)` (`HalfStepFamily.loss_mul`). At the norm 2 a class has
  three half-steps, the thesis's `n_c = 3`: the balance is over three.
* **The symmetric observable is the balanced one.** The constants are balanced (Ward: every lattice has `q + 1`
  half-step sublattices; `HalfStepFamily.vacuum_pair`), and nothing else is (`Walk.var_eq_zero_of_loss_eq_zero`).
* **Breaking it costs.** For an observable off the constants, `(√q − 1)²/(q + 1) · var u ≤ loss u`
  (`HalfStepFamily.phase_stiffness`, with the bound of Ramanujan; `level167_two_phase_stiffness`,
  `level167_three_phase_stiffness` with no hypothesis), and one averaged half-step contracts its square norm by
  `4q/(q + 1)²` (`HalfStepFamily.contracts`). For an eigen-observable the cost is `(q + 1) − a_q ≥ (√q − 1)²`.

Level to level, the number of ways to break the balance is the number of `L`-functions: none at 13, one at 11, two at
23, fourteen at 167. What each pays (page, "Balance and mass"): at the norm 2 the floor is `(√2 − 1)² = 0.1716`, and
the least paid is 5.0000 at level 11, 2.3820 at 23 and 0.3607 at 167 (the adjacency gap of
`B₂(167)`, as in `model_receipt.txt`). Over the norms below 100 the nearest to the floor is 1.054 of it at 11
(`q = 89`), 1.025 at 23 (`q = 97`), 1.013 at 167 (`q = 97`). More ways to break the
balance come closer to the floor; none reaches it.

### 9. The Higgs reading, and what was withdrawn

Tom: "the torus creates the higgs field around it". The field is the holonomy round a cycle of the torus: the order
parameter of the centre symmetry. Its characters are the flux sectors of the lab and, in the arithmetic model, the
Dirichlet characters. The thesis has it as the condensate (Ch 10 §10.2.1: the Laplacian `L = 3I − B₂(167)`, its
kernel the all-ones mode, "Matter excitations live above the gap"; Ch 5 §5.5.5: the holonomy model; Ch 4: the Higgs
as the radial mode of the closure Landau functional, the photon the flat direction round the brim; all tagged
identification there). `YMGap/PolyakovClasses.lean` states the coupling of the phases of the holonomies on the
classes and proves that its excess over the common phase is the walk's loss up to a quartic remainder
(`Walk.phaseExcess_le_loss`, `loss_le_phaseExcess_add`), so the stiffness of the phases is the inequality of
section 8.

**Withdrawn.** An earlier answer in this thread read the result as two sides of one operator exchanged by an
inversion ("the inverse of the Higgs field": the vacuum on the radial axis of the circle `|α| = √q`, the other modes
on the circle), and flagged a tension about which side holds the vacuum. Tom: "yeah no when you break symetry you
break color balance and you get mass.. that's it". The two-sided table is not kept. Both of its columns are the one
inequality above: read with the holonomy as the field it is the stiffness of the phases, read with the half-step as
the time step it is the gap.

### 10. The graviton's sector

The thesis, in its words with the LaTeX rendered (both passages tagged identification or proposed there):

* Ch 11 §11.6.3: "the graviton is not a fundamental quantum but the lattice elasticity itself".
* Ch 11 §11.6.8f: the characteristic polynomial of `B₂(167)` factors as `(T − 3)(T² + T − 1) Q_b(T)`;
  "Eisenstein (λ = 3, photon) + orbit-a ({1/φ, −φ})" is "1 + 2 = 3 **propagating** — the graviton's escape sector",
  and "orbit-b (Q_b, 12 wild eigenvalues)" is "12 **trapped** matter".

On LMFDB's data:

* Orbit a is the two `L`-functions `2-167-1.1-c1-0-10` (`a₂ = -1.618034`) and `2-167-1.1-c1-0-13`
  (`a₂ = 0.618034`), the two real places of the newform `167.2.a.a` over `ℚ(√5)`. Of the seventeen
  `L`-functions at the levels 11, 23, 167 they are the only two of sign −1 and the only two with a zero at the centre
  (order of vanishing 1 each). Their next zeros are at 2.6875 and 3.2904.
* Orbit b is the other twelve at 167: sign +1, no zero at the centre, lowest zeros from
  0.7757 to 2.9278.

So the thesis's propagating sector is, in the model, the pole pair together with the two `L`-functions that have a
zero at height 0: on the line, and turning at the rate 0. Its trapped sector is the twelve whose zeros are all at
positive height.

In Lean, on the tables: the flip exchanges two pairs of classes and fixes the other eleven (`Flip167.flip167_pairs`,
`flip167_fixed`); it is Frobenius `j ↦ j^167` and fixes a class exactly when its curve is defined over `𝔽₁₆₇`
(`Level167.flip167_is_frobenius`, `flip167_fixed_iff`); the observables odd under it are a plane kept by the
half-steps (`Flip167.flipOdd_fixed`, `flipOdd_step_two`), and on it `B₂² + B₂ = 1` (`Flip167.golden_two`). In the
words of section 8: the plane breaks the balance only between the two pairs of conjugate curves.

Level to level: at 23 Frobenius fixes every class (`Level23.ssJ23_frobenius`), at 11 and 13 every sign LMFDB lists is
+1 (13 has none), and no `L`-function vanishes at the centre. At 23 the golden pair is the whole part off the
constants (`a₂ = −φ, 1/φ`, lowest zeros 3.6752 and
4.8765); at 167 it is the flip-odd plane, and its zero is at the centre. 23 is a Monster prime and
167 is not (`Level23.lean`, header); 11 and 13 are on Ogg's list too, which is not a statement of this folder.

Where each part comes from: that the odd plane is the newform `167.2.a.a`, that the flip's sign is the sign of the
functional equation, and the zero at the centre are LMFDB's and the runs' (`Flip167.lean`, "What is not here"). No
graviton is defined in the Lean.

### 11. Spin 2

Tom: "but lets say this is corect what spin 2".

**What the thesis has.** Gravity is gauge squared, twice (Ch 11 §11.6.8f): in the coupling as the doubling of the
golden depth (`107 → 214`), and in the vertices as the kinematic square of the gauge vertex (the double copy). And
"the square is a norm, and the object is single": the golden sector is one object, one eigenspace with
`T² + T − 1`, one newform over `ℚ(√5)`, one abelian surface `A_f` with `A_f(ℚ) = ℤ[φ]P`, and "two" is the degree of
the field. The thesis also says what it does not have: "the graviton's tensor representation is not obtained by
assigning a remaining integer 2 to a grade-one or pseudoscalar subspace" (Ch 11 §11.6.3c), and the Lorentz-covariant
amplitude is its open problem.

**What the model gives, if the identification is right.** In the model the spin-2 object is the square of the pair.

* Each prime's pair is a rotation by `θ_p`: `(e^(iθ), e^(−iθ))`. It turns once each way. The eigen-observables are
  forms of weight 2, the 1-forms of the curve, of Hodge type `(1,0)` and `(0,1)`.
* The square of the pair is `(e^(2iθ), 1, 1, e^(−2iθ))`: two that turn twice and two that do not turn. In Hodge
  type, `(2,0)`, `(1,1)`, `(1,1)`, `(0,2)`; in weight, `2 + 2 = 4`, a quadratic differential, which is the object
  that deforms a metric. That is the count of the double copy, `(±1) + (±1) = ±2, 0, 0`: the graviton and two
  scalars.
* In the walk, the square of the step is the half-step of norm `p²`: the classical relation `a_(p²) = a_p² − p`
  is `e^(2iθ) + 1 + e^(−2iθ)` in the units of `p`. For the vacuum's pair, which is a boost and not a rotation, the
  same doubling is in the Lean: two steps have rapidity `2τ` (`SurfaceGravity.velocity_sq`), and it is the doubling
  of the trace route (`double_ratio_velocity`, `defect_double`). For a rotation the Lean has no doubling statement.
* On the golden plane the square is the norm from `ℚ(√5)` to `ℚ`, the thesis's "one object". The `L`-function of
  that one object, the abelian surface `A_f`, is the product of the two golden `L`-functions (classical). By LMFDB
  each of the two has a simple zero at the centre, so the product vanishes there to order `2 = 1 + 1`, the rank of
  the thesis's `A_f(ℚ) = ℤ[φ]P`. This 2 is the degree of the field, as the thesis says. It is not the helicity; the
  helicity 2 is the doubled angle of the bullet above.

**Built and tested** (`scratch_lmfdb/golden_square.sage`, `golden_square_model.py`; Tom, to "Build the square of
the golden pair as its own L-function and test it?": "Yes, build it"). LMFDB lists neither square at 23 or 167
(queried: degree 3 and 4 at the conductors 121, 529, 27889). It does list the golden product itself at 167, of
motivic weight 1, `4-167e2-1.1-c1e2-0-0`, with order of vanishing 2: the `2 = 1 + 1` of the last bullet, from LMFDB's
own row. So the squares are built here from the eigenvalues `a_p` and tested with PARI. Two kinds:

* the **symmetric square** of one place: at a good prime `(1 − α²T)(1 − pT)(1 − β²T)` with `α + β = a_p`, `αβ = p`;
  at the level `1 − T`; degree 3;
* the **product of the two places** of the golden newform: at a good prime
  `1 − abT + (pa² + pb² − 2p²)T² − p²abT³ + p⁴T⁴` with `a`, `b` the two values of `a_p`; at the level
  `(1 − εNT)(1 − εT)`, `ε = a_N(f) a_N(f^σ)`; degree 4. It is the one rational object: the 2-forms of the abelian
  surface `A_f` that are not algebraic classes, whose holomorphic one is the product of the two 1-forms.

Both in the normalisation with the centre at `s = 3/2`, conductor `N²`, sign +1, and the Γ-factor of the doubled Hodge
type: `Γ_ℝ(s) Γ_ℂ(s)` for the symmetric square, `Γ_ℂ(s − 1) Γ_ℂ(s)` for the product.

| the square | degree | Hodge type | conductor | functional equation, bits | one datum wrong (sign −1; conductor `N`; a wrong Γ-factor), bits | value at the centre | lowest zero | zeros below 20 (formula) | prime sum: rms difference |
|---|---|---|---|---|---|---|---|---|---|
| Sym2 of 11.2.a.a | 3 | (2,0), (1,1), (0,2) | 11² | -51 | 0, -1, -4 | 0.893396 | 3.899281 | 17 (16.8) | 0.0320 |
| Sym2 of 23 golden, `a₂` = −φ | 3 | (2,0), (1,1), (0,2) | 23² | -49 | 0, -2, -5 | 1.669139 | 2.202215 | 22 (21.5) | 0.0330 |
| Sym2 of 23 golden, `a₂` = 1/φ | 3 | (2,0), (1,1), (0,2) | 23² | -49 | 1, -2, -5 | 1.140561 | 1.831210 | 22 (21.5) | 0.0333 |
| product of the two places at 23 | 4 | (2,0), (1,1), (1,1), (0,2) | 23² | -59 | 1, -1, -2 | 0.173019 | 3.620613 | 22 (22.0) | 0.0461 |
| Sym2 of 167 golden, `a₂` = −φ | 3 | (2,0), (1,1), (0,2) | 167² | -50 | 0, -4, -4 | 1.627218 | 0.642107 | 35 (34.1) | 0.0368 |
| Sym2 of 167 golden, `a₂` = 1/φ | 3 | (2,0), (1,1), (0,2) | 167² | -47 | 0, -4, -4 | 0.789653 | 0.465697 | 35 (34.1) | 0.0370 |
| product of the two places at 167 | 4 | (2,0), (1,1), (1,1), (0,2) | 167² | -61 | 1, -2, -4 | 0.871298 | 1.390787 | 35 (34.6) | 0.0495 |

The bits are PARI's `lfuncheckfeq`: about −50 is agreement at the working precision, about 0 is failure. The wrong
Γ-factor is `(0,1,1)` for a symmetric square and, for a product, that of two 1-forms, `Γ_ℂ(s)²`.

* **The functional equation.** Every square passes with its own data (-47 to -61 bits) and fails with
  one datum wrong (1 to -5 bits).
* **The control.** At level 11 the symmetric square built from `a_p` has the same 17 zeros below
  height 20 as PARI's own `lfunsympow` of the curve 11a1: largest difference 0e+00.
* **The primes.** With the square's own coefficients, `(2 cos 2kθ + 1) log p` and `4 cos kθ cos kθ′ log p`, the prime
  sum on the critical line agrees with the Fejér kernel at the square's zeros less the term of its Γ-factor: rms
  difference 0.032 to 0.049 on a signal of 1.5 to 2.0 (`X = 20000`, `u` from 0.25 to 14; the zeros are
  known to 20). The number of zeros below 20 is within 2 of
  `(T/2π) log(N² (T/2πe)^d)` for each. 6 of 6 controls.

**What it says.**

1. *The square is an `L`-function of its own, with the Γ-factor of the doubled Hodge type.* That of two 1-forms
   fails. The part that turns twice has `Γ_ℂ(s + 1)` (in the normalisation with the line at `½`) where the pair has
   `Γ_ℂ(s + ½)`: the shift is half the number of turns.
2. *The zero at the centre does not pass to the square.* At 167 the two of the pair have the sign −1 and a zero at
   the centre. Their product has the sign +1 and the value 0.8713 there, with its lowest zero at
   1.3908; the two symmetric squares have the values 1.6272 and
   0.7897 and lowest zeros 0.6421 and 0.4657. So in the model
   the mark of the thesis's escape sector, a state at height 0, belongs to the pair and not to its square. The run
   does not choose between the readings; it shows that the zero at the centre and the doubled turning are properties
   of two different objects.
3. *The square of a pair with itself contains the vacuum.* `(2 cos kθ)² = (2 cos 2kθ + 1) + 1`: the square of one
   place with itself is its symmetric square and the vacuum's own term, the pole. Of the two parts of the square that
   do not turn, one is the balanced observable. (Rankin: the residue of that pole is the Petersson norm of the form;
   classical, cited by name, not checked here.) The product of the two different places has no such term.
4. *Level to level.* The squares come down with the level as the pairs do: the product's lowest zero is
   3.6206 at 23 and 1.3908 at 167; the symmetric squares' are
   2.2022, 1.8312 at 23 and 0.6421, 0.4657
   at 167.

**Still not done.** The count of turns is a count: no representation of the rotation group of space-time is
constructed, and nothing in the Lean is about the square or about spin. The squares of the twelve of orbit b, and
higher symmetric powers, were not built.

### 12. In and out of phase: the circle, the walk, the flip and its heat, the temperature

Tom, in order: "so basically if you can't stay wihtin the ramajan cricle 2sqrt you break symetry"; "and its in phase
with the lattice"; "so if you're out you take a walk until you find phase closure"; "or for ym there is a gap and you
just flips the little blackholes and disapte heat"; "which should be releated to the tempature as well"; to "Put the
heat-per-flip identity into Lean and write this chain down?": "Yes, do it". The Lean is part 5 of
`YMGap/ZeroPair.lean`.

**The circle is the line between a rotation and a boost.** Inside the bound, `λ² ≤ 4q`, the pair of an eigenvalue is
its own mirror: it turns, and no direction is chosen (`SurfaceGravity.velocitySq_nonpos_iff_ramanujan`). Outside it
the pair is two real values `q^β`, `q^(1−β)` that the flip exchanges: a direction is chosen
(`pairSum_sq_le_iff`, `velocity_mirror_eq_zero_iff`). The only observable outside is the constants,
`q + 1 = q¹ + q⁰` (`HalfStepFamily.vacuum_pair`). Every observable that breaks the colour balance is inside, at all
38437 computed pairs, and pays at least `(√q − 1)²` (section 8). So the sentence is a conditional: if
an observable off the constants could not stay inside the circle it would fall as the vacuum does, a second vacuum,
and as its eigenvalue approached `q + 1` the gap would close. The bound of Ramanujan is the statement that this does
not happen (`HalfStepFamily.ramanujan_iff_onLine`). The two last steps (a second vacuum is a broken symmetry; the gap
closes) are a reading, not Lean statements. On the exact `ℤ₂` tori a mode does come out: past the critical coupling
the state with one flux line rises to the vacuum (the fraction of its free rapidity left is 0.001 to 0.024 at
`β = 1.0`, `scratch_rapidity/`).

**In phase with the lattice.** Inside the circle an observable has an angle `θ_q` to the lattice at every half-step,
`a_q = 2√q cos θ_q`; at the edge the angle is zero; outside there is no angle and what was an angle is a rate of
growth. The constants are in phase: every class is the mean of its `q + 1` neighbours, and the `q + 1` add to `q + 1`.
Out of phase they add to at most `2√q`. So `q + 1` against `2√q` is addition in phase against addition out of phase,
and the bound says that nothing off the constants is ever in phase with the lattice. Over the computed pairs the
nearest any comes is 0.998429 of the bound, an angle of 3.21°, at `p = 1373` on level 167; the density of
the angles vanishes at 0 and `π` like `sin² θ`. In Lean the in-phase observable is the common phase of
`PolyakovClasses.lean`: the coupling of the phases is lowest there (`Walk.phaseEnergy_ge`, `phaseEnergy_const`) and it
is the only flat direction (`Walk.var_eq_zero_of_loss_eq_zero`). That `2√q` is the value for neighbours whose phases
do not line up is the classical fact about the tree (Kesten); here it enters as the bound.

**The walk and phase closure.** Two different things are true.

* *The walk removes what is out of phase.* Each averaged half-step keeps at most `4q/(q + 1)²` of the square norm of
  an observable off the constants (`HalfStepFamily.contracts`), `k` of them at most that to the power `k`
  (`HalfStepFamily.sqLoss_iterate_le`; on the flip-odd plane at 167, `Level167.level167_two_flipOdd_iterate`). The
  observable walks toward the common phase at the rate of the gap. It comes as near as one likes and does not arrive.
* *The angle itself closes only at a rational part of a turn.* `newform_levels_model.py`, part 4: of the
  38437 computed pairs, 32 close. At level 11, 23 primes with `a_p = 0`, a quarter
  turn that closes in four windings (19, 29, 199, 569, 809, 1289, 1439, 2539, …), and `p = 2`, where `a_p² = 2p`,
  an eighth. At 23 the golden pair at `p` = 43, 109, 1033. At
  167 the golden pair at `p = 11`, and none of the twelve of orbit b at any computed prime. (A rational integer, or
  both conjugates of an element of `ℚ(√5)`, that is zero to the six places of the file is zero.) Everywhere else the
  angle never returns. The thesis: "Light is what closes; mass is what doesn't" (Ch 4 §4.3.4).

**The flip and its heat.** Tom: "for ym there is a gap and you just flips the little blackholes and disapte heat".
A step is a flip (`LetterFlip.letter_eq_flip`, row M1 of the plan). For the hole of the half-step of norm `q`,
horizons `q/2` and `½`:

| `q` | kept, at most: `4q/(q + 1)²` | given up, at least: `((q − 1)/(q + 1))²` | velocity `2κ₊r₊` | `κ₊` | `κ₊/2π` |
|---|---|---|---|---|---|
| 2 | 0.888889 | 0.111111 | 0.333333 | 0.166667 | 0.026526 |
| 3 | 0.750000 | 0.250000 | 0.500000 | 0.166667 | 0.026526 |
| 5 | 0.555556 | 0.444444 | 0.666667 | 0.133333 | 0.021221 |
| 7 | 0.437500 | 0.562500 | 0.750000 | 0.107143 | 0.017052 |
| 97 | 0.040400 | 0.959600 | 0.979592 | 0.010099 | 0.001607 |

* What a flip keeps is the spin squared of the hole, `a²/M²` (`HalfStepFamily.kappa_eq_spin_sq`;
  `HorizonFlip.heckeFactor_sq` is the same for the Hecke step). What it gives up is the velocity squared:
  **`HalfStepFamily.one_sub_kappa_eq_velocity_sq`**, `1 − κ = ((q − 1)/(q + 1))²`. The two add to one
  (`SurfaceGravity.velocity_sq_add_spin_sq`).
* **`HalfStepFamily.heat_per_flip`**: with the bound of Ramanujan, one averaged half-step of an observable off the
  constants gives up at least `v²` times its square norm. **`HalfStepFamily.ramanujan_iff_heat`**: the bound of
  Ramanujan is exactly that statement (`HeatPerFlip`). So the bound has three forms here: the norm of the half-step
  sum, every real pair on the line (section 6), and the heat of a flip.
* `level167_two_heat`: at level 167, norm 2, with no hypothesis, every flip off the constants gives up at least one
  ninth (`level167_two_sqLoss`: the loss contracts by `8/9`). As entropy: it is dissipated at least at the rate of the
  gap, `(√q − 1)²/(q + 1)` times the variance of `log f` (`HalfStepFamily.dissipation_ge`).
* Doors: `ClassTimeInputHeat`, `ClassBlockInputHeat`, **`jointExistenceWithGap_of_classTime_heat`**,
  **`jointExistenceWithGap_of_classBlock_heat`**: the class doors with the bound written as the heat of a flip. 55
  doors in the graph. The class model of the Wilson theory is open, as before.

**The temperature.** Tom: "which should be releated to the tempature as well". `hawking x y = κ₊/2π`,
`hawkingIn x y = κ₋/2π`: the Hawking temperatures of the two horizons of the hole of two eigenvalues, defined on a
pair of positive reals.

* `velocity_eq_hawking`: `velocity = 4π r₊ T`. So the heat of a flip is the temperature squared in units of the
  horizon: `HalfStepFamily.one_sub_kappa_eq_hawking_sq`, `1 − κ = (4π r₊ T)²`, `r₊ = q/2`.
* `hawking_eq_zero_iff`, `hawking_pos_iff`: the temperature is zero exactly for the extremal hole (the two eigenvalues
  coincide, no gap, nothing given up; `LetterFlip.gap_is_extremality`) and positive exactly when they differ.
* `hawking_ratio`, **`hawking_boltzmann`**: for eigenvalues `a > b > 0` of one step and a period `N`, the ratio of
  the temperatures of the two horizons is `T₊/T₋ = e^(−N m)`, `m = log(a/b)`: the Boltzmann factor of the gap, with
  the period as the inverse temperature. `velocity_thermal`: `velocity (a^N) (b^N) = tanh(N m/2)`, the polarisation
  of two levels with the gap `m` at the inverse temperature `N`.
* `fold_hawking`, `level167_two_hawking`: for the fold rung `D` the temperature is `(D − 2)/(D(D − 1))/2π`; at
  level 167, norm 2, it is `1/(12π)`.
* **The hottest hole.** `fold_kappaOut_q`: `κ₊ = (q − 1)/(q(q + 1))`. **`fold_kappaOut_two_three`**: it is `1/6` at the
  norm 2 and at the norm 3. **`fold_kappaOut_le`**, `fold_kappaOut_eq_iff`: over all `q > 0` it is at most
  `(√2 − 1)² = 3 − 2√2`, with equality exactly at `q = 1 + √2`, between the two; the difference is
  `((√2 − 1)q − 1)²/(q(q + 1))`. That largest value is the floor `(√q − 1)²` of the gap at the norm 2 (section 8:
  0.1716). An identity between two numbers of this folder, found while the table above was written; what it means is
  not known.

**What is and is not claimed.** On the walk of the classes all of this is theorem, with the bound of Ramanujan. For
the Wilson theory, that the loss keeps contracting uniformly in the volume is the open statement
(`YangMills.wordLossContraction`). No temperature of the Wilson theory is defined. That the hole is a black hole of
space-time, and its temperature a physical temperature, is a reading.

### 13. What it gives the attack, and what it does not

* **The shape of the open statement, where it is a theorem.** The open statement is a gap uniform in the volume. In
  this family the number of states grows (2, 3, 15 classes) while the cost of breaking the balance keeps one floor,
  `(√q − 1)²`, at every level. Here that is the bound of Ramanujan, a theorem at these levels for the norms listed.
  What moves with the level is on the line only: more zeros, denser, lower. The gap and the lowest zero are
  different things: the gap is the distance from the vacuum's `β = 1` to the line, the zeros are heights along it.
* **Four doors in the model's variables** (`ZeroPair.lean`: on the line, and on the heat of a flip): 55 doors in the graph. Their inputs are equivalent to
  the class doors'; the class model of the Wilson theory (`ClassTimeModel`, `ClassBlockModel`) is the open part.
* **A place to test.** A statement of the mechanism (rows M1–M6 of the plan) can be put to exact data here before
  it is attempted in Lean: degree 1 on LMFDB's zeros, degree 2 on the class walk.
* **M4 in one variable.** "Only the vacuum falls" is: the vacuum is the pair at `β = 1`, every other pair is at
  `β = ½`. For the half-steps of the classes that is the bound of Ramanujan (`ramanujan_iff_onLine`); for the zeros
  of an `L`-function it is its Riemann hypothesis, which is not proved here.
* **A reading of the two holes.** The plan records that the thesis's cell is an extremal hole while in the pair's
  hole extremal means no gap. In the model both are present: every zero is an extremal pair (velocity 0), and the
  pair with a gap is the vacuum's. This does not settle the orientation for the Wilson theory.
* **Not claimed.** That the transfer step of the Wilson theory has the structure of this model. That the holonomy is
  a Higgs field, that the flip-odd plane is the graviton, or anything about spin, as statements of Lean. Any
  statement about the zeros of an `L`-function beyond what LMFDB lists and the runs check. A proof of
  `WordLossContraction`, of a gap, or of anything about the continuum theory.

### 14. Files, and how to run them again

| file | what |
|---|---|
| `YMGap/ZeroPair.lean` | sections 6 and 12; registered in `YMGap.lean` and `scripts/graph.py` (blocks) |
| `scratch_lmfdb/dirichlet_zeros.json` | LMFDB: `ζ` and twelve characters, with the queries |
| `scratch_lmfdb/dirichlet_model.py`, `dirichlet_model_receipt.txt`, `_out_dirichlet_model.json` | sections 3 to 5; 20 of 20 controls |
| `scratch_lmfdb/newform_zeros.json` | LMFDB: the seventeen `L`-functions at 11, 23, 167, with the queries |
| `scratch_lmfdb/newform_levels.sage`, `newform_levels_receipt.txt`, `newform_levels_ap.json` | section 7: eigenvalues and zeros |
| `scratch_lmfdb/newform_levels_model.py`, `newform_levels_model_receipt.txt`, `_out_newform_levels_model.json` | sections 7 and 12 (the angle that closes; kept and given up); 9 of 9 controls |
| `scratch_lmfdb/golden_square.sage`, `golden_square_receipt.txt`, `golden_square.json` | section 11: the squares, their functional equations, the centre, the zeros |
| `scratch_lmfdb/golden_square_model.py`, `golden_square_model_receipt.txt`, `_out_golden_square_model.json` | section 11: the squares against the primes; 6 of 6 controls |
| `scripts/lfunview.py` → `dag/viewer/lfun.html` | the page: sectors, zeros to primes, primes to zeros, the pair and the line, level to level, balance and mass, spin 2, checked against the runs |

    /usr/bin/python3 scratch_lmfdb/dirichlet_model.py > scratch_lmfdb/dirichlet_model_receipt.txt        # 5 s
    sage scratch_lmfdb/newform_levels.sage > scratch_lmfdb/newform_levels_receipt.txt                    # 12 s; delete newform_levels.sage.py
    /usr/bin/python3 scratch_lmfdb/newform_levels_model.py > scratch_lmfdb/newform_levels_model_receipt.txt  # 2 s
    sage scratch_lmfdb/golden_square.sage > scratch_lmfdb/golden_square_receipt.txt                      # 12 s; delete golden_square.sage.py
    /usr/bin/python3 scratch_lmfdb/golden_square_model.py > scratch_lmfdb/golden_square_model_receipt.txt
    /usr/bin/python3 scripts/lfunview.py

Checked 2026-11-17: `ZeroPair.lean` (56 theorems, no `sorry`) compiled alone with `lake env lean -o`, exit 0, no
errors, no warnings; its 28 `#print axioms` lines give `propext`, `Classical.choice`, `Quot.sound` (among them
`velocity_mirror`, `abs_velocity_mirror_lt_pole`, `pairSum_sq_le_iff`, `exists_pairSum`,
`HalfStepFamily.ramanujan_iff_onLine`, `level167_onLine_5_to_43`, `level167_onLine_47_to_97`, `hawking_boltzmann`,
`velocity_thermal`, `HalfStepFamily.one_sub_kappa_eq_velocity_sq`, `HalfStepFamily.ramanujan_iff_heat`,
`level167_two_heat`, `fold_kappaOut_le`, `fold_kappaOut_eq_iff` and the four doors). The graph was regenerated with
it (`python3 scripts/graph.py`): 55 doors, one `sorry`. The page's own arithmetic agrees with the runs on every row
of its tables (13, 17 and 7), and its script passes `node --check`; it was opened in headless Chrome with no errors.
No `lake build` was run.

## The first flip with the plaquettes on (2026-11-17)

Tom, 2026-11-17: "okay now atatkc wordlosscontraction"; "Yes, prove it". `YMGap/FirstFlip.lean`, 16 declarations, no
`sorry`, checked alone with `lake env lean`; the ten theorems below depend on `propext`, `Classical.choice`,
`Quot.sound` and nothing else.

**What it is about.** One step of their kernel in time is `D · kin · D` (`LetterFlip.heat_eq_evenPart_mul_kin`): the
kinetic step, with the weight `e^{−sV/2}` of the spatial plaquettes on each side. Divided by its mass at the slice it
starts from, it is the kinetic law tilted by the potential (`SpatialFirstOrder.tilt`, `weight2_ratio`). For the
kinetic step alone the Lean already had the floor: every link is forgotten with probability at least `e^{−2β}/linkZ`,
in every volume (`KineticSlice.kineticContraction`). This file is the same floor with the plaquettes switched on.

**The chain, each line a theorem.**

1. `density_floor`. In the tilted law from any slice `X`, the density in one link, the others held, is at any value
   at least `c′ = e^{−2β − sΩ/2}` times its value anywhere else. `e^{−2β}` is the temporal plaquette on the link
   (`exp_le_linkWeight`); `Ω` is the most the potential moves when that link alone moves. In words: given
   everything else, the link is Haar with probability at least `c′`.
2. `abs_integral_mul_le_of_floor`, `abs_integral_mul_le_of_link_floor`. Against such a density, a function whose mean
   over the link is zero, whatever the other links are, has integral at most `(1 − c′) · sup|h|` times the mass.
3. `abs_tilt_le_of_link_mean_zero`. So `|tilt h (X)| ≤ (1 − e^{−2β − sΩ/2}) · sup|h|`, from every slice `X`. Nothing
   in it depends on the number of links.
4. `abs_tilt_word_le`. A word whose links are all different, with `φ` of Haar mean zero, is such a function for each
   of its links (`integral_word_link`, from `SpatialCluster.integral_update_word`).
5. `potential_osc`, `abs_tilt_word_le_words`. For a potential that is a sum of plaquette prices, `Ω` is twice the
   number of plaquettes through the link (the price is in `[0, 2]`): the constant is `1 − e^{−2β − s·N}`.
6. `faces_through_card_le`. On their slice at most `3 · (pairs of directions)` spatial plaquettes pass through a
   link, on a torus of every side. (The true number is smaller; this is the cheap bound.)
7. `abs_weight2_word_le`, `abs_weight2_word_le_uniform`. For their transfer weight `weight2`, every slice `X` and
   every temporal gauge field `u`:
   `|∫ weight2 · φ(hol γ) / ∫ weight2| ≤ (1 − e^{−2β − 3·(pairs)·s}) · sup|φ|`,
   for every word `γ` of the next slice with distinct links and every `φ` of Haar mean zero. The constant does not
   depend on the volume.

**Against Tom's sentence** ("you just flips the little blackholes and disapte heat"). Line 1 is the flip on their
kernel with the plaquettes on: at each step each link is refreshed with probability at least `c′`, whatever the rest
of the lattice is. Lines 3–7 are what one refresh costs a word standing on that link: at least the fraction `c′` of
it, at the first step. (On the walk of the classes the same sentence is `HalfStepFamily.heat_per_flip`; there the
fraction is `((q − 1)/(q + 1))²` and it holds at every step.)

**What it does not do.**

* It is a bound at the first step. The ratio of the losses `D_{k+1}/D_k` never decreases (`loss_sq_le`), so the
  first step says nothing about the late ones, and `WordLossContraction` is about the late ones. The `sorry` is not
  reduced, and no door to `JointExistenceWithGap` is opened.
* `c′` is not small only at small coupling. At the reference coupling (`β` above `6.5·10⁵`, PLAN F3) it is of the
  order `e^{−10⁶}`.
* It is for the step divided by its mass at `X` (the tilted law), not for the symmetric kernel on `L²`. The two
  differ by the first eigenvector, which is not controlled.
* For the late steps the refreshed links would have to cut the dependence between two copies of the chain; the
  links that are not refreshed fail to percolate only when `c′` is near one. That argument is not written.

## The names and paths of E₈, and its fold onto H₄ (2026-11-18)

Tom: "read …/E8toH4fold.pdf and apply to ym theire letters words compression"; "isn't the ym about words and
letter and codes"; "we use the same things here… the appendix named all of them and the paths"; "the t9 was
intersting as well"; "Yes, into Lean". Source: J. G. Moxness, *The 3D Visualization of E8 using an H4 Folding
Matrix* (2014), rh-lean `literature/papers/E8toH4fold.pdf`, read in full (body and both appendices; the appendices'
text is in `scratch_e8_appendix/`, transcribed by `gen_lean.py`, receipt `receipt.txt`).

**Codes and names** (`E8Names.lean`). The appendix is one row per binary word of eight digits. The rows it names
`Hamming` are the extended Hamming code `[8, 4, 4]`, as sign words of half-integer roots; the fourteen supports of
`ProjectedAreas.lean` are the same code once the axes 3 and 4 are exchanged. It is the thesis's Hamming code (Ch 8
§8.5.3b, "gauge = parity, matter = data": the `[7, 4, 3]` code spanned by the lines of the Fano plane) with one
parity digit. Delete the axis 0 and the seven other axes, in order, are the seven points of the thesis's Fano plane,
which is the first of the paper's thirty (`hamming_puncture`, `hamming_extend`, `thesisFano_eq`). The thesis's
weights `1 + 7z³ + 7z⁴ + z⁷` and its simplex kernel `1 + 7z⁴` are checked (`thesisCode_weights`, `thesisKernel`),
and exactly 168 of the 5040 orderings of the seven points carry the one code to the other, the thesis's
`168 = |GL(3, 2)|` of §8.5.3 (`codeLabellings_length`; the thesis's `FanoOctonion.lean` defines `fanoAutOrder` as
168 and proves its factorizations, the group order itself being checked in Sage; here the count is the kernel's). The thesis's dictionary for the code, and its audit (the three lines through a point cannot be the
parity digits), are not used. The octonion the paper draws (eq. (15),
Fig. 13) is the Fano plane of `PlaquetteCell.lean`, and the seventh of its thirty Fano planes is the one of
`ProjectedAreas`. The 480 octonions are given one to each root and each value of the flip bit (a ninth digit:
`512 = 480 + 32`); by weight the words are the ninth row of Pascal's triangle, and the sixteen left out are exactly the
words of weight 1 and 7. `24cell = 16Cell ∪ 8Cell`; the 112 roots of `D₈` split `24 + 24 + 64` by quaternion halves,
the split of `NormTwo.count_oct_two`. Every root is the sum of its letters, the simple roots.

**Paths** (`E8Paths.lean`). Every positive root is a word in the eight simple roots whose length is its height and
every prefix of which is a root: a path up the Hasse diagram. The numbers of roots of each height give the exponents
`1, 7, 11, 13, 17, 19, 23, 29`; the highest root has height 29, and 30 is the Coxeter number.

**The fold** (`H4Fold.lean`). The matrix of eq. (1) is invertible (the paper says its rows are not independent; they
are), with eigenvalues `2·(−1, 1, 1, 1)` and `2ϕ·(−1, 1, 1, 1)`; its rows 5–8 are not the partner of rows 1–4, the
Galois twin is. In the icosian coordinates of `E8Block.lean` the fold of a vector of `ℤ⁸` is a point of `ℤ[φ]⁴`;
`Ico.par` is its square length and `Ico.perp` that of its twin. Its four golden coordinates determine the vector:
eight letters into four, nothing lost, because `φ` is irrational. The 240 roots go to 240 points on two shells, and
the small shell is exactly the big one stepped down by `Ico.down`: the two 600-cells of the fold are two levels of
the icosian ladder, with radii in the ratio `φ`. The rational part of the big shell is the Hurwitz units of
`HurwitzOrder.lean`. As a weight on the gauge group the 600-cell has letters zero (as traces) up to spin `11/2`, the
first at spin 6; the 24 Hurwitz units have their first at spin 3 (`HalfStepLetters.lean`).

**The thesis's fold against eq. (1)** (`H4Fold.lean`; Tom: "compare the thesis fold matrix with eq 1"). The thesis
has this fold in Ch 4 §4.5.2b, the Elser–Sloane projection (`thesis_final/lean/Framework/Cascade/E8H4GoldenFold.lean`,
`ElserSloaneShells.lean`). Its matrix `R` is `φ` times the rows 1–4 of eq. (1), once the coordinates are permuted
with six signs changed and the rows permuted and signed (`esR_eq_fold`, `esR_mulVec`); multiplication by `φ` turns
the entries `1, ϕ, ϕ², φ` of eq. (1) into the entries `φ, 1, 1/φ, φ²` of `R`. Its conjugate `R̄` is `ψ` times the
twin in the same way (`esRbar_eq_twin`). The signed permutation is a symmetry of `E₈` (`esPerm_roots`); square
lengths go by `φ²` (`esR_sq`), so the thesis's shells `4φ²` and `4` are the fold's big and small shells. The thesis
compared eq. (1), as the block `Π` of Schmidt, Irwin and Urakhchina, with `R̄` (receipt 56 and
`04_substrate/review_checks_2026-09-25/sol_projection_exact.sage`), found different row planes in the same
coordinates, and left a lattice symmetry relating them to be constructed (§4.5.2b, §4.5.6). The partner of eq. (1)
is `R`, at scale `φ`, and the symmetry is a signed permutation. `R̄` is reached from eq. (1) too, by another signed
permutation, with an icosian rotation of the four-space in place of a signed permutation. In each case
`14400 = |W(H₄)|` symmetries of the lattice do it (`scratch_fold_compare/`, Sage, exact over `ℚ(√5)`).

**The quarter turn.** The Galois partner of the fold (the twin: the perpendicular space) is the fold after a
quarter turn of `E₈`, a quarter turn in each of the coordinate planes `(0, 4)`, `(1, 2)`, `(3, 5)`, `(6, 7)`, twice
which is `−1`, followed by an icosahedral rotation of the four-space scaled by `φ` (`quarter`, `quarter_quarter`,
`quarter_roots`, `twin_quarter`, `U3_orth`). For every vector of `ℤ⁸`, `|fold(quarter v)|² = ϕ² |twin v|²`
(`quarter_AB`, `quarter_par`): the conjugation `√5 ↦ −√5` of square lengths is done by a symmetry of the lattice, up
to the unit `ϕ²`. On the 240 roots the quarter turn exchanges the two shells (`quarter_shells`): an isometry of `E₈`
carrying one 600-cell onto the other. The thesis's `M_φ` (§4.5.2c) and `small_eq_down_big` carry one onto the other
by the scaling `φ`, which is not an isometry; §4.5.2c records a graph isomorphism between the two shells as a
separate property to check, and the quarter turn is one. The thesis says of Feingold–Kleinschmidt–Nicolai's
involution that the Galois face lives on the norm field, not on the lattice (Ch 4 §4.1.4c, "Three programmes on one
modular curve", the paragraph on receipt 84); for the plane of the fold the Galois partner is reached by a lattice
symmetry, the quarter turn. Nothing here bears on the thesis's Wick-rotation dictionary.

**The paper read against the Lean** (2026-11-18; Tom: "can you read the paper it came from as well and the
connection to e8"; "and the connection to pascals triangle"; "Yes, into Lean"). The body of the paper, fourteen pages,
read in full. Its Fig. 1, the Petrie projection of `E₈`, is drawn on the basis of eq. (3), which the paper obtains as
`H4fold⁻¹` applied to the Van Oss basis of the 600-cell put in the coordinates 5–8 (eq. (2); the PDF's text layer reads
`2Φ sin` as "Φ2Sin"). `eq3_X`, `eq3_Y`, `eq3_Z` give that product in closed form with `foldInv`: every printed entry
but one. The fifth entry of `Y` is `0` (`eq3_Y_fifth`), printed `1/4`; with `0` the three vectors are orthogonal
(`eq3_orth`), with `1/4`, `X · Y = −φ³ sin(2π/60)/8 ≠ 0` (`eq3_printed_not_orth`). The rows 5–8 of `foldInv` are the
twin rows divided by four (`foldInv_bottom`), so the basis reads the twin (`vanOss_twin`): Fig. 1 is a projection of
the Galois partner of the fold, not of the fold. On the twin the two shells change places (`perp_big`, `perp_small`:
`16` and `16φ²`) and the small shell is the big one times `−φ` (`twin_small`; on the fold, times `φ⁻¹`), so in the
paper's projection every point of the small shell is `−φ` times a point of the big one (`vanOss_small`). In the browser
(`dag/viewer/code.html`) the 240 roots fall on eight rings of thirty, each ring one shell and the small shell's four
rings `φ` times the big shell's; that count is not in the Lean. The paper's remark that the rows of `H4fold` are not
independent is wrong (`fold_mul_foldInv`): its determinant `37.3499…` is `2⁸ϕ⁴`, and its "≈ 0" is the determinant of
`H4fold/37.35`, which is `37.35⁻⁷`. **Pascal's triangle** (the paper's Fig. 8): the kind of every word of the table is
its weight, even for the half-integer roots, 3 or 5 for `D₈`, 1 or 7 for the `±eᵢ` (`kind_of_weight`), so the columns
are `128 = 1 + 28 + 70 + 28 + 1` and `112 = 56 + 56` (`pascal_columns`). The Fibonacci numbers at the top of Fig. 8
are the icosian step: `Ico.up` sends `a + bφ` to `b + (a + b)φ`, so stepping up from `1` walks them; the identity
`φⁿ⁺¹ = φ fₙ₊₁ + fₙ` is Mathlib's `Real.goldenRatio_mul_fib_succ_add_fib`, not in this folder's reading.

**Joins: the Hecke step at 167, the golden tree, the Hodge model** (2026-11-18; Tom: "any releationship to a hodge
solution or heck freuqnecies and the tree we have"; "Yes, (a) and (b)"; "ther version is tiny copy and move it to ym
and just fix the errors"). The fold's step from the big 600-cell to the small, `Ico.down`, multiplies the golden
coordinates by `ϕ` and the conjugate ones by `−φ` (`icoCoord_down`, `icoConj_down`), the two roots of `t² + t = 1`
(`golden_unit_roots`), so `D² + D = 1` (`down_golden`, and on the eight integers `down_golden_int`). The half-steps
at level 167 on the flip-odd observables satisfy the same `B² + B = 1` at `q = 2` and `q = 3` (`hecke167_golden`, from
`Flip167`), and the two Frobenius traces at 2 of the genus-two curve of `GoldenCurve` are the same two roots
(`frobenius167_golden`): the Hecke eigenvalues of `167.2.a.a` at 2 are the fold's two factors, one on each side of the
Galois pair. A step down the ladder multiplies `par` by the golden tree's weight `u = φ⁻²` and `perp` by `u⁻¹`
(`par_down`, `perp_down`; `goldenWeight_eq_ϕ_sq`), `n` steps by `uⁿ` (`par_down_iter`), the factor of `n` steps of
the tree's transfer; the two 600-cells are one step of the tree apart (`shell_goldenWeight`), and the tree's `uⁿ`
satisfies the recursion of `Ico.three_term` (`tree_three_term`). These join numbers; no map between the fold, the
classes at 167 and the tree is built. rh-lean's `E8Hodge.lean` (`intake/raw/plans_2026-11-02/e8_hodge/`) is copied to
`ym_gap/E8Hodge.lean` in the library `RHVendor`, adapted in `E8Hodge.pin.diff`: this Mathlib has only
`proof_wanted E₈_det`, so `det E₈ = 1` is proved there from the file's own `LDLᵀ` factor (`U8`, `D8`, `e8_ldl`), the
sphere-packing project's triangular route; `Set.mem_ofPred_eq` is `Set.mem_setOf_eq`. With it: the paper's Cartan
matrix is Mathlib's `E₈` with its nodes relabelled (`E8Paths.cartan_eq_E8`, `paperNode`), and the 240 roots of the
table are exactly rh-lean's `rootList` (`rows_eq_rootList`), each a section of Shioda height two in the Néron–Severi
lattice `U ⊕ E₈(−1)` of a rational elliptic surface (`rows_shioda_height`), the solved model of the Hodge index:
signature `(1, 9)`, ample-type class `H = e + f`, `E₈` positive on the complement of `U`. The model's own audit
stands: its Hodge hypothesis is checked from the definiteness of `E₈`, not derived from geometry. For Yang–Mills the
Hodge door needs `HodgeIndex.FamilyHodge` for the Wilson spectra, which stays open. Axioms of all the new statements:
`propext`, `Classical.choice`, `Quot.sound` only (`scratch_e8_appendix/axioms.out`).

**The rest of rh-lean's `e8_hodge` folder** (2026-11-18; Tom: "now do the porting for the rest of the e8 hodge
folder"). Four more files are copied to `ym_gap/` (library `RHVendor`), each with its `.pin.diff`: `DLadder.lean`
(`Θ_{E8} = E₄`, `rE8 n = 240 σ₃(n)`, `Z_{E8}(s) = 240·2^{−s} ζ(s) ζ(s−3)`, `mellin_P8reg_eq_zero_iff_zeta`),
`DLadderFour.lean` (Jacobi's four-square theorem from the Hurwitz order, the `ℤ⁴` spectrum, `mellin_P4reg_eq_zero_iff_zeta`),
`DLadderLow.lean` (the two-square count in `ℤ[i]`, `Z_{ℤ²} = 4 ζ(s) L(χ₋₄, s)`, `mellin_P2reg_eq_zero_iff_zeta`) and
`E8Absorption.lean` (the theta inversion `Θ_{E8}(1/t) = t⁴ Θ_{E8}(t)`, the Gram equivalence of the coordinate model with
`CartanMatrix.E₈`, the regularised Mellin spectrum). Fixes at this pin: `integrableOn_rpow_mul_exp_neg_mul_rpow` takes
`1 ≤ p` here (`le_rfl` for `one_pos`), one `norm_cast` before a `ring`, and `CartanMatrix.E₈_det` (absent here) is
`E8Hodge.E₈_det`. All 152 top-level theorems: `propext`, `Classical.choice`, `Quot.sound` only
(`scratch_e8_appendix/axioms_folder.out`). Their own notes stand: the identities put the zeros of `ζ`, shifted, into
the lattice spectra, and nothing in them constrains where the zeros are. The folder's other three files
(`CascadeBridge`, `HodgeRealisation`, `NaturalHodge`) import rh-lean's `Theorems/` and `Definitions/` (the hub to
Mathlib's `RiemannHypothesis`, Weil parity, the level-167 Ramanujan and Ricci files); their closure in rh-lean is 168
modules, about 40,500 lines, on rh-lean's blueprint and pipeline packages, and they are not copied.

**The ladders merged** (2026-11-18; Tom: "so what are you doing we have our own ym ladders here"; "the ladders should
merge the code should show you the triangles make dimensions nad geometry"). `YMGap/TriangleLattice.lean`. The code's
`E₈` diagram is a star whose arms from the branch node have 1, 2 and 4 vertices (`E8Paths.paperNode`): with the branch
node, the triangle `(2, 3, 5)`. For every triangle `(p, q, r)`, the form of the star `T_{p,q,r}` (arms of `p − 1`,
`q − 1`, `r − 1` vertices at a centre `c`), eliminated along its arms from the free ends (`pathForm_eq`: weights
`(k + 2)/(k + 1)`), is a sum of positive squares plus `(1/p + 1/q + 1/r − 1) c²` (`starForm_eq`): the angle excess of the
triangle over `π`. For `(2, 3, n)` that weight is `LadderGap.excess n / π` (`star_23n`), the curvature of the triangle
ladder of `LadderGap.lean`, whose docstring had named `6 − n` the Cartan determinant of `T_{2,3,n}` without proving it.
So the triangle gives the lattice its dimension (`n + 3` vertices, `star_dimension`) and its geometry: positive definite
on the sphere, `n < 6` (`A₄, D₅, E₆, E₇, E₈`; `star_posDef`); a null vector when flat, `n = 6`, the marks
`3; 2, 4; 1, 2, 3, 4, 5; 6` of affine `E₈` (`star_affine_null`); one negative direction when hyperbolic, `n > 6`, positive
definite on `c = 0` (`star_lorentzian`): signature `(n + 2, 1)`, the shape of the Hodge index. `E₈` (Mathlib's, so the
code's, `E8Hodge`'s and `DLadder`'s) is the `(2, 3, 5)` rung (`e8_star`), with weight `1/30` on the centre; the code's 168
is `2(g − 1)/|excess(7)/π|` at genus 3, Hurwitz's count for Klein's `(2, 3, 7)` (`code_klein`). This answers the question
rh-lean's `triangle_family/NOTES.md` §6 left open (the map from `D` to a triangle): `D ↦ (2, 3, D − 3)`. Not proved: the
determinant `6 − n` as a statement about matrices for general `n` (only `n = 5`, `E8Hodge.E₈_det`); that the `n = 7`
lattice is `II_{9,1} ≅ U ⊕ E₈`, rh-lean's Hodge model up to sign (classical); that the code's 168 is the group of Klein's
quartic (classical; only the arithmetic here). rh-lean's D-ladder rungs `D = 4`, `2` (`ℤ⁴`, `ℤ²`) are not stars of
`(2, 3, D − 3)`. Viewer: `dag/viewer/code.html` §9.

**The `(2, 3, 7)` rung is the Hodge model** (2026-11-18; Tom: "Yes, join it"; `TriangleLattice`, section Hodge). An integer
change of variables and its integer inverse (`toStar`, `fromStar`; `toStar_fromStar`, `fromStar_toStar`, `toStar_cast`,
`fromStar_cast`) take rh-lean's `U ⊕ E₈` (the index type of `E8Hodge`) to the ten vertices of the star of `(2, 3, 7)`: the
`E₈` coordinates on the `(2, 3, 5)` sub-star as in `e8_star`, and on `U` the vectors `δ`, the marks
`3; 2, 4; 0, 1, 2, 3, 4, 5; 6` of the flat `(2, 3, 6)` sub-star, and `α + δ`, `α` the free end of the arm of six. The
star's form at `toStar u` is `−B(u, u)`, `B = U ⊕ E₈(−1)` the Néron–Severi form of the model (`e10_hodge`): the lattice
of the `(2, 3, 7)` rung, `E₁₀`, is `U ⊕ E₈`, the model up to sign. The model's ample class `H = e + f` is `2δ + α`
(`toStar_ample`), of square `−2` on the star (`e10_ample`), the one negative direction of `star_lorentzian`; on the
`E₈` summand the star's form is the `E₈` form, so Shioda's 240 sections of height two are the roots of the `(2, 3, 5)`
sub-star (`e10_shioda`). The hyperbolic rung's negative direction is the Hodge index's ample class; the Hodge index of the
Wilson transfer form (`HodgeIndex.FamilyHodge`) stays open.

**The Hodge index of the transfer form** (2026-11-18; Tom: "now connect it to the hodge index for the transfer form";
`YMGap/TriangleHodge.lean`). The transfer form of a finite spectrum, `B(u, v) = Σ (μᵢ − κ) uᵢ vᵢ`, as a bilinear form
(`shiftBilin`): for `κ < 1` its Hodge index (`HodgeIndex.HasIndex`, which is the gap, `hasIndex_iff_gap`) is rh-lean's
`HodgeHyp` with the top state as the class (`hasIndex_iff_hodgeHyp`), the predicate of the Hodge model. The transfer
form's index and the lattice's are one statement, the top state of the transfer step (the photon) in the place of the
ample class. The `(2, 3, 7)` star, as a bilinear form carried from the model (`starBilin`, `starBilin_self`), has
`HodgeHyp` with the ample class (`star7_hodgeHyp`). An isometry of the transfer form into any form with the Hodge
hypothesis, sending the top state to the class, gives the transfer form's index and so its gap
(`hasIndex_of_isometry`; into the `(2, 3, 7)` star, `hasIndex_of_star7`). Along the family: `SliceIsometry`,
`FamilyIsometry`, and the door `jointExistenceWithGap_of_isometry : FamilyIsometry → FamilyPeriodDefect →
JointExistenceWithGap` (through `jointExistenceWithGap_of_hodge`). What it does not do: over `ℝ` an isometry exists
exactly when the index holds (`hasIndex_iff_isometry`), so `FamilyIsometry` is `FamilyHodge`
(`familyIsometry_iff_familyHodge`), line A's open input; content could only come from an isometry built from the
gauge theory, for example an integral one into a lattice. Minus the `(2, 3, 7)` star has nine negative directions, so it
receives transfer forms with at most nine; for the growing spectra of a family the stars of `(2, 3, n)` with large `n`
would be the targets. Axioms: `propext`, `Classical.choice`, `Quot.sound` only.

**The stars of `(2, 3, n)` for every `n`** (2026-11-18; Tom: "Yes, all n"; `TriangleHodge`). A point of a star is its
three arms and its centre (`Arms`); `starBilN n` is the bilinear form of the star of `(2, 3, n)`, for every `n`,
symmetric, its diagonal the star's form (`starBilN_self`), nonnegative where the centre is zero
(`starBilN_nonneg_of_centre`). `hodgeHyp_of_oneNeg`: a symmetric form nonnegative on the kernel of a linear functional
and negative on one class `H` has the Hodge hypothesis with `H` after a change of sign (split `D` into a multiple of `H`
and a part with centre zero). So for `n > 6` every class of negative square of the star is an ample class
(`starN_hodgeHyp`), and a class of negative square exists exactly when `n > 6` (`starN_neg_iff`; the marks have square
`excess n / π`, `starBilN_marks`). An isometry of the transfer form into minus the star of `(2, 3, m)`, `m > 6`, sending
the top state to a class of negative square, gives the transfer form's index (`hasIndex_of_starN`), and along the family
the door `jointExistenceWithGap_of_starIsometry : FamilyStarIsometry → FamilyPeriodDefect → JointExistenceWithGap`
(through `familyHodge_of_familyStarIsometry`). The rung can grow with the spectra. The converse (Tom: "Yes, prove it"):
the index gives such an isometry (`starIsometry_of_hasIndex`), into the star of `(2, 3, 2N + 7)`, `N` the number of
states. The vertices of the long arm pair as the Cartan matrix of a path (`starBilN_eArm`), and the marks pair to zero
with each of them (`starBilN_marks_eArm`: harmonic along the arm). So the top state goes to `t ·` marks with
`t = √((1 − κ)/(−excess/π))`, and each other state `i` to `√((κ − μᵢ)/2)` times the vertex `2·(index of i)` of the long
arm, the gap giving `κ − μᵢ ≥ 0`; these images are pairwise orthogonal with the right squares. Hence
`hasIndex_iff_starIsometry` and `familyStarIsometry_iff_familyHodge`: the star door is exactly line A's input, with a
target of every size. `FamilyHodge` stays open.

**What it does not do.** Nothing here is about gauge fields or a step on `WordLossContraction`. The compression proved
is of lattice vectors; the holonomy's compression of a word (`WordHalfStep.hol_halfStepF`) is a different one, and
the two are not joined. The 600-cell's letters are traces; the operator statement needs the 120 units to be a group,
not proved here. The appendix's particle assignments (Lisi's model) are not used.

Checked 2026-11-18: the three files compiled alone with `lake env lean -o`, no errors, no `sorry`; `#print axioms`
(`scratch_e8_appendix/axioms.out`) gives only `propext`, `Classical.choice`, `Quot.sound`; the same for the fifteen statements of the paper's projection and of Pascal's triangle, added the same day (`E8Names`, `H4Fold` and `E8Paths` recompiled alone).

**The eight rings of thirty, and the fold as a golden eigenspace** (`PetrieRings`, 2026-11-20; Tom: "should be the petrie projection in …E8toH4fold.pdf and … charpoly", "deploy … an opus on the either rings of 30"; an Opus agent's module, checked here: single-file check clean at 11.0 GB, axioms within the standard three, `scratch_petrie/verify_main.out`, `verify_axioms.out`). On the icosians `C x = −a x b`, with `a`, `b` unit icosians of orders 5 and 3 from the big shell (`aU`, `bU`, `units_ab`; found by `scratch_petrie/find.sage`); in the paper's simple-root coordinates it is the integer matrix `cox`, with `C¹⁵ = −1`, `C³⁰ = 1`, order exactly 30 and characteristic polynomial `Φ₃₀ = X⁸ + X⁷ − X⁵ − X⁴ − X³ + X + 1` (`cox_pow_fifteen`, `cox_pow_thirty`, `orderOf_cox`, `cox_charpoly`, the argument of rh-lean's `E8Arithmetic`, `scratch_petrie/pin.diff`); it keeps the Gram matrix of the simple roots and maps the 240 roots of `H4Fold.rootRows` to roots (`cox_isometry`, `act_roots`). **`eight_rings`**, **`root_orbit`**: the 240 roots are eight lists of thirty, no root twice, each list one orbit of `C` with minimal period 30, which `H4Fold` had left to the browser. **The join:** under the fold `C` is `x ↦ −a x b` (`fold_cox`), `C⁶` is left multiplication by `a` and `C¹⁰` right multiplication by `b`, and `G = C⁶ + C²⁴` is the icosian step `Ico.down` (`fold_gold`), with `G² + G − 1 = 0`; so `G` is multiplication by `ϕ` on the fold's coordinates and by `−φ` on the twin's (`gold_fold_coord`, `gold_twin_coord`). **The exponents:** an eigenvector of `C` for `e^{2πim/30}` lies in the fold when `m ≡ ±1 mod 5` (`1, 11, 19, 29`) and in the twin when `m ≡ ±2 mod 5` (`7, 13, 17, 23`) (`eigen_split`, `exponent_split`). Not proved: that `C` is a product of eight simple reflections; and the picture of Fig. 1 itself — by `scratch_petrie/plane.sage` (floats) the plane of eq. (3) is not invariant under this `C`, only under `C³`, another lattice element with the same characteristic polynomial turns it by `2π/30`, and the roots have eight squared radii there; an exact proof needs `ℚ(cos(π/30))`, of degree 8. Nothing here is on a route to the terminal.

**The `ℤ/2` of `SO(3) × ℤ/2` is a codeword of the Hamming code, not the sheet bit of `E₈` over `D₈`** (`SheetBit`, 2026-11-20; Tom: "yes that's the same z2, deploy an opus on that"; an Opus agent's module, recompiled here: no error, no warning, axioms within the standard three, `scratch_sheetbit/verify_main.out`, `verify_axioms.out`). The reading put to Tom, that the component bit of the gauge group is the sheet bit `E₈/D₈`, is false in that form; the true statement is proved. **`sectorTwist_codewordSign`:** reading the seven coordinates of `U(7)` as the seven imaginary units of `E8Block.Oct`, the generator `z₂` of the `ℤ/2` (`mat₂ z₂ * E = −E`, off the identity component) is the Cayley–Dickson sign `x + yℓ ↦ x − yℓ` (`csign`), an automorphism of `Oct.mul`; the block `E` is the diagonal of the word `genWord7`, the complement of the Fano line `[0, 1, 2]` (the quaternion line of `ofQ4`, where the `SO(3)` block sits), of weight four, the `4` of `4β/7`; extended by its parity digit it is the word `15` of the `[8, 4, 4]` code of `E8Names.hamming_code`; the sign change by that word maps the 240 roots to roots and keeps the sheet of every root. **`sectorTwist_not_sheet`:** on roots the sheet bit is `isHalf`, no sign change of axes moves a root between `D₈` and `D₈ + spinor` (`sheetBit_flip`), and the parity digit of the gauge codeword is `0`. So the shared structure is the code: the gauge bit is a codeword, the sheet is the parity digit. The identification depends on the octonion: under `G2Group.phi` (lines `{i, i+1, i+3}`) the same matrix is not an automorphism (`not_pres_z₂`). For the sector split of `SectorProduct` to be the two-sheet split, a map carrying fields to points of `E₈` on which the twist acts as translation by a spinor would be needed; there is none in the project. Not on a route to the terminal.

**The braid ladder on `E₈`: `G^{2n} + G^{−2n} = 2, 3, 7, 18, 47, …`, and `G⁴` is `φ⁻⁴` on the fold** (`BraidLadder`, 2026-11-20; Tom: "its just just pure phi^-4 it could within a certain window dimensions be Phi^n its the identiyf we have a lean in RHclose", "Yes, braid ladder"; receipt `scratch_braid/axioms.out`, standard axioms). The identity is the thesis's, rh-lean `intake/raw/thesis_rh/lean_rh_final/RHClose/verification/September21BraidLadder.lean` (other pin): `uₙ = φ^{2n} + φ^{−2n}`, `uₙ₊₂ = 3uₙ₊₁ − uₙ`, `3 = φ² + φ⁻²`, `7 = φ⁴ + φ⁻⁴`. Here: `braid` (the integers, `braid_values`), and in any ring two elements with `a + b = 3`, `ab = ba = 1` have `aⁿ + bⁿ = braid n` (`pow_add_pow_eq_braid`). On `E₈`, from `PetrieRings.gold_golden`: `G(G + 1) = 1` (`gold_mul_inv`), so `G⁻¹ = G + 1`; **`gold_ladder`**: `G^{2n} + (G + 1)^{2n} = braid n` as a scalar matrix for every `n`; `gold_two` (`G² + G⁻² = 3`), **`gold_four`** (`G⁴ + G⁻⁴ = 7`). On the numbers: `phi_ladder`, **`phi_four`** (`ϕ⁴ + φ⁴ = 7`), `ϕ_pow_four`. Under the fold: `Gᵏ` is multiplication by `ϕᵏ` on the fold's coordinates and by `(−φ)ᵏ` on the twin's (`gold_pow_fold_coord`, `gold_pow_twin_coord`), so two rungs, `G⁴`, squeeze the fold by `φ⁻⁴` and stretch the twin by `φ⁴` (`gold_four_fold_coord`, `gold_four_twin_coord`), the two adding to `7`. Not proved: that the submission's time step or the doubling of its time period acts as a power of `G`; the `7` here and the seven coordinates of `SO(3) × ℤ/2 ⊂ U(7)` are not joined by a theorem. Not on a route to the terminal.

**The braid ladder against the time steps** (`BraidTime`, 2026-11-20; Tom: "deploy an opus to tie the braid ladder to the time step", "might not just be phi-4 it coul dbe phi^-n", "depending on the compression"; an Opus agent's module, recompiled here: no error, no warning, 40 theorems on the standard axioms, `scratch_braidtime/verify_main.out`, `verify_axioms.out`; its notes are `scratch_braidtime/NOTES.md`). **Doubling the time period is the ladder's doubling map.** `braid_double`: `braid (2n) = (braid n)² − 2` (3 → 7 → 47); in the variable `t = s − 2` of `BlockAndCurve`'s ladder value, a pair `x, y` is on rung `m` exactly when `x/y = φ^{±2m}` (`pair_on_rung_iff`) and then on rung `2ᵏm` at the period `2ᵏN` (`pair_rung_iterate`). On their kernel, at every `β ≥ 0` and on every torus with the odd trace positive: the time defect is `log(1 + 2/t)` (`wilson_defect_eq_log`); from `wilson_tick`, `braid m ≤ t(N)` gives `braid (2ᵏm) ≤ t(2ᵏN)` (`wilson_rung_iterate`) and the defect at the period `2ᵏN` is at most `2 ϕ^{2·2ᵏm}` (`wilson_defect_iterate`): the exponent of `φ⁻¹` doubles with the period. The tick is an equality exactly when `O(2N) = O(N)²` (`wilson_tick_eq_iff`), and for a finite spectrum with three positive eigenvalues it is strict (`tick_lt_of_three`): equality is a single pair; on their kernel it is not decided. This is in the time direction on a fixed torus; the door asks the defect at the torus's own period along the family. **The door, a restatement:** `SOBraidRungAt` (the time defect of `SO(3) ⊕ 1₄` counted in rungs, `m ≥ c·period`) gives `SO3Defect.SOTimeDefectAt` with `Δ = 2c log φ` and the terminal at `SO(3) × ℤ/2` (`soTimeDefectAt_of_braidRung`, `jointExistenceWithGapAt₂_of_braidRung`); it is the same input in other units, open. **A side fact about the class walk at 167, not where the tie is** (Tom, same day, on being told the tie was found there: "ITS NOT AT 167", "167 is a level of the photonic vaccume stablity"; pointing the agent at level 167 was my choice): on the flip-odd plane, with `B = (q + 1)P`, `q = 2, 3`: `(ϕ + φ) Bⁿu = ϕⁿ(Bu + φu) + (−φ)ⁿ(ϕu − Bu)` (`walk167_two_closed`, `walk167_three_closed`) and `B^{m+4n}u + B^m u = braid n · B^{m+2n}u` (`walk167_two_braid`, `walk167_three_braid`), for every `n`; `golden_lt_ramanujan`. **Compression.** A loss contraction by `φ⁻ⁿ` over a step `s` is a compression rate with `Δs = n log φ` (`golden_contraction_iff_compression`), and the open statement is equivalent to its golden form with some real `n` (`goldenWordLossContraction_iff`): a change of unit. `k` rungs of `G` take `k log φ` nats off each fold coordinate and add them to each twin coordinate (`gold_pow_fold_log`, `gold_pow_twin_log`, `gold_pow_squeeze`). At 167 the compression of the normalised half-step is `log(q + 1) ± log φ` (`compression167_golden`, `compression167_conj`), never an integer number of rungs (`not_rung_of_pole`, since `φʲ` is never an integer `≥ 2`). **Restatement of the gap:** a step contracts by `ϕⁿ` at some time exactly when it has a gap (`exists_golden_iff`); the exponent fixes the unit of time. **Not found:** any map from the states of their transfer, or a sector of it, to the classes at 167, to `E₈` or to the icosians (search in the notes). No theorem pins the compression of their kernel's step to a multiple of `log φ`.

**The cube-invariant gap on a golden rung: the chessboard divides the exponent by 48** (`GoldenCubeGap`, 2026-11-20; Tom: "we have the cheesboard and so much other work that we've done on this proof", "Yes, write it"; single-file check clean, axioms standard, `scratch_goldencube/axioms.out`). `CubeGap` in the ladder's unit, with `BraidTime.ϕ_pow_eq_exp`. `rungFactor n = e^{−n log φ}` is `φ⁻ⁿ` for real `n` (`rungFactor_nat`: `ϕᵏ` at a natural `k`), and `(φ⁻ⁿ)^{1/24} = φ^{−n/24}` (`rungFactor_rpow`). **`golden_word_bound`:** if one step contracts the cube-invariant sector of the selected phase off the vacuum by `φ⁻ⁿ` in norm, then for every future word the square norm off the vacuum after `N` steps is at most `(φ^{−n/24})^N K`: `n/48` rungs a step on the norm, the 48 being the copies of `CubeSchwarz`'s chessboard. **`golden_diagonalDecay`:** decay of every word of the selected phase at the rate `n log φ/(48ℓ)`. `GoldenSelectedCubeGap` is `CubeGap.SelectedCubeGap` (`goldenSelectedCubeGap_iff`: every `κ ∈ (0, 1)` is `φ⁻ⁿ`), with the door `jointExistenceWithGap_of_goldenCubeGap`. It is the existing door in another unit: not weaker than `SelectedCubeGap`, about the selected phase's words (`DiagonalDecay`) and not the mixed state's loss, and it does not say which `n` the cube-invariant sector has, or that it has one. The open input stays the gap of the cube-invariant sector.

**The transfer form adapted to the cube, with the exponent at every step** (`CubeTransfer`, `CubeTransferQuad`, 2026-11-20; Tom: "yeah but its going to change the phi^exponent", "Yes, deploy it"; an Opus agent's modules, recompiled here in order: no error, no warning, 31 statements within the standard axioms, `scratch_cubetransfer/verify_status.out`, `verify_axioms.out`; its notes are `scratch_cubetransfer/NOTES.md`). **The construction.** A projection `P` (self-adjoint, idempotent) commuting with the quadrature matrix `H` and the insertion `A` splits the pair into the blocks `HP, AP` and `H(1 − P), A(1 − P)`; each is diagonalised separately and the spectrum is their union with one top; the traces and the pairs are unchanged (`Proj.trace_blocks_pow`, `trace_blocks_pair`), so `CubeQuad.toCubeRep` is a `CubeBridge.CubeRep` labelled by the top's block, with reach because the weights between the blocks vanish. The average of a finite group acting on the indices is such a projection (`avgProj`); a labelled state with nonzero eigenvalue has an eigenvector fixed by every move (`fixed_of_labelled`), and if the vacuum is in the `P`-block the labels are exactly that block (`labelled_iff`). The thermal half has line A's bound (`CubeQuad.thermal_sq_le`, `CubeChess.thermal_le`). **The door.** `jointExistenceWithGap_of_cubeTransfer` (`FamilyCubeTransferGap`), through `CubeBridge.jointExistenceWithGap_of_cubeSliceGap`; line A's input gives it with `P = 1` (`ratio_of_sliceRatio`, `cubeTransferGapAt_of_startAt`); with `P` the average over the 48 moves it asks the ratio on the cube-fixed states only, the other sectors being free to be degenerate with the vacuum. **The obstruction, got round for any finite group of continuous measure-preserving moves** (`CubeTransferQuad`): the symmetrised quadrature has indices `Γ × Fin N`, tag `g • tᵢ`, weight `mᵢ/|Γ|`; the group permutes its indices and fixes the matrix of an invariant kernel (`symSample_move`), their `learns` theorem holds for it (`symSample_learns`: the traces converge to `closed μ k`), and `symProj` is the matching projection. **The exponent, `κ = φ⁻ⁿ`:** a ratio `φ^{−na}` per lattice step gives `LatticeCubeGapAbove` at time one with `φ⁻ⁿ` (`latticeCubeGapAbove_golden`), `GapAboveOn` at `½` with `φ⁻ⁿ` (`gapAboveOn_golden`), `CubeGap` at `½` with `φ^{−n/2}` (`cubeGap_golden`), every word at `φ^{−n/48}` per half unit on the square norm (`word_golden`), and `DiagonalDecay` at `n log φ/48` (`diagonalDecay_golden`). **Open:** the `LatticeCubeChess` objects whose projection is `symProj` of the 48 spatial signed permutations, which need those moves acting on their slice space `Leaf G timeAxis n` preserving `trans n G timeAxis`, `heat` and the orbit slab's pulse invariant under them, and `brickChess` rebuilt on `symMat`; that the vacuum lies in the cube-fixed block (Perron–Frobenius); and the ratio on the cube-fixed states along the family, which is the open mathematics.

**The cube route as a skeleton with named `sorry`s, and two of its steps filled** (`CubeSkeleton`, imported by nothing; `CubeAction`, `CubeInvariance`, `CubeVacuum`; 2026-11-20; Tom: "do you thihnk we can solve this now with sorries andn then just try and fill them", "Yes, write it", "deploy an opus on the fillable sorries"; an Opus agent's modules, recompiled here in order: the three proof modules with no error, no warning and no `sorry`, the skeleton with exactly five `sorry` warnings; `scratch_cubeskeleton/verify_status.out`, `verify_axioms.out`, `NOTES.md`). **Filled.** The cube group (`cubeGroup`, the 48 spatial signed permutations) acts on their slice space `Leaf G timeAxis n` through their `pull`, continuously and preserving `trans n G timeAxis` (`CubeAction`: `leafMove`, `leafMove_one`, `leafMove_mul`, `leafMove_continuous`, `leafMove_measurePreserving`, `cubeAct`). The vacuum lies in the cube-fixed block (`CubeVacuum.vacuum_fixed`: the entrywise modulus of a top eigenvector, averaged over the group; it needs only `P = avgMat` and `P H = H P`). **Reduced.** `heat` is invariant under the cube once the spatial plaquette sum and the time plaquettes are (`CubeInvariance`: `threadMove`, `threadMove_measurePreserving`, `heat_of_invariant`). **The five `sorry`s of `CubeSkeleton`.** Fillable: `potential_cubeSmul`, `transition_cubeSmul` (the cube permutes the faces with orientations; `price_conj`, `price_inv`), `cubeChess_exists` (cube-adapted `LatticeCubeChess` objects, `CubeAdapted`: `P = avgMat`, invariant real nonnegative entries, leaf tags moved by the cube; needs `brickChess` on `symMat`, a cube-covariant quarter slab for the orbit tests, the pulse invariant). Open: `periodDefect_connected` (line A's thermal input, `ChessRoute.FamilyPeriodDefect` at connected groups) and `a1gRatio_connected` (for some `n > 0`, on every cube-adapted form the cube-fixed block's eigenvalues other than the top are at most `φ^{−na}` times the top: the gap). **The assembly, proved from them:** `cubeTransferGapFamily_of_steps`, `jointExistenceWithGapConnected_of_cube` (the terminal at connected groups), `word_bound_half` (`φ^{−n/48}` per half unit on the square norm), `word_bound_unit` (`φ^{−n/24}` per unit: two half steps, `rungFactor_48_sq`), `decay_rate` (`n log φ/48`); `sorryAx` enters only through the named steps. The steps are stated for connected groups: at `SO(3) × ℤ/2` the eight slice vacua in four cube orbits make the two open ones expected false, but the record has no refutation (the time defect is bounded only from above by the cubic doubling defect).

**The skeleton, second pass: three `sorry`s left** (`CubePlaquettes`, `CubeChessSym`, `CubeSlab`, 2026-11-20; the same agent, recompiled here in dependency order with `CubeAction`, `CubeInvariance`, `CubeVacuum`: six proof modules with no error, no warning and no `sorry`, `CubeSkeleton` with exactly three `sorry` warnings; `scratch_cubeskeleton/verify2_status.out`, `verify2_axioms*.out`). **Filled.** The spatial plaquette sum and the time plaquettes are invariant under the cube (`CubePlaquettes.potential_cubeSmul`, through their `Slice.raw_cost` and `Face.send_price` with `leaves_pull_chain` and `send_spatialFace`; `transition_cubeSmul`, tile by tile, `price_connect_move`: on an unflipped direction the moved plaquette is the one at the image tile, on a flipped one a conjugate of its inverse), so `heat` is invariant under the cube outright (`heat_cubeAct`, no `sorryAx`). Their `brickChess` rebuilt on the symmetrised quadrature with `symProj` as the projection, returning a `CubeChess` with a proof that it is `CubeAdapted`, for any quarter slab whose kernel is cube-invariant (`CubeChessSym`: `symMat_learns` and the trace limits, `heat_real_nonneg`, **`symChess`**, `cubeRecast`, `adapted_cubeRecast`; `CubeAdapted` moved there unchanged). A symbol invariant under the cube gives an invariant pulse (`CubeSlab`: `seqMove`, `weightFrame_move`, `linksMove_measurePreserving`, **`pulse_invariant`**). `cubeChess_exists` is now proved from the one remaining construction step. **The three `sorry`s of `CubeSkeleton`.** Fillable: `orbitSlab_symbol` (their quarter slab for `orbitTests W`, with the `quarterSlab` equalities, chosen with a symbol invariant under `seqMove`; needs the orbit insertion invariant under their lattice pull-back by the cube, from `LatticeFamily.oriented`, at lattices where the supports of the tests stay away from the seam of the torus, and the slab of `SlabPairs.slabPairs` read off that insertion). Open: `periodDefect_connected` (line A's thermal input at connected groups) and `a1gRatio_connected` (`n` rungs on the cube-fixed block: the gap). Nothing in the fills changed what the open steps ask, and nothing in the fillable steps turned out false.

**The skeleton, third pass: the quarter slab's symbol reduced to one covariance** (`CubeOrbitSlab`, 2026-11-20; Tom: "Quarter slab is half step"; the same agent, recompiled here: `CubeOrbitSlab` with no error, no warning and no `sorry`, `CubeSkeleton` with exactly three `sorry` warnings; `scratch_cubeskeleton/verify3_status.out`, `verify3_axioms_stage4.out`). `quarterSlab_comb` is their `ChessRoute.quarterSlab` keeping the identity `comb = D.value 0` it discards; their slab comes from `Time.selects`, so its symbol is `comb ∘ chain ∘ fill 0` (`symbol_eq`); moving a sequence by the cube is their `pull` on the filled lattice (`chain_fill_seqMove`); so the symbol is cube-invariant once `comb` is (`symbol_invariant_of_comb`, `orbitSlab_symbol_of_comb`), and `comb` is once each moved test's insertion is the insertion on the pulled-back lattice, by reindexing the 48 images (`orbitComb_of_stem`). `orbitSlab_symbol` and `cubeChess_exists` are proved from that. **`quarterSlab_halves`:** the slab and its reflection fill half the time period (`2·(2·width) = n`), the free propagation with the two shifts the other half: the quarter slab is one half of the reflected pair. Its width is a quarter period of lattice steps, which is not `TimeDefectRoute.half` (the transfer time `½`); the pair's unit shift is `half + half`. **The three `sorry`s of `CubeSkeleton` now:** fillable, `stem_moveTest` (`stem C (moveTest h W) U = stem C W (pull h 0 U)` at large lattices; needs their `Family.rotated` as in `LatticeFamily.oriented`, the reindexing of the sites in `Banks.stem`, and `C.S.place` with `ZMod.valMinAbs` commuting with the cube off the seam, the tests vanishing on the seam at large volume); open, `periodDefect_connected` and `a1gRatio_connected`. None of the half-step lemmas of `DiagonalPositivity`, `CubeCluster`, `CubeSchwarz` was needed: the covariance used is their lattice `pull`.

**The skeleton, fourth pass: every construction step proved, two open `sorry`s left** (`CubeStem`, `CubeDefect`, 2026-11-20; Tom: "Reduce and fill"; the same agent, recompiled here: both modules with no error, no warning and no `sorry`, `CubeSkeleton` with exactly two `sorry` warnings; `scratch_cubeskeleton/verify4_status.out`, `verify4_axioms.out`). **Filled:** `stem_moveTest` (`CubeStem`: `neg_seam`, `seam_coord`, `place_act`, `weightValue_move`, `stem_move`, `stem_moveTest_of`). Off the seam a cube move commutes with their cell map (`C.S.place`, through `Signed.ortho_move` and `ZMod.valMinAbs_neg_of_ne_half`), the observables move as `Family.rotated` says and the sum over the sites is reindexed; a cell on the seam has a coordinate at the radius, so it lies outside their box, and at large volume the tests are supported inside it. So `stem_moveTest`, `orbitSlab_symbol`, `cubeChess_exists`, `heat_cubeAct`, `vacuum_fixed` have no `sorryAx`: the cube's action, the invariance of their kernel, the cube-adapted chessboard forms and the vacuum in the cube-fixed block are theorems. **The two `sorry`s, both open:** `periodDefect_connected` (line A's thermal input: the time defect at the torus's own period vanishes along the families of connected groups, no rate asked) and `a1gRatio_connected` (`n` rungs on the cube-fixed block: the gap). **On reducing them.** For the first, a sufficient condition is proved, the block start along one family (`CubeDefect.BlockStartAt`, `periodDefect_le_of_blockStartAt`: `periodDefect ≤ e^{−Δ·period}`); the agent had put it in the skeleton as the open step and it was put back here to the weaker statement, because the block start is line A's start and in its all-group form gives the terminal by itself (`ChessBound.jointExistenceWithGap_of_blockStart`), which would make the second step superfluous. For the second no reduction was found: `heat` is strictly positive, so at each lattice and quadrature level the ratio is below one, but that gives no bound uniform along the quadrature and the family; one scale with the tick needs the traces of the cube-fixed block as limits of named `A₁g` partition functions (the cube-averaged twisted traces `(1/48) Σ_g tr(H^N M_g)`), a twisted `symSample_learns` that is not built; and the two steps cannot be merged, the first being about every sector of the spectrum and the second about the cube-fixed block only. Neither step was found false or provable.

**The twisted learns, and the gap step reduced to the A₁g partition functions** (`CubeTwistTrace`, `CubeA1g`, and the twisted limits in `CubeChessSym`; 2026-11-20; Tom: "deploy an opus on the twisted symSample_learns"; the same agent, recompiled here in dependency order: `CubeTwistTrace`, `CubeChessSym`, `CubeSlab`, `CubeOrbitSlab`, `CubeStem`, `CubeDefect`, `CubeA1g` with no error, no warning and no `sorry`, `CubeSkeleton` with exactly two `sorry` warnings; `scratch_cubetwist/verify_status.out`, `verify_axioms.out`). **The twisted learns is a corollary of the untwisted one.** On the symmetrised quadrature the weights depend only on the tile, not on the group element, so a move of the indices is a move of the kernel's second argument: `symMat k · M_f = symMat (twistK f k)`, `twistK f k a b = k a (f • b)`, on the nose (`symMat_mul_moveMat`). Hence `tr((symMat T)^{m+1} M_f)` tends to the cyclic integral of `m` copies of `T` and one copy closed through the move (`symMat_twist_tendsto`), and `tr((symMat T)^{m+1} avgMat)` to the average over the group (`symMat_avg_tendsto`). **The named objects.** `twistZ β g N`: the cyclic integral over their slice measure of `N − 1` copies of `heat` and one copy closed through the cube move `g`, the trace of `heat^N` composed with the move, with no quadrature in it; at `g = 1` it is their `closed` of `N` copies of `heat`, the Wilson partition function at time period `N` (`twistZ_one`). `ZA β N = (1/48) Σ_g twistZ β g N`: the A₁g partition function. The traces of the cube-fixed block of a cube-adapted form are `re tr(Hᴺ P)` (`blockTrace_eq`) and tend to `re ZA(N)` (`blockTrace_tendsto`). For that, `CubeAdapted` has one more clause, the limit of the cube-fixed traces; the symmetrised forms supply it (`symHeat_avg_tendsto`), so `cubeChess_exists` still has no `sorryAx`, and the clause makes the gap step a statement about fewer forms. **The reduction.** At one quadrature level, with the top in the fixed block (`vacuum_fixed`) and `s_M = Σ_a λ(true, a)^M`: `s_N² − s_{2N} ≥ 2 λ₀ᴺ λ_aᴺ` (cross terms of nonnegative numbers) and `s_{2N} ≤ λ₀ᴺ s_N`, so `(s_N² − s_{2N}) s_N² < 2ρᴺ s_{2N}²` gives `λ_a/λ₀ ≤ ρ` for every other state of the block (`ratio_of_traces`). (The form first proposed here, `2(λ_a/λ₀)ᴺ ≤ (s_N² − s_{2N})/s_{2N}`, divided by `λ₀^{2N} ≤ s_{2N}` in the wrong direction; the agent found it and proved the form above.) Passing to the limit of the quadratures: the **A₁g rung** `A1gRungAt C o` (a rate `n > 0` such that at all large lattices there is one time period `N > 0` with `(ZA(N)² − ZA(2N)) ZA(N)² < 2 φ^{−n a N} ZA(2N)²`) gives the ratio on the cube-fixed block of every cube-adapted form with the same `n` (`a1gRatio_of_rung`). **The skeleton rewired here.** The open gap step is now `a1gRung_connected : A1gRungAt C o` (at simple connected groups and the families their construction returns), a statement with no quadrature level, no eigenvalue and no test; `a1gRatio_connected` is a theorem from it, and the assembly, the terminal for connected groups and the exponents (`φ^{−n/48}` per half unit, `φ^{−n/24}` per unit on the square norm) are unchanged. The skeleton still has exactly two `sorry`s, `periodDefect_connected` and `a1gRung_connected`. **What the new open step is.** Sufficient for the ratio. The converse holds up to an arbitrarily small loss in `n` when the block spectra tend to the spectrum of a trace-class operator (then `(ZA(N)² − ZA(2N)) ZA(N)²/(2 ZA(2N)²)` is about `Σ_{a≠0} (λ_a/λ₀)ᴺ`, below `ρᴺ` at large `N` when the second ratio is below `ρ`); that is not in Lean. One period suffices, so the doubling of `BraidTime` is not used. **Not proved:** `twistZ` real and nonnegative (the statement uses real parts), `twistZ g ≤ twistZ 1`, `twistZ` constant on the conjugacy classes of the cube, and its identification with a Wilson partition function on the lattice glued through `g` (not attempted; whether their library has such a lattice was not checked); no bound on `ZA` is proved here.

**The A₁g rung against the full partition functions: the cube route asks no more than line A's period rate** (`CubeA1gFull`, 2026-11-20; Tom: "deploy an opus on a1gRung_connected"; the same agent's first pass on the open step, recompiled here: no error, no warning, no `sorry`, every theorem on `[propext, Classical.choice, Quot.sound]`; `scratch_cubea1g/verify_status.out`, `verify_axioms.out`). `heatQuad`: the symmetrised quadrature of `heat` alone as a `CubeQuad` with the cube projection, carrying the limits of its fixed-block traces and the vacuum in the fixed block. At one quadrature level the fixed block is a sub-block of the full spectrum with the same top, so `s_N² − s_{2N} ≤ Z_N² − Z_{2N}`, `s_N ≤ Z_N`, `s_{2N} ≤ s_N²` and `Z_{2N}⁴ ≤ s_{2N}² Z_N⁴` (`level_cross`, `level_dom`); in the limit, **`ZA_facts`** (real parts, `Z` their `periodZ`): `ZA(N)² − ZA(2N) ≤ Z(N)² − Z(2N)`, `ZA(N) ≤ Z(N)`, `ZA(2N) ≤ ZA(N)²`, `Z(2N)⁴ ≤ ZA(2N)² Z(N)⁴`, `0 < ZA(N)`. Hence at one lattice `(Z_N² − Z_{2N}) Z_N⁶ < 2ρᴺ Z_{2N}⁴` gives the rung inequality (`rung_of_full`), as does `(e^D − 1) e^{3D} < 2ρᴺ` on the full time defect `D = SliceDoubling.defect β N` (`rung_of_defect`), and line A's period rate at one family, `periodDefect ≤ e^{−Δ·period}`, gives `A1gRungAt C o` with `n = Δ/(2 log φ)` at the torus's own period (`a1gRungAt_of_periodRate`) and with it both open steps of the skeleton (`steps_of_periodRate`). **What it is:** a sufficient condition from a stronger hypothesis. The period rate controls every sector with a rate, the rung only the cube-fixed one, so this shows the cube route asks no more than line A and does not weaken the open step; the skeleton's two `sorry`s are kept as they are (merging them into the period rate was proposed by the agent and not taken, for the reason the block start was not taken). **Not done in this pass:** `twistZ g ≤ twistZ 1`, `Z/48 ≤ ZA`, `twistZ` constant on conjugacy classes, `ZA` real; the braid form and the tick on `ZA`; reductions to weaker inputs. Two further agents were started on those. **The pointwise statement was already in the tree** (Tom, 2026-11-20: "we have pointwise"): `OpeningSize` (row A4‴) proves, with no hypothesis, that every quadrature matrix of `heat` has non-top over top at most `ratioR = 1 − e^{−2β·#links}` (`sample_eigenvalue_le`, `slice_spectrum_ratio`) and `defect(N) ≤ 2e^{2βE}·ratioR^{N−1}` (`defect_le_explicit`); with `rung_of_defect` that is the rung inequality at each single lattice, at the rate `−log ratioR` per step, which tends to zero with the volume. The agent's report that only a quadratic-form gap existed was wrong, and the brief written from it asked for a proof of what `OpeningSize` has; the brief was corrected while the agent ran. So the open content of `A1gRungAt` is exactly the uniformity of the rate along the family.

**Around the A₁g rung: pointwise with no hypothesis, the defect and its tick, the braid ladder** (`CubeA1gPointwise`, `CubeA1gDefect`, `CubeA1gBraid`, 2026-11-20; Tom: "deploy an opus on a1gRung_connected", "we have pointwise"; a fresh Opus agent, recompiled here: the three modules with no error, no warning and no `sorry`, 22 theorems checked with no `sorryAx`; `scratch_a1gbraid/verify_status.out`, `verify_axioms.out`). None of it weakens the open step; it says exactly what the open step is. **Pointwise.** `OpeningSize.defect_le_explicit` (`defect(N) ≤ 2e^{2βE} ratioR^{N−1}`, `ratioR = 1 − e^{−2β·#links}`, no hypothesis) with `rung_of_defect`: for every `β ≥ 0`, every slice and every `ρ` with `ratioR < ρ < 1` there is `N₀` such that the inequality of `A1gRungAt` holds at every period `N ≥ N₀` (`rung_pointwise`); for every spacing there are `n > 0` and `N` with the inequality at `ρ = φ^{−n a}` (`rung_pointwise_rate`); along any family, at every lattice (`rung_at_each_lattice`). The per-lattice rate is `−log ratioR` per time step and tends to zero with the volume. **So `A1gRungAt C o` asks one thing beyond what is proved: that `n` can be chosen uniformly along the family.** **The A₁g defect.** `DA β N = 2 log ZA(N) − log ZA(2N)` (real parts), `DA ≥ 0`, `e^{DA} = ZA(N)²/ZA(2N)`; at one lattice and one period the inequality of `A1gRungAt` holds iff `(e^{DA} − 1) e^{DA} < 2ρᴺ` (`rung_iff_DA`), and `A1gRungAt C o` is the same statement with `DA` (`a1gRungAt_iff_DA`; the definition is unchanged). **The tick.** At each quadrature level of `heatQuad` the cube-fixed block is a finite spectrum with its top (`blockSpectrum`), so the doubling recursion of `TraceConcentration` holds on it and passes to the limit: `DA(N) ≤ 1/4 → DA(2N) ≤ 4 DA(N)²` (`DA_double_le`; `p_double_le_third` is the recursion with threshold `1/3`, so that a limit at most `1/4` is below the threshold at late levels), `DA(2ᵏN) ≤ (4 DA(N))^{2ᵏ}/4` (`DA_pow_two_le`, `DA_pow_two_le_exp`). The rate this gives, `log(1/(4 DA(N)))/N` per step along the periods `2ᵏN`, is measured from one period at one lattice; it is not a uniform physical rate. Against the full defect `D`: `e^{DA} ≤ e^{2D} − e^D + 1`, and `D ≤ 1/8 → DA ≤ 2D` (`exp_DA_le`, `DA_le_two_mul`). **On the ladder.** Two levels `λ₀, λ₁ > 0`, exactly: `(s_N² − s_{2N})/2 = λ₀ᴺλ₁ᴺ` (`pair_odd`), `u_N = s_N √(2/(s_N² − s_{2N})) = x + x⁻¹` with `x = (λ₁/λ₀)^{N/2}` (`pair_u`), `u_{2N} = u_N² − 2` (`pair_u_double`), and `u_N = braid m` iff the ratio over the period is `φ^{4m}` or `φ^{−4m}` (`pair_u_on_rung_iff`). (The brief said "on rung `m` iff `(λ₁/λ₀)^{N/2} = φ^{−2m}`": right for `u`; `BraidTime.pair_on_rung_iff` is in the variable `t = u² − 2`, where rung `m` is the ratio `φ^{±2m}`, so `u_N = braid m` iff `t_N = braid (2m)`.) A general block: with `OA = (ZA(N)² − ZA(2N))/2`, `sA = ZA(N)²/OA`, `uA = √sA`: `OA(2N) ≤ OA(N)²` (`OA_double_le`), `(sA(N) − 2)² ≤ sA(2N)` (`tickA`), `uA(N)² − 2 ≤ uA(2N)` (`uA_double_ge`): the doubling map is an inequality in one direction, an equality only for two levels; `braid m ≤ sA(N) − 2` gives `braid (2ᵏm) ≤ sA(2ᵏN) − 2` (`rungA_iterate`). The quantity of `A1gRungAt` is `2s/(s − 2)² = 2u²/(u² − 2)²` (`rung_quantity_eq`, `rung_iff_ladder`, `rung_iff_u`); `braid m ≤ sA − 2` and `2ϕ^{2m} < ρᴺ` give the inequality (`rung_of_ladder`), and conversely the inequality at `ρ = φ^{−kA}` gives `braid m ≤ sA − 2` for every `m` with `2m + 2 ≤ kAN` (`ladder_of_rung`). **So a rung of rate `n` at period `N` sits between ladder indices `n·aN/2 − 1` and `n·aN/2 + 1`: `n/2` braid rungs per unit of physical time on the A₁g pair** (the words then fall by `φ^{−n/48}` per half unit and `φ^{−n/24}` per unit on the square norm, `CubeSkeleton.word_bound_half`, `word_bound_unit`). Along a family: `A1gLadderAt C o` (a constant `c > 0` with, at all large lattices, a period `N` and an index `m ≥ c·aN + 1` with `braid m ≤ sA(N) − 2`) gives `A1gRungAt C o` with `n = 2c` (`a1gRungAt_of_ladder`), and `A1gRungAt` gives the near-converse (`ladder_of_a1gRungAt`, with the case `OA = 0` apart): the open step restated on the ladder, not weakened. **Not proved:** the optional direct bound on the A₁g block ratio from `sample_eigenvalue_le`; `twistZ` real, nonnegative, constant on conjugacy classes; the uniformity of `n`, which is the open step.

**Reductions of the A₁g rung tried: none weaker** (`CubeA1gLevels`, `CubeA1gMixing`, `CubeA1gTwistRatio`, 2026-11-20; a second fresh Opus agent, recompiled here: no error, no `sorry`, 16 theorems checked with no `sorryAx`; four linter warnings left as they are, one unused hypothesis name in `rungAt_carry` and three unused section variables in `CubeA1gTwistRatio`; `scratch_a1glevels/verify_status.out`). *(d) The levels:* a lattice of the family is (cutoff, volume) and their filter needs a quadrant, so a carry is needed in both directions; `RungAt C x n`, `rungAt_mono`, `CutoffCarry`, `VolumeCarry`, `a1gRungAt_of_carry`: the rung at one lattice and the two carries with losses of positive product give `A1gRungAt`, at the rate `c'·c·n₀`. Sufficient, not weaker: the pointwise start is free but its rate is exponentially small in the volume, so the carries must preserve it. The agent found no comparison of `ZA` or `twistZ` between consecutive lattices in their library or ours (their renormalisation group reaches partition functions only through `History.partition_eq`, the untwisted cubic torus at its own period); that is its reading of the headers and was not checked here. *(e) The asymptotic-freedom door on the block:* `cubeFixedDefect` (the same quantity as `CubeA1gDefect.DA` at the cube's own period, defined a second time), `cubeFixedDefect_le_two`, `A1gTimeMixingAt`, `a1gTimeMixingAt_of_pinned` (`PinnedMixingAt g X K → A1gTimeMixingAt g X (4K)`), `a1gRungAt_of_a1gMixing`: an `A₁g`-only mixing estimate with line A's mixing length gives the rung; it asks no more than line A's per-group door, is still stronger than the rung, and does not give the thermal step. *(b) The twisted ratios:* `ZA_re_eq_mul_ratio` (`re ZA(N) = re Z(N) · |Γ|⁻¹ Σ_g re(twistZ g N / twistZ 1 N)`: the ratios are the `A₁g` share of the trace), and at the level of finite matrices with index maps `twTr_dbl`, `ratio_dbl`, `rung_fails_dbl`, `no_ratio_criterion`: tensoring with `diag(1, t)` on a factor the cube does not move leaves every ratio unchanged and fails the rung for `ρ ≤ t`, so no condition on the ratios alone gives the rung (positive semidefiniteness of the tensored matrix and its being Wilson data are not proved). *(c), (f), (g), read only:* the 48-copy chessboard is in the limit theory and gives nothing on `ZA`; the weakest statement in the chain that gives the terminal is the cube-invariant gap of the limit (`LatticeCubeGapAbove`, `MixedCubeGap`), the rung and the thermal step being lattice conditions sufficient for it; no refutation at `SO(3) × ℤ/2` was attempted.

**The count gives the rate: a code's minimum distance is the exponent of the rung** (`CubeA1gCount`, 2026-11-20, written in the main session; Tom: "you do it"; "even, odd counting the golay, hamming code did you look or think abotut coinflips"; "we have the code words and leter here"; no error, no warning, no `sorry`, 14 theorems with no `sorryAx`; `scratch_a1gcount/check1.out`, `axioms.out`). The record has the sign and the count of the even and the odd trace as theorems and the magnitude as the open input ("The even and the odd trace: sign, count, magnitude" in `PLAN.md`); the code words and the letters are in `LetterBits`, `CellCode`, `E8Names`, `GolayCode`. This file is the magnitude **if** the block is counted. *The hypothesis* (`EnumeratorAt`, `A1gEnumeratorAt C o d`): at all large lattices `ZA(N) = λᴺ Σ_{k ≤ M} c_k (φ^{−a})^{kN}` at every period, with counts `c_k ∈ ℕ`, one word of weight `0` and none of weight strictly between `0` and `d`. Each state of the cube-fixed block is a word, its weight its energy in rungs, one rung `φ^{−a}` per time step (one per unit of physical time); winding `N` times raises the variable to the `N`-th power (the coin's memory); the swap of two copies reads the enumerator at the squared variable (`E − O = ZA(2N)`, `E + O = ZA(N)²`). *The theorem:* the inequality of `A1gRungAt` holds at every rate `m < d` at all large periods (`rung_of_enumerator`, `rungs_below_of_enumerator`), so `A1gRungAt C o` (`a1gRungAt_of_enumerator`). **No rate is assumed; the number of words is free and only moves the period (`N ≳ log(6 Σ c_k)/((d − m) a log φ)`); the exponent is the minimum distance.** *Instances:* `m` free coins, `(yᴺ + 1)^m`, distance one (`coin_enumerator`); the Hamming code `[8, 4, 4]` of `E8Names`, counted by the kernel: one word of weight `0`, fourteen of weight `4`, one of weight `8` (`hammingCount_values`), enumerator `1 + 14 y^{4N} + y^{8N}` (`hammingEnum`), distance four (`hamming_distance`): if it counts the block with one rung per unit of weight, every rate below its distance `4` (`rungs_below_four_of_hamming`, `a1gRungAt_of_hamming`). **This is not a claim that the exponent is `φ⁻⁴`, and an earlier wording here that called it Tom's `φ⁻⁴` was wrong** (Tom, 2026-11-21: "its not … pH^4", "we've done thisw 10000 thines alreayd"; 2026-11-20: "might not just be phi-4 it coul dbe phi^-n … depending on the compression"): the exponent is `φ⁻ⁿ` with `n` the distance of whichever count applies, in that count's unit, and the unit is the compression, not settled here; the Golay code would give `8` (not instantiated: the tree proves its distance and the 759 octads, the full weight count is a script). *With an inequality* (`DominatedAt`, `A1gDominatedAt`): `λᴺ ≤ ZA(N) ≤ λᴺ (1 + K φ^{−d a N})` with any `K ≥ 0` gives the same (`rung_of_excess`, `rung_of_dominated`, `a1gRungAt_of_dominated`); the enumerator is the case `K = Σ c_k` (`dominated_of_enumerator`). **What it is:** a sufficient condition in the form of a count, not a weakening of the open step. **Not proved: that `ZA` of their kernel is counted or dominated by any code.** `LetterBits` puts a code word (a vector of the even code) on every word of their letters; what is missing is a weight on their words, in rungs, under which the cube-fixed partition function is the count. For their kernel the eigenvalues move continuously with the coupling, so the exact form at every lattice is a strong statement and a proof would aim at the inequality. *The weight of a word, from LMFDB* (Tom, 2026-11-20: "can we use lmfdb to figure out"; `scratch_lmfdb/ladder_lattices.json`, the rows copied from the connector): the shell counts of `E₈` are the Hamming enumerator read through Construction A, a code word of Hamming weight `w` having its shortest lifts at norm `w/2`: `240 = 16 + 14·2⁴` and `2160 = 112 + 14·2⁴·8 + 2⁸`, with LMFDB's `16` and `112` for `ℤ⁸`. So the two candidate weights are one grading, **Hamming weight = twice the lattice norm**. A plaquette letter is a root: `D₄` has `24 = 6 planes × 4 signs` at norm 2 and the slice lattice FCC `12 = 3 spatial planes × 4`. Every even lattice of the ladder (FCC, `D₄`, `D₈`, `E₈`) has its first shell at norm 2, Hamming weight 4; `ℤ⁴` and `ℤ⁸` have one at norm 1; the Leech lattice is not in LMFDB's table. Which power of `φ` a shell is depends on the unit (rungs per unit of weight per time step), which LMFDB does not give and which is not settled; an earlier wording here said `φ⁻⁴`, which Tom corrected (2026-11-21). FCC's shells are `12, 6, 24, 12, 24, 8, 48, 6` (norms 2 to 16; Tom, 2026-11-17: "it does 12-6 and doubles"), its automorphism group has order 48, the cube group of this route, and each of those shells is a single orbit of it (by hand, against the counts). LMFDB has nothing on their kernel: this fixes the grading on the code's side, not that `ZA` is the count.

**The count by cube orbits of the FCC shells** (`CubeA1gFcc`, 2026-11-20/21, written in the main session; Tom: "Yes, FCC orbits"; no error, no warning, no `sorry`; `scratch_a1gfcc/verify_status.out`, `axioms.out`). By the kernel: the shells of FCC (the vectors of `ℤ³` with even coordinate sum) have `12, 6, 24, 12, 24, 8, 48, 6` vectors at the norms `2` to `16`, LMFDB's row (`fcc_shell_counts`); the signed permutations of the three coordinates are `48` different maps (`cube48_length`, `cube48_distinct`); each of those eight shells is one orbit of them (`fcc_shells_one_orbit`); the first shell has four vectors in each coordinate plane, the plaquette letters of a slice (`fcc_first_shell_planes`); at the norm `18` there are `36` vectors in two orbits (`fcc_shell_eighteen`). The count: `fccOrbitCount n`, the number of `a ≥ b ≥ c ≥ 0` with `a² + b² + c² = n` for even `n` (`fccOrbit_values`: one at every even norm up to `16`, two at `18`). The statement `A1gFccAt C o` (the cube-fixed traces are that count, to a last shell that may depend on the lattice) gives `A1gRungAt C o` (`a1gRungAt_of_fcc`, through `CubeA1gCount`). **The unit is a choice made in the file** (weight `2n` for norm `n`, one rung per unit of weight per time step), under which the distance of the count is four; that number is the unit's, not a claim about the exponent, which is `φ⁻ⁿ` with `n` set by the compression (Tom, 2026-11-21). **Not proved:** `A1gFccAt` for their kernel; that the ordered absolute values label the orbits at every norm; that the `48` maps are the group `CubeG` of the route.

**The kinetic count: a word on `k` links contracts by the one-link letter to the power `k`** (`LinkCount`, 2026-11-21, written in the main session; Tom: "Yes, kinetic count"; no error, no warning, no `sorry`, 10 theorems with no `sorryAx`; `scratch_linkcount/check2.out`, `axioms.out`). Their step is `heat = D · kin · D`; `kin` is a product of one-link steps, each fixing the functions that do not depend on its link and contracting those with zero average over it by the one-link letter `ℓ = 1 − e^{−2β}/linkZ β` (`SliceTensor`). The record had: every function of zero full average contracts by one letter, in every volume (`TensorContraction.norm_le_of_average_eq_zero`, `SliceTensor.norm_prodOp_le`, `KineticSlice.kineticContraction`). New: the count by the number of links. *Abstractly* (a pre-Hilbert space, the hypotheses of `TensorContraction`): `sectorW E ℓ l h`, defined by recursion on the list of links (`‖h‖²` with no link; `W(E_v h) + ℓ² W(h − E_v h)` on `v :: l`), is the sum over the sets `S` of links of `ℓ^{2|S|}` times the square norm of the part of `h` living exactly on `S`, without the sum being written; **`normSq_list_prod_le_sectorW`**: `‖(∏ K_v) h‖² ≤ sectorW E ℓ l h` (the proof of `normSq_list_prod_le`, keeping the part with zero average over the first link inside the induction instead of bounding it at once); `Far E l d h` (every part of `h` on at least `d` links; `far_zero`, `far_mono`, `far_one_of_average_eq_zero`: zero full average is `d = 1`); **`norm_list_prod_le_of_far`**: `‖(∏ K_v) h‖ ≤ ℓ^d ‖h‖`; **`far_of_kernels`**, **`norm_list_prod_le_of_kernels`**: zero average over each of `k` different links gives `ℓ^k`. *On their slice:* **`norm_prodOp_le_of_kernels`** (`‖P h‖ ≤ linkZ^{#links} ℓ^k ‖h‖` for `β ≥ 0`, in every volume) and, with the temporal gauge field, **`kin_form_le_of_kernels`** (`Re ∬ h kin h ≤ linkZ^{#links} ℓ^k ∫ h²`; `kin_form_le` is `kineticContraction`'s proof with the constant left free). **What it gives:** the count on the kinetic step with its unit: a word's weight is the number of links it lives on, one kinetic step multiplies it by at most `ℓ^weight`, the number of words is unbounded and does not enter, and the exponent in rungs, `weight · (−log ℓ / log φ)` per step, depends on the letter, that is on the coupling and the scale (not a fixed power of `φ`). **Not here:** Gauss's law on the count (a gauge-invariant function of zero mean has every part on at least four links, the plaquette, hence `ℓ⁴`: needs the gauge action on the parts and the girth of their lattice); the sharp letter (`ℓ` is the Doeblin constant); and **the plaquette potential**: these bounds are in units of the kinetic vacuum `linkZ^{#links}`, and carrying the count through `D` relative to the true vacuum is the open step, the same one PLAN records for the other routes.

**The potential's letter in the count: one plaquette moves a word by at most four links** (`LinkCount`, extended 2026-11-21; Tom: "shouldn't they be the same thing", "can we continue the proof"; recompiled clean, 12 theorems with no `sorryAx`; `scratch_linkcount/status.out`). *They are the same thing, and the record already said so:* `PlaquetteLetter.weight2 βs βt` is their transfer weight with the spatial plaquettes (the potential of a slice) at `βs` and the temporal ones (the kinetic step) at `βt`, and at equal couplings it is theirs by `rfl` (`weight2_same`): one plaquette letter in six orientations, three in the kinetic step and three in the potential. The first word was already a theorem with the sharp letter (`PlaquetteLetter.kin_plaquette`: the trace of a spatial plaquette is an eigenfunction of `kin` with eigenvalue `linkZ^{#links} · letter⁴`); the "Gauss's law on the count" step proposed in the paragraph above as not written is that, apart from the general statement for every gauge-invariant function. *New:* how the potential acts on the count. Abstractly, **`far_of_local`**: an operator that commutes with the average over every link except at most `m` moves a word by at most `m` links (if every part of `h` lives on at least `d` links, every part of `M h` lives on at least `d − m`; by induction on the links, splitting the operator into its two halves at each link it touches; `far_add`, `far_mono_le`). On their slice, `mulOp` (multiplication by a bounded continuous function as an operator on the `L²` space), `avg_mulOp` (it commutes with the average over a link the function does not depend on), **`far_mulOp`**, **`norm_prodOp_mulOp_le`**: a word of `k` letters multiplied by a function of the links of `T` is contracted by the product of the steps by `ℓ^{k − |T|}`; a plaquette function has `|T| = 4`. So in the count `heat = D · kin · D` reads: `kin` multiplies a word by at most `ℓ^weight`, each plaquette factor of `D` changes the weight by at most four. **What is open is one statement**: the count with the three spatial orientations switched on (`βs = βt`), relative to the true vacuum; it is exact at `βs = 0`. Nothing here bounds it: `D` is the product of the plaquette factors over the whole slice, and these bounds are in units of the kinetic vacuum.

**The spatial expansion summed, by the existing cluster theorem with the kinetic step as the law of a link** (`SpatialSum`, 2026-11-21, written in the main session; Tom: "expand the plaquett by plaquette make sure this isn't already done though", "Yes, sum it"; no error, no warning, no `sorry`, no `sorryAx`; `scratch_spatialsum/status.out`). *The check first:* the expansion of the potential around the kinetic step was already in the record, up to the summing: `SpatialFirstOrder` (first order: only the plaquettes that touch a word act on it), `SpatialCluster` (all orders, exactly, through the connected cluster of a word, `tilt_cluster`), `SpatialClosedSet` (closed sets, seven), `FirstFlip` (with the plaquettes on, a word that uses a link once is contracted in one step by `1 − e^{−2β − 3·pairs·s}`, uniformly in the volume); their headers leave open a volume-uniform statement at a fixed small coupling. *The sum:* `PlaquetteWeightClustering.PlaqActivity.time_clustering` holds for any plaquette activity and **any probability on a link**. In the one-step law of their kernel, in the variables `U = X'⁻¹Y`, the links are independent with the one-link kinetic law and the potential is a plaquette activity on the background `X'`. So: `partialActivity s B P` (the plaquettes of a set `P` switched on at the coupling `s/2` on the background `B`, values in `[1, e^{|s|}]`), and **`partial_clustering`**: for every probability `ν` on a link, every background, every set of plaquettes and every lattice size, `‖⟨A F⟩ − ⟨A⟩⟨F⟩‖ ≤ 2‖A‖‖F‖ (63 (e^{2|s|} − 1))ᵐ (1 + 1/21)^{6|X|}` at distance `m`; the rate is below one for `|s| < log(64/63)/2 ≈ 0.0078` (`rate_lt_one`). **No condition on the temporal coupling: it is inside `ν`.** **What it is not:** a new estimate (it is the existing theorem specialised); a statement on their slice (the change of variables, the one-link kinetic law as a probability on `g.image` and a slice as the set `P` are not written); a statement on the step in time (that needs how the one-step law depends on the earlier slice, and the first eigenvector, `FirstFlip` "What is not here"); and it does not reach the family, where the spatial coupling equals the temporal one, above `6.5·10⁵`.

**The first eigenvector is flat link by link, in every volume** (`EigenFloor`, 2026-11-21, written in the main session; Tom, after the sum: "eginevalues"; no error, no warning, no `sorry`, no `sorryAx`; `scratch_eigenfloor/status.out`). *The check first:* the record has the step in the vacuum's frame and its door (`SpectralTriple`: the jump energy and `gap_iff_poincare`; `TripleRatio.slice_poincare`; `TripleJoin.sliceRatio_of_slicePoincare`), the eigenvector's existence, positivity and continuity (`PositiveEigenfunction`, `FiniteVolumeGap`), the first eigenvalue from below and the second from above in kinetic units (`FirstEigenvalue`), and nothing on how the eigenvector varies; `FirstFlip` names that as what separates the volume-uniform one-step bounds from their symmetric kernel ("the first eigenvector, which is not controlled"). *New:* when one link of a slice moves, the kernel moves by a factor bounded in every volume. `exp_transition_update_ge`, `kinR_update_ge`: the kinetic weight and kernel lose at most `e^{−2β}` (the temporal plaquette on the link has weight in `[e^{−2β}, 1]`, and the others do not read the link); `evenPart_update_ge`: the half weight of the potential loses at most `e^{−β·3·pairs}` (`FirstFlip.potential_osc`, `faces_through_card_le`); `linkFloor a β = e^{−2β − β·3·pairs}`, **`heatR_update_ge`**, **`heatR_update_left_ge`** (either argument, by `heatR_symm`); **`eigenfunction_link_floor`**: a nonnegative continuous eigenfunction with a positive eigenvalue has `linkFloor · Ω(X) ≤ Ω(X′)` for `X′` differing from `X` in one link (the eigenfunction is the kernel integrated against itself); **`exists_flat_eigenfunction`**: their transfer operator has such an eigenfunction, for `β ≥ 0`, in every volume. **What it gives:** the step in the vacuum's frame, `λ⁻¹Ω(X)⁻¹heat(X,Y)Ω(Y)`, is the one-step law of `FirstFlip` tilted once more by a function whose logarithm moves by at most `−log linkFloor` per link; the eigenvector is controlled link by link, with a constant that depends on `β` and the dimension only. **What it is not:** a gap (a floor per link gives a volume-uniform rate only when it is near one); small (`linkFloor = e^{−11β}` in four dimensions, of the order `e^{−10⁷}` at the family's coupling); and the first flip of a word in the vacuum's frame, which this floor gives, is not written.

**The cube-fixed pair as a Kerr hole: its ergospheres touch at the rapidity, and the propagator is that touch** (`CubeA1gTouch`, 2026-11-21, written in the main session; Tom: "is that the propigator?", "we are dealing with qcd here..", "take a look at RHlean with the two erosphere touching", "yeah go for it"; no error, no warning, no `sorry`, 8 theorems with no `sorryAx`; `scratch_a1gtouch/status.out`). *Read first, read-only:* rh-lean `intake/raw/plans_2026-11-07/kerr_complex_time` (`ergo_mirror`, `ergo_touch`, `foldKerr_touch`, `golden_touch`, `inner_rate`; Tom there: "the corner is where the two ergosphere touch propagate the flip") and `plans_2026-11-16/shell_ladder` (`TouchStep`: `touch D = ½ log(r₊/r₋)`, `frequency_eq_touch`): the two ergosurfaces `M ± √(M² − a²cos²θ)` add to `2M`, the flip exchanges them, they never meet at a real angle and touch at the imaginary angle `θ = iy`, `y = ½ log(r₊/r₋)`, where `a cosh y = M`. *Already here for a pair of eigenvalues:* `KerrOrbits` (two eigenvalues are two horizons, `a/M = 1/cosh τ`, `τ` half the gap times the period), `HorizonFlip` (the outer horizon is the vacuum, the inner the first excited state; `ergo_touch` at its numbers), `SurfaceGravity`, `LadderBridge.ladder_pow`. *New, on the pair of the open step:* `ergoOut`, `ergoIn`, `ergo_mirror`, `ergo_flip`, `ergo_touch_of`; the Kerr hole of the cube-fixed pair has mass `massA = ZA(N)/2` and spin squared `OA(N)` (`massA_sq`: `M²/a² = sA/4`); **`ergoA_touch`**: with `sA(N) = 4cosh²y` its ergospheres touch at `iy`; `exists_touch`: such a `y ≥ 0` exists when `sA(N) ≥ 4`; **`pair_propagator`**: for two levels `(y/x)ᴺ = e^{−2·touch}`, the touch angle `N(log x − log y)/2` being half the gap times the period (`pair_touch`): **the propagator of the excited level over the period is the exponential of minus twice the touch angle**; **`rung_iff_touch`**: the inequality of `A1gRungAt` is `cosh²y/cosh²2y < ρᴺ`; `braid_eq_cosh` (`braid m = 2cosh(2m log φ)`), **`ladder_iff_touch`**: above the rung `m` of the braid ladder iff the touch angle is at least `m log φ`, `m` golden touches (rh-lean's `golden_touch`); `A1gTouchAt C o` (the touch angle at least `(c·aN + 2) log φ` at some period, at all large lattices) and **`a1gRungAt_of_touch`**: it gives the open step. **What it is:** the open step said as "the touch angle of the cube-fixed pair grows at least linearly in physical time", through `a1gRungAt_of_ladder`: a restatement, not a weakening; `c`, the number of golden touches per unit of physical time, is what is open, and nothing here bounds the touch angle of their kernel from below.

**How the two ergospheres touch on `E₈`: held together, dilated by `φ⁴` per level, and what the energy lacks of pure dilation is the propagator** (`E8Touch`, 2026-11-21, written in the main session; Tom, on "nothing bounds the touch angle": "really we have nothing from e8 geometry that bounds the plaqueete together and dilation are you kidding me"; "its all about how they touch.. don't you see.. how the ergosphere touch creates a hecke freuqncy which is the code that is being read.."; "as energy enters the plaquete it grows in dimensions but it transfers that energy via coupling and holomony flips to neighbooors.. in the perfect lattice fine.. deftect it compressions"; no error, no warning, no `sorry`, 13 theorems with no `sorryAx`; `scratch_e8touch/status.out`). *The check first:* he was right, the record has it on `E₈`. `E8Block.Ico` (2026-11-16): the two squared lengths `par`, `perp` of an icosian, `par_up` (`φ²`), `perp_up` (`ψ² = φ⁻²`), the step a bijection of the lattice (`down_up`, `up_down`), `N = par · perp` an integer fixed by every level (`N_up`, `N_eq_par_mul_perp`, `N_eq_sq`, `N_nonneg`), `three_term`, `A_up_mul_A_down`; `H4Fold.par_down`, `perp_down`, `par_down_iter` (the same step downward), `golden_int_eq` (`φ` irrational). `CubeA1gTouch` had the open step as a touch angle and said nothing bounded it; what was not written was the `E₈` pair in those terms. *New:* **held together**: `eq_zero_of_par_eq_zero`, `eq_zero_of_perp_eq_zero`, **`N_ne_zero`**, `par_pos`, `perp_pos`, `one_le_N`, **`horizons_bound`**: at every point other than zero both lengths are positive and `par · perp ≥ 1`, an integer: one horizon cannot shrink unless the other grows. **The dilation**: **`ratio_up`** (`par/perp` is multiplied by exactly `φ⁴` per level), `touchE = ½ log(par/perp)`, **`touchE_up`**, **`touchE_iterate`** (`+2 log φ` per level, `+2k log φ` after `k`), `exp_neg_two_touchE`, `propagator_up` (the propagator `perp/par = e^{−2·touch}` is multiplied by `φ⁻⁴` at each level of `E₈`; an identity of one level, and the rate per unit of physical time is that to the number of levels read in that time, which nothing here fixes). **The frequency**: `freqE = log(par/perp) = 2 · touchE`, **`freqE_up`** (`+4 log φ` per level; rh-lean's `frequency_eq_touch` on `E₈`). **`e8_ergo_touch`**: the ergospheres of the hole with those horizons touch at the imaginary angle `i · touchE`. **The touch is fixed by integers**: `par_add_perp` (`par + perp = 2A + B`), `par_sub_perp_sq` (`(par − perp)² = 5B²`), **`four_cosh_sq_touchE`** (the ladder value of an `E₈` point is the rational `4 cosh²(touch) = (2A + B)²/N`), **`four_sinh_sq_touchE`** (`4 sinh²(touch) = 5B²/N`), **`touch_gap`** (a point whose two lengths differ has `4 sinh²(touch) ≥ 5/N`: at a given spin squared the ergospheres cannot touch arbitrarily shallowly; the touch is zero or bounded below). **The energy**: `energy_split` (`(φ − ψ) A = φ · perp − ψ · par`: a growing and a shrinking part, both positive), **`A_up_dilate`** (`A(φx) = φ² A(x) − φ · perp(x)`: one level up the energy grows by the dilation, less `φ` times the side that compresses), **`energy_touch`** (`(φ − ψ) A = (−ψ) par · (1 + φ² e^{−2·touch})`). **The door**: `A1gReadsE8At C o` (a point `x₀ ≠ 0`, a rate `c > 0`; at all large lattices some period `N` has `sA(N) ≥ 4 cosh²(touchE(φᵏ x₀))` with `2k ≥ c · a N + 2`: their pair touches at least as deep as the `E₈` pair at a level linear in the physical period), **`a1gRungAt_of_readsE8`**: then `A1gRungAt C o`. *What it gives:* on `E₈` every clause of the sentence about the levels is an identity: growth by the dilation, the conserved product (the perfect lattice: the step is a bijection and `N` does not move), and the compression as exactly the part of the energy that is not dilation. *Not here:* the door is the touch door of `CubeA1gTouch` with the angle counted in levels of `E₈`, not a weaker statement; it carries the whole open step. The transfer to the neighbours by the coupling and the holonomy flips is about their kernel and is in `LetterFlip.heat_eq_evenPart_mul_kin`, `LinkCount.far_of_local`, `SpatialCluster`, `SpatialSum`, and the perfect lattice there is the vacuum's frame (`SpectralTriple`: constants have no jump energy; `EigenFloor`: the vacuum is flat link by link), none of it joined to the levels. Which points are read at each frequency (the code, the Hecke eigenvalues) is not in this file.

**Their kinetic step on a plaquette, counted in levels of `E₈`** (`PlaquetteLevels`, 2026-11-21, written in the main session; Tom, asked whether to join the plaquette's `letter⁴` on their kinetic step to the `E₈` levels: "Yes, join it"; no error, no warning, no `sorry`, 10 theorems with no `sorryAx`; `scratch_plaquettelevels/status.out`). *The check first:* almost all of it was here. `PlaquetteLetter.kin_plaquette` (a spatial plaquette is an eigenfunction of their kinetic kernel with `letter⁴`, one letter for each of its four links), `PlaquetteDecay.plaquette_decay` (`letter^{4t}` after `t` steps), `LetterCoupling` (the letter continuous and monotone in the coupling, `exists_letter_eq`, `letter 0 = 0` for `SU(d)`, `d ≥ 2`, and `U(d)`, `exists_letter_pow_four_eq_inv`, `plaquette_decay_flip_su`: at every `q > 1` a coupling with exactly `q^{−t}`; `relPlaq_eq`), `LetterFlip.letter_imaginary_angle`, `SurfaceGravity.velocity_one_pow` (the rapidity adds over the links of a loop), and `E8Touch.propagator_up` (one level of `E₈` multiplies `perp/par` by `φ⁻⁴`). What was not written was the two side by side. *New:* `propagator_iterate` (`k` levels: `φ^{−4k}`); `levelsPerStep ℓ = log(1/ℓ)/log φ`, **`letter_pow_eq_rung`** (`ℓ^{4k} = φ^{−4κk}`), **`relPlaq_rate`** (at every coupling with a positive letter, `k` kinetic steps multiply the plaquette relative to the vacuum by `φ^{−4κk}`, `κ = levelsPerStep (letter β)`: `κ` levels per step, a real number set by the coupling), `levelsPerStep_mul`; **`relPlaq_levels`**, **`relPlaq_reads_levels`** (at a coupling with `letterᵏ = φ^{−m}`, every `jk` kinetic steps on a plaquette are exactly `jm` levels of `E₈`: the plaquette relative to the vacuum, times the propagator of any icosian `x`, is the propagator of `x` raised `jm` levels, times the plaquette; every torus of side at least two, every slice, every plaquette); **`relPlaq_touch`** (the factor is `e^{−2(touch(φ^{jm}x) − touch(x))}`: what the steps do to the plaquette is the touch gained by the levels); **`exists_letter_levels`** (if `letter 0 = 0`, every `m, k ≥ 1` has a coupling with `letterᵏ = φ^{−m}`: every positive rational rate occurs), **`plaquette_levels_su`**, `plaquette_levels_unitary` (no hypothesis; at `m = k = 1` the letter is `φ⁻¹`: one step, one level, one factor for each of the four links). *What it gives:* on the plaquette their kinetic step reads the `E₈` pair exactly, at a rate of levels per step fixed by the coupling and not by a fixed power of `φ`. *Not here:* the spatial coupling. This is the kinetic kernel at zero spatial coupling; with the spatial plaquettes on a plaquette is not an eigenfunction, the vacuum is not the constant, and the transfer of the plaquette's energy to its neighbours is not in the file. `CubeSkeleton.a1gRung_connected` is about that kernel and is not touched. Nothing here on the family's rate per unit of physical time (their running coupling is `MixingExponent.running_at_cutoff`; the letter along it is not computed), and no word other than the plaquette.

**One link shared by two traces under the kinetic weight: the adjoint letter, and the share that goes to the neighbour** (`LinkAdjoint`, `ConjCommutant`, 2026-11-21, written in the main session; Tom, asked whether to bring in the spatial coupling next, the plaquette's neighbours, counted in levels: "Yes, neighbours"; both modules no error, no warning, no `sorry`, 14 theorems with no `sorryAx`; `scratch_linkadjoint/status.out`). *The check first:* `SpatialFirstOrder` has the first order in the spatial coupling (only the plaquettes that share a link with a word act on it: `kinCov_potential`, `hasDerivAt_tilt_slice`) and names what is missing: "The covariances of the touching plaquettes are not computed; only their number and size are bounded." `SpatialCluster` has the cluster of a word at all orders. `LinkFusion` has a link in two traces against the Haar measure (`second_moment`, `integral_trace_conj`, `integral_trace_mul_trace`), without the kinetic weight. `RepLetter` has the letter of every irreducible representation, one on each link, and builds only the defining one. `UnitaryCommutant.scalar_of_commute_unitary` has Schur's lemma for the defining representation. Two plaquettes that share a link put two matrix entries on that link, and that one-link step with the kinetic weight was not in the record. *New, the one-link step:* `wConj β X = ∫ w_β(g) ρ(g) X ρ(g)⁻¹ dg`, `wConjL` (linear), **`wConj_conj`** (it commutes with conjugation by the group: the weight is a class function), `wConj_one`; `AdjointCommutant G` (only `X ↦ c X + b (tr X) 1` commutes with conjugation by the group); `IsAdjNum β c`, **`exists_adjNum`** (the traceless matrices are multiplied by one number, the adjoint numerator `c`, the trace part by `linkZ`); **`wtrace_conj`** (splitting with the weight: `∫ w tr(A ρ B ρ⁻¹) = c tr(AB) + ((linkZ − c)/d) tr A tr B`), **`wtrace_mul_trace`** (fusion with the weight: `∫ w tr(Aρ) tr(ρ⁻¹B) = c tr A tr B + ((linkZ − c)/d) tr(AB)`; at `β = 0` these are `LinkFusion`'s); **`kinetic_trace_pair`** (the kinetic step of the link from its old value `h`: `∫ w(h g⁻¹) tr(Aρ(g)) tr(ρ(g)⁻¹B) dg = c tr(Aρ(h)) tr(ρ(h)⁻¹B) + ((linkZ − c)/d) tr(AB)`); `adjLetter β = (∫ w |χ|² − linkZ)/((d² − 1) linkZ)`, **`isAdjNum_eq`** (for `d ≥ 2` the adjoint numerator is `adjLetter · linkZ`: real and determined), **`kinetic_trace_pair_letter`** (relative to the vacuum the pair keeps `adjLetter` and `(1 − adjLetter)/d` goes to the trace of the two joined); `eq_rungFactor_levels`, **`kinetic_trace_pair_levels`** (when the adjoint letter is positive, `κ_adj = levelsPerStep (adjLetter β)`: the pair keeps `φ^{−κ_adj}`, the joined trace receives `(1 − φ^{−κ_adj})/d`). *New, Schur's lemma for the conjugation action* (`ConjCommutant`, imports Mathlib only): a linear map on matrices that commutes with conjugation by every unitary matrix is `X ↦ c X + b (tr X) 1` (**`conj_commutant`**). Diagonal phases give `single_offdiag`, `single_diag`, `map_offdiag`, `map_diag` (the image of a matrix unit); the diagonal matrices and the permutations alone leave three numbers, and one reflection that is neither, `refl b c = 1 − (2/5) w wᵀ` with `w = e_b − 2e_c` (in the plane of `b, c` it is `[[3/5, 4/5], [4/5, −3/5]]`; `refl_mul_refl`, `refl_mem`), removes one (`alpha_eq`, `sym_rel`, `diag_rel`, `col_rel`). **`adjointCommutant_of_projectively_full`**, **`adjointCommutant_unitaryGauge`**, **`adjointCommutant_suGauge`**: so `AdjointCommutant` holds for `U(d)` and `SU(d)`, and **`kinetic_trace_pair_su`**, `kinetic_trace_pair_unitary` state the one-link step for `d ≥ 2` with no hypothesis. *What it gives:* where two plaquettes share a link, the link does not carry two letters of the defining representation; it carries one letter of the conjugation action, of dimension `d² − 1`, and the part of the pair that this letter does not keep, `(1 − adjLetter)/d` of the vacuum, is handed to the loop made of the two plaquettes with the shared link removed. Both numbers are exact. *Not here:* the two plaquettes on their slice (this is one link, the other links of the two loops held in `A`, `B`; the step of all seven links, six letters and this formula by `PlaquetteLetter.kinetic_monomial`, is not assembled, nor is the covariance of `SpatialFirstOrder` written with it); the same direction (two traces through the link in the same direction need `∫ w ρ ⊗ ρ`, which `AdjointCommutant` does not fix; a plaquette against the real part of a neighbour has one term of each kind); the sign and size of the adjoint letter (`0 < adjLetter` is a hypothesis of the statement in levels; how `κ_adj` compares with twice the plaquette's `κ` is not proved); groups other than `U(d)`, `SU(d)`; the vacuum of the coupled theory and `CubeSkeleton.a1gRung_connected`.

**Two plaquettes of their slice that share a link, under their kinetic step: six letters and the adjoint letter** (`PlaquetteNeighbour`, 2026-11-21, written by an Opus agent on Tom's word, "deploy an agnet to solve please opus run through it", after "Yes, neighbours"; recompiled and axiom-checked in the main session: no error, no warning, no `sorry`, 13 theorems with no `sorryAx`; `scratch_plaquetteneighbour/verify_check.out`, `verify_axioms.out`). *Was here:* `LinkAdjoint` (one link, the other links held in two matrices) and its header's "the step of all seven links of two plaquettes of their slice … is not assembled"; `PlaquetteLetter.kinetic_monomial`, `loopTr_expand`, `kinetic_loop`, `kinetic_plaquette`, `kin_plaquette`. *New:* **`kinetic_entry_pair`** (the one-link step of an entry of `ρ(g)` times an entry of `ρ(g⁻¹)`: keep with the adjoint numerator `c`, and `((linkZ − c)/d)[j = a ∧ i = b]`), `kinetic_entry_pair_haar` (under `ScalarCommutant` the second term is `(linkZ − c)` times the Haar integral: keep or forget), `kinetic_monomial_shared`; **`kinetic_neighbour`**: on a family of links, two four-link loops on seven distinct links that share one link in opposite directions, `Φ` their product: `∫ ∏ w · Φ = linkZ^{#links} letter⁶ ((c/linkZ) Φ(h) + (1 − c/linkZ) ∫ Φ(h with the shared link Haar))`; `joinTr`, **`integral_neighbour_update`** (that Haar integral is the trace of the six-link loop over `d`), **`kinetic_neighbour_join`**, **`kinetic_neighbour_letter`** (`d ≥ 2`: `adjLetter · Φ + (1 − adjLetter) · joinTr/d`), `kinetic_neighbour_levels`. On the slice: `tallLoop` (the `1 × 2` rectangle of the faces `(x, (s, t))` and `(x + t, (s, t))`), `trace_tallLoop_repaint`, **`neighbour_tiles_nodup`** (side `n > 2`, used once for `x ≠ x + 2t`), **`kinetic_neighbours`** (a fixed temporal gauge field), **`kin_neighbours`** (their kinetic kernel): `∫ kin(X, Y) tr P_f(Y) tr P_{f′}(Y) dY = linkZ^{#tiles} letter⁶ ((c/linkZ) tr P_f(X) tr P_{f′}(X) + (1 − c/linkZ) tr(rectangle at X)/d)`; `kin_neighbours_letter`, `kin_neighbours_levels`; **`kin_neighbours_su`**, **`kin_neighbours_unitary`** (`SU(d)`, `U(d)`, `d ≥ 2`, no hypothesis). *What it gives:* relative to the vacuum, the pair of neighbouring plaquettes keeps `letter⁶ · adjLetter` and hands `letter⁶ · (1 − adjLetter)/d` to the rectangle that is the two with the shared link removed; every number is set by the coupling. *Not here:* the same-direction channel; the pair shifted along the first direction and pairs of faces in different planes (the family theorem covers them once their seven tiles are shown distinct); `0 < adjLetter`; `SpatialFirstOrder`'s covariance written with it. It is the kinetic step: the spatial coupling is not in it, and no route's open input changes (PLAN row I0f′).

**The stiffness is the ergosphere, and on `E₈` it steps down a rung at a time** (`ErgoStiffness`, 2026-11-21, written in the main session; Tom, on the missing step from the one-link loss to a drop of a cell's stiffness per doubling: "the stiffness is the erosphere and before it changes down a run e.g. the fundemental quantization of quantum gravity"; "what is the spacing changes based on the coupling"; "Yes, write it"; no error, no warning, no `sorry`, 11 theorems with no `sorryAx`; `scratch_ergostiffness/status.out`). *The check first:* the pair of levels as a Kerr hole is in `KerrOrbits`, `SurfaceGravity` (`velocity`, `fold_share`: the inner horizon's share at the fold rung) and `CubeA1gTouch` (`ergoOut`, `pair_propagator`); the rungs in `E8Touch` (`touchE_up`, `propagator_up`) and `PlaquetteLevels.propagator_iterate`; the stiffness of a pinned cell as minus the second derivative of its free energy in a twist in `StiffnessIteration` (`cellStiff`), with `ReferenceStiffness.IteratesFrom` open; the spacing against the coupling in `RicciFlow` (`hatBeta_coarse`: one block step toward the coarser lattice lowers the coupling by `slope · log(block)`; `flow_extinction`), from their `History.Transfer`. Not written: that the stiffness of a pair is its ergoregion, and what one rung does to it. *New, a pair of levels `x ≥ y`:* `twistTrace x y θ = x + y cos θ` (the pair closed through a twist carried by the excited level), **`neg_deriv2_log_twistTrace`** (minus the second derivative of its logarithm at zero twist is `pairStiff x y = y/(x + y)`: the stiffness, in the sense of `cellStiff`, is the excited level's share); `ergoOut_equator`, `ergoOut_pole`, **`ergo_thickness`** (at the equator the outer ergosurface is at `x + y`, the outer horizon at `x`, and the ergoregion's thickness is exactly `y`, the inner horizon); **`pairStiff_eq_ergo`** (the stiffness is the equatorial thickness of the ergoregion over the radius of the ergosurface); `pairStiff_eq_velocity` (`(1 − velocity)/2`), **`pairStiff_odds`** (its odds are `y/x`, the propagator), `stiffOf t = 1/(1 + e^{2t})`, `pairStiff_eq_stiffOf`, `stiffOf_le_iff`. *New, on `E₈`:* `stiffE x = pairStiff (par x) (perp x)`, `stiffE_eq_stiffOf`, `stiffE_odds`, **`stiffE_iterate`** (after `k` rungs the stiffness is exactly `1/(1 + φ^{4k} · par/perp)`: it takes only these values, holds, and then drops a rung), **`stiffE_iterate_le`** (at most `φ^{−4k}` times the starting odds; an identity of the levels of `E₈`, and the rate per unit of physical time is the number of rungs in that time, which nothing here fixes). *The door:* `A1gStiffRungsAt C o` (at all large lattices, at some period `N`, the stiffness of the cube-fixed pair at its touch angle is at most the `E₈` stiffness `k` rungs down, `2k ≥ c · a N + 2`), **`a1gRungAt_of_stiffRungs`**: then `A1gRungAt C o`. *What it gives:* Tom's sentence is an identity for a pair of levels, and on `E₈` a definite drop per level is the only way the stiffness can change. *Not here:* their pair on the rungs (the door is `E8Touch.A1gReadsE8At` read through `stiffOf`, not a weaker statement); the clock below their reference level (their `History.Transfer` covers the levels from the cutoff down to the reference level only); the stiffness of a pinned cell (`cellStiff` is not joined to `pairStiff`, and `IteratesFrom` is not touched); a pair with more than one excited level.

**The stiffness of a pinned cell is the stiffness of a pair: the stiffness door read as an ergosphere** (`StiffnessPair`, 2026-11-21, written in the main session; Tom, asked whether to join the pair stiffness to the cell stiffness of the stiffness door: "Yes, join them"; no error, no warning, no `sorry`, 11 theorems with no `sorryAx`; `scratch_stiffnesspair/status.out`). *The check first:* `PinnedStiffness` has `cellZ`, `stiffness β ν τ = 2 log Z(1) − log Z(τ) − log Z(τ⁻¹)` (the second difference of a cell's free energy in a twist of its plaquettes), `cellZ_pos`, `stiffness_le` (`≤ 2β · fieldEnergy τ`), `pinned_stiffness_le`; `StiffnessDoor` has `StiffnessBound g β b`, `stiffnessBound_two_beta`, the open `PinnedMixing` and the door `jointExistenceWithGap_of_pinnedMixing`; `StiffnessIteration` and `ReferenceStiffness` have the infinitesimal `cellStiff`, `StiffAt` and the open iteration; `SurfaceGravity` has `velocity` and `velocity_sq`. Not written: that the door's stiffness is a pair stiffness. *New, every cell under every twist is a pair:* `pairX`, `pairY` (`x + y = Z(1)`, `x − y = √(Z(τ) Z(τ⁻¹))`), **`secondDiff_eq_velocity`**; `cellX`, `cellY`; **`stiffness_eq_velocity`**, **`stiffness_eq_pairStiff`**: for every probability law and every twist, with no hypothesis, `stiffness β ν τ = −2 log(1 − 2 · pairStiff (cellX) (cellY))`; **`stiffness_eq_ergo`** (the same with the ergoregion written out); **`stiffness_le_iff_velocity`**, **`stiffness_le_iff_pairStiff`** (`stiffness ≤ b` exactly when the ergoregion's share is at most `(1 − e^{−b/2})/2`); **`pairStiff_cell_le`** (from `stiffness_le`: the ergoregion of every cell under every twist has share at most `(1 − e^{−β · fieldEnergy τ})/2`); **`stiffnessBound_iff_pair`** (`StiffnessBound g β b` is that bound for every pinned cell and every twist of field energy at most one). *New, a pair when the period doubles:* `doorStiff x y = −2 log(velocity x y)`, **`doorStiff_double`** (`doorStiff (x², y²) = 2 log cosh(doorStiff x y / 2)`, exact), `two_log_cosh_eq` (`= h − 2 log(2/(1 + e^{−h}))`), `two_log_cosh_lt`, **`doorStiff_double_lt`** (each doubling lowers the stiffness, by close to `2 log 2` while the pair is stiff, and it squares once small). *New, the rungs at the door:* **`doorStiffE_iterate_le`** (after `k` rungs the door's stiffness of an icosian's pair is at most `8 φ^{−4k} · perp/par`, once that is below `2`). *What it gives:* the quantity the stiffness door bounds is a pair stiffness, exactly and for every cell, so the door's hypothesis and the ergosphere are one statement; for a pair, the iteration in the period is a definite map. *Not here:* the iteration in space (`StiffIterationAt`, `IteratesFrom` ask the cells of side `R' ≥ R` from those of side `R`: a cell twice as wide, not a period twice as long; untouched); the infinitesimal `cellStiff` (not joined to `stiffness`); the doors restated for connected groups (the all-group inputs are false at `SO(3) × ℤ/2`); that `√(Z(τ) Z(τ⁻¹)) ≤ Z(1)` for a pinned cell.

**The stiffness doors for connected groups** (`StiffnessConnected`, 2026-11-21, written in the main session; Tom, asked whether to restate the stiffness door for connected groups so that it is no longer vacuous: "Yes, restate it"; no error, no warning, no `sorry`, 9 theorems with no `sorryAx`; `scratch_stiffnessconnected/status.out`). *The check first:* the four doors of the stiffness line (`StiffnessDoor.jointExistenceWithGap_of_pinnedMixing`, `MixingExponent.jointExistenceWithGap_of_mixingByGroup`, `StiffnessIteration.jointExistenceWithGap_of_iterationByGroup`, `ReferenceStiffness.jointExistenceWithGap_of_referenceIteration`) are asked of every simple group and land on `FamilyOwnStart`, which is false at `SO(3) × ℤ/2` (`TwoComponent.not_ownStart`), so their inputs are false as stated (`SO3Defect.not_mixingByGroup`, `not_iterationByGroup`, `not_referenceIterationByGroup`) and the doors vacuous; `ConnectedStart` has `ConnectedGroup`, `StartAt g` (line A's start at penalty one, at one group: one constant and one rate for the family's own tori), `jointExistenceWithGapAt_of_startAt`, `FamilyStartConnected`, `jointExistenceWithGapConnected_of_start`, `not_connected₂`, and only the cube route used it. *New:* `FamilyScaleAt g` (at one group, each lattice of a family eventually has a scale `X` with `a · X ≤ L` whose torus, when at least `X` wide, has doubling defect at most `K e^{−n/X}`), **`startAt_of_familyScaleAt`** (it gives `StartAt g` with the constant `max K 0` and the rate `1/L`; shorter than the all-group proof, since `StartAt` takes one constant); `familyScaleAt_of_coupled`, `familyScaleAt_of_mixing`, `IterationAt`, `familyScaleAt_of_iteration`, `ReferenceIterationAt`, `familyScaleAt_of_reference` (each of the three inputs, at one group, gives the family scale); **`MixingByConnectedGroup`**, **`IterationByConnectedGroup`**, **`ReferenceIterationByConnectedGroup`** (the three inputs asked of the simple connected groups only), doors **`jointExistenceWithGapConnected_of_mixing`**, **`jointExistenceWithGapConnected_of_iteration`**, **`jointExistenceWithGapConnected_of_reference`** to `ConnectedStart.JointExistenceWithGapConnected`; `mixingByConnectedGroup_of_all`, `iterationByConnectedGroup_of_all`, `referenceIterationByConnectedGroup_of_all` (each weaker than its all-group form); **`pinnedMixingAt_iff_ergo`** (the hypothesis of `PinnedMixingAt` in the ergosphere form of `StiffnessPair`: the bound `(1 − e^{−b/2})/2` on the ergoregion's share of every pinned cell under every twist of field energy at most one). *What it gives:* the stiffness line has doors whose inputs are not refuted by `TwoComponent`, since `SO(3) × ℤ/2` is not connected; they land on the terminal at connected groups. *Not here:* any of the inputs (the mixing length the family keeps bounded, the stiffness iteration, the decorrelation, the reference cells' stiffness are open as before: the file changes for which groups they are asked, not what they ask, and does not show they hold for a connected group); the groups with several components (for `SO(3) × ℤ/2`, `CycleDoor.jointExistenceWithGapAt₂_of_SO`); `_of_split` and `_of_directional` are not restated.

**The proof path as a skeleton: four named open steps, the rest proved** (`ProofPath`, 2026-11-21, written in the main session, imported by nothing; Tom, on the routes page listing as live some inputs the tree has refuted: "the vacous statement might not be vacous if we get more infromation on it... can you think about what we have what has changed and talk to me and build a proof path skeleton even if it has sorries that can be filled"; no error, four warnings, one for each named `sorry`; `scratch_proofpath/status.out`). *The path, at a simple connected group:* **P1 `referenceCells_connected`** (open; their renormalisation group redone on pinned, twisted cells, not a reading of it): cells of bounded physical size have stiffness at most a number of the family (`ReferenceStiffness.ReferenceCellStiffnessAt`); **P2 `oneDoubling_connected`** (open; the core): for every threshold `θ > 0` a drop `δ > 0` with `OneDoublingAt g θ δ`: at every coupling, one doubling of the side of a cell lowers its stiffness by `δ` while it is above `θ`; **P3 `decorrelation_connected`** (open; the O(3) paper's second half for the Wilson law): cells of stiffness `θ` give a doubling defect that decays on their scale (`StiffDecorrelationAt`). *Proved in the file:* **`pair_one_doubling`** (a pair in the period obeys the one-doubling law exactly, with `drop θ = 2 log(2/(1 + e^{−θ}))`, from `StiffnessPair.doorStiff_double`); **`iteratesFrom_of_oneDoubling`** (one doubling, repeated, is `ReferenceStiffness.IteratesFrom` from any `h₀`, with the factor `2^⌈(h₀ − θ)/δ⌉` of the side; no rate is asked of `δ`); `referenceIterationAt_connected`, `startAt_connected`, **`jointExistenceWithGapConnected_of_path`** (through `StiffnessConnected` and `ConnectedStart`). *At a simple group with several components:* **P4 `components`** (open; cut the same day to the sectors' time defects, `componentsSectorDefects`, Part IV below): the terminal there; its start is false as stated (`TwoComponent`), the vacuum constant comes out with the number of vacua known (`TwistKept`), and for `SO(3) × ℤ/2` it is done (`CycleDoor`); the general statement is not written. **`jointExistenceWithGap_of_path`**: the terminal, from P1 to P4. `#print axioms`: `pair_one_doubling` and `iteratesFrom_of_oneDoubling` use no `sorryAx`; the three assembled theorems use it, through the four steps only. *What changed with it:* the open core of the stiffness line is now one statement about one doubling, of the same shape as the exact law of a pair, and the all-group terminal has a named place for the groups the earlier starts were false at. *Not here:* any of P1 to P4; the cube route and the word, which are other paths to the same terminal; that `OneDoublingAt` holds at every coupling and side for the worst pin, rather than only from the reference cells on, is part of P2. *The Ricci flow, and how the pair's law outpaces it* (Tom: "do we use ricci flow here on the gap and how it outpaces it as well"; proved, no `sorry`): their RG runs the coupling to the reference level at the one-loop rate, the Ricci flow of the group's metric (`RicciFlow.hatBeta_coarse`), and P1 is that running on our cells; below the reference level P2 does not use the flow, and `ReferenceStiffness` records that its drop has to come from the fluctuations transverse to the commuting directions, the directions whose Ricci curvature (`Ric = casimir/4`) drives the flow (my reading: P2's drop at weak coupling is the flow's step; not proved). For a pair: **`pair_drop_le`** (while stiff one doubling drops the stiffness by at most `2 log 2`, a linear flow in the log of the scale) and **`pair_double_le_sq`**, **`pair_collapse`**, **`pair_iterate_collapse`** (near disorder a doubling squares it, `h ↦ ≤ h²/4`, so after `j` doublings `h ≤ 4(h₀/4)^{2^j}`: faster than any linear flow). *P2 joined to the Ricci flow's step* (Tom: "Yes, join them"): **`flow_doubling_step`** (one doubling of the scale lowers their running coupling by exactly `slope · log 2`, anywhere on the flow; from `RicciFlow.flow_flowTime`), `flowStep_pos` (through their `GaugeGroup.coreSimple` and `RicciFlow.slope_pos`), **`oneDoubling_of_followsFlow`**, **`oneDoubling_of_flow`**, door **`jointExistenceWithGapConnected_of_flow`** (with P1, P3). Open in that form: **`FollowsFlowConnected`** (`StiffFollowsFlowAt g c θ`: one doubling lowers a cell's stiffness by `c` times the flow's step while above `θ`; classically the stiffness is the coupling, `stiffAt_initial`, `c = 1`). It is P2 with the drop named, at least as strong as P2: the step of their own running continued below their reference level. *The time half of the contraction, on their kernel* (Tom: "okay can we solve contraction"; proved, no `sorry`): `ladderStiff s = log(s/(s − 4))`, the stiffness of a ladder value (for a pair `s = 4cosh²τ` and it is `−2 log tanh τ`); **`pair_law_ladderStiff`** (the pair's doubling law sends `ladderStiff s` to `ladderStiff ((s − 2)²)`: `BlockAndCurve`'s tick is the pair law in this variable); **`wilson_stiff_double`** (at every coupling and on every spatial torus, a time ladder past the cusp at `N` is past it at `2N` with `ladderStiff (s(2N)) ≤ 2 log cosh(ladderStiff (s(N))/2)`, from `wilson_tick`); **`wilson_stiff_collapse`** (along `2^j N₀`, `ladderStiff ≤ 4 (ladderStiff (s(N₀))/4)^(2^j)`: once started, the contraction in time is doubly exponential). Not proved: the start, a period of bounded physical size, uniformly in the volume, at which the time ladder is past the cusp by a fixed margin; a start that waits for the volume (`N₀ ≈ log V/m`) gives a rate falling like `1/log V`, so the start has to come from a box of bounded size, the space half (P1–P3). *Keep applying the flow, then drop to the core* (Tom: "we need to compress further down to d=4, d2 down to d=1 which is just the core of the kerr blackhole", "well keep applying ricci flowand drop it yes"): the ladder `8 → 4` (the fold loses nothing, `H4Fold.fold_top_injective`; the squeeze), `4` (the quaternion half-step), `2` (the corners `i`, `ρ`), `1` (the core pair: every cell's stiffness is a pair's, `StiffnessPair.stiffness_eq_pairStiff`, where the doubling law is exact). Open at the bottom rung: **`StiffCorePairAt g θ`** (below `θ` a doubling acts on a cell as on its core pair). Proved: **`flow_then_core`** (the flow above `θ ≤ 4`, the core below it: a side `R' ≤ M R` brings any cell to `θ`, and `j` more doublings to `4(θ/4)^{2^j}`). Two phases because in the stiff regime the pair law's drop (near `2 log 2`) would outrun the running's step (`slope · log 2`) when `slope < 2` (my reading). *The start at `d = 1`, and the hole compressed to a dot* (Tom: "its 1 the kerr hole", "its a dot", "dot and line it has nothing to compare to itself the singularity"; proved, no `sorry`): **`kerr_hole_start`** (a Kerr hole, horizons `y < x`, is past the cusp and the stiffness of its ladder value is its pair stiffness: at the bottom rung the start is automatic, since the over-spun side needs many levels), **`dot_stiff`** (a dot, one level, has stiffness zero: nothing to compare itself to), **`kerr_hole_to_dot`** (under doublings the hole's stiffness tends to zero: it compresses to the dot). What the drop to `d = 1` needs is the cell being its core pair, `StiffCorePairAt`.

**The skeleton's Part II: the code compression as gravity's squeeze** (`ProofPath`, 2026-11-21, main session; Tom: "3 strong 5 weak.. in the heck trace and should be in the code compression"; to the reading "the code compression is gravity's perpendicular squeeze, with the weak √5 between the shells": "Yes, that reading"; "phi 214 releates to the roots"; no error, five warnings, one per named `sorry`; `scratch_proofpath/check_squeeze.out`, `axioms.out`). *The thesis, read for it:* the fold `E₈ → H₄ ⊕ φH₄` carries electromagnetism on the parallel `H₄` (transverse shear) and gravity on the perpendicular `φH₄` (the compression mode, each cascade step compressing the perpendicular directions), `φ` the scale between (Ch 13 §13.1.11, §13.7.3; Ch 4 §4.5, §4.5.2c); the weak force is the ramification of the golden field, `5 = disc ℚ(√5)`, where the golden pair collapses (Ch 9 §9.1.2c); gravity at 7, inert in `ℚ(√5)`, shifts the pair without breaking it (§9.1.2d); gravity's depth is `φ^{−214}`, `214 = 2·107 = 240 − 26`, every `E₈` root but the 26 of the `F₄` matter core (Ch 12; integers a theorem, the selection an identification). *Proved, no `sorry`:* **`gravity_squeeze`** (one level: `par ↦ φ² par`, `perp ↦ φ⁻² perp`, `N = par·perp` kept), **`perfect_iff`** (`B = 0` exactly when `par = perp`, touch zero), **`weak_floor`** (at a defect, `4 sinh²(touch) ≥ 5/N`, from `E8Touch.touch_gap`), **`cusp_add_weak`** (`4 cosh²(touch) = 4 + 5B²/N`: for their cube-fixed pair `sA = 4 cosh²(touch)` and `sA = 4` is touch zero, two equal levels, no gap; an `E₈` level stands above that cusp by the weak 5 times `B²/N`), `weakAboveCusp_iff_readsE8`, `a1gRung_of_squeeze`, `cubeTransferGapAt_of_squeeze` (the cube route's assembly with G in the place of S6). *Open:* **G `weakAboveCusp_connected`**: along every family of a simple connected group, at all large lattices some period `N` has `sA(N) ≥ 4 + 5 B_k²/N(x₀)` for an icosian `x₀` raised `k` levels, `2k ≥ c·aN + 2`: their kernel stands above the cusp by the weak term of `k` levels of gravity's squeeze (it is `E8Touch.A1gReadsE8At` in other words). With the cube route's S5 (`periodDefect_connected`) and P4: **`jointExistenceWithGap_of_squeeze`**. `#print axioms`: the proved pieces use no `sorryAx`; the assembled ones use it through G, S5 and P4 only. *Both counts tried* (Tom: "I'm not sure. try both"): `RootRate c` is G with the rate `c` fixed, so the cube route's rate is `n = 2c` rungs per unit of physical time and a word falls by `φ^{−n/48}` per half unit. **`AllRootsRate`** (`n = 240`, `c = 120`, `φ^{−5}` per half unit) and **`GravityRootsRate`** (`n = 214`, `c = 107`, `φ^{−107/24}`); proved: `gravityRoots_of_allRoots`, `jointExistenceWithGapConnected_of_allRoots`, `_of_gravityRoots` (with S5; no new `sorry`). Against their running: **`depth_gt`** (proved, from `RicciFlow.extinction_gt`, i.e. `bar > 6.5·10⁵` for every `Final`): from their reference level to the end of the flow there are more than `650000/(slope·log φ)` golden rungs, more than 240 at every group with `slope ≤ 5000` and more than `1.6·10⁶` for SU(3) (`casimir = 2N² = 18` in their normalisation, `slope ≈ 0.836`), so neither count is the depth of their families. As a rate in their units, either count asks the A₁g gap to be of order `10²` where their running puts the strong-coupling scale near `e^{−bar/slope}` (physics, not Lean): both are expected false by that margin. A count of roots compares two scales (the thesis's 214: the Planck cell and the electron); pure Yang–Mills has one, and with the reference cell as the Planck cell the depth reading asks `bar ≈ n·slope·log φ`: for SU(3) about 86 at `n = 214` and 97 at `n = 240`, just above the lower branch `1.8 ≤ bar ≤ 84` of the inequality `reference_weak` proves; their delivered families take the upper branch `bar ≥ 8.9·10⁵`. *The Planck cell as the second scale* (Tom: "The Planck cell"; proved, no `sorry`; `scratch_proofpath/depth_numbers.out`): `planckCoupling G n = n·slope·log φ`, the coupling at the Planck cell if the gap lies `n` golden rungs below it, and `planckTime`, its place on their flow (`flow_planckTime`); **`planck_depth`**: from the Planck cell to the end of the flow is exactly `n log φ` of log-dilation; **`planckTime_gt`**: for every family their theorem delivers the Planck cell is coarser than their reference level by more than `(6.5·10⁵ − β_P)/slope` (SU(3): more than `7.8·10⁵`; SU(2): `1.7·10⁶`), so their whole controlled renormalisation group lies below the Planck length and the flow from their reference level to the Planck cell is beyond it, across `84 < β < 8.9·10⁵` where `reference_weak`'s inequality fails; **`planck_gap_eq`**: a gap `φ^{−n}` per Planck length is `e^{−bar/slope}` per unit of their length, whatever `n`. So in their units the two counts give one gap scale; the count places the Planck cell and leaves G, with its rate per family, as it is. *Set aside, not used:* the first Part II of that day (level-167 Brandt traces; Tom: "you're … doing finit again"), kept in `scratch_proofpath/PartII_level167_set_aside.lean.txt`.

**The skeleton's Part III: the steps at the mapped corners** (`ProofPath`, 2026-11-21, main session; Tom, after the reading that energy which cannot pass the photon channel disperses as heat or, if sufficient, reforms as a particle going back and forth: "so only certain anngles are particles which are mapped", "and they should be the steps e.g. lette to words", "Yes, state it"; no error, six warnings, one per named `sorry`; `scratch_proofpath/check_corner.out`, `axioms.out`). *The record it rests on:* an angle closes only at a rational part of a turn ("The walk and phase closure" above: 32 of 38,437 pairs); the letter is an angle at every coupling and at the triangle's corner `π/n` its square is `ladderS n` (`PlaquetteAngle.letterAngle`, `ladder_of_corner`); the class door at the area coupling asks only that the model's link term be no slower than the classes (`AreaClassInput`, `rate_eq_kappa_iff`). *Proved, no `sorry`:* `linkAngle` (`arccos` of a step's link term); `linkTerm_of_corner`; **`cos_sq_corner_le`** (`cos²(π/n) ≤ 3/4` for `2 ≤ n ≤ 6`); **`cos_sq_hexagon`** (`cos²(π/6) = 3/4`, exactly the contraction of a half-step family of norm 3, `kappa_of_three`); **`three_quarters_lt_cos_sq_heptagon`** (the corner `π/7` fails); **`areaClassInput_of_corner`**, door **`jointExistenceWithGap_of_corner`**. For the strong half-step the passing corners are the two- to six-fold ones and the hexagon is the edge. *Open:* **H′ `cornerClassInput`**: every family has, on a half-step family of norm 3 with the Ramanujan bound, a class model of its descent whose step's link angle is a corner `π/n`, `2 ≤ n ≤ 6`; terminal `jointExistenceWithGap_of_cornerPath`. It is at least as strong as `AreaClassInput` and so as `ClassBlockInput`: it fixes the model's coupling at a corner coupling, and the model itself (`proj`, `cond`) is as open as there. The angle is the model's link angle, not the plaquette letter of their kernel (`letterAngle`), which sits at the cusp at their reference coupling. *The corners and the sheet swap* (Tom: "no on the corner and sheet swaps", "turok and harntold and homolomony"; thesis Ch 4 seam items (ii), (x), (xi); proved, no `sorry`): **`cornerPasses_iff_le_six`**, **`cornerPasses_iff_closes`** (for `n ≥ 2` a corner passes the strong classes exactly when `n ≤ 6`, exactly when the `(2,3,n)` triangle closes, `LadderGap.excess n ≥ 0`: the hexagon is the flat one, the Hurwitz `(2,3,7)`, the frustration's 7, the first hyperbolic one); **`linkAngle_zero`** (at zero coupling the step's link angle is `π/2`, the corner `i`; their reference coupling sits at the cusp); **`corner_cells`** (on the fifteen classes the corner `i` is class 0, one `T₂` loop and mass 3, `|Aut| = 4`; the corner `ρ` is class 11, no loop and mass 2, `|Aut| = 6`; class 12 is the `D = −7` wall cell; the sheet swap `Flip167.flip167`, which item (ii) reads as Hartnoll's parity and Turok's CPT sign, fixes all three); **`odd_vanishes_at_corners`** (the sheet-swap-odd sector, the golden pair, vanishes on those classes: item (xi), Hartnoll's Dirichlet condition at the elliptic points). Not joined: the holonomy model of Ch 5 §5.5.5 (`LinkHolonomy`, `ClassHolonomy`). *The Miller planes in their cube group* (Tom: "the miller planes 111 a the 3 colours of the trainages face and the miller plans 100 are the colour by colours frieke involution frobieus swaps", "on the vertexs"; proved, no `sorry`): the three colours are the three space axes, the vertices of the `(111)` triangle, and their cube group (`CubeSkeleton.cubeGroup`, the 48 signed permutations of their `YM.Signed` fixing time; their kernel is invariant under it, `CubeInvariance.heat_cubeAct`) splits along the two families of planes: **`colourSwap`** (the reflection in the `(100)` plane of one axis: a cube move keeping every colour, an involution, commuting with the others: `colourSwap_mem`, `_perm`, `_sq`, `_comm`); **`colourCycle`** (a third of a turn about `[111]`, `0 ↦ 1 ↦ 2 ↦ 0`, order three: the `ℤ/3` of the corner `ρ`; `colourCycle_apply`, `_order`); **`quarterTurn`** (the quarter turn in a `(100)` plane, order four, its square the swap of both of its colours: the `ℤ/4` of the corner `i`; `quarterTurn_sq`, `_order`); **`cube_eq_perm_mul_swaps`** (every cube move is a permutation of the colours times colour swaps). The sheet swap is the same involution (Tom: "its not.. its the cell jitterbugging and the same colour verters create the sheets.. they swap by friend involution as it transforms", "its ricci flow compressing it"): the sheets are the same-colour vertices of the cell as it jitterbugs under the Ricci flow's compression, exchanged by the Fricke involution as it transforms; at 167 `W = (4 6)(7 8)` (thesis Ch 4 §4.5.7; odd sector the golden pair; `U₈` three reflections, `det −1`, spinor lift `S⁺ ↔ S⁻`, `Û² = −I`), and `(7, 8)` is the edge the Ricci flow collapses (§4.6.6). The §4.6.8 Miller colouring is not the sheets; my earlier note that the flip crosses red and blue is withdrawn. The jitterbug and the flow are not in the Lean. *The jitterbugging cell* (Tom: "its the cell jitterbugging and the same colour verters create the sheets.. they swap by friend involution as it transforms", "its ricci flow compressing it", "yes"; proved, no `sorry`): `jitterA t k a b`, the vertex of colour `k` at twist `t` (`k`-th coordinate zero, then `±1`, then `±t`: cuboctahedron at `t = 1`, icosahedron at `t = 1/φ`, octahedron at `t = 0`), `jitterB` the other twist; **`jitterA_sheet`** (the four vertices of a colour make its sheet in the `(100)` plane of its axis), **`face_equilateral`** (the `(111)` face, one vertex of each colour, is equilateral at every twist), **`cycle_jitterA`** (the colour cycle keeps the twist), **`flip_jitterA`** (so does a colour swap), **`quarter_jitterA`** (the quarter turn takes every vertex of one twist to the other: the swap of the sheets), **`jitter_one`** (at the cuboctahedron the two twists are one cell). Not here: the twist as a function of the flow's time; the thesis's flow (§4.6.6) is the Ollivier–Ricci flow on `B₂(167)`, not the coupling's flow of `RicciFlow`. *The triangles give `π`* (Tom: "andn then we stuff at many triangles around the cricle to give pi"; proved, no `sorry`): **`archimedes`** (`n · sin(π/n) → π`, half the perimeter of the inscribed `n`-gon) and **`cusp_distance_pi`** (the corner `π/n` sits at distance `4sin²(π/n)` from the cusp, and `n²(4 − ladderS n)/4 → π²`: the corners close in on the cusp at the rate `π`).

**The skeleton's Part IV: the centre cut** (`ProofPath`, 2026-11-21, main session; after the scope of P1 found their renormalisation group blind to the centre, its walks read through the adjoint, `PathActions.Slot.eval`, its representatives gauge invariant and torus covariant, `Activities.Valid.moves`; Tom: "well maybe why they can't prove it", "time is complex on on the imaginary axis..", "exactly yes our shit works so cut it up and fix it"; no error, six warnings, one per named `sorry`; `scratch_proofpath/check_centre_o.out`, `axioms.out`, the scratch test `CentreCut.lean`, `check_centre2.out`). *What our side sees:* a centre twist in the time direction is a phase in imaginary time; the twisted partition functions are the Fourier transform of the electric-flux sectors (`FluxSplit.twisted_eq_sum`, from `FluxSectors.twTrace_eq_sum_flux`), the sectors are nonnegative (`flux_nonneg`), and phase closure selects the sector with no flux. *P4 cut to the sectors:* `SectorDefectsAt g` (a central `z` of order `q` and three directions such that every joint flux sector's time defect decays along every family, `QuarterTwist.SectorDefectGap`, each sector about its own top); **`jointExistenceWithGapAt_of_sectorDefects`** (proved: the terminal at that group, through `QuarterTwist.brickSectorGap_of_sectorDefect`, `SectorBrick.sumGapFamily_of_brickSectorGap`, `SectorSum.jointExistenceWithGapAt_of_sumGapAt`); P4's `sorry` is now **`componentsSectorDefects`**, that form at a group with several components, in place of the terminal there, and `components` is proved from it. It is the form the record does not refute at `SO(3) × ℤ/2` (`SectorBridge`). *The stiffness line on centre twists* (proved, no `sorry`): `centreStiff D n β s k = 2 log Z − log Z(z^k) − log Z(z^{−k})` on their torus; **`deficit_le_stiff`**, **`phiAt_le_centreStiff`** (at every coupling and side, the vortex deficit is at most half the mean centre stiffness, from `1 − x ≤ −log x` and `k ↦ −k`); **`vortexArea_of_centreStiff`** (area decay of the centre stiffness, `CentreStiffArea`, gives `VortexDecay.VortexArea` with the same constants); door **`jointExistenceWithGap_of_centreStiff`** (`FamilyCentreStiffHalves`, the centre stiffness with `NoFluxDecay`, gives the terminal through `VortexDecay.jointExistenceWithGap_of_halves`). *The `ℤ/2` centre is the core pair* (proved, no `sorry`, on their cubic torus of even side at every coupling): **`twisted_two`** (`Z(z) = Z₀ − Z₁`), **`centre_pair_two`**, **`centreStiff_two`** (the `ℤ/2` centre stiffness is `doorStiff Z₀ Z₁`, the door stiffness of the pair (no flux, flux)): the bottom rung's core pair (`StiffCorePairAt`), for the `ℤ/2` centre, is the pair of its two electric-flux sectors. *What the cut leaves:* the no-flux half is not a centre statement: with the centre element `1`, the only one a group with no centre has, it is line A's torus start itself (`CentrelessDoors.noFluxDecay_iff`), and at `SU(N)` it is the gap of the colour-neutral states, the glueball gap; phase closure takes the flux sectors out of the problem and leaves that gap as it was. The area decay of the centre stiffness is 't Hooft's confinement criterion at bounded physical size, also open.

**The skeleton's Part V: the light cone** (`ProofPath`, 2026-11-21, main session; Tom: "lets think about light the boost cones.. its moving stright the the light cones all the little spiral insight it perfectly twoards gravity it doesn't experimence time, at this scale there is no measurement it needs to measure from the past.. primes give you that but you got to rememebr that that twist is nessisry because hexagons can't tile 3d its the bulk but  its also why we have music its the circle osf fiths"; "Yes, join them"; "take the matter cone and remove the light cone you'll get the mass gap"; no error, six warnings, one per named `sorry`; `scratch_proofpath/check_light_o.out`, `axioms.out`). *What was already there:* their terminal's mass gap is the sentence itself, no spectrum with `p ≠ 0` and `p² < Δ²`, reached from an energy gap by boosts (`WightmanTheory.hasMassGap_of_energy_gap`, `LorentzGap`); a pair of levels has velocity `(x − y)/(x + y) = tanh` of its rapidity, and doubling the period adds the rapidity to itself (`SurfaceGravity.velocity_param`, `velocity_sq`); the light-cone door `jointExistenceWithGap_of_surfaceGravity` asks a floor `tanh(Δ a/2)` on every (vacuum, excited) pair with the slice transfer bridge. Read with it, not joined: the norm-3 half-step `1+i+j+k` turns by exactly `π/3`, the hexagon, and the norm-2 half-step `1+i+j` along `[111]` by the magic angle, twice of which is the tetrahedral angle `cos = −1/3` (`BlockAndCurve.diagFour_angle`, `diagThree_magic`); rh-lean's intake `RH.FifthsCircle` (the same day) has the circle of fifths never closing (`log 3/log 2` irrational, the comma `0 < 12 log 3 − 19 log 2 < 1/64`) and the golden twist returning at the Fibonacci rungs by exactly `φ`. *Proved, no `sorry`:* **`matter_minus_light`** (in the light-cone coordinates `(par, perp)` of the `E₈` lattice the mass is `N = par·perp`: the lattice meets the light cone only at the vacuum, every other point has `N ≥ 1`, and the squeeze keeps `N`: its matter cone with the light cone removed lies on or above the shell `N = 1`, by integrality); **`velocity_lt_one`** (every point off the vacuum moves strictly inside the cone); **`squeeze_speed`**, **`squeeze_boost`** (one level of gravity's squeeze is a boost of speed `√5/3`, rapidity `2 log φ`, since `φ² − ψ² = √5` and `φ² + ψ² = 3`, composed by the relativistic law); **`velocity_sq_E8`**, **`weak_speed_floor`** (`v² = 5B²/(5B² + 4N)`; off the perfect lattice `v² ≥ 5/(5 + 4N)`: the weak floor is a floor on the speed); `tanh_mono`. *The join:* **`SliceReadsBoost`** (open: their (vacuum, excited) slice pairs are boosted over `N` steps at least as far as an `E₈` point raised `k` levels, `c a N ≤ 2k`); **`familySliceVelocity_of_readsBoost`** (it gives the light-cone floor with `Δ = 2c log φ`); door **`jointExistenceWithGap_of_readsBoost`** (with `TimeDefectRoute.SliceTransferBridge`, open, which a block start gives with the proved chess bound). *What it is:* the lattice statements are theorems; the reading is the door's floor in the squeeze's units, `c` levels per unit of physical time, and asks no less than the floor; it is G of Part II on the slice spectra. In the lattice the gap is the mass shell `N ≥ 1`, kept by the boost; in the door it is a rapidity floor per unit time; that their spectrum is a lattice of this kind is the open step.

**The skeleton's Part VI: the thermal side** (`ProofPath`, 2026-11-21, main session; Tom: "yeah but combine it with the thermo", "and the geometry that we ahve developed", "Yes, build it"; no error, six warnings, one per named `sorry`; `scratch_proofpath/check_thermo_o.out`, `axioms.out`). *The setting:* the light-cone door's second input is the bridge T7, the excited states' part of the pairs at the torus's own period; with the proved chessboard bound it follows from `FamilyPeriodDefect`, the time defect at the own period vanishing (`familyChessDefect_of_bound`, `sliceTransferBridge_of_chessDefect`). One variable, `t = tanh(β/2)` with `β` the gap times the period, carries the light cone, the thermodynamics and the geometry. *Proved, no `sorry`:* **`velocity_gibbs`** (a pair's velocity is the difference of its two Gibbs populations; for `(1, e^{−β})` it is `tanh(β/2)`, the polarisation of a two-level system); **`pair_defect_lorentz`** (a pair's time defect `2 log(x + y) − log(x² + y²)` is `log(2/(1 + v²))`: zero on the light cone, `log 2` at rest); **`spectrum_p_le_thermal`** (on any spectrum whose excited levels are at most `ρ` times the vacuum, the time defect at `N ≥ N₀` is at most `2ρ^{N − N₀}` times the excited weight at `N₀`: energy against the count of states); **`defect_le_thermal`** (on their torus, through the spectra of `SliceGaussLaw.slice_spectrum`: a velocity floor `tanh(δ/2)` and a count `K` at `N₀` bound the time defect at every `N ≥ N₀` by `2K e^{−δ(N − N₀)}`); **`familyPeriodDefect_of_thermo`**, **`sliceTransferBridge_of_thermo`**; doors **`jointExistenceWithGap_of_lightThermo`** (inputs: the velocity floor and `FamilyBelowHagedorn`) and **`jointExistenceWithGap_of_boostThermo`** (the squeeze's boost of Part V and the count). *Hagedorn and the geometry* (proved, no `sorry`): `zV`, the single-letter function of the free gauge field on `S³` (`HagedornGibbsBias`); **`hagedorn_tanh`** (`1 − z_V(e^{−β}) = (3t² − 1)/(2t³)`, from `letter_tanh_form`); **`below_hagedorn_iff`** (the count converges, `z_V < 1`, exactly when `t² > 1/3`); **`hagedorn_at_magic_angle`** (the Hagedorn point is `t² = cos²θ`, `θ` the turn of the norm-two half-step `1 + i + j` along `[111]`, whose double is the tetrahedral angle, `BlockAndCurve.diagThree_magic`: the step that does not close in three dimensions); **`unit_defect_beats_hagedorn`** (an `E₈` point of mass one off the perfect lattice moves at least at `√5/3`, the squeeze's speed, above `1/√3`). *Open:* **`FamilyBelowHagedorn`**: their tori grow in physical units, and at all large lattices the excited weight of their time transfer spectra at a period `N₀` of physical length at most `L₀` is at most `K` (`SliceEntropy`). *What it leaves:* the bridge is no longer a separate input on the light-cone door; a count of excited states at one period of bounded physical length, uniform along the family, replaces it. That count is the lattice side of the Hagedorn sum; the free computation on `S³` is a model, not their kernel, and nothing joins the two. Their physical side is `period p` (spacing `1/denominator N`, `side = period p · denominator N`, `CubeA1gLevels`' account), which runs through all large volumes along `o.fuse`; its growth is asked in the input, not proved. The velocity floor is as open as in Part V.

**The skeleton's Part VII: quantum gravity's rungs, driven by the flow** (`ProofPath`, 2026-11-21, main session; Tom: "didn't I have quantum gravity defined", "that with ricci flow should show you something", "Yes, build it", "yeah the flows just pushes forward it creates the torus.. think of the higgs field being pushed throuhg the center and curling around the ends"; no error, six warnings, one per named `sorry`; `scratch_proofpath/check_rungs_o.out`, `axioms.out`). *The definition he gave:* `ErgoStiffness` (the same morning): "the stiffness is the erosphere and before it changes down a run e.g. the fundemental quantization of quantum gravity"; on `E₈` the stiffness takes only the rung values `1/(1 + φ^{4k} par/perp)` (`stiffE_iterate`): it holds, then drops a whole rung. The thesis takes the same stance in Ch 11 §11.6.8e (the discrete structure is the quantum gravity, GR its coarse-grained shadow). *The reading:* their running only pushes forward, one doubling lowering the coupling by `slope · log 2 > 0`; a quantised stiffness cannot move by less than a rung, so it holds until the flow pushes it off its rung and then drops a whole one; above a threshold there are finitely many rungs, so the uniform drop P2 asks for comes from the quantisation, with no rate asked of the flow. *Proved, no `sorry`:* **`rung_step`** (on a strictly increasing unbounded ladder, if the stiffness is quantised on it, `StiffOnRungsAt`, and falls within `M` doublings, `StiffFlowsAt`, a cell on the rung `k + 1` above `θ` is on the rung `k` after `M` doublings), **`rung_descent`**, **`iteratesFrom_of_rungs`** (`ReferenceStiffness.IteratesFrom` from any `h₀` within the factor `2^{M k}` of the side); **`flows_of_followsFlow`** (cells following their running at any rate `c > 0` fall at every doubling); **`goldenLadder θ k = θ φ^{4k}`** (strictly increasing, unbounded, `goldenLadder θ 0 = θ`) and **`e8_odds_golden`** (the odds of the `E₈` stiffness after `k` levels times `φ^{4k}` are the starting odds: in the odds the rungs of `E₈` are the golden ladder). Doors **`jointExistenceWithGapConnected_of_rungs`**, **`jointExistenceWithGap_of_rungs`** (P2 replaced by `RungsConnected`; P1, P3, P4 as they stand). *What it trades:* P2 asked a uniform drop at every doubling; this asks only that the stiffness be quantised and that it fall. The quantisation of their cells' stiffness is the open content: the `E₈` ladder is a theorem about icosians in the odds of the pair stiffness, `StiffAt` is in the units of the infinitesimal `cellStiff`, and joining the two is part of the open input. One turn of the flow round Tom's torus as one rung is my reading, not a statement.

**The skeleton's Part VIII: what the attempts found** (`ProofPath`, 2026-11-21, main session; Tom, after I counted that every form ends at the same core, the bound uniform in volume and coupling at bounded physical size: "try a bunch of shit"; no error, six warnings, one per named `sorry`; `scratch_proofpath/check_attempts_o.out`, `axioms.out`). *Two of the day's inputs are very likely false as stated, and both are rescued:* **`not_onRungs_of_continuous`** (proved): if at some side the least bound of the cells' stiffness is continuous in the coupling on an interval and crosses from at most the lowest rung to above the next, Part VII's `StiffOnRungsAt` fails (intermediate value theorem). The least bound is a Gibbs average, continuous in `β`, and grows with the coupling (physics, not proved here), so one ladder for every coupling is very likely false; a ladder per coupling with the number of rungs above the threshold bounded uniformly is what rescues it, and that uniformity is P2's content. Part VI's `FamilyBelowHagedorn` asks the count of excited states bounded at a fixed physical period on tori that grow; at a fixed temperature the excited weight grows with the volume (the free energy is extensive), so it is very likely false. The rescue is the window a gas of excitations needs, `log(volume)/m`: **`FamilyBelowHagedornLog`** (the count at a period of physical length `L₀ + c log(physical side)`), **`belowHagedornLog_of_belowHagedorn`** (it asks less), **`tendsto_sub_log`**, **`familyPeriodDefect_of_thermoLog`**, door **`jointExistenceWithGap_of_lightThermoLog`** (proved): the torus's period, linear in its side, beats the logarithm.

**Five modules promoted from the day's scratch** (2026-11-21; Tom: "why the fuck is it scratch", "how mmuch other shit is in scratch"; each compiled alone with its olean, no error, no `sorry`, no `sorryAx`; `scratch_stitch/promote_*.out`; `scratch_stitch/scratch_vs_ymgap.py` lists every scratch theorem not in `YMGap/`, and what is left there is test lemmas and stub copies). **`CodeLevels`** (blocks): the paper's Hamming code is the character table of `(ℤ/2)³` (`hamming_eq_characters`; the same fact as `CellCode.hamming_eq_cell` through `plaqEven_iff_affine`, which was already here), a nontrivial character splits the eight sectors four against four (`twist_splits_four`), the cube's 48 symmetries are automorphisms of the code (`cube_preserves_hamming`), and **`code_kept_every_level`**: at every level of every selected history their activities are carried by every lattice symmetry (`Selected.represents` → `Conv.good` → `Lawful.labels` → `Valid.moves`) and on the doubling cell, where `−x = x`, each such symmetry is an affine map of `𝔽₂⁴` that maps the cell's code into itself (`act_two`, `affine_two`, `plaqEven_affine`). A symmetry statement: which states mix at every level, not how fast. **`CellStiffDeriv`** (lattice-law; an Opus agent, recompiled here): a pinned cell's stiffness is minus the second derivative of its free energy in the twist (`cellStiff_cell_eq_neg_deriv2`, abstract form `C2Family.neg_deriv2_logZ`), the finite stiffness over `h²` tends to it (`tendsto_stiffness_cell`), and `StiffAt` is a bound on that curvature (`stiffAt_iff_neg_deriv2`): P1's first piece, joining the units of `StiffnessIteration` and `PinnedStiffness`. **`SO3Lift`** (trace; an Opus agent, recompiled here): `ad : SU(2) →* SO(3) ⊕ 1₄`, continuous, onto, kernel `±1`; Haar carries over (`map_ad_probHaar`); their `SO(3)` Wilson action at `β` is `SU(2)`'s adjoint action at `3β/7` (`price_ad_adj`, `energy_ad`, `partition_SO_eq`); the cube identity in their conventions (`cube_bianchi`) and **`monopole_weight`**: a cube whose six face signs multiply to `−1` costs at least `5β/81`. No gas expansion yet, and nothing on `SliceDoubling.defect (G := SO)`. **`E8Matrices`** (blocks; an Opus agent, recompiled here): the rest of Moxness's paper (PDF numbering): the physics rotation (11), the fermionic and bosonic trialities (12), (13), the basis (14), the sign masks (17), (18), the charge formula and the particle column of all 256 rows. Holds: the fermionic triality has order three, permutes the roots and cycles the generations keeping every other bit (`ferm_generations`, `ferm_symbols`); every octonion sign mask follows the paper's rule (`masks_predicted`); negation toggles the bar and negates the charge (`neg_symbols`). Fails on the paper's own print: the bosonic triality (13) is not a symmetry (`bos3_root_count`: 26 of 240), the charge formula takes `±4/3` on six generation-2 rows (`charge_out_of_range`) and disagrees with the printed charges outside generation 1 (`charge_mismatch_counts`). **`E8ColourMatch`** (blocks; imported by nothing, as it imports `ProofPath`): the permutation part of the bosonic triality's colour block is `ProofPath.colourCycle`, a third of a turn about `[111]` in their cube group (`recon_eq_colourCycle`); the printed block is not a permutation (`printed_eq`). *The particles under the fold* (receipt `scratch_particles/foldcount.out`): all six colour-charged gluon roots and both `W` roots fold into `H₄/φ`, while `B` and the three Higgs-like scalars fold into `H₄`; quarks lean to `H₄/φ` (90 against 54). Root sums of a quark and an antiquark of matching colour (`scratch_particles/mesons.out`) land on the vacuum (a particle and its own antiparticle), on lepton and boson roots, or on norm-16 vectors: on this assignment the root lattice does not hold mesons as sums.

## The mixing length against their running coupling (2026-11-18)

Tom: "try it and attack family start"; "are you … reading the … dag we have a lot more to work with". The start
`FamilyOwnStart` (`BoxDoor.lean`) is factored by `StiffnessDoor.lean` into `PinnedMixing X K` (at every coupling the
doubling defect of every cubic torus of side `n ≥ X(b)` is at most `K e^{−n/X(b)}`, `b` the stiffness bound, `2β`) and
`MixingLength X` (along every family `a · X(2β)` stays bounded). The second is about the family's couplings and
spacings only, and their library pins those: `History.Selected.running` says that for every `ε > 0`, eventually,
`|β − hatBeta| ≤ ε · scale`, with `hatBeta = bar + slope · log(1/a)` and `slope = 11 C_A/(24π²)`, the one-loop running
of asymptotic freedom (`YM/RG/History.lean`, `YM/PertExtension/Running.lean`).

**The exponent** (`MixingExponent.lean`). For a mixing length `X(b) = C₀ e^{κb}`, along every family `a · X(2β)` stays
at most `C₀ e^{2κ·bar}` when `2κ · slope < 1` (`bounded_below_exponent`) and exceeds every bound when `2κ · slope > 1`
(`unbounded_above_exponent`). The threshold `κ* = 1/(2 slope) = 12π²/(11 C_A)` is sharp.

**One mixing length for all gauge groups is too much.** `StiffnessDoor`'s pair uses one `X` for every simple group. In
the exponential form `MixingLength` then forces `2κ · slope_g ≤ 1` for every group with a family
(`slope_le_of_uniform`), and `slope_g` is proportional to the Casimir, which grows with the group. The door is
restated with the mixing length chosen after the group: `MixingByGroup` gives `FamilyOwnStart` and the terminal
(`ownStart_of_mixingByGroup`, `jointExistenceWithGap_of_mixingByGroup`); `StiffnessDoor`'s pair implies it
(`mixingByGroup_of_uniform`); `MixingLengthAt g (C₀e^{κb})` is a theorem whenever `2κ · slope_g < 1`
(`mixingLengthAt_exp`) and false above (`not_mixingLengthAt_exp`).

**What it means for the start.** A mixing length is at least a correlation length, and the family's correlation
length in lattice units grows like `1/a ≈ e^{(β − bar)/slope}`: so `κ ≥ κ*` *[physics, not Lean]*. With the sharp
threshold the start sits exactly at the asymptotic-freedom exponent: `PinnedMixingAt` has to give decay on the scale
of the true correlation length, up to a factor `e^{o(β)}`, and whether that factor is allowed is decided by the
subleading running, which their library does not pin. In the stiffness variable the number to reach is
`κ* = 12π²/(11 C_A)`; the O(3) paper's mixing length `C e^{(4π − η)b}` is the exponential form, about a factor two
off against the O(3) running (`StiffnessDoor`, header).

**The laboratory** (`scratch_own_start/`). Four dimensions cannot be measured by exact transfer matrices (the method
stops at a 2×2×2 slice) or by a Monte Carlo (the defect is an exponentially small difference of free energies).
Two dimensions, SU(2), exactly (Migdal's character expansion), along a continuum family with the physical side `L`
fixed as the spacing goes to zero: the defect converges to the continuum one and falls as `e^{−(3/8)L²}`, the
fundamental string tension, so the two-dimensional start holds with any rate once the cube is a few `1/g` wide; at
`L = 1` it is `0.77` at every spacing. The statement is not mis-stated; two-dimensional Yang–Mills has no propagating
gluons, so nothing four-dimensional is tested.

**What it does not do.** `PinnedMixingAt` is proved for no mixing length; nothing here bounds a partition function.
The lower bound "a mixing length is at least a correlation length" is in words.

Checked 2026-11-18: `MixingExponent.lean` compiled alone with `lake env lean -M 20000 -o`, no errors, no `sorry`;
`#print axioms` (`scratch_own_start/axioms_mixing.out`) gives only `propext`, `Classical.choice`, `Quot.sound`. The
conditional terminal `jointExistenceWithGap_of_ownStart` checks the same (`scratch_own_start/axioms_ownstart.out`).

## The start split by the centre (2026-11-18)

Tom: "…/rh-lean/literature/papers/bootstrap.md has the anwer"; "read more of the paper and try and solve"; "Yes, write
the split". The paper (*The spinless modular bootstrap at large central charge*, hexagon:2611.00174) was read in
§1–§2.5, §6.1–§6.2, §11 and the opening of appendix A, on top of the earlier sessions' reading recorded in PLAN §2 H.

**What it can and cannot give.** Its machinery is a crossing equation between two expansions with nonnegative weights,
through a Fourier transform (functionals are eigenfunctions of it; the vacuum is a Cardy continuum in the other
channel), and potential theory on a strip uniform in the large parameter. Its theorems are upper bounds on a gap. The
lattice's own crossing, the exchange of the time axis with a spatial one under reflection positivity, is satisfied by
abelian `U(1)` at weak coupling, which has no mass gap (Guth 1980; Fröhlich–Spencer 1982; recalled, not looked up): so
crossing and positivity alone cannot give the start. The crossing `SU(N)` has and `U(1)` does not is 't Hooft's: the
electric flux sectors are the finite Fourier transform of the twisted (magnetic) partition functions, with
nonnegative weights on both sides, proved on their transfer kernel in `FluxSectors.lean`.

**The split** (`FluxSplit.lean`). Finite Fourier inversion gives `Σ_k Z_twisted(z^k) = q Z₀` (`sum_twisted`), so the
excited flux sectors carry exactly the mean vortex deficit: `Z − Z₀ = Z Φ` with `Φ = (1/q) Σ_k (1 − Z_twisted/Z)`
(`excited_eq`, `excited_wilson`). With `log x ≤ x − 1` the start's defect on the cubic torus of even side `n` and its
double is the no-flux defect `D₀ = log Z₀(n) − log Z₀(2n)/16` up to `Φ(n)/(1 − Φ(n))` above and
`Φ(2n)/(16 (1 − Φ(2n)))` below (`doublingDefect_split`; the upper half for `StiffnessDoor.doublingDefect` is
`doublingDefect_le_split`). So `PinnedMixingAt` splits into the decay of the vortex free energies `1 − Z_twisted/Z` (the
Tomboulis–Yaffe criterion of confinement: `TomboulisYaffe.lean`, `VortexMerge.lean`, `VortexChain.lean`,
`KanazawaTheorem2.lean`, `KanazawaEndgame.lean`; the last gives the inequality
`|⟨W(R×T)⟩| ≤ ((d²)^{RT/n²} + 1)(1 − ⟨F⁰⟩)^{RT/n²}` for every gauge group, `tomboulis_yaffe`, and `WilsonAreaLaw.lean`
joins it to `VortexDecay.VortexArea`: the vortex area law gives the area law for Wilson loops along the family,
`familyWilsonArea_of_vortexArea`) and the decay of
the no-flux defect (the gap among the states without flux). The flux states that carried the defect on the exact tori
(`scratch_small_torus/`, `scratch_own_start/`) are the first part.

**What it does not do.** The sectors are those of one flux direction; the no-flux sector still holds the flux along
the other two, and the split by all three needs the action of `(ZMod q)³`. Neither half is bounded, and `Φ < 1` is
assumed.

**The door from the two halves** (`SplitDoor.lean`; Tom: "…/2611.00175v1.pdf"). The Hawking–Page paper
(hexagon:2611.00175) works on `S³`, where "electric flux lines that leave a charge have nowhere to end": every physical
state is a singlet, the trace is an average over the holonomy round the time circle, and the confined phase is the one
in which every winding is massive, `1 − z_n(x) > 0`, with `Z = ∏(1 − z_n)⁻¹` a gas of words falling with the lowest
letter. On a torus the split has exactly its two pieces: the flux half `Φ`, which `S³` does not have and which is
small when the windings round space are massive (the centre-symmetric phase, the Tomboulis–Yaffe line), and the
no-flux half `D₀`, the gas of words (row I1 of PLAN §2 I, `TimeDefectRoute.FamilyDominated`). `FamilySplitStart` asks,
on the family's own torus, `Φ(n) ≤ min(½, (c/4)e^{−ΔL})`, `Φ(2n) < 1` and `D₀(n) ≤ (c/2)e^{−ΔL}`;
`ownStart_of_split` gives `FamilyOwnStart` and `jointExistenceWithGap_of_split` the terminal (standard axioms,
`scratch_own_start/axioms_splitdoor.out`). Both halves are open; the flux is along one direction; a central element
of order `q + 1` is asked in the statement.

**The vortex deficit** (`VortexDecay.lean`; Tom: "attack the vortex deficit"). The flux half `Φ` is the base of the
Tomboulis–Yaffe bound, `TomboulisYaffe.vortexDeficit` (`deficit_eq_vortexDeficit`), the quantity `KanazawaTheorem2`
turns into an area law. Its decay at the family's coupling is the confinement problem and is not proved; the
properties the Tomboulis–Yaffe chain uses cannot alone close it (the `Q8` model of `KanazawaTheorem2`). What is proved
is how little the start needs: `FamilySplitStart` asks decay linear in the physical side, and the Tomboulis–Yaffe
criterion, `Φ ≤ K e^{−ρL²}` (`VortexArea`), gives it along the family because the physical side is unbounded
(`area_le_min`). With the no-flux half (`NoFluxDecay`) and one choice of centre data, `splitStart_of_halves` and
`jointExistenceWithGap_of_halves` give the terminal (standard axioms, `scratch_own_start/axioms_vortexdecay.out`). So
the vortex free energy growing like `ρL²` is one input for both the area law and the flux half of the gap; what the
gap needs beyond confinement is the no-flux half.

**The no-flux half** (`BoxFromDirections.lean`; Tom: "attack the no-flux half"). The no-flux half is a box defect in
four directions; the letters line (`HolonomyTrace.lean`, the Hawking–Page mechanism) bounds one-direction defects,
`p ≤ 2B` for a trace dominated by a confined holonomy integral with every winding massive. `TraceDoublingFour`
compares the two one way (`D_le_delta`); the other way is proved here: one-direction defects at most `ε` give a box
defect at most `(2^d − 1)ε`, `15ε` in four directions (`delta_four_le`, from the telescoping `B_insert_last`, with no
positivity), so letters in every direction give `Δ ≤ 30 max B` (`delta_four_le_letters`). With it the no-flux half is
stated as `NoFluxDirections` (a four-period extension of the no-flux log-partition function whose one-direction
defects decay) and gives `NoFluxDecay` (`noFluxDecay_of_directions`; standard axioms,
`scratch_own_start/axioms_boxdirections.out`). What is not here: the 't Hooft twist on tori with four periods (the
sectors of `FluxSectors` are on cubic slices) and the domination itself, which is the open physics.

**The start from one-direction defects** (`DirectionalStart.lean`; Tom: "look at what it connects to in the ymgap lean
please"; "Yes, write the door"). Their tori with four periods, `TorusExtension.torusL`, satisfy the positivity of
`TraceDoublingFour` (`torus_positivity`). Along the chain from the cube, one direction at a time, the box defect is
`8 D₀ + 4 D₁ + 2 D₂ + D₃` (`delta_chain`), so the start is at most `15/16` of the largest of four one-direction
defects (`start_le_directional`), and with `FluxCost.doublingDefect_ge_time` it is at least half the first. Each is a
time defect (`torusL_line`): the family's own on the cube (`SliceDoubling.defect`), and on tori with periods
`(2n,n,n,n)`, `(2n,2n,n,n)`, `(2n,2n,2n,n)` for the others. `FamilyDirectionalStart` gives `FamilyOwnStart` and the
terminal (`jointExistenceWithGap_of_directional`; standard axioms, `scratch_own_start/axioms_directional.out`). The
letters line (`TimeDefectRoute.FamilyDominated`) reaches the terminal today only through the open T7; through this
door it would need no T7, but domination also on the three anisotropic cross-sections, which `SliceDominated` does not
cover. Those tori are not tori of the family (PLAN fact F6: the bare coupling is shot per volume, and `partition_eq` is
exact only on the family's own cube at its own coupling), so the defects are also asked as a property of the theory at
one coupling, on every torus whose periods exceed a mixing length (`DirectionalMixingAt`), and the family enters
through `MixingExponent.MixingLengthAt`, whose exponent their running fixes (`directionalStart_of_mixing`,
`jointExistenceWithGap_of_directionalMixing`).

**The family's own volumes** (`FamilyDoubling.lean`; Tom: "you're not thinking or looking how to do this proeply";
"we have this"; "Yes, rewrite it"). The level-0 theory is `ReferenceLevel.lean`'s: one lattice theory at unit spacing
for every cutoff and volume, with coupling `bar` (`History.reference_coupling`), on which line B states `ReferenceGap`;
and `periodZ_own_eq_level` (`BlockPeriod.lean`) carries the family's own torus to every level. Added: two volumes at
one cutoff have couplings within `2 Σ drift` at level `m` (`beta_sub_le`) and share the path data at level 0
(`level0_shared`); in their `book` the periods are `4(M + i + 1)`, so doubling a period stays in the schedule
(`book_period_double`) and the side doubles (`side_double`): the doubled cube is a torus of the family, at its own
coupling; and the doubling defect between the two family tori is the doubling between the reference theories of the two
volumes (`nativeDefect_eq_level0`; standard axioms, `scratch_own_start/axioms_familydoubling.out`). Open: the two
reference densities' activities are per torus, and nothing says they are one local functional; and a door from this
native doubling, which would run the trace route at level 0 (positivity of the level law, F2) or go through line B.

Checked 2026-11-18: `FluxSplit.lean` compiled alone with `lake env lean -M 20000 -o`, no errors, no warnings;
`#print axioms` (`scratch_own_start/axioms_fluxsplit.out`) gives only `propext`, `Classical.choice`, `Quot.sound`. It
imports `FluxSectors.lean`, which is another session's and not committed.

## The Golay code: the rung after E₈ (2026-11-18)

Tom, on the code page's `[7, 4, 3]` and `[8, 4, 4]` (`E8Names`): "look up the golay code and see if that is there as
well at higher compression or lower"; then "port the golay code into ym_gap", "Yes, prove it" (the construction from 23)
and "prove the 759 octads in lean". The extended binary Golay code `[24, 12, 8]` keeps the rate of `E₈`'s code (half
the letters carry the message) at three times the length, and has minimum distance `8` against `4`: it corrects three
errors where `E₈`'s code corrects one. It is the next rung of the ladder `[7, 4, 3]`, `[8, 4, 4]` (`E₈`), `[24, 12, 8]`
(Leech), not a different compression.

**The port** (`GolayCode.lean`). rh-lean carries the sphere-packing project's dimension-24 uniqueness layer
(`intake/raw/thesis_rh/lean_rh_final/SpherePacking/Dim24/Uniqueness/BS81/CodingTheory/`, Lean 4.28 with the module
system). Its `GolayConcrete.lean` is copied whole with the five definitions and three lemmas it uses from `Defs.lean`,
`GolayBounds.lean` and `GolayDefs.lean`; at this pin the module markers (`module`, `public`, `@[expose]`) go, and one
`simpa` becomes `exact` (simp no longer folds `fun i => mx i + my i` into `mx + my`; the two are definitionally equal),
all in `GolayCode.pin.diff`. The code is the range of the systematic encoder `m ↦ (m | m X)`, `X` the `12 × 12` matrix
of the Paley biplane `2-(11, 5, 2)` on `ℤ/11`, whose blocks are the translates of `{1, 3, 4, 5, 9}`, the nonzero squares
mod 11 (`squareSet_eq_squares`, added). `isExtendedBinaryGolayCode_extendedBinaryGolayConcrete`: linear, `2¹²` words,
minimum distance `8`, the last by the kernel over the 4095 nonzero messages in sixteen chunks.

**The construction from 23** (`GolayQR.lean`). The span of the 23 cyclic shifts of the indicator of the nonzero
squares mod 23 (`qrSet_eq_squares`) is, by Sage, `QuadraticResidueCode(23, GF(2))`, the cyclic code with generator
polynomial `x¹¹ + x⁹ + x⁷ + x⁶ + x⁵ + x + 1` (the Lean takes the span as the definition). Extended by a parity digit and
relabelled by a bijection `sigma` of the 24 coordinates (found by Sage), it is the code built from 11:
`extQRCode_eq_golay`, `golay_eq_extendedQR`. The two inclusions are kernel checks: each shift lands in the Golay code
(`shift_mem`; the code is systematic, so membership is a finite check) and each of the twelve Golay generators is a sum
of shifts (`basis_eq`); linearity does the rest. So the prime 23 gives the code of length `23 + 1 = 24` directly.

**The 759 octads** (`GolayOctads.lean`). `weight8Words_card`: exactly 759 words of weight 8; `octads_card`: 759
different supports. The messages are numbered by `ℕ` (bit `i` of `n` is letter `i`); `countFrom` counts by recursion
on `ℕ`; the sixteen chunks of 256 are counted by the kernel (`130, 80, 80, 40, 80, 40, 40, 16, 80, 40, 40, 16, 40, 16,
16, 5`) and taken off one at a time (`countFrom_step`, `count_total`). Two things learned on the way: a single
`Finset` count over `Fin 4096` stalls the kernel; and a step that regroups the sum (`simp`, `norm_num`, or a `show`
comparing `130 + (80 + X)` with `210 + X`) makes the kernel evaluate `countFrom` itself and run out of memory, so the sum
is left nested and the kernel only adds numerals. The count reaches the messages through `Fin.valEmbedding` and
Mathlib's `finFunctionFinEquiv` (`msgEquiv`, `msgOfNat_val`).

Receipts: `scratch_golay/` (the compile logs, `#print axioms` of each module, standard axioms only; `weights.py`, the
weight distribution `1, 759, 2576, 759, 1` by enumeration; `qr23.sage`, `qr23_name.sage`, the QR code and the
relabelling). Joins nothing to the gauge field or to the classes at 23 of `Level23`; the 759 count is
`3 · 11 · 23`, arithmetic only. Not here: the Steiner system `S(5, 8, 24)` (it follows from 759 and minimum distance 8
with rh-lean's bound `weight8_codewords_le_759_of_minDist_ge`, not ported), the other weights as theorems, the
uniqueness, the Leech lattice. Not on a route.


## The slice, the loop, the cell and the classes (2026-11-16)

These thirteen modules were added on one day, and until now the README named them only in a note. Two are on a
route. `SliceGap.lean` bounds the submission's transfer kernel between `e^{−βE}` and `1` and gives the Wilson
partition functions of one box a gap in time at small `β`; `SliceDoubling.lean`, on it, carries the doubling
inequality of `TraceConcentration.lean` to those partition functions. The trace route's doors use their bounds.
`WindingCopies.lean` and `ChargeConjugation.lean` are an identity of the same traces and a symmetry of the same
kernel. `WilsonSelection.lean` and `RectangleSpans.lean` show that a planar Wilson loop vanishes at strong coupling
to the order of its area, and `ZeroMomentumGap.lean` narrows what the mass gap asks under the Wightman axioms.
`PlaquetteCell.lean` and `NormTwo.lean` count plaquettes, the Fano plane and the half-step of norm two;
`PolyakovClasses.lean`, `LinkHolonomy.lean` and `TwoPlaces.lean` put phases, links and letters on the lattice classes
of `LatticeClasses.lean`; `HagedornGibbsBias.lean` is a thesis file of polynomial identities. None of them proves the
mass gap: every door the two on-route modules feed assumes statements that are not proved here (closed statements of
status "hypothesis", or predicates), and the terminal
`YangMills.JointExistenceWithGap` rests on the project's one `sorry`, `YangMills.wordLossContraction`.

### `SliceGap.lean`: A gap in the time direction for the Wilson transfer kernel at small `β`

**Kind.** Theorem (main ones: `quadZ_mem`, `closed_replicate_bounds`, `periodZ_bounds`, `periodZ_defect_one`,
`gap_of_bounds`, `slice_spectrum_gap`). No step is a kernel Computation, and nothing is Imported.

**What it proves.** One time step costs at most `E = stepEnergy a n`, twice the number of spatial plaquettes plus
twice the number of spatial links of a slice. `potential_mem`, `transition_mem`, `weight_le_one`, `exp_le_weight`,
`heat_eq_heatR`, `heatR_le_one`, `exp_le_heatR`: for `β ≥ 0` the transfer kernel `heat` is real and lies in
`[e^{−βE}, 1]`. **`quadZ_mem`**: `cᴺ ≤ Tr Aᴺ ≤ Cᴺ` for every quadrature matrix of a real kernel with values in
`[c, C]`; **`closed_replicate_bounds`**: the same for the cyclic integrals. **`periodZ_bounds`**:
`e^{−βEN} ≤ Z(N) ≤ 1` for the Wilson partition functions with time period `N ≥ 1`. **`periodZ_defect_one`**:
`Z(1)² ≤ e^{2βE} Z(2)`. `p_one_le`, `gap_of_bounds`: a spectrum with `Z 1 ≤ C` and `c² ≤ Z 2` has
`p 1 ≤ 2(log C − log c)`, and a gap when that is at most `1/4`. **`slice_spectrum_gap`**: for `β ≥ 0` with
`8βE ≤ 1` there are finite spectra whose traces converge to `Z(N)`, each with every other eigenvalue at most `4βE`
times its largest.

**The proof, in words.** `trace_pow_succ` writes `Tr Aᵐ⁺¹` as a sum over index sequences of products of quadrature
masses times a cyclic product of kernel values (their `TimeKernel.measureWeight`). The masses are nonnegative and sum
to one (`mass_sum`), so the trace is an average of products of `N` kernel values, each in `[c, C]`: that is
`quadZ_mem`. `closed_replicate_bounds` passes to the limit with `SliceGaussLaw.quadZ_tendsto`. For the Wilson kernel,
`weight_eq_exp` writes the weight as `exp(−β(potential/2 + transition + potential/2))`; each plaquette price is in
`[0, 2]` (`G.price_range`), and integrating over the threads (`integral_mono`) gives the kernel bounds.
`periodZ_bounds` is `closed_replicate_bounds` with `c = e^{−βE}`, `C = 1`; `periodZ_defect_one` combines its cases
`N = 1` and `N = 2`. For `slice_spectrum_gap`, `SliceGaussLaw.eventually_spectrum` gives a spectrum for each large
quadrature, `quadZ_mem` gives `Z 1 ≤ 1` and `e^{−2βE} ≤ Z 2`, and `gap_of_bounds` (through
`TraceConcentration.Spectrum.ratio_pow_le`) turns the defect `2βE ≤ 1/4` into the ratio `4βE`.

**Route.** On a route (14 of its 18 theorems are used by a door's proof). The proofs of 37 doors use it. The four
theorems no door uses are `p_one_le`, `gap_of_bounds`, `periodZ_defect_one` and the headline `slice_spectrum_gap`:
the routes use the bounds, not the gap. `periodZ_bounds` is used by `SliceDoubling.periodZ_pos`, and
`closed_replicate_bounds` by `TorusLeaf.gZ_bounds` (11 doors). One chain, from `dag/graph.jsonl`: `periodZ_bounds` →
`SliceDoubling.periodZ_pos` → `TimeDefectRoute.sliceRatio_of_timeDefect` (assumes the predicates
`OpeningTraceWilson.WilsonDiagonalGrowth` and `OpeningTraceWilson.WilsonTimeDefectSmall`, concludes the predicate
`TimeDefectRoute.SliceRatio`) → `TimeDefectRoute.familySliceGapInput_of_timeDefect` (assumes
`TimeDefectRoute.FamilyTimeDefect`, concludes `TimeDefectRoute.FamilySliceGapInput`) → the door
`jointExistenceWithGap_of_timeDefect`, which assumes `TimeDefectRoute.FamilyTimeDefect` and
`TimeDefectRoute.SliceTransferBridge`, both "hypothesis" in `dag/ROUTES.md`. The module itself proves and assumes no
closed statement.

**Status.** On a route. What it is not: the bound depends on the box through `E`, which grows like the spatial
volume `n³`. It is the strong-coupling gap of one finite box at `β ≲ 1/(8E)`, in the time direction, for the
quadrature spectra; it is not uniform in the volume, says nothing at the couplings of the continuum limit, and is not
a step on `wordLossContraction`. It is the first case in which the trace route's hypothesis, a small doubling defect,
is proved for the Wilson kernel itself.

### `SliceDoubling.lean`: The doubling defect of the Wilson partition functions

**Kind.** Theorem (main ones: `closed_defect_double_le`, `defect_double_le`, `defect_one_le`, `defect_pow_two_le`,
`periodZ_pow_two_ge`). No Computation, nothing Imported.

**What it proves.** **`closed_defect_double_le`**: for the cyclic integrals `Z(N)` of a positive continuous kernel,
all positive, if `2 log Z(N) − log Z(2N) < 1/4` then `2 log Z(2N) − log Z(4N) ≤ 4 (2 log Z(N) − log Z(2N))²`. For the
Wilson partition functions, `defect a β N = 2 log Z(N) − log Z(2N)`, with `periodZ_pos`, `defect_nonneg` and
`defect_one_le` (`defect 1 ≤ 2βE`). **`defect_double_le`**: if `defect N < 1/4` then `defect (2N) ≤ 4 (defect N)²`.
**`defect_pow_two_le`**: for `8βE < 1`, `defect (2^j) ≤ (8βE)^(2^j)/4`, a doubly exponential decrease along the
periods `1, 2, 4, 8, …`. **`periodZ_pow_two_ge`**: `exp(−(8βE)^(2^j)/4) · Z(2^j)² ≤ Z(2^(j+1)) ≤ Z(2^j)²`.

**The proof, in words.** `closed_defect_double_le` is the limit of `Spectrum.p_double_le` along the quadrature
spectra: the logarithms of the quadrature traces converge (`quadZ_tendsto`, with the positivity hypothesis), so the
approximating defects at `N` and `2N` converge; since the limit at `N` is below `1/4`, so are the approximations
eventually, and there `SliceGaussLaw.eventually_spectrum` supplies a spectrum to which `p_double_le` applies;
`le_of_tendsto_of_tendsto` carries the inequality to the limit. `periodZ_pos` is the lower half of
`SliceGap.periodZ_bounds`; `defect_nonneg` is `SliceGaussLaw.periodZ_double_le` (`Z(2N) ≤ Z(N)²`); `defect_one_le`
takes logarithms in `SliceGap.periodZ_defect_one`. `defect_double_le` applies `closed_defect_double_le` to the Wilson
kernel (`step_positive`, `heat_cont`). `defect_pow_two_le` is an induction on `j`: the base is `defect_one_le`, and the
step uses `defect_double_le` with the induction bound, which is below `1/4`, and squares it. `periodZ_pow_two_ge`
exponentiates that bound.

**Route.** On a route (4 of its 8 theorems are used by a door's proof): `periodZ_pos` (37 doors), `defect_nonneg`
(33), `closed_defect_double_le` and `defect_double_le` (12 each). Its headline results `defect_one_le`,
`defect_pow_two_le` and `periodZ_pow_two_ge` are used by no door. `defect_double_le` is used by
`OpeningTraceWilson.timeConcentrates`, which concludes the predicate `OpeningTrace.TimeConcentrates` for the Wilson
kernel at every `β ≥ 0`. One chain: `defect_double_le` → `OpeningTraceWilson.timeConcentrates` →
`BlockRoute.blockConcentrates` → `BlockRoute.sliceRatio_of_block` (assumes `BlockRoute.BlockDefectSmall`,
`BlockRoute.BlockGrowth`, `BlockRoute.Budget`; concludes `TimeDefectRoute.SliceRatio`) →
`BlockRoute.familySliceGapInput_of_blockDefect` (assumes `BlockRoute.FamilyBlockDefect`) → the door
`jointExistenceWithGap_of_blockDefect`, which assumes `BlockRoute.FamilyBlockDefect` and
`TimeDefectRoute.SliceTransferBridge`, both "hypothesis"; the same chain is in the proof of
`jointExistenceWithGap_of_blockStart` (assumes `FamilyBlockStart`, a hypothesis). `periodZ_pos` is in the proofs of
all 37 doors that use `SliceGap.lean`, among them `jointExistenceWithGap_of_timeDefect` and
`SplitDoor.jointExistenceWithGap_of_split` (assumes `SplitDoor.FamilySplitStart`, a hypothesis).

**Status.** On a route. The hypothesis `8βE < 1` is the strong coupling of one finite box (`E` grows like the
spatial volume). Nothing here is uniform in the volume, and none of it is a step on `wordLossContraction`. It is the
doubling criterion's recursion (`TraceDoubling.lean`), in the time direction, proved for the Wilson theory at one
box.

### `WindingCopies.lean`: Copies, winding, and why a prime cannot be folded

**Kind.** Theorem (main ones: `copies_trace`, `winding_trace`, `winding_le_copies`, `prime_no_fold`, `flip_two`,
`flip_three`, `flip_four`); Computation (`composite_fold`, by `decide`); Reading (Tom's proposal that the dimensions
`8, 16, 24` of the thesis's cascade are winding numbers; the comparison with rh-lean's `Winding.lean`, which the
docstring says is not the same statement).

**What it proves.** Tom: "could the increase in dimensions be the winding number around the torus"; "and primes you
can't fold and flip them". For a spectrum, `weight S n x` is the weight of a configuration of `k` copies and
`turn m x` the cyclic swap applied `m` times. **`copies_trace`**: the sum of all weights is `(Z n)^k`.
**`winding_trace`**: the sum over the configurations fixed by the swap is `Z (k n)`: `k` copies with the swap are one
copy wound `k` times. `copies_sub_winding`, **`winding_le_copies`**: `Z (k n) ≤ (Z n)^k`. **`prime_no_fold`**: for
prime `k`, a configuration fixed by a nontrivial power of the swap is constant; `composite_fold`: for `k = 4`,
`(a, b, a, b)` is a fold. **`flip_two`**, **`flip_three`**, **`flip_four`**: reversing the order of two, three, four
copies gives `Z (2n)`, `Z n · Z (2n)`, `Z (2n)²`.

**The proof, in words.** `copies_trace` expands a product of `k` sums into a sum over configurations
(`Fintype.prod_sum`, `ZMod.card`). For `winding_trace`, `turn_fixed_mul` shows a configuration fixed by `turn m` is
invariant under adding any multiple of `m`, so `turn_one_fixed_iff` makes the fixed configurations the constant ones,
and the filtered sum is `Σᵢ (λᵢⁿ)^k = Z (k n)` (`Finset.sum_image`, `pow_mul`). `winding_le_copies` adds the weights of
the moved configurations, which are nonnegative (`weight_nonneg`, from `Spectrum.nonneg`). In `prime_no_fold`, `m ≠ 0`
is invertible in `ZMod k`, so `j = (j m⁻¹) m` and `turn_fixed_mul` gives `x j = x 0`. The flips rewrite sums over
pairs, triples and quadruples with `Finset.sum_ite_eq` and `Finset.sum_mul_sum`.

**Route.** Not on a route: none of its 14 theorems is used by a door's proof (area "The trace route"; 8 are end
results), and no other module uses them. Its one outside theorem is `TraceConcentration.Spectrum.nonneg`, which the
proofs of 41 doors use. It proves and assumes no closed statement. The docstring relates the case `k = 2` to
`Spectrum.Z_sq_sub_Z_two_mul` and `Spectrum.Z_two_mul_le_sq` of `TraceConcentration.lean`, the doubling defect.

**Status.** Not on a route. Not here: the flipped trace for general `k`; for prime `k`, that `(Z n)^k − Z (k n)` is
`k` times a sum over orbits (Fermat's little theorem for integer traces), of which `copies_sub_winding` and
`prime_no_fold` are the two ingredients; any statement that `8, 16, 24` are winding numbers, which is Tom's proposal.

### `ChargeConjugation.lean`: Charge conjugation on the lattice

**Kind.** Theorem (main ones: `Conjugation.preserve`, `Conjugation.law_conj`, `Conjugation.heat_conj`,
`Conjugation.transfer_conj`, `law_conj_su`, `heat_conj_su`); Reading (that every lift of the thesis's sheet swap to
the octonions is colour charge conjugation: the thesis's receipt, cited and not proved here).

**What it proves.** `PLAN.md` item G5 asks for a swap of the chamber from a lattice symmetry, to instantiate `Swap`
of `KreinPencil.lean`. `read_map`, `travel_map`, `faceValue_map`: a group homomorphism applied to every link commutes
with transport and with the value of a plaquette. `Conjugation G` is a continuous automorphism of the gauge group that
preserves the plaquette price; **`Conjugation.preserve`**: it preserves Haar measure. `prior_conj`, `energy_conj`,
**`law_conj`**, `moment_conj`: applied to every link it preserves the product Haar measure, the Wilson energy, the
Wilson law and every expectation. `potential_conj`, `transition_conj`, `weight_conj`, **`heat_conj`**: the transfer
kernel is invariant; **`transfer_conj`**: the transfer operator commutes with it. `conjMat`, `conjU`,
`Conjugation.ofClosed`, `ofClosed_invol`, **`unitaryConjugation`**, **`suConjugation`**: the entrywise complex
conjugate is a charge conjugation of `U(d)` and of `SU(d)`, an involution.

**The proof, in words.** `travel_map` is an induction on the walk, `faceValue_map` its case for a plaquette. For
`preserve`, the image of Haar measure under a continuous automorphism is a left-invariant probability measure
(`isMulLeftInvariant_map`), hence Haar measure by uniqueness (`haarMeasure_eq_iff`). `prior_conj` takes the product
of these maps (`measurePreserving_pi`); `energy_conj` maps each plaquette term by `faceValue_map` and the price
condition; `law_conj` follows by their `law_preserved`. `heat_conj` and `transfer_conj` change variables by the
homeomorphisms of threads and leaves (`integral_comp` of a measure-preserving embedding) and use `weight_conj`. For
`ofClosed`, conjugation is multiplicative and continuous and keeps the real part of the trace (`trace_conjMat`,
`Complex.conj_re`), hence the price; `suConjugation` adds `det_conjMat`, so determinant one is kept.

**Route.** Not on a route: none of its 31 theorems is used by a door's proof (area "The submission's transfer kernel
on a time slice"; 5 are end results), and no other module uses them. It uses `SpecialUnitary.mem_suSubgroup` and
`SpecialUnitary.isClosed_suSubgroup`, which no door uses, and proves or assumes no closed statement or predicate. The
docstring aims at `Swap` of `KreinPencil.lean`; that module holds the doors `jointExistenceWithGap_of_kreinIndexOne`
(assumes `ConstructedKreinIndexOne`) and `jointExistenceWithGap_of_areaContraction` (assumes
`ConstructedAreaContraction`), both "hypothesis", and `Swap.contractsAt_iff_even_odd` is used by no door. This module
builds no `Swap`.

**Status.** Not on a route. Not here: a `Swap` of the chamber, a statement about the limit theory (the conjugation has
to act on the submission's field labels and preserve its Schwinger functions); this file is the lattice half, at every
spacing and coupling. Any bound: with a swap the one-scale inequality splits into a charge-odd and a charge-even
sector, and neither is proved. The octonion statement itself.

### `WilsonSelection.lean`: A selection rule for Wilson loops, and the order of vanishing at strong coupling

**Kind.** Theorem (main ones: `integral_wilsonLoop_mul_eq_zero`, `integral_wilsonLoop_mul_plaqProd_eq_zero`,
`integral_wilsonLoop_mul_energy_pow_eq_zero`, `norm_integral_wilsonLoop_mul_exp_le`), the last two with the
geometric predicate `Spans` as a hypothesis (proved for one rectangle in `RectangleSpans.lean`).

**What it proves.** `wilsonLoop_square_linkTwist`: a plaquette on which the coboundary of `k` vanishes is unchanged
by the twist of the links by the scalar `z = ω · 1`. **`integral_wilsonLoop_mul_eq_zero`** (the selection rule): if
`F` is unchanged by the twist by `k` and `ω ^ ⟨k, γ⟩ ≠ 1`, then `∫ W_γ · F = 0` against the product of left-invariant
measures. **`integral_wilsonLoop_mul_plaqProd_eq_zero`**: in particular for a product of plaquette energies over
plaquettes on which `δk = 0`, the terms of the strong-coupling expansion. `Spans ω γ A`: every family of fewer than
`A` plaquettes is missed by the coboundary of some such `k`. **`integral_wilsonLoop_mul_energy_pow_eq_zero`**: under
`Spans`, `∫ W_γ · Eⁿ = 0` for `n < A`. **`norm_integral_wilsonLoop_mul_exp_le`**: under `Spans`,
`‖∫ W_γ e^{−βE}‖ ≤ (2|β|P)^A e^{2|β|P}`, `P` the number of plaquettes.

**The proof, in words.** The twist preserves the product measure (`measurePreserving_linkTwist`), so the integral
equals that of the twisted integrand; the twist multiplies `W_γ` by `ω ^ ⟨k, γ⟩` (`wilsonLoop_linkTwist`) and leaves
`F` alone, so `I = ω ^ ⟨k, γ⟩ I` and `I = 0`. For the moments, `E` is the sum of the plaquette energies
(`wilsonEnergy_eq_sum_wilsonLoop`), so `Eⁿ` is the sum over families of `n` plaquettes of `plaqProd`
(`Finset.prod_univ_sum`); for `n < A`, `Spans` supplies for each family a `k` for the selection rule, and each term is
integrable because a plaquette energy is at most `2`. For the norm bound, the Taylor polynomial of `e^{−βE}` of degree
below `A` integrates to zero against `W_γ` by the moments; the remainder is at most `‖x‖^A e^{‖x‖}` pointwise
(`Complex.norm_exp_sub_sum_le_norm_mul_exp`) with `‖βE‖ ≤ 2|β|P` (`wilsonEnergy_le`), and `|W_γ| ≤ 1` on a
probability space.

**Route.** Not on a route: none of its 11 theorems is used by a door's proof (area "Wilson's lattice law"; 1 is an
end result). It defines the predicate `Spans` and assumes the predicate `IsScalar` of `CenterSymmetry.lean`; in
"Which statement gives which", `IsScalar` gives `VortexDecay.VortexArea` and `WilsonAreaLaw.FamilyWilsonArea` through
theorems of other modules, none of this one. Of what it uses, `continuous_wilsonLoop`, `continuous_wilsonEnergy` and
`wilsonEnergy_eq_sum_wilsonLoop` are each in one door's proof (`StiffnessIteration.jointExistenceWithGap_of_iterationByGroup`)
and `wilsonLoop_linkTwist`, `measurePreserving_linkTwist` in none. Its `norm_integral_wilsonLoop_mul_exp_le` is used by
`RectangleSpans.lean` and `CoarseSpans.lean`, both off route. The docstring names no statement on a route.

**Status.** Not on a route. Exact, for every real `β`, every lattice size and the submission's own lattice measure.
The exponent is the area, but the constant contains `P` and is not uniform in the volume; the area law with a uniform
constant needs the cluster expansion of the loop, which is not done. `Spans` is proved for the planar rectangle through
the origin only, and the gauge group must contain a nontrivial scalar (`SU(N)` does). Not a step on
`WordLossContraction`.

### `RectangleSpans.lean`: A planar rectangle needs its area in plaquettes

**Kind.** Theorem (main ones: `linkPairing_strip_rect`, `plaqCoboundary_strip_eq_zero`, `spans_rect`,
`norm_integral_wilsonLoop_rect_le`).

**What it proves.** `rect l R T`: the four sides of the `R × T` rectangle in the plane of the axes `0` and `1` through
the origin, as steps. `strip l a₀ c d`: one on the links in the direction `0` at `x₀ = a₀` with height `c < x₁ ≤ d`.
**`linkPairing_strip_rect`**: the loop crosses the strip once, `⟨k, γ⟩ = −1`. **`plaqCoboundary_strip_eq_zero`**: the
coboundary of a strip lives on the plaquettes of the plane `(0, 1)` over the column `a₀` at the heights `c` and `d`.
**`spans_rect`**: `Spans ω (rect l R T) (R · min(T, l − T))` for `ω ≠ 1`, `R ≤ l`, `T < l`.
**`norm_integral_wilsonLoop_rect_le`**: for a gauge group with a scalar `ω · 1`, `ω ≠ 1`, and every real `β`,
`‖∫ W_rect e^{−βE}‖ ≤ (2|β|P)^A e^{2|β|P}` with `A = R · min(T, l − T)`.

**The proof, in words.** `linkPairing_strip_rect` splits the list into its four sides (`linkPairing_append`,
`linkPairing_reverse`, `linkPairing_map_range`): the bottom side is at height `0`, below the strip; the two vertical
sides run in the direction `1`, where the strip is zero (`strip_of_ne`); the top side, at height `T`, meets the strip
at the column `a₀` only, with sign `−1`. `plaqCoboundary_strip_eq_zero` is a case analysis on the plane and position
of the plaquette, with `TwistedTrace.plaqCoboundary_eq` and arithmetic mod `l`. In `spans_rect`, a family of fewer
than `R · min(T, l − T)` plaquettes has, by pigeonhole (`Fintype.exists_card_fiber_lt_of_card_lt_mul`), a column `a₀`
holding fewer than `min(T, l − T)` of them; so a height `c < T` and a height `d` in `[T, l)` are unused there
(`Finset.exists_mem_notMem_of_card_lt_card`), and the strip of `(a₀, c, d)` has pairing `−1`, with `ω⁻¹ ≠ 1`, and
misses the family. The last theorem is `WilsonSelection.norm_integral_wilsonLoop_mul_exp_le` with `spans_rect`.

**Route.** Not on a route: none of its 9 theorems is used by a door's proof (area "Wilson's lattice law"; 1 is an end
result). It concludes the predicate `Spans` (`spans_rect`, with no statement hypothesis) and assumes `IsScalar` in
`norm_integral_wilsonLoop_rect_le`. Its proofs use `WilsonSelection.norm_integral_wilsonLoop_mul_exp_le` and
`TwistedTrace.plaqCoboundary_eq`, neither on a route; `CoarseSpans.lean` builds on it and is off route.

**Status.** Not on a route. Not here: that `rect l R T` is a closed path (`IsLoop`; the statements use only its
pairing with functions on the links); the area law with a constant uniform in the volume, and the division by the
partition function; rectangles in other planes or at other base points.

### `ZeroMomentumGap.lean`: The rigidity of the light cone, at zero momentum

**Kind.** Theorem, conditional (main ones: `nearZero_cover`, `WightmanTheory.hasMassGap_of_zero_momentum_gap`,
`WightmanTheory.hasMassGap_iff_zero_momentum_gap`): statements about an abstract Wightman theory under `W0` and a
spectral hypothesis, which is not proved for the submission's theory.

**What it proves.** `nearZero Δ ε`: the nonzero momenta with energy below `Δ` and spatial length below `ε`
(`mem_nearZero_iff`). **`nearZero_cover`**: a nonzero momentum of the forward cone with `p² < Δ²` is in
`nearZero Δ ε` or is carried there by a boost, for every `ε > 0`. **`WightmanTheory.hasMassGap_of_zero_momentum_gap`**:
under `W0`, if the energy–momentum projection of `nearZero Δ ε` is zero for some `ε > 0`, the theory has the mass gap
`Δ`. `WightmanTheory.hasMassGap_iff_zero_momentum_gap`: the two are equivalent. So the mass gap is a statement about
the states of small total momentum only.

**The proof, in words.** In `nearZero_cover`, a momentum along time is already in the window. Otherwise, with `r` the
spatial length, `m = √(t² − r²) < Δ` the invariant mass and `η = min(ε, Δ − m)/2`, the boost along the spatial
direction with `e^θ = (m + η)/(t + r)` gives energy `(m + η + q)/2` with `q = m²/(m + η)` (`time_lorentzBoost`,
`Real.cosh_log`, `Real.sinh_log`), which is below `Δ`, and spatial length `(m + η − q)/2 ≤ η < ε`, from the Minkowski
square the boost keeps (`minkowskiSquare_lorentzBoost`); it is nonzero because a boost is invertible
(`lorentzBoost_neg_apply`). In `hasMassGap_of_zero_momentum_gap`, every point of `belowGap Δ ∩ forwardCone` has a
neighbourhood of measure zero, the window or its preimage under a boost (`WightmanTheory.diagonal_boost_preimage`,
the covariance from `W0`), so the set is null (`measure_null_of_locally_null`); outside the cone the positivity of the
energy finishes (`projection_eq_zero_of_subset_union`). The converse is `WightmanTheory.hasMassGap_iff_energy_gap` of
`LorentzGap.lean` with `nearZero ⊆ energyBelow`.

**Route.** Not on a route: none of its 7 theorems is used by a door's proof (area "The reduction"; 2 are end
results). It concludes the predicate `WightmanTheory.HasMassGap` with no statement hypothesis, so it adds no pair to
"Which statement gives which", and `IsSpatialUnit` in `nearZero_cover`. Its proofs use theorems that the proofs of 83
doors use (`WightmanTheory.diagonal_boost_preimage`, `EnergyMomentumMeasure.projection_eq_zero_of_diagonal`,
`time_lorentzBoost` and others), and `WightmanTheory.hasMassGap_iff_energy_gap`, which no door uses. The docstring
relates its hypothesis to the open statement along the route of `EuclideanGap.lean`, whose doors
`jointExistenceWithGap_of_euclidean` (assumes `ClusteringInput`, `EuclideanInput`, `TransferInput`) and
`jointExistenceWithGap_of_vectors` (assumes `ClusteringInputWithVectors`, `TransferInput`) assume statements that are
all "hypothesis".

**Status.** Not on a route. The hypothesis is not proved for the submission's theory; it is a weaker form of the
energy gap, which is equivalent to the open statement of `Challenge.lean` along the route of `EuclideanGap.lean`. The
file shortens what has to be shown; it does not show it.

### `PlaquetteCell.lean`: Plaquettes, the three planes and the Fano plane: counts

**Kind.** Computation (main ones: `card_axis`, `card_flat`, `card_pair`, `flags`, `two_points_one_line`,
`one_of_two_plaquettes_is_a_line`, `line_iff_sum`, `quaternion_is_line`, `doubled_is_not_line`, by `decide`); Theorem
(`card_union_two_plaquettes`, `card_pair_eq_spinCount`, `card_axis_eq`); Reading (Tom's proposal that a plaquette is
the eight-dimensional Myers–Perry cell and two plaquettes the Fano plane, "not a theorem here").

**What it proves.** Tom: "a plaquette is the Myers–Perry black hole at d = 8?"; "two plaquettes is the Fano plane".
On the lattice of `YM/Slice/`: four axes, three transverse to time, three orientations of a spatial plaquette
(`card_axis`, `card_flat`, `card_pair`); **`card_pair_eq_spinCount`**, **`card_axis_eq`**, `spatial_split`: three
plaquette planes, the spin count `⌊7/2⌋` of the eight-dimensional cell, and the time axis, with `7 = 1 + 2·3`.
`card_union_two_plaquettes`: two plaquettes glued along a link have seven links. The Fano plane on `Fin 7`
(`fanoLine`): `fanoLine_card`, `lines_through`, `two_points_one_line`, `flags` (21 incidences),
`lines_through_centre`, `lines_off_centre`, `mirror`. **`one_of_two_plaquettes_is_a_line`**: with the shared link as
the centre, exactly one of the two plaquettes has its three own links on a Fano line. The doubling `𝕆 = ℍ ⊕ ℍℓ`:
`code`, **`line_iff_sum`** (three points are on a line exactly when their indices add to zero), `code_centre`,
`code_mirror`, **`quaternion_is_line`**, **`doubled_is_not_line`**, `doubled_product`.

**The proof, in words.** The axis counts are `decide` on the submission's finite types. `card_union_two_plaquettes`
is `Finset.card_union_add_card_inter` and `omega`. The Fano statements are `decide` on `Fin 7`; for
`one_of_two_plaquettes_is_a_line` the kernel runs through the eight choices of one link from each pair, using
`choice_not` (the complementary choice is the mirror image). The doubling statements are `decide` on the indices in
`Fin 2 × Fin 2 × Fin 2`. No step uses a theorem of the project.

**Route.** Not on a route: none of its 28 theorems is used by a door's proof (area "The submission's transfer kernel
on a time slice"; 24 are end results). Its proofs use no theorem of the project, and it proves or assumes no closed
statement or predicate. `NormTwo.lean` and `E8Names.lean` build on it, both off route.

**Status.** Not on a route. The counts are proved; the identification with the cell is Tom's proposal. Not here: that
the four links of a lattice plaquette are distinct and that two neighbouring plaquettes share exactly one link (true
for side at least three; `PlaquetteCount.lean` has the bounds 6 and 21); any statement that the transfer kernel or the
letter sees the Fano structure; `E₈ ⊃ D₄ ⊕ D₄`.

### `NormTwo.lean`: The half-step of norm two: three planes, the `D₄` roots and the octonion product

**Kind.** Computation (main ones: `count_two`, `three_classes`, `class_planes`, `unit_product`, `unit_sq`,
`unit_anticomm`, `mul_ell`, by `decide`); Theorem (`mem_ofNorm`, `normSq_join`, `norm_two_split`, `count_oct_two`);
Identification, proved (`unit_product` with `PlaquetteCell.line_iff_sum`: the Fano lines of the seven links are the
products of the octonion units of `E8Block.lean`).

**What it proves.** `mem_ofNorm`: for `q ≤ 7`, `HalfBlock.ofNorm q` lists all integer quaternions of norm `q`.
`count_zero`, `count_one`, **`count_two`**: one, eight and twenty-four, the roots of `D₄`. **`three_classes`**: the
twenty-four are the three classes of `1 + i`, `1 + j`, `1 + k` under the units, `24 = 8 · (2 + 1)`, the degree `q + 1`
at `q = 2`. **`class_planes`**: one class for each way to split the four coordinates into two planes. `unitO`: the
seven imaginary octonion units indexed by the seven links of `PlaquetteCell`; **`unit_product`**: the product of two
units is, up to sign, the unit of the link whose index is the sum; `unit_sq`, `unit_anticomm`,
`first_plaquette_ofQ4`, `mul_ell`. `join`, `normSq_join`, **`norm_two_split`**: an integer octonion of norm two is
`(2, 0)`, `(0, 2)` or `(1, 1)` in its quaternion halves; **`count_oct_two`**: `112 = 48 + 64`.

**The proof, in words.** `mem_ofNorm` uses `HalfBlock.coord_bound` (every coordinate of a quaternion of norm at most
`7` lies in `[−2, 2]`), so every such quaternion is in the enumerated box, and `omega` places it. The counts, the
classes, the planes and the octonion products are `decide`, the last with a decidable equality on `E8Block.Oct ℤ`.
`norm_two_split` is `normSq_join`, nonnegativity of the two norms and `omega`; `count_oct_two` rewrites with
`count_two`, `count_zero`, `count_one`.

**Route.** Not on a route: none of its 16 theorems is used by a door's proof (area "Blocks and lattice classes"; 9
are end results). It uses `HalfBlock.coord_bound`, off route; `mem_ofNorm` is used by `QuaternionLadder.lean` and
`count_oct_two` by `E8Names.lean`, and `CoarseFano.lean` imports it, all off route. It proves or assumes no closed
statement or predicate.

**Status.** Not on a route. Not here: `E₈` itself and its `240 = 48 + 192` (the other roots have half-integer
coordinates); Barnes–Wall and theta series; any statement about gauge fields. The submission's blocks have odd side,
so the norm-two step is not one of its levels.

### `PolyakovClasses.lean`: Polyakov-loop phases on the lattice classes

**Kind.** Theorem (main ones: `Walk.phaseEnergy_shift`, `Walk.phaseEnergy_ge`, `Walk.phaseExcess_le_loss`,
`Walk.loss_le_phaseExcess_add`, `HalfStepFamily.loss_mul`, `HalfStepFamily.phase_stiffness`,
`level167_two_phase_stiffness`, `level167_three_phase_stiffness`); Imported, not used by a proof (the coupling as the
leading strong-coupling form of a Polyakov-loop effective action: Polónyi–Szlachányi, Green–Karsch, cited by name in
the thesis).

**What it proves.** On any reversible walk, `phaseEnergy χ = −Σ cᵢⱼ cos(χᵢ − χⱼ)`. **`Walk.phaseEnergy_shift`**: the
centre rotation `χᵢ ↦ χᵢ + α` is an exact symmetry. **`Walk.phaseEnergy_ge`**, `phaseEnergy_const`,
`phaseEnergy_add_total`: the minimum `−Σ πᵢ` is at the flat phase, with excess `Σ cᵢⱼ (1 − cos(χᵢ − χⱼ))`.
**`Walk.phaseExcess_le_loss`**, **`Walk.loss_le_phaseExcess_add`**: the excess is the walk's loss up to a quartic
remainder `(5/96) Σ cᵢⱼ (χᵢ − χⱼ)⁴`, from above exactly and from below for differences of at most one radian.
`var_eq_zero_of_loss_eq_zero`: the only flat direction is the centre rotation. **`HalfStepFamily.loss_mul`**: the
loss is the form of `(q + 1) − B_q`. **`HalfStepFamily.phase_stiffness`**: with the bound of Ramanujan and Deligne,
`(√q − 1)²/(q + 1) · var χ` minus the quartic remainder is at most the excess. **`level167_two_phase_stiffness`**,
**`level167_three_phase_stiffness`**: at level 167, norms 2 and 3, with no hypothesis.

**The proof, in words.** `phaseEnergy_shift`: the differences do not change. The excess uses that each row of `c`
sums to `πᵢ` (`Walk.sum_c_row`); `phaseEnergy_ge` is `1 − cos ≥ 0` with `c ≥ 0`. `phaseExcess_le_loss` is
`1 − cos x ≤ x²/2` (`Real.one_sub_sq_div_two_le_cos`), and `loss_le_phaseExcess_add` is Mathlib's `Real.cos_bound`
for `|x| ≤ 1`. `var_eq_zero_of_loss_eq_zero` is `Walk.poincare` at zero loss. `loss_mul` expands `Walk.loss_eq` with the
step `B_q/(q + 1)`. `phase_stiffness` chains `HalfStepFamily.poincare` (loss at least `(√q − 1)²/(q + 1)` times the
variance, given `Ramanujan`) with `loss_le_phaseExcess_add`. At 167 the hypothesis is `level167_two_ramanujan` or
`level167_three_ramanujan`, the kernel-checked certificates of `LatticeClasses.lean`.

**Route.** Not on a route: none of its 13 theorems is used by a door's proof (area "Blocks and lattice classes"; 9 are
end results), and no other module uses them. It assumes the predicates `HalfStepFamily.Ramanujan` (in
`phase_stiffness`) and `Walk.Contracts` (in `var_eq_zero_of_loss_eq_zero`) and concludes none. It rests on theorems
that are on a route: `level167_two_ramanujan`, in the proofs of the two doors at 167
(`jointExistenceWithGap_of_classBlock167`, `jointExistenceWithGap_of_classTime167`), and `HalfStepFamily.ward`,
`HalfStepFamily.balance`, `HalfStepFamily.mass_pos` (12 doors each); `level167_three_ramanujan` and
`HalfStepFamily.poincare` are on no route. The docstring names no statement on a route.

**Status.** Not on a route. The holonomies are placed on the classes by hand: no gauge field, no transfer matrix in
time, no measure on the phases. The coupling is cited, not derived. Not a step on `WordLossContraction`.

### `LinkHolonomy.lean`: Link holonomies on a walk: flat links are extremal, and the index pair

**Kind.** Theorem (main ones: `norm_phased_pow_le`, `re_trace_phased_pow_le`, `index_pair_term_nonneg`,
`Walk.linkEnergy_le_flat`, `Walk.linkEnergy_le_norm`, `Walk.boson_form_ge`, `Walk.linkEnergy_gauge`); Reading (the
thesis's Chapter 5 §5.5.5 item (xxx): the Grassmann sign as the index fermion, the boson's `r > q + 1` as the
existence condition of the link model); Imported, not used by a proof (the logarithm series of the determinant).

**What it proves.** `phased B A`: link phases `(B_A)ᵢⱼ = Bᵢⱼ e^{iAᵢⱼ}`. **`norm_phased_pow_le`**: every entry of
`B_Aᵏ` has modulus at most the entry of `Bᵏ`. **`re_trace_phased_pow_le`**: `Re Tr B_Aᵏ ≤ Tr Bᵏ`, so flat links
maximise every closed-walk sum. **`index_pair_term_nonneg`**, `index_pair_term_eq_zero`: for `0 < r ≤ z` each term
`(r⁻ᵏ − z⁻ᵏ)(Tr Bᵏ − Re Tr B_Aᵏ)` of the link potential is nonnegative, and at `r = z` it vanishes for every link
field. `Walk.linkEnergy`: the hopping term of a charged field. **`Walk.linkEnergy_le_flat`**,
**`Walk.linkEnergy_le_norm`**: it is at most its value at flat links, which is at most `Σ πᵢ rᵢ²` (the diamagnetic
inequality). **`Walk.boson_form_ge`**: the charged boson's form is at least `(ρ − 1) Σ πᵢ rᵢ²` in every link field.
`Walk.linkEnergy_gauge`, `Walk.linkEnergy_unit`: gauge invariance, and the Polyakov coupling at unit modulus.

**The proof, in words.** `norm_phased` is `|e^{iA}| = 1`; `norm_phased_pow_le` is an induction on `k` with the
triangle inequality in the matrix product; `re_trace_phased_pow_le` bounds each diagonal entry by its modulus.
`index_pair_term_nonneg` multiplies two nonnegative factors (`z⁻ᵏ ≤ r⁻ᵏ` from `r ≤ z`). `linkEnergy_le_flat` uses
`cos ≤ 1` and `rᵢ ≥ 0`; `flat_le_norm` is the nonnegativity of the loss (`Walk.loss_nonneg`, `Walk.loss_eq`);
`boson_form_ge` follows by `linarith`. `linkEnergy_gauge` is algebra inside the cosine.

**Route.** Not on a route: none of its 11 theorems is used by a door's proof (area "Blocks and lattice classes"; 5
are end results), and no other module uses them. It uses `Walk.c_nonneg`, `Walk.loss_eq`, `Walk.loss_nonneg` of
`WalkEntropy.lean`, none on a route, and proves or assumes no closed statement or predicate. The docstring names no
statement on a route.

**Status.** Not on a route. Not here: the determinant identities themselves, a measure on the link field, a plaquette
term, any non-abelian link. The links are abelian phases on a finite graph. Not a step on `WordLossContraction`.

### `TwoPlaces.lean`: Letters at two places: the constant mode goes soft first

**Kind.** Theorem (main ones: `Walk.ip_step_le`, `HalfStepFamily.hecke_form_le`, `two_place_form_ge`,
`two_place_hagedorn`, `level167_two_three_hagedorn`), with the bound of Ramanujan and Deligne as a hypothesis at each
place, discharged at 167 by the certificates of `LatticeClasses.lean`.

**What it proves.** `Walk.ip_step_le`: a step that contracts by `r²` off the constants has `⟪u, P u⟫ ≤ r ⟪u, u⟫`
there. `HalfStepFamily.hecke_form_le`: with the bound, `⟪u, B_q u⟫ ≤ 2√q ⟪u, u⟫` off the constants;
`hecke_form_const`: `q + 1` on them. **`two_place_form_ge`**: for two families on the same classes with the same
masses, both with the bound, and `z ≥ 0`, off the constants `⟪u, (1 − z (B_q + B_{q'})) u⟫ ≥ (1 − z (2√q + 2√q'))
⟪u, u⟫`. **`two_place_hagedorn`**: at `z = 1/(q + q' + 2)`, where the form vanishes on the constants
(`two_place_form_const`), it is at least `((√q − 1)² + (√q' − 1)²)/(q + q' + 2) · ⟪u, u⟫` off them.
`level167_two_three_hagedorn`: at level 167, norms 2 and 3, the constant vanishes at `z = 1/7` and every other mode
keeps at least `((√2 − 1)² + (√3 − 1)²)/7`, with no hypothesis.

**The proof, in words.** `ip_step_le` is Cauchy–Schwarz (`Walk.ip_sq_le`) with the contraction, then a square root.
`hecke_form_le` feeds `HalfStepFamily.contracts` (rate `r = 2√q/(q + 1)`, `HalfStepFamily.r_sq`) to it;
`hecke_form_const` is that the step fixes constants (`step_const`, from `Walk.ward`). In `two_place_form_ge`, equal
masses make the two inner products and weighted sums the same, and the two bounds, times `z ≥ 0`, add.
`two_place_hagedorn` sets `z = 1/(q + q' + 2)` and uses `((√q − 1)² + (√q' − 1)²)/(q + q' + 2) = 1 − z(2√q + 2√q')`.
At 167 the hypotheses are `level167_two_ramanujan`, `level167_three_ramanujan`, and the masses agree by `rfl`.

**Route.** Not on a route: none of its 8 theorems is used by a door's proof (area "Blocks and lattice classes"; 3 are
end results), and no other module uses them. It assumes the predicates `HalfStepFamily.Ramanujan` and
`Walk.Contracts` and concludes none. It rests on theorems on a route: `HalfStepFamily.contracts` (12 doors),
`level167_two_ramanujan` (the two doors at 167) and `Walk.ip_sq_le` (2 doors); `level167_three_ramanujan` is on no
route. The docstring names no statement on a route.

**Status.** Not on a route. Not here: a gauge field, a transfer step in time, and the model with opposite statistics
(at level 167, norms 2 and 3, a mode off the constants vanishes first; computed in the thesis, not here). Not a step
on `WordLossContraction`.

### `HagedornGibbsBias.lean`: The free Hagedorn points on `S³` are the two Gibbs biases of §4.5.2d

**Kind.** Theorem (all 49 are polynomial identities, the docstring's "theorem-grade"; main ones: `letter_poly_gauge`,
`letter_tanh_form`, `hagedorn_root_sqrt3`, `gibbs_odds_111`, `hagedorn_root_golden`, `tanh_at_golden`,
`letter_reflection`, `dynkin_A4_split`, `quartic_closed_form`); Imported, not used by a proof (that `z_V`, the sector
letter contents and the Hopf-charge resolution are the stated functions, from the paper and the oscillator
construction; the inputs `Q₄`, `c₃` computed by the engine; the black-hole formulas; the Dynkin determinants, checked
numerically); Identification, not proved (the Hagedorn points as the Gibbs biases: the numbers and their type agree,
a common mechanism is not proved; the docstring's own tag).

**What it proves.** For the free gauge field on `ℝ × S³` with letter function `z_V = 2x²(3 − x)/(1 − x)³`:
`letter_poly_gauge` (`1 − z_V = (1 + x)(1 − 4x + x²)/(1 − x)³`), `hagedorn_root_sqrt3` (root `2 − √3`),
**`letter_tanh_form`** (`1 − z_V = (3t² − 1)/(2t³)` in `t = tanh(β/2)`), `tanh_at_sqrt3` (`t = 1/√3` at the Hagedorn
point) and **`gibbs_odds_111`** (odds `2 + √3`). For `su(1|2)`, `su(1,1|1)`: the golden factor `1 − y − y²`
(`letter_poly_su12`, `letter_poly_su111`), root `1/φ` (**`hagedorn_root_golden`**), `t = 1/√5` (`golden_sqrt5`,
`tanh_at_golden`). Further: `letter_poly_su23`, `letter_poly_su112`, `letter_reflection` (`z(y) + z(1/y) = 2`),
`hopf_closed_form_zero`, `hopf_closed_form_pi`, `hopf_five_sixths`, `letter_count`, `dynkin_A4_split`,
`orbit_a_det`, `dynkin_E6_split`, `antipodal_density`, `chebyshev_doubling`, `quartic_closed_form`,
`hyper_quartic_closed_form`, the backtrack family (`bartholdi_ihara_end`, `bartholdi_golden`,
`backtrack_eisenstein_factor`), the ordered phase (`ordered_saddle`, `ordered_radial_eisenstein`), and the identities
of the gravitational side named `hp_…`, `golden_pair_…` and `wilson_…`.

**The proof, in words.** Every theorem is `ring`, or `linear_combination` with an explicit multiple of its hypothesis:
the roots enter as relations (`r² = 3`, `p² + p = 1`), the change of variable as `x(1 + t) = 1 − t`, the reflection as
`y · w = 1`, the Hagedorn point of the `k`-letter model as `k · x = 1`. They hold over any commutative ring, and
`hopf_five_sixths` over a field of characteristic zero. There is no kernel computation and no analysis.

**Route.** Not on a route: none of its 49 theorems is used by a door's proof, and all 49 are end results (area
"Thesis mechanisms carried to this pin"). It builds on Mathlib only, in the thesis's namespace
`Framework.Substrate.HagedornGibbsBias`, and proves or assumes no closed statement or predicate. The docstring names no
statement on a route.

**Status.** Not on a route. The identities are exact; that the functions are the paper's is taken from the paper and
not formalised; "the Hagedorn points are the Gibbs biases" is an identification of numbers and type, not a mechanism.
The docstring records it as checked against Mathlib alone and not yet imported from `Framework.lean`.

## Ladders, half-steps and curves (2026-11-17)

These eight modules carry the ladder value `s` of `LadderGap.lean` and `KerrOrbits.lean` (`s = (x + y)²/(xy)` for a
pair, `4cos²(π/n)` on the rungs, `4` at the edge) to three places. `LadderBridge.lean` puts a pair of eigenvalues of a
transfer step on the imaginary axis of the `(2,3,∞)` triangle, where the square of Hartnoll and Yang's function is the
ladder value, and `TraceLadder.lean`, on it, does the same for the trace of any finite spectrum and reads three
eigenvalues as a point of their table. `QuaternionLadder.lean` puts a half-step of a block, a quaternion of norm `q`,
on the same ladder; `HalfStepClock.lean` and `HalfStepOperators.lean`, on the Hurwitz order of `HurwitzOrder.lean`
and the letters of `HalfStepLetters.lean`, prove that squaring a half-step is the tick `s ↦ (s − 2)²` and that the
half-step weight on `SU(2)` is the zero operator up to spin `5/2` and a Hecke eigenvalue times a projection from spin
3. `FrobeniusPoints.lean`, `SupersingularCounts.lean` and `GoldenJacobian.lean` read the distance `N(π − 1)` as a
number of points of a curve: over `𝔽₂`, `𝔽₄` and `𝔽₁₆₇`, then over every field of the right size, then for the
genus-two curve of `GoldenCurve.lean` at 167 and at `5, 7, 11, 13` against the tables of `Ramanujan167a.lean`. None
of the eight is on a route to `YangMills.JointExistenceWithGap`, which rests on the project's one `sorry`,
`YangMills.wordLossContraction`.

### `LadderBridge.lean`: The transfer step on the (2,3,∞) triangle: the ladder, the corners, Hartnoll–Yang's function

**Kind.** Theorem (main ones: `ladder_pow`, `four_lt_ladder`, `hyG_sub`, `hyG_eq_iff`); Identification, proved (`ladder_eq_photonS`; `hyG_axis_sq`: Hartnoll and Yang's `g²` on the imaginary axis is the ladder value of a pair); Reading (the time axis `[111]` as the imaginary axis and the direction of gravity as the direction to the cusp, the thesis's identifications; that Hartnoll and Yang's eq. (3) gives `g`, taken from the thesis note).

**What it proves.** `KerrOrbits.ladder x y` is `LadderGap.photonS (x/y)` (`ladder_eq_photonS`); for the pair
`g e^τ`, `g e^{−τ}` it is `4cosh² τ` (`ladder_param`), and two different positive eigenvalues are beyond the edge
(`four_lt_ladder`). **`ladder_pow`**: for eigenvalues `a, b` to the power of the period `N` the ladder value is
`4cosh²(N (log a − log b)/2)`: the rapidity is half the gap times the period. The corners: `ladderS_two`, …,
`ladderS_six` give `0, 1, 2, 3`, where the trace, the even, the doubled and the tripled trace of a rotation vanish
(`corner_i`, `corner_rho`, `corner_four`, `corner_six`); so `(2,3,∞)` is the values `0, 1, 4`, and the doubling and
tripling of the trace route are the third corners of `(2,3,4)` and `(2,3,6)`. At `q = 2`, `rotEnergy_two_corner`,
`rotEnergy_two_cusp`, `two_lt_edge`: `2` against `2√2`. For Hartnoll and Yang's `hyG`: **`hyG_sub`** (minimum `√3`,
only at `ρ`: `hyG_ge`, `hyG_eq_iff`), `hyG_i`, and **`hyG_axis_sq`**: on the imaginary axis `hyG²` is the ladder value
of the pair; `hyG_ratio`: `g(ρ)/g(i)` is the contraction factor `2√q/(q + 1)` at `q = 3`.

**The proof, in words.** `ladder_pow` writes `a^N` and `b^N` as `G e^{τ}` and `G e^{−τ}`, with `log G` the mean and
`τ` half the difference of `N log a` and `N log b`, and applies `ladder_param`, which is `KerrOrbits.sum_param` and
`prod_param`. `four_lt_ladder` is `ladder_sub_four`, `ladder − 4 = (x − y)²/(xy) > 0`. The corners are algebra on
`σ²/p` with Mathlib's values of the cosine; `rot_tripled` is `KerrOrbits.cheb3_cos`. `hyG_sub` clears the denominator
and uses `√3² = 3`; `hyG_eq_iff` reads a sum of two squares over `y > 0`. `hyG_axis_sq` is `hyG_axis_exp`
(`y + 1/y` at `e^τ` is `2cosh τ`) squared, against `ladder_param`. No step is a kernel computation and no hypothesis
is carried.

**Route.** No door's proof uses it: none of its 37 theorems is on a route (`dag/ROUTES.md`, "Proved, on no route to the terminal", area "Thesis mechanisms carried to this pin"; 20 are end results). It proves no closed statement or predicate and assumes none. Its proofs use `KerrOrbits.sum_param`, `prod_param` and `cheb3_cos`, none on a route; its theorems are used by `QuaternionLadder.lean` and `FrobeniusPoints.lean`, also off route. The docstring names no statement on a route; the map of §3.20 point 4 that would join it to the transfer step is not stated in Lean.

**Status.** Not on a route. In the text and not in Lean: `hyG = √3 cosh d(τ, ρ)`; that Hartnoll and Yang's eq. (3)
gives `g` is taken from the thesis note and not checked here. Not established: that the thesis's time axis `[111]` is
the imaginary axis of this triangle, and that the bulk direction and the direction of gravity are the direction to the
cusp. The match with the transfer step is for two eigenvalues; it gives no bound on the gap.

### `TraceLadder.lean`: The ladder value of a trace, and Hartnoll–Yang's table as three eigenvalues

**Kind.** Theorem (main ones: `exp_p_ladder`, `card_le`, `le_of_top`, `top_simple`, `table_iff`, `gap_level_iff`); Identification, proved (`hyG_sq`, `traceLadder_eq_hyG`: the ladder value of the trace of three eigenvalues is Hartnoll and Yang's `g²`); Reading (the four flux sectors holding the trace at `8/3`; eigenvalues as scale factors of a universe; the three functions of eq. (3), not compared with the paper).

**What it proves.** For any finite spectrum, `traceLadder S n` is the square of the trace over the odd trace of two
copies (for two eigenvalues, the ladder of the pair: `traceLadder_pair`). **`exp_p_ladder`**: `e^p = s/(s − 2)`, so the
doubling defect of the trace route is a function of the ladder value (`p_eq_log`). **`card_le`**: with `k` eigenvalues
`s ≥ 2k/(k − 1)`; **`le_of_top`**: a top eigenvalue attained `k` times keeps `s ≤ 2k/(k − 1)` at every period
(`traceLadder_const`: `4`, `3`, `8/3` for two, three, four equal states). **`top_gt_half`**, **`top_simple`**: if
`s > 4` at one period, the top eigenvalue holds more than half of the trace and is simple. For the table: `beta1`,
`beta2`, `beta3`, with **`hyG_sq`** (`g²` is the ladder value of the trace of the three scale factors), **`table_iff`**
(the table is the chamber `0 ≤ β₁ ≤ β₂ ≤ β₃`) and **`gap_level_iff`** (the ratio of the two largest is constant on a
geodesic ending at `1`). **`traceLadder_eq_hyG`**: for three eigenvalues the ladder value of the trace is `g²` at the
point (`pointX`, `pointY`) of `(λ₀ⁿ, λ₁ⁿ, λ₂ⁿ)`.

**The proof, in words.** `exp_p_ladder` takes `TraceConcentration`'s `exp_p` (`e^p = Z(n)²/Z(2n)`), writes
`Z(2n) = (s − 2) O` (`Z_two_mul_eq`, from `O = (Z² − Z(2n))/2`) and `Z² = s O`, and cancels `O > 0`. `card_le` is
Cauchy–Schwarz, `Z(n)² ≤ k Z(2n)` (`Z_sq_le_card`), rearranged. `le_of_top` goes the other way: the `k` top terms give
`k λ_topⁿ ≤ Z(n)`, and `Spectrum.Z_two_mul_le_top` gives `Z(2n) ≤ λ_topⁿ Z(n)`, so `k Z(2n) ≤ Z(n)²`. `top_gt_half`:
`s > 4` is `Z(n)² < 2 Z(2n) ≤ 2 λ_topⁿ Z(n)`; `top_simple` adds a second term of that size (`top_add_le`) for a
contradiction. The table is field algebra. `traceLadder_eq_hyG` is `traceLadder_three` with `hyG_point_sq`; the
positivity of `λ₀ⁿ + λ₁ⁿ` and of the pair sum are hypotheses.

**Route.** No door's proof uses it: none of its 40 theorems is on a route (area "The trace route"; 18 are end results). It rests on three theorems that are on a route, `TraceConcentration.Spectrum.exp_p`, `Spectrum.Z_two_mul_le_top` and `Spectrum.one_add_s_le_exp`, each used by the proofs of 37 doors. Its own theorems are used by six theorems of `CubicClock.lean`, by `CubicRoute.sliceRatio_of_pole` (which concludes the predicate `TimeDefectRoute.SliceRatio`) and by `BlockAndCurve.wilsonOdd_nonneg`; no door uses any of these. It proves and assumes no closed statement. The docstring relates it to the trace route's input T8 (`p ≤ 1/4` is `s ≥ 9.04`), stated there in prose only.

**Status.** Not on a route. The values on the exact `ℤ₂` tori (`scratch_trace_ladder/`) are a computation, not Lean.
Readings, not theorems: that the four flux sectors hold the trace at `8/3` on the deconfined side (the tops are close,
not equal, so `le_of_top` does not apply), and that eigenvalues are scale factors of a universe. Not established: the
three functions of Hartnoll and Yang's eq. (3) against the paper; nothing for the Wilson partition functions (T6); no
bound on a gap.

### `QuaternionLadder.lean`: The half-step on the ladder: the rotation energy is the norm of `α − 1`

**Kind.** Theorem (main ones: `rotEnergy_eq_normSq`, `ladderOf_le_four`, `one_le_normSq_sub_one`, `tr_le_two_of_norm_two`, `unit_corner`); Computation (`hurwitzUnits_length`, `hurwitzUnits_ladder`, `onePlusI_sq`, `onePlusOmega_cube`, by `decide`); Identification, proved (`rotEnergy_eq_normSq`: the energy of the plan's row Γ2 is `N(α − 1)`); Reading (`N(π − 1)` as a number of points, classical and not used here; the trace of a half-step as an eigenvalue of a walk on classes).

**What it proves.** A quaternion `α` of norm `N` is the rotation by `angle α`, scaled by `√N`, with
`tr α = 2√N cos θ` (`tr_eq_angle`).
**`rotEnergy_eq_normSq`**: `rotEnergy (N α) θ = N(α − 1)`: the energy `q + 1 − 2√q cos θ` of the plan's row Γ2 is the
squared distance from the half-step to the identity, and `gap_le_normSq` is the bound `(√q − 1)²`. `ladderOf α = tr²/N`
is `4cos² θ` and at most `4` (`ladderOf_angle`, `ladderOf_le_four`): every half-step is on the rotation side.
**`one_le_normSq_sub_one`**: an integer quaternion `α ≠ 1` has `N(α − 1) ≥ 1`; `tr_lt_edge_of_norm_two`: a half-step of
norm two has trace at most `2` where the edge is `2√2`. `onePlusI` and `onePlusOmega` are at distance one, with ladder
values `ladderS 4 = 2` and `ladderS 6 = 3` (`onePlusI_ladder`, `onePlusOmega_ladder`). **`hurwitzUnits_ladder`**: of
the 24 Hurwitz units, six have ladder value `0`, sixteen `1`, two `4`; **`unit_corner`**: every unit sits on the
corner `i`, the corner `ρ` or the cusp of `(2,3,∞)`.

**The proof, in words.** `normSq_sub_one` expands `N(α − 1) = N(α) − tr α + 1`. `tr_eq_angle` uses `tr_sq_le`
(`tr² ≤ 4N`) to put `tr/(2√N)` in `[−1, 1]`, where `cos ∘ arccos` is the identity. `rotEnergy_eq_normSq` unfolds
`rotEnergy`, replaces `2√N cos(angle α)` by `tr α` and applies `normSq_sub_one`; `gap_le_normSq` carries
`LadderGap.gap_le_rotEnergy` across. `ladderOf_le_four` is `tr_sq_le` divided by `N`. `one_le_normSq_sub_one` rests on
`one_le_normSq`: an integer norm below one is zero and forces the four coordinates to vanish. The facts about `1 + i`,
`1 + ω` (in doubled coordinates, `IsHurwitz`) and the units are `decide`: `hurwitzUnits` filters `HalfBlock.ofNorm 4`,
complete by `NormTwo.mem_ofNorm`. `unit_corner` uses `ladderOf_unit` and `HalfBlock.coord_bound` to leave five values
of the first coordinate, each giving `0`, `1` or `4`.

**Route.** No door's proof uses it: none of its 35 theorems is on a route (area "Blocks and lattice classes"; 19 are end results). It defines the predicate `IsHurwitz` (concluded by `onePlusOmega_hurwitz` and `mem_hurwitzUnits`, assumed by `HurwitzOrder.Hur.exists_double`) and assumes no closed statement. Its proofs use `LadderGap.gap_le_rotEnergy`, `NormTwo.mem_ofNorm`, `HalfBlock.coord_bound` and six theorems of `LadderBridge.lean`, none on a route; `HurwitzOrder.lean` and `BlockAndCurve.lean` use its theorems and are off route. The docstring sets it against `SurfaceGravity.lean`, which has 10 theorems on a route and the closed statement `SurfaceGravity.FamilySliceVelocityInput` (a hypothesis; door `jointExistenceWithGap_of_surfaceGravity` with `TimeDefectRoute.SliceTransferBridge`), and says the two bounds `s ≤ 4` are different statements.

**Status.** Not on a route. Readings, not theorems: that `N(π − 1) = q + 1 − t` is the number of points of a curve with
Frobenius `π` (classical), and that the trace of a half-step is an eigenvalue of a walk on classes (here `s ≤ 4` is
Cauchy–Schwarz for one quaternion, not Ramanujan). The product of Hurwitz quaternions and the count by trace were left
to `HurwitzOrder.lean` and `FrobeniusPoints.lean`. Nothing about a gauge field, a measure or the transfer step.

### `HalfStepClock.lean`: The half-step of the torus is the clock

**Kind.** Theorem (main ones: `mem_halfStep_iff`, `two_halfSteps`, `eight_halfSteps`, `ladder_tick`, `tick_stays`, `tick_grows`); Computation (`trace_zero_cuboctahedron`, `trace_two_octahedron` by `decide +kernel`; `halfStep_generators`, `diag_sq` by `decide`); Identification, proved (the two shell statements: the half-steps of norm two, by trace, are shells of the face-centred cubic lattice); Reading (the jitterbug between the two shells; the gauge field's torus moving by half-steps).

**What it proves.** Tom: "the half step of the torus is the clock"; "it does 12-6 and doubles".
**`trace_zero_cuboctahedron`**: the twelve Hurwitz half-steps of norm two and trace `0` have, as twice their imaginary
parts (`imag2`), the points of `HorizonFlip.shell 8`, the cuboctahedron doubled; **`trace_two_octahedron`**: the six of
trace `2` and the six of trace `−2` each give `HorizonFlip.shell 4`, the octahedron. With `alpha = 1 + i`:
**`mem_halfStep_iff`**: `α ℤ⁴` is `x₀ ≡ x₁`, `x₂ ≡ x₃ (mod 2)`; **`two_halfSteps`**: `α(αx) = 2 · quarter x`, the
doubling with a quarter turn; `eight_halfSteps`: `α⁸x = 16x`. At norm three, `three_halfSteps` and `diag_sq`: three
half-steps turn the torus onto the axis `[111]`. On the ladder: **`ladder_tick`**: squaring sends `s` to `(s − 2)²`;
`tick_orbits` (`2 ↦ 0 ↦ 4`, `3 ↦ 1 ↦ 1`); **`tick_stays`**: on `[0, 4]` the clock never leaves; **`tick_grows`**: past
the cusp it runs away.

**The proof, in words.** The two shell statements are kernel computations (`decide +kernel`): `Hur.halfSteps 2` is
filtered by trace, mapped by `imag2` and compared as a permutation with the listed shell. `two_halfSteps` and
`four_halfSteps` unfold `HalfBlock.mul` and close each coordinate with `ring`; `eight_halfSteps` applies
`four_halfSteps` twice; `mem_halfStep_iff` is `omega` one way and the explicit preimage
`((p + q)/2, (q − p)/2, (r + s)/2, (s − r)/2)` the other; `three_halfSteps` is `Hur.onePlusOmega_cube`. `ladder_tick`
writes `tr(α²) = tr² − 2N` (`tr_mul_self`) and `N(α²) = N²` (`Hur.norm_mul`), so `(tr² − 2N)²/N² = (s − 2)²`;
`tick_stays` and `tick_grows` are `nlinarith` on `(s − 2)²`.

**Route.** No door's proof uses it: none of its 17 theorems is on a route (14 are end results; no other module uses them). Its proofs use `Hur.norm_mul` and `Hur.onePlusOmega_cube` of `HurwitzOrder.lean`, off route; it proves and assumes no closed statement. Its chain cites two theorems that are on a route, `TraceConcentration.Spectrum.p_double_le` and `OpeningTraceWilson.timeConcentrates`, each used by the proofs of 12 doors (among them `jointExistenceWithGap_of_blockDefect` and `jointExistenceWithGap_of_blockStart`), and two that are not, `OpeningSize.exists_tall` and `LadderBridge.four_lt_ladder`. What it leaves, the plan's T8 with T6 before it, is stated in prose and not in this module.

**Status.** Not on a route. The docstring's chain: every half-step is on the rotation side, where its clock does not
run away; a transfer step with a gap is past the cusp, where it does; two ticks turn time into a space direction. What
it leaves: that the Wilson torus is past the cusp in every direction at one box of fixed physical size along the family
(the plan's T8, with T6 before it). On the exact `ℤ₂` tori (`scratch_half_step_clock/`, numerics) this holds on the
confined side and fails from the critical coupling on. Readings, not theorems: the jitterbug between the two shells,
and that the gauge field's torus moves by half-steps (no block kernel for a half-step is built on their objects).

### `HalfStepOperators.lean`: The half-steps on the gauge group, as operators: zero up to spin `5/2`, a Hecke eigenvalue from spin 3

**Kind.** Computation (all nine, by `decide +kernel`; main ones: `design`, `units_projection`, `hecke_spin_three`, `hecke_spin_six`, `hecke_spin_seven`); Identification, proved (`trace_link`: the traces are `HalfStepLetters.heckeTr`), and by receipt only (the multiples are LMFDB's `a₂`, `a₃`, `scratch_half_step_letters/lmfdb_rows.json`); Imported, not used by a proof (Eichler, Jacquet and Langlands: the vectors fixed by the units are the forms of level 2; Deligne's bound).

**What it proves.** Tom, on `HalfStepLetters.lean`: "so why aren't you proving the rest in lean". A doubled Hurwitz
quaternion acts on the plane by a matrix over the Gaussian integers (`Gi`), and on binary forms of degree `n` by
substitution (`symMat n x`). `opSum n p` sums these matrices over the Hurwitz quaternions of norm `p`. **`design`**: for
`n = 1, …, 5` and `p = 1, 2, 3`, `opSum n p` is the zero matrix: the half-step average is the zero operator on spin
`1/2, …, 5/2`, as the Haar average is. **`units_projection`**: for
`n = 6, 8, 12, 14` the sum over the units squares to `2ⁿ·24` times itself, a multiple of a projection of rank
`1, 1, 2, 1` (`units_trace`). **`hecke_spin_three`**: `opSum 6 2 = −8 · opSum 6 1` and `opSum 6 3 = 12 · opSum 6 1`;
`hecke_spin_four` (`16`, `−156`), `hecke_spin_seven` (`−128`, `6252`), and `hecke_spin_six`, on the rank-two
projection: eigenvalues `±64` at norm 2 and `−1836`, `1236` at norm 3. `trace_link` joins `heckeTr` of `HalfStepLetters`.

**The proof, in words.** Every theorem is a kernel computation (`decide +kernel`) on integer data. `symMat n x` is
built column by column from `ppow` and `pmul`, products of binary forms stored as lists of `Gi`; `opSum` folds `madd`
over `Hur.halfSteps p`. The shape of each statement carries its meaning: `P² = cP` with `c = 2ⁿ·24` makes `P/c` idempotent;
`opSum n p = a_p · opSum n 1` says the norm-`p` half-steps act as `a_p` times that projection; at spin 6 the relations
`T² = 64²·cP` and `T² + 600T = 1836·1236·cP` give the eigenvalues as roots. The statements hold at the listed `n` and
`p` only.

**Route.** No door's proof uses it: none of its 9 theorems is on a route, and all nine are end results. Its proofs use no theorem of the project (each is `decide +kernel` on definitions of `HurwitzOrder.lean` and `HalfStepLetters.lean`), and it proves and assumes no closed statement. `CoarseFano.lean` imports it and is off route. The docstring compares it with the submission's one-link weight, `RepLetter.repMatrix_eq` and `RepLetter.numC_zero_of_nontrivial`, neither of which a door uses.

**Status.** Not on a route. Settled, as operators on the representations of `SU(2)`: letter zero up to spin `5/2` for
norms `1, 2, 3`, and from spin 3 a multiple of a projection, the multiples being the numbers LMFDB lists as `a₂`, `a₃`
of `2.8.a.a`, `2.10.a.a`, `2.16.a.a` and the two forms of weight 14. Still classical: that the vectors fixed by the
units are the forms of level 2 and weight `n + 2` (Eichler; Jacquet and Langlands), and Deligne's bound. Not here:
norms above three, spins above seven, that `symMat` is multiplicative, a kinetic step with this weight on the
submission's objects.

### `IcosianOperators.lean`: The icosian half-steps as operators: zero up to spin `11/2`, a Hecke eigenvalue at spin 6

**Kind.** Computation (`decide +kernel` on integer data: the 120 units, two generators and the words, the sums of the
symmetric-power matrices over the units in degree 2, 4, 6 at once and in degree 8, 10, 12 in chunks of 60, 30, 20, the projection `P12`,
the representatives and their products with the units, the Hecke products at spin 6); Theorem (`rep_mul`, `rep_gsmul`,
`closure_of_words` hence `units_mul`, `sum_odd_zero`, `cosetSum`, `coset_inj`, `halfSteps_sum_zero`,
`halfSteps_sum_twelve`); Imported, not used by a proof (Jacquet and Langlands, Blasius; class number one for the
completeness of the lists).

**What it proves.** Tom, 2026-11-18: "Yes, build them"; 2026-11-20: "in the ymgap can you start and finish the icosine
work please". The icosian version of `HalfStepOperators.lean`, with the 120 unit icosians of `H4Fold` (`units_eq`) in
place of the 24 Hurwitz units. Over `ℂ`, a doubled icosian acts on binary forms of degree `n` by `rep n x`, and
**`rep_mul`**: `rep n (xy) = rep n x · rep n y`. **`units_mul`**: the product of two units is twice a unit (the group
`H4Fold` left open), from two generators and words of length at most 8 (`gen_step`, `words_eval`). **`unitSum_zero`**:
for `n = 1, …, 11` the sum over the units of `rep n u` is the zero matrix; **`unitSum_twelve`**: at `n = 12` it is the
matrix `P` (`P12`), with `P² = 2¹²·120·P` and `tr P = 2¹²·120` (`P_sq`, `P_trace`). For the norms `π = 2`, `φ√5`,
`3 + φ` the half-steps are the units times 5, 6, 12 representatives, halved: 600, 720, 1440 doubled icosians of reduced
norm `π`, all different (`halfSteps_count`, `halfSteps_norm`, `halfSteps_nodup`). **`P_hecke_two`**,
**`P_hecke_sqrt5`**, **`P_hecke_eleven`**: `P · T π = 2¹²·t_π·P` with `t = −100`, `−450 − 720φ`, `11916 + 19152φ`.
**`halfSteps_sum_zero`**: the half-step average of each norm is the zero operator up to spin `11/2`;
**`halfSteps_sum_twelve`**: at spin 6 it is `t_π · P`. `ramanujan_two`, `ramanujan_sqrt5`, `ramanujan_eleven`: `t_π`
is inside Ramanujan's bound in both real embeddings of `ℚ(√5)`.

**The proof, in words.** The list matrices of the kernel are read as polynomials over `ℂ` (`toPoly`, `toMat`); column
`k` of `rep n x` is `(α + γX)^{n−k}(β + δX)^k` for the plane matrix `(α β; γ δ)` of `x`. The plane matrix of a product is
the product of the plane matrices (`αc_mul` … `δc_mul`, from the Hamilton product and `φ² = φ + 1`), and the
homogenisation of a product of linear forms is the product of the homogenised forms (`homog_lin_pow`); together they
give `rep_mul`. The group: if each generator sends the units into twice the units and every unit is a word, the
product of two units is twice a unit, by induction on the word (`closure_of_words`). Odd degree: `u ↦ −u` permutes
the units and acts by `−1`, so the sum equals its negative (`sum_odd_zero`). Even degree: the kernel adds the matrices
in chunks (`chunk_two` … `chunk_twelve_5`; one symmetric-power matrix of degree 12 costs the kernel about 0.8 s and
0.25 GB, so the draft's single sum over 120 units did not fit). The half-steps: `2ⁿ Σ_x rep n x = (Σ_u rep n u)
(Σ_a rep n a)` over the cosets (`cosetSum`, from `rep_mul` and `rep_gsmul`), so the averages vanish with the units'
and at spin 6 are `t_π · P` by `P_hecke_*`; no sum over the half-steps is computed. Different units or
representatives give different half-steps (`coset_inj`, by conjugation and the cancellation `x α ᾱ = N(α) x`).

**Route.** No door's proof uses it. It imports `H4Fold.lean` and nothing imports it.

**Status.** Not on a route. Settled: the unit icosians are a group; their average is the zero operator on
`SU(2)` up to spin `11/2` and `2¹²·120` times a projection of rank one at spin 6; the half-steps of norms `2`, `φ√5`,
`3 + φ` are `120 (N π + 1)` distinct icosians of that norm, and their average is zero up to spin `11/2` and `t_π` times
the projection at spin 6, inside Ramanujan's bound. Not here: that the lists are all the icosians of these norms
(Sage finds the same sets in a box, `scratch_icosian_operators/compute.sage`; in Lean it needs the icosian ring mod 2
and an enumeration); that `t_π` are Hecke eigenvalues of a Hilbert modular form of weight `(14, 2)` over `ℚ(√5)`
(Jacquet and Langlands); other primes and spins (Blasius); a kinetic step with this weight on the submission's objects.

### `IcosianBaseChange.lean`: The level quaternions are icosian quaternions: the inert base change at every prime level

**Kind.** Theorem (the second rung of any Ramanujan family, `rung_two`, `eigen_rung_two`; the loops of every level
over three CM curves, `phiTwo_diag`, `loop_cm`; the closed icosian trace from two closed statements,
`icoTrace_closed`; the every-level door, `classTimeInput_of_everyLevel`, `jointExistenceWithGap_of_classTimeEveryLevel`);
statements at every prime level (`WeilEveryLevel`, `MassEveryLevel`, `TraceTwoEveryLevel`, `IcoTraceEveryLevel`,
`ShadowEveryLevel`), their `sorry` in `IcosianEveryLevel.lean` outside the root; Computation at the guide levels 23 and
167 (`decide +kernel`: `bc23_poly`, `shadow23`, `shadow167`); Identification by receipt (LMFDB `2.2.5.1-529.1-c`).

**What it proves.** Tom, 2026-11-21: "it should be for all levels"; "we have holomony the quaterions are a shadow o the
octoninas"; "yes and the modular cycles"; "BUild it … it should be all lelves (we should have weild bound if not sorry
it)"; "the finite levels are a guide the primes level are essentall the levels"; "with the map we can extract the closed
polynominal". A level is any finite set of `j`-invariants in characteristic `p` closed under 2-isogeny with the
multiplicities of a half-step family of norm 2 (`TwoIsogenyLevel`); in odd characteristic that is the supersingular
family. **`rung_two`**: for any family with the bound of Ramanujan and Deligne at norm `q`, `B² − 2q` is inside the
bound at norm `q²` on the observables off the constants; that is the eigenvalue `α² + β² = a² − 2q` of the base change
to `ℚ(√5)` at an inert prime, the doubled Satake angle (`eigen_rung_two`). **`loop_cm`**: at every level the loops of
the walk sit over `j = 8000, 1728, −3375`, the roots of `Φ₂(X, X)` (`phiTwo_diag`). **`icoTrace_closed`**: Eichler's
count and rung 2 of the closed polynomial give the trace of `B₂² − 4` at every prime level `q > 7` as one polynomial in
`q` and the coins `χ₋₄, χ₋₃, χ₋₇, χ₋₁₅`. **`icosian_rung_of_weil`** and the door
**`jointExistenceWithGap_of_classTimeEveryLevel`**: with the Weil bound at every level, the base-changed operator is
inside `2√4` at every odd prime level, and `ClassClock.lean`'s class door runs on any prime level. The guide levels:
`icosian_rung_level23`, `icosian_rung_level167` (no hypothesis); `shadow23`, `shadow167` (`p = a² + b²` in `ℤ[φ]`, so
`J = a j + b k` has `J² = −p` and anticommutes with `i`: the level algebra in the icosian algebra); `bc23_poly`
(`B₂(23)² − 4` has LMFDB's Hecke polynomial `x² + 5x + 5` of the base change of `23.2.a.a`).

**The proof, in words.** `B` is symmetric for the masses and keeps mass zero (balance, Ward), so
`‖(B² − 2q)u‖² = ‖B(Bu)‖² − 4q‖Bu‖² + 4q²‖u‖²`, and the bound applied to `Bu` gives `≤ 4q²‖u‖²`. A loop at `i`
makes `Φ₂(jᵢ, jᵢ) = 0` through the fibre identity, and the diagonal factors. The closed trace is arithmetic on the two
closed statements. The door feeds `ClassTimeInput` with the family of the level and `κ = 8/9`.

**Route.** The door `jointExistenceWithGap_of_classTimeEveryLevel` reaches the terminal with `WeilEveryLevel`,
`ClassTimeInputEveryLevel`, `ProjectedInputRef` and `ConditionalInput` as inputs; `IcosianEveryLevel.lean` discharges
the first with a `sorry`.

**Status.** Proved at every level: the second rung, the loops over the CM curves, the closed trace from its two inputs,
the door. Open at every level (as `sorry` in `IcosianEveryLevel.lean`): the Weil bound (rh-lean has it from twenty FLT
statements, `RH.FLTRamanujan.Levels.ramanujan_every_level`), Eichler's count, rungs 1 and 2 of the closed polynomial
(Deuring's criterion; rh-lean `closed_polynomial`, checked by PARI at 667 prime levels), the shadow (class number of
`ℚ(i, √5)`). Proved at 23 and 167. Not here: that the icosian Brandt operators of level `(p)` on the base change are
`B₂(p)² − 4` (Jacquet–Langlands and base change); spin above 0 at other levels.

### `IcosianTower.lean`: The Iwasawa tower of the icosians: the cyclotomic `ℤ₅`-tower over `ℚ(√5)`, every layer

**Kind.** Theorem (the layers are totally real number fields; the icosian algebra totally definite over every layer;
2 a primitive root mod `5^{n+1}` and inert up the tower; the rungs and the one-layer step; Ramanujan at every layer of
every level); a statement at every layer (`IwasawaZero`), its `sorry` in `IcosianEveryLevel.lean`; Imported, not used
by a proof (the degree of the layers and cyclotomic reciprocity, the unramifiedness of the icosian algebra at finite
places).

**What it proves.** Tom, 2026-11-21: "now build the Iwasawa towers instead of brandt" (in rh-lean, the day before: "it's
the icosian work is Iwasawa towers", "we shoud really change the brandt towers to Iwasawa towers", "via the iconsin").
A Brandt tower is a tower of levels; this is a tower of fields: `layer n`, the maximal real subfield of `ℚ(ζ_{5^{n+1}})`,
the `n`-th layer of the cyclotomic `ℤ₅`-extension of `ℚ(√5)`, with the icosian algebra `(−1, −1)` over it.
**`icosian_definite`**: totally definite over every layer. **`two_order`**, **`two_inert`**: 2 is a primitive root mod
`5^{n+1}` for every `n`, and its class in `(ℤ/5^{n+1})ˣ/{±1}` has order `2·5ⁿ`: the prime 2 stays inert up the whole
tower. **`dk_comp`**: one layer of a cyclic tower is a rung of the rung. **`towerRung_zero`** (`λ² − 4` at `ℚ(√5)`),
**`towerRung_succ`** (the next layer is the fifth rung at norm `2^{2·5ⁿ}`), **`towerRung_sq_le`**: the eigenvalue at
the prime above 2 is inside Ramanujan's bound at every layer. **`tower_of_family`**, **`tower_of_weil`**: for any
Ramanujan family of norm 2, and with `WeilEveryLevel` at every odd prime level, at every layer.
**`iwasawa_invariants_zero`**: if `5 ∤ h(layer n)` at every layer (`IwasawaZero`), Iwasawa's `μ = λ = ν = 0`. **Every prime of every layer** (Tom: "its over more q's", "yeah all of htem"): the layer's Galois group `(ℤ/5^{n+1})ˣ/{±1}` has order `2·5ⁿ` (`card_galLayer`); the Frobenius class of each `ℓ ≠ 5` has order the residue degree `f`, dividing `2·5ⁿ` with `2·5ⁿ/f` primes above `ℓ` (`resDeg_dvd`, `resDeg_mul_numPrimes`), and `f(n) ∣ f(n+1)` (`resDeg_dvd_succ`, through `restrict`); the eigenvalue above `ℓ` is the rung `dk(λ, ℓ, f)`, one layer up a rung of it (`towerRungAt_succ`), inside `2√N(𝔭)` at every prime of every layer (`towerRungAt_sq_le`, `tower_of_family_at`). **The class door at every layer** (Tom: "yep do both"): `κ ≤ 4/q` (`kappa_le_four_div`), so beyond some layer the class route's rate is the holonomy floor (`rate_eq_floor`, `exists_layer_rate_eq_floor`); a class model on a Ramanujan family at a layer (`ClassTimeInputTower`, open) gives reading A (`classTimeInput_of_tower`) and the terminal (`jointExistenceWithGap_of_classTimeTower`).

**The proof, in words.** Lifting the exponent gives `v₅(16^{5ⁿ} − 1) = v₅(4^{5ⁿ} + 1) = n + 1`, so `2^{4·5ⁿ} = 1`,
`2^{2·5ⁿ} = −1`, and `2^{4·5^{n−1}} ≠ 1`: the order is `4·5ⁿ`. A rung is `αˣ + βˣ`; through a complex pair `α, β` with
`α + β = λ`, `αβ = q`, the rung of the rung is `(αᵐ)ᵏ + (βᵐ)ᵏ`. The bound at every layer is rh-lean's `dk_sq_le`
(`λ = 2√q cos θ`, rung `x` is `2q^{x/2} cos xθ`).

**Route.** The door `jointExistenceWithGap_of_classTimeTower` reaches the terminal with `ClassTimeInputTower`, `ProjectedInputRef` and `ConditionalInput`; `tower_of_weil` takes `WeilEveryLevel` from `IcosianBaseChange.lean`.

**Status.** Proved at every layer: definiteness, inertness of 2, the tower step, Ramanujan for the base-changed
eigenvalues. Open: `IwasawaZero` (classical: `h(ℚ(√5)) = 1`, totally ramified at the one prime above 5); the degree
`2·5ⁿ` and Frobenius at 2 (not in Mathlib at this pin); the icosian classes over a layer and their own Hecke operators;
the masses `2^{1−d}|ζ(−1)| h` and `#K₂`; the 2-power cyclotomic tower of the alpo.ge tree.

### `IcosianLadder.lean`: The icosian ladder: the rungs of the Iwasawa tower on the braid ladder of the time steps

**Kind.** Theorem (the braid ladder as rungs, the ×5 step up the tower, the pair at the period `kN`, the ticks of their
kernel at every period `2ᵃ`, the doors); Refutation (the ticks of period 5 and 4 are false below the edge for finite
spectra); statements used only as hypotheses (`PeriodTick`, `FinitePeriodTick`, `SORungTowerAt`). An Opus agent's
module, checked here: no `sorry`, the standard axioms (`scratch_icosian_ladder/axioms_recheck.out`).

**What it proves.** Tom, 2026-11-21: "can we wire this up now", "yep do both dispacthc and agent": the rungs of
`IcosianTower.lean` joined to the braid ladder of `BraidLadder.lean` and `BraidTime.lean`. **`braid_eq_dk`**: the
braid ladder `2, 3, 7, 18, 47, …` is the rung sequence `dk 3 1 n` of `λ = 3` at the norm `1`; **`braid_mul`**:
`braid (mk) = dk (braid m) 1 k`, so doubling and tripling (`BraidTime`) are the cases `k = 2, 3`, and
**`braid_five_pow`**: `braid (5ᵉm)` is `t ↦ t⁵ − 5t³ + 5t` iterated. **`braid_layer_succ`**: at the residue degrees
`2·5ⁿ` of the inert prime 2, one layer up the tower is the ×5 step, at the norm `1` of the unit `φ²` where `towerRung`
has `2^{2·5ⁿ}`; **`braid_cosh`**, **`braid_sq_gt`**: the braid rungs are boosts, outside Ramanujan's bound at every
rung, where the tower's rungs are rotations. **`pair_rung_pow`**: for two eigenvalues the ladder value at the period
`kN` is exactly `dk (t(N)) 1 k`. **`periodTick_mul`**, **`periodTick_two_pow`**: the tick of period `k` on their
kernel above the edge `t > 2` composes, and their kernel ticks at every period `2ᵃ`. **`periodTick_of_finite`**: the
tick on their kernel follows from the same inequality for finite spectra. **`not_tick_five_below_edge`**: below the
edge the tick of period 5 is false (four equal eigenvalues, `t = 2/3`, `dk(2/3, 1, 5) = 482/243`). The doors:
**`soBraidRungAt_of_tower`** (with `PeriodTick k`, a rung at `n/kᵉ` gives `BraidTime.SOBraidRungAt`),
**`jointExistenceWithGapAt₂_of_dyadic`** (no input beyond the start) and **`jointExistenceWithGapAt₂_of_quinary`**
(with `FinitePeriodTick 5`), both to `ConnectedStart.JointExistenceWithGapAt` at `SO(3) × ℤ/2`.

**The proof, in words.** A rung is `αˣ + βˣ`; with `α + β = 3`, `αβ = 1` it is `φ^{2x} + φ^{−2x}`, and `dk_comp`
makes the rung of the rung. For a pair the ladder value is `x/y + y/x`, and raising both to the `k`-th power is the
rung `k`. The tick composes because `t ↦ dk t 1 k` is monotone on `[2, ∞)` (`dk_one_mono`) and the edge is kept by
each tick; their partition functions are limits of finite spectra (`SliceGaussLaw.slice_spectrum`), so a finite tick
passes to the limit (`tendsto_dk`).

**Route.** The doors `jointExistenceWithGapAt₂_of_dyadic` and `jointExistenceWithGapAt₂_of_quinary` reach the
terminal at `SO(3) × ℤ/2` through `BraidTime.jointExistenceWithGapAt₂_of_braidRung`; inputs: the start
`SORungTowerAt` (and `FinitePeriodTick 5` for the quinary door).

**Status.** Proved: the ladder as rungs, the ×5 step, the pair, the ticks at every `2ᵃ`, the reduction to finite
spectra, the refutations below the edge, the doors. Open: `FinitePeriodTick 5` (believed true: an equality for every
pair, and an exact check of random spectra with 3 to 6 eigenvalues found no violation at `k = 3, 5, 7`,
`scratch_icosian_ladder/tick_check.out`; evidence, not proof); the start `SORungTowerAt`; that the ladder value grows
with the period between the periods `kᵉN₀`. The doors restate the time defect: `SORungTowerAt k` asks the same rung at
the smaller period at the same rate, so the ×5 step adds the divisors `n/5ᵉ` as starting points and does not raise
the rate; where `5 ∤ n` it is `SOBraidRungAt` itself.

### `FrobeniusPoints.lean`: The distance `N(π − 1)` as a number of points: curves over `𝔽₂`, `𝔽₄` and `𝔽₁₆₇`

**Kind.** Computation (main ones: `points_two`, `disc_two`, `points_two_hurwitz`, `points_four_hurwitz`, `points_1728`, `points_0`, by `decide +kernel`); Theorem (`energy_range`, `trace_167`); Identification, proved (`j_1728`, `j_0`: Mathlib's two curves have the invariants of the classes `0` and `11`; `points_two_hurwitz`: the distances `N(α − 1)` agree with the numbers of points); Imported, not proved (that the number of points is `N(π − 1)` for a Frobenius `π`; Deuring's theorem that the Hurwitz order is the endomorphism ring of `E3`; supersingularity of the classes' curves).

**What it proves.** Tom, on the list "Not done" of `QuaternionLadder.lean`: "chase this". `points W` counts the
solutions of the Weierstrass equation over a finite ring, plus the point at infinity. **`points_two`**: the five curves
`E1`, …, `E5` over `𝔽₂` have `1, …, 5` points (`disc_two`: discriminant `1`); `energy_range`: these are the integers
the rotation energy at `q = 2` allows. **`points_two_hurwitz`**: the Hurwitz half-steps of norm two have `N(α − 1)`
equal to the number of points of `E1`, `E3` or `E5` (the curves with `a₁ = 0`), for `6`, `12`, `6` of them.
**`points_four_hurwitz`**: `N(α² − 1)` is the number of points over `𝔽₄` of the curve whose count over `𝔽₂` is
`N(α − 1)` (`points_four`: `5, 9, 5`): doubling the period is extending the field. **`points_1728`**, **`points_0`**:
Mathlib's `ofJ1728` and `ofJ0` over `𝔽₁₆₇` have `168` points; `j_1728`, `j_0`: their invariants are those of the
classes `0` and `11` of `Level167Curves.lean`; `trace_167`: trace `0`, the corner `i`.

**The proof, in words.** The counts are kernel computations (`decide +kernel`): `points` is the cardinality of a filter
of `univ : Finset (F × F)`, four pairs over `𝔽₂` and 27 889 pairs for each curve over `𝔽₁₆₇`; `points4` filters the
sixteen pairs of the list `elts4`, which is complete (`elts4_complete`, by `fin_cases`). `points_two_hurwitz` and
`points_four_hurwitz` evaluate `Hur.norm (Hur.sub α Hur.one)` and the same for `α²` on each element of
`Hur.halfSteps 2`. `energy_range` uses `LadderBridge.rotEnergy_two_cusp`, `cos π = −1` and `LadderBridge.two_lt_edge`.
`j_1728` and `j_0` are Mathlib's `ofJ1728_j`, `ofJ0_j` against `Level167.ssJ167_zero` and `ssJ167_eleven`.

**Route.** No door's proof uses it: none of its 16 theorems is on a route (12 are end results). Its proofs use `LadderBridge.rotEnergy_two_cusp`, `LadderBridge.two_lt_edge` and, from `Level167Curves.lean`, `fact167`, `factNotSquare`, `ssJ167_zero` and `ssJ167_eleven`; none is on a route. `Level167Curves.lean` has five theorems on a route (`level167_two_kappa_lt`, `classTimeInput_of_level167`, `classBlockInput_of_level167` and the doors `jointExistenceWithGap_of_classTime167`, `jointExistenceWithGap_of_classBlock167`), and this module uses none of them. It proves and assumes no closed statement; `SupersingularCounts.lean` and `GoldenCurve.lean` build on it, off route.

**Status.** Not on a route. Exact: the numbers of points, the discriminants, the counts of half-steps, the invariants.
Classical and not proved here: that the number of points is `N(π − 1)` for a Frobenius `π` in the endomorphism ring;
that the Hurwitz order is the endomorphism ring of `E3` over the algebraic closure (Deuring); that the curves of the
classes with invariant in `𝔽₁₆₇` are supersingular. What is proved is that the numbers agree. Not established: the
other nine classes with invariant in `𝔽₁₆₇`, the count over `𝔽₁₆₇²`, the fifteen orders.

### `SupersingularCounts.lean`: The two curves with trace zero, over every field of the right size

**Kind.** Theorem (all eleven; main ones: `card_j1728`, `cube_bijective`, `card_j0`, `points_ofJ1728`, `points_ofJ0`, `trace_zero`). No step is a kernel Computation, and nothing is Imported: the one classical input, the number of square roots by the quadratic character, is Mathlib's `quadraticChar_card_sqrts`.

**What it proves.** Tom, on counts made one field at a time by the kernel: "so why aren't you proving the rest in
lean". For any finite field `F` with `q` elements: **`card_j1728`**: if `q ≡ 3 (mod 4)`, `y² = x³ + a x` has exactly
`q` solutions, for every `a`. **`cube_bijective`**: if `q ≡ 2 (mod 3)`, cubing is a bijection of `F`; **`card_j0`**:
then `y² + y = x³` has exactly `q` solutions. **`points_ofJ1728`**, **`points_ofJ0`**: Mathlib's `ofJ1728 F` and
`ofJ0 F` have `q + 1` points; **`trace_zero`**: the trace is zero, the ladder value of the Frobenius is `0`, the corner
`i`, at every such field. `points_1728_167`, `points_0_167`: the counts of `FrobeniusPoints.lean` at 167 without the
enumeration; `points_0_two`: the three points of `E3`.

**The proof, in words.** `card_j1728`: `q` is odd, so the characteristic is not two. The number of solutions is the sum
over `x` of the number of square roots of `x³ + a x` (`card_sq_eq`), and `c` has `χ(c) + 1` square roots for the
quadratic character (`card_sqrts`, from Mathlib's `quadraticChar_card_sqrts`). Since `q ≡ 3 (mod 4)`, `χ(−1) = −1`;
`x ↦ −x` changes the sign of `x³ + a x`, so reindexing by `Equiv.neg` shows the sum of `χ` is its own negative, hence
zero, and the count is `q`. `cube_bijective`: with `3e = 1 + 2(q − 1)`, `(x³)^e = x` by
`FiniteField.pow_card_sub_one_eq_one` (`x = 0` apart), so cubing is injective, hence surjective on a finite type.
`card_j0` maps a solution `(x, y)` to `y` (`Finset.card_bij`): injective because `x³ = y² + y` fixes `x`, surjective
because cubing is onto. `points_ofJ1728` and `points_ofJ0` match the filter of `FrobeniusPoints.points` with Mathlib's
coefficients by `simp`. No step is an enumeration.

**Route.** No door's proof uses it: none of its 11 theorems is on a route (4 are end results; no other module uses them). From the project it uses only the theorem `Level167.fact167`, off route, and the definition `FrobeniusPoints.points`; it proves and assumes no closed statement. The docstring names no statement on a route.

**Status.** Not on a route. It is the elementary proof that these two curves have trace zero at these primes. It is not
Hasse's theorem for a general curve, nor Weil's for the curve of genus two, nor the statement that the number of points
is `N(π − 1)` for a Frobenius in an endomorphism ring: Mathlib at this pin has the group law of an elliptic curve and no
Frobenius endomorphism, no degree of an isogeny and no zeta function of a curve, and none is built here.

### `GoldenJacobian.lean`: The Jacobian of the golden plane: its reduction at 167, and its Frobenius at 5, 7, 11, 13

**Kind.** Computation (main ones: `sextic_factor`, `nodes_nonsplit`, `singular_eq`, `points_167`, `points_more`, `quad_five`, …, `quad_thirteen`, by `decide +kernel`); Theorem (`flipOdd_iff`, `frobenius_of_quad`, `walk_five_frobenius`, …, `walk_thirteen_frobenius`); Identification, proved in number and sign (`nodes_eq_pairs`; the `walk_…_frobenius`: the walk on the odd plane satisfies the curve's Frobenius equation at `5, 7, 11, 13`); Imported, not proved (the curve as the quotient of the modular curve of level 167 by its involution; Deligne and Rapoport, Ribet; Eichler and Shimura).

**What it proves.** On the genus-two curve of `GoldenCurve.lean` (LMFDB `27889.a.27889.1`, discriminant `167²`). At
167: **`sextic_factor`**: `4f + h² = (x − 6)²(x − 24)²(x² + 64x + 149)` over `𝔽₁₆₇`; `singular_eq`, `singular_167`:
exactly two singular points, nodes over `x = 6` and `x = 24`; **`nodes_nonsplit`**: at each node Frobenius exchanges
the branches; `points_167`, `bad_trace`: `170` points, trace `−2`. Against the fifteen classes: **`flipOdd_iff`** (the
flip-odd plane has one coordinate per exchanged pair) and **`nodes_eq_pairs`**: the nodes are as many as the exchanged
pairs, two, the genus. At more primes: **`traces_five`**, `traces_seven`, `traces_eleven`, `traces_thirteen`: from the
numbers of points, the two Frobenius traces have sum and product `(−2, 1)`, `(−5, 5)`, `(0, 0)`, `(−5, 5)`.
**`frobenius_of_quad`**: if `B² − sB + π` (`quad`) does not see the flip of its second class, it vanishes on the odd
plane. **`walk_five_frobenius`**, …, **`walk_thirteen_frobenius`**: the half-step of norm `p` on the odd plane satisfies
the equation of the Frobenius traces of the curve over `𝔽_p`.

**The proof, in words.** The facts at 167 are kernel computations over `ZMod 167` (`decide +kernel`): the
factorisation at each of the 167 values, the absence of roots and square roots, the singular set as a filter of all
pairs, the count of 168 solutions. `flipOdd_iff` uses `Flip167.flip167_pairs`, `cases_flip` (kernel) and
`Flip167.flipOdd_fixed`. The counts at `5, …, 13` are `GoldenCurve.pointsC` over the lists `eltsP p` and `eltsQ p a b`,
by the kernel; `sumAt` and `prodAt` evaluate `traceSum` and `traceProd` on them. `quad_sum` exchanges the sums so that `quad` against `u` is `B(Bu) − sBu + πu`;
`frobenius_of_quad` applies `Flip167.sum_mul_odd` (flip-invariant coefficients kill an odd observable). The invariance
on `brandt167q5`, …, `brandt167q13` of `Ramanujan167a.lean` is checked by the kernel (`quad_five`, …,
`quad_thirteen`).

**Route.** No door's proof uses it: none of its 38 theorems is on a route (16 are end results; no other module uses them). It assumes the predicate `Flip167.FlipOdd` in `frobenius_of_quad` and in `walk_five_frobenius`, …, `walk_thirteen_frobenius`, and characterises it in `flipOdd_iff`; none of their conclusions is a statement, so no pair with `FlipOdd` is listed in "Which statement gives which". Its proofs use `Flip167.flip167_pairs`, `Flip167.flipOdd_fixed`, `Flip167.sum_mul_odd` and `Level167.fact167`, none on a route; the tables are definitions of `Ramanujan167a.lean`, none of whose 73 theorems is on a route. The docstring names no statement on a route.

**Status.** Not on a route. Classical, not proved here: that the curve is the quotient of the modular curve of level
167 by its involution, that the lattice of its nodes at 167 is the odd plane with the half-steps acting on it (Deligne
and Rapoport; Ribet), and that the agreement at every prime follows (Eichler and Shimura). What is proved is the
agreement in number and sign at 167, and of the equations at six primes (with `GoldenCurve.walk_two_frobenius`,
`walk_three_frobenius`); the tables are Sage's. Not determined: which node belongs to which pair. Weil's bound is
checked by inspection (`weil_checked`). The primes above 13 are not done.

## The trace route and the transfer step: traces, openings, clocks, Poincaré (2026-11-17, 2026-11-18)

These thirteen modules work on the time transfer spectra of the submission's slice kernel, finite quadrature
spectra whose power sums converge to their partition functions `periodZ` (`SliceGaussLaw.slice_spectrum`), and on
the passage from a ratio of those spectra to the doors of `TimeDefectRoute`. `EvenOddTrace` writes the doubling
defect of a trace as the odd trace of two copies and `KerrOrbits` puts the tripling defect beside it; `CubicClock`,
`BlockAndCurve` and `SpaceTick` turn the same odd trace into the tick `(s − 2)² ≤ s(2n)` of the ladder value, for
every finite spectrum, on their kernel in time, and along every axis of their lattice. `OpeningGrowth` and
`OpeningSize` work the two inputs of the time-defect route of `OpeningTrace` and `OpeningTraceWilson`: (a), the
shape, is restated and shown to hold in a model class (image sums of a nonnegative kernel, which contains
independent bosonic modes with nonnegative mode coefficients); (b), the size, is proved at a tall box at every
coupling. `SpectralTriple`, `TripleRatio` and `TripleJoin` state the gap of the transfer step as a Poincaré
inequality for a jump energy in the vacuum's measure, prove it in every finite volume, and join it to
`TimeDefectRoute.SliceRatio` and to doors; `ConfinedTrace` joins the letters of `HolonomyTrace` to the thermal door
of `ChessBound`, `OpeningWord` restates the open statement as a dyadic drop of one word, and `RicciFlow` reads their
running coupling as a Ricci flow of the gauge group. Every door below proves the terminal
`YangMills.JointExistenceWithGap` from named hypotheses that are open; the terminal itself rests on the project's one
`sorry`, `YangMills.wordLossContraction` (`YMGap/Challenge.lean`), which none of these modules proves.

### `EvenOddTrace.lean`: The even and the odd trace: sign, count, magnitude

**Kind.** Theorem (main ones: `oddTr_nonneg`, `oddTr_ge`, `odd_div_even`, `abs_zs_le`, `confinedS_le`,
`p_le_of_dominatedS`).

Tom: "it will be even odd trace and some weight count sign magnitude that ensures it's positive".

**What it proves.** For a finite spectrum `S` (`TraceConcentration.Spectrum`, eigenvalues `λᵢ ≥ 0`,
`Z n = Σ λᵢⁿ`), two copies split under their swap into `evenTr` and `oddTr`, with `Z n² = E + O` (`even_add_odd`)
and `Z(2n) = E − O` (`even_sub_odd`). Sign: `oddTr_eq` (`O = ½ Σ_{i ≠ j} λᵢⁿ λⱼⁿ`), **`oddTr_nonneg`**,
`oddTr_lt_evenTr`. Count: the vacuum pair is in the even part (`top_le_even_sub_odd`), and the odd trace is at least
the pairs (vacuum, excited state), `λ₁^{2n} · s n ≤ O` (**`oddTr_ge`**). Magnitude: **`odd_div_even`**,
`O/E = tanh(p n / 2)` with `p n = 2 log Z n − log Z(2n)` the doubling defect; so "the doubling defect is small" is
exactly "the odd trace is a small fraction of the even trace". Part 2 adds the statistics sign of a letter to the
holonomy integral of `HolonomyTrace`: `zs` is bosons plus fermions on odd windings, minus on even ones;
**`abs_zs_le`**, `one_sub_zs_pos`, **`confinedS_le`**, and `p_le_of_dominatedS`: a trace dominated with the signs has
doubling defect at most `2B` of the bosonic count.

**The proof, in words.** `E` and `O` are `(Z n² ± Z(2n))/2`, so the splitting is `ring`. `oddTr_eq` is
`Spectrum.Z_sq_sub_Z_two_mul`; nonnegativity uses only that every eigenvalue is nonnegative, a field of `Spectrum`
(for the Wilson theory that is reflection positivity); `O < E` because `E − O = Z(2n) > 0`. For `oddTr_ge` the proof
writes `Z n² = λ₁^{2n}(1 + s n)²`, `Z(2n) = λ₁^{2n}(1 + s(2n))` and uses `s(2n) ≤ s(n)²` (`Spectrum.s_two_mul_le`).
For `odd_div_even`, `e^{p} = (E + O)/(E − O)` (`exp_p_eq`, from `Spectrum.exp_p`); with `a = e^{p/2}`,
`tanh(p/2) = (a² − 1)/(a² + 1) = O/E`. In part 2, `abs_zs_le` splits on the parity of the winding, and `confinedS_le`
compares the products factor by factor, the bosonic count at the winding `(k + 1)n` staying below one
(`HolonomyTrace.Letters.z_winding_le`); `p_le_of_dominatedS` is `HolonomyTrace.p_le_of_dominated` for that count.

**Route.** No door's proof uses this module; `dag/ROUTES.md` lists it under "Proved, on no route to the terminal".
The arrow it adds is `EvenOddTrace.DominatedS ⟹ HolonomyTrace.Dominated` (`EvenOddTrace.dominated_of_dominatedS`),
and `p_le_of_dominatedS` carries it to the doubling defect through `HolonomyTrace.p_le_of_dominated`. Its docstring
places the open magnitude at the input T8 of `PLAN.md`.

**Status.** Route status: not on a route. The sign and the count are proved; the magnitude is the open statement.
That the odd trace is a small fraction of the even one at one box is the input T8 of `PLAN.md`, and nothing here
proves it. Not here: the Wilson partition functions as these traces in four directions (T6), or a swap of the
chamber itself. Pure Yang–Mills has no fermionic letters; part 2 is stated for both statistics because the source is.

### `KerrOrbits.lean`: The horizons and the orbits on the trace route: doubling and tripling

**Kind.** Theorem (main ones: `horizon_factor`, `cubic_form`, `orbit_param`, `triple_le`, `defect_between`,
`p_le_p3`); Reading (`PhotonOrbit`, `photonOrbit_of_angle`: the Kerr formula in these symbols with no metric, a
reading exact for two eigenvalues only).

Tom: "the horizons and the orbits of the kerr".

**What it proves.** Two eigenvalues `x, y > 0` with `2M = x + y`, `a² = xy` are two horizons
(**`horizon_factor`**: `r² − 2Mr + a² = (r − x)(r − y)`); the ladder value `ladder x y = (x + y)²/(xy)` is at least
`4`, with equality exactly at `x = y` (`ladder_ge_four`, `ladder_eq_four_iff`). In units of the odd trace `xy` the
even, doubled and tripled traces are `s − 1`, `s − 2` and `(s − 3)(x + y)` (`even_form`, `square_form`,
**`cubic_form`**); `double_ratio`, `triple_ratio`; with `x = g e^τ`, `y = g e^{−τ}`, `a²/M² = 1/cosh²τ`
(`spin_param`). The orbits: `PhotonOrbit M a² r` is `r(r − 3M)² = 4a²M`, the circular equatorial photon orbit of a
Kerr hole in either sense; **`photonOrbit_of_angle`** (if `cos² 3φ = a²/M²` then `r = 4M cos²φ` is an orbit),
`triple_param` (the tripled trace is the same cubic `cheb3` at the imaginary angle), **`orbit_param`**
(`cos² 3φ · cosh² τ = 1`), with the zero-spin and extremal cases (`schwarzschild_orbit`, `extremal_meet`). For any
finite spectrum, with the tripling defect `p3`: **`triple_ge`**, **`triple_le`** (`2 Z O ≤ Z(n)³ − Z(3n) ≤ 3 Z O`),
**`defect_between`** (`1 − e^{−p} ≤ 1 − e^{−p₃} ≤ (3/2)(1 − e^{−p})`), `p_le_p3`.

**The proof, in words.** The two-eigenvalue statements are algebra (`ring`, `field_simp`; `ladder_ge_four` is
`(x − y)² ≥ 0`). For the orbit, at `r = 4M cos²φ`, `r(r − 3M)² = M³ cheb3(2cos φ)² = 4M³ cos² 3φ` (`cheb3_cos`, from
`Real.cos_three_mul`), which is `4a²M` under the hypothesis; `orbit_param` feeds `spin_param` into it. The orbit is
the formula in these symbols; no metric is in the file. The spectral part rests on `power_sums`, proved by induction
on the finite set: for nonnegative numbers `Σx³ ≤ (Σx)(Σx²)` and `3(Σx)(Σx²) ≤ (Σx)³ + 2Σx³`. At `xᵢ = λᵢⁿ` the
first is `Z(3n) ≤ Z(n) Z(2n)`, which with `Z(2n) = Z(n)² − 2O` is `triple_ge`; the second is `triple_le`. Since
`1 − e^{−p} = 2ZO/Z³` and `1 − e^{−p₃} = (Z³ − Z(3n))/Z³`, dividing by `Z³` gives `defect_between`.

**Route.** No door's proof uses this module (listed under "Proved, on no route to the terminal"). The only
predicate it concludes is `KerrOrbits.PhotonOrbit`, which no arrow of `dag/ROUTES.md` uses. Its docstring relates it
to input (a), `OpeningTrace.DiagonalGrowth`, which it does not give; on the route that input enters as
`OpeningTraceWilson.WilsonDiagonalGrowth ⟹ TimeDefectRoute.SliceRatio` (`TimeDefectRoute.sliceRatio_of_timeDefect`).

**Status.** Route status: not on a route. The doubling and the tripling measure the same quantity within the factor
`3/2`, so a recursion on triplings (their blocks are odd and at least 3) has an input of the size of the recursion
on doublings. Open: it gives neither input (a) (`OpeningTrace.DiagonalGrowth`) nor `OpeningGrowth.DiagonalSquare`;
no recursion for the tripling defect (the counterpart of `Spectrum.p_double_le`) is proved. The Kerr reading is exact
for two eigenvalues; for a longer spectrum the horizon and the orbit are not defined.

### `OpeningGrowth.lean`: Input (a) of the time-defect route, the shape: reductions and a model class

**Kind.** Theorem (main ones: `diagonalGrowth_iff_space`, `diagonalSquare_of_growth`, `square_iterate`,
`wilson_gap_of_square`, `growth_of_imageSum`, `torus_sum_cosSeries`, `fock_growth`); Conjecture
(`OpeningTraceWilson.WilsonDiagonalGrowth`, `WilsonDiagonalSquare`, open on their theory).

**What it proves.** The time-defect route asks (b), the size of the time defect `D(N, n) = 2 log Z(N; n) −
log Z(2N; n)` at one box, and (a), `DiagonalGrowth D c N₀ n₀`: along one diagonal, doubling the spatial side
multiplies the time defect by at most `c`. This file is about (a). Part 1, for any log-partition function:
`mixed_time_space`, **`diagonalGrowth_iff_space`** ((a) iff `S(4M; n) − 2S(2M; n) ≤ (c − s) D(2M; n)`, `S` the
space defect with `s` copies), `diagonalGrowth_extensive_iff` (at `c = s`: doubling the time period at most doubles
the space defect), and on their kernel `wilsonDiagonalGrowth_iff_space` (`s = 8`). Part 2, the hypothesis the
recursion uses: **`DiagonalSquare D K N₀ n₀`** (once `K·D(M, n) < 1`, `D(2M, 2n) ≤ K·D(M, n)²`),
**`diagonalSquare_of_growth`** (`K = 4c`; the converse is not claimed), `square_iterate`, `gap_of_square`, and
**`wilson_gap_of_square`** (their `wilson_gap` with (a) and (b) replaced by `WilsonDiagonalSquare a β K` and
`K·defect ≤ ρ`). Part 3, a model class where (a) holds at every box with `c = 2^d`: `ImageSum`,
**`growth_of_imageSum`**, `fock_timeDefect` (independent bosonic modes: `D = Σ_p log coth(Nω_p/2)`),
**`torus_sum_cosSeries`** (Poisson summation on the torus), **`fock_growth`**.

**The proof, in words.** `mixed_time_space` is the ring identity `D(N; 2n) − s D(N; n) = S(2N; n) − 2S(N; n)`; at
`N = 2M` it moves the inequality of (a) across. `diagonalSquare_of_growth`: `4c·D(M, n) < 1` gives `D(M, n) < 1/4`,
the time concentration (proved on their kernel, `OpeningTraceWilson.timeConcentrates`) gives `D(2M, n) ≤ 4D(M, n)²`,
and (a) multiplies by `c`. `square_iterate` is an induction (`K D` at the next box is at most `(K D)²`), and
`gap_of_square` turns `r^M ≤ 2D ≤ ρ^{2ᵏ}` at `M = 2ᵏN₀` into `r ≤ exp(log ρ / N₀)` by an `M`-th root;
`wilson_gap_of_square` runs this on the quadrature spectra of `slice_spectrum`. In part 3, `growth_of_imageSum` uses
that `2nℤ^d` is the image of `nℤ^d` under `x ↦ 2x`, so with `κ ≥ 0` its sum is the smaller
(`tsum_comp_le_tsum_of_inj`), and `(2n)^d = 2^d n^d`. `torus_sum_cosSeries` is proved from the character sums of
`(ℤ/n)^d` (`charSum_one`, geometric sums of roots of unity), which vanish unless `n` divides every coordinate.
`fock_growth` assembles these. For the free lattice scalar, the hypothesis of `fock_growth` (nonnegative Fourier
coefficients of `log coth(N E/2)`) follows from a standard argument (a Bernstein function, Schoenberg) that is not
formalised; `scratch_opening_growth/` checks it numerically, and on 2D Ising (exact, Kaufman) finds the route
through (a) closing on 16 of 70 diagonals and the route through the square on 33.

**Route.** No door's proof uses this module (listed under "Proved, on no route to the terminal"). Its arrows in
`dag/ROUTES.md`: `OpeningGrowth.ImageSum ⟹ OpeningTrace.DiagonalGrowth` (`OpeningGrowth.diagonalGrowth_of_imageSum`);
`OpeningTrace.DiagonalGrowth ⟹ OpeningGrowth.DiagonalSquare` and `OpeningTrace.TimeConcentrates ⟹
OpeningGrowth.DiagonalSquare` (`OpeningGrowth.diagonalSquare_of_growth`); `OpeningTraceWilson.WilsonDiagonalGrowth ⟹
OpeningGrowth.WilsonDiagonalSquare` (`OpeningGrowth.wilsonDiagonalSquare_of_growth`). The nearest statement on a route
is the one it restates, `OpeningTraceWilson.WilsonDiagonalGrowth ⟹ TimeDefectRoute.SliceRatio`
(`TimeDefectRoute.sliceRatio_of_timeDefect`). No arrow leaves `WilsonDiagonalSquare`.

**Status.** Route status: not on a route. Open: (a) itself on their theory, and `WilsonDiagonalSquare`, at any `β`
beyond what strong-coupling bounds give. Reflection positivity gives lower bounds on defects and the squaring in
time; (a) asks an upper bound on the defect of the larger box. Exchanging time with a space direction leads to boxes
with unequal spatial periods, and positivity and symmetry alone cannot give one `c` for every diagonal (2D Ising
needs `c ≥ 188` at `(16, 2)`, `β = 0.3`). The model class is free and bosonic and does not contain the Wilson theory.
`DiagonalSquare` does not replace (b).

### `OpeningSize.lean`: Input (b) of the time-defect route at a tall box, at every coupling

**Kind.** Theorem (main ones: `eigenvalue_le_of_floor`, `p_le_of_ratio`, `sample_eigenvalue_le`,
`defect_le_explicit`, `exists_tall`, `wilson_gap_tall`); Conjecture (`OpeningTraceWilson.WilsonDiagonalGrowth`, open,
the one input of `wilson_gap_tall`); Reading (input (a) at a tall box as a statement on the finite-size gap, "a
reading, not a theorem").

**What it proves.** Input (b), `WilsonTimeDefectSmall a β c ρ N₀ n₀` (`4c · D(N₀, n₀) ≤ ρ`), was proved before only
at the box `(1, n₀)` and for `8cβE ≤ ρ`. Here it holds at every `β ≥ 0` at a box tall in time. Linear algebra:
**`eigenvalue_le_of_floor`** (a Hermitian matrix with real entries `c f_a f_b ≤ s_ab ≤ f_a f_b` has every non-top
eigenvalue at most `(1 − c)` times the top one), from `eigenvalue_le_of_form` and `form_le_of_floor`. Spectra:
**`p_le_of_ratio`** (ratio `r` gives `p N ≤ 2 e^{p 1} r^{N−1}`). Their kernel, with
`ratioR = 1 − e^{−2β·#links}`: **`sample_eigenvalue_le`** (every quadrature matrix of `heat` has that ratio),
`slice_spectrum_ratio`, **`defect_le_explicit`** (`defect N ≤ 2 e^{2βE} ratioR^{N−1}`). Input (b):
`timeDefectSmall_of_tall`, `timeDefectSmall_of_period` (`(N₀ − 1) e^{−2β·#links} ≥ 2βE + log(8c/ρ)` suffices),
**`exists_tall`** ((b) at `(N₀, n₀)` for all large `N₀`), **`wilson_gap_tall`** (`wilson_gap` with (a) the only input).

**The proof, in words.** The Doeblin floor of `EigenRatio` is applied to each quadrature matrix instead of the
operator, because `periodZ` is known only as a limit of the quadrature traces. `form_le_of_floor` splits
`s = (s − c f⊗f) + c f⊗f`: the rank-one part vanishes on `w ⟂ f`, and the rest has nonnegative entries at most
`(1 − c)s`, so its form is at most `(1 − c) M ‖w‖²`; `eigenvalue_le_of_form` finds a nonzero `w ⟂ f` in the span of
two eigenvectors. `sample_eigenvalue_le` takes `f_i = √m_i evenPart(tag i)`, the floor from `EigenRatio.remR_nonneg`
and the ceiling from `EigenRatio.heatR_le`. `p_le_of_ratio`: the excited part of `Z(N)` is at most
`(rλ)^{N−1} Z(1)`, `Z(1)/λ ≤ e^{p 1}`, `Z(2N) ≥ λ^{2N}`, so `p N ≤ 2 log(1 + u) ≤ 2u`. `defect_le_ratio_pow` takes a
spectrum at each large quadrature (`exists_spectrum`), applies both, and passes to the limit (`quadZ_tendsto`);
`SliceDoubling.defect_one_le` gives the explicit form, and `1 − f ≤ e^{−f}` the period.

**Route.** Four doors use eight of its theorems, all linear algebra and spectra (`p_le_of_ratio`,
`eigenvalue_le_of_form`, `re_form_eq`, `re_form_le`, `form_expand`, `inner_basis_apply`, `inner_basis_basis`,
`toEuclideanLin_basis`): `jointExistenceWithGap_of_quadPoincare`, `jointExistenceWithGap_of_quadPoincare_thermal`,
`jointExistenceWithGap_of_slicePoincare` and `jointExistenceWithGap_of_slicePoincare_thermal`. The chain:
`TripleRatio.SliceQuadPoincare ⟹ TimeDefectRoute.SliceRatio` (`TripleRatio.sliceRatio_of_quadPoincare`, through
`TripleRatio.defect_le_of_quadPoincare`, which uses `p_le_of_ratio`) or `TripleJoin.SlicePoincare ⟹
TimeDefectRoute.SliceRatio` (`TripleJoin.sliceRatio_of_slicePoincare`); `TripleRatio.FamilyQuadPoincare` or
`TripleJoin.FamilySlicePoincare ⟹ TimeDefectRoute.FamilySliceGapInput`
(`TripleRatio.familySliceGapInput_of_quadPoincare`, `TripleJoin.familySliceGapInput_of_slicePoincare`);
`FamilySliceGapInput` with `TimeDefectRoute.SliceTransferBridge ⟹ JointExistenceWithGap`
(`jointExistenceWithGap_of_sliceGap`), the thermal doors adding `TimeDefectRoute.ThermalVanishes ⟹
TimeDefectRoute.SliceTransferBridge` (`TimeDefectRoute.sliceTransferBridge_of_thermalVanishes`). Open on the chain,
status hypothesis: `FamilyQuadPoincare`, `FamilySlicePoincare`, `SliceTransferBridge`, `ThermalVanishes`. Its own
input (b) concludes `OpeningTraceWilson.WilsonTimeDefectSmall`, whose arrow `WilsonTimeDefectSmall ⟹
TimeDefectRoute.SliceRatio` (`TimeDefectRoute.sliceRatio_of_timeDefect`) no door's proof takes from this file.

**Status.** Route status: on a route (8 of its 23 theorems are used by a door's proof). Open: input (a) at the tall
box and with the same `c`; the tall box makes it harder. There (a) reads, up to `O(1/N₀)`, as "the finite-size gap
does not decrease under spatial doubling and the multiplicity of the low states grows by at most `c`": a reading,
not a theorem. The ratio delivered is about the Doeblin ratio of the starting side, a gap exponentially small in its
volume. The tall box costs `N₀ ~ e^{2β·#links(n₀)}`, so this does not supply `TimeDefectRoute.FamilyTimeDefect` (a
box of fixed physical size), only (b) at fixed `β`. On the exact `ℤ₂` tori of `scratch_opening_size/`, past the
transition no `N₀ ≤ 2000` satisfies (b) and the first step of (a) at side 2 together.

### `CubicClock.lean`: The clock from a cubic start, and the pole as its threshold

**Kind.** Theorem (main ones: `tick_le`, `ratio_pow_le_exp`, `gapForm_nonneg_of_ladder`, `positivity_of_time`,
`cube_above_pole`, `gap_every_cube`); Identification (`det_metric_ladder`, `traceLadder_eq_ladderOfDefect`,
`poleSpectrum_tick`: the pencil's metric, the doubling defect and the pole pair in the ladder variable, proved);
Conjecture (`CubicStart`, not proved at any box of the Wilson family).

Tom: "the cubic start is intersting though does it connect"; "we alos have the 2x2 at the pole".

**What it proves.** One direction, for every finite spectrum with ladder value `s(n) = Z(n)²/O(n)`
(`TraceLadder.traceLadder`): **`oddTr_double_le`** (`O(2n) ≤ O(n)²`), **`tick_le`** (`s(2n) ≥ (s(n) − 2)²`, an
equality for two states), `ladder_grows`, `tick_iterate`, **`ratio_pow_le_exp`** (if `s(n) ≥ 4cosh²τ`, every other
eigenvalue has `(λⱼ/λ_top)ⁿ ≤ e^{−2τ}`), `ladderOfDefect` and `four_lt_ladderOfDefect_iff` (past the cusp `4`
exactly when the defect is below `log 2`). The pole, for the pencil step of `WilsonPencil` at `λ = q + 1`:
`det_metric_ladder` and `metric_nonneg_iff_ladder` (the sign of the pencil's metric is the cusp), `four_lt_pole`,
`poleSpectrum_tick` (the pole is the equality case of `tick_le`), **`ratio_pow_le_pole`** and
**`gapForm_nonneg_of_ladder`**: a ladder value at least the pole's, `(q + 1)²/q`, gives every excited
`t = (λⱼ/λ_top)ⁿ ≤ 1/q` and the gap form `κ − (1 + κ)t + t² ≥ 0` at `κ = 1/q`, the hypothesis of
`TimeDefectRoute.gap_form_ge`. The turned torus, for `L` the log-partition function of a torus with periods
`x : ι → ℕ`: `PeriodSymmetric`, `HasTransfer`, `timePositive_of_transfer`, **`positivity_of_time`** (the symmetry and
the time direction give `TraceDoublingFour.Positivity L`). The cubic start `CubicStart L n` (box defect of the cube
of side `n` at most `4^{−(d+3)}`): `clock_every_direction`, **`cube_above_pole`** (every direction at the cube of side
`2ᵏn` is above the pole at `q = 16^{2ᵏ}`), **`gap_every_cube`** (ratio at most `exp(−log 16 / n)` there, every `k`).
By the docstring, `four_lt_pole`, `poleSpectrum_tick` and `det_metric_ladder` restate `LadderBridge.four_lt_ladder`,
`TraceLadder.ladder_sq` and `WilsonPencil.det_metric`, and the cubic start is `TraceDoublingFour.delta_iterate` and
`gap_of_delta` with the positivity derived instead of assumed.

**The proof, in words.** `pair_sq_le` proves `e₂(a²) ≤ e₂(a)²` for `aᵢ ≥ 0`: each term `aᵢ²(P₂ − aᵢ²)` is at most
`cᵢ² = (aᵢ(P₁ − aᵢ))²`, the `cᵢ` sum to `P₁² − P₂`, and each is at most half that sum. At `aᵢ = λᵢⁿ` this is
`oddTr_double_le`. `tick_le` uses `Z(2n) = (s(n) − 2) O(n)` (`TraceLadder.Z_two_mul_eq`):
`(s − 2)² O(2n) ≤ (s − 2)² O(n)² = Z(2n)²`. `ratio_pow_mul_le` is by contradiction: if `t w > 1`, the iterated tick
gives `w^{2ᵏ} ≤ s(2ᵏn) − 2`, the excited trace is at most `2/(s − 2)` (`TraceLadder.excited_le`), so `(t w)^{2ᵏ} ≤ 2`
for every `k`, against unbounded powers. `ratio_pow_le_exp` takes `w = e^{2τ}`, `ratio_pow_le_pole` takes `w = q`, and
the gap form is `(t − 1/q)(t − 1) ≥ 0`. `positivity_of_time` swaps a direction with time (`D_comp`) and applies the
time direction there. `clock_of_positivity` is `delta_iterate` at the cube with `D_le_delta`; `cube_above_pole` adds
`2/p ≤ ladderOfDefect p`; `gap_every_cube` applies `Spectrum.ratio_pow_le` to the clock's bound and takes a root.

**Route.** Four doors use one of its theorems, `clock_of_positivity`, through `CubicRoute.defect_own_period_le`:
`jointExistenceWithGap_of_cubicStart`, `jointExistenceWithGap_of_cubicStart_thermal`,
`jointExistenceWithGap_of_cubicStart_byDefect` and `jointExistenceWithGap_of_cubicStart_chessBound`. The chain:
`CubicClock.CubicStart` with `CubicRoute.CubicExtension ⟹ TimeDefectRoute.SliceRatio`
(`CubicRoute.sliceRatio_of_cubicStart`); `CubicRoute.FamilyCubicStart ⟹ TimeDefectRoute.FamilySliceGapInput`
(`CubicRoute.familySliceGapInput_of_cubicStart`); `FamilySliceGapInput` with `TimeDefectRoute.SliceTransferBridge ⟹
JointExistenceWithGap` (`jointExistenceWithGap_of_sliceGap`). Its predicates feed the extension:
`CubicClock.HasTransfer ⟹ CubicClock.TimePositive` (`CubicClock.timePositive_of_transfer`), and
`CubicClock.PeriodSymmetric` with `CubicClock.TimePositive ⟹ TraceDoublingFour.Positivity`
(`CubicClock.positivity_of_time`) and `⟹ CubicRoute.CubicExtension` (`CubicRoute.cubicExtension_of_time`); also
`CubicClock.CubicStart ⟺ CubicRoute.WilsonCubicStart` (`CubicRoute.cubicStart_iff_wilson`). Open on the chain, status
hypothesis: `CubicRoute.FamilyCubicStart`, and by door `SliceTransferBridge`, `ThermalVanishes` or `ThermalByDefect`;
`FamilyChessBound`, the second input of `jointExistenceWithGap_of_cubicStart_chessBound`, is proved.

**Status.** Route status: on a route (1 of its 36 theorems are used by a door's proof); the door is in
`CubicRoute.lean`. Open: `L` is a hypothesis, and the module proves nothing about the Wilson partition functions on
tori with unequal periods; on their kernel it relies only on the time direction over a cubic spatial torus
(`OpeningTraceWilson.timeConcentrates`), and the extension it needs is stated as `CubicRoute.CubicExtension`.
`CubicStart` is not proved at any box of the Wilson family; its threshold is sufficient, not sharp, and on the
`ℤ₂` tori it is not checked at any cube where it could hold. The pole statements place the threshold and do not show
that a box is past it. The one-direction part bounds the gap of one transfer operator and is not uniform in the
volume. The cubic start is an alternative to input (a), not a proof of it. `PLAN.md` row A4ᶜ (corrected 2026-11-18, `AsDivisors`): every builder of their families takes `YM.RG.Supply.AsDivisors S`, which fails for every calendar whose periods have a bounded odd part, so the dyadic doors are vacuous for every family their builders can produce; the start that fits reaches the side through the family's own odd blocks (row A4ᵇ).

### `BlockAndCurve.lean`: The block and the curve: the half-step along the diagonal, and its tick on their kernel

**Kind.** Theorem (main ones: `wilsonOdd_double_le`, `wilson_tick`, `wilson_pole_double`, `sin_sq_two_angle_of_diag`,
`ladderOf_sq_of_diag`); Computation (`diag_norm`, `diag_tr`, by `decide`); Reading (`cos_two_angle_of_diag`,
`ladderOf_sq_of_diag` read as the velocity of the fold rung and the heat of a flip; what joins the quaternions to
their traces is the ladder value, not a map of gauge fields).

Tom: "can't you see the block and the curve its the gap".

**What it proves.** At the norm `q` the pencil `x² − tx + q` has the block pair `q, 1` (trace `q + 1`) and the
curve pairs of trace at most `2√q`; the gap is `(√q − 1)²`, and in the ladder variable the block is `(q + 1)²/q`
and the curve ends at `4`. Part 1, integer quaternions: a quaternion of real part one and norm `D` turns by `θ` with
`cos²θ = 1/D` (`cos_sq_angle_of_tr_two`); for the diagonal half-step of norm `q + 1`, **`sin_sq_two_angle_of_diag`**
(`sin²2θ = 4q/(q + 1)²`, the contraction of one Hecke step), `cos_two_angle_of_diag`
(`cos 2θ = −(q − 1)/(q + 1)`), **`ladderOf_sq_of_diag`** (its square has ladder value `4((q − 1)/(q + 1))²`);
`ladderOf_mul_self` (the tick on quaternions, an equality); `diagThree_magic` (`1 + i + j`: `cos²θ = 1/3`, the magic
angle), `diagFour_angle`, `diagTwo_angle` (`q = 1`: block and curve coincide, no gap). Part 2, their kernel in time,
at every `β ≥ 0` and every spatial side: **`wilsonOdd_double_le`** (`O(2N) ≤ O(N)²`), **`wilson_tick`**
(`(s(N) − 2)² ≤ s(2N)`), `four_lt_wilsonLadder_iff` (past the cusp exactly when the time defect is below `log 2`),
**`wilson_pole_double`** (past the pole of norm `q` at `N`, past the pole of norm `q²` at `2N`).

**The proof, in words.** At trace `2`, `ladderOf x = tr²/N = 4/N`, and `QuaternionLadder.ladderOf_angle`
(`ladderOf x = 4cos²(angle x)`) gives `cos²θ = 1/N`; the double-angle formulas give the rest, and
`ladderOf_mul_self` follows from `tr_mul_self` and `normSq_mul`. `diag_norm` and `diag_tr` are kernel computations
(`decide`). `wilsonOdd_double_le` applies `CubicClock.oddTr_double_le` to each quadrature spectrum of
`slice_spectrum` and passes to the limit (`tendsto_oddTr`). `wilson_tick`: `Z(2N) = Z(N)² − 2O(N)`, so
`s(N) − 2 = Z(2N)/O(N)` and `(s − 2)² ≤ Z(2N)²/O(2N) = s(2N)`. `wilson_pole_double`: `(q + 1)²/q = 2 + q + 1/q`, so
`s(N) − 2 ≥ q + 1/q`, and the tick gives `s(2N) ≥ (q + 1/q)² = (q² + 1)²/q²`.

**Route.** No door's proof uses this module (listed under "Proved, on no route to the terminal"), and its theorems
state no closed statement or predicate of the graph. Its docstring names the open input it leaves unchanged, the
block start `FamilyBlockStart` (`BlockPeriod.lean`): in `dag/ROUTES.md` that statement has status hypothesis and
reaches the terminal by `jointExistenceWithGap_of_blockStart`.

**Status.** Route status: not on a route. Shown: their time direction obeys the tick of the half-step as an
inequality at every coupling and in every volume, so a box past the cusp moves away from it at least as fast as the
half-step's square. Open, and it is the open input unchanged: a box past the cusp far enough to start, in a space
direction as well as in time (`HalfStepClock`, item 3 of its chain; `BlockPeriod`, `FamilyBlockStart`). The tick here
is for the time period only. The half-step is not a step of their theory: what joins the two parts is the ladder
value, not a map of gauge fields.

### `SpaceTick.lean`: The tick for any transfer kernel, and along every axis of their lattice

**Kind.** Theorem (main ones: `odd_double_le`, `dfc_double_le`, `lineL_sq`, `axisOdd_double_le`, `axis_tick`,
`axis_defect_double_le`).

Tom, to "Build the tick in a space direction next?": "Yes, build it".

**What it proves.** Part 1, for a compact metric space with a finite measure and a continuous positive kernel `T`
whose cyclic integrals `Zc μ T N` are positive (their `YM.TimeKernel` setting): **`odd_double_le`**
(`O(2N) ≤ O(N)²`), `odd_nonneg`, `dfc_nonneg`, **`dfc_double_le`** (`D(N) ≤ 1/4` gives `D(2N) ≤ 4D(N)²`, the
threshold included), and `lineL_nonneg`, **`lineL_sq`**: the line `N ↦ log Z(N)` has the two properties of
`TraceDoublingFour.Positivity` in its direction at every `N`. So any construction that writes a torus's partition
function as the cyclic integral of a continuous positive kernel along one direction gets the tick and the positivity
in that direction. Part 2, along any axis `a` of their lattice (period `N` along `a`, side `n` in the other three),
at every `β ≥ 0`: **`axisOdd_double_le`**, **`axis_tick`**, **`axis_defect_double_le`**; `BlockAndCurve.wilson_tick`
is the case `a = YM.timeAxis`.

**The proof, in words.** `odd_double_le`: `SliceGaussLaw.eventually_spectrum` gives finite spectra whose power sums
are the quadrature traces, `CubicClock.oddTr_double_le` holds for each, and `quadZ_tendsto` carries it to the cyclic
integrals. `dfc_nonneg` is `Z(2N) ≤ Z(N)²` (`closed_replicate_double_le`). `dfc_double_le` splits at the threshold:
below it, `SliceDoubling.closed_defect_double_le` applies; at `D(N) = 1/4` exactly, by contradiction, with
`t = e^{−1/4}` one has `Z(2N) = Z(N)² t`, a defect `D(2N) > 1/4` would give `Z(4N) < Z(2N)² t`, and with
`odd_double_le` this makes `Z(N)⁴ (t²(1 − t) − (1 − t)²/2)` negative, while `t ≥ 3/4` makes the bracket
nonnegative. Part 2 instantiates part 1 with `trans n G a` on `Leaf G a n` and the kernel `heat` (`step_positive`,
`heat_cont`, `periodZ_pos`).

**Route.** No door's proof uses this module (listed under "Proved, on no route to the terminal"), and its theorems
state no closed statement or predicate of the graph: `lineL_nonneg` and `lineL_sq` are the two fields of
`TraceDoublingFour.Positivity` in one direction, stated pointwise. Its docstring points to `CubicRoute.CubicExtension`,
which `dag/ROUTES.md` reaches by `CubicClock.PeriodSymmetric` and `CubicClock.TimePositive ⟹
CubicRoute.CubicExtension` (`CubicRoute.cubicExtension_of_time`) and carries on by `CubicRoute.CubicExtension ⟹
TimeDefectRoute.SliceRatio` (`CubicRoute.sliceRatio_of_cubicStart`).

**Status.** Route status: not on a route. Not here: the tori the plan's T6 asks for, with two different space
periods, for instance `(2n, 2n, n, n)`. Of the sixteen boxes with periods in `{n, 2n}`, the six with two doubled
directions are not on their lattice (`YM.Lattice.Site n = Four (ZMod n)`), the box recursion passes through them, and
no assignment of values from the others can stand in. With them and part 1, `CubicRoute.CubicExtension` follows by
`cubicExtension_of_time`. This module does not build them.

### `SpectralTriple.lean`: The transfer step as a spectral triple in the vacuum's frame

**Kind.** Theorem (main ones: `energy_eq`, `gap_iff_poincare`, `poincare_variance`, `sliceEnergy_eq`,
`slice_gap_iff_poincare`); Reading (the dictionary with the spectral triple of Connes, Consani and Moscovici: the
Hilbert space and the operator are not packaged as Lean structures, and the operator conditions are not checked).

Tom: "so this is like the spectral triple from connes"; "Yes, write it".

**What it proves.** Read against Connes, Consani, Moscovici, *Zeta spectral triples* (arXiv:2511.22755) and the
thesis's Brandt-graph triple (`D² = 3·1 − B₂(167)` on the vertices). On a finite space with a symmetric kernel `k`
and `k Ω = λ Ω`: the incidence differential `d`, the jump energy `energy k Ω f = ½ Σ cond · (d f)²` with conductance
`cond = Ω k Ω`; `d_mul` (the commutator of `d` with a function is its jump); **`energy_eq`**
(`energy k Ω f = λ Σ Ω² f² − form k (f Ω)`: in the vacuum's frame the square of the operator is `λ` minus the step);
**`gap_iff_poincare`** (for `Ω > 0`, the form at most `κλ` off `Ω` is the same statement as
`(1 − κ) λ Σ Ω² f² ≤ energy f` for `f` of mean zero in `Ω²`); `poincare_variance`. On their slice: `sliceEnergy`
(`½ ∬ Ω(X) heat(X, Y) Ω(Y)(f(Y) − f(X))²`), **`sliceEnergy_eq`**, **`slice_gap_iff_poincare`** (the gap of the step
with ratio `κ` on continuous functions orthogonal to `Ω` is the Poincaré inequality
`(1 − κ) λ ∫ Ω² f² ≤ sliceEnergy Ω f` on continuous `f` with `∫ Ω² f = 0`).

**The proof, in words.** `energy_eq` expands `(f y − f x)²`: each diagonal term gives `λ Σ Ω² f²` by the eigenvector
equation (one after the symmetry of `k`), and the cross term is the form at `fΩ`. `gap_iff_poincare` substitutes
`v = fΩ` one way and `f = v/Ω` the other, which needs `Ω > 0`. `poincare_variance` applies it to `f` minus its mean
(`energy_add_const`). `sliceEnergy_eq` is the same computation with integrals: Fubini (`integral_prod`,
`integral_prod_symm`), the eigenfunction equation from `transfer_ofReal`, `heatR_symm`, and integrability of
continuous functions on the compact slice; `slice_gap_iff_poincare` follows through it.

**Route.** Four doors use three of its theorems: `energy_eq` in the proofs of `jointExistenceWithGap_of_quadPoincare`
and `jointExistenceWithGap_of_quadPoincare_thermal` (through `TripleRatio.form_le_of_poincare` and
`TripleRatio.eigenvalue_le_of_poincare`), and `slice_gap_iff_poincare` and `sliceEnergy_eq` in those of
`jointExistenceWithGap_of_slicePoincare` and `jointExistenceWithGap_of_slicePoincare_thermal` (through
`TripleJoin.sliceRatio_of_slicePoincare`). The module states no closed statement of its own; the chains are those of
`TripleRatio.lean` and `TripleJoin.lean` below. Open on them, status hypothesis: `TripleRatio.FamilyQuadPoincare` or
`TripleJoin.FamilySlicePoincare`, with `TimeDefectRoute.SliceTransferBridge` or `TimeDefectRoute.ThermalVanishes`.

**Status.** Route status: on a route (3 of its 11 theorems are used by a door's proof). The equivalences are
restatements: the Poincaré form is not weaker than the gap of the step. The Hilbert space and the operator are not
packaged as Lean structures, and the operator conditions of a spectral triple (closure, compact resolvent) are not
checked. That the paper's operator and this one are the same operator is not a statement of this file. The
inequality in a finite volume and the join to `TimeDefectRoute.SliceRatio` are in `TripleRatio.lean` and
`TripleJoin.lean`.

### `TripleRatio.lean`: The Poincaré inequality of the transfer step: proved in finite volume, joined to the ratio

**Kind.** Theorem (main ones: `slice_poincare`, `eigenvalue_le_of_poincare`, `sliceRatio_of_defect_decay`,
`sliceRatio_finite_volume`, `sliceRatio_of_quadPoincare`, `jointExistenceWithGap_of_quadPoincare`); Conjecture
(`FamilyQuadPoincare`, open).

Tom: "prove the inequality in finite volume and join it to the ratio".

**What it proves.** **`slice_poincare`**: for `β ≥ 0`, over every spatial torus, there are a positive continuous
`Ω` and `λ > 0` with `transfer Ω = λΩ` and `e^{−2β·#links} · λ ∫ Ω² f² ≤ sliceEnergy Ω f` for every continuous `f`
with `∫ Ω² f = 0`, with no hypothesis. **`eigenvalue_le_of_poincare`**: for a Hermitian matrix with real symmetric
entries, the Poincaré inequality with ratio `κ` in the frame of a nonnegative eigenvector gives every non-top
eigenvalue at most `κ` times the largest. **`sliceRatio_of_defect_decay`** (`defect N ≤ C κ^{N−1}` gives
`SliceRatio G β n r` for `κ < r ≤ 1`) and **`sliceRatio_finite_volume`** (`SliceRatio` for every
`1 − e^{−2β·#links} < r ≤ 1`, no hypothesis). The join on the quadrature matrices: `QuadPoincare`,
`SliceQuadPoincare`, `defect_le_of_quadPoincare`, **`sliceRatio_of_quadPoincare`**. To the terminal:
`FamilyQuadPoincare` (open), `familySliceGapInput_of_quadPoincare`, **`jointExistenceWithGap_of_quadPoincare`** (with
T7), `jointExistenceWithGap_of_quadPoincare_thermal` (with T7c).

**The proof, in words.** `FiniteVolumeGap.finite_volume_gap` bounds the form by `(1 − e^{−2β·#links}) λ ∫ g²` on
functions orthogonal to the half weight `evenPart`, not to `Ω`. For `g ⟂ Ω`, `slice_poincare` subtracts the multiple
`sΩ` that makes `g − sΩ ⟂ evenPart`; since `∫ gΩ = 0`, the form gains `s²λ∫Ω²` (`formR_sub`) and the norm gains
`s²∫Ω²` (`integral_sq_sub`), so the extra terms only help, and `slice_gap_iff_poincare` converts the result.
`eigenvalue_le_of_poincare`: the finite equivalence (`form_le_of_poincare`, with the kernel vanishing where `Ω`
does), extended to complex vectors by real and imaginary parts (`re_form_le_of_real`), then
`OpeningSize.eigenvalue_le_of_form` bounds the other eigenvalues by `κλ`, and the Rayleigh quotient at `Ω` gives
`λ ≤ λ_top`. `sliceRatio_of_defect_decay` picks `m` with `C κ^m < r^{m+1}/4`; along any family of spectra with the
Wilson traces the doubling defect at `m + 1` is eventually below that, and `Spectrum.ratio_pow_le` gives
`(λᵢ/λ_top)^{m+1} < r^{m+1}`. `sliceRatio_finite_volume` feeds it `OpeningSize.defect_le_ratio_pow`. The doors are
`TimeDefectRoute.jointExistenceWithGap_of_sliceGap` and `sliceTransferBridge_of_thermalVanishes`.

**Route.** Its own doors are `jointExistenceWithGap_of_quadPoincare` and
`jointExistenceWithGap_of_quadPoincare_thermal`; four of its theorems (`eigen_row`, `norm_sq_split`, `re_form_split`,
`sliceRatio_of_defect_decay`) are also used by the two doors of `TripleJoin`. The chain:
`TripleRatio.SliceQuadPoincare ⟹ TimeDefectRoute.SliceRatio` (`TripleRatio.sliceRatio_of_quadPoincare`);
`TripleRatio.FamilyQuadPoincare ⟹ TimeDefectRoute.FamilySliceGapInput`
(`TripleRatio.familySliceGapInput_of_quadPoincare`); `FamilySliceGapInput` with
`TimeDefectRoute.SliceTransferBridge ⟹ JointExistenceWithGap` (`jointExistenceWithGap_of_sliceGap`); for the thermal
door, `TimeDefectRoute.ThermalVanishes ⟹ TimeDefectRoute.SliceTransferBridge`
(`TimeDefectRoute.sliceTransferBridge_of_thermalVanishes`). Open on the chain, status hypothesis:
`FamilyQuadPoincare`, `SliceTransferBridge`, `ThermalVanishes`. `sliceRatio_finite_volume` concludes `SliceRatio`
with no hypothesis, at a finite-volume ratio, and no door's proof uses it.

**Status.** Route status: door(s): `jointExistenceWithGap_of_quadPoincare`,
`jointExistenceWithGap_of_quadPoincare_thermal`. The doors ask `FamilyQuadPoincare` (open) and T7
(`SliceTransferBridge`) or T7c (`ThermalVanishes`, open). On these matrices `QuadPoincare` with ratio `κ` is
equivalent to the ratio itself (one direction written, the other not), so `FamilyQuadPoincare` is `FamilySliceGap`
on the quadrature spectra in other words, not a different input. The finite-volume constants tend to one with the
volume; nothing here is uniform in it, and no comparison with a reference energy form of volume-independent constant
(plan line B) is made.

### `TripleJoin.lean`: The Poincaré inequality on the slice gives the ratio

**Kind.** Theorem (main ones: `quad_err2`, `cubic_le`, `eventually_ratio`, `sliceRatio_of_slicePoincare`,
`sliceRatio_of_finite_volume_poincare`, `jointExistenceWithGap_of_slicePoincare`); Conjecture
(`FamilySlicePoincare`, open).

Tom, on `TripleRatio.lean`: "can you think a little more carefully".

**What it proves.** The passage from the inequality on the slice to the quadrature matrices, which `TripleRatio`
first called out of reach. Quadrature errors on a compact metric space: `eventually_fine` (the mesh tends to zero),
**`quad_err`**, **`quad_err2`** (the error of a quadrature sum in one and two variables is at most the oscillation of
the function under `Quad.map`). The sample of the step: **`cubic_le`** (for `w` orthogonal to the sample of `Ω`,
`form (M w) ≤ κλ Σ (M w)² + (2κλB + 4B²) ε Σ w²`), **`top_ge`** (the largest eigenvalue is at least `λ − ε/ω`).
Eigenvalues: **`eigenvalue_le_of_cubic`**, **`eventually_ratio`** (a gap of the form on the slice with ratio `κ` gives,
for every `r > κ`, every other eigenvalue of the quadrature matrices eventually at most `r` times the largest). Their
kernel: `defect_le_of_sliceGap`, `SlicePoincare`, **`sliceRatio_of_slicePoincare`**,
**`sliceRatio_of_finite_volume_poincare`** (the finite-volume ratio derived from the finite-volume inequality). To the
terminal: `FamilySlicePoincare` (open), **`jointExistenceWithGap_of_slicePoincare`** (with T7),
`jointExistenceWithGap_of_slicePoincare_thermal` (with T7c).

**The proof, in words.** Their quadrature is integration against `Quad.map`, which sends each point to the tag of its
cell. For a real vector `w`, `cubic_le` puts `g(x) = Σ_j H(x, x_j) √m_j w_j`: `g` is continuous, `M w` is its sample,
and `∫ g Ω = λ Σ_j w_j √m_j Ω(x_j)` exactly, so for `w` orthogonal to the sample of `Ω` the gap on the slice applies
to `g`. Its two sides are `⟨w, M³w⟩` and `κλ ⟨w, M²w⟩` up to quadrature errors, which `quad_err2` bounds by `ε` times
bounds of `g`, and those are bounds of `H` times `Σ_j √m_j |w_j| ≤ ‖w‖` (Cauchy–Schwarz; the masses sum to one).
`top_ge` is the Rayleigh quotient at the sample of `Ω`. `eigenvalue_le_of_cubic` finds a nonzero `w` orthogonal to
the sample in the span of two eigenvectors and shows, in the eigenbasis, that an eigenvalue `θ_j > R + η` forces
`θ_j² η ≤ e`. `eventually_ratio` chooses `ε` small against `r − κ`, the bound `B` and `ω = min Ω > 0`, takes the mesh
fine (`modulus`), and chains `θ_j ≤ κλ + λ(r − κ)/4 ≤ r(λ − ε/ω) ≤ r θ_top`. `sliceRatio_of_slicePoincare` takes
`κ' = (κ + r)/2`, converts by `slice_gap_iff_poincare`, bounds the defect (`defect_le_of_sliceGap`, as
`OpeningSize.defect_le_ratio_pow`) and applies `TripleRatio.sliceRatio_of_defect_decay`.

**Route.** Its doors are `jointExistenceWithGap_of_slicePoincare` and
`jointExistenceWithGap_of_slicePoincare_thermal`, whose proofs use 21 of its 23 theorems. The chain:
`TripleJoin.SlicePoincare ⟹ TimeDefectRoute.SliceRatio` (`TripleJoin.sliceRatio_of_slicePoincare`);
`TripleJoin.FamilySlicePoincare ⟹ TimeDefectRoute.FamilySliceGapInput`
(`TripleJoin.familySliceGapInput_of_slicePoincare`); `FamilySliceGapInput` with
`TimeDefectRoute.SliceTransferBridge ⟹ JointExistenceWithGap` (`jointExistenceWithGap_of_sliceGap`); for the thermal
door, `TimeDefectRoute.ThermalVanishes ⟹ TimeDefectRoute.SliceTransferBridge`
(`TimeDefectRoute.sliceTransferBridge_of_thermalVanishes`). Open on the chain, status hypothesis:
`FamilySlicePoincare`, `SliceTransferBridge`, `ThermalVanishes`. The two finite-volume results
(`slicePoincare_finite_volume`, `sliceRatio_of_finite_volume_poincare`) are the theorems no door's proof uses.

**Status.** Route status: door(s): `jointExistenceWithGap_of_slicePoincare`,
`jointExistenceWithGap_of_slicePoincare_thermal`. The doors ask `FamilySlicePoincare` (open) and T7
(`SliceTransferBridge`) or T7c (`ThermalVanishes`, open). The Poincaré inequality on the slice is now an input stated
on the transfer step itself, with no quadrature in it. It is a restatement of the gap of the step:
`FamilySlicePoincare` is of the strength of `TimeDefectRoute.FamilySliceGap`. The constants proved are finite-volume
ones (`1 − e^{−2β·#links}`), and nothing here is uniform in the volume.

### `ConfinedTrace.lean`: The confined trace: letters and words on the thermal door

**Kind.** Theorem (main ones: `own_z`, `dominated_own`, `defect_le_of_confinedAt`, `confinedAt_of_defect`,
`familyConfined_iff`, `jointExistenceWithGap_of_confined`); Identification (`own_z`, `familyConfined_iff`: the
letter statement and the thermal statement, proved to be one); Conjecture (`FamilyConfined`, open).

Tom: "so put it in lean then and see"; "its there trust me".

**What it proves.** Since `ChessBound.lean` the terminal follows from a gap of the time transfer spectra along the
family (`FamilySliceGapInput`) and the vanishing of the time defect at the torus's own period
(`FamilyPeriodDefect`), by `jointExistenceWithGap_of_sliceGap_periodDefect`. `TimeDefectRoute` had half of the join
from the letters; this file adds the other half and the converse. `own S`: one letter of weight `λᵢ/λ_top` for each
state other than the top one; **`own_z`** (its letter function at the period `n` is the excited trace `S.s n`),
**`dominated_own`** (where `s < 1`, the spectrum is dominated by its own letters with one winding). At one lattice,
with `SliceConfinedAt G β n N η`: **`defect_le_of_confinedAt`** (letters to heat: defect at most `2η/(1 − η)²`),
**`confinedAt_of_defect`** (heat to letters: defect below `δ` gives `η = δ e^δ`), `sliceDominated_iff_ratio`. Along
the family: `FamilyConfined`, **`familyConfined_iff`** (`FamilyConfined ↔ FamilySliceGapInput ∧
FamilyPeriodDefect`), **`jointExistenceWithGap_of_confined`**, and `familyConfined_of_blockStart` (from
`FamilyBlockStart` of `BlockPeriod.lean`).

**The proof, in words.** `own_z` rewrites the excited trace as the sum of `(λᵢ/λ_top)ⁿ` over the states other than
the top one (`TimeDefectRoute.sum_erase_mu_pow`); the top letter weighs zero. `dominated_own` is `1 + s ≤ (1 − s)⁻¹`
times `λ_topⁿ`. `defect_le_of_confinedAt` applies `HolonomyTrace.p_le_of_dominated` (`p ≤ 2B`, `B = z/(1 − z)²`) to
each quadrature spectrum of `slice_spectrum` and passes to the limit of the doubling defects (`tendsto_p`);
`confinedAt_of_defect` goes back with `Spectrum.s_le` (`s ≤ p e^p`) and the spectrum's own letters. Along the family,
`familyPeriodDefect_of_confined` takes `η = min(½, ε/16)`, for which `2η/(1 − η)² ≤ 8η ≤ ε/2`, and
`familyConfined_of_gap_periodDefect` takes `δ = min(η, ½)/2`. The door is
`jointExistenceWithGap_of_sliceGap_periodDefect` on the two halves.

**Route.** Its door is `jointExistenceWithGap_of_confined`, whose proof uses six of its theorems. The chain:
`FamilyConfined ⟹ TimeDefectRoute.FamilyDominated` (`familyDominated_of_confined`) `⟹
TimeDefectRoute.FamilySliceGapInput` (`TimeDefectRoute.familySliceGapInput_of_dominated`); `FamilyConfined ⟹
FamilyPeriodDefect` (`familyPeriodDefect_of_confined`, through `defect_le_of_confinedAt`); `FamilyPeriodDefect` with
`FamilySliceGapInput ⟹ JointExistenceWithGap` (`jointExistenceWithGap_of_sliceGap_periodDefect`, whose proof runs
`FamilyPeriodDefect ⟹ FamilyChessDefect ⟹ TimeDefectRoute.ThermalVanishes` by `familyChessDefect_of_periodDefect`
and `thermalVanishes_of_chessDefect`, then `jointExistenceWithGap_of_sliceGap_thermal`). The input left open is
`FamilyConfined`, status hypothesis; the statements between it and the terminal also have status hypothesis and are
supplied by it. Into it: `FamilyBlockStart ⟹ FamilyConfined` (`familyConfined_of_blockStart`), with
`FamilyBlockStart` hypothesis.

**Status.** Route status: door(s): `jointExistenceWithGap_of_confined`. The door asks `FamilyConfined`, which is
open. Settled: the letter statement and the thermal statement are one statement. Not settled, and said plainly
because of the equivalence: `FamilyConfined` is of the same strength as the two inputs it replaces; it is not a
reduction. The letters may depend on the spectrum they dominate, and `own S` takes every excited state as a letter;
content would come from letters fixed in advance (the modes of the theory, with their count), which is `Dominated`
as PLAN I1 means it and is not proved for any transfer operator of the Wilson theory. Not here: their
renormalisation group, whose exact channel (`History.partition_eq`) does not carry the defect across the levels as
these doors state it. `WordLossContraction` is not reduced.

### `OpeningWord.lean`: The open statement read off a dyadic drop of one word

**Kind.** Theorem (main ones: `lower_of_not_contract`, `contract_of_frequently_le_pow`,
`wordLossRate_iff_lossContraction`, `wordDyadicDrop_iff_lossContraction`, `jointExistenceWithGap_of_dyadicDrop`);
Conjecture (`WordDyadicDrop`, `WordLossRate`, open, each equivalent to `WordLossContraction`).

**What it proves.** `WordLossContraction` (the one `sorry`) asks, for every word `W` with `C(t) = S(θW · τ_t W)`
and `D_k = Re C(ks) − Re C((k + 1)s)`, the step inequality `D_{m+1} ≤ κ D_m` at arbitrarily late `m`. On real
sequences: **`lower_of_not_contract`** (for a nonnegative, nonincreasing, log-convex sequence, one failure of the
contraction at ratio `q` gives a geometric lower bound at a ratio `r > q` from that step on) and
**`contract_of_frequently_le_pow`** (an upper bound `K q^m` with any constant at arbitrarily sparse steps is the
contraction at every step). On the public correlations: `Hierarchy.MixedLossRate` (each word with its own `K`),
**`wordLossRate_iff_lossContraction`**; `Hierarchy.MixedDyadicDrop` (each word has `K` with
`Re C(2ᵏt₀) − Re C(2ᵏ⁺¹t₀) ≤ K e^{−Δ 2ᵏ t₀}` for arbitrarily large `k`), `WordDyadicDrop`,
`wordLossContraction_of_dyadicDrop`, **`wordDyadicDrop_iff_lossContraction`**, and the door
**`jointExistenceWithGap_of_dyadicDrop`**.

**The proof, in words.** The engine is log-convexity of the loss, `D_{k+1}² ≤ D_k D_{k+2}` (`wordLoss_sq_le`), with
`contract_of_later` of `LossContraction`: a contraction at a later step gives it at every earlier one. In
`lower_of_not_contract`, if `q D_j < D_{j+1}`, a `κ` strictly between `q` and `D_{j+1}/D_j` fails at every later step
(else `contract_of_later` would bring it back to `j`), so `κⁿ D_j ≤ D_{j+n}` by induction.
`contract_of_frequently_le_pow` is by contradiction: that lower bound outgrows `K qⁿ`. The pair is nonincreasing
(`pairRe_antitone`, from `wordLoss_nonneg`), so the loss at step `2ᵏ` is at most the drop from `2ᵏt₀` to `2ᵏ⁺¹t₀`,
which gives the rate from the drop (`mixedLossRate_of_dyadicDrop`); conversely the contraction gives `D_j ≤ κʲ D_0`
and a geometric window gives the drop at the rate `−log κ / s` (`sub_le_geom_of_contract`). The door is
`jointExistenceWithGap_of_lossContraction` after `wordLossContraction_of_dyadicDrop`.

**Route.** Its door is `jointExistenceWithGap_of_dyadicDrop`, whose proof uses nine of its theorems. The chain:
`Hierarchy.MixedDyadicDrop ⟹ Hierarchy.MixedLossRate` (`mixedLossRate_of_dyadicDrop`) `⟹
Hierarchy.MixedLossContraction` (`mixedLossContraction_of_lossRate`), assembled as `WordDyadicDrop ⟹
WordLossContraction` (`wordLossContraction_of_dyadicDrop`); then `WordLossContraction ⟹ JointExistenceWithGap`
(`jointExistenceWithGap_of_lossContraction`). Status in `dag/ROUTES.md`: `WordDyadicDrop` and `WordLossRate`
hypothesis, `WordLossContraction` open: the sorry. The equivalences `WordDyadicDrop ⟺ WordLossContraction`
(`wordDyadicDrop_iff_lossContraction`) and `WordLossRate ⟺ WordLossContraction` (`wordLossRate_iff_lossContraction`)
are listed among the equivalences between closed statements.

**Status.** Route status: door(s): `jointExistenceWithGap_of_dyadicDrop`. The door asks `WordDyadicDrop`, which is
open and equivalent to `WordLossContraction` (both directions are proved), so the `sorry` of `YMGap/Challenge.lean` is
not reduced in strength. What changes is the form: a single-word, two-time, arbitrary-amplitude asymptotic bound, the
form in which a correlator fit `C(t) − C(2t) ≲ A e^{−mt}` reports a mass. The uniformity of `Δ` in the word is kept
and cannot be dropped. It is not a finite certificate, and not a lattice statement: it is on the limit correlations
of the mixed state.

### `RicciFlow.lean`: The submission's running coupling as a Ricci flow of the gauge group

**Kind.** Theorem (main ones: `ricciForm_eq`, `hatBeta_coarse`, `transfer_ricci`, `extinction_gt`,
`accumulated_tendsto`); Imported (`ricciForm`: Milnor's formula taken as the definition; that it is the Ricci tensor
of the bi-invariant metric is the standard fact and is not in Lean).

Tom: "gravity dilation and the fields are being ricci flowed".

**What it proves.** On the submission's own definitions (`Gauge.trace_adjoint`, `Gauge.slopeConstant`,
`Calendar.hatBeta`, `History.Transfer`). `ricci G = casimir/4` and `ricciForm G x = ¼ Σᵢ ‖[x, bᵢ]‖²` (Milnor's
formula); **`ricciForm_eq`**: for a simple group the Ricci form is `ricci G · ‖x‖²`, so the group is Einstein.
`slope_eq` (`slopeConstant = 11/(6π²) · ricci`) and `flow β₀ ρ t = β₀ − 2ρt` (the metric's size under
`∂_t g = −2 Ric` when `Ric(g₀) = ρ g₀`); **`hatBeta_coarse`**: one block step toward the coarser lattice is the Ricci
flow of the group's metric for the time `11/(12π²) · log(block)`. **`transfer_ricci`**: their `Transfer` in this form,
`|β_{m+1} − β_m − 11/(6π²) · ricci · log(block m)| ≤ drift`; `running_ricci`. `extinction`, `flow_extinction`,
**`extinction_gt`** (for every family their theorem delivers, the linear flow has more than `650000/slopeConstant` to
run below the reference level). `curvature S m = ricci/hatBeta m`, `curvature_anti`, `accumulated`,
**`accumulated_tendsto`** (the curvature summed along the levels, each weighted by the log of its block, is
unbounded as the cutoff is removed).

**The proof, in words.** `ricciForm_eq` combines their `minusKilling_sq` (the sum of `‖[x, bᵢ]‖²` over an orthonormal
basis is minus the Killing form) with `trace_adjoint` (minus the Killing form is `casimir` times the colour inner
product). `hatBeta_coarse` and `hatBeta_eq_flow` are algebra on `hatBeta m = bar + slopeConstant · scale m` with
`scale_succ`; `transfer_ricci` and `running_ricci` are their `Transfer` and `Running` rewritten by `slope_eq`.
`extinction_gt` divides `ReferenceCoupling.final_bar_gt` (`bar > 650000`) by the positive slope. `accumulated`: at
each level `log(β_{m+1}/β_m) ≤ β_{m+1}/β_m − 1 = 11/(6π²) · curvature m · log(block m)`, and the left side
telescopes; `accumulated_tendsto` uses that `hatBeta` tends to infinity because the schedule's `scale` diverges.

**Route.** No door's proof uses this module (listed under "Proved, on no route to the terminal"), and its theorems
state no closed statement or predicate of the graph. It works on their definitions (`Calendar.hatBeta`,
`History.Transfer`, `History.Running`) and on `ReferenceCoupling.final_bar_gt`. Its docstring relates it to the
plan's line B (the stretch below the reference level) and to a Bakry–Émery bound that would give a Poincaré
inequality; neither is stated here.

**Status.** Route status: not on a route. `ricciForm` is Milnor's formula taken as the definition; that it is the
Ricci tensor of the bi-invariant metric is the standard fact and is not in Lean. The coefficient `11` is the one-loop
coefficient of the gauge theory, not a geometric constant of the group. Not here: the coupling of a history is within
the drift of `hatBeta`, not equal to it; their proof follows the flow only above the reference level
(`bar > 6.5·10⁵`), `extinction` is where the linear flow would end if continued below it (the stretch of the plan's
line B), and nothing here continues it. The curvature is one of the two terms of a Bakry–Émery bound; the other, the
Hessian of minus the log of the vacuum's density, is not bounded here, so no Poincaré inequality and no gap follow.

## The start of line A on their tori: the flux, the vortex and the sheet (2026-11-18)

`TorusLeaf.lean` and `TorusLattice.lean` build the tori with four different periods: the transfer kernel on a
cross-section with any three periods, and the identity that the partition function of the torus is the cyclic
integral of that kernel along every axis. On those tori (through `TorusExtension.torusL`), `BoxWinding.lean`,
`TorusWinding.lean`, `FactorChange.lean` and `TorusFactor.lean` run the box recursion for any factor `b` and along
their changing blocks, and `StartExact.lean` uses it to show that four open forms of the start of line A
(`BoxDoor.FamilyOwnStart`, its form on the family's own torus, and the split by the centre for one or for every centre
datum) are one statement; `PeriodRate.lean` is a second door, from the own-period defect with a rate.
`LatticeBridge.lean`, `ReflectionSchwarz.lean` and `WilsonDoubling.lean` join the public lattice to theirs, prove the
Schwarz inequality of reflection positivity and the Tomboulis–Yaffe doubling, and reduce the Tomboulis–Yaffe
inequality to its case at the filled plane. `VortexSquare.lean`, `TorusTwist.lean`, `VortexLetter.lean` and
`VortexBlock.lean` carry the 't Hooft twist to the tori with four periods and grow the vortex deficit along their
blocks, which reduces `VortexDecay.VortexArea` to one input along the twist's sheet; `SheetKernel.lean`,
`SheetPurity.lean`, `SheetArea.lean` and `SheetColour.lean` restate that input on the twisted kernel along the sheet,
and none of their forms is proved for the Wilson kernels.

### `TorusLeaf.lean`: The transfer kernel on a cross-section with three different periods

**Kind.** Theorem (main ones: `gstep_positive`, `gZ_bounds`, `gL_nonneg`, `gL_sq`); Identification (`gtrans_const`,
`gheat_const`, `gZ_const`: at equal periods the measure, the kernel and its cyclic integrals are theirs).

**What it proves.** Their transfer kernel along an axis `a` lives on a leaf whose cross-section has one period `n`;
none of the four files it comes from (`YM/Slice/Levels.lean`, `Hamilton.lean`, `Mirror.lean`, `Positive.lean`) uses
that the three periods are equal. Here the cross-section has its own periods `y : Flat a → Side`
(`GRow a y = ∀ i, ZMod (y i)`), and their text is repeated with `Row a n` replaced by `GRow a y`. The kernel
`gheat a β X Y = ∫ gweight a β X Y u du` is continuous (`gheat_cont`) and, for `β ≥ 0`, positive
(**`gstep_positive`**), real and between `e^{−β E}` and `1` (`gheat_eq_heatR`, `gexp_le_heatR`, `gheatR_le_one`). Its
cyclic integrals `gZ G a y β N` are the partition functions with period `N` along `a` over `y` (`gZ_bounds`,
`gZ_pos`), and the line `gL` has a nonnegative doubling defect (`gL_nonneg`) that squares from `1/4` down (`gL_sq`). At
equal periods everything is theirs: `gtrans_const`, `gheat_const`, `gZ_const`.

**The proof, in words.** The weight of one step is the even part of each leaf times the exponential of the
transition (`gweight`), and reversing the threads takes its adjoint (`gweight_reflect`). Positivity goes in two steps.
At the identity thread the weight is a positive kernel (`gpositive_weight`): the transition is a constant minus
`Σ_p Re tr(X_p Y_p^*)/d`, so the weight is a constant, times the Gram kernel of the even parts, times the exponential
of a sum of Gram kernels. A gauge transformation of the leaves by the threads (`grepaint`) leaves the potential
unchanged (`gcost_same`) and moves the thread into the leaf (`gweight_second`, `gtogether`), so the kernel is the
average of the identity-thread weight over two independent gauge transformations (`gaveraged`), and an average of a
positive kernel over a compact group of transformations is positive (`NNKernel.accumulate`). The bounds come from
each price lying in `[0, 2]` (`gpotential_mem`, `gtransition_mem`), and `gZ_bounds` is `closed_replicate_bounds`. The
two properties of the line are `SpaceTick.lineL_nonneg` and `SpaceTick.lineL_sq` applied to this kernel. The
agreement at equal periods is `rfl`.

**Route.** Eleven doors use its theorems (`dag/graph.jsonl`): `jointExistenceWithGap_of_ownStart`,
`jointExistenceWithGap_of_boxStart`, `jointExistenceWithGap_of_ownTorusStart`,
`SplitDoor.jointExistenceWithGap_of_split`, `VortexDecay.jointExistenceWithGap_of_halves`,
`DirectionalStart.jointExistenceWithGap_of_directional`, `DirectionalStart.jointExistenceWithGap_of_directionalMixing`,
`MixingExponent.jointExistenceWithGap_of_mixingByGroup`, `StiffnessDoor.jointExistenceWithGap_of_pinnedMixing`,
`StiffnessIteration.jointExistenceWithGap_of_iterationByGroup` and
`ReferenceStiffness.jointExistenceWithGap_of_referenceIteration`. The kernel enters through
`TorusWinding.torus_windPositivity` (which proves the predicate `BoxWinding.WindPositivity` for their extension),
`TorusFactor.torus_subadd` (`FactorChange.Subadd`), and the proofs of `familyPeriodRate_of_ownStart` (`FamilyOwnStart ⟹
FamilyPeriodRate`), `familyPeriodRate_of_boxStart` (`FamilyBoxStart ⟹ FamilyPeriodRate`) and
`DirectionalStart.ownStart_of_directional` (`DirectionalStart.FamilyDirectionalStart ⟹ FamilyOwnStart`). From
`FamilyPeriodRate` the chain is `FamilyPeriodRate ⟹ TimeDefectRoute.FamilySliceGapInput`
(`familySliceGapInput_of_periodRate`) and `FamilyPeriodRate ⟹ FamilyPeriodDefect` (`familyPeriodDefect_of_periodRate`),
the two together ⟹ `JointExistenceWithGap` (`jointExistenceWithGap_of_sliceGap_periodDefect`); the other doors first
reach `FamilyOwnStart`, for instance by `ownStart_of_ownTorusStart` (`FamilyOwnTorusStart ⟹ FamilyOwnStart`) and
`SplitDoor.ownStart_of_split` (`SplitDoor.FamilySplitStart ⟹ FamilyOwnStart`). Every closed statement on the chain
(`FamilyOwnStart`, `FamilyBoxStart`, `FamilyPeriodRate`, `FamilyPeriodDefect`, `TimeDefectRoute.FamilySliceGapInput`,
and each one the other doors assume) has status hypothesis in `dag/ROUTES.md`, where the terminal is proved only from
the sorry. `gL_nonneg`, `gL_sq`, `gtrans_const`, `gheat_const` and `gweight_pos` are on no door's proof.

**Status.** Route status: on a route (34 of its 39 theorems are used by a door's proof). The module leaves the lattice
whose partition function the cyclic integrals are, and the joining of the lines of different axes, to the next
module, `TorusLattice.lean`.

### `TorusLattice.lean`: The lattice with four periods, and its cyclic identity along each axis

**Kind.** Theorem (main ones: `closed_eq_integral_circle`, `xcalendar`, `xtotal`, `xtotalWeight`); Identification
(`boxZ_eq_gZ`: the partition function of the torus is the cyclic integral of the kernel along every axis).

**What it proves.** The torus with periods `x : Axis → Side`: its sites `XSite x`, its gauge fields `XConfig`, the
plaquette holonomy `xface`, the Wilson energy `xenergy`, the Haar product `xprior`, and its partition function
**`boxZ G x β`**. **`boxZ_eq_gZ`**: for every axis `a`, `boxZ G x β = gZ G a (rest a x) β (x a)`, the cyclic integral
of the kernel of `TorusLeaf.lean` along `a` with the period `x a` over the cross-section transverse to `a`. So the four
cyclic integrals, one for each axis, are one number. Their lattice is the case of equal periods; the comparison with
their `YM.Wilson.partition` goes through the kernel, in `TorusExtension.lean`.

**The proof, in words.** First, measure theory with no lattice in it. For compact spaces of leaves and threads and a
continuous weight `w X Y u`, the integral over a circle of layers of the product of consecutive weights is the cyclic
integral of `K X Y = ∫ w X Y u du`: the layers split as leaves times threads (a measure-preserving equivalence),
Fubini separates the two, and the thread integral factorises over the layers (`integral_cycle_threads`); the cyclic
integral of `m + 1` copies is written on `Fin (m + 1)` with its successor (`closed_replicate_eq`); together they give
**`closed_eq_integral_circle`**. Second, the layering along `a`. `xslice` is an isomorphism of groups from the gauge
fields to the circle `ZMod (x a)` of layers (leaf and threads), so it preserves the Haar products (`xleaves_volume`,
`xchain_volume`). `xcalendar` proves that every plaquette of the torus is a plaquette of exactly one layer
(`xspatialFace`) or joins two consecutive layers (`xtimely`), once; with `xraw_cost` and `xrecurring` this gives
**`xtotal`** (the energy is the sum over the layers of the potential and the transition) and **`xtotalWeight`** (the
Wilson weight is the product of the layer weights). `boxZ_eq_gZ` is then a change of variables by `xchain`, the
product formula, and `closed_eq_integral_circle`.

**Route.** The same eleven doors as for `TorusLeaf.lean` use its theorems, through the same entries:
`TorusWinding.torus_windPositivity`, `TorusFactor.torus_subadd`, and the proofs of `familyPeriodRate_of_ownStart`
(`FamilyOwnStart ⟹ FamilyPeriodRate`), `familyPeriodRate_of_boxStart` (`FamilyBoxStart ⟹ FamilyPeriodRate`) and
`DirectionalStart.ownStart_of_directional` (`DirectionalStart.FamilyDirectionalStart ⟹ FamilyOwnStart`). From
`FamilyPeriodRate` the chain to `JointExistenceWithGap` is `familySliceGapInput_of_periodRate`,
`familyPeriodDefect_of_periodRate` and `jointExistenceWithGap_of_sliceGap_periodDefect`. The open hypotheses on it are
the closed statements the doors assume, all with status hypothesis; only `xleaves_volume` is on no door's proof.

**Status.** Route status: on a route (34 of its 35 theorems are used by a door's proof). Not here: the symmetry of
`boxZ` under permutations of the periods; the docstring notes it is not needed for the positivity in every direction,
which comes from the identity along each axis (`TorusExtension.torus_positivity`).

### `BoxWinding.lean`: The box recursion for a factor `b` in every direction

**Kind.** Theorem (main ones: `box_wind`, `nd_wind`, `nd_wind_iterate`, `exchange`, `wb_pow`, `wind_pow`,
`dfc_le_wind`).

**What it proves.** `TraceDoublingFour.lean` is the recursion for doubling every period; their lattices have sides
four times odd numbers and grow by odd blocks, so doubling does not follow them. This module is the recursion for any
factor `b ≥ 2`, with `L x` the logarithm of the partition function of the torus with periods `x`, and the defects taken
per copy: `u b L i x` (one direction wound), `Nb b L S x` (the directions of `S` wound), `nd b L x` (every direction).
The input is a hypothesis, `WindPositivity b L`: every winding defect `W` is nonnegative, and per copy it gains the
power `b` when its own direction is wound once more, `u ≤ 1/4 ⟹ u ≤ (4u)^b`. From it: **`box_wind`**: with
`κ = kap b |S| = 4 · 3^{|S|−1} · b^{2(|S|−1)}`, `κ · Nb S x ≤ 1` gives `Nb S (mulS S x) ≤ 2 (κ · Nb S x)^b`. The threshold
is `theta d b = 1/(K_d κ)`, `K_d = 16 · 12^{d−1}` (`Kd`); in four directions `theta 4 b = 1/(2985984 b⁶)`. The
docstring records that a first version had the threshold `1/(64 b^{b d})`. **`nd_wind_sharp`**, **`nd_wind`**,
`nd_wind_mono`, **`nd_wind_iterate`**: `nd x ≤ θ ρ` with `0 ≤ ρ ≤ 1` gives `nd (b x) ≤ 2 (ρ/K_d)^b ≤ θ ρ^b`, and
`nd (bᵏ x) ≤ θ ρ^{bᵏ}`. `u_le_nd`, `W_le_delta`: a one-direction defect at a box is at most its box defect.
**`exchange`**: for two factors, `b^d Δc x + Δb (c x) = c^d Δb x + Δc (b x)`. For a finite spectrum, with
`wb S b n = b log Z(n) − log Z(bn)`: `wb_nonneg`, **`log_s_le_wb`** (`(b − 1) log(1 + s(n)) ≤ wb(n)`, `s` the excited
trace), `wb_mul_le`, **`wb_pow`**. For any positive transfer kernel, with `wind μ T b N`: `wind_nonneg`,
**`wind_pow`**, **`dfc_le_wind`** (the doubling defect is at most `2(e^{wind/(b−1)} − 1)`), and the line of a kernel at
every period (`lineL_wind_nonneg`, `lineL_wind_pow`).

**The proof, in words.** The defects telescope: winding one more direction adds a one-direction defect
(`Bb_insert_last`, `Bb_insert_first`, and per copy `Nb_insert_first`, `Nb_insert_last`), and positivity makes every box
defect nonnegative (`Bb_nonneg`). A one-direction defect with the other directions of `S` wound is at most
`b^{|S|−1}` times the box defect, because its cross-section is that much larger (`u_le_Nb`). `Nb_step`: winding one
direction of a box multiplies its box defect by at most `3b`, since the box defect of the other directions grows by at
most `b` (`Nb_erase_le`) and the new one-direction term gains the power `b` from the hypothesis and is at most four
times the box defect; iterated over a subset, `Nb_grow` gives the factor `(3b)^{|T|}`. `box_wind` is an induction over
the subsets `R ⊆ S`: the box defect of the wound box is the sum, over the directions in any order, of one-direction
defects in which that direction has been wound once, each applied where the other directions have been wound at most
twice; there the one-direction law gives `(κ N)^b`, and the remainder of the sum, divided by `b ≥ 2`, is at most
another `(κ N)^b`. `four_kap_le` (`4κ(b, d) ≤ K_d^{b−1}`, by `three_sq_le`) turns `2(ρ/K_d)^b` into `θ ρ^b`, which
gives `nd_wind`; `nd_wind_iterate` is induction on `k`. `exchange` is algebra: both sides are `(bc)^d L x − L(bc x)`.
For a spectrum, `Z(bn) ≤ λ_top^{(b−1)n} Z(n)` gives `log_s_le_wb`; `wb_mul_le` uses `s(bn) ≤ s(n)^b`; and
`s ≤ 2 log(1 + s) ≤ 4 wb/b` (with `e^{3/5} ≤ 2`, `exp_three_fifths_le_two`) gives `wb_pow` with no `b` in the constant.
For a kernel, the cyclic integrals are limits of the traces of quadrature matrices with finite spectra
(`eventually_spectrum`, `quadZ_tendsto`), and each inequality passes to the limit; `dfc_le_wind` adds
`BlockRoute.p_le_two_s`.

**Route.** The same eleven doors as for `TorusLeaf.lean` use its theorems. They enter through
`TorusWinding.torus_windPositivity` (the predicate `BoxWinding.WindPositivity` for their extension),
`TorusFactor.reserveBudget_of_log_le` (the predicate `TorusFactor.ReserveBudget`), and the proofs of
`familyPeriodRate_of_ownStart` (`FamilyOwnStart ⟹ FamilyPeriodRate`) and `familyPeriodRate_of_boxStart` (`FamilyBoxStart
⟹ FamilyPeriodRate`); from `FamilyPeriodRate` the chain is that of `TorusLeaf.lean`
(`familySliceGapInput_of_periodRate`, `familyPeriodDefect_of_periodRate`,
`jointExistenceWithGap_of_sliceGap_periodDefect`). The open hypotheses on it are `FamilyOwnStart`, `FamilyBoxStart` and
the closed statements the other doors assume, all with status hypothesis. `nd_wind_iterate`, `W_le_delta` and
`dfc_le_wind` are on no door's proof.

**Status.** Route status: on a route (53 of its 61 theorems are used by a door's proof). The docstring's "Why a power
of `b` remains": the one-direction law loses the multiplicity of the excited states to the power `b − 1`, which grows
with the cross-section, and that is the power `b^{2(|S|−1)}` in `κ`; this proof does not remove it, and it is not
shown that no argument from positivity and this law can. The change of factor, the recursion along changing blocks and
the door are in other modules.

### `TorusWinding.lean`: The clock on their lattice for any factor `b`

**Kind.** Theorem (main ones: `torus_windPositivity`, `wilson_wind_clock`, `wilson_wind_ratio`); Identification
(`torusL_cube`, `nd_cube`: on a cube the extension is the logarithm of their `YM.Wilson.partition`); Conjecture
(`WilsonWindStart`, open: not proved at any coupling of their family).

**What it proves.** It joins `BoxWinding.lean` to the extension `TorusExtension.torusL` of their partition functions.
`gL_wind_nonneg`, `gL_wind_pow`: on every cross-section and along every axis, the defect of winding the period by `b`
is nonnegative and per copy gains the power `b` from `1/4` down. **`torus_windPositivity`**:
`BoxWinding.WindPositivity b (torusL G β)` for `β ≥ 0` and `b ≥ 2`. `torusL_cube`: on a cube the extension is the
logarithm of their `YM.Wilson.partition`; `nd_cube`: the box defect per copy at a cube is `log Z(n) − log Z(b n)/b⁴`.
`WilsonWindStart G β b n n'` is the inequality `log Z(n) − log Z(n')/b⁴ ≤ θ(b)/16`, and `windStart_iff` shows it is the
start of the recursion at the cube. **`wilson_wind_clock`**: from the start at the side `n₀`, at the side `n = bᵏ n₀`
the defect per copy of winding their time period by `b`, at the torus's own period, is at most `θ(b) (1/16)^{bᵏ}`.
**`wilson_wind_ratio`**: and every eigenvalue of the time transfer spectrum over the cube of side `bᵏ n₀`, other than
the top one, is at most `exp(−log 16 / n₀)` times it, for every factor, odd ones included.

**The proof, in words.** `gL_wind_nonneg` and `gL_wind_pow` are `BoxWinding.lineL_wind_nonneg` and `lineL_wind_pow`
on the positive continuous kernel of `TorusLeaf.lean` (`gstep_positive`, `gheat_possible`, `gZ_pos`). For
`torus_windPositivity`, `TorusExtension.torusL_line` writes the extension along any direction as the line of a
cross-section that does not change along the line, so each winding defect is one of these; when some period is zero the
extension is `0` and both properties are trivial (`not_pos_update_mul`). `torusL_cube` is `torus_agrees` at a cube.
`wilson_wind_clock` applies `nd_wind_iterate` with `ρ = 1/16` to the start (rewritten by `windStart_iff`), then
`u_le_nd` in the direction `0` and `torus_agrees` to read the one-direction defect as their time partition functions.
`wilson_wind_ratio` adds `BoxWinding.dfc_le_wind` for their time kernel and `e^t − 1 ≤ 2t` for `t ≤ 1/2`, so that four
times the doubling defect is at most `ε = (1/16)^{bᵏ}`, and then `CubicRoute.sliceRatio_of_defect`.

**Route.** The same eleven doors as for `TorusLeaf.lean` use it. `torus_windPositivity` proves the predicate
`BoxWinding.WindPositivity` for `torusL`, and `nd_cube` is in the proof of `familyPeriodRate_of_ownStart`
(`FamilyOwnStart ⟹ FamilyPeriodRate`) and, through `TorusFactor.wilson_block_defect`, of `familyPeriodRate_of_boxStart`
(`FamilyBoxStart ⟹ FamilyPeriodRate`). From `FamilyPeriodRate` the chain is that of `TorusLeaf.lean`, and its open
hypotheses are the closed statements the doors assume (status hypothesis). The clock itself, `wilson_wind_clock`,
`wilson_wind_ratio` and `windStart_iff`, is on no door's proof; `TorusWinding.WilsonWindStart ⟹
TimeDefectRoute.SliceRatio` (`wilson_wind_ratio`) is an arrow between predicates.

**Status.** Route status: on a route (6 of its 9 theorems are used by a door's proof). Open: the start is not proved at
any coupling of their family. One factor is not their schedule: their blocks change with the level; the change of
factor and the recursion along changing blocks are in `FactorChange.lean` and `TorusFactor.lean`.

### `FactorChange.lean`: The change of factor

**Kind.** Theorem (main ones: `tile`, `dens_le`, `dens_pow_le`, `change_of_factor`, `nd_change_of_factor`).

**What it proves.** The recursion has to pass from one factor to the next at a box. Two more properties than the
positivity, both true of a trace `Z(N) = Σ λᵢᴺ` with `0 ≤ λᵢ` and `Z ≤ 1`, are taken as a hypothesis, `Subadd L`:
`L ≤ 0`, and `L` subadditive in the period of each direction; and a bound below, `L x ≥ −c · vol x`. From them:
`tile_one`, **`tile`**: a box `x` is tiled by copies of a box `y`, `L x ≤ (∏ᵢ ⌊xᵢ/yᵢ⌋) · L y`, the remainders costing
nothing because `L ≤ 0`. **`dens_le`**: the density `L/vol` at `x` is at most the density at `y` plus `c Σᵢ yᵢ/xᵢ`, so
along any sequence of boxes whose periods all grow the density tends to its infimum, independent of the sequence;
`dens_pow_le` along the powers of a factor. **`change_of_factor`**: for `b ≥ 2` with `WindPositivity b L`, a positive
box `y` with `nd b L y ≤ θ(b)` and every factor `c ≥ 1`, `Δc y ≤ 2 (c/b)^d Δb y`; per copy
(**`nd_change_of_factor`**), `nd c L y ≤ 2 nd b L y`. The box defect of any factor is controlled by that of one.

**The proof, in words.** `tile_one` writes a period as `q m + r`, uses subadditivity `q` times (`sub_mul`) and drops
the remainder by `L ≤ 0`; `tile_set` repeats this over the directions. `dens_le` divides `tile` by the volume, with
`1 − ∏ rᵢ ≤ Σ (1 − rᵢ)` (`one_sub_prod_le`) for the fraction of `x` the copies of `y` cover. `change_of_factor` has four
steps. (a) Along the powers of `b` the box defects `a_k = Δb(bᵏ y)` decrease and stay below the threshold
(`BoxWinding.nd_wind_mono`, by induction). (b) The identity `BoxWinding.exchange`, with `Δb(c z) ≥ 0`, gives
`Δc z ≤ (c^d/b^d) Δb z + Δc(b z)/b^d`; iterated `K` times it bounds `Δc y` by `(c/b)^d Σ_{k<K} a_k / b^{dk}` plus
`Δc(b^K y)/b^{dK}`. (c) The sum is at most `2 a_0`, because `a_k ≤ a_0` and `b^d ≥ 2`. (d) The remainder tends to zero:
it is `c^d vol y` times the difference of the densities at `b^K y` and at `c b^K y`; the first comes as close as wished
to the infimum of the densities (`dens_pow_le`, with a box chosen near the infimum) and the second is at least the
infimum.
Letting `ε → 0` gives the bound. `nd_change_of_factor` divides by `c^d`.

**Route.** The same eleven doors as for `TorusLeaf.lean` use all nineteen of its theorems, through
`TorusFactor.torus_change_of_factor` and `TorusFactor.block_chain` in the proofs of `familyPeriodRate_of_ownStart`
(`FamilyOwnStart ⟹ FamilyPeriodRate`) and `familyPeriodRate_of_boxStart` (`FamilyBoxStart ⟹ FamilyPeriodRate`). From
`FamilyPeriodRate` the chain is that of `TorusLeaf.lean`, to `JointExistenceWithGap` by
`jointExistenceWithGap_of_sliceGap_periodDefect`. Its own hypotheses `FactorChange.Subadd` and `FactorChange.Pos` are
predicates, `Subadd` proved for the extension by `TorusFactor.torus_subadd`; the open hypotheses on the chain are the
closed statements the doors assume (status hypothesis).

**Status.** Route status: on a route (19 of its 19 theorems are used by a door's proof). By itself it bounds nothing on
their lattice: the properties `Subadd`, the bound below and `WindPositivity` are hypotheses here, proved for their
extension in `TorusFactor.lean` and `TorusWinding.lean`, where the recursion along changing blocks also is.

### `TorusFactor.lean`: The change of factor on their lattice, and the recursion along changing blocks

**Kind.** Theorem (main ones: `torus_subadd`, `torus_lower`, `torus_change_of_factor`, `block_chain`,
`reserveBudget_of_log_le`, `torus_block_defect`, `wilson_block_ratio`); Computation (`card_axPair`, the six planes, by
`decide`).

**What it proves.** **1.** A trace is submultiplicative: for a spectrum (`Z_add_le`), for any transfer kernel
(`Zc_add_le`), for the line of a cross-section (`gL_add_le`, with `gL_nonpos`). **2.** **`torus_subadd`**: `torusL G β`
is nonpositive and subadditive in each period; **`torus_lower`**: `torusL G β x ≥ −12 β · vol x`;
**`torus_change_of_factor`**: for `β ≥ 0`, `b ≥ 2`, `c ≥ 1` and a positive box below the threshold of `b`,
`nd c y ≤ 2 nd b y`. **3.** The recursion along changing blocks, in any number of directions. `Budget d b`: each block
is at least two and `4 κ(b_{j+1}) ≤ K_d^{b_j − 1}` (in four directions `432 b_{j+1}⁶ ≤ 27648^{b_j − 1}`; a constant
block keeps it, `budget_const`). `ReserveBudget d b τ`: the same with a reserve `τ_j ≥ 0` out of which a large block is
paid, `4 κ(b_{j+1}) ≤ K_d^{b_j − 1} exp(W_{j+1}(τ_j − τ_{j+1}))`, `W_{j+1} = b₀ ⋯ b_j` (`reserve_of_budget`: `Budget` is
`τ = 0`). **`block_chain`**: from `nd_{b₀} x₀ ≤ θ(b₀) ρ e^{−τ₀}` with `0 ≤ ρ ≤ 1`, at the box `x_k = (b₀ ⋯ b_{k−1}) x₀`,
`nd_{b_k} x_k ≤ θ(b_k) ρ^{W_k} e^{−W_k τ_k}`. **`reserveBudget_of_log_le`**: if every block is at most a constant times the
product of the earlier ones, `log b_{j+1} ≤ log(b₀ ⋯ b_j) + B₀`, the blocks keep the budget with the reserve
`τ_k = (A + e (B₀ + 2 + log W_k))/W_k` (`reserve`, `reserve_step`). **4.** On their lattice:
**`torus_block_defect`** (with a reserve), **`wilson_block_defect`** and **`wilson_block_ratio`**: if
`log Z(n₀) − log Z(b₀ n₀)/b₀⁴ ≤ θ(b₀) ρ` at one coupling and the blocks keep the budget, then at the side
`n = n₀ b₀ ⋯ b_{k−1}` the time defect at the torus's own period is at most `ρ^{b₀ ⋯ b_{k−1}}/16`, and the time transfer
spectrum over the cube of side `n` has ratio `ρ^{1/n₀}`.

**The proof, in words.** `Z(N + M) ≤ Z(N) Z(M)` holds for each finite spectrum term by term and passes to the cyclic
integrals through the quadrature limit (`eventually_spectrum`, `quadZ_tendsto`); its logarithm is the
subadditivity of the line, and `gL ≤ 0` is `gZ ≤ 1`. `torus_subadd` reads each direction of the extension as a line by
`torusL_line_of_others`. `torus_lower` bounds every plaquette's price by `2`, with six planes at each site
(`card_axPair`, a `decide`), so `boxZ ≥ e^{−12 β vol}` (`boxZ_ge`). `torus_change_of_factor` is
`FactorChange.nd_change_of_factor` with these and `TorusWinding.torus_windPositivity`. `block_chain` is an induction:
one winding by the present block (`BoxWinding.nd_wind_sharp`, and `nd_wind_mono` to stay below the threshold), one
change of factor to the next (`FactorChange.nd_change_of_factor`), and the reserve budget to bring
`2 · 2 (ρ^{W_k} e^{−W_k τ_k}/K_d)^{b_k}` under `θ(b_{k+1}) ρ^{W_{k+1}} e^{−W_{k+1} τ_{k+1}}`; the rate `ρ` is kept and the
reserve is paid once, in the start. `reserve_step` computes `W_{j+1}(τ_j − τ_{j+1})` and bounds it below by
`A + e(log W_{j+1} + B₀)` with `log b ≤ b − 1`; exponentiating against `log(4κ(b_{j+1})) = A + e log b_{j+1}` gives
`reserveBudget_of_log_le`. `torus_block_defect` runs `block_chain` on `torusL`, drops the reserve left over, changes the
factor to `2`, and uses `W_two_cube` (the time defect at the cube is the winding defect `W 2` in the direction `0`)
with `u_le_nd`: the time defect is at most `4 nd_{b_k} ≤ 4θ ρ^{W_k} ≤ ρ^{W_k}/16`. `wilson_block_defect` is the case
`τ = 0` with the start read in their partition functions by `nd_cube`; `wilson_block_ratio` adds
`CubicRoute.sliceRatio_of_defect` with `ε = ρ^{W_k}`.

**Route.** The same eleven doors as for `TorusLeaf.lean` use it. `torus_block_defect` and `torus_change_of_factor` are
in the proof of `familyPeriodRate_of_ownStart` (`FamilyOwnStart ⟹ FamilyPeriodRate`), `wilson_block_defect` in that of
`familyPeriodRate_of_boxStart` (`FamilyBoxStart ⟹ FamilyPeriodRate`), `reserveBudget_of_log_le` proves the predicate
`TorusFactor.ReserveBudget` that `family_reserveBudget` supplies, and `torus_subadd` proves `FactorChange.Subadd`. From
`FamilyPeriodRate` the chain is that of `TorusLeaf.lean`; the open hypotheses are the closed statements the doors assume
(status hypothesis). `wilson_block_ratio` (`TorusFactor.Budget ⟹ TimeDefectRoute.SliceRatio`), `budget_const` and
`reserve_zero` are on no door's proof.

**Status.** Route status: on a route (21 of its 25 theorems are used by a door's proof). Open: the start inequality at
a coupling of their family. The door along the family is in the next module of the chain.

### `StartExact.lean`: The start is one statement: with their blocks, on the family's own torus, and split by the centre

**Kind.** Theorem (main ones: `own_doubling_le`, `ownTorusStart_of_ownStart`, `splitStartEvery_of_ownTorusStart`,
`ownStart_iff_splitStart`, `ownStart_iff_splitStartEvery`, `jointExistenceWithGap_of_ownTorusStart`); Conjecture
(`FamilyOwnTorusStart`, `FamilySplitStartEvery`, open, each equivalent to `FamilyOwnStart`).

**What it proves.** Four statements of line A written in different sessions (`BoxDoor.FamilyOwnStart`,
`SplitDoor.FamilySplitStart`, the vortex start forced by `familyVortexStart_of_ownStart` in `FluxCost.lean`, and the halves from
the area law in `VortexDecay` and `WilsonAreaLaw`) are stitched together (Tom: "we should have all this stuff you are
not closing and stiching adn seeing what we have"). **`own_doubling_le`**: the box recursion
along their blocks followed by the change of factor back to the doubling bounds the doubling defect of the family's own
torus, not only its time defect: at the side `n = n₀ b₀ ⋯ b_{k−1}`, `log Z(n) − log Z(2n)/16 ≤ ρ^{b₀ ⋯ b_{k−1}}/32`.
`FamilyOwnTorusStart` is the start with `k = 0`, on the family's own torus; **`ownStart_iff_ownTorusStart`**.
`FamilySplitStartEvery` is the split start for every centre datum in the time axis; **`splitStartEvery_of_ownTorusStart`**,
`splitStart_of_every` (the datum `z = 1`), **`ownStart_iff_splitStart`**, **`ownStart_iff_splitStartEvery`**: the four forms
are equivalent. **`jointExistenceWithGap_of_ownTorusStart`**: the door from the own-torus start. Also `delta_cube` (the
box defect of the extension at a cube is sixteen times the doubling defect), `doublingDefect_nonneg`, and
`doublingDefect_double_le` (`D(2n) ≤ 16384 D(n)²` below `1/262144`).

**The proof, in words.** `own_doubling_le` follows `TorusFactor.torus_block_defect`: `TorusFactor.block_chain` on
`torusL` with the reserve budget, the reserve left over dropped, and `TorusFactor.torus_change_of_factor` to the factor
`2` at the final cube, where `TorusWinding.nd_cube` reads `nd 2` as `log Z(n) − log Z(2n)/16 ≤ 2θρ^{W_k} ≤ ρ^{W_k}/32`.
`ownStart_of_ownTorusStart` takes `k = 0`. `ownTorusStart_of_ownStart` takes the reserve budget of their own blocks
(`BoxDoor.family_reserveBudget`), applies `FamilyOwnStart` with the constant `θ(b₀) e^{−τ₀}/2`, changes the factor from
`2` to their first block (below the threshold of `2` by `BoxDoor.theta_anti`), runs `own_doubling_le`, reads
`ρ^{W_k} = e^{−Δ a n₀ W_k} = e^{−ΔL}`, and absorbs the prefactor `1/32` by halving `Δ` once the period is large
(`eventually_period_ge`). `splitStartEvery_of_ownTorusStart` uses the own-torus start with `c' = min(c/8, 1/262144)`:
`FluxCost.vortexDeficit_le` gives `Φ(n) ≤ 2D(n)` and `Φ(2n) ≤ 2D(2n)`; `doublingDefect_double_le` (from
`TraceDoublingFour.delta_double` on `TorusExtension.torus_positivity`, through `delta_cube`) makes `Φ(2n)` quadratic in
`c'E` and below `1/2`; and `FluxSplit.doublingDefect_split` with `SplitDoor.ratio_le` bounds the no-flux defect
`D₀(n) ≤ D(n) + Φ(2n)/(16(1 − Φ(2n)))`. The converse direction is `SplitDoor.ownStart_of_split`. The door is
`jointExistenceWithGap_of_ownStart` composed with `ownStart_of_ownTorusStart`.

**Route.** One door uses it, its own `jointExistenceWithGap_of_ownTorusStart`: `FamilyOwnTorusStart ⟹ FamilyOwnStart`
(`ownStart_of_ownTorusStart`), then `jointExistenceWithGap_of_ownStart`, which is `FamilyOwnStart ⟹ FamilyPeriodRate`
(`familyPeriodRate_of_ownStart`) followed by `familySliceGapInput_of_periodRate`, `familyPeriodDefect_of_periodRate` and
`jointExistenceWithGap_of_sliceGap_periodDefect`. `dag/ROUTES.md` lists the equivalences `FamilyOwnStart ↔
FamilyOwnTorusStart` (`ownStart_iff_ownTorusStart`), `FamilyOwnStart ↔ FamilySplitStartEvery`
(`ownStart_iff_splitStartEvery`) and `FamilyOwnStart ↔ SplitDoor.FamilySplitStart` (`ownStart_iff_splitStart`), and
`FamilySplitStartEvery ⟹ SplitDoor.FamilySplitStart` (`splitStart_of_every`). `FamilyOwnTorusStart`,
`FamilySplitStartEvery` and every closed statement on the chain have status hypothesis. The other ten theorems,
`own_doubling_le` and the equivalences among them, are on no door's proof.

**Status.** Route status: door(s): `jointExistenceWithGap_of_ownTorusStart`. The door is an implication from an open
input and does not prove `JointExistenceWithGap`. The docstring: neither half is proved; this joins open statements and
adds no input; one flux direction at a time, in the time axis (`FluxCost` is stated there). Its reading: the split of
the start along the centre is exact, and a proof of the start is a proof of both halves on the family's own torus, at
the linear rate `c e^{−ΔL}`.

### `PeriodRate.lean`: The time defect at the torus's own period, with a rate: one input for line A

**Kind.** Theorem (main ones: `PeriodRate.sliceRatio_of_rate`, `familySliceGapInput_of_periodRate`,
`familyPeriodDefect_of_periodRate`, `jointExistenceWithGap_of_periodRate`); Conjecture (`FamilyPeriodRate`, open).

**What it proves.** `BlockPeriod.periodDefect_le_exp` proves, from the block start, that the time defect
`2 log Z(n) − log Z(2n)` at the torus's own time period decays with the physical period. This module takes that
conclusion as the input, `FamilyPeriodRate` (at all large lattices of the order, `periodDefect C x ≤ e^{−Δ · period}`),
and shows that it gives both inputs of `jointExistenceWithGap_of_sliceGap_periodDefect` (Tom: "Yes, write it").
`familyPeriodRate_of_blockStart`: the block start gives it. **`PeriodRate.sliceRatio_of_rate`**: at one lattice, the
own-period defect below `e^{−ΔP}` with `ΔP ≥ 2 log 4` gives `SliceRatio` with ratio `exp(−(Δ/2)a)`.
**`familySliceGapInput_of_periodRate`** (gap `Δ/2`), **`familyPeriodDefect_of_periodRate`**, and
**`jointExistenceWithGap_of_periodRate`**.

**The proof, in words.** At one lattice with side `n`, spacing `a` and physical period `P = a n`
(`C.S.span_side`), take `ε = 4e^{−ΔP}`, which is below `1` once `ΔP > log 4`. Four times the defect is at most `ε`, so
`CubicRoute.sliceRatio_of_defect` at the time period `n` bounds every excited eigenvalue of the slice spectra by
`exp(log ε / n) = exp(log 4/n − Δa)` times the top one, and this is at most `exp(−(Δ/2)a)` once `ΔP ≥ 2 log 4`
(`TimeDefectRoute.sliceRatio_mono`). The periods of an order grow (`eventually_period_ge`), so the condition holds at
all large lattices: that is `familySliceGapInput_of_periodRate`; and `e^{−ΔP} → 0` is
`familyPeriodDefect_of_periodRate`. The door composes the two with `jointExistenceWithGap_of_sliceGap_periodDefect`.

**Route.** Twelve doors use it: its own `jointExistenceWithGap_of_periodRate`, and the eleven of `TorusLeaf.lean`, which
all pass through `jointExistenceWithGap_of_ownStart` or `jointExistenceWithGap_of_boxStart`, whose proofs are
`familyPeriodRate_of_ownStart` (`FamilyOwnStart ⟹ FamilyPeriodRate`) or `familyPeriodRate_of_boxStart` (`FamilyBoxStart
⟹ FamilyPeriodRate`) followed by `jointExistenceWithGap_of_periodRate`. Its chain is `FamilyPeriodRate ⟹
TimeDefectRoute.FamilySliceGapInput` (`familySliceGapInput_of_periodRate`, through `PeriodRate.sliceRatio_of_rate` and
the predicate `TimeDefectRoute.SliceRatio`), `FamilyPeriodRate ⟹ FamilyPeriodDefect`
(`familyPeriodDefect_of_periodRate`), and both ⟹ `JointExistenceWithGap`
(`jointExistenceWithGap_of_sliceGap_periodDefect`). `FamilyPeriodRate`, `FamilyPeriodDefect` and
`TimeDefectRoute.FamilySliceGapInput` all have status hypothesis. `familyPeriodRate_of_blockStart` (`FamilyBlockStart ⟹
FamilyPeriodRate`, `FamilyBlockStart` a hypothesis) is on no door's proof.

**Status.** Route status: door(s): `jointExistenceWithGap_of_periodRate`. Open: `FamilyPeriodRate` itself. It is
implied by `FamilyBlockStart` and implies `FamilySliceGapInput` and `FamilyPeriodDefect`; the converses are not claimed.
`Z(2n)` is not a torus of the family (their tori are cubic and the bare coupling is chosen per volume), so their
`History.partition_eq` does not carry it across the levels. `WordLossContraction` is not reduced; this is another door
to the same terminal, an implication from an open input.

### `LatticeBridge.lean`: The public lattice and theirs are one: the twisted partition function as a trace

**Kind.** Identification (`faceValue_eq`, `twistedEnergy_eq`, `twistedPartition_eq_twistZ`,
`twistedPartition_sheet_eq_twTrace`: the public plaquette, twisted energy and twisted partition function are theirs);
Theorem (`abs_twistedPartition_sheet_le`).

**What it proves.** Tom: "they should be the same things the YM and ours we can connect them". Their `WilsonBridge.lean`
(a top-level file of the submission) makes `YangMills.Configuration g l` and `YM.Wilson.Config g.core l` one type and
proves `energy_eq` and `law_eq`; this module carries the twist across. `faceValue_eq`: their face value is the public
plaquette. **`twistedEnergy_eq`**: for a scalar `z = ω · 1`, the public twisted energy with the integer twist `n`
(`TwistedTrace.twistedEnergy`) is `FluxSectors.twEnergy` with the twist `z^{n f}` on every face.
**`twistedPartition_eq_twistZ`**: so the public twisted partition function with their Haar measure is
`FluxSectors.twistZ`. `sheetInt` writes the sheet of `FluxSectors.sheetTwist` as an integer twist, with
`zpow_sheetInt`. **`twistedPartition_sheet_eq_twTrace`**: on the cubic torus of side `N + 1`, the public twisted
partition function with the sheet twist is `Tr(κᵏ K^{N+1})`, the twisted trace of their transfer kernel (plan item C1
on the public lattice). **`abs_twistedPartition_sheet_le`**: `|Z_twisted| ≤ Z` at every even side.

**The proof, in words.** `faceValue_eq` unfolds both plaquettes into their steps and matches the site arithmetic by
`abel_nf`. `twistedEnergy_eq` goes face by face: the face value is the plaquette, the Wilson loop of the square is its
holonomy, and for a scalar `z` the trace of `z^n U` is `ω^n tr U` (`IsScalar.zpow` with `trace_mul`); the normalisation
by the dimension `g.n + 1` is their price's. `twistedPartition_eq_twistZ` unfolds the two integrals and rewrites the
integrand by `twistedEnergy_eq`. `zpow_sheetInt` is a case split on the orientation. The trace identity is the chain
`twistedPartition_eq_twistZ`, `zpow_sheetInt`, `FluxSectors.twistZ_eq_twTrace`; the bound is the same rewriting into
`FluxSectors.abs_twistZ_le`, with the untwisted function identified by `FluxSectors.twistZ_one`.

**Route.** No door's proof uses it. Its theorems take the predicate `IsScalar` as a hypothesis and conclude equalities,
not closed statements; `twistedPartition_eq_twistZ` and `zpow_sheetInt` are used by `WilsonAreaLaw`, which is also on no
route (`dag/ROUTES.md`, last section). The docstring relates it to the Tomboulis–Yaffe doubling, which
`WilsonDoubling.lean` does, also on no route.

**Status.** Route status: not on a route. What the docstring leaves for later: with `law_eq` the public reflection
positivity is a statement about their law and their `YM.Slice.reflected_positive` one about the public law, so the
Tomboulis–Yaffe doubling can use the first in time and, through the axis symmetry of the energy, in space; that is not
done in this module (`WilsonDoubling.lean` does the doubling).

### `ReflectionSchwarz.lean`: The Schwarz inequality of reflection positivity, fibre by fibre

**Kind.** Theorem (main ones: `integral_mul_conj_reflected₂`, `integral_mul_sq_le`, `WilsonReflection.schwarz_sum`,
`schwarz_sum_wilsonLaw`, `schwarz_sum_one`).

**What it proves.** The doubling of a Wilson loop across a reflection plane (Tomboulis–Yaffe; Kanazawa, (34)–(39)) is
the Schwarz inequality of reflection positivity with the links of the loop that lie in the plane kept as coefficients.
`integral_mul_conj_reflected₂`: reflected products of two functions integrate to the pairing of their half integrals.
`integral_mul_sq_le`: the Cauchy–Schwarz inequality for integrals, squared. `WilsonReflection.halfInt`,
`WilsonReflection.integral_pos_neg`: for a reflection splitting, `E[f(pos) · conj h(neg)] = Z⁻¹ ∫ Φ_f · conj Φ_h`, `Φ_f`
the half integral over the fibre. **`WilsonReflection.schwarz_sum`**: for coefficients `c_j` of the shared part with
`Σ_j |c_j|² ≤ K`, `|E[(Σ_j c_j A_j)(pos) · conj B(neg)]|² ≤ K · Σ_j Re E[A_j(pos) conj A_j(neg)] · Re E[B(pos) conj B(neg)]`.
On the public lattice of side `2L` with the time reflection: `HalfLocal`, `SharedLocal`, `abs_halfEnergy_le`,
`re_reflected_nonneg`, **`schwarz_sum_wilsonLaw`**, and **`schwarz_sum_one`** (the case `B = 1`, the form the doubling
uses).

**The proof, in words.** `integral_mul_conj_reflected₂` is Fubini on `X₀ × X₁ × X₁` (`integral_prod`) with the product
formula on the two copies of the half. `integral_mul_sq_le` is the discriminant of `t ↦ ∫ (u − t v)² ≥ 0`. In
`integral_pos_neg` the Wilson density splits as `e^{−β E(pos)} e^{−β E(neg)}` (the field `energy_eq` of the splitting),
the splitting map preserves the measure, and the two-function identity finishes. For `schwarz_sum`: since the `c_j`
read only the shared links, the half integral of `Σ c_j A_j` is `Σ c_j Φ_j` (`halfInt_sum`); pointwise
`|Σ c_j Φ_j|² ≤ (Σ |c_j|²)(Σ |Φ_j|²) ≤ K Σ |Φ_j|²`; Cauchy–Schwarz on the shared integral pairs this with `|Ψ_B|²`; and
`Re E[A(pos) conj A(neg)] = Z⁻¹ ∫ |Φ_A|²` (`re_integral_pos_neg_self`) turns the integrals back into expectations. On
the public lattice the time-reflection splitting `HalfEnergy.wilsonReflection` supplies the structure; `HalfLocal`
and `SharedLocal` say an observable is a function of the glued half (`glueHalf_restrict`,
`glueHalf_restrict_reflect`), and the half energy is bounded by twice the number of plaquettes
(`abs_halfEnergy_le`). `schwarz_sum_one` sets `B = 1`.

**Route.** No door's proof uses it. It takes the predicates `HalfLocal`, `SharedLocal`, `IsFixedLink` and `IsPosLink` as
hypotheses and proves no closed statement; its theorems are used by `WilsonDoubling` (`schwarz_sum_one`),
`KanazawaTheorem2` and `KanazawaEndgame`, all three on no route.

**Status.** Route status: not on a route. The docstring states the inequality and its two forms on the public lattice;
it does not apply them (the doubling is `WilsonDoubling.lean`).

### `WilsonDoubling.lean`: The Tomboulis–Yaffe doubling on the joined lattice

**Kind.** Theorem (main ones: `doubling_step`, `time_doubling`, `space_doubling`, `chessboard_rpow`, `rect_filled`,
`tyInequality_iff_filled`); Identification (`reflectConfig_eq_pull`: the public time reflection is their pull by the
time mirror; `law_coreHaar`); Conjecture (`TYFilled`, open).

**What it proves.** Tom: "Yes, build it". On the lattice that is the public one and theirs at once
(`WilsonBridge.law_eq`), for a rectangle `R × T` in the plane (`i`, time) with its bottom leg in the reflection plane,
`T ≤ L`, on the torus of side `2L`: **`doubling_step`**: `|E[O · W(R × T)]|² ≤ Re E[O · conj (O ∘ θ) · W(R × 2T)]`, for an
insertion `O` of the shared and positive links and any Haar probability invariant under inversion.
**`time_doubling`**, **`space_doubling`**: `|⟨W(R × T)⟩|² ≤ |⟨W(R × 2T)⟩|` and `≤ |⟨W(2R × T)⟩|`. **`chessboard`**,
**`chessboard_rpow`**: for `n = 2L = 2^p R = 2^q T`, `|⟨W(R × T)⟩| ≤ |⟨W(n × n)⟩|^{RT/n²}`. **`rect_filled`**: the rectangle
that fills the plane is `(1/d) tr (Q P Q⁻¹ P⁻¹)`, `Q`, `P` the two winding loops through its corner. `TYFilled`
(**open**): the Tomboulis–Yaffe inequality at the filled plane, `|⟨W(n × n)⟩| ≤ 2 (1 − ⟨F^{[0]}[V]⟩)`.
**`tyInequality_of_filled`**, **`tyInequality_iff_filled`**: on the cubic torus of even side,
`TomboulisYaffe.TYInequality` (every rectangle in the plane of the vortex) is equivalent to `TYFilled`.

**The proof, in words.** The holonomy of the rectangle is `b · z`, `b` the bottom leg and `z` the rest. A holonomy
reads only the links its walk uses (`usedLinks`, `travel_congr`); the bottom leg reads shared links (`bottom_fixed`)
and the rest shared and positive links when `T ≤ L` (`rest_half`). With `c_{αβ} = b_{αβ}/d` and `A_{αβ} = O · z_{βα}`,
`O · W = Σ c_{αβ} A_{αβ}`, and `Σ |c_{αβ}|² = 1/d` because the rows of a unitary matrix have norm one (`row_norm_sq`,
`sum_norm_sq`). `ReflectionSchwarz.schwarz_sum_one` then bounds `|E[O W]|²` by
`(1/d) Σ Re E[A_{αβ} conj (A_{αβ} ∘ θ)] = Re E[O conj(O ∘ θ) (1/d) tr(z (θz)⁻¹)]`. The public time reflection is their
pull by the mirror of the time axis (`reflectConfig_eq_pull`), so the holonomy of a reflected configuration is the
holonomy along the time-flipped walk (`travel_reflectConfig`), and `trace_doubled` identifies `tr(z (θz)⁻¹)` with the
trace of the holonomy of `R × 2T` from `x − T t̂` (by cyclicity of the trace). `time_doubling` takes `O = 1` and moves
the corner by translation invariance (`integral_rect_corner`). `space_doubling` exchanges the legs
(`loopValue_symm`: an axis swap by their `moment_pull`, `integral_rect_perm`, and the reversed rectangle is the
conjugate, `rect_reverse`). `chessboard` iterates the two doublings (`time_iter`, `space_iter`), and `chessboard_rpow`
takes the root. `rect_filled` uses that a walk round a whole circle closes (`nsmul_side`, `travel_winding_back`). For
`tyInequality_of_filled`, the plane of the vortex is carried to a plane through the time axis (`loopValue_plane`),
`chessboard_rpow` bounds every rectangle by the filled plane to the power `e = RT/n² ≤ 1`, and `(2Φ)^e ≤ 2 Φ^e`; the
converse is the case `R = T = n`.

**Route.** No door's proof uses it. Its arrows are between predicates: `WilsonDoubling.TYFilled ⟹
TomboulisYaffe.TYInequality` (`tyInequality_of_filled`) and `TomboulisYaffe.TYInequality ⟺ WilsonDoubling.TYFilled`
(`tyInequality_iff_filled`). Its theorems are used by `VortexMerge`, `VortexChain`, `KanazawaTheorem2`,
`KanazawaEndgame`, `WilsonAreaLaw` and `VortexBlock`, all on no route; the docstring says `WordLossContraction` is not
reduced.

**Status.** Route status: not on a route. Not here: `TYFilled`. The doubling reduces Theorem 2 of Kanazawa to its own
case at the filled plane, and the reduction goes both ways, so nothing is lost and nothing is gained about the closing.
Kanazawa's proof carries the vortex projection through the doubling (`doubling_step` takes the insertion) and merges the
vortex with its reflection at each step; that merging, with a Wilson loop present, is not written here.
`WordLossContraction` is not reduced: the chessboard bounds Wilson loops (confinement), not the gap.

### `VortexSquare.lean`: The vortex deficit squares when the period doubles

**Kind.** Theorem (main ones: `excited_double_le`, `excited_share_double_le`, `periodDeficit_double_le`,
`periodDeficit_cubic_double_le`); Identification (`periodDeficit_side`: at the cubic period it is
`TomboulisYaffe.vortexDeficit`); Imported (the perimeter law of `U(1)` at weak coupling, recalled in the docstring, not
in the Lean); Reading (the Lee–Yang paragraph: `VortexArea` in the class model).

**What it proves.** Tom: "okay keep going to close vortex area". The electric flux sectors of `FluxSectors` are traces
of their own positive kernels, so each squares when the period doubles. **`excited_double_le`**:
`Σ_{e≠0} Z_e(2P) ≤ (Σ_{e≠0} Z_e(P))²` for any positive kernel with the twists as symmetries;
**`excited_share_double_le`**: the excited share squares up to `Z(P)²/Z(2P)`, the exponential of the time defect. On
their slice, `periodDeficit` is the vortex deficit `Φ(n; P)` of the torus of spatial side `n` and time period `P`;
**`periodDeficit_double_le`**: `Φ(n; 2P) ≤ Φ(n; P)² · Z(n; P)²/Z(n; 2P)` at every `β ≥ 0`, every central `z` of finite
order, every sheet; **`periodDeficit_side`**: at `P = n` it is `TomboulisYaffe.vortexDeficit`;
**`periodDeficit_cubic_double_le`**: `Φ(n; 2n) ≤ Φ(n)² e^{2 log Z(n) − log Z(n; 2n)}`. This is the time half of an area
exponent.

**The proof, in words.** Each flux sector is the cyclic integral of a positive continuous sector kernel
(`FluxCost.closed_sector`, `sector_nn`), so it is nonnegative (`flux_re_nonneg`) and, by
`closed_replicate_double_le`, squares when the period doubles (`flux_double_le`). Summing over the excited sectors
and using `Σ a_e² ≤ (Σ a_e)²` for nonnegative terms gives `excited_double_le`; dividing by the trace at `2P` gives the
share. On their slice the centre twist is a symmetry of their kernel (`FluxSectors.heat_sheet`), which makes the twists
an invariant action, and `periodDeficit_double_le` is the abstract statement there. `periodDeficit_side` writes the
trace at `P = n` as the partition function, splits it into the excited sectors and the sector with no flux
(`closed_eq_sum_flux`), and identifies the no-flux sector with `noFluxZ` through `FluxSectors.twistZ_eq_twTrace`.
`periodDeficit_cubic_double_le` rewrites the ratio as an exponential.

**Route.** No door's proof uses it. Its theorems assume the predicate `FluxCost.Invariant` (the twists are symmetries of
the kernel) and conclude inequalities, no closed statement; `TorusTwist` and `VortexBlock` use them, both on no route.
The docstring relates it to the predicate `VortexDecay.VortexArea`.

**Status.** Route status: not on a route. What it does not do: the `i` half (it needs the twist on tori with four
periods, which `TorusTwist.lean` builds); the sheet's own extent, where positivity gives only the lower bound; and
nothing here is specific to a nonabelian group. For `U(1)` in four dimensions at weak coupling the Wilson loops have a
perimeter law (recalled, not proved), so by `WilsonAreaLaw.wilson_le_vortexDeficit` the deficit cannot fall with the
area; the nonabelian input enters only through the defects. The docstring's Lee–Yang paragraph (Tom: "no lee yang is
stated wrong with ruele time") is a reading in the class model, not a theorem; the bridge from their lattice to the
class model is the open input of the class doors.

### `TorusTwist.lean`: The 't Hooft twist on the tori with four periods, and the `i` half of the vortex area exponent

**Kind.** Theorem (main ones: `gheat_sheet`, `xtwistZ_eq_twTrace`, `xvortexDeficit_eq_period`, `xvortexDeficit_swap`,
`xvortexDeficit_double_i`, `xvortexDeficit_quad`, `xvortexDeficit_chain`); Reading (`xvortexDeficit_chain` as the area
letter on the twist's sheet).

**What it proves.** Tom: "Build the twist". **1.** On every cross-section `y`: the sheet field `gsheetField`, and
**`gheat_sheet`**: the centre twist is a symmetry of the kernel; **`gcentreTwists`**: the action of `ZMod q` on the leaves;
`gPeriodDeficit`, the vortex deficit at spatial periods `y` and time period `P`; **`gPeriodDeficit_double_le`**: it squares
when `P` doubles, up to `Z(P)²/Z(2P)`. **2.** On the torus with four periods: `xsheetTwist`, `xtwEnergy`, `xtwistZ`;
**`xtwistZ_eq_twTrace`**: the twisted partition function of the torus with periods `x` is the twisted trace of the kernel
of `rest a x` along `a`, for every axis `a`; `xvortexDeficit`, and **`xvortexDeficit_eq_period`**: cut along `a` it is
`gPeriodDeficit` at the period `x a`. **3.** **`xsheetTwist_swap`**, **`xvortexDeficit_swap`**: the vortex deficit is the same
cut along `a` or along `i`. **4.** **`xvortexDeficit_double_a`**, **`xvortexDeficit_double_i`**: for two tori that agree off
that axis, `Φ(x') ≤ Φ(x)² · Z(x)²/Z(x')`. **5.** `xvortexDeficit_nonneg`; **`xvortexDeficit_quad`** (both doublings);
**`pow_four_chain`** (`φ_{k+1} ≤ φ_k⁴ r_k` gives `φ_K ≤ φ_0^{4^K} ∏ r_k^{4^{K−1−k}}`); **`xvortexDeficit_chain`**: along a chain
of tori whose cross-section `(i, a)` doubles in both directions at each step, `Φ(x K) ≤ Φ(x 0)^{4^K} ∏_k R_k^{4^{K−1−k}}`.

**The proof, in words.** The proofs are those of `FluxSectors` with `Row a n` replaced by `GRow a y`. A central field on
the links along `i` in one plane passes through every plaquette of the cross-section (`gsmallLoop_sheet`) and every
connection between two twisted slices (`gconnect_sheet`), so the weight and the kernel are unchanged
(`gweight_sheet`, `gheat_sheet`); twisting only the later slice puts the 't Hooft twist on the temporal plaquettes of
the sheet (`gconnect_sheet_right`). `gPeriodDeficit_double_le` is `VortexSquare.excited_share_double_le` on this
kernel. On the torus, `xtwCost_spatial` and `xtwCost_timely` show that, layered along `a`, the twist sits only on the
step from `−1` to `0` as a twist of the later slice; `xtwEnergy_chain` and `xtwBare_chain` follow as in
`TorusLattice.xtotal`, and `xtwistZ_eq_twTrace` is the circle-of-layers identity with one twisted step
(`FluxSectors.integral_circle_twisted`, `closedF_last`). `xvortexDeficit_eq_period` splits the trace into flux sectors and
reads the no-flux sector as the mean of the twisted traces. `xsheetTwist_swap` checks, face by face, that the twist at
the corner `(−1, −1)` seen from `i` is the sheet of `i` in the direction `a` with `w⁻¹`; `xvortexDeficit_swap` then
reindexes `k ↦ −k` (`pow_val_neg`). `xvortexDeficit_double_i` is the swap followed by the doubling along `i` used as a
time axis; `xvortexDeficit_quad` composes the two doublings, and `xvortexDeficit_chain` is `pow_four_chain` on it.

**Route.** No door's proof uses it, and its theorems neither assume nor conclude a closed statement or a predicate of
the graph; `VortexBlock` and `SheetColour` use them, both on no route. The docstring relates the chain to
`VortexDecay.VortexArea` and to the start `FamilyVortexStart` (in `FluxCost.lean`), which
`familyVortexStart_of_ownStart` gives from `FamilyOwnStart` (`FamilyOwnStart ⟹ FamilyVortexStart`; in `dag/ROUTES.md`
`FamilyVortexStart` has status defined and `FamilyOwnStart` status hypothesis).

**Status.** Route status: not on a route. What it does not do: the sheet's own directions `(j, k)`, where positivity
bounds the deficit from below only, so the chain holds them fixed; the defects `R_k` of the steps are not bounded; and
the family's sides are their blocks times the start cube, not doublings, so the `b`-fold form of the squaring is needed
to put the chain on their blocks (that is `VortexBlock.lean`). The docstring reads `xvortexDeficit_chain` as the area
letter on the twist's sheet with the start torus's deficit as the letter.

### `VortexLetter.lean`: The vortex area law is the area letter on the twist's sheet

**Kind.** Theorem (main ones: `vortexArea_iff_letter`, `vortexArea_of_letter`, `vortexArea_of_plaquetteLetter`,
`familyWilsonArea_of_letter`); Conjecture (`VortexAreaLetter`, open: `VortexArea` restated).

**What it proves.** Tom: "VortexArea is the area letter on the twist's sheet. YES prove"; "don't assume anything about
string tension.. chase the math and test". `VortexAreaLetter`, **`vortexArea_iff_letter`**: `VortexDecay.VortexArea`
(`Φ ≤ K e^{−ρL²}`) is exactly `Φ ≤ K · areaLetter(tensionLetter ρ a, n · n)`, the tension letter of `PlaquetteAngle`
(`e^{−ρa²/4}`, whose fourth power is `e^{−ρa²}`, `tensionLetter_pow_four`) once for each of the `n²` plaquettes of the
cross-section `(i, time)` of the twist. **`vortexArea_of_letter`**, **`vortexArea_of_plaquetteLetter`**: a letter at most the
tension letter, as `areaLetter` (four letters per plaquette) or as one factor `p` per plaquette, gives `VortexArea`.
`familyWilsonArea_of_letter`: on to every Wilson rectangle, through `WilsonAreaLaw.familyWilsonArea_of_vortexArea`.

**The proof, in words.** `exp_physSide_sq` rewrites `e^{−ρ(a n)²}` as `areaLetter (tensionLetter ρ a) (n · n)` by
`PlaquetteAngle.exp_area_eq_areaLetter`, so `vortexArea_iff_letter` is a rewriting under the quantifiers. The two
sufficient conditions are monotonicity of powers of nonnegative numbers (`pow_le_pow_left₀`), with
`tensionLetter_pow_four` for the one-letter form. The tests in the docstring (`scratch_vortex_letter/`): in two
dimensions for `SU(2)`, exactly, `Φ ≤ ℓ^A` with `ℓ = I₂/I₁` the sharp letter and `Φ/ℓ^A → 1`, while against
`areaLetter ℓ A = (ℓ⁴)^A` it fails by factors up to `e^{600}`: on the twist's sheet a plaquette carries one letter, not
four. On the exact `ℤ₂` tori in three dimensions the exchange `i ↔ time` is an identity in all 153 pairs, and the letter
per plaquette is stable across slices; it is the bare letter `tanh β` only at strong coupling.

**Route.** No door's proof uses it. Its arrows are `VortexDecay.VortexArea ⟺ VortexLetter.VortexAreaLetter`
(`vortexArea_iff_letter`) and `VortexLetter.VortexAreaLetter ⟹ WilsonAreaLaw.FamilyWilsonArea`
(`familyWilsonArea_of_letter`, with `IsScalar`), between predicates. `VortexDecay.VortexArea` is one half of the closed
statement `VortexDecay.FamilyCentreHalves` (by its definition), which gives the terminal by
`VortexDecay.jointExistenceWithGap_of_halves` and has status hypothesis; no theorem here proves that half.

**Status.** Route status: not on a route. What it does not do: the bound itself, `Φ ≤ K p^{n²}` with `p ≤ e^{−ρa²}` along
the family, is not proved for any letter; it is `VortexArea` restated. The tests are `ℤ₂` and two-dimensional `SU(2)`, not
the family's groups and couplings.

### `VortexBlock.lean`: The vortex chain on their blocks

**Kind.** Theorem (main ones: `closed_replicate_mul_le`, `xvortexDeficit_mul_a`, `xvortexDeficit_mul_i`,
`xvortexDeficit_sheet_le`, `sheetDefect_le_of_twist`, `block_letter_chain`, `xvortexDeficit_cube_chain`,
`crossDefect_le_box`, `vortexArea_of_blocks`); Identification (`xvortexDeficit_cube`, `boxZ_cube`: at four equal periods
the deficit and the partition function are theirs); Conjecture (`FamilyVortexBlocks`, open).

**What it proves.** Tom: "we should have this done already search for it again please". **1.** The `b`-fold law:
`quadZ_mul_le`, **`closed_replicate_mul_le`** (`Z(bN) ≤ Z(N)^b` for the cyclic integrals of any positive kernel),
**`flux_mul_le`**, **`excited_mul_le`**, **`excited_share_mul_le`**. **2.** On every cross-section and on the torus:
**`gPeriodDeficit_mul_le`**, **`xvortexDeficit_mul_a`**, **`xvortexDeficit_mul_i`**: `Φ(x') ≤ Φ(x)^b · Z(x)^b/Z(x')`, the steps
their odd blocks take; also `gZ_mul_le`, `boxZ_mul_le`. **3.** Along the sheet: `xnoFluxZ`, `xvortexDeficit_eq_noFlux`
(`Φ = 1 − Z₀/Z`), and **`xvortexDeficit_sheet_le`**: `Φ(x') ≤ b Φ(x) + max 0 (W₀ − W)`, `W` and `W₀` the winding defects of the
full and the no-flux traces; `twistDefect`, **`sheetDefect_le_of_twist`**: the sheet's defect is at most the largest defect of
one twist. **4.** **`block_letter_chain`**: if `φ₀ ≤ e^{−λ₀}` and `φ_{k+1} ≤ (b_k² φ_k + ε_k)^{b_k²} e^{d_k}` with
`ε_k ≤ e^{−W_k² λ₀}`, `d_k ≥ 0`, then `φ_K ≤ exp(−W_K² (λ₀ − Σ_{k<K} blockLoss))`. **5.** **`xvortexDeficit_block_step`**:
`Φ(b c) ≤ (b² Φ(c) + b ε_j + ε_k)^{b²} · Z(v)^{b²}/Z(b c)`; **`xvortexDeficit_cube_chain`**; **`crossDefect_le_box`**: the
cross-section's defect is at most `b⁴` times their box defect per copy at the cube; `boxZ_cube`. **6.**
**`xvortexDeficit_cube`** (at four equal periods the deficit is `TomboulisYaffe.vortexDeficit`), **`vortexDeficit_sheet_indep`**.
**7.** `FamilyVortexBlocks` (the inputs along the family), **`vortexArea_of_blocks`** (it gives `VortexDecay.VortexArea`),
**`familyWilsonArea_of_blocks`** (the area law of every Wilson rectangle).

**The proof, in words.** `Z(bN) ≤ Z(N)^b` holds for each quadrature spectrum (`BlockRoute.sum_pow_le_pow_sum`) and
passes to the limit; on the sector kernels it gives `flux_mul_le`, and summing with the same inequality gives the
excited sectors. The torus statements follow as in `TorusTwist.lean`, with `xvortexDeficit_swap` for the `i` half.
Along the sheet, `sheet_algebra` is exact up to Bernoulli: `1 − Φ(x') = (1 − Φ(x))^b e^{W − W₀}`, and
`1 − r^b ≤ b(1 − r)`. `sheetDefect_le_of_twist`: a bound `ω_k ≤ M` on each twist gives
`Z_k(x') ≥ e^{−M} Z(x') (Z_k(x)/Z(x))^b`, and the power mean over the twists
(`Real.pow_arith_mean_le_arith_mean_pow`) carries it to the no-flux trace, so averaging never costs.
`block_letter_chain` is an induction on `K`, with `b_K² φ_K + ε_K ≤ (b_K² + 1) e^{−W_K² λ_K}`. One block,
`xvortexDeficit_block_step`, winds in turn the sheet's `j` and `k` (`xvortexDeficit_sheet_le` twice) and the
cross-section's `i` and `a` (`xvortexDeficit_mul_i`, `xvortexDeficit_mul_a`). `xvortexDeficit_cube_chain` feeds it to
`block_letter_chain`, with `d_m ≥ 0` from `boxZ_mul_le`. `crossDefect_le_box` winds `j` and `k` with `boxZ_mul_le` and
compares logarithms. `xvortexDeficit_cube` is `rfl` after the cut (`TorusLeaf.gheat_const`), and
`vortexDeficit_sheet_indep` is translation invariance of the Wilson law (`Translation.integral_wilsonLaw_shiftConfig`,
`VortexChain.shiftTwist_sheet`). The door runs the chain to the family's side and its double, writes the physical side
as `W_K · a c₀` (`cube_side_eq`), uses `chainLoss_mono`, and moves every sheet to `−1`.

**Route.** No door's proof uses it. Its arrows are `VortexBlock.FamilyVortexBlocks ⟹ VortexDecay.VortexArea`
(`vortexArea_of_blocks`) and `VortexBlock.FamilyVortexBlocks ⟹ WilsonAreaLaw.FamilyWilsonArea`
(`familyWilsonArea_of_blocks`), each with `IsScalar`, all between predicates. `VortexDecay.VortexArea` is one half of
`VortexDecay.FamilyCentreHalves` (status hypothesis, door `VortexDecay.jointExistenceWithGap_of_halves`), and the
docstring relates the start of the chain to `FamilyOwnStart ⟹ FamilyVortexStart` (`familyVortexStart_of_ownStart`).
`SheetKernel`, `SheetPurity` and `SheetArea` use its theorems, on no route.

**Status.** Route status: not on a route. The door gives `VortexArea`, not the terminal. Open: the sheet's defects,
`ε_m ≤ e^{−W_m² λ₀}`, which ask that the no-flux and the full traces have the same defect of winding along the sheet up to
the area letter; `SheetKernel.lean` proves only `−W ≤ ω_k ≤ W_k`, at the linear rate. On the exact `ℤ₂` tori `ω_k < 0` in the
confined phase (a test). Open also: the start and the loss from `FamilyOwnStart`, which the docstring calls bookkeeping
not written here; it leaves `ρ (a c₀)² ≤ 1 + Δ a c₀`, and `FamilyOwnStart` does not bound the start cube's physical size.

### `FluxTelescope.lean`: The chain's defects telescope; the start is the flux sectors below the vacuum

**Kind.** Theorem (main ones: `defect_sum_eq`, `margin_eq`, `prod_telescope`, `weight_le`, `deficit_le`,
`rate_antitone`, `deficit_le_of_below`, `below_iff_letter`, `sectors_le_card`, `timeChain`, `areaChain`,
`xvortexDeficit_chain_eq`, `xvortexDeficit_chain_telescoped`, `vortexArea_of_areaStart`,
`familyWilsonArea_of_areaStart`, `jointExistenceWithGap_of_areaStart`); Conjecture (`FamilyAreaStart`,
`FamilyAreaStartHalves`, open; `FluxBelowVacuum`, a predicate on any chain).

**What it proves.** Tom: "Yes, start there"; "Yes, write them". The lab `scratch_start_lab/` found that the chain's
defects telescope; this is that, as theorems. **1.** In logarithms, **`defect_sum_eq`**:
`Σ_{k<K} (E_k f_k − f_{k+1})/W_{k+1} = f_0 − f_K/W_K`, `W_K = ∏_{k<K} E_k`; **`margin_eq`**: the chain's margin
`−log Φ₀ − Σ_k d_k/W_{k+1}` is `−log(Φ₀ Z₀) + log Z_K/W_K`. In products, **`prod_telescope`**:
`∏_{k<K} (Z_k^b/Z_{k+1})^{b^{K−1−k}} = Z_0^{b^K}/Z_K`. **2.** `Chain E Φ Z`: each step raises the flux weight `Φ Z` to
the power `E_k`, and `Z` at most so. **`weight_le`**: `Φ_K Z_K ≤ (Φ₀ Z₀)^{W_K}`; **`deficit_le`**:
`Φ_K ≤ (Φ₀ Z₀)^{W_K}/Z_K`. `rate K = Z_K^{1/W_K}`, **`rate_antitone`**, `vac` its infimum. **`deficit_le_of_rate`**,
**`deficit_le_of_below`**: `Φ₀ Z₀ ≤ θ · vac` gives `Φ_K ≤ θ^{W_K}`; **`below_iff_letter`**: the chain's bound is
eventually at most `θ^{W_K}`, `θ < 1`, exactly when `FluxBelowVacuum`. **`sectors_le`**, **`sectors_le_card`**: with
sectors each on its own chain, `Φ_K ≤ |S| θ^{W_K}` once every sector of the start is below `θ · rate K`. **3.** On
the torus: **`timeChain`** (the period along `a` wound by their blocks, `E_k = b_k`), **`areaChain`** (`i` and then
`a`, `E_k = b_k²`), **`xvortexDeficit_chain_eq`**: the bound of `TorusTwist.xvortexDeficit_chain` is exactly
`(Φ(x₀) Z(x₀))^{4^K}/Z(x_K)`; **`xvortexDeficit_chain_telescoped`**. **4.** `crossTorus` (periods `c'` along `a`, `c`
along `i`, `m` along the sheet), `FamilyAreaStart`, **`vortexArea_of_areaStart`**: `FamilyAreaStart` gives
`VortexDecay.VortexArea` for scalar centre data in the time axis; **`familyWilsonArea_of_areaStart`**: the area law of
every Wilson rectangle. `FamilyAreaStartHalves` (`FamilyAreaStart` and `NoFluxDecay`, scalar centre data in the time
axis), **`jointExistenceWithGap_of_areaStart`**: the terminal.

**The proof, in words.** A step `Φ' ≤ Φ^E · Z^E/Z'` multiplied by `Z'` is `Φ' Z' ≤ (Φ Z)^E` (`step_of_le`), so the
defects never appear: iterating gives `weight_le`, and dividing by `Z_K` gives `deficit_le`. The logarithmic and the
product identities are inductions on `K` whose last term cancels the new one. The rate falls because
`Z_{k+1} ≤ Z_k^{E_k}`: both sides raised to `W_{k+1}` are `Z_{k+1}` and `(Z_k^{1/W_k})^{W_k E_k} = Z_k^{E_k}`
(`pow_le_pow_iff_left₀`). With `Φ₀ Z₀ ≤ θ · rate K`, `(Φ₀ Z₀)^{W_K} ≤ θ^{W_K} Z_K`. Conversely, a letter `θ` eventually
gives `Φ₀ Z₀ ≤ max(θ, ½) · rate K` at every large `K`, hence at every `K` by `rate_antitone`, hence against the
infimum (`le_ciInf`). On the torus the steps are `VortexBlock.xvortexDeficit_mul_a` and `_mul_i` with `boxZ_mul_le`;
the intermediate torus of each area step cancels (`area_factor_eq`). The door runs the area chain through
`crossTorus m (c_k) (c_k)` and `crossTorus m (c_{k+1}) (c_k)`, ends at the cube (`crossTorus_cube`), turns
`e^{−ρ(ac₀)²}` to the power `W_K²` into `e^{−ρ(am)²}` (`W_sq`, `cube_side_eq`, `Real.exp_nat_mul`), and moves every
sheet to `−1` as `VortexBlock.vortexArea_of_blocks` does. The terminal door feeds `vortexArea_of_areaStart` to
`VortexDecay.jointExistenceWithGap_of_halves`.

**Route.** A door: `jointExistenceWithGap_of_areaStart` concludes the terminal from
`FluxTelescope.FamilyAreaStartHalves` (status hypothesis), through `VortexDecay.jointExistenceWithGap_of_halves` and
`SplitDoor`. Its other arrows are `FluxTelescope.FamilyAreaStart ⟹ VortexDecay.VortexArea`
(`vortexArea_of_areaStart`) and `⟹ WilsonAreaLaw.FamilyWilsonArea` (`familyWilsonArea_of_areaStart`), with
`IsScalar`, and the arrows between `Chain`, `FluxBelowVacuum` and `ChainLetter`. `JointFlux` uses
`sectors_le_card`.

**Status.** Route status: on a route, as a door from an open hypothesis. Proved, standard axioms
(`scratch_flux_telescope/axioms.out`). Open: `FamilyAreaStart`, and `NoFluxDecay` with it. Its start slab has the sheet at the final size `m`, so in the dilute picture `Φ(x₀) ≈ m² ℓ^{c₀²}` and
the start cross-section must grow like `√(log m)` lattice units (to zero in physical units). `vac` is an infimum; that
it is `λ^{L₀}` for the time chain needs the spectral theory of the transfer operator, not used. Along `i` the exchange
moves the cut, so the door uses the whole flux weight, not the sectors of `JointFlux`.

### `JointFlux.lean`: The flux sectors along all three directions, the action of `(ZMod q)³`

**Kind.** Theorem (main ones: `sector_invariant`, `Triple.nn_joint`, `joint_nonneg`, `joint_mul_le`, `marginal`,
`sum_joint`, `excited_eq`, `time_sectors_le`, `gcentreTwists_commutes`, `gtriple`, `gjoint_nonneg`, `gjoint_mul_le`,
`sum_gjoint`, `gPeriodDeficit_eq_joint`, `gPeriodDeficit_sectors_le`).

**What it proves.** `FluxSplit` split the start by the flux along one direction and left the flux along the other two
in its no-flux sector ("the split by all three needs the action of `(ZMod q)³`, not written"); the lab found the start
failing there. **1.** `Commutes`, **`sector_invariant`**: a sector kernel `T P_e` of one twist is a symmetry of any
twist commuting with it. `Triple`, `jointKernel e = T P⁰_{e₀} P¹_{e₁} P²_{e₂}`, `joint N e`. **`Triple.nn_joint`**: every
joint kernel is positive; **`joint_nonneg`**, **`joint_mul_le`** (`Z_e(bP) ≤ Z_e(P)^b`). **`marginal`**:
`Σ_{e₁,e₂} Z_{(e₀,e₁,e₂)} = Z_{e₀}`; **`sum_joint`**: `Σ_e Z_e = Z`; **`excited_eq`**: the excited sectors of the first
twist are the joint sectors with `e₀ ≠ 0`. **`time_sectors_le`**: along their blocks, if every joint sector with flux
along the first twist is below `θ · rate K` at the start period, the excited share at `W_K P₀` is at most
`(q − 1) q² θ^{W_K}`. **2.** On their slices: **`gcentreTwists_commutes`**, **`gtriple`**, `gjoint`,
**`gjoint_nonneg`**, **`gjoint_mul_le`**, **`sum_gjoint`**, **`gPeriodDeficit_eq_joint`** (the vortex deficit is the share
of the joint sectors with flux along `i`), **`gPeriodDeficit_sectors_le`**.

**The proof, in words.** `sector ρ T e` is `Σ_k c_k T(x, κᵏ y)`; a commuting twist `κ'` moves through `κᵏ` and is a
symmetry of `T`, so it is a symmetry of the sector kernel. Applying `FluxCost.sector_nn` three times then gives a
positive joint kernel, whose traces are nonnegative and gain the power `b` (`SliceGaussLaw.closed_replicate_nonneg`,
`VortexBlock.closed_replicate_mul_le`). The sums are `FluxCost.closed_sector` and `closed_eq_sum_flux` for the last
twist, then the middle one, then the first. The time chain is `FluxTelescope.sectors_le_card` with the joint sectors
as the sectors and `|S₁| = (q − 1) q²` (`card_S₁`). On their slices the twists act by central fields, which commute
pointwise (`TorusTwist.gsheetField_central`), and each is a symmetry of their kernel (`TorusTwist.gheat_sheet`).

**Route.** No door's proof uses it. Its arrows are structural: `JointFlux.Commutes ⟹ FluxCost.Invariant`
(`sector_invariant`) and `JointFlux.Triple ⟹ FluxCost.Invariant`, `⟹ JointFlux.Commutes` (the fields of `Triple`).
It refines the one-direction split of `FluxSplit` and the time chain of `FluxTelescope`.

**Status.** Route status: not on a route. Proved, standard axioms (`scratch_flux_telescope/axioms_joint.out`). Not
joined to a door: the time chain bounds the deficit at long time periods on a fixed slice, and the area door also winds
`i`, where the exchange moves the cut and the joint sectors of the new cut are not those of the old. Nothing here
bounds a sector at the family's coupling.

### `SheetKernel.lean`: The twisted kernel along the twist's sheet, and the sheet's defect

**Kind.** Theorem (main ones: `gtwHeat_positive`, `xtwistZ_eq_sheet`, `xtwistZ_mul_le`, `twistDefect_le_twistWind`,
`neg_wind_le_twistDefect`, `familyVortexBlocks_of_twists`, `vortexArea_of_twists`); Conjecture (`FamilyVortexTwists`,
open).

**What it proves.** Tom: "commit it and build the sheet defect". Cut the torus along a direction `j` of the sheet: every
twisted plaquette lies in a slice transverse to `j`, the same ones in every slice, and none joins two slices. So the
twisted torus is the trace of one kernel. `gsliceTwist`, `gtwPotential`, `gtwFactor` (`e^{−β(V_τ − V)/2}`), **`gtwHeat`**
(`ρ(X) · gheat(X, Y) · ρ(Y)`), `gtwWeight`. **`gtwHeat_positive`**: a positive kernel for `β ≥ 0`; `gtwHeat_cont`,
`gtwHeat_eq_integral`. `xsheetTwist_spatialFace`, `xsheetTwist_timely`; **`xtwEnergy_sheet`**, `xtwBare_sheet`.
**`xtwistZ_eq_sheet`**: `Z_k(x) = Tr(T_k^{x_j})`. **`xtwistZ_mul_le`**: winding the sheet's direction `b` times,
`Z_k(x') ≤ Z_k(x)^b`, so each twisted trace has a nonnegative defect along the sheet (`twistWind_nonneg`);
**`twistDefect_le_twistWind`**, **`neg_wind_le_twistDefect`**: `−W ≤ ω_k ≤ W_k`. `blockSheet_le_of_twist`; and the door twist
by twist: `FamilyVortexTwists`, **`familyVortexBlocks_of_twists`**, **`vortexArea_of_twists`**, `familyWilsonArea_of_twists`.

**The proof, in words.** `gtwHeat_positive` is the Schur product of their kernel `gheat` with the Gram kernel of the
real factor `gtwFactor`. `xsheetTwist_spatialFace` reads the twist on a plaquette of a slice as the slice twist, and
`xsheetTwist_timely` shows that a plaquette joining two slices has `j` in its plane, which is neither `i` nor `a`, so it
carries `1`. With the calendar of `TorusLattice.lean` this gives `xtwEnergy_sheet` and `xtwBare_sheet`, and
`xtwistZ_eq_sheet` is `TorusLattice.closed_eq_integral_circle` for the twisted weight. `xtwistZ_mul_le` is
`VortexBlock.closed_replicate_mul_le` on the twisted kernel. `ω_k ≤ W_k` is `boxZ_mul_le` (the untwisted defect is
nonnegative); `ω_k ≥ −W` is `twistWind_nonneg`. `blockSheet_le_of_twist` applies `VortexBlock.sheetDefect_le_of_twist`
on both steps along the sheet, and `familyVortexBlocks_of_twists` turns the twists' inputs into the blocks' inputs, so
`vortexArea_of_twists` is `VortexBlock.vortexArea_of_blocks`.

**Route.** No door's proof uses it. Its arrows are `SheetKernel.FamilyVortexTwists ⟹ VortexBlock.FamilyVortexBlocks`
(`familyVortexBlocks_of_twists`), `SheetKernel.FamilyVortexTwists ⟹ VortexDecay.VortexArea` (`vortexArea_of_twists`) and
`SheetKernel.FamilyVortexTwists ⟹ WilsonAreaLaw.FamilyWilsonArea` (`familyWilsonArea_of_twists`), all between
predicates, the last two with `IsScalar`. `SheetPurity` and `SheetColour` use its kernel, both on no route.

**Status.** Route status: not on a route. What it does not do: bound `ω_k` above by anything area-small. Positivity gives
`W_k ≥ 0` and `W ≥ 0`, hence `−W ≤ ω_k ≤ W_k` at the linear rate only; the input `ω_k ≤ e^{−W_m² λ₀}` (or `ω_k ≤ 0`, as the
exact tori have it in the confined phase, a test) compares two positive kernels, `T_k` and `T`, and is open.

### `SheetPurity.lean`: `ω ≤ 0` from the excited weight: the twisted sector carries less along the sheet

**Kind.** Theorem (main ones: `wb_le_of_weight`, `wind_le_of_weightBelow`, `twistDefect_nonpos`); Conjecture
(`WeightBelow`, `SheetWeightBelow` for the Wilson kernels, open); Reading (the rh mechanism in trace form).

**What it proves.** Tom: "commit it and prove ω ≤ 0 take a look at the rh work". `wb_eq_s`: the winding defect of a
finite spectrum through its excited weight, `wb(L) = b log(1 + s(L)) − log(1 + s(bL))`. **`wb_le_of_weight`**: if
`s′(L) ≤ s(L) − s(L)^b (1 + s(L))/b`, the winding defect of `S′` is at most that of `S`. `WeightBelow`: the same, eventually
for the quadrature spectra of two positive kernels; **`wind_le_of_weightBelow`**: then `wind T′ ≤ wind T`.
`SheetWeightBelow`, **`twistDefect_nonpos`**: `WeightBelow` for the twisted kernel along the sheet against the untwisted
one gives `ω_k ≤ 0`; on the way, `ω_k = wind(T_k) − wind(T)` along the sheet's direction `j` at the period `x_j`.
`twistDefect_le_of_nonpos`: then the sheet's input of `SheetKernel.FamilyVortexTwists` holds with room.

**The proof, in words.** `wb_eq_s`: the top eigenvalue cancels. In `wb_le_of_weight`, the twisted side is at most
`b log(1 + s′)`; the untwisted side has `log(1 + s(bL)) ≤ s(bL) ≤ s^b` (`BlockRoute.s_mul_le`); and
`log(1 + s) − log(1 + s′) ≥ (s − s′)/(1 + s) ≥ s^b/b` by the hypothesis. `wind_le_of_weightBelow` passes the inequality
through the quadrature limit (`tendsto_wb`, `eventually_spectrum`). `twistDefect_nonpos` writes the four traces as
cyclic integrals along `j` (`SheetKernel.xtwistZ_eq_sheet`, `TorusLattice.boxZ_eq_gZ`), so `ω_k` is the difference of two
`wind`s, with positivity of the twisted cyclic integrals from `gtwHeat_Zc_pos`.

**Route.** No door's proof uses it, and no other module uses its theorems. It assumes the predicates
`SheetPurity.WeightBelow` and `SheetPurity.SheetWeightBelow` and concludes `ω_k ≤ 0`, which is not a statement of the
graph; the docstring relates it to the sheet's input of `SheetKernel.FamilyVortexTwists` (`twistDefect_le_of_nonpos`).

**Status.** Route status: not on a route. What it does not do: `WeightBelow` is not proved for the Wilson kernels. It is
the twisted sector's smaller excited weight along the sheet, the rh mechanism in trace form, tested on the exact `ℤ₂`
tori, not derived. The docstring records that `ω ≤ 0` is not true without a hypothesis (it fails at and past the
transition, and at sheet length `L = 1` even at strong coupling), that the spectral form level by level is false past
the first level, and that the condition is on the quadrature spectra, the kernel's own top eigenvalue not being defined
in this library.

### `SheetArea.lean`: `ω ≤ 0` is the twisted kernel contracting the areas of two copies at least as much

**Kind.** Theorem (main ones: `defect_le_iff_area_le`, `twistDefect_two_nonpos_iff`, `twistDefect_nonpos_iff_purity`,
`wb_two_le_iff_area`); Reading (item (x) of Chapter 5 §5.5.5, with Deligne's theorem as its analogue).

**What it proves.** Tom: "Yes, write it". Two copies of a system along a period `n`, with the swap of the copies, have
trace `Z(n)²` without the swap and `Z(2n)` with it (`EvenOddTrace`); the even and odd parts are
`E = (Z(n)² + Z(2n))/2` and `O = (Z(n)² − Z(2n))/2`, and the odd part is the trace on the antisymmetric tensors, the
areas. `evenPair`, `oddPair`, `evenPair_spectrum`, `oddPair_spectrum`. `oddPair_div_evenPair`: `O/E = (u − 1)/(u + 1)`,
`u = Z(n)²/Z(2n)`. **`defect_le_iff_area_le`**: for two pairs of positive traces, the doubling defect of one is at most
that of the other exactly when its fraction on the areas is. **`twistDefect_two_nonpos_iff`**: for the twist `z^k`,
`ω_k ≤ 0` ⟺ `O_k/E_k ≤ O/E`. `twistDefect_nonpos_iff_purity`: for any `b`, `ω_k ≤ 0` ⟺
`Z(x′)/Z(x)^b ≤ Z_k(x′)/Z_k(x)^b`, the twisted torus at least as pure under the cyclic shift of `b` copies.
`wb_two_le_iff_area`: the same equivalence for finite spectra.

**The proof, in words.** `oddPair_div_evenPair` is field algebra; `ratio_le_iff` shows that `u ↦ (u − 1)/(u + 1)` is
increasing for `u > 0`; and the doubling defect is `log u`, so `defect_le_iff_area_le` is monotonicity of the logarithm.
`twistDefect_two_nonpos_iff` unfolds `twistDefect` at `b = 2` and applies `defect_le_iff_area_le` to the twisted and the
untwisted pairs (positivity from `VortexBlock.boxZ_pos`, `xtwistZ_pos`). The purity form takes logarithms of the two
ratios. The finite-spectrum form reads `evenTr`, `oddTr` as `evenPair`, `oddPair`.

**Route.** No door's proof uses it, no other module uses its theorems, and it assumes and concludes no closed statement
or predicate of the graph: its theorems are equivalences between inequalities of traces.

**Status.** Route status: not on a route. What it does not do: it proves no side of the equivalence for the Wilson
kernels. On the exact `ℤ₂` tori the right side holds sector by sector in both phases and fails at sheet length `1` and
past the transition (tests). The docstring reads it as the thesis's item (x) of Chapter 5 §5.5.5, "no twisted sector
softens before the untwisted one", whose analogue there is Deligne's theorem; for the Wilson transfer kernels no such
theorem is here.

### `SheetColour.lean`: The exchange of the sheet's colour

**Kind.** Theorem (main ones: `exchange_iff`, `colourExchange_identity`, `colourExchange_iff`, `xtwistZ_colour_eq`,
`colourExchangeAt_iff`, `sheetColourExchange_iff`); Conjecture (`ColourExchangeAt`, `SheetColourExchange` for the Wilson
kernels, open); Reading (the colours as the Miller planes, the exchange as the Fano line).

**What it proves.** Tom: "we have colour on the miller planes so that is what is being exchanged"; "Write it in Lean".
The sheet's colour is the twist in the twist's own plane `(i, a)`; a colour `c` is the twist in a plane `(c, j)` containing
the sheet's direction `j`; their exchange is the Fano line through the sheet's colour,
`Z(sheet) · Z(c) ≤ Z(sheet + c) · Z`. **`exchange_iff`**: in even and odd traces,
`(Q₊ + Q₋)(P₊ − P₋) ≤ (Q₊ − Q₋)(P₊ + P₋)` ⟺ `Q₋ P₊ ≤ Q₊ P₋`. `chi_two_one`, `twTrace_zero_eq`, `twTrace_one_eq`;
**`colourExchange_identity`**, **`colourExchange_iff`**: for two kernels with one twist of order two,
`tr(κT′) tr(T) − tr(T′) tr(κT) = 2 (Z′₀ Z₁ − Z′₁ Z₀)`. `mulTwist`, **`ColourExchangeAt`**, **`SheetColourExchange`**.
`gtwPotential_sheet`, `xtwEnergy_colour`, `xtwBare_colour`, **`xtwistZ_colour_eq`**: cut along `j`, the torus with both
colours is the twisted trace of the sheet kernel `gtwHeat` with the centre twist of `c`. **`colourExchangeAt_iff`**,
**`sheetColourExchange_iff`**: for central `z` with `z² = 1`, the exchange holds exactly when the twisted sheet kernel
carries relatively less weight than `gheat` in the odd sector of `c`, `Z′₁ Z₀ ≤ Z′₀ Z₁`.

**The proof, in words.** `exchange_iff` is the identity `exchange_identity` (a `ring`). `chi_two_one` evaluates the
character of `ZMod 2` at `1` from `sum_chi_neg`, with the finite facts about `ZMod 2` by `decide`. With it, the trace
without the twist is the even sector plus the odd one and with the twist the even minus the odd
(`twTrace_zero_eq`, `twTrace_one_eq`, from `twTrace_eq_sum_flux`), and `colourExchange_identity` is algebra. On the
torus, cut along `j`: the sheet's colour sits in the potential of every slice (`SheetKernel.xsheetTwist_spatialFace`,
`xsheetTwist_timely`), and the colour `c` on the step from `−1` to `0` as a twist of the later slice
(`TorusTwist.xtwCost_timely`); a central twist leaves the twisted potential unchanged (`gtwPotential_sheet`). So
`xtwEnergy_colour` and `xtwBare_colour` hold, and `xtwistZ_colour_eq` is `FluxSectors.integral_circle_twisted` with one
twisted step. `colourExchangeAt_iff` writes the four partition functions of `ColourExchangeAt` as twisted traces of
`gtwHeat` and `gheat` under the centre twists of `c` (`xtwistZ_colour_eq`, `TorusTwist.xtwistZ_eq_twTrace`,
`SheetKernel.xtwistZ_eq_sheet`, `TorusLattice.boxZ_eq_gZ`) and applies `colourExchange_iff`.

**Route.** No door's proof uses it and no theorem of another module uses it; `dag/ROUTES.md` lists `TwistFano` as
building on it, also on no route. Its equivalences have the predicates `SheetColour.ColourExchangeAt` and
`SheetColour.SheetColourExchange` on their left side (`colourExchangeAt_iff`, `sheetColourExchange_iff`); neither is
joined to a closed statement.

**Status.** Route status: not on a route. What it does not do: it proves no side of the equivalence for the Wilson
kernels; the exchange of the sheet's colour is the stated open input, in the sector form for the sheet kernels, tested
and not derived (in `scratch_vortex_letter/` the lines through the sheet's colour hold in every exact case tried, and
positivity with the symmetries does not force any line). It is not joined to the item (x) of `SheetArea.lean`, which
compares sheet lengths `L` and `2L` where the exchange compares sectors at one length.

## The coarse plaquette, the Fano plane and the spheres (2026-11-18)

These eleven modules take the coarse plaquette of the half-step by `1 + i + j` (twelve links, seven plaquettes in a
smallest closed set: `SpatialClosedSet`, `CoarseLoopPairs`) from three sides and join them by one computation.
`PlaquetteAngle.lean` reads the submission's plaquette letter as the angle of a curve, gives the coarse plaquette two
areas of one bivector (Euclidean `qⁿ`, lattice seven for `1 + i + j`), and states the area law for coarse loops with
two doors to the terminal; `CoarseSpans.lean`, on it, proves on their torus that the coarse loop vanishes at strong
coupling to the order of its lattice area. `CoarseFano.lean` finds the Fano plane, its `[7, 4, 3]` code and seven
octonion units on the seven plaquettes of one surface, and `ClosedSeven.lean` finds every closed set of seven on the
loop (nineteen) and shows each is such a Fano surface and, with the loop, a sphere; `SevenTerm.lean` makes the term
of order seven through the potential `D` a sum over those nineteen. The sphere chain `LinkFusion` → `SphereFusion` →
`SphereRun` → `SphereCerts`, with `SphereValue` and `SphereOrient`, integrates one sphere: one Haar link at a time by
fusion or splitting, a kernel-checked run per sphere, and the orientations the centre kills; `SevenNonzero.lean`,
which imports `SevenTerm`, `SphereValue` and `SphereOrient`, puts the pieces together into the coefficient. Only
`PlaquetteAngle` is on a route, and nothing here is a step on `WordLossContraction`.

### `PlaquetteAngle.lean`: The plaquette's angle: the letter, the curve, the corner, and the coupling of the class walk

**Kind.** Theorem (main ones: `block_gap`, `curve_ratio_sq_le_kappa`, `euclidArea_sq`, `normSq_pow_le_latticeArea`,
`coarseSmall_of_area`, `areaClassInput_of_coarse`, and the doors `jointExistenceWithGap_of_area`,
`jointExistenceWithGap_of_coarseArea`); Computation (`latticeArea_table`, `coarseWalk_closed_α₃`,
`length_coarseWalk_α₃`); Identification (`block_sub_curve`, `coarseWord_α₃`, `coarseWalk_two`,
`familyWilsonArea_iff_letter`, proved); Conjecture (`AreaClassInput`, `FamilyCoarseAreaAll`, `CoarseClassInput`,
`FamilyCoarseArea`, open); Reading (the plaquette weight as a function of the angle of its holonomy, and the
triangle's corner as that rotation: Tom's; `ladder_of_corner` takes the corner as a hypothesis).

Tom, on the triangle Lean and the class model of `ClassClock.lean`: "connect this and solve"; on the two areas of a
coarse plaquette, "could be the same thing check"; on the area law for the coarse loop, "Yes, state it"; and "connect
it to the class route and the door". The reading that the plaquette weight is a function of the angle of the
plaquette's holonomy, and that the triangle's corner is that rotation, is Tom's; the file proves statements about one
number, `LatticeLetter.letter G β`, and states two open inputs.

**What it proves.**

- *The letter as the curve's angle.* `letterAngle G β = arccos (letter G β)`; `cos_letterAngle`: its cosine is the
  letter; `flipFraction_eq_sin_sq`: the flip fraction is `sin²(θ/2)`. `curve_le`, `abs_curve_le`: the curve trace
  `2√q · letter` lies in `[−2√q, 2√q]` for every `β ≥ 0` and every `q`. **`block_sub_curve`**:
  `(q + 1) − 2√q · letter = LadderGap.rotEnergy q (letterAngle G β)`; **`block_gap`**: at least `(√q − 1)²` at every
  coupling; **`block_sub_curve_eq_cusp_add`**: it is `(√q − 1)² + 4√q · flipFraction`. **`curve_ratio_sq_le`**,
  `curve_ratio_sq_le_kappa`: `(2√q · letter/(q + 1))² ≤ 4q/(q + 1)² = F.kappa`, and `kappa_eq_ratio_sq` writes
  `F.kappa` as that square. `ladder_of_corner`: if the angle is `π/n`, then `4 · letter² = LadderGap.ladderS n`.
- *The area letter.* `areaLetter ℓ A = (ℓ⁴)^A`; `areaLetter_one`, `areaLetter_mul`, `areaLetter_nonneg`,
  `areaLetter_anti`; **`areaLetter_tendsto_zero`**: for `|ℓ| < 1`, `q ≥ 2`, `areaLetter ℓ (q^k) → 0`.
- *The two areas.* **`euclidArea_sq`**: the squares of the six projected areas of the coarse plaquette after `n`
  half-steps by `a` add to `N(a)^{2n}`, for every quaternion and plane. `latticeArea` adds their absolute values;
  **`normSq_pow_le_latticeArea`**: it is at least `N(a)ⁿ`. `latticeArea_α₃`: seven for `1 + i + j`;
  `latticeArea_table`: `2, 4, 4, 4, 4, 2` for `1 + i`, `5, 9, 9, 9, 9, 5` for `2 + i`, eight for `1 + i + j + k`.
  **`latticeArea_le_closed`**, `surface_card_eq_latticeArea`: for `1 + i + j` every closed set on the coarse loop has
  at least `latticeArea` plaquettes and the surface of `CoarseLoopPairs` has exactly that many.
  **`coarse_areaLetter_le`**, `coarse_areaLetter_tendsto_zero`.
- *The area law on their lattice.* `tensionLetter σ a = e^{−σa²/4}`; **`exp_area_eq_areaLetter`**;
  **`familyWilsonArea_iff_letter`**: `WilsonAreaLaw.FamilyWilsonArea` says every rectangle is at most `K` times its
  area letter. `tensionLetter_mem`, **`tensionLetter_tendsto`** (to `1` as `a → 0`), `block_gap_of_le_one`,
  **`tension_block_gap`**.
- *The coarse loop as a walk.* `coarseWord`, `coarseWalk`, `walkWilson`, `wilsonRect_eq_walkWilson`;
  **`coarseWord_α₃`** (it is `CoarseLoopPairs.steps`), `length_coarseWalk_α₃` (twelve), `coarseWalk_closed_α₃`,
  **`coarseWalk_two`** (the scalar half-step by `2` gives `TomboulisYaffe.rectWalk` of the `2 × 2` square).
  **`FamilyCoarseArea`** (open): along the family every coarse Wilson loop shorter than the side is at most
  `K e^{−σa²·latticeArea}`; `FamilyCoarseEuclidArea`, **`familyCoarseEuclidArea_of_lattice`**.
- *The class rate and the doors.* `linkTerm G β = 1 − e^{−2β}/linkZ β`; `linkZ_zero`, `linkTerm_zero`,
  **`rate_eq_kappa_iff`**, `rate_zero`, **`decayRate_eq_of_link`** (the decay rate is `−½ log max(F.kappa, ½)`).
  **`AreaClassInput`** (open), `classBlockInput_of_area`, **`jointExistenceWithGap_of_area`**, `area_rate`.
  `areaLetter_tension`, `CoarseSmall`, **`coarseSmall_of_area`**, `FamilyCoarseAreaAll` (open),
  **`CoarseClassInput`** (open), **`areaClassInput_of_coarse`**, **`jointExistenceWithGap_of_coarseArea`**.

**The proof, in words.**

1. *Angle and block.* `letter_mem` puts the letter in `[−1, 1]` for `β ≥ 0`, so `Real.cos_arccos` gives
   `cos_letterAngle`, and `LetterFlip.flip_fraction_real_angle` turns `(1 − cos θ)/2` into `sin²(θ/2)`.
   `block_sub_curve` is the definition of `rotEnergy` after that rewrite, and `block_gap` is
   `LadderGap.gap_le_rotEnergy` (`cos θ ≤ 1`). `block_sub_curve_eq_cusp_add` is algebra with
   `flipFraction = (1 − letter)/2` and `(√q)² = q`. `curve_ratio_sq_le` uses `letter² ≤ 1` and `(2√q)² = 4q`, then
   divides by `(q + 1)²`. `ladder_of_corner` takes the corner as a hypothesis, `letterAngle G β = π/n`.
2. *Area letter.* `|ℓ⁴| < 1`, so its powers tend to `0`; composed with `q^k → ∞` this is
   `areaLetter_tendsto_zero`. With `0 ≤ ℓ⁴ ≤ 1` the powers decrease, `areaLetter_anti`.
3. *Two areas.* `lagrange` (the four-dimensional Lagrange identity) and `dot_mul` (multiplication by `a` scales
   inner products by `N(a)`) are ring identities on components. By induction on `n` with `HalfBlock.normSq_mul`,
   the two sides `side a n μ`, `side a n ν` have norm `N(a)ⁿ` and stay orthogonal (`normSq_side`, `dot_side`), so
   Lagrange gives `euclidArea_sq`. `sum_sq_le_sq_sum` (`Σ x² ≤ (Σ x)²` for `x ≥ 0`, by `nlinarith`) then gives
   `(N(a)ⁿ)² ≤ latticeArea²`, hence `normSq_pow_le_latticeArea`. `latticeArea_α₃` is `CoarseLoopPairs.area_seven`;
   `latticeArea_table` is a kernel computation (`decide +kernel`); `latticeArea_le_closed` is
   `SpatialClosedSet.seven_le_card`, `surface_card_eq_latticeArea` is `CoarseLoopPairs.surface_card`.
   `coarse_areaLetter_le` is `areaLetter_anti` on the inequality of areas, and `coarse_areaLetter_tendsto_zero`
   squeezes between `0` and `areaLetter ℓ (qⁿ)`.
4. *Area law.* `exp_area_eq_areaLetter` and `areaLetter_tension` are exponent arithmetic;
   `familyWilsonArea_iff_letter` unfolds `FamilyWilsonArea` and rewrites with it. `tensionLetter_tendsto` is
   continuity at `0`; `tension_block_gap` is `block_gap_of_le_one`, since `e^{−σa²/4} ≤ 1`. The walk facts
   (`coarseWord_α₃`, `coarseWalk_two`, closure, length) are checked by `rfl` or by the kernel.
   `familyCoarseEuclidArea_of_lattice` multiplies `coarse_areaLetter_le` by `K` (`abs_tensionLetter_le`).
5. *Rate.* `ClassClock.rate` is a `max`, so `rate_eq_kappa_iff` is `max_eq_left_iff`; `decayRate_eq_of_link`
   rewrites with it. At `β = 0` the link weight is one and the link term is `0`.
6. *Doors.* `classBlockInput_of_area` forgets the condition on the coupling and returns a
   `ClassClock.ClassBlockModel`, and `jointExistenceWithGap_of_area` is `jointExistenceWithGap_of_classBlock` on it
   (that door goes through uniform clustering, `constructedUniformClustering_of_classBlock`). `coarseSmall_of_area`
   takes `A₀ = log(K/ε)/σ`: beyond it `K e^{−σa²L} ≤ K e^{−log(K/ε)} = ε`. `areaClassInput_of_coarse` takes
   `ε = F.kappa > 0`: `FamilyCoarseAreaAll` makes the coarse loops `CoarseSmall` at that `ε`, and
   `CoarseClassInput` then returns a model with link term squared at most `F.kappa`, which is `AreaClassInput`.

**Route.** `dag/ROUTES.md` lists two doors here: `jointExistenceWithGap_of_area`, which assumes `AreaClassInput`, and
`jointExistenceWithGap_of_coarseArea`, which assumes `CoarseClassInput` and `FamilyCoarseAreaAll`; the kernel reports
`Classical.choice`, `Quot.sound`, `propext` for both. The chain of closed statements is `FamilyCoarseAreaAll` and
`CoarseClassInput` ⟹ `AreaClassInput` (`areaClassInput_of_coarse`, through the predicate arrow
`PlaquetteAngle.FamilyCoarseArea` ⟹ `PlaquetteAngle.CoarseSmall`, `coarseSmall_of_area`) ⟹ `ClassBlockInput`
(`classBlockInput_of_area`) ⟹ `ConstructedUniformClustering` (`constructedUniformClustering_of_classBlock`) ⟹
`JointExistenceWithGap` (`jointExistenceWithGap_of_uniformClustering`); `jointExistenceWithGap_of_area` is
`classBlockInput_of_area` followed by `jointExistenceWithGap_of_classBlock`, and `jointExistenceWithGap_of_coarseArea`
is `areaClassInput_of_coarse` followed by `jointExistenceWithGap_of_area` (`dag/graph.jsonl`, `deps`). Every statement
on the chain has status hypothesis (`FamilyCoarseAreaAll`, `CoarseClassInput`, `AreaClassInput`, `ClassBlockInput`,
`ConstructedUniformClustering`), and `JointExistenceWithGap` has status from the sorry. The doors use six theorems of
this file (`areaLetter_tension`, `coarseSmall_of_area`, `areaClassInput_of_coarse`, `classBlockInput_of_area` and the
two doors); the angle, the block gap, the two areas and the walk facts are used by no door, and the arrow
`FamilyCoarseArea` ⟹ `FamilyCoarseEuclidArea` (`familyCoarseEuclidArea_of_lattice`) is off the chain.

**Status.** Route status: door(s): `jointExistenceWithGap_of_area`, `jointExistenceWithGap_of_coarseArea`.
`jointExistenceWithGap_of_area` proves the terminal from `AreaClassInput`, and
`jointExistenceWithGap_of_coarseArea` from `FamilyCoarseAreaAll` and `CoarseClassInput`; all three are open, so the
terminal is not proved here. What is not here: the area statement on their lattice (that the half-step carries the
letter `ℓ⁴` to `(ℓ⁴)^7` on the coarse plaquette; no coarse law is defined, and `areaLetter` is a number, not a Wilson
loop); `FamilyCoarseArea` is not derived from `FamilyWilsonArea` or `VortexDecay.VortexArea`, which are about
rectangles in one plane, while the coarse loop of `1 + i + j` projects on all six; `CoarseClassInput` still contains
the model (the bounds `proj`, `cond` of the descent by the class walk are as open as in `ClassBlockInput`), and
reading the model's coupling where the coarse loops are small is the renormalisation step, not proved;
`AreaClassInput` is stronger than `ClassBlockInput`, not the converse; the smallest closed set equals the lattice area
here for `1 + i + j` only (false for `1 + i + j + k`, by `HalfStepPairs`' script); the ratio of eigenvalues with the
potential is unchanged; `block_gap` and `curve_ratio_sq_le` say nothing about the spectrum of the transfer step. The
docstring also lists the seventh order of the coarse plaquette's mean as not proved nonzero; that is done since in
`SevenNonzero.lean`, in the Haar kinetic law (`coarse_loop_seven_su`, `coarse_loop_seven_su2`).

### `CoarseSpans.lean`: The coarse plaquette's loop needs seven plaquettes: `Spans` on their torus

**Kind.** Theorem (main ones: `plaqCoboundary_stripP`, `linkPairing_coarseSteps`, `spans_coarse`,
`norm_integral_wilsonLoop_coarse_le`); Computation (`cert_pair`, `cert_disj`, `loopN_bound`, `length_loopN`, on the
certificate table `cert`).

Tom: "Yes, strong coupling"; "is spans already done?"; "Prove Spans". `WilsonSelection.lean` reduces the order of
vanishing of a Wilson loop at strong coupling, on the submission's lattice, to `Spans ω γ A`: every family of fewer
than `A` plaquettes is missed by the coboundary of some integer function `k` on the links with `ω ^ ⟨k, γ⟩ ≠ 1`.
`RectangleSpans.lean` proves it for the planar rectangle; this file proves it for the coarse loop of `1 + i + j`.

**What it proves.** `loopN k`, `coarseSteps l k`: the coarse loop of `PlaquetteAngle.coarseWalk` laid out from the
base `(2, 2, 2, 2)`, every coordinate at most six (`loopN_bound`), twelve steps (`length_loopN`), as steps of their
lattice. **`plaqCoboundary_stripP`**: the coboundary of a strip vanishes off its two ends. **`linkPairing_coarseSteps`**:
on a torus of side at least eight the pairing of a strip with the loop is the computation `pairN`.
**`spans_coarse`**: `Spans ω (coarseSteps l k) 7` for `ω ≠ 1`, `8 ≤ l`, in each of the six planes;
`spans_coarse_latticeArea`: the order is `PlaquetteAngle.latticeArea`. **`norm_integral_wilsonLoop_coarse_le`**: for a
gauge group with a scalar `z = ω · 1`, `ω ≠ 1`, and every real `β`, `‖∫ W_coarse e^{−βE}‖ ≤ (2|β|P)^7 e^{2|β|P}`, `P`
the number of plaquettes.

**The proof, in words.** A strip `stripP l μ ν a h d` is one on the links along `μ` at `x_μ = a` with
`h < x_ν ≤ d`. Its coboundary on a plaquette is a case analysis on the plaquette's plane, with `ZMod` arithmetic; the
condition `d + 1 < l` rules out the wrap round the torus, and only plaquettes in the plane `(μ, ν)` at `x_μ = a`,
`x_ν ∈ {h, d}` (`InSupp`) can see it. The pairing of a step of the loop with a strip reduces, on coordinates below
the side, to `stripN` (`stepPairing_toStep`, `linkPairing_map_toStep`). The certificate `cert` lists seven strips for
each plane (found by `scratch_plaquette_angle/strips.py`); the kernel checks that each pairs to `±1` with its loop
(`cert_pair`) and that their supports are pairwise disjoint (`cert_disj`, `inSupp_disjoint`). In `spans_coarse`, given
`n < 7` plaquettes, suppose every strip is met by one of them; choosing one for each strip gives a map from seven
strips to `n` plaquettes, injective because the supports are disjoint, which cannot exist. So some strip is missed by
every plaquette of the family, its pairing is `±1`, and `ω^{±1} ≠ 1`. The bound is
`WilsonSelection.norm_integral_wilsonLoop_mul_exp_le` with this `Spans`: the energy's powers below seven pair to zero
with the loop (the selection rule under the twist by the scalar), and the rest of the exponential series is bounded.

**Route.** No door's proof uses a theorem of this module (`dag/ROUTES.md`, "Proved, on no route to the terminal": 15
theorems, 2 end results). In `dag/graph.jsonl` it proves the predicate `Spans` (`spans_coarse`,
`spans_coarse_latticeArea`), takes `IsScalar` as a hypothesis (`norm_integral_wilsonLoop_coarse_le`), and uses its own
`InSupp` and `DisjN` (`plaqCoboundary_stripP`, `cert_disj`, `inSupp_disjoint`). The nearest statement on a route that
the docstring names is `PlaquetteAngle.FamilyCoarseArea`, the predicate inside the open input `FamilyCoarseAreaAll` of
the door `jointExistenceWithGap_of_coarseArea`; this module is not that statement (strong coupling, a constant that
grows with the volume).

**Status.** Route status: not on a route. What is not here: a constant uniform in the volume (the constant contains
`P`; the cluster expansion of the loop is not done), so this is not `PlaquetteAngle.FamilyCoarseArea` at strong
coupling and does not reach the family's coupling (`β > 6.5·10⁵`); the division by the partition function; other
half-steps, more steps, other base points; that the Wilson loops of `coarseSteps` and of `coarseWalk` (read by
`YM.Lattice.travel`) agree.

### `CoarseFano.lean`: The coarse plaquette is the Fano plane

**Kind.** Computation (main ones: `surface_fano`, `doubled_plane`, `surface_lines_mul`, `line_quaternion`,
`line_assoc`, `not_assoc_off_line`, `unitOf_e8`, `line_iso`, `q8_design`, `q8_spin_two`); Identification
(`surface_eq_thesisFano`, `surface_code`, `surface_code_eq_hamming_puncture`, `dbl_area`, `points_eq_latticeArea`,
proved); Theorem (`points_eq_spans`, from `CoarseSpans`). That two plaquettes are the Fano plane began as Tom's
reading (2026-11-16, "two plaquettes is the Fano plane"); here it is a theorem (`surface_eq_thesisFano`).

Tom: "yes the plaqueet is the fano structure I keep telling you that!"; "yes and we have e8 and s3 and the s7"; "now
connect it to the transfer kernel". That the coarse plaquette is the Fano structure is Tom's reading. What is
proved: the six coordinate planes of `ℤ⁴` are the six edges of the complete graph on the four axes, and with one
more point the four triangles and the three perfect matchings are the seven lines of a Fano plane; the seven
plaquettes of the surface of `CoarseLoopPairs`, with lines defined from their planes, carry exactly that.

**What it proves.** `surface_length` (seven plaquettes); `dbl`, `dbl_area` (the plane of projected area two of
`ProjectedAreas.seven_is_six_and_one`); **`doubled_plane`**: that plane carries two plaquettes, every other plane
one. `triLines`, `matchLines`, `surfaceLines`; **`surface_fano`**: seven lines of three, two plaquettes on exactly one
line. `label`, `label_nodup`, **`surface_eq_thesisFano`**: the labelling carries the lines to `E8Names.thesisFano`.
**`surface_code`**: the code of the lines is `E8Names.thesisCode`, the `[7, 4, 3]` code;
**`surface_code_eq_hamming_puncture`**: it is the appendix's `[8, 4, 4]` code of `E₈` with the axis `0` deleted.
`points_eq_latticeArea`, `points_eq_spans`; `line_card_eq_normSq` (three points per line, the norm of `1 + i + j`).
The octonions: `tau`, **`tau_lines`**, `unitOf`, `unitOf_normSq` (on `S⁷`), **`unitOf_extra`** (the extra plaquette
is the doubling unit `ℓ`), **`surface_lines_mul`** (two plaquettes of a line multiply, up to sign, to the third),
**`line_quaternion`**, **`line_assoc`**, **`not_assoc_off_line`**, `e8Roots_spec`, `e8Roots_norm`,
**`unitOf_e8`** (twice each unit is one of the 240 roots of `E₈`). The lines as one-link steps of the transfer
kernel: **`line_iso`** (each line is `Q₈`),
`q8_eq_stdQ8`, `q8_units`, **`q8_design`** (the average over `Q₈` kills spins `1/2`, `1`, `3/2`),
**`q8_spin_two`** (at spin `2` it is `2⁴ · 8` times a projection of rank two).

**The proof, in words.** Almost every statement is a finite check run by the kernel (`decide +kernel`) on the lists
of `CoarseLoopPairs.surface`, the planes, the labels and the integer octonions of `E8Block`. The units are assigned
through the labelling: `unitOf k i = NormTwo.unitO (tau (label k i))`, so `unitOf_extra` and the product theorems
check that this chosen labelling makes the lines the octonion products. `surface_code_eq_hamming_puncture` composes
`surface_code` with `E8Names.hamming_puncture`. `points_eq_latticeArea` rewrites with `PlaquetteAngle.latticeArea_α₃`,
and `points_eq_spans` is `CoarseSpans.spans_coarse_latticeArea`. `q8_design` and `q8_spin_two` compute the spin
`n/2` matrices of `Q₈` as Hurwitz quaternions (`HalfStepOperators.symMat`) and add them.

**Route.** No door's proof uses a theorem of this module (`dag/ROUTES.md`, "Proved, on no route to the terminal": 27
theorems, 23 end results). In `dag/graph.jsonl` its only statement-headed conclusion is the predicate `Spans`
(`points_eq_spans`, from `CoarseSpans.spans_coarse_latticeArea`), and its only statement-headed hypothesis is its own
`IsExtra` (`unitOf_extra`). Its docstring names no statement on a route; the transfer kernel it compares the lines with
(`heat = D · kin · D`) is the submission's, and the docstring says nothing here is on `WordLossContraction`.

**Status.** Route status: not on a route. What is not here: that the lines are seen by the geometry of the surface
(they are defined from the planes; the plaquettes of a line meet at a common site on two to five of the seven lines,
by `scratch_plaquette_angle/fano_check.py`; which plaquette of the doubled plane is the extra point is a choice); the
rest of the transfer kernel (the lines' weight is not the Wilson weight, and `Q₈` is not central, so the step acts by
projections, not one letter per spin); `ℓ` as the kernel's step from one leaf to the next; Golay and Leech. The
docstring also lists the order-seven coefficient through `D` over every closed set of seven; that enumeration and
that coefficient are in `ClosedSeven.lean`, `SevenTerm.lean` and `SevenNonzero.lean`. The equality of three points
per line with the Euclidean area three is recorded; no map takes one to the other.

### `ClosedSeven.lean`: Every closed set of seven on the coarse loop is a Fano surface

**Kind.** Theorem (main ones: `allClosed_complete`, `closed_seven_eq`, `closed_seven_fano`); Computation
(`searched7_0` … `searched7_5`, `closedSeven_length`, `closedSeven_sphere`); Identification (`closedSeven_fano`, each
closed set of seven carries `E8Names.thesisFano`, proved by the kernel).

Tom, on joining the Fano plane to the transfer kernel through `D`: "Yes, the D term". Through the plaquette couplings
in the Haar kinetic law, a word moves only through the closed sets on it (`SpatialClosedSet.integral_prod_mul_sub`),
so the term of order seven of the coarse plaquette is a sum over the closed sets of exactly seven. This file finds
them all.

**What it proves.** `allClosed A cap n P`: the search of `SpatialClosedSet.noClosed`, collecting instead of refusing.
**`allClosed_complete`**: every set closed on `A` that contains `P` and has at most `P.length + n` plaquettes
contains one of its lists. `closedSeven k`, `Searched7`, `searched7`: each list found is closed, has seven different
plaquettes, one in each coordinate plane and two in the plane `CoarseFano.dbl k`. `closedSeven_length`: two, two,
three, five, two and five in the six planes. **`closed_seven_eq`**: every set of seven plaquettes closed on the coarse
loop is one of them; `closedOn_closedSeven`: each is closed. **`closedSeven_fano`**, `closed_seven_fano`: each carries
`E8Names.thesisFano` by the labelling of `CoarseFano`. **`closedSeven_sphere`**: each, with the loop, is a sphere:
every link lies on exactly two of the eight loops, and `V − E + F = 2`.

**The proof, in words.** `allClosed_complete` is by induction on the depth. At depth zero, if `P` has a deficient link
(a free link of one of its plaquettes, or a link of the loop not yet covered), a closed `C ⊇ P` contains a plaquette
on that link not in `P` (`SpatialClosedSet.exists_new_face`), so `C` is too large. At depth `n + 1`, the pruning
cannot cut `C` off: by `uncov_length_le` the uncovered links of the loop are at most `cap` times the plaquettes of
`C` still to add (`capOK` checks the cap of links per plaquette). If `P` has no deficient link it is returned;
otherwise `exists_new_face` gives a plaquette of `C` around that link, outside `P`, and the induction runs on it. For
`closed_seven_eq`, the search from the empty list to depth seven returns some `Q ⊆ C`; `Q` has seven different
plaquettes (`Searched7`), so its finset is `C` by cardinality. `Searched7`, `closedSeven_length`, `closedSeven_fano` and
`closedSeven_sphere` are kernel computations (`decide +kernel`), one lemma per plane for `Searched7`.

**Route.** No door's proof uses a theorem of this module (`dag/ROUTES.md`, "Proved, on no route to the terminal": 14
theorems, 4 end results). In `dag/graph.jsonl` it proves the predicate `SpatialClosedSet.ClosedOn`
(`closedOn_closedSeven`) and its own `Searched7` (`searched7`, `searched7_0` … `searched7_5`), and takes `ClosedOn` as a
hypothesis (`closed_seven_eq`, `closed_seven_fano`). Its docstring names no statement on a route.

**Status.** Route status: not on a route. What is not here: the coefficient of order seven and that it is not zero
(since in `SevenTerm.lean` and `SevenNonzero.lean`); the Haar kinetic law (zero temporal coupling) only, as in
`SpatialClosedSet`; one half-step, `1 + i + j`.

### `SevenTerm.lean`: The term of order seven through `D`: the sum over the Fano surfaces

**Kind.** Theorem (main ones: `abs_tilt_sub_term_le`, `termA_eq_closed`, `coarse_seven_term`, `coarse_term_fano`).

Tom: "Yes, the coefficient". `SpatialClosedSet.abs_tilt_haar_sub_le` bounds how far the tilted Haar mean of a word
moves when every closed set on it has at least `k` plaquettes. This file gives the term of order `k` itself.

**What it proves.** `termA G v π φ γ k`: the sum over the sets `S` of `k` plaquettes of
`∫ (∏_{p ∈ S} v_p(hol π_p)) (φ(hol γ) − ∫ φ)`. **`abs_tilt_sub_term_le`**: if every closed set has at least `k`
plaquettes, then for `|s| ≤ 1`, `|s| M ≤ 2`, with `n` plaquettes,
`|⟨φ(hol γ)⟩_s − ∫ φ − (−s/2)^k · termA| ≤ 2 Mφ ((1 + a + b)ⁿ + (1 + M)ⁿ (nM/2) e^{nM/2}) e^{nM/2} |s|^{k+1}`, with
`a = (M/2) e^{M/2}`, `b = M²/4`. **`termA_eq_closed`**: only the closed sets of `k` plaquettes contribute.
**`coarse_seven_term`**: for the coarse loop of `1 + i + j` in a finite region, the term of order seven is
`(−s/2)⁷ termA` up to `K |s|⁸`. **`coarse_term_fano`**: every set of seven plaquettes whose integral is not zero is one
of the nineteen of `ClosedSeven.closedSeven`, each a Fano surface.

**The proof, in words.** For `abs_tilt_sub_term_le`: the weight is `e^{−sV/2} = ∏_p (1 + f_p) = Σ_S ∏_{p ∈ S} f_p`
with `f_p = e^{−s v_p/2} − 1`. Write `y_p = −s v_p/2`; then `|f_p| ≤ |s| a` and, by `|e^x − 1 − x| ≤ x²`
(`abs_exp_sub_one_sub_le'`, Mathlib's `Real.abs_exp_sub_one_sub_id_le`), `|f_p − y_p| ≤ s² b`. A set of fewer than
`k` plaquettes has no closed subset and integrates to zero against the centred word (`integral_prod_mul_sub`). For a
set of exactly `k`, `∏ y_p = (−s/2)^k ∏ v_p`, and `abs_prod_sub_prod_le` (expanding `∏ (y_p + r_p)` over the subsets
of the `r_p`) bounds the rest by `|s|^{k+1} (a + b)^k`. A set of more than `k` is at most `|s|^{k+1} (a + b)^{|S|}`.
Summed over the subsets this bounds the numerator less `(−s/2)^k termA` by `2 Mφ |s|^{k+1} (1 + a + b)ⁿ`; `termA` is
at most `2 Mφ (1 + M)ⁿ`; the denominator `D` is at least `e^{−nM/2}` and within `|s| (nM/2) e^{nM/2}` of one. The
identity `tilt − ∫φ − (−s/2)^k A = ((N − (−s/2)^k A) + (−s/2)^k A (1 − D))/D` puts them together. `termA_eq_closed`
and `coarse_term_fano` use `integral_prod_mul_sub` on a non-closed set of `k` (a closed subset would have to be the
whole set); `coarse_term_fano` then carries the set to `ℤ⁴` (`closedOn_region`) and applies
`ClosedSeven.closed_seven_eq`. `coarse_seven_term` is the general bound with `seven_le_card_region`.

**Route.** No door's proof uses a theorem of this module (`dag/ROUTES.md`, "Proved, on no route to the terminal": 7
theorems, 1 end result). In `dag/graph.jsonl` it takes the predicate `SpatialClosedSet.ClosedOn` as a hypothesis
(`abs_tilt_sub_term_le`, `termA_eq_closed`) and concludes no statement-headed predicate. Its docstring names no
statement on a route; the module it feeds, `SevenNonzero`, is also on no route.

**Status.** Route status: not on a route. What is not here: that the coefficient is not zero (in
`SevenNonzero.lean`); the constant `K` grows with the number of plaquettes; the Haar kinetic law only (zero temporal
coupling); one half-step.

### `LinkFusion.lean`: One link integrated out of two traces: the second moment, fusion and splitting

**Kind.** Theorem (main ones: `conjAvg_comm`, `second_moment`, `integral_entry_mul_entry`, `integral_trace_conj`,
`integral_trace_mul_trace`); Imported (`LatticeLetter.ScalarCommutant`, Schur's lemma, a hypothesis here; proved for
`SU(N)` elsewhere, `SpecialUnitary.scalarCommutant_suGauge`).

Tom, on the coefficient of order seven being carried by nineteen Fano spheres: "Yes, nonzero"; "Yes, build it".
Every link of such a sphere lies on exactly two of its eight loops, so its Haar integral needs the second moment of
the defining representation. The folder had the first moments only (`LatticeLetter.linkMatrix_eq`). This file proves
the second moment from the hypothesis `LatticeLetter.ScalarCommutant` (only the scalars commute with the defining
representation: Schur's lemma, taken as a hypothesis here).

**What it proves.** `avg F` (the Haar average entry by entry), `mul_avg`, `avg_mul`, `avg_mul_left`, `trace_avg`.
`conjAvg X = ∫ ρ(g) X ρ(g)⁻¹ dg`; **`conjAvg_comm`**: it commutes with the representation. **`second_moment`**:
`conjAvg X = (tr X / d) · 1`. **`integral_entry_mul_entry`**: `∫ ρ(g)_{ab} ρ(g⁻¹)_{ce} dg = [b = c ∧ a = e] / d`.
**`integral_trace_conj`** (splitting): `∫ tr(A ρ(g) B ρ(g)⁻¹) dg = tr A · tr B / d`. **`integral_trace_mul_trace`**
(fusion): `∫ tr(A ρ(g)) tr(ρ(g)⁻¹ B) dg = tr(A B) / d`.

**The proof, in words.** `conjAvg_comm`: multiplying the average by `ρ(h)` on the left and on the right moves inside
the integral (`mul_avg`, `avg_mul`), and left invariance of the Haar measure (`avg_mul_left`) replaces `g` by `h g`,
which turns one into the other. `second_moment`: by `ScalarCommutant` the average is `c · 1`; its trace is `tr X`,
because each `ρ(g) X ρ(g)⁻¹` has trace `tr X` (`ρ(g)* ρ(g) = 1`), so `c d = tr X`. `integral_entry_mul_entry` is the
second moment of the matrix unit at `(b, c)` read at the entry `(a, e)`. Splitting pulls `A` out of the average and
applies `second_moment` to `B`. Fusion expands both traces into entries, integrates each product of two entries by
`integral_entry_mul_entry`, and collapses the delta functions to `tr(A B) / d`.

**Route.** No door's proof uses a theorem of this module (`dag/ROUTES.md`, "Proved, on no route to the terminal": 15
theorems, 2 end results). In `dag/graph.jsonl` its four main theorems (`second_moment`, `integral_entry_mul_entry`,
`integral_trace_conj`, `integral_trace_mul_trace`) take the predicate `LatticeLetter.ScalarCommutant` as a hypothesis
and conclude no statement-headed predicate. Downstream, `dag/ROUTES.md` records `LatticeLetter.ScalarCommutant` ⟹
`SevenNonzero.SphereValueIs` (`SevenNonzero.sphereValueIs_center`, `SevenNonzero.sphereValueIs_self`), also on no
route; the docstring names no statement on a route.

**Status.** Route status: not on a route. What is not here: the integral of a link appearing twice with the same
orientation (`∫ ρ(g) ⊗ ρ(g)`), which the hypothesis does not fix (for `SU(N)`, `N ≥ 3`, the centre makes it zero:
`SphereValue.lean`); the product law over many links and the reduction of a sphere (`SphereFusion.lean`,
`SphereRun.lean`).

### `SphereFusion.lean`: One link integrated out of a product of traces, under the product law

**Kind.** Theorem (main ones: `integral_update`, `integral_fuse`, `integral_split`); Imported
(`LatticeLetter.ScalarCommutant`, a hypothesis here).

Tom: "Yes, build it" (step two of the nonzero coefficient of order seven). This file does the fusion and splitting
of `LinkFusion` inside the product law over all the links, for a product of traces of holonomies of words
(`WordHolonomy.hol`).

**What it proves.** **`integral_update`**: `∫ F = ∫ (∫ F(X with the link v set to g) dg) dX` for continuous complex
`F`. `trW w X = tr ρ(hol w X)`, `trW_rotate` (rotating a word keeps its trace), `prodTr`, `prodTr_update_of_ne`.
**`integral_fuse`**: a link once forward in `A ++ (e, +) :: B` and once backward in `C ++ (e, −) :: D`, and nowhere
else, joins the two words into `B ++ A ++ D ++ C`, with a factor `1/d`. **`integral_split`**: a link once each way in
`A ++ (e, +) :: B ++ (e, −) :: C`, and nowhere else, splits it into `C ++ A` and `B`, with a factor `1/d`.

**The proof, in words.** `integral_update`: resampling one link preserves the product measure
(`SliceTensor.measurePreserving_update`), so the integral is one over the product of the law and one Haar factor;
the integrand is continuous on a compact space, so Fubini (`integral_prod`) applies. In `integral_fuse` the link `e`
is integrated first. The other words do not contain it, so their traces are constant in it (`prodTr_update_of_ne`).
By cycling, `tr(A g B) = tr(B A g)` and `tr(C g⁻¹ D) = tr(g* D C)`, so `LinkFusion.integral_trace_mul_trace` gives
`tr(B A D C)/d`, which is `trW (B ++ A ++ D ++ C) / d`. In `integral_split`, `tr(A g B g⁻¹ C) = tr((C A)(g B g*))`,
and `LinkFusion.integral_trace_conj` gives `tr(C A) tr(B)/d`. Both rest on the hypothesis `ScalarCommutant`.

**Route.** No door's proof uses a theorem of this module (`dag/ROUTES.md`, "Proved, on no route to the terminal": 10
theorems, 0 end results: every one is used by another theorem of `YMGap/`). In `dag/graph.jsonl` `integral_fuse` and
`integral_split` take the predicate `LatticeLetter.ScalarCommutant` as a hypothesis and conclude no statement-headed
predicate. The docstring names no statement on a route.

**Status.** Route status: not on a route. What is not here: the run of these steps over all the links of a sphere and
its value `d^{V − E}`, the nineteen Fano spheres, the expansion of the real parts into orientations (since in
`SphereRun.lean`, `SphereCerts.lean`, `SphereOrient.lean` and `SevenNonzero.lean`).

### `SphereRun.lean`: A run of fusions and splittings, and the value of a product of traces

**Kind.** Theorem (main ones: `Step.sound`, `Chain.sound`, `Chain.value`); Imported (`LatticeLetter.ScalarCommutant`,
a hypothesis here).

Tom: "Yes, continue". A sphere of eight loops on twenty links is reduced by twenty steps of `SphereFusion`. This file
makes the run a certificate: each step is given with its pieces, and the run is checked step by step against the
system it acts on.

**What it proves.** `Step`: a fusion `(R, A, B, C, D, e)`, a splitting `(R, A, B, C, e)`, or a rotation `(R, A, B)`
that integrates no link; `Step.src`, `Step.tgt`, `Step.isRot`; `Step.Ok`: the link `e` appears in the pieces only
where the step says. **`Step.sound`**: `∫ ∏ tr(src) = (1/d) ∫ ∏ tr(tgt)`, and a rotation changes nothing.
`prodTr_perm` (the product of traces does not depend on the order of the words), `prodTr_empty` (`k` empty words give
`dᵏ`). `Chain S sts T`: the steps take `S` to `T`, each acting on the current system up to order; it is decidable.
`links`: the steps that integrate a link. **`Chain.sound`**: `∫ ∏ tr(S) = (1/d)^{links} ∫ ∏ tr(T)`;
**`Chain.value`**: when `T` is `k` empty words, it is `(1/d)^{links} dᵏ`.

**The proof, in words.** `Step.sound` is by cases on the step. A rotation is `SphereFusion.trW_rotate`. For a fusion or
a splitting the product of traces of `src` and of `tgt` is rewritten as the product over the untouched words times
the one or two words of the step (`prodTr_append`), and the statement is `SphereFusion.integral_fuse` or
`integral_split`, with the side conditions supplied by `Step.Ok`. `Chain.sound` is by induction on the list of steps:
the current system is a permutation of the step's source, so the integrand is unchanged (`prodTr_perm`); then
`Step.sound`, then the induction, counting one factor `1/d` for each step that is not a rotation. `Chain.value` is
`Chain.sound` with `prodTr_empty`.

**Route.** No door's proof uses a theorem of this module (`dag/ROUTES.md`, "Proved, on no route to the terminal": 8
theorems, 2 end results). In `dag/graph.jsonl` `Step.sound` takes `LatticeLetter.ScalarCommutant` and the module's
own `SphereRun.Step.Ok`, and `Chain.sound`, `Chain.value` take `ScalarCommutant` and `SphereRun.Chain`, as
hypotheses; none concludes a statement-headed predicate. The docstring names no statement on a route.

**Status.** Route status: not on a route. What is not here: the chains for the nineteen Fano spheres and their
transfer to a finite region of links (since in `SphereCerts.lean` and `SphereValue.lean`).

### `SphereCerts.lean`: The runs of the nineteen Fano spheres

**Kind.** Computation (main ones: `sphere_certs`, `sphere_certs_0` … `sphere_certs_5`; the runs of `autoRun` are
checked, not proved correct).

Tom: "Yes, continue". `SphereRun` reduces a product of traces by a checked run; `ClosedSeven` has the nineteen closed
sets of seven, each with the loop a sphere. This file computes a run for each and has the kernel check it.

**What it proves.** `autoStep`, `autoRun`: a step for one link (a fusion when it lies on two words; a splitting when
it lies twice on one, after a rotation if its first occurrence runs backwards) and the run over all the links. They
are not proved correct; their output is checked. `revW`, `orientW`, `consistent`, `bits`, `orientOf`: the reversal of a
word, the words oriented by signs, the test that every link appears exactly twice, once each way, and a search over
the `2⁸` orientations. `sys k L` (the seven plaquettes of `L` and the coarse loop), `oriented k L`, `cert k L`, `CertOk`.
**`sphere_certs`**: for every one of the nineteen, the orientation is consistent, the run is a `SphereRun.Chain`
ending in empty words, and the number of links integrated exceeds the number of empty words by six: `20` and `14` in
four planes, `19` and `13` in the two where the coarse loop has ten links.

**The proof, in words.** `CertOk` is decidable, since `Chain` is. For each plane a lemma (`sphere_certs_0` …
`sphere_certs_5`) evaluates the search for an orientation, runs `autoRun`, and checks the result by `decide +kernel`
(with `maxHeartbeats 0`); `sphere_certs` collects the six by `fin_cases`. With `SphereRun.Chain.value` a run of
`links = k + 6` steps ending in `k` empty words gives `(1/d)^{k+6} dᵏ = d^{−6} = d^{2−8}`: so each sphere's oriented
product of eight traces integrates to `d^{2−8}`, once the words are carried to a finite type of links (the links of
`ℤ⁴` are not finite; the carrying is `SphereValue.value_map`).

**Route.** No door's proof uses a theorem of this module (`dag/ROUTES.md`, "Proved, on no route to the terminal": 7
theorems, 0 end results). In `dag/graph.jsonl` it proves its own predicate `SphereCerts.CertOk` (`sphere_certs`,
`sphere_certs_0` … `sphere_certs_5`) with no statement-headed hypothesis. The docstring names no statement on a route.

**Status.** Route status: not on a route. What is not here: the carrying of the runs to a finite region of links, the
real parts of the action and the loop (`2⁸` orientations, the inconsistent ones zero for `SU(N)`, `N ≥ 3`), and the sum
over the nineteen (since in `SphereValue.lean`, `SphereOrient.lean` and `SevenNonzero.lean`).

### `SphereValue.lean`: The value of an oriented sphere on any finite set of links, and the orientations the centre kills

**Kind.** Theorem (main ones: `chain_map`, `value_map`, `prodTr_shift`, `integral_shift`, `integral_prodTr_eq_zero`);
Imported (`LatticeLetter.ScalarCommutant`, a hypothesis of `value_map`).

Tom: "Finish the coefficient". The term of order seven (`SevenTerm`) is an integral over the links of a finite region;
the runs of `SphereCerts` are on the links of `ℤ⁴`. This file carries a run along a map of the links, injective on the
links it uses, and kills the orientations in which some link is used twice the same way.

**What it proves.** `mapWord`, `Step.map`, `linkSet`; **`chain_map`**: a run carried along a map injective on its
links is a run. **`value_map`**: the carried system integrates to `(1/d)^{links} dᵏ`. `net`, `netS` (the net forward
use of a link); `mat_hol_shift`, `prodTr_shift`: multiplying one link by `z` with `ρ(z) = ω · 1`, `|ω| = 1`, multiplies
a product of traces by `ω` to the net use; `integral_shift`: it does not change the product law.
**`integral_prodTr_eq_zero`**: when `ω^{net} ≠ 1` for some link, the product of traces integrates to zero.

**The proof, in words.** `chain_map` is by induction on the run. A permutation of the source maps to a permutation;
`Step.Ok` survives the map because two different links of the source cannot land on one (`map_ok`, from injectivity
on `linkSet`); and the target's links are among the source's (`linkSet_tgt_subset`), so injectivity passes to the rest
of the run. `value_map` is `chain_map`, then `SphereRun.Chain.value`, with `links_map` (the count of integrated links
does not change). For the centre: `mat_hol_shift`, by induction on the word, multiplies each forward use of the link
by `ω` and each backward use by `ω⁻¹ = ω̄`; `integral_shift` integrates the link first (`SphereFusion.integral_update`)
and uses left invariance of the Haar measure under `z`. So `∫ ∏ tr = ω^{net} ∫ ∏ tr`, that is
`(ω^{net} − 1) ∫ ∏ tr = 0`, and the integral is zero. The theorem is stated for any scalar; the docstring's case is
`SU(N)`, `N ≥ 3`, with `ω = e^{2πi/N}`, where a net use `±2` has `ω^{±2} ≠ 1` (the central element is produced in
`SevenNonzero.exists_central_su_sq`).

**Route.** No door's proof uses a theorem of this module (`dag/ROUTES.md`, "Proved, on no route to the terminal": 16
theorems, 2 end results). In `dag/graph.jsonl` `chain_map` takes `SphereRun.Chain` to `SphereRun.Chain`, `map_ok`
takes `SphereRun.Step.Ok` to `SphereRun.Step.Ok`, and `value_map` takes `LatticeLetter.ScalarCommutant` and
`SphereRun.Chain` as hypotheses; `integral_prodTr_eq_zero` has no statement-headed hypothesis (the scalar enters as
`G.mat z = ω • 1`). The docstring names no statement on a route.

**Status.** Route status: not on a route. What is not here: the real parts of the action and the loop expanded over
the `2⁸` orientations, and the sum (since in `SevenNonzero.lean`).

### `SphereOrient.lean`: The orientations of the nineteen Fano spheres

**Kind.** Computation (main ones: `sphere_orients`, `sphere_orients_0` … `sphere_orients_5`).

Tom: "Finish the coefficient". The real parts of the plaquette action and of the loop expand each sphere's integrand
over the `2⁸` orientations of its eight words. `SphereCerts` has one consistent orientation and its run;
`SphereValue` kills an orientation that uses some link twice the same way, when the centre has an `ω` with
`ω² ≠ 1`. This file checks, for each of the nineteen, which orientations are left.

**What it proves.** `signs n` (the `2ⁿ` lists of `n` signs), `netW`, `netSys` (the net forward use of a link), `flipS`
(the complementary orientation), `certFlip k L` (the run for the complement), `OrientOk`. **`sphere_orients`**: for
every one of the nineteen, the system has eight words; the run of the complementary orientation is a
`SphereRun.Chain` to empty words with six more links integrated than words left; and every one of the `2⁸`
orientations is the one found, its complement, or uses some link with net `±2`.

**The proof, in words.** `OrientOk` is decidable; one lemma per plane (`sphere_orients_0` … `sphere_orients_5`) checks it
by `decide +kernel` over the closed sets of `ClosedSeven.closedSeven`, running `autoRun` on the complement and
computing the net use of every link for all `256` sign lists; `sphere_orients` collects the six planes by `fin_cases`.
With `SphereValue.integral_prodTr_eq_zero`, only two orientations of each sphere survive for a group whose centre has
`ω² ≠ 1`, and each runs to `d^{2−8}`; that combination is drawn in `SevenNonzero.sphere_integral`.

**Route.** No door's proof uses a theorem of this module (`dag/ROUTES.md`, "Proved, on no route to the terminal": 7
theorems, 0 end results). In `dag/graph.jsonl` it proves its own predicate `SphereOrient.OrientOk` (`sphere_orients`,
`sphere_orients_0` … `sphere_orients_5`) with no statement-headed hypothesis. The docstring names no statement on a
route.

**Status.** Route status: not on a route. What is not here: the expansion of the real parts and the sum (since in
`SevenNonzero.lean`).

## A simple group with no centre (2026-11-19)

Tom, 2026-11-19: "can we take a fresh look in ymgap in the lean proof please"; "Yes, write them"; "yeah we're trying
to update and prove that". `YMGap/CentrelessGroup.lean`.

**What the terminal quantifies over.** `JointExistenceWithGap` asks the gap for every `GaugeGroup` with `IsSimple`.
`IsSimple` is a condition on the Lie algebra alone (`PublicTheory.lean`), so the class holds groups with no centre and
groups whose defining representation has trivial summands; their construction covers all of them
(`YangMills.constructed`). Nothing here is about their proof: their theorem is used, not changed.

**The group.** `Centreless.gauge` is `O(3) ⊕ 1₄ ⊂ U(7)`: the real unitary matrices fixing the last four basis vectors.
Its Lie algebra is their `YM.Gauge.lie`, so the field `generates` is `Iff.rfl`. `isSimple`: the three rotation
generators are in it by their rotation curves `1 + sin t · J + (1 − cos t) · J²` (their `tangent_generates`); every
element is real (the conjugation commutes with `exp`), skew (their `generates_skew`) and kills the last four
coordinates, so it is a real combination of the three; two brackets with each generator bring all of `so(3)` into any
nonzero ideal. It is the first concrete `GaugeGroup` proved simple here or in their library.

**What follows.** Its only scalar is the identity (`scalar_eq_one`), so `WilsonAreaLaw.FamilyScalarCentreHalves`, which
asks every simple group for a scalar `e^{2πi/(q+1)} · 1` with `q ≥ 1`, is false (`not_familyScalarCentreHalves`), and
the door `jointExistenceWithGap_and_wilsonArea` cannot fire. The trace of each of its elements has real part at least
one (`one_le_re_trace`), so every Wilson loop's mean has norm at least `1/7` in every Wilson law at every coupling
(`norm_integral_walkWilson_ge`): no area law of the defining representation can be asked of every simple group.
Separately, `FamilyCoarseAreaAll` holds trivially at the unit half-step, whose coarse loop is one plaquette
(`familyCoarseAreaAll_holds`), so the door `jointExistenceWithGap_of_coarseArea` needs `CoarseClassInput` alone
(`jointExistenceWithGap_of_coarseClass`); read at the unit half-step, that input asks class models of every family
with link term below every `ε` (`coarseClassInput_models`).

**For the routes.** For a simple group with no centre the flux half of the vortex line is impossible (the doors with a
scalar centre of order at least two) or empty (the doors that allow the trivial centre, whose remaining input is the
no-flux half on the whole partition function: a reading, not proved here). The gap has to come from an input that
needs no centre: the start of line A, `ReferenceGapAbove` of line B, R1, R5 (`PLAN.md`, fact F7). Physics, not Lean:
`G₂` and `SO(3)` are expected to be gapped with no area law in any representation.

**At a group with no centre at all (same day, `YMGap/CentrelessDoors.lean`; Tom: "Yes, prove it").** With the trivial
twist every twisted trace is the trace, so the excited flux sectors vanish, the no-flux sector is the whole partition
function (`noFlux_one`) and the vortex deficit is zero (`deficit_one`); for centre data with element `1`,
`NoFluxDecay` is exactly line A's start at that family (`noFluxDecay_iff`, `TorusStartAt`). So line A's start gives
`FamilyCentreHalves` for every group (`familyCentreHalves_of_ownStart`), and at a group whose only central element is
the identity each vortex input carrying `NoFluxDecay` (`FamilyCentreHalves`, `FamilyAreaStartHalves`,
`FamilyVortexTwistHalves`, `FamilySheetPurityHalves`) asks line A's start (`torusStart_of_noFluxDecay`).
`Centreless.gaugeSO`, `SO(3) ⊕ 1₄`, is such a group: simple (`isSimpleSO`; its rotation curves have determinant one
because `rot J t = rot J (t/2)²`) and with no centre (`noCentreSO`: commuting with four rotations makes an element
diagonal with equal first entries `λ`, and `λ² = λ³ = 1`). Each of the four inputs then gives line A's start along a
family of `SO(3) ⊕ 1₄` that their construction makes (`torusStartSO_of_familyCentreHalves` and the three like it).

**At `G₂` (same day, `YMGap/G2Group.lean`; Tom, after Baez's *Hidden patterns in the Standard Model*: "read … and apply to ymgap", then "Build G₂ group").** `gaugeG2` is `G₂ = Aut(𝕆)` in its seven-dimensional representation: the real unitary matrices preserving the three-form `φ(x, y, z) = Σ ε_{abc} x_a y_b z_c` of the octonions on the Fano lines `{i, i + 1, i + 3}`. Its Lie algebra is the real skew derivations of `φ` (`mem_lie_iff`: one way by differentiating `φ(e^{tX}x, e^{tX}y, e^{tX}z)` at `t = 0`, the other because that function has the derivation defect at the moving point for derivative, so it is constant). A root basis at `ℓ = e₆` (Cartan `H₁ = R₀₂ − R₁₅`, `H₂ = R₁₅ − R₃₄`, long roots `(2, −1)`, `(1, −2)`, `(1, 1)`, short roots `(1, −1)`, `(1, 0)`, `(0, 1)`) gives coordinates for every element (`lie_eq`). Simple (`isSimpleG2`): seven polynomials in `ad H₁`, `ad H₂` act on one block each, so a nonzero ideal holds a root plane or a Cartan element, hence `H₁`, `H₂`, hence everything. No centre (`noCentreG2`): a central element commutes with the basis, so it is a scalar, and a real scalar preserving a cubic form is one. The four vortex inputs ask line A's start along a family of `G₂` (`torusStartG2_of_familyCentreHalves` and the three like it), and `FamilyScalarCentreHalves` is false there (`not_familyScalarCentreHalves`). Baez's colour group at the level of the Lie algebra: the elements of `g₂` killing `ℓ` are the Cartan and the three long root planes, eight-dimensional with the roots of `A₂` (`stab_ell`). Not proved: connectedness or simple connectedness of `G₂`; a join of this Fano labelling to `PlaquetteCell`, `E8Block`, `TwistFano`. Scripts and receipts: `scratch_g2/`.

**Not here.** `FamilyWilsonArea` refuted along a family of `O(3) ⊕ 1₄` (it needs the divisibility of the family's
side, not read); `G₂` as a `GaugeGroup`.

## The theta chain at 23, from LMFDB (2026-11-19)

Tom, 2026-11-19: "Through the theta series"; "you have LMFDB we know the structure the physical can you just pull and map
everything out". Data: `scratch_theta23/pull_2026-11-19.json` (LMFDB through its connector, with the queries); checks:
`scratch_theta23/map23.sage`, output `map23.out`. Exact integers throughout; no Lean in this step.

| Link | What the data say | Where |
|---|---|---|
| Golay → Leech → Δ | the Golay theta is Leech's, `Θ_Λ = E₁₂ − (65520/691) Δ` | rh-lean, sealed (`TwoSheets.golay_theta_eq_leech`) |
| Δ → 23 (Wilton) | in Lean for every `n` (`Wilton23.tau_mod_23`, by Frobenius), and on the data `τ(n) ≡ a_n(23.1.b.a)` mod 23 for every `n ≤ 40` prime to 23; `23.1.b.a = η(z)η(23z)` is the weight-one form of the class group of ℚ(√−23), whose three classes are the forms `x² + xy + 6y²`, `2x² ± xy + 3y²` | `map23.out`, Wilton's congruence |
| ℚ(√−23) → the three curves | `H₋₂₃(x) ≡ (x − 3)(x − 19)²` mod 23: the three CM curves reduce to `j = 1728` once and to `j = 19` twice, and never to `j = 0`. In Lean (`CMReduction23`): `H₋₂₃ = (X − 3)(X − 19)² + 23·R` over `ℤ` (`H23_eq`), so `H₋₂₃ mod 23 = ∏ (X − ssJ23 i)^(0,1,2)` (`H23_mod23_ssJ23`); Gross–Zagier at the two special points, `H₋₂₃(0) = (5³·11·17)³` and `H₋₂₃(1728) = 7⁶·11⁴·19²·23` (`H23_eval_zero`, `H23_eval_1728`); the CM divisor off the Eisenstein part, `(−6, 2, 4)`, is cyclic for `B₂ᵀ` (minor `−44`) and has height `132` | `map23.out`, `scratch_cm23/` (Deuring reduction; `H₋₂₃` is Sage's data, not proved to be the class polynomial) |
| the curves → the lattices | the genus `4.4.529.2.0` has six classes: the right orders of the three curves (`.1`, `.2`, `.6`; kissing numbers `6, 4, 2` = their units) and the three lattices joining them (`.3`: 0–1728, `.4`: 0–19, `.5`: 1728–19) | LMFDB `lat_lattices_new` |
| the lattices → the walk | the theta coefficient at norm 4, divided by the units, is `B₂(23)` = `Level23.brandt23` exactly (`[[0,0,3],[0,1,2],[1,1,1]]`, from `Φ₂`); at norm 6 it is `B₃(23)`, with charpoly `(x − 4)(x² − 5)`; the two commute | `map23.out` |
| the walk → the newform | off the constants `B₂` is the golden pair (`x² + x − 1`, the field of `23.2.a.a`, `tr a₂ = −1`) and `B₃` is `±√5` (`tr a₃ = 0`) | `map23.out`, LMFDB `mf_newforms` |

So the bits (Golay), the lattice (Leech), the class group of ℚ(√−23), the three supersingular curves and the golden walk
at 23 are one chain of theta series. Every link is classical, and here it is checked on the data. The 2-isogeny walk is
the norm-4 theta coefficient of six explicit lattices. In Lean since the same day (`ThetaBrandt23.theta_brandt23`): the theta counts of the six Gram
matrices, by the kernel, join `Level23.brandt23` to the lattices. Not touched: the transfer step of their theory; this chain
is on the class side.

## Line A's start is false for `SO(3) × ℤ/2` (2026-11-19)

Tom, 2026-11-19: "Yes, prove it"; "if its degenerate doesn't noether theory with the momentum give positivty?";
"ultimately the mass gap is about alignment to the 111". Modules `Z2Poisson`, `Z2Torus`, `Z2Count`, `Z2Vacua`,
`Z2Animals`, `Z2Peierls`, `Z2Gauge`, `TwoComponent`; receipts in `scratch_z2vacua/` (`z2count.sage`: the flat
`ℤ/2` fields on the tori of side 2, 3, 4 number `2^{V+3}`; `axioms.lean`, `compile3.out`).

**The result.** `TwoComponent.not_torusStartConstOne : ¬ PenaltyOne.FamilyTorusStartConstOne`, hence
`not_torusStartConst : ¬ FamilyTorusStartConst` and `not_ownStart : ¬ FamilyOwnStart`. Line A's start is false as
stated. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

**Why.** Their `GaugeGroup` asks only that the Lie algebra be simple. `SO(3) × ℤ/2`, the matrices `diag(R, ±1₄)` with
`R ∈ SO(3)` inside `U(7)`, qualifies (`gauge₂`, `isSimple₂`: a curve `exp(tX)` cannot jump from `+E` to `−E`, so the Lie
algebra is that of `SO(3) ⊕ 1₄`). Its Haar measure is the image of the product (`probHaar₂`, by `haarMeasure_unique`), so
its partition function factors, `Z = Z_{SO(3)⊕1₄}(β) · Z_{ℤ/2}(4β/7)` (`partition_eq₂`), and its doubling defect is
that of `SO(3) ⊕ 1₄` (at least `0`, their positivity) plus that of a `ℤ/2` gauge field. At weak coupling the `ℤ/2`
field is deconfined: on each slice of the torus it has eight degenerate vacua, one per `ℤ/2` holonomy class, and the
defect keeps `(15/16) log 8 = (45/16) log 2` instead of falling like `e^{−ΔL}`.

| Step | Statement | Where |
|---|---|---|
| Poisson over `ℤ/2` | `|ker Mᵀ| ∑_v f(c + Mv) = |ker M| ∑_{Mᵀη = 0} f̂(η) sgn(η·c)`; separation by a dual functional, no dimension count | `Z2Poisson.poisson` |
| the complex on their torus | `d2 d1 = 0`; the coordinate 2-tori are cycles; the co-tori are closed and pair to `δ`; the flux of a closed field is the same through every translate | `Z2Torus` |
| the count | the closed link fields number at most `2^{n⁴+3}` (comb tree and four links, by propagation); cubes and links are dual | `Z2Count.card_kerM_d1_le`, `d2T_eq_d1` |
| Kramers–Wannier | `Zs(n, q) ≥ 2^{3+3V} Peven Zs(n, r)/(1+r)^{6V}` and `Zs(m, q) ≤ 2^{3+3V} Zs(m, r)/(1+r)^{6V}`, `r = (1−q)/(1+q)`: the 64 classes of 2-cycles are distinct, their sum is `64 · evenSum` | `Z2Vacua.Zs_lower`, `Zs_upper` |
| the vacuum bound | `D_q(n) ≥ (45/16) log 2 + log Peven + D_r(n)` | `Z2Vacua.vacuum_bound` |
| lattice animals | the connected sets of `k` faces through a face number at most `486^{2(k−1)}` (a closed walk grown by detours; no spanning tree) | `Z2Animals.card_conn_le` |
| Peierls | an odd flux needs a connected closed piece meeting all `n²` translates: `Peven ≥ 1 − 24·486²·y` for every `n` | `Z2Peierls.Peven_ge` |
| their `ℤ/2` | `{1, −1} ⊂ U(1)` is a `Gauge`; its Haar measure is uniform; `partition = 2^{−4V} Zs`; positivity for every `Gauge` in cube form; `D ≥ (29/16) log 2` once `24·486² e^{−2β} ≤ 1/2` | `Z2Gauge.z2_defect_ge` |
| the family | `constructed gauge₂ isSimple₂ 1`: coupling `≥ hatBeta/2 ≥ bar/2 > 3.25·10⁵` on every lattice, `L → ∞`, so `(29/16) log 2 ≤ D ≤ K e^{−ΔL} → 0` | `TwoComponent.not_torusStartConstOne` |

**What it means.** The constant term of the doubling defect counts the degenerate vacua; the start needs one. That is
Tom's "alignment to the 111": at 23 the top eigenvector `(1,1,1)` of `B₂(23)` is simple, the class walk is connected.
Positivity holds sector by sector (Tom's Noether question); in the Lean it enters as the positivity of the dual `ℤ/2`
field, whose partition function is the sum over boundaries. Line A has to be asked of connected groups, or with the
constant `(15/16) log |vacua|` removed. The sorry is not touched: `wordLossContraction` is about local words in infinite
volume, which do not see the torus vacua, and `JointExistenceWithGap` for `gauge₂` is not refuted here.

**Restated for connected groups** (Tom: "Yes, connected only"; `ConnectedStart`). `FamilyStartConnected` asks line A's
start, at penalty one, only of the simple groups whose image is connected (`ConnectedGroup`). Its door
`jointExistenceWithGapConnected_of_start` reaches `JointExistenceWithGapConnected`, the terminal at every simple
connected group; each group has its own door (`jointExistenceWithGapAt_of_startAt`). `SO(3) × ℤ/2` is not connected
(`not_connected₂`) and the start fails there (`startAt₂_false`). The connected start is open, and the terminal at a
group with several components is not reached by it.

**With the twist kept** (Tom: "well maybe the other session is wronge did you try and fix it", "they may have lost
the twist"; `TwistKept`, receipts in `scratch_twistkept/`). The plain torus sums over the electric-flux sectors of
the `ℤ/2` field, and that sum is the constant. Keep the twist: `Zt n y h = ∑_s y^{|coc h + d1 s|}` is the torus
twisted by the flux `h` (`coc h` the co-tori, `torus_dot_coc`), and `ZK n y = (1/8) ∑_{k ∈ (ℤ/2)³} Zt n y (tsTwist k)`,
the average over the eight twists in the planes through the time axis, is the sector of electric flux zero. A twist
in a plane `q` lands every field of its coset in the odd-flux set of `q` (`coset_odd`), so by Peierls and
`Zs ≥ 2^{V+3} Peven · closedSum` (`Zs_ge`, from Kramers–Wannier) it costs `Zt ≤ (G/Peven) Zs`, whatever `n`
(`Zt_le_Zs`); hence `Zs/8 ≤ ZK ≤ (Zs/8)(1 + 7Gs/Peven)` (`ZK_ge`, `ZK_le`). The factor `1/8` removes exactly the
`(15/16) log 8` of `vacuum_bound`: with `dDual` the defect of the dual field at `r = (1 − y)/(1 + y)`,
`dDual + log Peven(n) − log(1 + 7Gs(2n)/Peven(2n))/16 ≤ dK ≤ dDual + log(1 + 7Gs(n)/Peven(n)) − log Peven(2n)/16`
(`twistKept_defect_ge`, `twistKept_defect_le`, with `plain_defect_le` the mirror of `vacuum_bound`). The Peierls terms
fall with the side: the proof of `G_le` without its last step gives `G ≤ 2n⁴(Cy)^{n²}` (`G_le_decay`), so
`Peven ≥ 1 − 12n⁴(Cy)^{n²}` (`Peven_ge_decay`) and `twistKept_defect_le_decay`. So `TwoComponent` refutes the start of
the plain torus; with the twist kept, the `ℤ/2` component asks only the start of the dual `ℤ/2` field at strong
coupling `β* ≈ e^{−2β}`, which is open here (no cluster expansion for this field). Not built: the twisted torus of
`SO(3) × ℤ/2` as `Z_{SO(3)⊕1₄} · Zt` (the twisted `partition_eq₂`), and a door from a twist-kept start.

**The 64 flux classes are `TwistFano`'s twists** (Tom: "it's the plaquettes gluing and twisting here as well, same
thing, if you want to make that connection"; `Z2FluxFano`, receipts in `scratch_z2fano/`). `planeEquiv : Fin 6 ≃
PlaqAxes` carries `TwistFano`'s planes to `Z2Torus`'s with the same vectors (`planeVec_eq`); `Z2Count`'s `compQ` is the
complement through `ℓ` (`faceVec_add_compQ`, `add_eq_ell_iff`), and on their lattice the co-torus of a plane is the
coordinate torus of the complementary plane read through the duality of faces (`cotorus_eq_dual`); two coordinate tori
meet in one face exactly when complementary (`dual_torus_meet`). The 64 classes are the twist sectors of order two
(`fluxEquiv`, `flux_cyc`), and `κ` is the quadratic refinement of their intersection pairing (`kappa_eq`,
`intersection`, `kappa_add`, `kappa_planeFlux`). The eight twists averaged in `TwistKept.ZK` are the colour sectors of
`TwistFano` at `j = 0`: a sum over them is a sum over the colour sets (`sum_timeTwists`), their Fano labels are `0` and
the seven Fano points (`fluxVec_timeFlux`, `time_fano_points`, `time_line`), the colours have even `κ` and each pairs
oddly with its anticolour, the complementary spatial plane (`kappa_timeFlux`, `kappa_anticolour`); averaging the `ℤ/2`
character over them projects onto zero flux through the three time tori (`sum_sgn_time`). `AllEven` is the untwisted
sector (`allEven_iff`). Not done: the weights of the sectors in this language; the other three stars; a map from
`TwistFano.xsheetTwist` to `cotorus`.

**The product** (Tom: "Yes, build it"; `TwistProduct`, receipts `scratch_twistkept/axioms_product.out`). Their twisted torus `FluxSectors.twistZ τ β` for `ℤ/2` with the twist `sig ∘ c` is `2^{−4V} ∑_s e^{−2β|c + d1 s|}` (`twistZ_eq`), with `c = coc h` exactly `2^{−4V} Zt` (`twistZ_coc`). The twist of `SO(3) × ℤ/2` by its central element `diag(1₃, −1₄)` (`twist₂ τ p = Phi (1, τ p)`) touches the `ℤ/2` factor only, so the twisted torus factors through the same Haar product as `partition_eq₂`: `twistZ (twist₂ τ) β = partition SO β · twistZ τ (4β/7)` (`twistZ_eq₂`). The electric-flux-zero sector `ZK₂` is `partition SO · 2^{−4V} · ZK(e^{−8β/7})` (`ZK₂_eq`), and its doubling defect is `doublingDefect gaugeSO` plus the twist-kept `ℤ/2` defect (`twistKeptDefect₂_eq`), hence between `D_{SO} + dDual` minus and plus the Peierls terms of `TwistKept` (`twistKeptDefect₂_le`, `_ge`). So at `SO(3) × ℤ/2` the start with the twist kept is the start of the connected group `SO(3) ⊕ 1₄` plus the dual `ℤ/2` start at strong coupling; `TwoComponent`'s `(29/16) log 2` is not in this sector. Not built: the dual start; a door to the terminal from a twist-kept start (line A's doors use the plain torus).

**The dual start, step 1** (Tom: "prove both"; `ClosedGas`, plan `scratch_dualstart/PLAN.md`). The dual defect is the doubling defect of `closedSum n y`. The closed plaquette fields are the hard-core gas of connected closed polymers (`Poly`: nonempty, connected for `Adj`, closed; `Clash`: a shared or adjacent face): the components of a closed field's support (`decomp`, from `Z2Peierls.comp`) and the union of a separated set (`glue`) are inverse bijections (`glue_decomp`, `decomp_glue`), so `closedSum n y = ∑_s Gas.value Clash (y^{|·|}) s` (`closedSum_eq_gas`), the `total` of their cluster expansion `YM.Push.AbsoluteSums.Log.price_log`. Next: its `Ready` condition, the log on the tori of side `n` and `2n`, and the clusters matched through the covering.

**Steps 2–3** (`ClosedGasReady`). The support of a polymer is the radius-one halo of its base sites (`polySupp`); adjacent faces have base sites at separation at most one (`sep_adj`), so conflicting polymers have meeting supports (`tests`); the support is linked by steps of separation one, so its cover number at radius `0` is at most its size, at most `81|γ|` (`coverNumber_le`); with `Z2Animals.card_conn_le`, the polymers whose support holds a site weigh, with the cover penalty `e^{c·cover}`, at most `972 y e^{81c}` (`hit`). So their `Trees.Ready` holds at radius `0`, `δ = 1` (`ready`), and their `Gas.finite_log` gives `log closedSum n y = Gas.logSum Clash (y^{|·|})` (`log_closedSum`) for `486² y e^{81(a+1)} ≤ 1/2`. Next: the clusters matched through the covering of the torus of side `2n` over that of side `n`.

**Step 4 and the join** (`TorusCover`, `TorusPoly`, `TorusClusters`, `ClusterReach`, `DualStart`; receipt `scratch_dualstart/axioms.out`, standard axioms). The covering `T_{2n} → T_n` reduces coordinates mod `n` (`proj`, `projF`); on a ball of radius `r` with `2r + 4 < n` it is injective, keeps adjacency and closedness both ways, and has an inverse (`liftAt`, `liftS`), so a polymer near a site goes down and up (`projPoly`, `liftPoly`) with its size and its conflicts (`clash_proj_iff`), and so does a cluster near a site, with its Ursell term (`projClu`, `liftClu`, `term_projClu`: the coefficient is the mass of the conflict pattern). Each cluster's term is spread evenly over its faces (`share`); `Gas.logSum = ∑_f (Anear f + Bfar f)`, the shares rooted at `f` of the clusters near `f` and of the others (`logSum_split`). The near shares are kept by the covering (`nearEquiv`, `anear_proj`) and every face has 16 lifts (`card_fibre`, `sum_projF`), so `∑ Anear(2n) = 16 ∑ Anear(n)` exactly (`sum_anear_double`). A cluster with a nonzero coefficient has a linked union of supports (`ClusterReach.linked_union`, along their spanning tree), so one reaching from `f` past `r` has cover number above `r` (`reach`, `card_ge_sep`); their tail bound `Ursell.log_hit_tail` then gives `‖Bfar f‖ ≤ e^{−a(r+1)} γ (1 − 4γ)⁻¹`, `γ = 972 y e^{81(a+1)}` (`bfar_le`). Result: `|log closedSum n y − log closedSum (2n) y / 16| ≤ 12 n⁴ e^{−a(r+1)} γ (1 − 4γ)⁻¹` for `2r + 4 < n` (`closedSum_defect_le`), and the dual defect of `TwistKept` is exactly this doubling defect (`dDual_eq`). Joined: the defect of the electric-flux-zero sector is `±12 n⁴ e^{−a(r+1)} γ/(1 − 4γ)` up to the Peierls terms (`twistKept_defect_le_dual`, `twistKept_defect_ge_dual`), and at `SO(3) × ℤ/2` the twist-kept defect is the doubling defect of `SO(3) ⊕ 1₄` up to terms falling with the side (`twistKeptDefect₂_le_dual`, `_ge_dual`, at `y = e^{−8β/7}`, for `486² y e^{81(a+1)} ≤ 1/2`). So with the twist kept the two-component group asks line A's start at the connected group and nothing more at large `β`. The door is the next paragraph.

**The door, by sectors** (`SectorBridge`; Tom: "Yes, start the door"; receipt `scratch_twistdoor/axioms.out`, standard axioms). Line A's doors all reach their mass gap through the gap inequality of the reflected pairs, `LatticeGapAbove`, by one top state of the time transfer spectrum (`TimeDefectRoute.gap_form_ge`, `FamilySliceGap`) and the vanishing of the pairs' excited part at the torus's own period. At `SO(3) × ℤ/2` the deconfined `ℤ/2` gives nearly degenerate vacua, one in each electric-flux sector, so neither input holds there, whatever a twist-kept start says. The gap inequality does not need one top: local words keep the electric flux, so the pair weights `w_{mn} = |A_{nm}|²` vanish between sectors, and with a top per sector (a sector map `τ`) the gap combination is at least minus a quarter of the excited part by sectors (`gap_form_ge_sectors`; `SectorRep.gap`). Hence `latticeGapAbove_of_sectorGap` and the terminal at one group (`jointExistenceWithGapAt_of_sectorGapAt`) and at all (`jointExistenceWithGap_of_sectorGap`, input `FamilySectorGap`). Line A's transfer form is the case of one sector (`PairRep.toSectorRep`, `excited_toSectorRep`, `sectorGapFamily_of_pairs`), and line A's start at a group gives the sector gap there (`sectorGapAt_of_startAt`): the door asks less than line A's start and is not refuted at `SO(3) × ℤ/2`. One correction to the reading that the gap is needed only on colour-neutral states: their pairs live on the torus of finite period, where every electric-flux sector carries its weight `Z_e/Z` (about `1/8` each in the deconfined `ℤ/2`), so the door asks the gap in every sector about its own top, the colour-neutral `ZK` (`e = 0`) among them. Open: the inputs in each sector; the construction is the next paragraph.

**The transfer form by sectors, on their kernel** (`SectorSum`, `SectorKernel`, `SectorBrick`; Tom: "Yes, build it"; receipt `scratch_twistdoor/axioms.out`, standard axioms). Their transfer form diagonalises one quadrature matrix of `heat` (`BrickPairs.brickQuad`), and the centre twists do not permute the tiles of their quadrature, so the sectors are split at the level of the kernels. `FluxCost.closed_sector` moves the twists of a cycle of copies of one kernel onto one slot; the same change of variables works for a cycle of different kernels, each invariant (`closedF_twisted_gen`), so the sector kernels of a cycle add up to the cycle (`sum_sector_closedF`), for the joint sectors of three commuting twists too (`sum_joint_closedF`), and the adjoint of a sector kernel is the sector kernel of the adjoint (`op_sector`, `op_joint`). Hence the cycle of a reflected pair, `P*, Tᵘ, P, Tᵛ`, is the sum over the joint sectors `e ∈ (ZMod q)³` of the same cycle of sector kernels (`sum_joint_pair`), whenever the slab kernel `P` is invariant as well as `heat`. Each sector then has its own quadrature matrices, through their `learns` (`kernelSectorQuad`), its own spectrum and its own top (`SectorSum.SectorQuad.toSumRep`; a sector of trace `0` has the zero matrix and adds nothing), and the bridge holds for a sum over sectors (`SumRep.gap`, `jointExistenceWithGap_of_sumGap`; `sumGapAt_of_startAt` puts it below line A's start). On their lattice `heat` with the centre twists of three sheets is a triple (`triple`, the cubic form of `JointFlux.gtriple`), and for a slab observable whose kernel is invariant under the three twists the pairs have a transfer form by sectors (`brickSumRep`), on every torus, at every `β ≥ 0`. Door: `jointExistenceWithGap_of_brickSectorGap` (input `FamilyBrickSectorGap`). The slab's invariance is the next paragraph; open: the ratio and the excited part in every sector.

**The slab observables are invariant** (`SlabTwist`; Tom: "Yes, prove it"; receipt `scratch_twistdoor/axioms.out`, standard axioms). Their slab kernel `testB β B` integrates the symbol and the transfer weights over the interior leaves and threads of a window; twisting its two end leaves and changing variables on the interior ones (their Haar measure is left invariant) leaves it unchanged when the weights are (`weight_sheet`) and the symbol is (`testB_twist`). Their `Time.selects` makes the symbol `comb ∘ chain ∘ fill`, and `chain (fill (twisted window))` differs from `chain (fill window)` only on the links of the sheet, so the symbol is invariant when the combination of smeared words does not read the sheet (`extend_twist`; `brickOf` writes the brick of `selects` out). Their tests lie in the box `Inside`, every coordinate strictly within the radius, with compact support, so every spatial coordinate has a margin (`spatial_margin`), and at fine meshes no insertion's stencil reaches the sheet at the antipodal coordinate `half` of any spatial direction (`seen_box`, their `seen_window` with the spatial directions added). `slabPairs_twist` is their `slabPairs` with the brick written out: at all large lattices the reflected pairs are those of a slab observable whose kernel is invariant under the centre twist of every central element on those sheets. With it the door asks only the spectra: `jointExistenceWithGap_of_twistSpectra`, input `FamilyTwistSpectraGap` (at each simple group a central element of finite order and three spatial directions; in every joint sector of `heat` the ratio and the vanishing excited part). With `z = 1` that is line A's input; at `SO(3) × ℤ/2`, with `z = diag(1₃, −1₄)` and the three distinct directions, it is the gap in every electric-flux sector.

**The ratio in every sector, from partition functions** (`SectorRatio`; Tom: "Yes, start them"; receipt `scratch_twistdoor/axioms.out`, standard axioms). Each sector's spectrum (the quadrature of its sector kernel) has traces tending to the sector's partition function at every period (`traces_kernelSectorQuad`), so line A's spectral core, `Spectrum.ratio_pow_le` (`p(M) ≤ 1/4` gives `(λ_i/λ_top)^M ≤ 2p(M)`), gives the ratio in every sector from that sector's time defect `2 log Z_e(M) − log Z_e(2M)` (`SectorQuad.ratio_of_defect`, `kernelSectorQuad_ratio`, `brickSumRep_ratio`). The door then asks the sectors' time defects at the torus's own period and the excited part (`jointExistenceWithGap_of_twistDefect`, input `FamilyTwistDefectGap`). The placeholder spectrum of a sector of trace `0` now has ratio `0` (`SectorSum.unitSpec`). Open: the excited part in every sector (line A gets it through the chessboard route; the excited share at the pairs' remaining period of four units of time does not vanish by itself), and the sectors' time defects at `SO(3) × ℤ/2` (`SO(3) ⊕ 1₄`'s time defect plus the `ℤ/2` sector's; `DualStart` is the doubling defect of the sector `e = 0`, not its time defect).

**The excited part in every sector** (`SectorChess`, `QuarterTwist`; Tom: "Excited part"; receipt `scratch_twistdoor/axioms.out`, standard axioms). Line A bounds the excited part of a quarter slab's pairs by Cauchy–Schwarz, `Θ² ≤ (tr((A*A)²)/z)(Z(2P)/z) p e^p` (`ChessThermal.thermal_sq_le`). The same holds in every sector with the sector's matrices and spectrum (`SectorQuad.thermal_sq_le`; a sector of trace `0` adds nothing). The sectors' four-fold cycles `P_e*, P_e, P_e*, P_e` add up to the chessboard cycle (`sum_joint_chess`, the kernel identity) and each is nonnegative, so each is at most the chessboard expectation; `Z_e ≤ Z` (`JointFlux.sum_joint`, `joint_nonneg`). So with the chessboard at most `B` and every sector's time defect at most `δ`, the excited part is small once `B δ e^δ` is (`kernelSectorQuad_excited_of_bound`, `brickSumRep_excited`), and their `familyChessBound` bounds the chessboard along the family. The quarter slab is invariant under the antipodal twists (`quarterSlab_twist`: their `ChessRoute.quarterSlab` with the sheets kept out of every stencil; `symbol_eq_extend`, every window is the crop of its own fill, so a brick whose value is `comb` has the symbol `extend comb`). **Door: `jointExistenceWithGap_of_sectorDefect`, whose input `FamilySectorDefectGap` is partition functions only**: at each simple group a central element of finite order and three spatial directions, and in every joint sector of `heat` a time defect at the torus's own period at most `e^{−ΔP}`, with positive sector partition functions. With `z = 1` this is line A's time defect with a rate. At `SO(3) × ℤ/2`, with the twist kept, it asks the time defect of every electric-flux sector, each with its own vacuum; the degenerate `ℤ/2` vacua sit in different sectors. Open: those sector defects.

**The sector route, as it stands.** `QuarterTwist.jointExistenceWithGap_of_sectorDefect`: `FamilySectorDefectGap` (the sectors' time defects at the own period) ⟹ the ratio in every sector (`SectorRatio.brickSumRep_ratio`) and the excited part (`SectorChess.brickSumRep_excited`, with their `familyChessBound`), on the quarter slab invariant under the antipodal twists (`QuarterTwist.quarterSlab_twist`) ⟹ `SectorBrick.BrickSectorGap` ⟹ `SectorSum.SumGapFamily` ⟹ their `LatticeGapAbove` ⟹ their mass gap. The doors `SectorBridge.jointExistenceWithGap_of_sectorGap`, `SlabTwist.jointExistenceWithGap_of_twistSpectra` and `SectorRatio.jointExistenceWithGap_of_twistDefect` are valid and off the route. What it asks, for a connected group with `z = 1`, is line A's time defect with a rate: the gap itself.

**Below line A, and why there is no sector box recursion** (`SectorStart`). With `q = 1` the sector kernel is the kernel (`sector_one`), so at the trivial central element the sector partition function and time defect are line A's (`brickSectorZ_one`, `brickSectorDefect_one`), and line A's start at a group gives the door's input there (`sectorDefectGap_of_startAt`): the sector door asks no more than line A's start at any group and is not refuted at `SO(3) × ℤ/2`. A recursion of the sectors' defects from a start cube is not available in the same way: line A's start becomes volume uniform through its recursion in all four directions, which needs reflection positivity in every direction, and a sector's partition function has it only in time (in a spatial transfer picture the twists of the other planes are magnetic, summed with characters; `FluxTelescope` meets the same obstruction); a chain in time alone on the full spatial torus is not volume uniform. At `SO(3) × ℤ/2` the sectors factor through the product, so the input there is `SO(3) ⊕ 1₄`'s time defect (line A at a connected group) plus the `ℤ/2` sectors' time defects (a cluster expansion; not written).

**The split at `SO(3) × ℤ/2`** (`SectorProduct`; Tom: "Yes, start it"; receipt `scratch_twistdoor/axioms.out`, standard axioms). A leaf and a thread of `SO(3) × ℤ/2` are pairs of leaves and threads of the factors through their `Phi` (`leafΦ`, `threadΦ`); the four-link loops are products, `price(Phi(A, s)) = price(A) + (4/7) price(s)` (`TwoComponent.price_Phi`), so the transfer weight of the product is `SO(3) ⊕ 1₄`'s at `β` times `ℤ/2`'s at `4β/7` (`weight_Φ`); their Haar measures factor (`mp_leaf`, `mp_thread`), so `heat₂(β) = heat_{SO}(β) ⊗ heat_{ℤ/2}(4β/7)` (`heat_Φ`). The centre twist by `z₂ = diag(1₃, −1₄)` touches the `ℤ/2` factor only (`act_Φ`), so a product kernel's joint sector kernels are the first factor times the second's (`sector_Φ`, `jointKernel_Φ`) and cyclic integrals factor by Fubini (`closed_Φ`; `closed_im`, their kernel is real). Hence every joint sector's partition function factors (`brickSectorZ₂`) and its time defect is `SO(3) ⊕ 1₄`'s plus the `ℤ/2` sector's at `4β/7` (`brickSectorDefect₂`). **`jointExistenceWithGapAt₂`**: the terminal at `SO(3) × ℤ/2`, the group that refutes line A's start, from two inputs: the time defect of `SO(3) ⊕ 1₄` on its families (line A's at a connected group) and the time defects of the electric-flux sectors of the `ℤ/2` field at weak coupling. Open: both; the second should follow from a cluster expansion in the time direction.

**The `ℤ/2` sectors, started** (`SectorFourier`; Tom: "Yes, start them"; plan `scratch_z2sectors/PLAN.md`, receipt `scratch_z2sectors/axioms.out`). A cycle of sector kernels is a character sum of twisted cycles (`closedF_sector`); the twisted trace of a sector kernel is `(1/q) Σ_r χ(−re)` times the twisted traces with `κʳ` composed (`twTrace_sector`); so a joint sector's partition function is `(1/q³) Σ_r χ(−r·e)` times the twisted traces with the three twists composed (`joint_fourier`). The plan for the rest: these twisted traces are the twisted `ℤ/2` tori `n³ × M`; at low temperature each is a sum over closed plaquette fields with fixed fluxes; Fourier over the spatial fluxes makes each sector a closed-polymer gas whose wrapping polymers carry signs; the time covering of fibre two cancels the clusters that do not wrap in time; the constants cancel (`2 log|ker d1|` against the doubled torus, the `1/8` of the sector average, the spatial constraint). It is DualStart's eight modules on general periods with signed weights.

**The `ℤ/2` sectors as twisted tori** (`SectorTorus`; Tom: "Yes, continue"; receipt `scratch_z2sectors/axioms_torus.out`). The one-sheet identity of `TorusTwist` (twisted torus = twisted trace) holds for the twist of the later slice by any leaf `σ` with central values that keeps the spatial plaquettes: its face twist `xleafTwist` puts `σ(u, b)^{∓1}` on the temporal plaquettes over the link `(u, b)` at the step `−1 → 0`, and `Z(x; σ) = Tr(σ K^{x a})` (`xleafZ_eq_twTrace`). The product of three sheet fields is such a `σ`, its face twist the product of the three 't Hooft twists of the planes `(i, a)`, `(j, a)`, `(l, a)` (`xleafTwist_sheet`, `xtripleTwist_eq`, `xtripleZ_eq_twTrace`). Carried to their cube by a cast of the cross-section (`twTrace_eq_xleafZ_of_rest`, `leafCast_sheets`) and joined with `joint_fourier`: **`brickSectorZ_xtwist`**, the sector partition function at the period `M` is `Re[(1/q³) Σ_r χ(−r·e) Z(r)]`, `Z(r)` the partition function of the torus with periods `(M; n, n, n)` (`slabX`) and the twists `z^{r₀}`, `z^{r₁}`, `z^{r₂}` on the three sheets. Step (A) of the plan is done; (B)–(E), the low-temperature gas on general periods, are next.

**The `ℤ/2` sectors as sums over 2-cycles** (`SectorCycles`; Tom: "Yes, start (B)"; receipt `scratch_z2sectors/axioms_cycles.out`). On the torus with four periods: the coboundaries `d1`, `d2` and `d2 d1 = 0` (`xd2_xd1`), the `ℤ/2` sheet of the plane `(i, a)` and its closedness (`xsheetZ_closed`), their twisted torus of `Z2G` as `2^{−|E|} Σ_s e^{−2β|c + d1 s|}` (`xtwistZ_sig`), and the three sheet twists by `negEl^{r_k}` as `sig ∘ (r₀A + r₁B + r₂C)` (`xtripleTwist_sig`). The plan's form of the next step (closed fields with fixed fluxes) needs `H²` of the four-torus; Poisson over the 2-cycles with the weight restricted to closed fields does not: `Σ_s y^{|c + d1 s|} = 2^{|E| − |F|} Σ_{τ : d1ᵀτ = 0} (−1)^{τ·c} G(τ)`, `G(τ) = Σ_{ω closed} y^{|ω|} (−1)^{τ·ω}` (`sum_twisted`). The average over the twists with the characters of `e` keeps the cycles whose intersection numbers with the three sheets are `e` (`avg_sum`): **`brickSectorZ_cycles`**, `Z_e(M) = 2^{−|F|} Σ_{τ cycle, τ·sheet_k = e_k} G(τ)` on the torus `(M; n, n, n)`. The factor `2^{−|F|}` cancels exactly in the time defect (`brickSectorDefect_cycles`), and **`jointExistenceWithGapAt₂_cycles`** is the terminal at `SO(3) × ℤ/2` with the cycle sums as the `ℤ/2` input. Open: the time defect of the cycle sums. Each `G(τ)` differs from `G(0)` only through clusters that meet a cycle oddly, which wrap round the torus; what remains is the time-doubling defect of `G(0)` (a closed-polymer gas with fibre two in time, `DualStart`'s machinery on general periods) and the count of the cycles in a coset (`|ker d1| = 2^{V+3}` on general periods).

**The closed-field sums as signed polymer gases** (`SignedGas`; Tom: "Yes, start (C)"; receipt `scratch_z2sectors/axioms_signed.out`). `ClosedGas`'s argument (the closed fields of the cubic `ℤ/2` torus are the hard-core gas of connected closed polymers) uses nothing of the lattice but the cube coboundary, so it is written once for any `ℤ/2` matrix `D`: faces adjacent when they lie on a common cube, components of a closed field closed (`comp_closed`), closed fields in bijection with separated sets of polymers (`glue_decomp`, `decomp_glue`). The character of a field `τ` is multiplicative over the components, so **`closed_eq_gas`**: `Σ_{Dω = 0} y^{|ω|} (−1)^{τ·ω} = Σ_s Gas.value (Clash D) (y^{|γ|} (−1)^{τ·γ}) s`, and on the torus with four periods **`xG_eq_gas`**: `G(τ)` is that gas. A polymer that is a coboundary has the unsigned activity for every 2-cycle (`activity_eq_of_exact`), so `G(τ)` and `G(0)` differ only at the polymers that are not coboundaries. Open: the readiness of the gas for their cluster expansion on the torus `(M; n, n, n)` (supports pushed to their cubic torus by reduction mod `n`), and that a polymer which does not wrap is a coboundary.

**The signed gas is ready for their cluster expansion** (`SignedGasReady`; receipt `scratch_z2sectors/axioms_ready.out`). Their expansion (`Gas.finite_log`) takes supports in sets of sites of their cubic torus and the hit condition with `coverNumber 0`, the size of a connected cover, so the supports of the polymers on `(M; n, n, n)` are pushed to `Site n` by reduction mod `n` (`red`), which keeps steps of separation one (`adj_offset`, `sep_adj`) and is at most `fib`-to-one (`fib` the size of its kernel, `card_fibre_le`). With the candidate neighbours of the face graph (`adj_nb`), `ClosedGasReady`'s argument goes through with the factor `fib` in the hit condition (`tests`, `coverNumber_le`, `hit`, `ready`): **`log_xG`**, `log G(τ) = Gas.logSum (Clash) (y^{|γ|}(−1)^{τ·γ})`, and **`xG_pos`**, `G(τ) > 0`, for every field `τ`, under `486² · fib · y e^{81(a+1)} ≤ 1/2`. Step (C) of the plan is done. Open: (D) a polymer that does not wrap is a coboundary, the bound on the wrapping clusters, the time covering of fibre two; (E) the count of the cycles in a coset.

**A closed field with few faces is a coboundary** (`SmallExact`, 2026-11-20; receipt `scratch_smallexact/axioms.out`). Step (D) of `scratch_z2sectors/PLAN.md`, first part. On the torus with four periods `x`, a closed `ℤ/2` plaquette field with fewer nonzero faces than each of the periods `x 0`, `x 1`, `x 2` is `d1 s` (`exact_of_wt_lt`); connectedness is not used and nothing is asked of the time period. Fewer faces than a period leaves a level of that axis with no face (`exists_level`). With such levels on the three axes (`exact_of_levels`): on the links along `b ≠ 0`, `s` is the primitive of the faces of the plane `(0, b)` along the axis `0` from the empty level (`lineP`; `prim`, `prim_succ`, `prim_tele` on the circle `ZMod L`), and the cube equation telescopes it on the faces away from the axis `0` (`face_bc`); across the empty level the two primitives differ by the sum over the whole line (`lineS`), these sums are a closed field of the transverse axes (`lineS_closed`), and their primitive along the axis `1` (`hP`) is `s` on the links along `0` that cross the level (`face_0b`); the sum over the whole plane `(0, 1)` is constant along the axis `2` and zero at its empty level (`planeS_zero`). With `SignedGas.activity_eq_of_exact`: on `(M; n, n, n)` a polymer with fewer than `n` faces has the activity `y^{|γ|}` for every 2-cycle, whatever `M` (`activity_eq_of_small_slab`), so the gases of `G(τ)` and `G(0)` differ only at polymers with at least `n` faces. Open in (D): the bound on the clusters holding such a polymer, and the time covering of fibre two for `G(0)`.

**The gases of a 2-cycle and of `0` differ by an exponentially small amount, uniformly in the cycle** (`SignedTail`, 2026-11-20; receipts `scratch_signedtail/axioms.out`, `verify_main.out`, `verify_axioms.out`). Step (D) of `scratch_z2sectors/PLAN.md`, second part. On `(M; n, n, n)` with `n ∣ M`, for every 2-cycle `τ` and every `t ≥ y` at which `SignedGasReady.log_xG`'s readiness holds, `|log G(τ) − log G(0)| ≤ 2 (y/t)^n · n⁴ γ_t (1 − 4γ_t)⁻¹`, `γ_t = 972 · fib · t · e^{81(a+1)}` (`log_xG_sub_le`, the bound is `epsTail`); at `t = √y` the factor is `(√y)^n` (`log_xG_sub_le_sqrt`). The two cluster sums have weights that agree on every polymer with fewer than `n` faces (`SmallExact.activity_eq_of_small_slab`) and the same norms, so a cluster with no large polymer contributes nothing to the difference (`abs_term_sub_le`), and a cluster with one is bounded by twice its term at the weights `t^{|γ|}` times `(y/t)^n`, because `y^{|γ|} ≤ (y/t)^n t^{|γ|}` for `|γ| ≥ n`; the cluster sum at `t` is bounded by their `Gas.absolute` (`abs_logSum_sub_le`, for any gas and any set of labels). No lower bound on a cover number is used. `fib`, the size of the kernel of reduction mod `n`, stays an abstract number. Open in (D): the time covering of fibre two for `G(0)`.

**Doubling the time period: the covering of fibre two for `G(0)`** (`TimeCoverPoly`, `TimeCoverClusters`, `TimeCover`, 2026-11-20; receipts `scratch_timecover/axioms.out`, `verify_status.out`, `verify_axioms.out`). Step (D) of `scratch_z2sectors/PLAN.md`, third part; with it (D) is done. On the tori `(M; n, n, n)` and `(2M; n, n, n)`, `n ∣ M`, for every `t ≥ y` at which `SignedGasReady.log_xG`'s readiness holds on both and every `r` with `2r + 4 < M`: `|2 log G_M(0) − log G_{2M}(0)| ≤ (y/t)^{r+2} (2 budget(K_M) + budget(K_{2M}))`, with `budget K = n⁴ γ (1 − 4γ)⁻¹`, `γ = 972 K t e^{81(a+1)}` and `K` the `fib` of each torus (`time_defect_le`); at `M = n ≥ 5` the exponent is `(n − 5)/2 + 2` (`time_defect_le_self`). It is the cubic doubling argument (`TorusCover`, `TorusPoly`, `TorusClusters`, `DualStart.closedSum_defect_le`, fibre 16) with only the time period doubled and the time distance `td` in place of the separation. `TimeCoverPoly`: a covering of tori whose periods divide and agree off the time axis (`TimeCov`), `proj` coordinatewise by `ZMod.castHom`, injective on a time window (`proj_inj`), with lifts (`liftAt`); the cube coboundary, adjacency and closedness go down and up (`d2_proj`, `closed_proj`, `closed_lift`), so polymers within the radius project and lift and their clashes correspond (`projPoly`, `liftPoly`, `clash_proj_iff`). `TimeCoverClusters`: the cluster sum shared out by root face and split at the radius (`logSum_split`), the near part of a face equals that of its projection (`term_projClu`, `nearEquiv`, `anear_proj`), summed over the faces it is the fibre size times the base's (`sum_anear_eq`); a cluster with nonzero coefficient is connected, so one reaching time distance `d` from its root holds at least `d + 1` faces (`reach_faces`), and pays `(y/t)^{r+2}` from its own activity against their `Gas.absolute` at `t` (`term_le_ratio`, `abs_sum_bfar_le`; no cover number). `TimeCover`: the slab tori are such a covering of fibre two (`slabCov`, `fibK_slab`), and the assembly. Open on this line: (E), the count of the cycles in a coset, `fib = M/n`, and the assembly into `SectorProduct.jointExistenceWithGapAt₂`'s second input.

**The `ℤ/2` input discharged: the terminal at `SO(3) × ℤ/2` from the time defect of `SO(3) ⊕ 1₄` alone** (`CycleCount`, `CycleDefect`, `CycleDoor`, 2026-11-20; receipts `scratch_cycle_e/axioms.out`, `verify_status.out`, `verify_axioms.out`). Step (E) of `scratch_z2sectors/PLAN.md`, the last; that plan is complete. `CycleCount`: on every torus with four periods the closed link fields are the gradients times the four windings, `|ker d1| = 2^{V+3}` (`card_kerM`; upper bound by the tree-gauge argument of `Z2Count` ported, lower bound by `grad f + wind ε`), so there are `2^{3V+3}` 2-cycles (`card_kerT`); the coordinate torus of the plane `(i, t)` is a 2-cycle meeting the sheet of `j` once when `i = j` and not otherwise (`xtorus_mem_kerT`, `xtorus_dot_sheet`), so the intersection map onto `(ℤ/2)³` is onto and every sector has `2^{3V}` cycles (`card_sectorCycles`, `card_sector_slab`), the count at `2M` the square of the count at `M` (`card_sector_double`); and `fib = M/n` on `(M; n, n, n)` (`fib_slab`, `fib_self`, `fib_double`). `CycleDefect`: from finite sets with `|T₂| = |T₁|²` and summands within `ε` of a common logarithm, `2 log Σ_{T₁} − log Σ_{T₂} ≤ (2L₁ − L₂) + 2ε₁ + ε₂` (`log_sum_defect_le`); with `SignedTail.log_xG_sub_le` and `TimeCover.time_defect_le_self`, both cycle sums are positive and `2 log S_e(n) − log S_e(2n) ≤ (y/t)^{(n−5)/2+2}(2 budget(K_n) + budget(K_{2n})) + 2 epsTail(K_n) + epsTail(K_{2n})` (`cycleSum_defect_le`). `CycleDoor`: for `n ≥ 5`, `β ≥ 875` and `P ≤ n` that bound at `4β/7`, with `t = e^{−4β/7}`, is at most `e^{−P}` (`cycle_input_at`); along their families `β ≥ 875` on every lattice (`beta_ge`, from their band and `final_bar_gt`) and `period ≤ side` (`period_le_side`), so the second input of `SectorCycles.jointExistenceWithGapAt₂_cycles` holds with `Δ = 1` (`cycleInput₂`), and **`jointExistenceWithGapAt₂_of_SO`** gives `ConnectedStart.JointExistenceWithGapAt gauge₂` from the first input alone: the time defect of `SO(3) ⊕ 1₄` falling like `e^{−Δ·period}` along every penalty-one family. That input is line A's start at a connected centreless group and is open.

**The time defect of `SO(3) ⊕ 1₄`: a coupling-uniform door, and the all-group inputs below line A's start refuted** (`SO3Defect`, 2026-11-20; Tom: "deploy an opus on the so(3) time defect"; an Opus agent's module, recompiled here: no error, no warning, 17 theorems on the standard axioms, `scratch_so3_defect/verify_main.out`, `verify_axioms.out`; its map and what it tried are `scratch_so3_defect/NOTES.md`). The input itself, the first input of `CycleDoor.jointExistenceWithGapAt₂_of_SO` (`SOTimeDefectAt`), is not proved. **The door:** `timeDefect_le_two` (the time defect at the cube is at most twice the cubic doubling defect); `SOTimeMixing X K` (at every `β ≥ 0` and every side `n ≥ X(2β)` the time defect of `SO(3) ⊕ 1₄` is at most `K e^{−n/X(2β)}`; no family in it) with `MixingLengthAt gauge₂ X` gives the input (`soTimeDefectAt_of_mixing`) and the terminal at `SO(3) × ℤ/2` (`jointExistenceWithGapAt₂_of_mixing`, `_of_expMixing` for `X = C₀e^{κb}` with `2κ·slope < 1`, `_of_pinnedSO`); it follows from the cubic mixing of `SO(3) ⊕ 1₄` or of `SO(3) × ℤ/2` (`soMixing_of_pinnedSO`, `soMixing_of_pinned₂`, by `partition_eq₂`). It is stronger than the target, being uniform in `β` and `n`. **Refuted, each a corollary of `TwoComponent.not_ownStart`:** `MixingByGroup`, `IterationByGroup`, `ReferenceIterationByGroup`, `FamilySplitStart`, `FamilyDirectionalStart`, and `PinnedMixing X K ∧ MixingLength X` for every `X`, `K` (`not_mixingByGroup`, …, `not_pinnedMixing_and_length`); and `PinnedMixingAt gauge₂ X K` whenever `X(60) > 0` (`not_pinnedMixingAt₂`). These are asked of every simple `GaugeGroup`, and the deconfined `ℤ/2` of a two-component group keeps the defect above a constant; their doors need restating for connected groups. **φ⁴ (Tom: "is it s phi^4 time defect"), from the notes §4:** the spectral pieces exist (`Spectrum.Z_eq`, `exp_p`, `s_le`, `p_le_two_s`, `exp_p_ladder`), the identity `defect = 2 log(1 + s_N) − log(1 + s_{2N})` is inside `p_le_two_s` and not a theorem of its own, `Tr Z² − e² = s_{2N}`; the nonnegativity of that square gives `D ≤ 2 s_N` and `defect_nonneg` comes from the opposite inequality, neither the bound `e^{−Δ·period}`; it restates the target as decay of the excited trace. Not proved, the agent's claims only: that `FamilyPeriodRate` and `FamilyPeriodDefect` are false at `gauge₂` (route in the notes §2c).

## Letters as bits: the `ℤ/2` code of the torus and the codes of the doubling cell (2026-11-19)

Tom, 2026-11-19: "the words is the code right"; "the code is letter the calender is time, and the words is that
ordering"; "CAN YOU try and make that connections"; "doubling the torus gives the more matrixes and stack and increases
dimensions up". Modules `FlatCode`, `CellCode`; axioms receipt `scratch_z2vacua/compile_code.out` (standard).

**What their letters are.** A letter of their words (`Register.Token`) is a degree and a coefficient vector in the
space of local gauge-invariant field polynomials (`Labels.Frame`), placed at strictly increasing times: words are
letters in time order. They are not bits, and no theorem makes them so for a general group.

**Where the letters are bits.** In the `ℤ/2` sector of `TwoComponent` a link variable is a bit, a plaquette is a
parity check (`Z2Torus.d1` is the parity-check matrix), the Wilson action is twice the weight of the syndrome
(`Z2Gauge.energy_sig`), the partition function is its weight enumerator (`Z2Gauge.partition_eq`), and the duality of
`Z2Vacua` is the MacWilliams identity (`Zs_cycles`, from `Z2Poisson.poisson`). `FlatCode` counts the code: the flat
fields number exactly `2^{n⁴+3}` (`card_flat`); every flat field is a gauge field plus `∑ h_ν theta_ν`, its four
holonomies (`flat_decomp`); a flat field with trivial holonomy is a gauge field (`exact_of_hol`). Up to gauge there
are sixteen code words, `(ℤ/2)⁴`; on a slice, the three spatial ones are the eight vacua of the counterexample. Doubling
`n → 2n` keeps them and lengthens every circle.

**The doubling cell carries the codes.** Doubling the torus puts a cell of side two under each site; their `Site 2`
is that cell, `(ℤ/2)⁴`. `CellCode`: a `ℤ/2` field on `(ℤ/2)^m` whose four corners sum to zero on every plaquette is
exactly an affine field, in every dimension (`plaqEven_iff_affine`, the Reed–Muller code `RM(1, m)`, `2^{m+1}`
words, `card_plaqEven`). On the cell `2³`, sites in binary order, these are the Hamming code `[8, 4, 4]` of
`E8Names` (`hamming_eq_cell`, by the kernel): Turyn's generators `255, 240, 204, 170` are the constant and the three
coordinates of the cell. On `2⁴`, their `Site 2`, every nonconstant word has weight `8` (`weights_four`):
`[16, 5, 8]`. Doubling the cell in one direction is Plotkin's `(u, u + v)` (`doubling`): length `×2`, dimension `+1`,
distance `×2`. Three cells `2³` give the Golay code (`golay_three_cells`, with `GolayTuryn.turyn_eq_golay`).

| Object | Code | Lean |
|---|---|---|
| the coarse plaquette's closed surface (7 plaquettes) | Fano, `[7, 4, 3]` | `CoarseFano.surface_code_eq_hamming_puncture` |
| the doubling cell `2³` | Hamming `[8, 4, 4]` = `RM(1, 3)` | `CellCode.hamming_eq_cell` |
| their `Site 2` (`2⁴`) | `RM(1, 4)` = `[16, 5, 8]` | `CellCode.weights_four`, `doubling` |
| three cells `2³` | Golay `[24, 12, 8]` | `CellCode.golay_three_cells` |
| the flat `ℤ/2` fields on their torus | `[4n⁴, n⁴ + 3]`, sixteen classes up to gauge | `FlatCode.card_flat`, `flat_decomp` |

**Not here.** The cell's code is a set of `ℤ/2` fields on sites, not a set of their letters; it is not the Wilson
weight of a cell. Nothing here is on the route to the sorry.

**Their letters carry the bits, for every gauge group** (Tom: "letters = bits, general group"; "prove it"; "so its the
strong force that glues the plaquets together"; `LetterBits`, receipt `scratch_z2vacua/compile_letters.out`). Their
letters are polynomials in the radial Taylor jets of the potential (`YM.Labels.Taylor G j`). The jets of order zero
are the plaquette components of the field strength, `F_{μν} = A_μ(e_ν)` with values in the Lie algebra: the radial
gauge makes them antisymmetric (`radial_antisymm`) and they determine the jet (`order_zero_is_plaquettes`). Their
reflections act on each by its plane's vector (`plaquette_letter`: `F_{μν} ↦ (−1)^{s·(e_μ+e_ν)} F_{μν}`,
`plaquette_letter_face`: the word `Z2FluxFano.faceVec q`, a point of `TwistFano`'s Fano plane). A gauge rotation
commutes with every reflection (`colour_glues`): colour, what a gauge-invariant letter contracts, acts inside each word;
the bits are the planes'. Words add under products (`word_mul`), and three plaquette letters make a reflection-invariant
word exactly when their planes close (`triple_invariant_iff`, a Fano line); two complementary planes give all four axes
`ℓ`, the pseudoscalar `F_{01}F_{23}`. Not here: the words of the higher jets, and their chosen basis letters (which
need not be reflection eigenvectors).

## Two threads pin a twist, and the `O(3)` uniqueness mechanism (2026-11-22)

Tom, 2026-11-22: "maybe we should bring some of it in.. its not reflection positivity for us because it matter in rhlean
it more about the vaccume stabiliyt and light/photon mass is created from gravity and defect and distorition"; then
"Two-thread pinning". Modules `TwoThreads` (ported from rh-lean, `TwoThreads.pin.diff`), `TwoScales`; axioms receipt
`scratch_twothreads/axioms.out` (all 28 theorems on `propext`, `Classical.choice`, `Quot.sound` or fewer).

**What was brought in.** rh-lean's `PrimeDimensions` and `CrossThread` (2026-11-21), with `lam` and two lemmas from its
sealed `LightCone`; every proof compiles unchanged at this pin. The logarithms of distinct primes are independent over
`ℤ` (`log_primes_independent`), so the line `t ↦ (t log p)_p` closes in no torus of two primes (`line_never_closes`). A
mode `s = σ + iγ` has at `p` the eigenvalue `p^s + p^{1−s}`: a boost by `(σ − ½) log p` and a twist by `γ log p`. The
photon's deficit is minus a boost and never comes back (`photon_deficit`, `boost_never_returns`); a twist comes back near
zero (`twist_returns`); a twist `πa/b` lines up with the photon's axis once every `b` rungs and an irrational one never
(`aligned_iff_dvd`, `never_aligned`). Real at `2` and at `3` together means on the line or not twisting
(`two_threads_iff`): a twisting mode real at two primes is pinned (`twisting_pinned`).

**What it is for.** `PLAN.md` §2 B listed the `O(3)` paper's uniqueness argument as reading owed (B2). Read: it proves
that the continuum limit does not depend on the offset, and that it is rotation invariant, by two descriptions of one
cutoff. One more step shifts the offset by `γ` and scales lengths by `2ᵏ`; an inclined first step shifts it by `d`,
scales by `1/5` and rotates by `ϑ`, `cos ϑ = 3/5`. That is the two-thread pinning twice. In `TwoScales`:
`const_of_two_periods` (a continuous function with two periods of irrational ratio is constant, from Mathlib's
`dense_addSubgroupClosure_pair_iff`), `ratio_irrational_of_scales` and `independent_of_prime_powers` (scale factors that
are roots of powers of two distinct primes give incommensurable periods), **`const_of_two_scales`** (the mechanism),
`o3_scales_independent` (the paper's `2ᵏ` and `1/5`), `two_three_scales_independent` (one doubling against a block by a
quaternion of norm `3`, the threads `2` and `3`), and the rotation: `gauss_pow_ne` (`(3 ± 4i)ⁿ ≠ 5ⁿ` in `ℤ[i]`, by the
map to `ZMod 5` sending `i` to `2` or `3`), **`three_four_five_irrational`** (`cos ϑ = 3/5` gives `ϑ/π` irrational),
**`invariant_of_three_four_five`**.

**What it is not.** Not a door. For their family it needs limiting objects indexed by an offset, continuous in it, with
two descriptions of one cutoff (a doubling and a block by a non-cubic similarity of `ℤ⁴`); in four dimensions the
rotation step needs a dense subgroup of `SO(4)`. The paper's local form (relations on an interval, extended to `ℝ`) is
not written. `VacuumUnique` and `OneScaleGap` are open as before; nothing here is a step on `WordLossContraction`.

## The Ricci-scaling door at the bottom rung (2026-11-22)

Tom, 2026-11-22: "Mass from defect and distortion (WidenRicci, FlowedPrimes). Dilating the photon's leg adds a mass,
(1 − λ⁻²)/4 (poleOp_dilate). The open step is 'the defect between the flowed metric and the rigid primes'. The door
widen_of_ricciScaling says: positive approximants whose defect shrinks by e^(−δ) at each flow step force positivity at
the end." Modules `RicciScaling` (ported from rh-lean, `RicciScaling.pin.diff`), `ProofPath` Part IX; axioms receipt
`scratch_flowdoor/axioms.out`.

**What was brought in.** From rh-lean's `WidenRicci` the parts that use Mathlib only: the dilation `log(n+1)/log n` of
a widening step and its Ricci time `(λ² − 1)/2` (`ricciEigen_dilation`, `prod_stepDilation`, `ricciTime_path`), and
**`poleOp_dilate`**: on `h(·/λ)`, `−d²/dw² + ¼ = λ⁻²(−d²/du² + ¼) + (1 − λ⁻²)/4`, the mass a dilation adds. From
`FlowedPrimes` and rh-lean's `BanachWiden` the door, abstracted from rh-lean's Weil form to any target `W`:
**`nonneg_of_ricciScaling`** (numbers `Q k ≥ 0` whose distance to `W` contracts by `e^{−Δ_k}`, `Δ_k ≥ δ > 0`, force
`W ≥ 0`), the flow `flowFamily W Q0 t k = W + e^{−kt}(Q0 − W)`, `flowFamily_scale`, `flowFamily_pos_iff`. All 17
theorems on the standard axioms.

**Where it fits here, read against the pair.** Not P2. While a cell is stiff, one doubling drops a pair's stiffness by
at most `2 log 2` (`pair_drop_le`), the running's step (`flow_doubling_step`): a bounded drop, so no fixed factor
`e^{−δ}` holds there. Near disorder the pair squares (`pair_double_le_sq`), faster than any fixed factor. The door is
the shape in between, the soft regime. In `ProofPath` Part IX: `StiffContractsBelowAt g θ δ` (below `θ`, one doubling
multiplies a cell's stiffness by at most `e^{−δ}`); **`stiff_flow_below`** (the bounds along the doublings are
rh-lean's flow to `0`, `flowFamily 0 θ δ k`); **`contractsBelow_of_corePair`** (the core pair below `θ < 4` gives it,
`e^{−δ} = θ/4`); **`iteratesFrom_of_flowDoor`** (P2 at one threshold `θ₁` and the contraction below it bring a cell of
any stiffness to any `θ > 0` within a fixed factor of the side); `FlowDoorConnected` (open), `flowDoorAt_of_flowCore`
(the flow above and the core below give it); doors **`jointExistenceWithGapConnected_of_flowDoor`**,
**`jointExistenceWithGap_of_flowDoor`** (route R8ᶠ). The four lemmas are on the standard axioms; the doors carry P1, P3
and P4, which are `sorry`.

**What it gains and what it does not.** P2 is asked at one threshold instead of every one, and below it a fixed
contraction instead of the core pair's squaring. `FlowDoorConnected` is open; so are P1, P3, P4. The mass of a dilation
is ported and not read on their kernel: nothing here says what a doubling of the lattice does to the generator of their
transfer, and nothing here is a step on `WordLossContraction`.

## The marked logarithm identity, one mark (2026-11-22)

Tom, 2026-11-22: "Local: the words"; "Yes, dig for it"; "Yes, build it". Module `MarkedLog`; axioms receipt
`scratch_markedlog/axioms.out` (all ten theorems on `propext`, `Classical.choice`, `Quot.sound`).

**What the dig found.** On the word route the local inputs are those of `jointExistenceWithGap_of_descentAbove`:
`ReferenceGapAbove`, `ProjectedInputRef` (from `ReferenceSlabClusters` and `DescentLocal`) and `ConditionalInput`.
`DescentLocal` looked like "the renormalisation group alone". It is not provable from their library as it stands. For
their insertions the descent is exact (`condDown_modeReadout`), so `DescentLocal` asks the locality up to tails of the
reference-level readout, `(marked density at the group) / (density)` (`YM.Multi.modeReadout`). Their density at a level
is `exp(local action) × polymer gas` (`Rep.eval`, with `Lawful` bounds), and both sides of the ratio carry the gas over
the whole lattice: the far polymers cancel exactly when the marked polymer sum has its logarithm identity. That is item
(2) of `ConditionalDecay` too. Their library proves the identity for unmarked real weights only
(`YM.Push.AbsoluteSums.Gas.price_log`, by an ODE on a real interval).

**What is built.** A marked part is a derivative of the real identity in one real parameter per mark; one mark here.
With weights `w₀ + s w₁` and their criterion `Ready` at `‖w₀‖ + (ε + η)‖w₁‖`: `ready_mono` (the criterion holds for
`|s| ≤ ε`), `eta_sum_erase_prod_le` (`η Σ_j v_j ∏_{i≠j} u_i ≤ ∏(u + η v)`, the bound on the derivative of a product),
`hasDerivAt_term`, `norm_termD_le`, `hasDerivAt_logSum` (the cluster series differentiated termwise, Mathlib's
`hasDerivAt_tsum_of_isPreconnected`), `hasDerivAt_total` (on a finite alphabet the total is a polynomial in `s`), and
**`marked_log_one`**: `markedTotal / total = Σ_clusters coefficient · (Σ_j w₁(z_j) ∏_{i≠j} w₀(z_i)) / (m+1)!`.
`markedTerm_eq_zero`: only the clusters that touch the mark contribute. **`marked_tail`**: if the mark sits on
polymers through a site `x`, the clusters of cover number at least `c` weigh at most `η⁻¹ γ (1 − q)⁻¹ e^{−a c}` (their
`log_hit_tail`): the one-mark readout is local up to an exponential tail in cover number, the shape `DescentLocal`
asks.

**What is not done.** A group of `n` insertions needs `n` marks: the mixed derivative and the partition formula. The
tail is in cover number, not yet in the physical distance of `DescentLocal`. The bridge from `markedTotal` to the part
of their `gasPoly` at a fixed field is not built, and at fields with large-field regions their gas is a covered sum,
where only `Covered.exclusion` applies; nor is it shown that their activities with an insertion meet `Ready`. So
`DescentLocal` and `ConditionalDecay` stay open; nothing here is a step on `WordLossContraction` by itself.

## The marked logarithm identity, `n` marks (2026-11-22)

Tom, 2026-11-22: "n marks". Module `MarkedLogN`; axioms receipt `scratch_markedlog/axiomsN.out` (all twelve theorems
on `propext`, `Classical.choice`, `Quot.sound`).

**The placements.** A group of `n` insertions is `n` marks. With marks of weights `L k`, the derivative of a cluster's
product in the strength of each mark in turn places the marks on distinct polymers of the cluster:
`embSum u v = Σ_{e : Fin n ↪ positions} ∏_{j unmarked} u j · ∏_k v k (e k)`. `embSum_cons` (one more mark is a position
not yet taken, by Mathlib's `Equiv.embeddingFinSucc`), `hasDerivAt_embSum` (along `u + t w` the derivative adds the mark
`w`), **`pow_mul_embSum_le`** (`ηⁿ · embSum u v ≤ ∏_j (u j + η Σ_k v k j)` for `u, v ≥ 0`, the one-mark bound
iterated).

**The identity.** `cTerm R b L z = coefficient(z) · embSum (b ∘ z) (L ∘ z) / (m+1)!`; `kappa n L b` is `log total`
differentiated in each mark in turn at `0` (the cumulant of the marks). **`marked_log`**, by induction on the marks:
under their `Ready` at `‖b‖ + (ε + η) Σ_k ‖L k‖`, `kappa n L b = Σ_z cTerm R b L z`. Each step is the step of
`marked_log_one` at the shifted base `b + t L₀`, with the bound `‖cTerm‖ ≤ η⁻ⁿ ‖term at ‖b‖ + η Σ ‖L k‖‖`
(`norm_cTerm_le`) uniform on `|t| < ε`. **`cTerm_eq_zero`**: a cluster that misses one of the marks contributes nothing.
**`markedN_tail`**: if a mark sits on polymers through a site `x`, the clusters of cover number at least `c` weigh at most
`η⁻ⁿ γ (1 − q)⁻¹ e^{−a c}`.

**Still open on the way to `DescentLocal`.** The readout is the moment `part_t total / total`, the cumulant's
exponential: the moment–cumulant formula `Σ_π ∏_{B ∈ π} kappa_B` over the partitions of the marks is not written. Then,
as for one mark: the bridge to their `gasPoly` at a fixed field, large-field regions, `Ready` for their activities with
insertions, and the tail in physical distance.

## The moment–cumulant formula for the marked gas (2026-11-22)

Tom, 2026-11-22: "Yes, build it". Module `MomentCumulant`; axioms receipt `scratch_markedlog/axiomsMC.out` (all
seventeen theorems on `propext`, `Classical.choice`, `Quot.sound`).

**Why.** The readout of a group of insertions is a moment, the marked total over the total; `MarkedLogN` gave the
cumulants. The two are joined here, with marks indexed by a finite set so that sub-collections are subsets and the
order of the marks does not matter.

**What is proved.** `placeS u v S`, the placements of the marks `S` on distinct positions; `placeS_insert` (a placement
of `insert k S` is one of `S` and a free position: `Finset.subtypeInsertEquivOption`, `optionEmbeddingEquiv`),
`hasDerivAt_placeS`, `pow_mul_placeS_le`. The moment `Mo R b W S` (placements on separated families; `Mo_empty` is their
`total`) and the cumulant `Ka R b W S` (the cluster sum; `Ka ∅ = logSum = log total`), each gaining a mark under one
derivative: `hasDerivAt_Mo` (exact) and `hasDerivAt_Ka` (termwise, at a base of level at most `|T|`, with the levels
`Good`, `good_shift`, `good_dom`, `good_dom2` keeping every base inside `Ready` at
`‖b₀‖ + ((|T| + 1) ε + η) Σ_T ‖W‖`). **`moment_cumulant`**: for `k₀ ∈ T`, `S ⊆ T ∖ {k₀}`,
`Mo (insert k₀ S) = Σ_{U ⊆ S} Ka (insert k₀ (S ∖ U)) · Mo U`. The base is `d/dt log total = total′ / total`; each step
differentiates the identity along the next mark and regroups the subsets of `insert k S` by whether they contain `k`.
So every readout `Mo T / total` is a polynomial in the cumulants of the subsets of `T`, and each cumulant is a sum over
the clusters touching all its marks (`cTermS_eq_zero`), local up to an exponential tail.

**What remains for `DescentLocal`.** The bridge from `Mo` to the part of their `gasPoly` at a fixed field, with the
large-field regions where their gas is a covered sum; `Ready` for their activities with insertions; the tail in
physical distance. Nothing here is a step on `WordLossContraction` by itself.

## The readout at a field with no large-field flags (2026-11-22)

Tom, 2026-11-22: "Yes, start it" (the bridge from the readouts to their polymer sum `gasPoly`). Module
`QuietReadout`; axioms receipt `scratch_quietreadout/axioms.out` (`propext`, `Classical.choice`, `Quot.sound`).

**What their polymer sum is at a fixed field.** `gasPoly` sums over the families of packs in
`Pack.clears (flags U)`: packs with disjoint zones whose flagged sites, each nonempty, are together exactly the
large-field flags of `U`. Every pack is forced by a flag. The small-field polymers are already in the exponent, which
cancels in every readout. With no flags only the empty family clears (`clears_empty`): `gasPoly_quiet` and
`gasUnit_quiet` (the polymer sum and its normalisation are `1`), **`readout_quiet`** and **`modeReadout_quiet`**
(the readout of a group is the part at the group of the bulk factor, the product over the groups of `1 +` the bulk
part of the pulse), `polymerTerm_quiet` (the polymer term of `many_connected_split` is `0`).
`readout_eq_bulk_gasUnit` is the split at every field.

**The bulk parts are local up to tails.** Their exported bound on the pulses (`Rolling.accepts`) is a `Credit` on
the sites of the group: a constant plus a `Banked` sum of masked pieces, each reading a support `T ⊇ X`, with
`∑ exp((supportExponent + r) · coverNumber T) · b ≤ c`. `masked_localOn`: a masked piece reads its support and the
plaquettes touching it (`flags_agree`). **`Banked.truncate`**, `Credit.bulk_truncate`: the pieces of cover number at
most `L` read only `reach B L X` and are within `c · exp(−(supportExponent + r)(L + 1))` of the whole, at every field.
`subset_halo_of_cover`: such a support lies within lattice separation `L (4B + 2) + 2B` of each point of `X`
(`Corona.extent`). `markSize_prod_le`, `markSize_prod_sub_prod_le`. **`bulk_part_local`**: the part at a group of
the bulk factor is within `(∑ c_T) · exp(−supportExponent (L + 1)) · ∏ (1 + 2 c_T)` of a function reading only the
reaches of the groups inside it, at every field. **`modeReadout_quiet_local`**: for their `Rolling`, at every level
of the descent, the readout of a group at a field with no flags is within that bound (their prices) of such a function.

**What this corrects.** `MarkedLog` (and `PLAN.md` B2 before this entry) said that the readouts carry the global polymer
gas, so `DescentLocal` needs the logarithm identity for the marked polymer sum. At a field with no flags the polymer
sum is `1`: the readout is the bulk factor's part exactly, local up to the tails of their own `Credit` bound. The
resummation of the unforced polymers (`Covered.exclusion`) with its marks is part of their step, which their `rolling`
proves. `MarkedLog`, `MarkedLogN` and `MomentCumulant` are not on this path. The docstring of
`YangMills.ConditionalDecay` tried the marked identity "for fields with no large-field region"; there the polymer
term is `0`.

**What remains for `DescentLocal`.** (1) Fields with flags: the readout is `∑_{t₁ ⊔ t₂ = t}` (bulk part at `t₁`) ·
(normalised polymer sum at `t₂`); for nonempty `t₂` the marks sit on packs whose zone contains the group, exponentially
small in the distance to the flags, times a ratio of covered sums with that pack pinned, for which their library has no
bound. (2) Lattice separation at a level to physical distance at the reference level. (3) Their `Rolling` down to the
reference level: their `rolling` needs the points of a group `Spaced` (separation at least `coverSize²`) at every level,
and `DescentLocal` asks for groups at any separation `η > 0`.

## Where their descent can stop: the spacing of a group across the levels (2026-11-22)

Tom, 2026-11-22: "The spacing first" (the third open piece of `DescentLocal` after `QuietReadout`). Module
`LevelSpacing`; axioms receipt `scratch_levelspacing/axioms.out` (`propext`, `Classical.choice`, `Quot.sound`).

**The question.** `DescentLocal` asks the readouts of a group at the reference level `0`, for groups of every
physical separation `η > 0`. Their `rolling` builds the descent from the cutoff down to a level `i` only if the
points of the group are `Spaced` at every level from `i` up: lattice separation at least `coverSize m ²`, with
`coverSize m = ⌈(log β̂ m)²⌉` and `β̂ m = bar + slope · log (den m)`. Their `sectioning` gives the other per-level
hypothesis, `Locale`, only for all levels from some level on.

**What is proved.** `separation_embed` (their embedding multiplies separations exactly by the block factor),
`separation_chain` (`sep_N · den m = sep_m · den N` along embedded chains), `norm_place_le` (physical distance at
most `2 · mesh · lattice separation`), **`coverSize_sq_le`** (`coverSize m ² ≤ c · den m` for all large `m`, every
`c > 0`: the cover size is of order `(log log den)²`). **`spaced_of_separated`**: for every `η > 0` there is `j₀`
such that every group carried from the level-`j` lattice (`j ≥ j₀`) to the finest one by their embeddings, with
distinct points at physical distance at least `η`, is `Spaced` at every level from `j` to the cutoff: the hypothesis
`hh` of their `rolling`. **`rolling_of_separated`**: so their `Rolling` exists down to every such `j`, given the rest
of their hypotheses (`C.ref d ≤ j`, `Locale`, `Mint`). `not_spaced_of_lt`.

**What it says about `DescentLocal`.** At level `0` the mesh is `1` and `coverSize 0 = ⌈(log bar)²⌉`, so their descent
reaches the reference level only for groups whose points are at least `⌈(log bar)²⌉²` apart there (sup norm), a large
distance at weak coupling. For separation `η` it stops at a level `j₀(η)` that gets finer as `η` shrinks. So the
readouts can serve `DescentLocal` only at the levels `j ≥ j₀(shape)`, the form `ProjectedDecay` (one level per shape)
and `ProjectedDecayOn` already have. Moving the level moves the slab gap with it: `ReferenceSlabClusters` is then
needed at level `j₀(η)`, at arbitrarily fine levels with one rate as `η → 0`. That is the record's `LevelTransfer`
(clustering at level `0` gives clustering at every level), open. Not done: the level-`j` form of
`projectedDecay_of_slab`.

## Line B's door at the levels where the descent stops (2026-11-22)

Tom, 2026-11-22: "Restate the door". Module `LevelLocality`; axioms receipt `scratch_levellocality/axioms.out`
(`propext`, `Classical.choice`, `Quot.sound`).

**Why.** `LevelSpacing` showed that their descent reaches, for a group of physical separation `η`, the levels from some
`j₀(η)` on, and not the fixed reference level. The door of `ProjectedLocality` asks the slab gap and the locality of the
descent at level `0`. Here both are stated at a general level `j`, and the locality only from some level on, per shape,
which `ProjectedDecay` allows.

**What is proved.** `SlabClustersAt C j Δ` (the slab gap at level `j`, uniformly in the cutoff `N ≥ j` and the volume;
`referenceSlabClusters_iff_zero`: at `j = 0` it is `ReferenceSlabClusters`). `DescentLocalAt C κ j v w M η` (the body
of `DescentLocal` at level `j`; `descentLocalAt_zero`: `DescentLocal` is its form at `0`) and `DescentLocalAbove C κ`
(for every shape, at every level from some `j₀` on). **`projected_le_at`**: at one level the two bound the projected
term at rate `min(Δ/4, κ/8)` (the proof of `projectedDecay_of_slab`, carried to level `j`). **`projectedDecay_of_levels`**:
the slab gap at every level from some level on, with one rate, and `DescentLocalAbove` give `ProjectedDecay`;
`projectedInputRef_of_levels`. **`jointExistenceWithGap_of_levelLocality`**: the slab gap at every level with one rate,
`DescentLocalAbove` and `ConditionalInput` give `JointExistenceWithGap`.

**What the inputs are.** `DescentLocalAbove` is the form their descent can serve (`rolling_of_separated`,
`modeReadout_quiet_local`); still open in it: fields with flags, lattice separation to physical distance at level `j`,
and points of the finest lattice not carried from the level-`j` lattice. The slab gap at every level with one rate is
the content of `LevelTransfer`, open; like the level-`0` gap it needs reflection positivity of the level laws (F2).
No input is proved here.

## Build

    lake exe cache get
    lake build WilsonPublic YMGap

The first `lake build YMGap` compiles their copied library: about 80 minutes for the first 6,573 files and about
an hour for the remaining 2,888 on an Apple M5 Pro, 41 GB under `.lake/build`.

## Not here

No proof of a gap of the continuum theory, and none at weak coupling. Background, the list of thesis mechanisms and the physical account of their proof are in
`thesis_final/09_strong_yangmills_qed_precision/OPENAI_YM_THESIS_MECHANISMS_2026-11-14.md`.
