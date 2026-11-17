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
| `Δ ≤ 2⁻¹⁰` at one physical box (T8) | §1 below | the trace route's input |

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
| T3 | Join T1 and T2: a family of finite spectra indexed by the spatial period, with `Z(n, w) = Σ λ_i(w)ⁿ` and the same in the other direction, satisfies `Positivity` | next; needs the statement that the two directions give the same `Z` |
| T4 | Countably many eigenvalues (a trace-class positive operator) in T2 | next; `tsum` in place of the finite sum |
| T5 | Four directions in T1. The defect is `16 log Z(n) − log Z(2n)` on the hypercubic torus, with four one-direction defects | to do; the algebra of `trace.tex` Proposition "Rectangular doubling criterion" with four directions; read `finite-volume.tex` for whether their Proposition is already for any dimension |
| T6 | Wilson tori with four different periods, and the transfer operator in each direction: positive, trace class, `Z = Tr Kⁿ`. The submission's lattice has one side length, so this is new lattice code here; reflection positivity in every direction is `reflection_positive_wilsonLaw` after a relabelling of axes | to do; the largest piece of construction. In their library: `YM.Slice.reflected_positive`, and the transfer-operator representation used in their Theorem 5.1 (locate) |
| T7 | From the gap of the transfer operators at every volume to `LatticeGapAbove` and `VacuumUnique` for their family (the slab estimate and the plane limit of `trace.tex` §"Local insertions and the volume limit"), then `OneScaleInequality` by the split | to do; this is where the two halves of the split are both produced. Since `PhaseGap.lean`, `LatticeGapAbove` alone is enough for the terminal |
| T8 | **The input**: `Δ ≤ 2⁻¹⁰` at one box of fixed physical size along the family. Stated as a named open statement on the Wilson partition functions, replacing `wordLossContraction` | open (physics). Nothing here proves it. In two dimensions it came from exact renormalisation; here it would have to come from control of `log Z` at the physical scale |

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

1. T3, T4 (close the abstract trace argument in two directions).
2. T5 (four directions).
3. A3 (the area statement on two copies of the lattice law), then B1 and A1.
4. T6, then C1 (Wilson tori with unequal periods; the twist as a trace).
5. T7 and the restatement of the open statement as T8.
6. C2–C4. C5 and D1 are research questions, not steps.
