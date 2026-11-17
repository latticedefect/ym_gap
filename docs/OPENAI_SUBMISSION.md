# The OpenAI Yang–Mills Lean, and what this project is trying to add to it

Written 2026-11-17 from four sources, each marked where it is used:

- **[L]** the Lean in this folder, read for this page: `ChallengeSpec.lean`, `Construction.lean`, `Solution.lean`,
  `ContactSpec.lean`, the head of `HierarchyBridge.lean`, `YM/Spec/Final.lean`, the module docstrings of the small
  folders of `YM/`, and the statements of `YMGap/` as the kernel prints them (`dag/statements.jsonl`);
- **[R]** their own README (`yang-mills-group/YM`, `submissions/openai-20261028/submission/README.md`);
- **[A]** the group's assessment of 10 November 2026 (`docs/assessment-1.pdf` of the same repository; pages 1–18
  read: Part I and §9–11 of Part II. Pages 19–35, the verification records and the glossary, were not read);
- **[rec]** what earlier sessions recorded in this repository and was not checked again today.

The copy of the assessment and of their repository is in `~/Developer/rh-lean/intake/raw/yangmills_ym/`.
Counts and the index of their library are generated: `dag/THEIR_LIBRARY.md`.

## 1. What is in this folder

The submission of 28 October 2026, copied byte for byte from `yang-mills-group/YM @ 55ba9fc`: the three public
statement files, eight bridge and theorem files, and `YM/` (9,456 files, 985,872 lines). The 9,467 files were
checked against `SPEC.sha256` on 2026-11-17 and all match. Lean 4.32.0, Mathlib `81a5d25` (their pin). Their
`YM.lean`, `Verify*.lean`, `ConcreteSU2.lean` and reference `Challenge.lean` are not copied.

## 2. What they prove

**The public theorem [L].** `YangMills.jointExistence : JointExistence` (`Solution.lean`), where

    JointExistence := ∀ g : GaugeGroup, g.IsSimple → ∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q, StrictMono q ∧ ∃ T : Hierarchy C, T.Properties (p ∘ q)

For each compact matrix group with simple Lie algebra there is one family of Wilson lattice theories; for every
sequence of volumes there is a subsequence and one *hierarchy* `T` on it. `T.Properties` has four fields:

| field | what it says |
|---|---|
| `wilson` | the correlations of `T` in the mixed state (`correlation none`) are the limits of the lattice family's renormalised insertions: mesh to zero at fixed volume, then volume along the subsequence |
| `reconstruction` | `T.Reconstructed`: the selected phase is a Wightman theory (`theory.Axioms`), with faithful fields; the phases are indexed by a compact space `Character` with a probability measure of full support; the mixed correlation is the integral of the phase correlations (`mixture`); analytic continuation to the ordered tube, with the selected phase's Euclidean correlations at imaginary times (`root`) and its Wightman functions at the real boundary (`boundary`) |
| `ope` | an operator product expansion with one system of coefficients, bounds on coefficients and remainder, uniform in the phase |
| `nonfree` | the centred trace of the stress tensor has two-point function `~ 3 dim 𝔤 / (π⁴ r⁸ log² r)` at short distance, and no finite sum of free mass-shell profiles equals it |

`WilsonRegularity` has asymptotic freedom in the form `β / log(1/a) → slope > 0` (`running`), and continuity,
gauge invariance and finite support of the insertions.

**The detailed theorem [L].** `YangMills.constructed` (`Construction.lean`) is what the public theorem projects
from. For every penalty `b > 0` it gives a family `C : YM.Family g.core` with `C.Makes` (their renormalisation
group certificate), and for every order of limits a table `S`, a `Final C o S`, a reader `Q` for the OPE, and
`(hierarchy F Q).Properties`. `YM.Spec.Final` (`YM/Spec/Final.lean`) is the bundle everything of ours quantifies
over:

| field of `Final` | what it holds |
|---|---|
| `calibration` | the stationary and reset witnesses that calibrate the steps of the Wilson trajectory |
| `room : Seed` | `cutoff : C.Makes`; the ordered and generic point limits; the hierarchy `kernel`; the cell and rank estimates |
| `sector : Algebra` | derivatives, rotations and the stress tensor on the field quotients |
| `α : OS.Selection S` | the phase decomposition: the space of characters, its measure, the selected point; `α.room` is the Osterwalder–Schrader space of the mixed table |
| `phase` | the local laws (Ward identities, conservation) and the phase certificate |
| `B`, `A`, `action`, `realization` | the contours, the Wightman theory and its relation to the selected phase |

`hierarchy F Q` (`HierarchyBridge.lean`) reads the public `Hierarchy` off `F`: `correlation s v x := S.useAt
(spectator F s) x v`, `Character := F.α.space.X`, `selected := F.α.atPoint`.

**Axioms.** `propext`, `Classical.choice`, `Quot.sound` for `constructed` and `jointExistence`, as built in this
project [rec, README of 2026-11-15] and as the assessment found: 100,168 of 250,319 declarations are reached by
the 17 headline theorems; no project axiom, no `sorryAx`, no `unsafe` [A §9.1].

## 3. How the proof goes

From the assessment [A §4–7]; the folder names on the right are from the docstrings [L] and are a guide, not an
audit. Their names are not descriptive (`Bid`, `Push`, `Ovens`); the index is `dag/THEIR_LIBRARY.md`.

| step | what is done | where in `YM/` |
|---|---|---|
| 1. The lattice | Wilson's law `Z⁻¹ exp(−β Σ(1 − Re tr U_p / m)) ∏ dU` on a periodic lattice, gauge group a closed matrix group | `Gauge`, `Lattice`, `Wilson` |
| 2. The ultraviolet limit at fixed volume | a block-spin renormalisation group in Bałaban's manner, with a gauge fixing that keeps the lattice symmetries; the marginal coupling follows the one-loop flow, the irrelevant terms are bounded through the map; the renormalised insertions converge as the mesh goes to zero along the chosen sequence of spacings | `RG` (`Block`, `History`), `Branch`, `Pressure`, `Source`, and the bulk of the library: `Next`, `Push`, `Work`, `AnalyticNext`, `AnalyticBridge`, `PhysicalNext`, `RG08`, `UVNext`, `UVExtension` |
| 3. The infinite volume, by compactness | local bounds and equicontinuity uniform in the volume from reflection positivity, chessboard estimates, the transfer operator and Cauchy estimates; Arzelà–Ascoli; **a subsequence**, and the limit is not shown to be independent of it | `Slice`, `TimeKernel`, `Cells` (`Chess`), `Extraction`, `FullVolume` |
| 4. The phases | the limit `S^mix` is decomposed over a compact space of characters, `S^mix = ∫ S^ξ dν(ξ)` (Gelfand, Riesz–Markov, on the algebra generated by time-translated words on the vacuum subspace); each `S^ξ` clusters | `OS`, `Heat`, `Ground`, `Phase`, `EveryPhase` |
| 5. Reconstruction | their own Osterwalder–Schrader theorem, applied to each phase: Wightman axioms with a unique vacuum, positive energy, covariance, locality | `Hilbert`, `Spectral`, `SNAG`, `Paley`, `Fields`, `Shift`, `Boundary`, `Mink`, `Distribution` |
| 6. Euclidean invariance | a conserved stress tensor and local Ward identities; the flux falls off, by reflection positivity in several planes | `Ward`, `Spin`, `Climb`, `Euclid` |
| 7. That it is Yang–Mills | the trace law, the exclusion of free descriptions, the running coupling, comparison with free Maxwell fields at short distance, the OPE and contact terms | `Trace`, `TraceExtension`, `Maxwell`, `Pert`, `OPE`, `Contacts`, `MultipleContact` |

Size [generated]: 102 folders; the nine largest (`Next`, `PhysicalNext`, `Push`, `RG08`, `AnalyticNext`,
`AnalyticBridge`, `FullVolume`, `TraceExtension`, `UVExtension`) hold 5,832 of the 9,456 files. 132 folders are
named results (`Next/MULTISOURCE`, `Push/ABSOLUTE_SUMS`, …).

## 4. What they do not prove

The assessment's open questions [A §8], with the Lean fact behind each [L]:

1. **Convergence and uniqueness of the infinite-volume limit.** `JointExistence` has `∃ q`: a subsequence.
2. **A probability measure for the continuum theory.** Only correlation functions are constructed.
3. **A mass gap.** No field of `Properties` bounds the spectrum away from zero. "The construction provides no
   evidence for or against a mass gap" [A §2].
4. **Wilson loops and the area law.** The observables are local gauge-invariant polynomials in the curvature.
5. **Single-particle states.**

Two points matter for the gap. First, the phases cluster and the mixed state is not shown to: "each component
theory correlation function `S^ξ` clusters, but this does not imply clustering of `S^mix`", and clustering of
`S^mix` would make all the phases equal [A §6.2]. Second, the clustering of a phase is qualitative: it gives a
unique vacuum for that phase, with no rate.

## 5. What this project is trying to prove

**The terminal [L]** (`YMGap/MassGap.lean`): their statement with one more conclusion,

    JointExistenceWithGap := … ∃ T : Hierarchy C, T.Properties (p ∘ q) ∧ ∃ Δ, T.theory.HasMassGap Δ
    HasMassGap theory Δ   := 0 < Δ ∧ theory.energyMomentum.projection (belowGap Δ) = 0

the joint energy–momentum spectrum of the selected phase has nothing of invariant mass below `Δ` away from the
vacuum. It is the assessment's open question 3, for their construction.

**The one open statement [L]** (`YMGap/Challenge.lean`, the project's only `sorry`):

    WordLossContraction := ∀ g, g.IsSimple → ∀ C o S (F : YM.Spec.Final C o S) Q,
      ∃ s κ, 0 < s ∧ 0 < κ ∧ κ < 1 ∧ (hierarchy F Q).MixedLossContraction starTag s κ

For every `Final` of their construction there are a time step `s` and `κ < 1` such that, for each word `W` at
increasing positive times, with `C(t) = S^mix(θW · τ_t W)` and the loss `D_k = Re C(ks) − Re C((k+1)s)`, one has
`D_{m+1} ≤ κ D_m` for arbitrarily large `m`. It is a statement about the mixed correlations `correlation none`,
that is, about limits of Wilson lattice expectations: one word, three values of one correlation.

**Why it is quantified over every `Final`.** Their theorem is an existence statement. The gap has to hold for the
hierarchy their proof produces, and the only handle on that hierarchy is the data `Final` it carries.

**What is proved around it [L, computed in `dag/ROUTES.md`].** 24 theorems conclude the terminal: 23 from named
closed statements, each with the three standard axioms, and the one in `Challenge.lean` from the `sorry`. The
chain to the open statement is

    OneScaleInequality → OneScaleGap → MixedWordDecay ↔ WordLossContraction → JointExistenceWithGap

and `OneScaleInequality ↔ OneScaleGap ∧ VacuumUnique`. Of the 29 closed statements one is proved outright
(`LorentzInput`: under `W0` an energy gap is a mass gap), `JointExistence` is theirs, three are the open statement
and what follows from it (`WordLossContraction`, `MixedWordDecay`, the terminal), and 24 are hypotheses: other
forms of the same gap, or the pieces of the level route.

The hypotheses fall in three families:

| family | statements | what they are about |
|---|---|---|
| the first reduction | `ClusteringInput`, `TransferInput`, `EuclideanInput`, `ReconstructionInput`, `SpectralInput`, … | the terminal from clustering of the lattice family, on the public axioms alone; later made unnecessary one by one for their construction |
| the limit | `OneScaleInequality`, `OneScaleGap`, `VacuumUnique`, `MixedWordDecay`, `WordLossContraction`, `WordCompressionRate`, `Constructed{Block,Lattice}Contraction`, `Constructed{Area,LatticeArea,KreinIndexOne}`, `ConstructedUniformClustering` | one statement about the mixed limit in different forms: contraction of the transfer step off the vacuum, a gap inequality, Krein index one, area contraction on two copies, decay or loss of single words |
| the levels | `ReferenceGap`, `ReferenceBridge`, `LevelTransfer`, `SourceBridge`, `ConditionalInput`, `ProjectedInput(Ref)` | the gap of the theory at their reference level (one lattice theory at unit spacing, at the fixed coupling `clock.bar > 1`), and carrying its decay through the levels of their renormalisation group to the insertions |

## 6. Where our Lean meets theirs

Fifteen of their files are imported directly by `YMGap/` (the table is in `dag/THEIR_LIBRARY.md`). In use:

| what of theirs | where | what ours does with it |
|---|---|---|
| the public specification | `ChallengeSpec` | the terminal, `HasMassGap`, Wilson loops and the lattice law (`MassGap`, `WilsonLoop`, and all of the strong-coupling and lattice-law areas through them) |
| their final theorem | `Solution`, `HierarchyBridge` | `TheirTheorem`: `constructed` and `OneScaleInequality` give the terminal; `ConstructedVectors`: their hierarchies have Euclidean vectors |
| the phase projection, the smoothness upgrade, the harvest of the Euclidean hierarchy | `YM.EveryPhase.Projection`, `YM.Dash.Regular`, `YM.Extraction.Harvest` | the transfer step and the one-scale inequality for their construction (`ConstructedTransfer`, `LatticeContraction`) |
| the support lemma | `YM.Paley.Half` | `GapSupport`: the same lemma with a gap |
| the multi-insertion descent | `YM.Next.MULTISOURCE.Journey`, `YM.Extra.MULTISOURCE_BOUNDS.Root` | `ReferenceLevel`: the level route |
| the transfer kernel on a time slice (`Leaf`, `Thread`, `repaint`, `heat`, `partition_seen`) | `YM.Slice.{Calendar, Hamilton, Mirror, Positive}`, `YM.Wilson.Symmetry` | the transfer-kernel area: Gauss's law, the letter, the kinetic contraction, the first two eigenvalues |
| the gauge group | `YM.Gauge.MatrixGroup` | `LatticeLetter`, `HalfStepHaar` |

Everything else of ours imports only Mathlib or the public files.

## 7. Where the work stands against the gap

Computed [`dag/INVENTORY.md`]: the four areas *statement, reduction, construction, levels* hold all 339 theorems
that a door uses. The other six areas, 82 modules and 1,571 theorems, are proved and feed no door (reading of
2026-11-17 after commit `e59d7a20d`: 2,148 theorems in 110 modules).

| area | modules / theorems | what it has | why it is not on a route |
|---|---|---|---|
| Wilson's lattice law | 14 / 188 | loops, gauge invariance, reflection positivity of their `wilsonLaw`, the centre symmetry, twisted partition functions, a selection rule and the area in plaquettes | facts about one lattice at one `β`; no statement here turns them into the mixed limit |
| strong coupling | 21 / 263 | at small `\|β\|`: exponential clustering uniform in the volume, the infinite-volume limit exists and is unique, and it has a mass gap | fixed lattice spacing and small `β`; the continuum limit is at `β → ∞` |
| the transfer kernel | 20 / 416 | on their slice kernel `heat = D·kin·D`: Gauss's law; the kinetic contraction with the Doeblin constant `1 − e^{−2β}/linkZ`; a positive continuous eigenfunction exists, and the second eigenvalue is at most `(1 − e^{−2β·#links}) λ` with no hypothesis (`finite_volume_gap`) | every finite volume and every `β ≥ 0`, with a constant that tends to 1 as the volume grows; no volume-uniform bound |
| the trace route | 4 / 70 | the doubling criterion as a recursion, concentration of a trace, the holonomy trace | its input (the defect below `2⁻¹⁰` at one box) is not established for the Wilson tori |
| blocks and lattice classes | 14 / 274 | the half-step, E₈, the walk on lattice classes with Ramanujan at levels 11 and 167 by certificate | statements about class observables and block maps; not about the measure of the limit |
| thesis mechanisms | 9 / 360 | the golden tree, the Wilson pencil, the (2,3,n) ladder, the flip | identities; `HeckeStep` (construction area) states the identification with `T_q` as a hypothesis |

On the reference coupling [L, `YMGap/ReferenceLevel.lean`]: `reference_weak` proves `1 < bar` and their small-field
inequality `(√bar)⁻¹ exp((log log bar)²) ≤ 1`, and nothing else. The inequality holds on two branches,
`1.7911 ≤ bar ≤ 83.769` and `bar ≥ 896677.2` (Sage, 25 digits, `scratch_reading_F2_F3/`); for the families their theorem delivers, `Spec.Calibrated` carries a `Bar` whose `threshold` asks the
inequality at every `x ≥ bar` (`YM/Price/Intent.lean`), which forces the upper branch, `bar ≥ 8.9·10⁵` (read
2026-11-17; in Lean, `YMGap/ReferenceCoupling.lean`: `final_bar_gt`, `bar > 6.5·10⁵` for every `Final`;
`PLAN.md`, fact F3).
The strong-coupling results here reach `|β| < 0.0039` (`heckeCoupling 3 ≈ 0.0034`), so the regimes are disjoint
either way, and nothing here works between them (`docs/SUMMARY_2026-11-15.md` §4). The key points of their proof,
with the track each one carries, are in `PLAN.md`, "The OpenAI proof, point by point".

So the distance to the terminal, in one sentence: their construction controls the theory at every scale *above*
the reference level and takes the volume to infinity by compactness, with no rate; a gap needs a rate of decay
that is uniform in the volume at a coupling where no expansion of this project converges, for the mixed limit
their compactness argument produces.

**A theorem of theirs that separates the routes** [L, `YM/RG/History.lean`, read 2026-11-17]. `partition_eq`: for a
selected history and `m ≤ N`, the integral of the level-`m` effective density is the Wilson partition function at
the cutoff `N`. The partition function is the same number at every level of their renormalisation group, so a
route stated on partition functions (the trace route, the holonomy trace) needs no transport through the levels;
a route stated on correlations does. The plan of attack built on this is `PLAN.md`, "The attack".

## 8. What is not known here

- Whether their library has a transfer operator for the *continuum* mixed theory with more than the heat
  semigroup of the Osterwalder–Schrader space (`F.α.room`). The slice kernel (`YM/Slice`) is the lattice one.
- What their bounds on the effective action at the levels (`History.Selected.represents`) say about truncated
  correlations. `LevelTransfer` is stated on the assumption that they do not give decay directly.
- The 132 named result folders are mostly unread. `docs/SUMMARY_2026-11-15.md` §5.1 lists the ones looked at.
- The submission of 4 November 2026 (the group's README lists it as work in progress) is not in this folder.
