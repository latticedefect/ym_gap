# scratch_cubeskeleton — the cube route as a skeleton (2026-11-20)

`YMGap/CubeSkeleton.lean` (namespace `YangMills.CubeSkeleton`), imported by nothing. Compiles (`-o`) with only
`declaration uses sorry` warnings: `check1.out` (errors fixed), `check2.out`, `compile1.out`.
`sorry` occurrences in the file as first written: 9 proofs (the word also appears in the header docstring).

## The sorry'd steps (as first written)

| step | Lean name | kind | what it needs | proved from |
|---|---|---|---|---|
| S1a | `leafMove_one` | fillable | `pull_id`, `plane`/`drop` | `YM/Lattice/Path.lean` |
| S1b | `leafMove_mul` | fillable | a cube move keeps time, so pull of a slice reads only that slice; `pull_pull` | `Path.lean` |
| S1c | `leafMove_continuous` | fillable | `Wilson.continuous_pull` | `YM/Wilson/Symmetry.lean` |
| S1d | `leafMove_measurePreserving` | fillable | tile permutation with inversion, `G.preserve_inv`, `measurePreserving_piCongrLeft`, `measurePreserving_pi` | proof of `Wilson.prior_pull` |
| S2 | `heat_cubeAct` | fillable | `Slice.weight` (`evenPart`, `transition`) invariant, `threads` preserved | `Wilson.energy_pull` |
| S3 | `cubeChess_exists` | fillable (construction) | `brickChess` on `symMat` of the cube; cube-covariant quarter slab for `orbitTests W`; cube invariance of `D.pulse β`; reindex to `Fin`; `weight_pos` | `CubeTransferQuad.symSample_learns`, `symProj`, `ChessThermal.brickChess`, `ChessRoute.quarterSlab`, `LatticeFamily.oriented` |
| S4 | `vacuum_fixed` | fillable (Perron–Frobenius) | Rayleigh quotients for Hermitian matrices | Mathlib `Matrix.IsHermitian` spectral API |
| S5 | `periodDefect_connected` | **open** (line A's own input) | the time defect at the torus's own period → 0, connected groups | — |
| S6 | `a1gRatio_connected` | **open (the gap)** | `n > 0` rungs per unit time on the cube-fixed block | — |

S0 is proved: `cubeGroup` (subgroup of `Signed`), `leafMove` (their `pull s 0` read on the time-0 slice),
`cubeSmul`, `cubeAct` (from S1a, S1b).

## The assembly (no sorry of its own)

`labelRatio_of_fixedRatio` (S4 + `labelled_iff`), `cubeTransferGapFamily_of_steps` (S3, S4, S6),
`cubeTransferGapAt_of_steps` (+S5), **`jointExistenceWithGapConnected_of_cube`**, **`word_bound_half`**
(`rungFactor (n/48)` per half unit), **`word_bound_unit`** (`rungFactor (n/24)` per unit, times `(2N)•½`),
`rungFactor_48_sq`, **`decay_rate`** (`n log φ / 48`). `axioms_skeleton.out`: the final theorems
`[propext, sorryAx, Classical.choice, Quot.sound]`; `cubeGroup`, `rungFactor_48_sq` without `sorryAx`.

**Exponents.** `z` a word off the vacuum: square norm `‖e^{−tH}z‖²` (the reflected pair's correlation) `φ^{−n/48}` per
half unit, `φ^{−n/24}` per unit; norm `φ^{−n/48}` per unit; decay rate in the separation `n log φ / 48`. Checked in the
Lean: `word_golden` gives `rungFactor (n/48)` at `N • half`; `rungFactor_48_sq`; `diagonalDecay_golden` gives
`n log φ / 48`.

## gauge₂

Not refuted here. Expected false at `SO(3) × ℤ/2` (eight slice vacua, four cube orbits of flux classes), but the record
bounds only the cubic doubling defect below (`TwoComponent.doublingDefect₂_ge`) and the time defect above
(`SO3Defect.timeDefect_le_two`); no lower bound on the time defect at the torus period, so no refutation of S5/S6 at
`gauge₂` follows. S5, S6 stated for `ConnectedStart.ConnectedGroup`; conclusion `JointExistenceWithGapConnected`.

## Filling (done this session)

| step | result | module, theorem | check | axioms |
|---|---|---|---|---|
| S0 | proved | `YMGap/CubeAction.lean`: `cubeGroup`, `leafMove`, `cubeSmul`, `cubeAct` | `compile_action.out` clean | `axioms_action.out` |
| S1a–d | **filled** | `CubeAction`: `leafMove_one`, `leafMove_mul`, `leafMove_continuous`, `leafMove_measurePreserving` (via `pull_slice`, `sliceTile_injective`, their `pull_pull`, `G.preserve_inv`) | clean | `[propext, Classical.choice, Quot.sound]` |
| S4 | **filled** | `YMGap/CubeVacuum.lean`: `vacuum_fixed` (`sub_psd_of_le`, `mu_sub_psd`, `top_abs_eigen`, `sum_avg_mulVec`); the invariance hypothesis is not needed beyond `P = avgMat`, `P H = H P` | `compile_vacuum.out` clean | `axioms_vacuum.out`, no `sorryAx` |
| S2 | **reduced** | `YMGap/CubeInvariance.lean`: `rowMap`, `threadMove`, `threadMove_measurePreserving`, `heat_of_invariant`; `heat_cubeAct` now proved in the skeleton from S2a, S2b | `compile_invariance.out` clean | `axioms_invariance.out`, no `sorryAx` |
| S2a | left open (fillable) | `potential_cubeSmul`: spatial plaquette sum invariant (face permutation with orientation; `price_conj`, `price_inv`) | — | — |
| S2b | left open (fillable) | `transition_cubeSmul`: time plaquette sum invariant under leaves + `threadMove g⁻¹` | — | — |
| S3 | left open (fillable, construction) | `cubeChess_exists` | — | — |
| S5 | open (line A's input) | `periodDefect_connected` | — | — |
| S6 | open (the gap) | `a1gRatio_connected` | — | — |

**sorry count now**: 5 proofs in `CubeSkeleton.lean` (`potential_cubeSmul`, `transition_cubeSmul`, `cubeChess_exists`,
`periodDefect_connected`, `a1gRatio_connected`); the word occurs 13 times in the file counting docstrings. The new
modules `CubeAction`, `CubeVacuum`, `CubeInvariance` have none. Compile log of the skeleton: `compile2.out`.

`axioms.out` (final): `labelRatio_of_fixedRatio`, `heat_of_invariant`, `vacuum_fixed`, `leafMove_measurePreserving`,
`cubeGroup`, `rungFactor_48_sq` without `sorryAx`; `heat_cubeAct` (S2a, S2b) and the final theorems
`cubeTransferGapFamily_of_steps`, `jointExistenceWithGapConnected_of_cube`, `word_bound_half`, `word_bound_unit`,
`decay_rate` with `[propext, sorryAx, Classical.choice, Quot.sound]`; the final theorems take `sorryAx` from S3, S5, S6
only (S2 enters S3's proof, not the assembly).

Corrections found while filling: S4 as stated holds without its invariance hypothesis (kept as `_hH` so the signature
is unchanged). Nothing in S1–S4 turned out false.

## Stage 3 (S2a, S2b, S3)

| step | result | module, theorem | check | axioms |
|---|---|---|---|---|
| S2a | **filled** | `YMGap/CubePlaquettes.lean`: `potential_cubeSmul` (`leaves_pull_chain`, `send_spatialFace`, their `raw_cost`, `Face.send_price`, `calendar`) | `compile_plaquettes.out` clean | `axioms_plaquettes.out`, no `sorryAx` |
| S2b | **filled** | `CubePlaquettes`: `transition_cubeSmul` (`price_connect_move`: equal, or `A⁻¹ k⁻¹ A`) | clean | no `sorryAx` |
| S2 | **filled** | `CubePlaquettes`: `heat_cubeAct` | clean | `[propext, Classical.choice, Quot.sound]` |
| S3 | **split** | `YMGap/CubeChessSym.lean`: `symMat_learns`, `symMat_pair_tendsto`, `symMat_chess_tendsto`, `symMat_pow_tendsto`, `heat_real_nonneg`, `CubeAdapted` (moved here unchanged), **`symChess`** (cube-adapted `CubeChess` for an invariant quarter slab), `cubeRecast`; `YMGap/CubeSlab.lean`: `seqMove`, `weightFrame_move`, `linksMove_measurePreserving`, **`pulse_invariant`** | `compile_chesssym.out`, `compile_slab.out` clean | `axioms_stage3.out`, no `sorryAx` |
| S3a | **left** (fillable, construction) | `orbitSlab_symbol`: the quarter slab of an orbit family with a symbol invariant under `seqMove` (needs the orbit insertion invariant under `pull s 0` away from the torus seam, via `LatticeFamily.oriented`, and the slab of `SlabPairs.slabPairs` read off it) | — | — |

`cubeChess_exists` and `orbitSlab_invariant` are now proved from S3a (`symChess`, `pulse_invariant`).

**sorry count**: 3 proofs in `CubeSkeleton.lean`: `orbitSlab_symbol` (S3a, fillable), `periodDefect_connected` (S5,
open), `a1gRatio_connected` (S6, open). Skeleton log: `compile3.out`.

**Axioms** (`axioms_stage3.out`): `heat_cubeAct`, `potential_cubeSmul`, `transition_cubeSmul`, `symChess`,
`pulse_invariant`, `labelRatio_of_fixedRatio` `[propext, Classical.choice, Quot.sound]`; the final theorems
(`jointExistenceWithGapConnected_of_cube`, `word_bound_half`, `word_bound_unit`, `decay_rate`) and
`cubeChess_exists` `[propext, sorryAx, Classical.choice, Quot.sound]`, from S3a, S5, S6.

`CubeAdapted` is unchanged; every field is produced by `symChess` (invariance from `heat_cubeAct`, real nonnegative
entries from `weight_pos`, tags `g • t_i` moved by `cubeSmul_mul`). `a1gRatio_connected` asks the same thing as before.

## Stage 4 (S3a)

`YMGap/CubeOrbitSlab.lean` (clean, `compile_orbitslab.out`; `axioms_stage4.out`, no `sorryAx`):
`quarterSlab_comb` (`ChessRoute.quarterSlab` keeping `comb = D.value 0`), `crop_fill`, `symbol_eq` (the symbol of a
short slab is `comb ∘ chain ∘ fill 0`), `leaves_pull_chain_thread`, `chain_fill_seqMove` (the cube on a sequence is
their `pull` on the filled lattice), `symbol_invariant_of_comb`, `orbitSlab_symbol_of_comb`, `cubeLeft`,
`orbitComb_of_stem` (the 48-image sum reindexed), `quarterSlab_halves`.

In `CubeSkeleton.lean`, `orbitSlab_symbol` and `orbitComb_invariant` are now proved; what is left of S3 is
**`stem_moveTest`** (S3a″): `stem C (moveTest h W_i) N p U = stem C W_i N p (pull h 0 U)` at large lattices (needs
`Family.rotated`/`seen` covariance, the site reindexing in `Banks.stem`, and `C.S.place`/`valMinAbs` covariance off the
seam with the test vanishing on the seam).

**sorry count**: 3: `stem_moveTest` (fillable), `periodDefect_connected` (open), `a1gRatio_connected` (open).
Axioms: `cubeChess_exists` and the final theorems `[propext, sorryAx, Classical.choice, Quot.sound]`.

**The owner's reading "quarter slab is half step".** As a theorem (`quarterSlab_halves`): the quarter slab and its
reflection fill half the period (`2·(2·width) = n`), the remaining period `R + 2k` is the other half. The pair's unit
shift is `half + half` (= `k` lattice steps = one unit of time); `half` (= `ℓ = 1/2`) is the transfer time of
`GapAboveOn` and of `word_bound_half` (`φ^{−n/48}` per half unit on the square norm), `word_bound_unit` (`φ^{−n/24}`
per unit). The slab's width is `n/4` lattice steps (a quarter period), not a half unit of time: "half" in the reading
is the half of the reflected pair, not `half`.
The half-step lemmas of `DiagonalPositivity`/`CubeCluster`/`CubeSchwarz` were not needed: the covariance here is their
lattice `pull` (`pull_pull`, `Face.send_price`, `Family.rotated`).

## Stage 5 (fill and reduce)

**A. `stem_moveTest` filled**: `YMGap/CubeStem.lean` (`neg_seam`, `seam_coord`, `place_act`, `weightValue_move`,
`stem_move`, `stem_moveTest_of`), clean (`compile_stem.out`), no `sorryAx` (`axioms_stage5.out`). The statement was
true as written: off the seam `place (s·y) = s·place y`; on the seam both weights vanish (a coordinate at `± L/2` is
outside their box `Inside`, the tests are `suitable` eventually). **`cubeChess_exists` is now sorry-free.**

**B. Reductions of the open steps.**

| open step | reduced to | kind | proved by | what the remaining statement needs |
|---|---|---|---|---|
| S5 `periodDefect_connected` | `blockStart_connected` (`CubeDefect.BlockStartAt C o`, the body of `BlockPeriod.FamilyBlockStart` at one family of a connected group) | only sufficient; more concrete (one box of bounded physical time extent with the growth through the family's factors, instead of the defect at every period); gives the explicit rate `periodDefect ≤ e^{−Δ·period}` | `CubeDefect.periodDefect_le_of_blockStartAt`, `periodDefect_of_blockStartAt`; `blockStartAt_of_family` (line A's start gives it) | the block inputs `BlockGrowth`, `BlockDefectSmall` along the family (line A's open start, at connected groups) |
| S6 `a1gRatio_connected` | **no reduction found** | — | — | see below |

Why no reduction of S6 was found: (1) Perron–Frobenius per lattice: their `heat` is strictly positive (`weight_pos`),
so at each lattice and quadrature level the top of the cube-fixed block is simple and the ratio is `< 1`; but S6 asks a
bound `φ^{−n a}` uniform along the quadrature limit and the family, which a per-level strictness does not give (no
uniformity), so it is not a reduction. (2) One scale plus the tick: the record's tick and block arguments act on the
traces of one spectrum; for the cube-fixed block they need its traces to converge to named partition functions (the
cube-averaged twisted traces `(1/48) Σ_g tr(H^N M_g)`, i.e. the cyclic integrals with the last step moved by `g`), which
needs a twisted version of `symSample_learns` and S6 restricted to the symmetrised forms; not built here. With it, S6
would reduce to a block start on the A₁g partition functions, as S5 does on the full ones. (3) A merge of S5 and S6:
not possible as stated; S5 is about the full spectrum (all sectors), S6 controls only the cube-fixed block.

**sorry count**: 2 proofs in `CubeSkeleton.lean`: `blockStart_connected` (S5′, open, line A's start at one family)
and `a1gRatio_connected` (S6, open, the gap). Skeleton log: `compile8.out`.

**Axioms** (`axioms_stage5.out`): `cubeChess_exists`, `orbitSlab_symbol`, `stem_moveTest`, the CubeStem and CubeDefect
theorems `[propext, Classical.choice, Quot.sound]`; `periodDefect_connected` and the final theorems
(`jointExistenceWithGapConnected_of_cube`, `word_bound_half`, `word_bound_unit`, `decay_rate`)
`[propext, sorryAx, Classical.choice, Quot.sound]`, from S5′ and S6 only.
