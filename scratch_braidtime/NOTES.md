# scratch_braidtime — the braid ladder against the time steps (2026-11-20)

Module: `YMGap/BraidTime.lean`, namespace `YangMills.BraidTime`. Not yet in `YMGap.lean`, `scripts/graph.py` or
`dag/` (not this session's files to edit).

Receipts:
- `check1.out`: the first run, with errors. `check2.out`: clean (no output).
- `check3_olean.out`: `scripts/lean_check.sh -o`, exit 0.
- `axioms.lean`, `axioms.out`: 40 theorems, each `[propext, Classical.choice, Quot.sound]`.
- No `sorry`, `axiom` or `native_decide` in the module.

## The candidates

**A. Doubling is `t ↦ t² − 2`. Theorem, with the exact relation.**
- `braid_double`: `braid (2n) = braid n ^ 2 − 2`. `braid_triple`: `braid (3n) = braid n ^ 3 − 3 braid n`.
- The variable is `t = s − 2` (`ladder_sub_two`: `t = x/y + y/x` for a pair). `pair_on_rung_iff`: `t = braid m` iff
  `x/y = φ^{±2m}`. `pair_rung_double`, `pair_rung_iterate`: the doubling orbit of a pair on rung `m` is the rungs `2ᵏm`.
  These are equalities.
- Their kernel: `wilson_rung_double`, `wilson_rung_iterate`: `braid m ≤ t(N)` gives `braid (2ᵏm) ≤ t(2ᵏN)` (from
  `BlockAndCurve.wilson_tick`). `wilson_defect_eq_log`: `defect = log(1 + 2/t)`. `wilson_defect_iterate`: then
  `defect(2ᵏN) ≤ 2 ϕ^{2·2ᵏm}`. `wilson_tick_eq_iff`: the tick is an equality iff `O(2N) = O(N)²`.
- The equality case: `oddTr_double_lt`, `tick_lt_of_three`: for a finite spectrum with three positive eigenvalues the
  tick is strict. So equality means at most two positive eigenvalues (one pair), and that pair is on a rung iff its
  ratio is `φ^{±2m}`. A "single golden pair" is the equality case. On their kernel equality is NOT decided: the
  traces are limits of finite spectra (`slice_spectrum`), and strict inequality does not pass to the limit.
- `CubicClock.tick_iterate` already had the inequality orbit with `w + 1/w`. What is new here: the braid form,
  the two-way rung/ratio equivalence, the defect bound in rungs, and the strict case.

**Door (A → terminal), a restatement.** `SOBraidRungAt C o` (`2 · braid m ≤ t` at the cube for some `m ≥ cP`) →
`soTimeDefectAt_of_braidRung` → `SOTimeDefectAt C o` with `Δ = 2c log φ`; `jointExistenceWithGapAt₂_of_braidRung`
→ terminal at `SO(3) × ℤ/2` (through `CycleDoor.jointExistenceWithGapAt₂_of_SO`). `wilson_defect_eq_log` makes `t` and
the defect the same quantity, so `SOBraidRungAt` is the time defect counted in rungs. It is open.

**B. The class walk at 167. Theorem, exact, for every `n`.** On the flip-odd plane, `B = (q + 1)P`:
- `walk167_two_closed` (q = 2), `walk167_three_closed` (q = 3): `(ϕ + φ) Bⁿu = ϕⁿ (Bu + φu) + (−φ)ⁿ (ϕu − Bu)`.
  So `n` half-steps are exactly `φ⁻ⁿ` on the golden part and `(−φ)ⁿ` on the conjugate part.
- `walk167_two_braid`, `walk167_three_braid`: `B^{m+4n}u + B^m u = braid n · B^{m+2n}u`, which is
  `B^{2n} + B^{−2n} = braid n` written without the inverse.
- Generic: `golden_seq`, `walk_closed`, `walk_braid` (any `P` and `c` with `(cP)² + cP = 1` on an invariant set).
- Against the pole and Ramanujan: `golden_lt_ramanujan`: `φ/(q + 1) < 2√q/(q + 1)` for `q ≥ 1`.

**C. `φ⁻ⁿ` at some time. The gap restated.** `contractsAt_golden`: contraction by `w < 1` over `ℓ` gives
contraction by `ϕⁿ` over `ℓ · n log φ/(−log w)`. `exists_golden_iff`: "contracts by `φ⁻ⁿ` at some time" iff "has a
gap", for every `n ≥ 1`. The exponent only fixes the unit of time, as with `exists_isHeckeStep_iff`.

**D. An intertwiner. None exists.** Searched for: `contractsAt_of_intertwiner`, `isHeckeStep_of_intertwiner` (used
only in `HeckeStep`, `GapCertificate`), every `V.H →ₗ[ℂ]` / `V.H →L[ℂ]` in `YMGap/` (all `V.H → V.H`:
`ConstructedPhases`, `CubeLattice`, `KreinPencil.Swap`, `ParitySwap.rep`), and "intertwin" (`WordHolonomy`, which says
its intertwining is not exact and the correction is not bounded; `ConstructedVectors`, `SurfaceGravity`, which
intertwine translations). No map from their states, or from a sector (`SectorBrick`, the cube-invariant sector,
`ClassTimeModel`), to `Fin 15 → ℝ` at 167, to `E₈`, or to the icosians exists. So B is about the classes only.

**E. `κ = φ⁻ⁿ` as a compression. A change of unit.**
- `golden_contraction_iff_compression` (real `n`), `natGolden_contraction_iff_compression` (natural `n`): a loss
  contraction by `φ^{−n}` over the step `s` is `MixedCompressionRate s (n log φ / s)`, i.e. `Δ s = n log φ`.
- `GoldenWordLossContraction` (real `n > 0`) `↔ WordLossContraction` (`goldenWordLossContraction_iff`), because every
  `κ ∈ (0,1)` is `φ^{−n}` with `n = −log κ/log φ`. `wordLossContraction_of_natGolden`: a natural `n ≥ 1` implies it.
  The converse for natural `n` would need `κ ≤ ϕ` at some step size. That is not available, because
  `MixedLossContraction` at the step `s` does not give it at `2s`.
- On `E₈`: `gold_pow_fold_log`: `k` rungs take `k log φ` nats off every nonzero fold coordinate.
  `gold_pow_twin_log`: they add `k log φ` to every twin coordinate. `gold_pow_squeeze`: |fold|·|twin| is conserved.
  These are exact, but they are about lattice vectors, not a time step.

**F. Which `n` the record pins. On the class walk at 167, and it is not a whole number of rungs.**
- The normalised half-step compresses by `log(q + 1) + log φ` nats on the golden part (`compression167_golden`) and by
  `log(q + 1) − log φ` on the conjugate part (`compression167_conj`). At `q = 2` that is `log 3 ± log φ`; at `q = 3`,
  `log 4 ± log φ`.
- `not_rung_of_pole`: for no integer `j` is `log N ± log φ = j log φ`, for any `N ≥ 2`. The reason is
  `zpow_goldenRatio_ne_nat`: `φʲ` is never an integer `≥ 2`, since `φ^{k+1} = φ F_{k+1} + F_k` is irrational. So
  against the pole the compression per half-step is not a multiple of `log φ`. Only the unnormalised `B` gives
  exactly `log φ` per step.
- No theorem in the project fixes the compression per step of their kernel or of their transfer step to a multiple
  of `log φ`. The icosian step (`H4Fold.par_down_iter`: `par` by `φ⁻²` per step) is exact, but it acts on vectors
  of `ℤ[φ]⁴`, not on a time step.

## What remains open
- `SOBraidRungAt`, which is the time defect (`SOTimeDefectAt`) in rungs.
- Equality in the tick on their kernel: whether their transfer is a single pair in any limit.
- Any map from their transfer states to the classes at 167 or to `E₈` (needed before B, E and F say anything
  about their time step).
