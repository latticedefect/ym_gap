# scratch_cubetransfer — the transfer form adapted to the cube (2026-11-20)

Modules: `YMGap/CubeTransfer.lean`, `YMGap/CubeTransferQuad.lean` (namespace `YangMills.CubeTransfer`).
Both pass `scripts/lean_check.sh -o` with no errors and no warnings (`compile_CubeTransfer.out`,
`compile_CubeTransferQuad.out`). `axioms.out`: 31 statements, each `[propext, Classical.choice, Quot.sound]`.
Not added to `YMGap.lean`, `scripts/graph.py`, `PLAN.md` or `dag/` (that is for the committing session).

## What was built

1. **Block transfer form (CubeTransfer).** A projection `P` (`P* = P`, `P² = P`) commuting with the quadrature
   matrix `H` and the insertion `A` (`Proj`) splits the quadrature pair into the blocks `HP, AP` and `H(1−P), A(1−P)`.
   Each block is diagonalised on its own; the spectrum is their union on `Bool × Fin d` (then `Fin`), with **one** top
   (ties go to the `P`-block). Proved: traces of the union = traces of `H` (`trace_blocks_pow`); the transfer form of
   the union = `tr(A* Hᵘ A Hᵛ)/z` (`trace_blocks_pair`, `CubeQuad.form_eq`); weights between blocks are `0`, so the top
   row reaches only its block (`reach`). This is an instance of `CubeBridge.CubeRep` (`CubeQuad.toCubeRep`) labelled by
   the top's block.
2. **Which states are labelled.** `avgProj`: for a finite group acting on the indices with `H`, `A` invariant, the
   average of the permutation matrices is such a `P`. `fixed_of_labelled`: every state of the `P`-block with nonzero
   eigenvalue has an eigenvector fixed by every move; zero-eigenvalue states have ratio 0 (`labelRatio_of_zero`).
   `labelled_iff`: when the `P`-block attains the largest eigenvalue, the labelled states are exactly the `P`-block.
3. **Thermal part unchanged.** `CubeQuad.thermal_sq_le`: same right side as line A's `QuadPairs.thermal_sq_le`
   (block chessboard traces add up, `trace_blocks_chess`), so `CubeChess.thermal_le` = line A's `ChessPairs.thermal_le`.
4. **The door.** `CubeTransferGapFamily C o Δ` (cube-adapted chess pairs of the orbit pairs, ratio `e^{−Δa}` on the
   labelled states) + vanishing time defect = `CubeTransferGapAt g` → `CubeBridge.CubeSliceGapAt g`
   (`cubeSliceGapAt_of_cubeTransferAt`) → terminal (`jointExistenceWithGapAt_of_cubeTransferAt`,
   `jointExistenceWithGap_of_cubeTransfer`). `cubeTransferGapAt_of_startAt`: line A's start gives it (with `P = 1`).
   `ratio_of_sliceRatio`: line A's full ratio gives the labelled ratio for every cube-adapted form.
5. **The obstruction got round (CubeTransferQuad).** Symmetrised quadrature: indices `Γ × Fin Q.size`, tag `g • tᵢ`,
   weight `mᵢ/|Γ|`. `symSample_move`: an invariant kernel gives a matrix invariant under left multiplication of the
   indices; `symSample_trace`, **`symSample_learns`**: their `learns` holds for it along `Quad.shrink` (each moved cycle
   by their `Quad.approximation`, the moves measure-preserving via `measurePreserving_pi`); `symSample_psd`,
   `symSample_conjTranspose`; `symMat`, `symMat_invariant`, `symProj` (the `Proj` on `Fin`).

## The exponent (n rungs: κ = φ⁻ⁿ = e^{−n log φ})

| step | assumed | delivered | theorem |
|---|---|---|---|
| labelled ratio → lattice form at time `ℓ+ℓ = 1` | `e^{−Δa}` per lattice step | `κ = e^{−Δ}` | `latticeCubeGapAbove_of_cubeTransfer` |
| same, golden | `φ^{−n a}` per step (`Δ = n log φ`) | `LatticeCubeGapAbove C o 1 (φ⁻ⁿ)`: n → n | `latticeCubeGapAbove_golden` |
| → mixed cube-invariant sector, `ℓ = 1/2` | n | `GapAboveOn … ½ (φ⁻ⁿ)`: n → n | `gapAboveOn_golden` |
| → `CubeGap` of the selected phase, `ℓ = 1/2` | n | `φ^{−n/2}`: n → n/2 | `cubeGap_golden` |
| → every word, square norm off the vacuum, per half unit | n | `φ^{−n/48}`: n → n/48 | `word_golden` |
| → `DiagonalDecay` | n | rate `n log φ / 48` | `diagonalDecay_golden` |

## How the input compares with line A's full ratio

Line A asks every non-top eigenvalue of every spectrum of the Wilson traces below `e^{−Δa}` (`SliceRatio`). The new
input asks it only on the states of the top's block of a cube-adapted form: implied by line A (`ratio_of_sliceRatio`,
`cubeTransferGapAt_of_startAt`); with `P` the average of the cube group it asks only the states fixed by the 48 moves
(`fixed_of_labelled`), nothing on the other sectors (they may even be degenerate with the vacuum).

## What remains (exact)

`CubeTransferGapFamily` is an `∃` over cube-adapted chess pairs; with `P = 1` it is line A's. To make it ask only
A₁g one needs, at all large lattices, a `LatticeCubeChess C x W c` whose `proj` is `symProj` of the 48 spatial signed
permutations. What that needs and is not in their library or here:
* the 48 signed permutations acting on their leaf space `Leaf G timeAxis n` by continuous maps preserving
  `trans n G timeAxis`;
* `heat` invariant under them, and the kernel `D.pulse β` of the orbit family's quarter slab
  (`ChessRoute.quarterSlab` for `orbitTests W`) invariant (source: `LatticeFamily.oriented`);
* then `ChessThermal.brickChess` rebuilt on `symMat` in place of `sample … (Quad.shrink …)` (traces via
  `symSample_learns`, reindexed to `Fin`).
And the open mathematics: the ratio on the cube-fixed states along the family. Nothing here proves the gap.

## Tried / not used

* Labelling by `Π e_n ≠ 0` in their own eigenbasis: fails when the top eigenvalue is degenerate across sectors (the
  chosen top need not be cube-fixed). Replaced by the two-block diagonalisation.
* The vacuum in the `P`-block is not proved (Perron–Frobenius for nonnegative symmetrised matrices); the labels are
  the top's block either way, and `labelled_iff` gives the A₁g reading under it.

Logs: `check2–4.out` (CubeTransfer iterations; the first failing log was removed), `check_quad1–3.out`,
`compile_*.out`, `axioms.out`.
