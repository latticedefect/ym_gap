import YMGap.CubeAction
import YMGap.CubeVacuum
import YMGap.CubeDefect
import YMGap.CubeA1g
import YMGap.DoorWiring

/-!
# The cube route as a skeleton: the remaining steps as named statements, the assembly proved (2026-11-20)

**This file is imported by nothing** (as `YMGap/Challenge.lean`): the default target has no `sorry`. Each `sorry`
below is a named step; `#print axioms` of the final theorems shows `sorryAx` entering only through them
(`scratch_cubeskeleton/axioms.out`).

## Where this comes from

Tom, 2026-11-20: "solve this now with sorries and then just try and fill them", "Yes, write it". `CubeTransfer` gives
the terminal from `FamilyCubeTransferGap` (the ratio on the states of the top's block of a cube-adapted form, and a
vanishing time defect); `CubeTransferQuad` gives the symmetrised quadrature, whose indices a finite group of moves
permutes. What is left is said below as statements, in the order the assembly uses them.

## The steps

* **S0 (proved here).** `cubeGroup`: the 48 signed permutations fixing time without flipping it, a subgroup of their
  `Signed`. `leafMove`: their lattice pull-back `pull` (`YM/Lattice/Path.lean`) of a cube move, read on the links of
  one time slice. `cubeAct`: the left action `g • X = leafMove g⁻¹ X`, built from S1.
* **S1 `leafMove_one`, `leafMove_mul`, `leafMove_continuous`, `leafMove_measurePreserving` (filled:
  `YMGap/CubeAction.lean`, no `sorry`).** `leafMove` is
  a right action of `cubeGroup` on their leaf space `Leaf G timeAxis n`, continuous, and preserves `trans n G timeAxis`.
  Needs: a cube move keeps the time coordinate, so `pull` of a slice reads only links of that slice; then their
  `pull_pull`, `continuous_pull` and the proof of `Wilson.prior_pull` (a permutation of the tiles with inversion,
  `G.preserve_inv`, `measurePreserving_piCongrLeft`, `measurePreserving_pi`).
* **S2 `heat_cubeAct` (filled: `CubeInvariance`, `CubePlaquettes`; no `sorry`).** `potential_cubeSmul` (S2a, through
  their `raw_cost` and `Face.send_price`), `transition_cubeSmul` (S2b, tile by tile: equal or a conjugate of the
  inverse), `heat_of_invariant`.
* **S3 `cubeChess_exists` (reduced to S3a).** `CubeChessSym.symChess`: their `brickChess` rebuilt on the symmetrised
  quadrature of the cube, cube-adapted (`CubeAdapted`), for a quarter slab with a cube-invariant kernel;
  `CubeSlab.pulse_invariant`: a cube-invariant symbol gives a cube-invariant kernel. S3a (`orbitSlab_symbol`) is now
  proved: `CubeOrbitSlab` (the symbol of their slab is the orbit insertion on the filled lattice) and `CubeStem`
  (`stem_moveTest_of`: a moved test is the test on the pulled-back lattice, off the seam of the torus). **S3 has no
  `sorry`.** A cube-adapted form also carries the limits of its cube-fixed traces, `re tr(Hᴺ P) → re ZA(N)`
  (`CubeChessSym.symHeat_avg_tendsto`, from the twisted learns `symMat_twist_tendsto`, `symMat_avg_tendsto`).
* **S4 `vacuum_fixed` (filled: `YMGap/CubeVacuum.lean`, no `sorry`; Perron–Frobenius).** For a positive semidefinite matrix with real
  nonnegative entries invariant under a group acting on its indices, the block of the fixed states attains the
  largest eigenvalue (the hypothesis of `CubeQuad.labelled_iff`). Needs: Rayleigh quotients (`|v|` entrywise is a top
  eigenvector; its average over the group is a nonzero fixed top eigenvector).
* **S5 `periodDefect_connected` (open: line A's thermal input).** The time defect at the torus's own period vanishes
  along the families of every simple connected group (`ChessRoute.FamilyPeriodDefect` there); no rate is asked. A
  sufficient condition, the block start along the family, is proved in `CubeDefect`
  (`periodDefect_of_blockStartAt`); it is not the open step here, because the block start is line A's start and in
  its all-group form gives the terminal by itself, which would make S6 superfluous.
* **S6 `a1gRung_connected` (open: the gap, on the A₁g partition functions).** At every simple connected group and
  family there is `n > 0` such that at all large lattices, at one time period `N > 0`,
  `(ZA(N)² − ZA(2N)) ZA(N)² < 2 φ^{−n a N} ZA(2N)²`, with `ZA(N) = (1/48) Σ_g twistZ g N` the average over the cube of
  the slice's partition functions at time period `N` closed through the cube move `g` (`CubeTwistTrace`; no
  quadrature, no eigenvalue, no test). **`a1gRatio_connected` is a theorem from it** (`CubeA1g.a1gRatio_of_rung`,
  through the twisted learns and the vacuum in the fixed block): on every cube-adapted form the eigenvalues of the
  cube-fixed block other than the top are eventually at most `φ^{−n a}` times the top, `n` rungs per unit of physical
  time on the A₁g states. Until the twisted learns (2026-11-20) the ratio itself was the open step.
* **Both follow from line A's start** (2026-11-23): `ProofPath.periodDefectConnected_of_path` and
  `ProofPath.a1gRungConnected_of_path`, through the rate (`PeriodRateConnected.periodRateConnected_of_start`) and
  `CubeSkeleton.a1gRungAt_of_periodRate`. The cube route asks less than the start; it is a route apart only if S5
  and S6 are proved without it.

## The assembly (no further `sorry`)

`cubeTransferGapFamily_of_steps` (S3, S4, S6 → `CubeTransferGapFamily C o (n log φ)`), `cubeTransferGapAt_of_steps`
(with S5), **`jointExistenceWithGapConnected_of_cube`** (the terminal at every simple connected group), and the words:
**`word_bound_half`** (`φ^{−n/48}` per half unit of time on the square norm), **`word_bound_unit`** (`φ^{−n/24}` per unit
of time, at the times `(2N) • ½`), `rungFactor_48_sq` (`(φ^{−n/48})² = φ^{−n/24}`), **`decay_rate`** (`n log φ / 48`).

**Which quantity each exponent is for**, `z` a word off the vacuum: the square norm `‖e^{−tH} z‖²` (the correlation
of the reflected pair) falls by `φ^{−n/48}` per half unit of time and `φ^{−n/24}` per unit; the norm `‖e^{−tH} z‖` by
`φ^{−n/48}` per unit; the decay rate in the separation of the pair is `n log φ / 48` (`diagonalDecay_golden`).

## Why connected groups

For `SO(3) × ℤ/2` (`TwoComponent.gauge₂`) every all-group start is refuted (`TwoComponent.not_ownStart`,
`SO3Defect.not_mixingByGroup`). The `ℤ/2` part has eight degenerate vacua on a slice and the cube permutes their
flux classes in four orbits (`1 + 3 + 3 + 1`), so four cube-fixed combinations are near the vacuum: S6 and S5 are
expected false there. Not proved here: the record bounds the **cubic** doubling defect of `gauge₂` below
(`TwoComponent.doublingDefect₂_ge`) and the time defect only **above** by it (`SO3Defect.timeDefect_le_two`), so no
refutation of S5 or S6 at `gauge₂` follows from it. S5 and S6 are stated for connected groups
(`ConnectedStart.ConnectedGroup`), and the conclusion is `ConnectedStart.JointExistenceWithGapConnected`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.CubeSkeleton

open YM YM.Spec YM.Lattice YM.Slice Filter Matrix MeasureTheory
open YangMills.TraceConcentration YangMills.TimeDefectRoute YangMills.TransferTrace YangMills.CubeBridge
  YangMills.CubeLattice YangMills.CubeSector YangMills.CubeGap YangMills.ChessThermal YangMills.ChessRoute
  YangMills.CubeTransfer
open scoped Topology NNReal ComplexOrder

/-! ## S0, S1: the cube group and its action on one time slice — filled in `YMGap/CubeAction.lean`

`cubeGroup`, `leafMove`, **`leafMove_one`**, **`leafMove_mul`**, **`leafMove_continuous`**,
**`leafMove_measurePreserving`**, `cubeSmul`, `cubeAct` (no `sorry`). -/

/-! ## S2: the invariance of `heat` — filled in `YMGap/CubeInvariance.lean` and `YMGap/CubePlaquettes.lean`

**`potential_cubeSmul`** (S2a), **`transition_cubeSmul`** (S2b), **`heat_cubeAct`** (no `sorry`). -/

/-! ## S3: cube-adapted chessboard pairs (fillable, construction) -/

/-! `CubeAdapted` (the cube-adapted form) and **`symChess`** (their `brickChess` rebuilt on the symmetrised quadrature
of the cube, cube-adapted, for a quarter slab whose kernel is cube-invariant) are in `YMGap/CubeChessSym.lean`
(no `sorry`). What remains of S3 is S3a. -/

open YM.Lattice YangMills.SlabPairs YM.Extraction.Banks YangMills.CubeChessboard YangMills.CubeSchwarz in
/-- **S3a″ (filled: `YMGap/CubeStem.lean`, `stem_moveTest_of`).** At all large lattices, the smeared insertion of a test moved by a cube
move `g` (`CubeLattice.moveTest`) is the insertion of the test on the pulled-back lattice:
`stem (g · W) U = stem W (pull g 0 U)`. Needs: their covariance of the local observables under lattice signed
permutations, read through `Family.seen` (`YM.Family.rotated`, as in their `LatticeFamily.oriented`:
`seen (move g v) (g · y) U = seen v y (pull g 0 U)`, at meshes with `C.sufficient`); the reindexing `r ↦ g · r` of the
sites in `Banks.stem`; and the covariance of their cell map `Order.cells` (`C.S.place`, the symmetric lift
`ZMod.valMinAbs`, which commutes with the signs off the seam `valMinAbs = n/2`), the test function vanishing at cells
on the seam at large volumes (`Banks.limits_test`: the support stays inside the radius). -/
theorem stem_moveTest (g : GaugeGroup) (C : YM.Family g.core) (hm : C.Makes) (o : YM.Extraction.Order)
    {m : ℕ} (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) :
    ∀ᶠ x in o.fuse, ∀ (h : CubeChessboard.Cube) (i : Fin m) (U : YM.Wilson.Config g.core (C.side x.1 x.2)),
      stem C (moveTest h.val (cube_spatial h) (W i)) x.1 x.2 U = stem C (W i) x.1 x.2 (pull h.val 0 U) :=
  stem_moveTest_of C hm o W

open YM.Lattice YangMills.SlabPairs in
/-- **S3a′: the orbit insertion is invariant under the cube** (from S3a″ by `CubeOrbitSlab.orbitComb_of_stem`,
reindexing the 48 images). -/
theorem orbitComb_invariant (g : GaugeGroup) (C : YM.Family g.core) (hm : C.Makes) (o : YM.Extraction.Order)
    {m : ℕ} (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) :
    ∀ᶠ x in o.fuse, ∀ (s : CubeG) (U : YM.Wilson.Config g.core (C.side x.1 x.2)),
      comb C (orbitTests W) (orbitCoeffs c) x.1 x.2 (pull (s : Signed) 0 U)
        = comb C (orbitTests W) (orbitCoeffs c) x.1 x.2 U := by
  filter_upwards [stem_moveTest g C hm o W] with x hx s U
  exact orbitComb_of_stem C W c x.1 x.2 hx s U

open YangMills.BrickPairs YangMills.ChessThermal in
/-- **S3a: the quarter slab of an orbit family with a cube-invariant symbol** (from S3a′ by
`CubeOrbitSlab.orbitSlab_symbol_of_comb`: their slab is `Time.selects` of the orbit insertion, its symbol is the
insertion on the filled lattice, and the cube on a sequence is their pull-back there). -/
theorem orbitSlab_symbol (g : GaugeGroup) (C : YM.Family g.core) (hm : C.Makes) (o : YM.Extraction.Order)
    {m : ℕ} (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) :
    ∀ᶠ x in o.fuse, ∃ (D : YM.Slice.Brick YM.timeAxis g.core (C.side x.1 x.2)) (b : Per (C.side x.1 x.2))
      (R : ℕ),
      2 * D.width + (R + 2 * (C.S.denominator x.1).val) = (C.side x.1 x.2).val ∧
      4 * D.width = (C.side x.1 x.2).val ∧
      pairRe C x (orbitTests W) (orbitTests W) (orbitCoeffs c) = brickPair D (C.beta x.1 x.2) b 0 ∧
      pairRe C x (orbitTests W) (fun j => shiftTest (half + half) (orbitTests W j)) (orbitCoeffs c)
        = brickPair D (C.beta x.1 x.2) b (C.S.denominator x.1).val ∧
      pairRe C x (orbitTests W) (fun j => shiftTest (half + half + (half + half)) (orbitTests W j)) (orbitCoeffs c)
        = brickPair D (C.beta x.1 x.2) b (2 * (C.S.denominator x.1).val) ∧
      chessOf D (C.beta x.1 x.2) b = chess C (orbitTests W) (orbitCoeffs c) x.1 x.2 ∧
      ∀ (h : CubeG) S, D.symbol (seqMove h S) = D.symbol S :=
  orbitSlab_symbol_of_comb g C hm o W c (orbitComb_invariant g C hm o W c)

open YangMills.BrickPairs YangMills.ChessThermal in
/-- **The quarter slab with a cube-invariant kernel** (from S3a by `CubeSlab.pulse_invariant`). -/
theorem orbitSlab_invariant (g : GaugeGroup) (C : YM.Family g.core) (hm : C.Makes) (o : YM.Extraction.Order)
    {m : ℕ} (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) :
    ∀ᶠ x in o.fuse, ∃ (D : YM.Slice.Brick YM.timeAxis g.core (C.side x.1 x.2)) (b : Per (C.side x.1 x.2))
      (R : ℕ),
      2 * D.width + (R + 2 * (C.S.denominator x.1).val) = (C.side x.1 x.2).val ∧
      4 * D.width = (C.side x.1 x.2).val ∧
      pairRe C x (orbitTests W) (orbitTests W) (orbitCoeffs c) = brickPair D (C.beta x.1 x.2) b 0 ∧
      pairRe C x (orbitTests W) (fun j => shiftTest (half + half) (orbitTests W j)) (orbitCoeffs c)
        = brickPair D (C.beta x.1 x.2) b (C.S.denominator x.1).val ∧
      pairRe C x (orbitTests W) (fun j => shiftTest (half + half + (half + half)) (orbitTests W j)) (orbitCoeffs c)
        = brickPair D (C.beta x.1 x.2) b (2 * (C.S.denominator x.1).val) ∧
      chessOf D (C.beta x.1 x.2) b = chess C (orbitTests W) (orbitCoeffs c) x.1 x.2 ∧
      ∀ (h : CubeG) (X Y : Leaf g.core timeAxis (C.side x.1 x.2)),
        D.pulse (C.beta x.1 x.2) (cubeSmul h X) (cubeSmul h Y) = D.pulse (C.beta x.1 x.2) X Y := by
  filter_upwards [orbitSlab_symbol g C hm o W c] with x hx
  obtain ⟨D, b, R, h1, h2, h3, h4, h5, h6, hs⟩ := hx
  exact ⟨D, b, R, h1, h2, h3, h4, h5, h6, fun h X Y => pulse_invariant _ D hs h X Y⟩

/-- **S3: cube-adapted chessboard pairs** at every family and orbit family, at all large lattices (from S3a by
`symChess`). -/
theorem cubeChess_exists (g : GaugeGroup) (C : YM.Family g.core) (hm : C.Makes) (o : YM.Extraction.Order)
    {m : ℕ} (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) :
    ∀ᶠ x in o.fuse, ∃ Q : LatticeCubeChess C x W c, CubeAdapted Q := by
  filter_upwards [orbitSlab_invariant g C hm o W c] with x hx
  obtain ⟨D, b, R, hper, h4, h0, h1, h2, hch, hD⟩ := hx
  let S := symChess D (beta_nonneg hm x.1 x.2) b hper h4 hD
  exact ⟨cubeRecast S.1 h0 h1 h2 hch.symm, adapted_cubeRecast _ _ _ _ _ S.2⟩

/-! ## S4: the vacuum in the cube-fixed block — filled in `YMGap/CubeVacuum.lean`

**`vacuum_fixed`** (Perron–Frobenius: the entrywise modulus of a top eigenvector, averaged over the group; no
`sorry`). It does not use the invariance hypothesis beyond `P = avgMat` and `P H = H P`. -/

/-! ## S5, S6: the open inputs, at connected groups -/

/-- **S5 (open: line A's thermal input).** The time defect at the torus's own period vanishes along every family of
every simple connected group (`ChessRoute.FamilyPeriodDefect`, at connected groups): no rate is asked.

A sufficient condition is proved in `YMGap/CubeDefect.lean`: the block start along the family
(`CubeDefect.BlockStartAt`, the body of `BlockPeriod.FamilyBlockStart` at one family) gives it with the rate
`periodDefect ≤ e^{−Δ·period}` (`periodDefect_le_of_blockStartAt`, `periodDefect_of_blockStartAt`). It is NOT used as
the open step here: the block start is line A's start, and in its all-group form it gives the terminal by itself
(`ChessBound.jointExistenceWithGap_of_blockStart`), so assuming it would make S6 superfluous. The cube route asks only
this weaker statement together with S6. Not refuted at connected groups; at `SO(3) × ℤ/2` the all-group form of the
block start is (`TwoComponent`). -/
theorem periodDefect_connected (g : GaugeGroup) (hg : g.IsSimple) (hc : ConnectedStart.ConnectedGroup g)
    (C : YM.Family g.core) (hm : C.Makes) (o : YM.Extraction.Order) (S : YM.Table C.book) (F : YM.Spec.Final C o S) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x in o.fuse, periodDefect C x < ε := by
  sorry

/-- **S6 (open: the gap, on the A₁g partition functions).** At every simple connected group and every family their
construction returns (penalty one), the A₁g rung (`CubeA1g.A1gRungAt`): there is `n > 0` such that at all large
lattices, at one time period `N > 0` of that lattice, `(ZA(N)² − ZA(2N)) ZA(N)² < 2 φ^{−n a N} ZA(2N)²`, where
`ZA(N) = (1/48) Σ_g twistZ g N` is the average over the cube of the slice's partition functions at time period `N`
closed through the cube move `g` (`CubeTwistTrace.twistZ`, `ZA`; at `g = 1` it is their `closed` of `N` copies of
`heat`, `twistZ_one`). No quadrature level, no eigenvalue and no test enters.

It replaces the ratio on the quadrature forms as the open step (2026-11-20; Tom: "deploy an opus on the twisted
symSample_learns"): the ratio follows from it (`a1gRatio_connected` below), because
`(ZA(N)² − ZA(2N)) ZA(N)² / (2 ZA(2N)²)` bounds `(λ₁/λ₀)ᴺ` on the cube-fixed block from above at every quadrature level
(`CubeA1g.ratio_of_traces`) and the block traces tend to `ZA` (`blockTrace_tendsto`). It is sufficient for the ratio.
The converse, with an arbitrarily small loss in `n`, needs the limit of the block spectra to be the spectrum of a
trace-class operator and is not proved in Lean. Not proved either: `twistZ` real and nonnegative, and its
identification with a Wilson partition function on the lattice glued through `g`. -/
theorem a1gRung_connected (g : GaugeGroup) (hg : g.IsSimple) (hc : ConnectedStart.ConnectedGroup g)
    (C : YM.Family g.core) (hm : C.Makes) (hpen : C.path.levels.clock.kernel.penalty = 1) (o : YM.Extraction.Order)
    (S : YM.Table C.book) (F : YM.Spec.Final C o S) : A1gRungAt C o := by
  sorry

open YangMills.GoldenCubeGap YangMills.H4Fold in
/-- **The ratio on the cube-fixed block** (a theorem from S6 by `CubeA1g.a1gRatio_of_rung`; the open step itself
until 2026-11-20). At every simple connected group and every family their construction returns (penalty one) there is
`n > 0` such that for every orbit family, at all large lattices, on every cube-adapted form, the eigenvalues of the
cube-fixed block other than the top are eventually at most `φ^{−n a}` times the top: `n` rungs per unit of physical
time on the A₁g states. -/
theorem a1gRatio_connected (g : GaugeGroup) (hg : g.IsSimple) (hc : ConnectedStart.ConnectedGroup g)
    (C : YM.Family g.core) (hm : C.Makes) (hpen : C.path.levels.clock.kernel.penalty = 1) (o : YM.Extraction.Order)
    (S : YM.Table C.book) (F : YM.Spec.Final C o S) :
    ∃ n : ℝ, 0 < n ∧ ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ),
      ∀ᶠ x in o.fuse, ∀ Q : LatticeCubeChess C x W c, CubeAdapted Q →
        ∀ᶠ j in atTop, ∀ a : Fin (Q.d j), (true, a) ≠ Q.toCubeQuad.topB j →
          Q.toCubeQuad.lamB j (true, a) / Q.toCubeQuad.lamB j (Q.toCubeQuad.topB j)
            ≤ rungFactor (n * C.S.a x.1) :=
  a1gRatio_of_rung C o (a1gRung_connected g hg hc C hm hpen o S F)

/-! ## The assembly -/

open YangMills.GoldenCubeGap YangMills.BraidTime YangMills.BraidLadder YangMills.H4Fold
open scoped goldenRatio

/-- On a cube-adapted form, the ratio on the cube-fixed block gives the ratio on the labelled states (S4: the top is
in the cube-fixed block, so the labels are that block, `labelled_iff`). -/
theorem labelRatio_of_fixedRatio {G : YM.Gauge} {β : ℝ} {n : YM.Lattice.Side} {k : ℕ} {P0 P1 P2 Ch : ℝ}
    (Q : CubeChess G β n k P0 P1 P2 Ch) (hQ : CubeAdapted Q) {r : ℝ} (j : ℕ)
    (h : ∀ a : Fin (Q.d j), (true, a) ≠ Q.toCubeQuad.topB j →
      Q.toCubeQuad.lamB j (true, a) / Q.toCubeQuad.lamB j (Q.toCubeQuad.topB j) ≤ r) :
    Q.toCubeQuad.toCubeRep.ratio r j := by
  obtain ⟨act, hP, hH, hpos, -⟩ := hQ j
  have hv := vacuum_fixed Q.toCubeQuad j CubeG (act := act) hP hH hpos
  intro i hA hi
  have hl := (Q.toCubeQuad.labelled_iff j hv i).mp hA
  rcases hx : Q.toCubeQuad.idx j i with ⟨b, a⟩
  rw [hx] at hl
  simp only at hl
  subst hl
  have hx' : Q.toCubeQuad.idx j i = (true, a) := hx
  have hne : (true, a) ≠ Q.toCubeQuad.topB j := by
    intro he
    apply hi
    have h2 : Q.toCubeQuad.idx j i = Q.toCubeQuad.idx j (Q.toCubeQuad.S' j).top := by
      rw [Q.toCubeQuad.S'_top, hx', he]
    exact (Q.toCubeQuad.idx j).injective h2
  have := h a hne
  change Q.toCubeQuad.lamB j (Q.toCubeQuad.idx j i) / Q.toCubeQuad.lamB j (Q.toCubeQuad.idx j (Q.toCubeQuad.S' j).top)
    ≤ r
  rw [hx', Q.toCubeQuad.S'_top]
  exact this

/-- `φ^{−(n log φ) a}`: the rate `Δ = n log φ` per lattice step is `rungFactor (n a)`. -/
lemma exp_eq_rung (n a : ℝ) : Real.exp (-(n * Real.log φ * a)) = rungFactor (n * a) := exp_rate_eq_rung n a

/-- **S3, S4 and the A₁g rung at one family give the input of `CubeTransfer` at the rate `n log φ`.** -/
theorem cubeTransferGapFamily_of_rung (g : GaugeGroup) (C : YM.Family g.core) (hm : C.Makes)
    (o : YM.Extraction.Order) (hR : A1gRungAt C o) :
    ∃ n : ℝ, 0 < n ∧ CubeTransferGapFamily C o (n * Real.log φ) := by
  obtain ⟨n, hn, h6⟩ := a1gRatio_of_rung C o hR
  refine ⟨n, hn, fun m W c => ?_⟩
  filter_upwards [cubeChess_exists g C hm o W c, h6 m W c] with x hx h6x
  obtain ⟨Q, hQ⟩ := hx
  refine ⟨Q, ?_⟩
  filter_upwards [h6x Q hQ] with j hj
  have e : Real.exp (-(n * Real.log φ * C.S.a x.1)) = rungFactor (n * C.S.a x.1) := exp_eq_rung n _
  rw [e]
  exact labelRatio_of_fixedRatio Q hQ j hj

/-- **S3, S4, S6 give the input of `CubeTransfer` at the rate `n log φ`.** -/
theorem cubeTransferGapFamily_of_steps (g : GaugeGroup) (hg : g.IsSimple) (hc : ConnectedStart.ConnectedGroup g)
    (C : YM.Family g.core) (hm : C.Makes) (hpen : C.path.levels.clock.kernel.penalty = 1) (o : YM.Extraction.Order)
    (S : YM.Table C.book) (F : YM.Spec.Final C o S) :
    ∃ n : ℝ, 0 < n ∧ CubeTransferGapFamily C o (n * Real.log φ) :=
  cubeTransferGapFamily_of_rung g C hm o (a1gRung_connected g hg hc C hm hpen o S F)

/-- **S6 as one closed statement** (open): the A₁g rung at every family of every simple connected group that their
construction returns (penalty one). Its only proof here is the `sorry` of `a1gRung_connected`. -/
def A1gRungConnected : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedStart.ConnectedGroup g → ∀ C : YM.Family g.core, C.Makes →
    C.path.levels.clock.kernel.penalty = 1 → ∀ (o : YM.Extraction.Order) (S : YM.Table C.book),
      YM.Spec.Final C o S → A1gRungAt C o

/-- **S6 gives the cube gap at every simple connected group** (`DoorWiring.FamilyCubeGapConnected`; no `sorry`). -/
theorem cubeGapConnected_of_a1gRung (h : A1gRungConnected) : DoorWiring.FamilyCubeGapConnected := by
  intro g hg hc C hm hpen o S F
  obtain ⟨n, hn, hfam⟩ := cubeTransferGapFamily_of_rung g C hm o (h g hg hc C hm hpen o S F)
  exact ⟨n * Real.log φ, mul_pos hn log_φ_pos, hfam⟩

/-- **The cube route from S5 and S6, as closed statements** (no `sorry`): S5 is
`DoorWiring.FamilyPeriodDefectConnected`, the first input of line A's split as well. -/
theorem jointExistenceWithGapConnected_of_defect_rung (hD : DoorWiring.FamilyPeriodDefectConnected)
    (hR : A1gRungConnected) : ConnectedStart.JointExistenceWithGapConnected :=
  DoorWiring.jointExistenceWithGapConnected_of_defect_cubeGap hD (cubeGapConnected_of_a1gRung hR)

/-- S5 from its `sorry` (`periodDefect_connected`, asked of every family; the closed statement asks penalty one). -/
theorem periodDefectConnected_of_step : DoorWiring.FamilyPeriodDefectConnected :=
  fun g hg hc C hm _ o S F => periodDefect_connected g hg hc C hm o S F

/-- S6 from its `sorry` (`a1gRung_connected`). -/
theorem a1gRungConnected_of_step : A1gRungConnected := a1gRung_connected

/-- **The input of `CubeTransfer` at every simple connected group** (S3–S6). -/
theorem cubeTransferGapAt_of_steps (g : GaugeGroup) (hg : g.IsSimple) (hc : ConnectedStart.ConnectedGroup g) :
    CubeTransferGapAt g :=
  (DoorWiring.cubeTransferGapAt_iff g).mpr ⟨periodDefectConnected_of_step g hg hc,
    cubeGapConnected_of_a1gRung a1gRungConnected_of_step g hg hc⟩

/-- **The terminal at every simple connected group, from the steps.** -/
theorem jointExistenceWithGapConnected_of_cube : ConnectedStart.JointExistenceWithGapConnected :=
  jointExistenceWithGapConnected_of_defect_rung periodDefectConnected_of_step a1gRungConnected_of_step

/-- Two half steps make the unit step: `(φ^{−n/48})² = φ^{−n/24}`. -/
lemma rungFactor_48_sq (n : ℝ) : rungFactor (n / 48) ^ 2 = rungFactor (n / 24) := by
  unfold rungFactor
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

section words

open YM.Word

variable {g : GaugeGroup} {C : Family g.core} {p : Extraction.Order} {S : Table C.book} (F : Final C p S)

/-- **Every word, per half unit of time**: at a simple connected group and a family their construction returns, there
is `n > 0` (S6) with the square norm off the vacuum after `N` half units at most `(φ^{−n/48})ᴺ K`. -/
theorem word_bound_half (hg : g.IsSimple) (hc : ConnectedStart.ConnectedGroup g) (hm : C.Makes)
    (hpen : C.path.levels.clock.kernel.penalty = 1) :
    ∃ n : ℝ, 0 < n ∧ ∀ {w : C.book.Word} (hw : Positive w timeAxis), ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ,
      ‖F.α.leaps.flow.E (N • half) (F.α.leaps.GNS.plant ⟨w, hw⟩)‖ ^ 2
        ≤ ‖inner ℂ F.α.leaps.omega (F.α.leaps.GNS.plant ⟨w, hw⟩)‖ ^ 2 + rungFactor (n / 48) ^ N * K := by
  obtain ⟨n, hn, h⟩ := cubeTransferGapFamily_of_steps g hg hc C hm hpen p S F
  have hch := PenaltyOne.chessDefectAt hg C hm p S F (periodDefect_connected g hg hc C hm p S F)
  exact ⟨n, hn, fun hw => word_golden F hm hn hch h hw⟩

/-- **Every word, per unit of time**: the square norm off the vacuum after `N` units (the times `(2N) • ½`) at most
`(φ^{−n/24})ᴺ K`, the same `n` as `word_bound_half`. -/
theorem word_bound_unit (hg : g.IsSimple) (hc : ConnectedStart.ConnectedGroup g) (hm : C.Makes)
    (hpen : C.path.levels.clock.kernel.penalty = 1) :
    ∃ n : ℝ, 0 < n ∧ ∀ {w : C.book.Word} (hw : Positive w timeAxis), ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ,
      ‖F.α.leaps.flow.E ((2 * N) • half) (F.α.leaps.GNS.plant ⟨w, hw⟩)‖ ^ 2
        ≤ ‖inner ℂ F.α.leaps.omega (F.α.leaps.GNS.plant ⟨w, hw⟩)‖ ^ 2 + rungFactor (n / 24) ^ N * K := by
  obtain ⟨n, hn, h⟩ := word_bound_half F hg hc hm hpen
  refine ⟨n, hn, fun hw => ?_⟩
  obtain ⟨K, hK, hb⟩ := h hw
  refine ⟨K, hK, fun N => ?_⟩
  have := hb (2 * N)
  rwa [pow_mul, rungFactor_48_sq] at this

/-- **The decay rate in the separation of the pair, `n log φ / 48`**, the same `n` (S6). -/
theorem decay_rate (Q : YM.OPE.Orbits.Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)
    (hg : g.IsSimple) (hc : ConnectedStart.ConnectedGroup g) (hm : C.Makes)
    (hpen : C.path.levels.clock.kernel.penalty = 1) :
    ∃ n : ℝ, 0 < n ∧ (hierarchy F Q).DiagonalDecay starTag (n * Real.log φ / 48) := by
  obtain ⟨n, hn, h⟩ := cubeTransferGapFamily_of_steps g hg hc C hm hpen p S F
  have hch := PenaltyOne.chessDefectAt hg C hm p S F (periodDefect_connected g hg hc C hm p S F)
  exact ⟨n, hn, diagonalDecay_golden F Q hm hn hch h⟩

end words

end YangMills.CubeSkeleton
