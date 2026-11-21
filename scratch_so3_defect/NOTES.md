# The time defect of `SO(3) ⊕ 1₄` along the families of `SO(3) × ℤ/2` (2026-11-20)

Scope: the first input of `SectorCycles.jointExistenceWithGapAt₂_cycles` (and of `SectorProduct.jointExistenceWithGapAt₂`).
Lean: `YMGap/SO3Defect.lean` (namespace `YangMills.SO3Defect`). Receipts here: `check3.out` (clean `-o` check, no
output), `axioms.lean` / `axioms.out` (17 theorems, each `[propext, Classical.choice, Quot.sound]`).
Not done: `YMGap.lean` import, `scripts/graph.py` area, `dag/` (not mine to edit).

## 1. The input, unfolded one level

For every `C : YM.Family G₂` (`G₂ = TwoComponent.G₂`, `SO(3) × ℤ/2 ⊂ U(7)`) with `C.Makes`, penalty one, every order
`o`, table `S`, `YM.Spec.Final C o S`:

```
SOTimeDefectAt C o :=
  ∃ Δ > 0, ∀ᶠ x in o.fuse,
    SliceDoubling.defect (G := SO) (n := C.side x.1 x.2) YM.timeAxis (C.beta x.1 x.2) (C.side x.1 x.2).val
      ≤ exp (−(Δ · C.S.period x.2))
SliceDoubling.defect a β N := 2 log (periodZ a β N).re − log (periodZ a β (2N)).re
```

`SO = gaugeSO.core` (`Centreless.gaugeSO`, `SO(3) ⊕ 1₄`). `periodZ a β N` is the Wilson partition function over the
spatial torus of side `n` with time period `N` (`SliceGaussLaw`); at `N = n` it is the cubic `partition SO n β`
(`SliceGaussLaw.periodZ_side`). `C.side N p = period p · denominator N`, `C.S.a N · C.side N p = period p`
(`Schedule.span_side`); so `P = period` is the physical side. The coupling is that of the `G₂` family (the `SO`
factor of the `G₂` Wilson weight is the `SO` weight at the same `β`: `TwoComponent.price_Phi`,
`SectorProduct.weight_Φ`), above `bar/2 > 3.25·10⁵` (`TwoComponent.not_torusStartConstOne`'s proof).

## 2. The map (d)

### 2a. Doors that ask exactly this statement

| door | file | asks |
|---|---|---|
| `jointExistenceWithGapAt₂_cycles` | `SectorCycles` | this ∧ the `ℤ/2` cycle sums (other agent) |
| `jointExistenceWithGapAt₂`, `sectorDefectGap₂` | `SectorProduct` | this ∧ the `ℤ/2` brick sectors (same content, `brickSectorDefect_cycles`) |
| through `sectorDefectGap₂` → `QuarterTwist.SectorDefectGap` → `brickSectorGap_of_sectorDefect` → `SectorBrick.sumGapFamily_of_brickSectorGap` → `SectorSum.jointExistenceWithGapAt_of_sumGapAt` | | the split `brickSectorDefect₂`: `G₂` sector defect = `SO` time defect + `ℤ/2` sector defect |

Same statement under other names: at a group `g` along its own families the body is `YangMills.periodDefect C x ≤
e^{−ΔP}` (`ChessRoute.periodDefect`), i.e. `FamilyPeriodRate` (`PeriodRate`) family by family. Here the group of
the defect (`SO`) and the group of the family (`G₂`) differ, which no other statement in the record has.

### 2b. Line A's inputs at `SO(3) ⊕ 1₄` do not reach it

`ConnectedStart.StartAt gaugeSO`, `FamilyStartConnected`, `CentrelessDoors.torusStartSO_of_*`,
`centreHalves_iff_torusStartSO`, `PenaltyOne.OwnStartAt`, `TorusStartConstAt`: all quantify over
`C : YM.Family gaugeSO.core`. Nothing in `YMGap/` builds a family of `gaugeSO.core` from a family of `G₂`
(`grep "Family gaugeSO\|Family SO\|Family G₂"`: only `CentrelessDoors` 481–510, `SectorProduct`, `SectorCycles`).
A `YM.Family` carries a `History`, `Frames`, sections and a factory per group (`YM/Source/Construction.lean`), so
the transport is a construction in their library, not done.

### 2c. The all-group inputs that would give it are false

Every all-group line-A input, evaluated at `gauge₂`, gives the `G₂` time defect, which bounds the `SO` time defect
(`G₂` defect = `SO` + `ℤ/2`, the second nonnegative). But they are false at `gauge₂`:
`TwoComponent.not_ownStart`, `not_torusStartConst(One)` (record), and, new here (corollaries):
`SO3Defect.not_mixingByGroup`, `not_iterationByGroup`, `not_referenceIterationByGroup`, `not_familySplitStart`,
`not_familyDirectionalStart`, `not_pinnedMixing_and_length X K` (each is an input of a proved door to
`FamilyOwnStart`, `dag/ROUTES.md` implications 731, 861, 910, 943, 945/949, 953), and
**`not_pinnedMixingAt₂ X K (hX : 0 < X 60) : ¬ PinnedMixingAt gauge₂ X K`** (at `β = 30`, `doublingDefect₂_ge`).

`FamilyPeriodRate`, `FamilyPeriodDefect`, `FamilyBlockStart`, `FamilyBoxStart`, `FamilyConfined` at `gauge₂`: I
believe each is false (the plain `ℤ/2` time defect on `(n; n, n, n)` tends to `log 8`), but this is **not proved**.
The route: `Σ_e brickSectorZ_e = periodZ` (`JointFlux.sum_joint`), `brickSectorZ_cycleSum` (`SectorCycles`),
`SignedTail.log_xG_sub_le` (every `G(τ)` within `ε` of `G(0)`), `TimeCover.time_defect_le_self` (`G(0)`'s time
defect small), and the count `card_kerT` / `card_sector_double` of `YMGap/CycleCount.lean` (the other agent's,
uncommitted, not compiled; I did not import it). With those, `2 log|kerT_n| − log|kerT_{2n}| = log 8`.

### 2d. The doors below line A's start, at `SO(3) ⊕ 1₄`

| input | file | per group? | at `SO(3) ⊕ 1₄` reaches this target? |
|---|---|---|---|
| `PinnedMixingAt g X K` ∧ `MixingLengthAt g X` (`MixingByGroup`) | `MixingExponent` | yes | **yes, new**: `jointExistenceWithGapAt₂_of_pinnedSO` (exp `X`); the general door needs `MixingLengthAt gauge₂ X` |
| `DirectionalMixingAt g X K` | `DirectionalStart` | yes | not joined here (its cube defect in the time direction is this defect; `start_le_directional` gives `SOMixing`-type bounds) |
| `StiffIterationAt …`, `IterationByGroup` | `StiffnessIteration` | yes | not joined (goes through `CoupledMixingAt`, same shape as `PinnedMixingAt`) |
| `ReferenceIterationByGroup` | `ReferenceStiffness` | yes | not joined |
| `FamilyBlockStart`, `FamilyBoxStart`, `FamilyOwnStart`, `FamilyCubicStart`, `FamilyConfined`, `FamilyHodge` | `BlockPeriod`, `BoxDoor`, `CubicRoute`, `ConfinedTrace`, `HodgeIndex` | per family of `g.core` | no (2b) |
| `HodgeIndex`, `CubicClock`, `GapCertificate.certified_iff`, `KreinPencil.contractsAt_iff_*` | | | PLAN records them as restatements of the gap (PLAN lines 233, 243, 558 C2: "as an existence statement a certificate is the gap form and no more") |

### 2e. Which is the weakest

For this target, the weakest named statements now are:

1. `SOTimeDefectAt C o` itself (the record's input; nothing proves it).
2. Coupling-uniform, no family: **`SO3Defect.SOTimeMixing X K`** with `MixingLengthAt gauge₂ X`:
   `∀ β ≥ 0, ∀ n ≥ X(2β), D_SO(β; n, n) ≤ K e^{−n/X(2β)}`. It follows from `PinnedMixingAt gaugeSO X K`
   (`soMixing_of_pinnedSO`, `soTimeMixing_of_soMixing`) and from `PinnedMixingAt gauge₂ X K`
   (`soMixing_of_pinned₂`), so it is weaker than the `gauge₂` instance of `MixingByGroup` (false for `X(60) > 0`) and
   than the `gaugeSO` instance at the same `X`. It is stronger than the target (uniform in `β`, `n`).

## 3. What was tried, and why it did or did not give (a)–(c)

* (a) Not attempted as a proof: at the family's couplings the statement is the finite-volume gap of `SO(3)` at weak
  coupling; no expansion in the record converges there (PLAN R6, "Where they meet").
* (b) Delivered: `soTimeDefectAt_of_mixing` (§4). Rejected forms: (i) the bound at a shorter time period `N₀` with
  `n/N₀ ≥ P/T₀` plus `BlockPeriod.defect_le_of_ratio`: it gives the target, but it asks the defect at a fixed physical
  time on a spatial torus of growing side, which the record's `BlockRoute.FamilyBlockDefect` at `k = 0` already is;
  (ii) the constant form `∃ K Δ, D ≤ K e^{−ΔP}`: equivalent, a rename; (iii) dyadic time periods: their periods are
  `4(M + i + 1)` with odd blocks (`BoxDoor.block_gt`, memory "AsDivisors"), vacuous.
* (c) Delivered: the corollary refutations of 2c; `not_pinnedMixingAt₂` uses `doublingDefect₂_ge` directly.
* A transport `Family G₂ → Family gaugeSO.core` would let `ConnectedStart.StartAt gaugeSO` reach the target; not
  attempted (their `Family` is a large structure, 2b).

## 4. φ⁴ (the owner's question "is it a φ⁴ time defect"), tested against the Lean

Read: `LossContraction.lean` header ("Krein, φ⁴"), `WalkEntropy.lean` header, `KreinPencil`, `GapCertificate`
(via PLAN C2–C4), rh-lean `plans_2026-11-20/level_join/NOTES.md` 95–120 and `LatchClose.lean` 163–266 (`QE`, `G`,
`phi4Lower`, `QE_nonneg`), the Turok write-up §2c and lines 485–497, 1990–1998.

**(i) The trace identity and the defect as a function of the excited traces.** In `TraceConcentration.Spectrum`
(finite spectra `λ`, top `λ₀`): `Z n = Σ λᵢⁿ`, `s n = Z n / λ₀ⁿ − 1`; `Spectrum.Z_eq`: `Z n = λ₀ⁿ (1 + s n)`;
`exp_p`: `e^{p n} = Z(n)²/Z(2n)`; `exp_p_sub_one`, `Z_sq_sub_Z_two_mul`: `e^p − 1 = Σ_{i≠j} λᵢⁿλⱼⁿ / Z(2n)` (swap-odd
over swap trace); `one_add_s_le_exp`, `s_le`: `s ≤ p e^p`; `BlockRoute.p_le_two_s`: `p ≤ 2s`;
`TraceLadder.exp_p_ladder`: `p = log(s/(s − 2))`, `s = Z²/O`. The identity `p n = 2 log(1 + s n) − log(1 + s(2n))`
is not stated as one theorem; it is the first two lines of `p_le_two_s`'s proof (`h1`, from `Z_eq`). The Wilson
defect is the limit of `p` along the quadrature spectra (`SliceGaussLaw.slice_spectrum`; used in
`SliceDoubling.closed_defect_double_le`, `BlockPeriod.defect_le_of_ratio`).

With `Z := Tᴺ/λ₀ᴺ`, `e := 1`: `Tr Z − e = s N`, `Tr Z² − e² = s(2N)`. So the coordinator's reading is exact as
algebra: the second bracket is `QE`'s shape (`Tr Z² − e²`, `LatchClose.QE` without the factor `12/(p − 1)`), with the
transfer step for the Brandt operator and the vacuum for the photon. Nothing in either repository states that
identification as a theorem, and the Turok/thesis "φ⁴" (§2c: the quartic of `Γ_eff(z) = −z + log det(zI − B) +
122 log z`, `F'''' > 0`) is a fourth derivative of a free energy, not `Tr Z² − e²`; no Lean joins the two.

**(ii) The direction.** `QE ≥ 0` here is `s(2N) ≥ 0`, i.e. `λ₀^{2N} ≤ Z(2N)` (`Spectrum.top_pow_le_Z`). It enters the
defect with a minus sign, so it gives the **upper** bound `p N ≤ 2 log(1 + s N) ≤ 2 s N` (`p_le_two_s` uses exactly
`top_pow_le_Z (2N)`, its `h2`). `defect_nonneg` / `p_nonneg` is the other inequality, `Z(2N) ≤ Z(N)²`
(`Z_two_mul_le_sq`, `Tr Z² ≤ (Tr Z)²`). So the φ⁴-shaped positivity gives `D ≤ 2 × (excited trace at the own
period)`; it does not give `D ≤ e^{−ΔP}`, because it says nothing about the size of `s N`.

**(iii) Doors.** With `s ≤ p e^p` and `p ≤ 2s`, "`D ≤ e^{−ΔP}` eventually" and "`s ≤ e^{−ΔP}` eventually" are the same
statement up to constants: the φ⁴ form restates the target as decay of the excited trace. `phi4Lower` in rh-lean is a
lower-bound door and its own notes say it is "exactly as strong as its bound"; a lower bound on a `QE`-type term is
the wrong side here. The Krein/certificate forms (`KreinPencil.contractsAt_iff_area`, `GapCertificate.certified_iff`,
`constructedBlockContraction_iff_polePaid`) are on the infinite-volume chamber and are recorded as the gap restated.
No φ⁴, Krein or certificate form in the record gives a door for this defect that is weaker than the defect.

## 5. Proved in Lean today vs open

**Proved (`YMGap/SO3Defect.lean`, clean check, standard axioms):**

* `timeDefect_le_two (g) (n) (hβ : 0 ≤ β) : SliceDoubling.defect (G := g.core) (n := n) YM.timeAxis β n.val ≤ 2 * doublingDefect g n β`
* `soTimeMixing_of_soMixing : SOMixing X K → SOTimeMixing X (2 * K)`
* `soMixing_of_pinnedSO : PinnedMixingAt Centreless.gaugeSO X K → SOMixing X K`
* `doublingDefectSO_le₂ (n) (hβ) : doublingDefect gaugeSO n β ≤ doublingDefect gauge₂ n β`
* `soMixing_of_pinned₂ : PinnedMixingAt gauge₂ X K → SOMixing X K`
* **`soTimeDefectAt_of_mixing (hM : SOTimeMixing X K) (hL : MixingLengthAt gauge₂ X) (C : Family G₂) (hm : C.Makes) o S (F : Final C o S) : SOTimeDefectAt C o`**
* `soTimeDefectAt_of_expMixing (hC₀ : 0 < C₀) (hκ : 0 ≤ κ) (hs : 2κ · G₂.slopeConstant < 1) (hM : SOTimeMixing (expLength C₀ κ) K) … : SOTimeDefectAt C o`
* `jointExistenceWithGapAt₂_of_mixing`, `_of_expMixing`, `_of_pinnedSO : … → ConnectedStart.JointExistenceWithGapAt gauge₂` (with the `ℤ/2` cycle input of `SectorCycles` unchanged)
* `not_mixingByGroup`, `not_iterationByGroup`, `not_referenceIterationByGroup`, `not_familySplitStart`,
  `not_familyDirectionalStart`, `not_pinnedMixing_and_length`, `not_pinnedMixingAt₂`

**Open:**

* `SOTimeDefectAt C o` along the families of `G₂` (the target).
* `SOTimeMixing X K` with `MixingLengthAt gauge₂ X` for any `X`. Caution, not a theorem: for the exponential `X` below
  the exponent (`2κ·slope < 1`), their running makes `a · X(2β)` fall like `a^{1 − 2κ·slope}`, so the input asks
  decay on a vanishing fraction of the physical unit at every coupling; against asymptotic freedom that is shorter
  than the correlation length and probably false. The same caution applies to the record's `MixingByGroup` route at
  every group. The general-`X` door only uses `a · X(2β) ≤ L`; at `X` comparable to `1/a` the mixing length is not
  proved in the record (`mixingLengthAt_exp` needs the strict inequality).
* The falsity of `FamilyPeriodRate` / `FamilyPeriodDefect` at `gauge₂` (2c; route written, not proved).
* A transport of families `G₂ → gaugeSO.core` (2b).
* Whether `G₂.slopeConstant = GSO.slopeConstant` (same Lie algebra by `lie₂_eq`; not proved).
