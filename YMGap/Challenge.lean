import YMGap.Reduction
import YMGap.LorentzGap
import YMGap.EuclideanGap
import YMGap.ConstructedVectors
import YMGap.ConstructedTransfer
import YMGap.ConstructedPhases
import YMGap.BlockContraction
import YMGap.LatticeContraction
import YMGap.SmearedVectors
import YMGap.TheirTheorem
import YMGap.PhaseGap
import YMGap.WordDecay
import YMGap.LossContraction

/-!
# The open statement (2026-11-15)

The terminal `YangMills.jointExistenceWithGap` is proved here from the submission's own theorem
(`YangMills.constructed`, their `Construction.lean`, copied unchanged and built in this project) and one named
statement, left open with a proof placeholder. Nothing imports this file. It is not in the default build target,
so the default build has no `sorry`.

* `YangMills.wordLossContraction` — **the open problem: contraction of the loss of single words in the mixed
  state.** For every family carrying the data of the submission's construction (`YM.Spec.Final`), there are a time
  step `s > 0` and `κ < 1` such that, for each word `W` of fields at strictly increasing positive Euclidean times,
  with `C(t) = S(θW · τ_t W)` the correlation of the mixed state at the reflected word followed by the word moved
  forward in time by `t`, and `D_k = Re C(ks) − Re C((k+1)s)` the loss of step `k`,
  `D_{m+1} ≤ κ D_m` for arbitrarily large `m`
  (`WordLossContraction`, `Hierarchy.MixedLossContraction`, `YMGap/LossContraction.lean`). One word at a time; three
  values of one correlation at equally spaced times; no constant, no starting time, no limit, no linear
  combinations, no statement about the vacuum. The correlations `S` are the public mixed correlations, the limits
  of the Wilson lattice expectations. Nothing in this project proves it.

The existence part is not restated here. It is their theorem.

## The changes of 2026-11-15, evening

The open statement was first `OneScaleInequality` (`YMGap/TheirTheorem.lean`): an inequality at one time step for
every finite combination of smeared words, with the vacuum subtracted. It is a gap inequality together with
uniqueness of the vacuum of the mixed theory (`oneScaleInequality_iff_gap_and_vacuum`,
`YMGap/SecondDifference.lean`).

1. `YMGap/PhaseGap.lean`: the terminal needs the gap inequality only (`jointExistenceWithGap_of_gap`). Every
   phase, the selected one included, decays at the rate of the gap of the mixed theory, by the characters of the
   submission's phase decomposition. The open statement became `OneScaleGap`.
2. `YMGap/WordDecay.lean`: the terminal needs only decay of each single word (`jointExistenceWithGap_of_mixedWordDecay`),
   and the gap inequality implies it (`mixedWordDecay_of_gap`). The open statement became `MixedWordDecay`.

3. `YMGap/LossContraction.lean`: decay of a single word is the contraction of its loss at arbitrarily late steps
   (`wordLossContraction_iff_mixedWordDecay`). The constant, the starting time and the limit of `MixedWordDecay`
   are gone. The open statement became `WordLossContraction`; it is equivalent to `MixedWordDecay`, not weaker.

So `OneScaleInequality → OneScaleGap → MixedWordDecay ↔ WordLossContraction → JointExistenceWithGap`, each arrow a
theorem of this project. `jointExistenceWithGap_of_inequality`, `jointExistenceWithGap_of_gap` and
`jointExistenceWithGap_of_mixedWordDecay` remain.

Proved and no longer open:

* `LorentzInput` (`YangMills.lorentzInput_holds`, `YMGap/LorentzGap.lean`);
* the step from decay of the selected phase to the mass gap given the Euclidean vectors
  (`Hierarchy.hasMassGap_of_diagonalDecay`, `YMGap/EuclideanGap.lean`);
* the Euclidean vectors of the hierarchies of the submission's construction
  (`YangMills.hierarchy_euclideanVectorsWith`, `YMGap/ConstructedVectors.lean`, on the submission's own library);
* the coincidence of the phases for the hierarchies of the submission's construction, from a unique vacuum of the
  mixed theory (`YangMills.phasesAgree_of_uniqueHeat`, `YMGap/ConstructedPhases.lean`); no longer on the route;
* one step of contraction of the limit gives decay at every time, a unique vacuum and the mass gap
  (`YangMills.norm_E_le_exp`, `uniqueHeat_of_contractsAt`, `hasMassGap_of_contractsAt`,
  `YMGap/BlockContraction.lean`);
* the lattice inequality gives the one-scale inequality of the limit (`YangMills.contractsAt_of_lattice`,
  `YMGap/LatticeContraction.lean`, from the submission's smeared limits and its peaking argument), and the
  converse (`YangMills.latticeBlockContraction_of_contractsAt`, `YMGap/SmearedVectors.lean`, with the vectors of
  smeared words);
* the lattice gap inequality is the gap inequality of the limit, in both directions
  (`YangMills.latticeGapAbove_iff_gapAbove`, `YMGap/SecondDifference.lean`);
* contraction off the ground space of the mixed theory gives diagonal decay, and so the mass gap, of the selected
  phase (`YangMills.diagonalDecay_of_off_ground`, `hasMassGap_of_gapAbove`, `YMGap/PhaseGap.lean`);
* decay of every single word in the mixed state gives contraction off the ground space
  (`YangMills.contracts_off_ground_of_groundDecaying`, `hasMassGap_of_mixedDiagonalDecay`,
  `YMGap/WordDecay.lean`);
* the loss of a word is logarithmically convex in the step, and its contraction at arbitrarily late steps puts
  the word among the vectors that decay (`YangMills.loss_sq_le`, `mem_groundDecaying_of_loss`,
  `YMGap/LossContraction.lean`).

The quantifier. `WordLossContraction` asks the contraction of every family with the data `Final` and every reader, because
the submission's theorem is an existence statement and the contraction has to hold for the hierarchy it produces.
`Final` carries the construction's own certificates (`Seed.cutoff : C.Makes`, `calibration`).

Three statements of earlier versions of this file are no longer on the route and are not proved: `TransferInput`
(the transfer step for every hierarchy with the public properties; `YMGap/Reduction.lean`), `EuclideanInput`
(every hierarchy with the public properties has Euclidean vectors; `YMGap/EuclideanGap.lean`) and
`ReconstructionInput` (`YMGap/Reduction.lean`).
-/

namespace YangMills

/-- **Open (physics).** For every family carrying the data of the submission's construction there are a time step
`s > 0` and `κ < 1` such that, for each single word, the loss of its reflected two-point function in the mixed
state over one step, `D_k = Re C(ks) − Re C((k+1)s)`, contracts by `κ` in the next step, at arbitrarily late
steps. -/
theorem wordLossContraction : WordLossContraction := by
  sorry

/-- Decay of single words in the mixed state, from the open statement above. -/
theorem mixedWordDecay : MixedWordDecay :=
  mixedWordDecay_of_lossContraction wordLossContraction

/-- **The terminal**, from the submission's theorem and the open statement above. -/
theorem jointExistenceWithGap : JointExistenceWithGap :=
  jointExistenceWithGap_of_lossContraction wordLossContraction

end YangMills
