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

/-!
# The open statement (2026-11-15)

The terminal `YangMills.jointExistenceWithGap` is proved here from the submission's own theorem
(`YangMills.constructed`, their `Construction.lean`, copied unchanged and built in this project) and one named
statement, left open with a proof placeholder. Nothing imports this file. It is not in the default build target,
so the default build has no `sorry`.

* `YangMills.oneScaleGap` — **the open problem: one gap inequality at one scale on the Wilson lattice measures.**
  Every family carrying the data of the submission's construction (`YM.Spec.Final`) satisfies, for some physical
  time `s > 0` and some `κ < 1`: every finite combination `F` of smeared words in the future half-space has, on all
  large volumes and in each all fine lattices, and up to any `ε > 0`,
  `κ Re ⟨(θF)^* · F⟩ − (1 + κ) Re ⟨(θF)^* · F_s⟩ + Re ⟨(θF)^* · F_{2s}⟩ ≥ 0`,
  where the expectations are under the Wilson law of the lattice and `F_s` is `F` moved forward in time by `s`
  (`OneScaleGap`, `LatticeGapAbove`, `YMGap/SecondDifference.lean`). Only reflected two-point pairs enter: no
  expectation value is subtracted and nothing is asked of the vacuum. Nothing in this project proves it.

The existence part is not restated here. It is their theorem.

## The change of 2026-11-15, evening

Until then the open statement was `OneScaleInequality` (`YMGap/TheirTheorem.lean`): the inequality with the
vacuum subtracted, which is the gap inequality above together with uniqueness of the vacuum of the mixed theory
(`oneScaleInequality_iff_gap_and_vacuum`, `YMGap/SecondDifference.lean`). `YMGap/PhaseGap.lean` proves that the
terminal needs the gap inequality only (`jointExistenceWithGap_of_gap`): every phase, the selected one included,
decays at the rate of the gap of the mixed theory, by the characters of the submission's phase decomposition. So
the vacuum statement `VacuumUnique` is no longer an input, and the open statement here is the weaker one.
`jointExistenceWithGap_of_inequality` (`YMGap/TheirTheorem.lean`) remains, and `OneScaleInequality` implies
`OneScaleGap`.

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
* the gap inequality of the mixed theory gives diagonal decay, and so the mass gap, of the selected phase
  (`YangMills.diagonalDecay_of_off_ground`, `hasMassGap_of_gapAbove`, `YMGap/PhaseGap.lean`).

The quantifier. `OneScaleGap` asks the inequality of every family with the data `Final`, because the submission's
theorem is an existence statement and the inequality has to hold for the family it produces. `Final` carries the
construction's own certificates (`Seed.cutoff : C.Makes`, `calibration`).

Three statements of earlier versions of this file are no longer on the route and are not proved: `TransferInput`
(the transfer step for every hierarchy with the public properties; `YMGap/Reduction.lean`), `EuclideanInput`
(every hierarchy with the public properties has Euclidean vectors; `YMGap/EuclideanGap.lean`) and
`ReconstructionInput` (`YMGap/Reduction.lean`).
-/

namespace YangMills

/-- **Open (physics).** Every family carrying the data of the submission's construction satisfies the gap
inequality on its Wilson lattice measures, at some physical time `s > 0` with some factor `κ < 1`. Reflected
two-point pairs only; no statement about the vacuum. -/
theorem oneScaleGap : OneScaleGap := by
  sorry

/-- **The terminal**, from the submission's theorem and the open statement above. -/
theorem jointExistenceWithGap : JointExistenceWithGap :=
  jointExistenceWithGap_of_gap oneScaleGap

end YangMills
