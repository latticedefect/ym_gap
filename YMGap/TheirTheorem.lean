import YMGap.SmearedVectors
import Solution

/-!
# The terminal from the submission's theorem and the one-scale inequality (2026-11-15)

Until now the open statement restated the submission's existence theorem with one addition, and that the
statement without the addition is what the submission proves was checked by reading. This file imports their
final theorem (`YangMills.constructed`, `Construction.lean`; `YangMills.jointExistence`, `Solution.lean`), copied
unchanged with its whole import closure, and uses it. The open statement becomes the inequality alone.

## What is here

* `OneScaleInequality`: every family carrying the data of the submission's construction (a `YM.Spec.Final`)
  satisfies the one-scale inequality on its Wilson lattice measures (`LatticeBlockContraction`), at some physical
  time and with some factor less than one.
* **`constructedLatticeContraction_of_inequality`**: their theorem `YangMills.constructed` and
  `OneScaleInequality` give `ConstructedLatticeContraction`.
* **`jointExistenceWithGap_of_inequality`**: `OneScaleInequality → JointExistenceWithGap`.

## The quantifier

Their theorem is an existence statement: for each simple group there is a family with the data `Final` along every
refinement. To use it, the inequality has to be asked of every family their theorem could produce. It is asked
here of every family with a `Final`. That is a universal statement, and it is stronger than the earlier form
(`ConstructedLatticeContraction`: there is a family with the data and the inequality), which it implies.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary
open scoped NNReal

/-- **The one-scale inequality (physics; open).** Every family carrying the data of the submission's construction
(`Final`: the calibration, the continuum limit, the phases and the reconstruction, along an order `o`) satisfies
the one-scale inequality on its Wilson lattice measures: for some physical time `2ℓ > 0` and some `κ < 1`, every
finite combination `F` of smeared words in the future half-space has
`Re⟨(θF)^* · F_{2ℓ}⟩ − |⟨F⟩|² ≤ κ (Re⟨(θF)^* · F⟩ − |⟨F⟩|²) + ε` under the Wilson law, for every `ε > 0`, on all
large volumes and in each all fine lattices. -/
def OneScaleInequality : Prop :=
  ∀ (g : GaugeGroup), g.IsSimple → ∀ (C : YM.Family g.core) (o : Extraction.Order) (S : Table C.book),
    Final C o S →
      ∃ (ℓ : ℝ≥0) (κ : ℝ), 0 < ℓ ∧ 0 ≤ κ ∧ κ < 1 ∧ LatticeBlockContraction C o (ℓ + ℓ) κ

/-- **The submission's theorem with the one-scale inequality.** Their `YangMills.constructed` supplies the family,
its regularity and, along every refinement, the table, the data `Final`, the reader and the public properties;
the inequality is then asked of that family. -/
theorem constructedLatticeContraction_of_inequality (h : OneScaleInequality) :
    ConstructedLatticeContraction := by
  intro g hg
  obtain ⟨C, -, -, hreg, orders⟩ := YangMills.constructed.{0, 0} g hg 1 zero_lt_one
  refine ⟨C, hreg, fun p hp => ?_⟩
  obtain ⟨q, S, F, L, Q, M, X, core, -⟩ := orders ⟨.full, ⟨p, hp⟩⟩
  obtain ⟨ℓ, κ, hℓ, hκ0, hκ1, hc⟩ := h g hg C _ S F
  exact ⟨q.per, q.per.monotone, _, S, F, Q, core, ℓ, κ, hℓ, hκ0, hκ1, hc⟩

/-- **The terminal from the submission's theorem and the one-scale inequality.** -/
theorem jointExistenceWithGap_of_inequality (h : OneScaleInequality) : JointExistenceWithGap :=
  jointExistenceWithGap_of_latticeContraction (constructedLatticeContraction_of_inequality h)

/-- The submission's own theorem, as proved in their `Solution.lean` and built here. -/
theorem theirJointExistence : JointExistence := YangMills.jointExistence

end YangMills
