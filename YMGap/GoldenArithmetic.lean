import YMGap.GoldenTree
import GoldenResidue

/-!
# The golden tree kernel and the arithmetic of `ℚ(√5)` (2026-11-15)

`YMGap/GoldenTree.lean` proves that the golden tree kernel has amplitude `1/√5` and gap `2 log φ` as real numbers.
`GoldenResidue.lean` (from the rh-lean repository, adapted to this pin; see `lakefile.toml` and
`GoldenResidue.pin.diff`) proves that `ℚ(√5)` has discriminant `5`, class number `1`, regulator `log φ`, that the
residue of its Dedekind zeta function at `s = 1` is `2 log φ/√5`, and that this is `L(1, χ₅)`. This file joins them.

* `golden_gap_eq_regulator`: the gap is twice the regulator.
* `golden_amplitude_eq_discr`: the amplitude is `1/√|discriminant|`.
* **`golden_residue_eq_dedekind`**: amplitude × gap is the residue of `ζ_{ℚ(√5)}` at `s = 1`.
* **`golden_residue_eq_LFunction`**: amplitude × gap is `L(1, χ₅)`.

These are identities between a constant of a kernel on a tree and invariants of a number field. They hold, with its
own unit, for every real quadratic field of class number one whose unit has integer trace; trace `3` is the smallest.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.GoldenTree

open RH.GoldenResidue

/-- **The gap of the golden tree kernel is twice the regulator of `ℚ(√5)`.** -/
theorem golden_gap_eq_regulator : -Real.log goldenWeight = 2 * NumberField.Units.regulator K := by
  rw [golden_gap, regulator_K]

/-- **The amplitude of the golden tree kernel is `1/√|d|`**, `d = 5` the discriminant of `ℚ(√5)`. -/
theorem golden_amplitude_eq_discr : (1 : ℝ) / √5 = 1 / Real.sqrt |((NumberField.discr K : ℤ) : ℝ)| := by
  rw [discr_K]
  norm_num

/-- **Amplitude times gap is the residue of `ζ_{ℚ(√5)}` at `s = 1`.** -/
theorem golden_residue_eq_dedekind :
    1 / √5 * (-Real.log goldenWeight) = NumberField.dedekindZeta_residue K := by
  rw [golden_residue, residue]

/-- **Amplitude times gap is `L(1, χ₅)`.** -/
theorem golden_residue_eq_LFunction :
    ((1 / √5 * (-Real.log goldenWeight) : ℝ) : ℂ) = DirichletCharacter.LFunction RH.Golden.chi5 1 := by
  rw [golden_residue, LFunction_chi5_one]

end YangMills.GoldenTree
