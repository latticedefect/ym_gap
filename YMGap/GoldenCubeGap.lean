import YMGap.CubeGap
import YMGap.BraidTime

/-!
# The cube-invariant gap on a golden rung: the chessboard divides the exponent by 48 (2026-11-20)

## Where this comes from

Tom, 2026-11-20: the contraction is "pure phi^-4 … it coul dbe phi^-n", "depending on the compression"; on being
told no map from their kernel to the ladder had been found: "we have the cheesboard and so much other work that we've
done on this proof"; "Yes, write it". The chessboard is `CubeChessboard`, `CubeSchwarz` (for every word of the selected
phase of every family, `|⟪z, e^{−τH}z⟫|⁴⁸ ≤ |⟪v, e^{−τH}v⟫|`, `v` its 48 copies), with the clustering of the copies
(`CubeCluster`) and the door `CubeGap`: a contraction `κ` of the cube-invariant sector gives every word `κ^{1/24}` per
step on the square norm off the vacuum (`CubeGap.selected_word_bound`), decay at the rate `−log κ/(48ℓ)`
(`diagonalDecay_of_cubeGap`), and the terminal (`jointExistenceWithGap_of_selectedCubeGap`). `BraidTime` has the rung
in nats: `ϕⁿ = e^{−n log φ}` (`ϕ_pow_eq_exp`).

## What is here

* `rungFactor n = e^{−n log φ}`, the contraction `φ⁻ⁿ` of `n` rungs, for real `n` (`rungFactor_nat`: it is `ϕᵏ` at a
  natural `k`); `rungFactor_pos`, `rungFactor_lt_one`; **`rungFactor_rpow`**: `(φ⁻ⁿ)^{1/24} = φ^{−n/24}`.
* **`golden_word_bound`**: if one step contracts the cube-invariant sector off the vacuum by `φ⁻ⁿ` (in norm), then
  for every word of the selected phase the square norm off the vacuum after `N` steps is at most `(φ^{−n/24})^N K`:
  `n/24` rungs a step on the square norm, `n/48` on the norm. `golden_word_bound_nat` for a whole number of rungs.
* **`golden_diagonalDecay`**: decay of every word of the selected phase at the rate `n log φ/(48ℓ)`: the compression
  of the cube-invariant sector, `n log φ` nats a step, divided by the 48 copies of the chessboard.
* `GoldenSelectedCubeGap`, **`goldenSelectedCubeGap_iff`** (it is `CubeGap.SelectedCubeGap`: every `κ ∈ (0, 1)` is
  `φ⁻ⁿ` for `n = −log κ/log φ`), **`jointExistenceWithGap_of_goldenCubeGap`**: the terminal.

## What this settles and what it does not

Settled: in the ladder's unit, the chessboard's compression is a division of the exponent: a rung `φ⁻ⁿ` on the
cube-invariant sector is `φ^{−n/48}` on every word of the selected phase, and gives the terminal.

Not settled. This is `CubeGap`'s door in another unit (`goldenSelectedCubeGap_iff`): it is not weaker than
`SelectedCubeGap`, and nothing here says which `n` the cube-invariant sector of their selected phase has, or that it
has one. The statement is about the selected phase's words (`DiagonalDecay`), not the mixed state's loss
(`WordLossContraction`). The open input stays the gap of the cube-invariant sector.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.GoldenCubeGap

open YM YM.OS YM.Word YangMills.ParitySwap YangMills.OddFromEven YangMills.ThreeMirrors
open YangMills.CubeGap YangMills.BraidTime YangMills.BraidLadder YangMills.H4Fold
open scoped NNReal InnerProductSpace goldenRatio

/-! ## The rung as a contraction -/

/-- **`n` rungs as a contraction**: `φ⁻ⁿ = e^{−n log φ}`, for real `n`. -/
def rungFactor (n : ℝ) : ℝ := Real.exp (-(n * Real.log φ))

lemma rungFactor_pos (n : ℝ) : 0 < rungFactor n := Real.exp_pos _

lemma rungFactor_lt_one {n : ℝ} (hn : 0 < n) : rungFactor n < 1 := by
  have h := Real.exp_lt_exp.mpr (neg_neg_of_pos (mul_pos hn log_φ_pos))
  rwa [Real.exp_zero] at h

/-- At a whole number of rungs it is `ϕᵏ`, `ϕ = φ⁻¹`. -/
lemma rungFactor_nat (k : ℕ) : rungFactor (k : ℝ) = ϕ ^ k := (ϕ_pow_eq_exp k).symm

/-- **The chessboard's root**: `(φ⁻ⁿ)^{1/24} = φ^{−n/24}`. -/
lemma rungFactor_rpow (n : ℝ) : rungFactor n ^ (1 / 24 : ℝ) = rungFactor (n / 24) := by
  unfold rungFactor
  rw [← Real.exp_mul]
  congr 1
  ring

/-! ## The door through the selected phase -/

section door

open YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary

variable {g : GaugeGroup} {C : Family g.core} {o : Extraction.Order} {S : Table C.book} (F : Final C o S)
  (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)

/-- **A golden rung on the cube-invariant sector, read on every word**: if one step contracts the cube-invariant
vectors off the vacuum by `φ⁻ⁿ`, the square norm off the vacuum of every future word after `N` steps is at most
`(φ^{−n/24})^N K`. The 48 copies of the chessboard divide the exponent. -/
theorem golden_word_bound {ℓ : ℝ≥0} (n : ℝ)
    (hg : CubeGap F.α.leaps (F.phase.phase.states F.α.atPoint).spin ℓ (rungFactor n)) {w : C.book.Word}
    (hw : Positive w timeAxis) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, ‖F.α.leaps.flow.E (N • ℓ) (F.α.leaps.GNS.plant ⟨w, hw⟩)‖ ^ 2
      ≤ ‖inner ℂ F.α.leaps.omega (F.α.leaps.GNS.plant ⟨w, hw⟩)‖ ^ 2 + rungFactor (n / 24) ^ N * K := by
  have h := selected_word_bound F (rungFactor_pos n).le hg hw
  rwa [rungFactor_rpow] at h

/-- The same for a whole number `k` of rungs, `ϕᵏ` on the cube-invariant sector. -/
theorem golden_word_bound_nat {ℓ : ℝ≥0} (k : ℕ)
    (hg : CubeGap F.α.leaps (F.phase.phase.states F.α.atPoint).spin ℓ (ϕ ^ k)) {w : C.book.Word}
    (hw : Positive w timeAxis) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, ‖F.α.leaps.flow.E (N • ℓ) (F.α.leaps.GNS.plant ⟨w, hw⟩)‖ ^ 2
      ≤ ‖inner ℂ F.α.leaps.omega (F.α.leaps.GNS.plant ⟨w, hw⟩)‖ ^ 2 + rungFactor ((k : ℝ) / 24) ^ N * K := by
  rw [← rungFactor_nat] at hg
  exact golden_word_bound F (k : ℝ) hg hw

/-- **The decay of every word of the selected phase at the rate `n log φ/(48ℓ)`**, from a golden rung `φ⁻ⁿ` on the
cube-invariant sector: its compression, `n log φ` nats a step, divided by the 48 copies. -/
theorem golden_diagonalDecay {ℓ : ℝ≥0} {n : ℝ} (hℓ : 0 < ℓ) (hn : 0 < n)
    (hg : CubeGap F.α.leaps (F.phase.phase.states F.α.atPoint).spin ℓ (rungFactor n)) :
    (hierarchy F Q).DiagonalDecay starTag (n * Real.log φ / (48 * ℓ)) := by
  have h := diagonalDecay_of_cubeGap F Q hℓ (rungFactor_pos n) (rungFactor_lt_one hn) hg
  have e : -Real.log (rungFactor n ^ (1 / 24 : ℝ)) / (2 * (ℓ : ℝ)) = n * Real.log φ / (48 * ℓ) := by
    rw [rungFactor_rpow, rungFactor, Real.log_exp]
    ring
  rwa [e] at h

end door

/-! ## The terminal -/

/-- **The cube-invariant sector of the selected phase on a golden rung (open).** For every family with the data of
the construction, one step of the selected phase's transfer contracts the cube-invariant vectors off the vacuum by
`φ⁻ⁿ`, for some `n > 0`. It is `CubeGap.SelectedCubeGap` in the ladder's unit (`goldenSelectedCubeGap_iff`). -/
def GoldenSelectedCubeGap : Prop :=
  ∀ (g : GaugeGroup), g.IsSimple → ∀ (C : YM.Family g.core) (o : YM.Extraction.Order) (S : YM.Table C.book)
    (F : YM.Spec.Final C o S), ∃ (ℓ : ℝ≥0) (n : ℝ), 0 < ℓ ∧ 0 < n ∧
      CubeGap F.α.leaps (F.phase.phase.states F.α.atPoint).spin ℓ (rungFactor n)

/-- **The golden form is `SelectedCubeGap`**: every `κ ∈ (0, 1)` is `φ⁻ⁿ` for `n = −log κ/log φ`. The exponent is a
unit, not a constraint. -/
theorem goldenSelectedCubeGap_iff : GoldenSelectedCubeGap ↔ SelectedCubeGap := by
  constructor
  · intro h g hg C o S F
    obtain ⟨ℓ, n, hℓ, hn, hc⟩ := h g hg C o S F
    exact ⟨ℓ, rungFactor n, hℓ, rungFactor_pos n, rungFactor_lt_one hn, hc⟩
  · intro h g hg C o S F
    obtain ⟨ℓ, κ, hℓ, hκ0, hκ1, hc⟩ := h g hg C o S F
    refine ⟨ℓ, -Real.log κ / Real.log φ, hℓ, div_pos (neg_pos.mpr (Real.log_neg hκ0 hκ1)) log_φ_pos, ?_⟩
    have e : rungFactor (-Real.log κ / Real.log φ) = κ := by
      unfold rungFactor
      rw [div_mul_cancel₀ _ log_φ_pos.ne', neg_neg, Real.exp_log hκ0]
    rwa [e]

/-- **The door**: a golden rung on the cube-invariant sector of the selected phase gives the terminal. -/
theorem jointExistenceWithGap_of_goldenCubeGap (h : GoldenSelectedCubeGap) : JointExistenceWithGap :=
  jointExistenceWithGap_of_selectedCubeGap (goldenSelectedCubeGap_iff.mp h)

end YangMills.GoldenCubeGap
