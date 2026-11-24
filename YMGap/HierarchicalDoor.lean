import YMGap.HierarchicalMK
import YMGap.SO3Defect
import YMGap.CycleDoor

/-!
# The hierarchical model wired to the terminal at `SO(3) × ℤ/2` (2026-11-23)

Tom, 2026-11-23: "and not wired up as we go". `HierarchicalMK` proves the model's `SOTimeMixing` from the descent count.
This file joins it to the route: their `SO(3) ⊕ 1₄` time defect bounded by the model's, the model's descent, and the
mixing length give `SO3Defect.SOTimeMixing`. With `CycleDoor`'s proved `ℤ/2` input that is the terminal at
`SO(3) × ℤ/2`.

## What is here

* `scale c d b = 2^{⌈cb + d⌉}`, the model's scale. `mixScale c d q_b b = scale c d b / min(−log q_b, 1)`.
* **`ModelBound F w c d C₁`** (open). At every coupling `β`, on every torus of side `n ≥ scale(2β)`, their
  `SO(3) ⊕ 1₄` time defect is at most `C₁` times the model's defect at level `⌈2cβ + d⌉` and coarse side
  `⌊n/scale(2β)⌋`. It is the comparison of their lattice with the model: `CompressionDoor.CompressionAt` in the model's
  form.
* **`soTimeMixing_of_model`**: `DescentCount`, `SBounded` and `ModelBound` give `SOTimeMixing (mixScale c d q_b) K`,
  with `K = C₁ (2S/q_b) e^{−log q_b}`.
* **`jointExistenceWithGapAt₂_of_model`**: with `MixingLengthAt gauge₂ (mixScale c d q_b)`, the terminal at
  `SO(3) × ℤ/2` (`SO3Defect.soTimeDefectAt_of_mixing`, `CycleDoor.jointExistenceWithGapAt₂_of_SO`).

## The open inputs, named

* `DescentCount`, `SBounded`: stage two, the explicit bond moving `w ↦ w⁴` (`HierarchicalMK`).
* `ModelBound`: their lattice against the model, the renormalisation group (`CompressionDoor`, `BondMoving`).
* `MixingLengthAt gauge₂ (mixScale …)`: `MixingExponent`'s verdict holds. An exponential scale works along the families
  only below the asymptotic-freedom exponent. The laboratory's `c ≈ 4.56` puts `mixScale` 3% above it
  (`scratch_so3`), so this input is marginal as the model stands.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.HierarchicalDoor

open Filter
open YM YM.Lattice YM.Wilson
open YangMills.TwoComponent YangMills.MixingExponent YangMills.StiffnessDoor
open YangMills.HierarchicalMK YangMills.TorusTwoD

/-- The model's scale at coupling `b`: `2^{⌈cb + d⌉}`. -/
def scale (c d b : ℝ) : ℝ := (2 : ℝ) ^ (Flow.steps c d b)

lemma scale_pos (c d b : ℝ) : 0 < scale c d b := by
  unfold scale
  positivity

/-- The mixing scale: the model's scale over `min(−log q_b, 1)`. -/
def mixScale (c d qb : ℝ) (b : ℝ) : ℝ := scale c d b / min (-Real.log qb) 1

/-- **Their `SO(3) ⊕ 1₄` time defect is bounded by the model's** (open). -/
def ModelBound (F : Flow) (w : ℝ → Weights) (c d C₁ : ℝ) : Prop :=
  ∀ β : ℝ, 0 ≤ β → ∀ n : Side, scale c d (2 * β) ≤ ((n : ℕ) : ℝ) →
    SliceDoubling.defect (G := SO) (n := n) YM.timeAxis β n.val ≤
      C₁ * F.hierP (w (2 * β)) (Flow.steps c d (2 * β)) ⌊((n : ℕ) : ℝ) / scale c d (2 * β)⌋₊

/-- **The model gives `SOTimeMixing`.** -/
theorem soTimeMixing_of_model {F : Flow} {w : ℝ → Weights} {qb c d S C₁ : ℝ}
    (hD : F.DescentCount w qb c d) (hS : F.SBounded w S c d) (hB : ModelBound F w c d C₁)
    (hqb0 : 0 < qb) (hqb1 : qb < 1) (hS0 : 0 ≤ S) (hC₁ : 0 ≤ C₁) :
    SO3Defect.SOTimeMixing (mixScale c d qb) (C₁ * (2 * S / qb) * Real.exp (-Real.log qb)) := by
  intro β hβ n hn
  have hΔ : 0 < -Real.log qb := neg_pos.mpr (Real.log_neg hqb0 hqb1)
  have hμ0 : 0 < min (-Real.log qb) 1 := lt_min hΔ one_pos
  have hμ1 : min (-Real.log qb) 1 ≤ 1 := min_le_right _ _
  have hμΔ : min (-Real.log qb) 1 ≤ -Real.log qb := min_le_left _ _
  have hX : 0 < scale c d (2 * β) := scale_pos _ _ _
  have hXle : scale c d (2 * β) ≤ mixScale c d qb (2 * β) := by
    unfold mixScale
    rw [le_div_iff₀ hμ0]
    nlinarith
  have hn0 : (0 : ℝ) ≤ ((n : ℕ) : ℝ) := Nat.cast_nonneg _
  have hnX : scale c d (2 * β) ≤ ((n : ℕ) : ℝ) := le_trans hXle hn
  have hL1 : 1 ≤ ⌊((n : ℕ) : ℝ) / scale c d (2 * β)⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ hX]
    linarith
  have h1 := hB β hβ n hnX
  have h2 := F.hier_mixing_exp hD hS hqb0 hqb1.le hS0 (by linarith : (0 : ℝ) ≤ 2 * β) hL1
  have hLge : ((n : ℕ) : ℝ) / scale c d (2 * β) - 1 ≤ (⌊((n : ℕ) : ℝ) / scale c d (2 * β)⌋₊ : ℝ) :=
    (Nat.sub_one_lt_floor _).le
  have hq : ((n : ℕ) : ℝ) / mixScale c d qb (2 * β)
      = min (-Real.log qb) 1 * (((n : ℕ) : ℝ) / scale c d (2 * β)) := by
    unfold mixScale
    field_simp
  have h3 : Real.exp (-(-Real.log qb * (⌊((n : ℕ) : ℝ) / scale c d (2 * β)⌋₊ : ℝ)))
      ≤ Real.exp (-Real.log qb) * Real.exp (-(((n : ℕ) : ℝ) / mixScale c d qb (2 * β))) := by
    rw [← Real.exp_add, hq]
    apply Real.exp_le_exp.mpr
    have hr : 0 ≤ ((n : ℕ) : ℝ) / scale c d (2 * β) := div_nonneg hn0 hX.le
    nlinarith
  have hK : 0 ≤ C₁ * (2 * S / qb) := by positivity
  calc SliceDoubling.defect (G := SO) (n := n) YM.timeAxis β n.val
      ≤ C₁ * F.hierP (w (2 * β)) (Flow.steps c d (2 * β)) ⌊((n : ℕ) : ℝ) / scale c d (2 * β)⌋₊ := h1
    _ ≤ C₁ * (2 * S / qb * Real.exp (-(-Real.log qb * (⌊((n : ℕ) : ℝ) / scale c d (2 * β)⌋₊ : ℝ)))) := by
        gcongr
    _ ≤ C₁ * (2 * S / qb * (Real.exp (-Real.log qb) * Real.exp (-(((n : ℕ) : ℝ) / mixScale c d qb (2 * β))))) := by
        gcongr
    _ = C₁ * (2 * S / qb) * Real.exp (-Real.log qb) * Real.exp (-(((n : ℕ) : ℝ) / mixScale c d qb (2 * β))) := by
        ring

/-- **The terminal at `SO(3) × ℤ/2` from the hierarchical model**: the descent, their defect bounded by the model's,
and the mixing length; the `ℤ/2` sectors are `CycleDoor`'s, proved. -/
theorem jointExistenceWithGapAt₂_of_model {F : Flow} {w : ℝ → Weights} {qb c d S C₁ : ℝ}
    (hD : F.DescentCount w qb c d) (hS : F.SBounded w S c d) (hB : ModelBound F w c d C₁)
    (hqb0 : 0 < qb) (hqb1 : qb < 1) (hS0 : 0 ≤ S) (hC₁ : 0 ≤ C₁)
    (hL : MixingLengthAt gauge₂ (mixScale c d qb)) :
    ConnectedStart.JointExistenceWithGapAt gauge₂ :=
  CycleDoor.jointExistenceWithGapAt₂_of_SO fun C hm _ o S' Fin =>
    SO3Defect.soTimeDefectAt_of_mixing (soTimeMixing_of_model hD hS hB hqb0 hqb1 hS0 hC₁) hL C hm o S' Fin

end YangMills.HierarchicalDoor
