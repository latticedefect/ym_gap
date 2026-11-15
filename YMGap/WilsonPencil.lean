import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# The Wilson pencil's metric, at any `q` (2026-11-15)

The thesis's D4 Wilson time kernel is the Hecke pencil at 2
(`thesis_final/10_sm_lagrangian/review_checks_2026-10-04/D4_TEMPORAL_TRANSFER_AND_IHARA.md`; in Lean,
`openai-math/lean/OAI/Bridge/WilsonPencil.lean`): the pencil `p_λ(z) = 1 − λz + 2z²` has the companion transfer
`T_λ = [[λ, −2], [1, 0]]`, which preserves the metric `M_λ = [[1, −λ/2], [−λ/2, 2]]` up to the Hecke norm,
`T_λᵀ M_λ T_λ = 2 M_λ`, and `det M_λ = (8 − λ²)/4`. The metric is positive semidefinite exactly in the Ramanujan
range `λ² ≤ 4·2`; at the photon, `λ = 3`, it is indefinite.

This file states the same for the pencil `1 − λz + qz²` at any `q` (Mathlib only), and reads it for a transfer
step with a fixed vacuum:

* `transfer_metric`: `T_{λ,q}ᵀ M_{λ,q} T_{λ,q} = q M_{λ,q}`. `det_metric`: `det M_{λ,q} = (4q − λ²)/4`.
* `det_metric_nonneg_iff`: the metric is positive semidefinite exactly when `λ² ≤ 4q`.
* **`vacuum_metric`**: at the vacuum's eigenvalue `λ = q + 1` the determinant is `−(q − 1)²/4`, negative for
  `q ≠ 1` (`vacuum_metric_neg`). This is the number in the thesis's `pen_photon`,
  `pen ℓ 𝟙 𝟙 = −(ℓ − 1)² ⟪𝟙, 𝟙⟫`, and `photon_metric_indefinite` at `q = 2`.
* **`metric_nonneg_iff_contract`**: for the normalised step, whose eigenvalue on the vacuum is `1`, an eigenvalue
  `μ` has a positive semidefinite metric (with `λ = (q + 1) μ`) exactly when `|μ| ≤ 2√q/(q + 1)`. So the one-scale
  inequality `ContractsAt V ℓ w` with `w = 2√q/(q + 1)` says: every direction off the vacuum has a positive
  metric, and the vacuum is the one indefinite direction. (`2√q/(q + 1) = 1/cosh(½ log q)` is the contraction
  factor of the tree in `YMGap/LadderGap.lean`.)
* `second_difference_eq`: the gap form of `YMGap/SecondDifference.lean`, `κ − (1 + κ)T + T²`, is `κ` times the
  vacuum's pencil `(1 − T)(1 − qT)` at `q = 1/κ`: a gap is the absence of spectrum between the two roots `1/q` and
  `1` of the vacuum's own pencil.

These are identities for one eigenvalue. They do not prove the one-scale inequality.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.WilsonPencil

open Matrix

/-- The companion transfer of the pencil `1 − λz + qz²`. -/
def T (l q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![l, -q; 1, 0]

/-- Its invariant metric. -/
def M (l q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, -l / 2; -l / 2, q]

/-- **`Tᵀ M T = q M`.** -/
theorem transfer_metric (l q : ℝ) : (T l q).transpose * M l q * T l q = q • M l q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [T, M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;> ring

theorem det_metric (l q : ℝ) : (M l q).det = (4 * q - l ^ 2) / 4 := by
  simp [M, Matrix.det_fin_two]
  ring

/-- **The metric is positive semidefinite exactly in the Ramanujan range.** -/
theorem det_metric_nonneg_iff (l q : ℝ) : 0 ≤ (M l q).det ↔ l ^ 2 ≤ 4 * q := by
  rw [det_metric]
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- **The vacuum is the indefinite direction**: at `λ = q + 1` the determinant is `−(q − 1)²/4`. -/
theorem vacuum_metric (q : ℝ) : (M (q + 1) q).det = -(q - 1) ^ 2 / 4 := by
  rw [det_metric]
  ring

theorem vacuum_metric_neg {q : ℝ} (hq : q ≠ 1) : (M (q + 1) q).det < 0 := by
  rw [vacuum_metric]
  have h : 0 < (q - 1) ^ 2 := by positivity
  linarith

/-- **Positive metric is contraction by `2√q/(q + 1)`**, for an eigenvalue `μ` of the step normalised to fix the
vacuum. -/
theorem metric_nonneg_iff_contract {q : ℝ} (hq : 0 < q) (μ : ℝ) :
    0 ≤ (M ((q + 1) * μ) q).det ↔ |μ| ≤ 2 * Real.sqrt q / (q + 1) := by
  have hq1 : 0 < q + 1 := by linarith
  have hs : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
  have hc : 0 ≤ 2 * Real.sqrt q / (q + 1) := by positivity
  have hsq : (2 * Real.sqrt q / (q + 1)) ^ 2 = 4 * q / (q + 1) ^ 2 := by
    rw [div_pow, mul_pow, hs]
    norm_num
  rw [det_metric_nonneg_iff]
  constructor
  · intro h
    have h2 : μ ^ 2 ≤ (2 * Real.sqrt q / (q + 1)) ^ 2 := by
      rw [hsq, le_div_iff₀ (by positivity)]
      nlinarith
    exact abs_le.mpr (abs_le_of_sq_le_sq' h2 hc)
  · intro h
    have h2 : μ ^ 2 ≤ (2 * Real.sqrt q / (q + 1)) ^ 2 := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
    rw [hsq, le_div_iff₀ (by positivity)] at h2
    nlinarith

/-- **The gap form is the vacuum's pencil.** `κ − (1 + κ)t + t² = κ (1 − t)(1 − t/κ)`. -/
theorem second_difference_eq {κ : ℝ} (hκ : κ ≠ 0) (t : ℝ) :
    κ - (1 + κ) * t + t ^ 2 = κ * ((1 - t) * (1 - κ⁻¹ * t)) := by
  field_simp
  ring

end YangMills.WilsonPencil

end
