import YMGap.GoldenArithmetic
import YMGap.PrimeTrees
import YMGap.TimeClustering
import YMGap.ChannelOperator

/-!
# The tree kernel and the plaquette action (2026-11-15)

Tom: "this should connect to plaquette action". Two connections are proved here.

## 1. The tree kernel is the propagator of the Ihara (Kazakov–Migdal) operator

On a `(q+1)`-regular graph the operator of the Bass determinant, and of the Kazakov–Migdal lattice gauge model at
its tuning, is `1 − u A + q u²` (rh-lean, `intake/raw/plans_2026-11-11/ihara_km/IharaKM.lean`:
`extended_ihara_regular`, `kmMass_sub`, `gKM_det_eq_ihara`; Matsuura–Ohta, arXiv:2204.06424). It is `u · (β − A)` with
`β = u⁻¹ + q u`, so the tree kernel of `GoldenTree.lean` inverts it up to the factor `u` (`ihara_form`). With gauge
links on the edges the determinant of that operator is the generating function of the Wilson loops along reduced
cycles, weight `u` per step; on a lattice of squares the shortest reduced cycle is the plaquette, weight `u⁴`. That
expansion is the cited paper's (2.10); it is not proved here or in rh-lean.

## 2. The Wilson plaquette action is dominated by the tree kernel

For the Wilson plaquette action of the submission (`wilsonLaw`), `TimeClustering.lean` proves that connected
correlations at time distance `m` are at most a constant times `uᵐ` with `u = 63 (e^{4|β|} − 1)`. That number is the
plaquette activity `e^{4|β|} − 1` times the branching of the plaquette adjacency (`21` plaquettes meet a plaquette;
`63 = 3 · 21`, with `3 ≥ e`): the recursion of `ClusterBound.lean` is the recursion of a tree. So the connected
correlator is bounded by the tree kernel along a ray with that weight per step (`time_clustering_tree`).

At the coupling where this weight is the golden weight `φ⁻²` (`goldenCoupling`), and at every smaller `|β|`, the
plaquette action clusters at the golden rate (`time_clustering_golden`), and the transfer operator of its
infinite-volume limit has norm at most `φ⁻²` in every channel (`golden_plaquette_gap`): the gap per lattice step is
at least `2 log φ`, twice the regulator of `ℚ(√5)` (`golden_plaquette_gap_regulator`).

## What this is and is not

* It is a statement about the submission's own lattice measure with the plaquette action, at strong coupling.
* The constant `63` uses the true plaquette counts of four dimensions, 6 and 21 (`PlaquetteCount.lean`), and the
  factor `3 ≥ e`. It is still an upper bound from a one-plaquette-at-a-time recursion, so
  `goldenCoupling ≈ 1.5 · 10⁻³` is below the coupling at which the true weight per step of the plaquette action
  equals `φ⁻²`. The theorems are upper bounds on the weight, not an identification of it.
* The continuum sequence of the submission has `β → ∞`. Nothing here applies along it.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory Filter GoldenTree
open scoped Topology InnerProductSpace ComplexConjugate

/-! ## The Ihara form of the tree kernel -/

/-- **The tree kernel inverts the Ihara (Kazakov–Migdal) operator `1 − u A + q u²`, up to the factor `u`.** -/
theorem GoldenTree.ihara_form {q : ℕ} {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (x y : Vertex q) :
    kernel (u / (1 - u ^ 2)) u x y - u * adj (fun z => kernel (u / (1 - u ^ 2)) u z y) x
        + q * u ^ 2 * kernel (u / (1 - u ^ 2)) u x y
      = if x = y then u else 0 := by
  have h := greens_function (q := q) hu0 hu1 x y
  have hu : u ≠ 0 := hu0.ne'
  have h2 : kernel (u / (1 - u ^ 2)) u x y - u * adj (fun z => kernel (u / (1 - u ^ 2)) u z y) x
        + q * u ^ 2 * kernel (u / (1 - u ^ 2)) u x y
      = u * ((u⁻¹ + q * u) * kernel (u / (1 - u ^ 2)) u x y
          - adj (fun z => kernel (u / (1 - u ^ 2)) u z y) x) := by
    field_simp
    ring
  rw [h2, h]
  split_ifs <;> simp

/-! ## The weight per step of the plaquette action -/

/-- The weight per step of the Wilson plaquette action in the clustering bound of `TimeClustering.lean`:
`63 (e^{4|β|} − 1)`, the plaquette activity times three times the number of plaquettes meeting a plaquette. -/
def plaquetteWeight (β : ℝ) : ℝ := 63 * (Real.exp (4 * |β|) - 1)

lemma plaquetteWeight_nonneg (β : ℝ) : 0 ≤ plaquetteWeight β := by
  have h : 1 ≤ Real.exp (4 * |β|) := Real.one_le_exp (by positivity)
  unfold plaquetteWeight
  linarith

lemma plaquetteWeight_mono {β β' : ℝ} (h : |β| ≤ |β'|) : plaquetteWeight β ≤ plaquetteWeight β' := by
  have h1 : Real.exp (4 * |β|) ≤ Real.exp (4 * |β'|) := Real.exp_le_exp.mpr (by linarith)
  unfold plaquetteWeight
  linarith

variable {g : GaugeGroup} {l : ℕ+}

/-- **The plaquette action is dominated by the tree kernel.** Under `wilsonLaw`, the connected correlation of an
observable at time distance at least `m` with an observable at time zero is at most a constant times the tree
kernel between the root and the vertex `m` steps along a ray, with weight per step `plaquetteWeight β`. -/
theorem time_clustering_tree (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ) {q : ℕ} (c : Fin q)
    (X : Finset (Site l × Axis)) (m : ℕ) (hX : ∀ e ∈ X, m ≤ timeDist e)
    (A B : Configuration g l → ℂ) (hA : Measurable A) (hB : Measurable B) (cA cB : ℝ)
    (hAb : ∀ U, ‖A U‖ ≤ cA) (hBb : ∀ U, ‖B U‖ ≤ cB)
    (hAdep : ∀ U V : Configuration g l, (∀ e ∈ X, U e = V e) → A U = A V)
    (hBdep : ∀ U V : Configuration g l, (∀ e : Site l × Axis, timeVal e.1 = 0 → U e = V e) → B U = B V) :
    ‖∫ U : Configuration g l, A U * B U ∂wilsonLaw g l β haar
        - (∫ U : Configuration g l, A U ∂wilsonLaw g l β haar)
          * ∫ U : Configuration g l, B U ∂wilsonLaw g l β haar‖
      ≤ 2 * cA * cB * (1 + 1 / 21 : ℝ) ^ (6 * X.card)
        * kernel 1 (plaquetteWeight β) (future []) (future ((shift c)^[m] [])) := by
  have h := time_clustering haar β X m hX A B hA hB cA cB hAb hBb hAdep hBdep
  rw [ray_correlator, one_mul]
  unfold plaquetteWeight
  linarith [h]

/-! ## The golden coupling -/

/-- The coupling at which the plaquette weight per step is the golden weight: `63 (e^{4β} − 1) = φ⁻²`. -/
def goldenCoupling : ℝ := Real.log (1 + goldenWeight / 63) / 4

lemma goldenCoupling_pos : 0 < goldenCoupling := by
  have h : 0 < goldenWeight / 63 := div_pos goldenWeight_pos (by norm_num)
  unfold goldenCoupling
  exact div_pos (Real.log_pos (by linarith)) (by norm_num)

lemma plaquetteWeight_goldenCoupling : plaquetteWeight goldenCoupling = goldenWeight := by
  have h : 0 < 1 + goldenWeight / 63 := by
    have := goldenWeight_pos
    positivity
  rw [plaquetteWeight, abs_of_pos goldenCoupling_pos, goldenCoupling, mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0),
    Real.exp_log h]
  ring

lemma plaquetteWeight_le_golden {β : ℝ} (hβ : |β| ≤ goldenCoupling) : plaquetteWeight β ≤ goldenWeight := by
  rw [← plaquetteWeight_goldenCoupling]
  exact plaquetteWeight_mono (by rwa [abs_of_pos goldenCoupling_pos])

/-- **At or below the golden coupling the plaquette action clusters at the golden rate.** -/
theorem time_clustering_golden (haar : Measure g.image) [IsProbabilityMeasure haar] {β : ℝ}
    (hβ : |β| ≤ goldenCoupling)
    (X : Finset (Site l × Axis)) (m : ℕ) (hX : ∀ e ∈ X, m ≤ timeDist e)
    (A B : Configuration g l → ℂ) (hA : Measurable A) (hB : Measurable B) (cA cB : ℝ)
    (hAb : ∀ U, ‖A U‖ ≤ cA) (hBb : ∀ U, ‖B U‖ ≤ cB)
    (hAdep : ∀ U V : Configuration g l, (∀ e ∈ X, U e = V e) → A U = A V)
    (hBdep : ∀ U V : Configuration g l, (∀ e : Site l × Axis, timeVal e.1 = 0 → U e = V e) → B U = B V) :
    ‖∫ U : Configuration g l, A U * B U ∂wilsonLaw g l β haar
        - (∫ U : Configuration g l, A U ∂wilsonLaw g l β haar)
          * ∫ U : Configuration g l, B U ∂wilsonLaw g l β haar‖
      ≤ 2 * cA * cB * ((Real.goldenRatio ^ 2)⁻¹) ^ m * (1 + 1 / 21 : ℝ) ^ (6 * X.card) := by
  have h := time_clustering haar β X m hX A B hA hB cA cB hAb hBb hAdep hBdep
  have hcA : 0 ≤ cA := (norm_nonneg _).trans (hAb fun _ => 1)
  have hcB : 0 ≤ cB := (norm_nonneg _).trans (hBb fun _ => 1)
  have hpow : (63 * (Real.exp (4 * |β|) - 1)) ^ m ≤ ((Real.goldenRatio ^ 2)⁻¹) ^ m :=
    pow_le_pow_left₀ (plaquetteWeight_nonneg β) (plaquetteWeight_le_golden hβ) m
  refine h.trans ?_
  have h1 : (0 : ℝ) ≤ (1 + 1 / 21 : ℝ) ^ (6 * X.card) := by positivity
  have h2 : 0 ≤ 2 * cA * cB := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow h2) h1

/-- **At or below the golden coupling the transfer operator of the infinite-volume limit of the plaquette action
has norm at most `φ⁻²`**, in the channel of every bounded observable of a box. -/
theorem golden_plaquette_gap (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsInvInvariant]
    {β : ℝ} (hβ : |β| ≤ goldenCoupling) (R₀ : ℕ) (a : (BoxLink R₀ → g.image) → ℂ) (ha : Measurable a)
    (c : ℝ) (hc : ∀ V, ‖a V‖ ≤ c) :
    ∃ (cor : ℕ → ℂ) (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (v : H) (T : H →L[ℝ] H),
      (∀ t, Tendsto (fun k : ℕ => timeCorrelator β haar
          (fun U : Configuration g (evenSide k) =>
            placed (evenSide k) R₀ 0 a U - torusMean β haar R₀ a (evenSide k)) t) atTop (𝓝 (cor t))) ∧
      IsSelfAdjoint T ∧ ‖T‖ ≤ (Real.goldenRatio ^ 2)⁻¹ ∧
      ∀ m n : ℕ, ⟪(T ^ m) v, (T ^ n) v⟫_ℝ = (cor (m + n)).re := by
  have hle : 63 * (Real.exp (4 * |β|) - 1) ≤ goldenWeight := plaquetteWeight_le_golden hβ
  have hlt : 63 * (Real.exp (4 * |β|) - 1) < 1 := lt_of_le_of_lt hle goldenWeight_lt_one
  obtain ⟨cor, H, i1, i2, i3, v, T, hconv, hT, hn, -, hm⟩ := limit_channel_operator haar β hlt R₀ a ha c hc
  exact ⟨cor, H, i1, i2, i3, v, T, hconv, hT, hn.trans hle, hm⟩

/-- The golden rate of the plaquette action in terms of `ℚ(√5)`: `−log φ⁻² = 2 · regulator`. -/
theorem golden_plaquette_gap_regulator :
    -Real.log ((Real.goldenRatio ^ 2)⁻¹) = 2 * NumberField.Units.regulator RH.GoldenResidue.K :=
  golden_gap_eq_regulator

end YangMills
