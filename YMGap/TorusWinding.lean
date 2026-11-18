import YMGap.TorusExtension
import YMGap.BoxWinding

/-!
# The clock on their lattice for any factor `b` (2026-11-18)

Tom, 2026-11-18: "Yes, write it" (the box recursion for an odd factor). `BoxWinding.lean` has the recursion and its
input for a kernel; `TorusExtension.lean` has the extension `torusL` of their partition functions to the tori with
any four periods. This module joins them.

## What is here

* `gL_wind_nonneg`, `gL_wind_pow`: on every cross-section and along every axis, the defect of winding the period by
  `b` is nonnegative and, per copy, gains the power `b` from `1/4` down.
* **`torus_windPositivity`**: `BoxWinding.WindPositivity b (torusL G β)` for `β ≥ 0` and `b ≥ 2`.
* `torusL_cube`: on a cube the extension is the logarithm of their `YM.Wilson.partition`. `nd_cube`: the box defect
  per copy at a cube is `log Z(n) − log Z(b n)/b⁴`.
  `WilsonWindStart G β b n n'`: `log Z(n) − log Z(n')/b⁴ ≤ θ(b)/16`, `θ(b) = 1/(2985984 b⁶)`
  (`BoxWinding.theta 4 b`), for their partition functions of the tori of sides `n` and `n' = b n` at the coupling
  `β`. `windStart_iff`: it is the start of the recursion at the cube.
* **`wilson_wind_clock`**: from the start at the side `n₀`, at the side `n = bᵏ n₀` the defect per copy of winding
  their time period by `b`, at the torus's own period, is at most `θ(b) (1/16)^{bᵏ}`.
* **`wilson_wind_ratio`**: and every eigenvalue of the time transfer spectrum over the cube of side `bᵏ n₀`, other
  than the top one, is at most `exp(−log 16 / n₀)` times it: the same rate as for doubling
  (`TorusExtension.wilson_ratio`), now for every factor, odd ones included.

## What it does not give

The start is not proved at any coupling of their family. One factor is not their schedule: their blocks change
with the level. The change of factor and the recursion along changing blocks are in `FactorChange.lean` and
`TorusFactor.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TorusWinding

open Function Set Filter MeasureTheory
open YM YM.Lattice YM.Wilson YM.Slice YM.TimeKernel YM.Analysis
open YangMills.SliceGaussLaw YangMills.TorusLeaf YangMills.TorusLattice YangMills.TorusExtension
open YangMills.BoxWinding YangMills.SpaceTick YangMills.CubicRoute YangMills.TimeDefectRoute

variable (G : Gauge) (β : ℝ)

/-! ### The line of a cross-section, wound by `b` -/

open scoped Matrix.Norms.Frobenius in
theorem gL_wind_nonneg (a : Axis) (y : Flat a → Side) (hβ : 0 ≤ β) {b : ℕ} (hb : 1 ≤ b) (N : ℕ) :
    0 ≤ b * gL G a y β N - gL G a y β (b * N) := by
  letI : @BorelSpace (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := borelGLeaf _
  letI : @SecondCountableTopology (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace := secondGLeaf _
  letI : @CompactSpace (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (GLeaf G a y))
  exact lineL_wind_nonneg (μ := gtrans G a y) _ (gstep_positive a hβ) (gheat_possible a β)
    (fun M hM => gZ_pos a β hβ hM) hb N

open scoped Matrix.Norms.Frobenius in
theorem gL_wind_pow (a : Axis) (y : Flat a → Side) (hβ : 0 ≤ β) {b : ℕ} (hb : 2 ≤ b) (N : ℕ)
    (hD : (b * gL G a y β N - gL G a y β (b * N)) / b ≤ 1 / 4) :
    (b * gL G a y β (b * N) - gL G a y β (b * (b * N))) / b
      ≤ (4 * ((b * gL G a y β N - gL G a y β (b * N)) / b)) ^ b := by
  letI : @BorelSpace (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := borelGLeaf _
  letI : @SecondCountableTopology (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace := secondGLeaf _
  letI : @CompactSpace (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (GLeaf G a y))
  exact lineL_wind_pow (μ := gtrans G a y) _ (gstep_positive a hβ) (gheat_possible a β)
    (fun M hM => gZ_pos a β hβ hM) hb N hD

/-! ### The positivity of the extension for the factor `b` -/

lemma not_pos_update_mul {x : Fin 4 → ℕ} (h : ¬ ∀ j, 0 < x j) (b : ℕ) (i : Fin 4) :
    ¬ ∀ j, 0 < Function.update x i (b * x i) j := by
  intro hall
  apply h
  intro j
  by_cases hj : j = i
  · subst hj
    have h1 := hall j
    rw [Function.update_self] at h1
    have h0 : x j ≠ 0 := by
      intro e
      rw [e] at h1
      simp at h1
    exact Nat.pos_of_ne_zero h0
  · have h1 := hall j
    rwa [Function.update_of_ne hj] at h1

/-- **The positivity of the extension for every factor `b ≥ 2`**, in every direction, for `β ≥ 0`. -/
theorem torus_windPositivity (hβ : 0 ≤ β) {b : ℕ} (hb : 2 ≤ b) : WindPositivity b (torusL G β) where
  nonneg i x := by
    by_cases hx : ∀ j, 0 < x j
    · have h1 := torusL_line G β hx i (axisOf i) rfl (x i)
      rw [Function.update_eq_self] at h1
      unfold W
      rw [h1, torusL_line G β hx i (axisOf i) rfl (b * x i)]
      exact gL_wind_nonneg G β (axisOf i) _ hβ (by omega) (x i)
    · unfold W
      rw [torusL_of_not_pos G β hx, torusL_of_not_pos G β (not_pos_update_mul hx b i)]
      simp
  pow i x hD := by
    have hb0 : b ≠ 0 := by omega
    by_cases hx : ∀ j, 0 < x j
    · have h1 := torusL_line G β hx i (axisOf i) rfl (x i)
      rw [Function.update_eq_self] at h1
      have h2 := torusL_line G β hx i (axisOf i) rfl (b * x i)
      have h4 := torusL_line G β hx i (axisOf i) rfl (b * (b * x i))
      unfold u W at hD ⊢
      rw [h1, h2] at hD
      rw [Function.update_self, Function.update_idem, h2, h4, h1]
      exact gL_wind_pow G β (axisOf i) _ hβ hb (x i) hD
    · have hx' := not_pos_update_mul hx b i
      have hx'' := not_pos_update_mul hx' b i
      unfold u W
      rw [torusL_of_not_pos G β hx, torusL_of_not_pos G β hx', torusL_of_not_pos G β hx'']
      simp [hb0]

/-! ### On their lattice -/

/-- On a cube the extension is the logarithm of their partition function. -/
theorem torusL_cube (m : Side) : torusL G β (fun _ => (m : ℕ)) = Real.log (YM.Wilson.partition G m β) := by
  have h := torus_agrees G β m (m : ℕ) m.pos
  rw [box_self, periodZ_side, Complex.ofReal_re] at h
  exact h

/-- **The start for the factor `b`**: `log Z(n) − log Z(n')/b⁴ ≤ θ(b)/16`, `θ(b) = 1/(2985984 b⁶)`, for their
partition functions of the tori of sides `n` and `n'` (with `n' = b n`) at the coupling `β`. The left side is the
box defect per copy. -/
def WilsonWindStart (G : Gauge) (β : ℝ) (b : ℕ) (n n' : Side) : Prop :=
  Real.log (YM.Wilson.partition G n β) - Real.log (YM.Wilson.partition G n' β) / (b : ℝ) ^ 4
    ≤ theta 4 b / 16

/-- The box defect per copy of the extension at a cube, in their partition functions. -/
theorem nd_cube {b : ℕ} (hb : 0 < b) {n n' : Side} (hn' : (n' : ℕ) = b * n) :
    nd b (torusL G β) (fun _ => (n : ℕ))
      = Real.log (YM.Wilson.partition G n β) - Real.log (YM.Wilson.partition G n' β) / (b : ℝ) ^ 4 := by
  have e : (fun _ : Fin 4 => b * (n : ℕ)) = fun _ => (n' : ℕ) := by funext j; rw [hn']
  rw [nd_eq hb, e, torusL_cube, torusL_cube, Fintype.card_fin]

/-- The start is the start of the recursion at the cube. -/
theorem windStart_iff {b : ℕ} (hb : 0 < b) {n n' : Side} (hn' : (n' : ℕ) = b * n) :
    nd b (torusL G β) (fun _ => (n : ℕ)) ≤ theta (Fintype.card (Fin 4)) b * (1 / 16) ↔
      WilsonWindStart G β b n n' := by
  unfold WilsonWindStart
  rw [nd_cube G β hb hn', Fintype.card_fin, mul_one_div]

/-- **The clock on their lattice for the factor `b`.** From the start at the side `n₀`: at the side
`n = bᵏ n₀` the defect per copy of winding the time period by `b`, at the torus's own period, is at most
`θ(b) (1/16)^{bᵏ}`. -/
theorem wilson_wind_clock (hβ : 0 ≤ β) {b : ℕ} (hb : 2 ≤ b) {n₀ n₁ : Side} (h1 : (n₁ : ℕ) = b * n₀)
    (h0 : WilsonWindStart G β b n₀ n₁) (k : ℕ) {n : Side} (hn : (n : ℕ) = b ^ k * n₀) :
    ((b : ℝ) * Real.log (periodZ (G := G) (n := n) YM.timeAxis β (n : ℕ)).re
        - Real.log (periodZ (G := G) (n := n) YM.timeAxis β (b * (n : ℕ))).re) / b
      ≤ theta 4 b * (1 / 16 : ℝ) ^ (b ^ k) := by
  have hb0 : 0 < b := by omega
  have hP := torus_windPositivity G β hβ hb
  have hstart := (windStart_iff G β hb0 h1).mpr h0
  have hit := nd_wind_iterate hb hP (fun _ => (n₀ : ℕ)) (by norm_num : (0 : ℝ) ≤ 1 / 16)
    (by norm_num : (1 / 16 : ℝ) ≤ 1) hstart k
  rw [Fintype.card_fin] at hit
  have e : (fun _ : Fin 4 => b ^ k * (n₀ : ℕ)) = fun _ => (n : ℕ) := by funext j; rw [hn]
  rw [e] at hit
  have hW := u_le_nd hb0 hP (0 : Fin 4) (fun _ => (n : ℕ))
  have hbn : 0 < b * (n : ℕ) := Nat.mul_pos (by omega) n.pos
  have hw : u b (torusL G β) 0 (fun _ => (n : ℕ))
      = ((b : ℝ) * Real.log (periodZ (G := G) (n := n) YM.timeAxis β (n : ℕ)).re
        - Real.log (periodZ (G := G) (n := n) YM.timeAxis β (b * (n : ℕ))).re) / b := by
    unfold u W
    have e1 := torus_agrees G β n (n : ℕ) n.pos
    rw [box_self] at e1
    have e2 := torus_agrees G β n (b * (n : ℕ)) hbn
    unfold CubicRoute.box at e2
    rw [e1, e2]
  rw [hw] at hW
  linarith

open scoped Matrix.Norms.Frobenius in
/-- **The gap in every volume `bᵏ n₀` from one inequality between two partition functions, for every factor.**
Under the start for the factor `b ≥ 2` at the side `n₀`, every eigenvalue of the time transfer spectrum over the
cube of side `bᵏ n₀`, other than the top one, is at most `exp(−log 16 / n₀)` times it. -/
theorem wilson_wind_ratio (hβ : 0 ≤ β) {b : ℕ} (hb : 2 ≤ b) {n₀ n₁ : Side} (h1 : (n₁ : ℕ) = b * n₀)
    (h0 : WilsonWindStart G β b n₀ n₁) (k : ℕ) {n : Side} (hn : (n : ℕ) = b ^ k * n₀) :
    SliceRatio G β n (Real.exp (-(Real.log 16 / (n₀ : ℕ)))) := by
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hclock := wilson_wind_clock G β hβ hb h1 h0 k hn
  set ε : ℝ := (1 / 16 : ℝ) ^ (b ^ k) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by positivity)
  have hθ := theta_le 4 hb
  -- the doubling defect from the winding defect
  have hd : SliceDoubling.defect (G := G) (n := n) YM.timeAxis β (n : ℕ)
      ≤ 2 * (Real.exp (((b : ℝ) * Real.log (periodZ (G := G) (n := n) YM.timeAxis β (n : ℕ)).re
        - Real.log (periodZ (G := G) (n := n) YM.timeAxis β (b * (n : ℕ))).re) / ((b : ℝ) - 1)) - 1) := by
    letI : @BorelSpace (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := instBorelSpaceLeaf _
    letI : @SecondCountableTopology (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace := instSecondCountableTopologyLeaf _
    letI : @CompactSpace (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (Leaf G YM.timeAxis n))
    exact dfc_le_wind (μ := trans n G YM.timeAxis) _ (step_positive YM.timeAxis hβ) (heat_cont YM.timeAxis β)
      (fun M hM => SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ hM) hb n.pos
  set ω : ℝ := (b : ℝ) * Real.log (periodZ (G := G) (n := n) YM.timeAxis β (n : ℕ)).re
    - Real.log (periodZ (G := G) (n := n) YM.timeAxis β (b * (n : ℕ))).re with hωdef
  have hω0 : 0 ≤ ω := by
    letI : @BorelSpace (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := instBorelSpaceLeaf _
    letI : @SecondCountableTopology (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace := instSecondCountableTopologyLeaf _
    letI : @CompactSpace (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (Leaf G YM.timeAxis n))
    exact wind_nonneg (μ := trans n G YM.timeAxis) _ (step_positive YM.timeAxis hβ) (heat_cont YM.timeAxis β)
      (fun M hM => SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ hM) (by omega : 1 ≤ b) n.pos
  -- per copy the winding defect is at most `ε / 64`
  have hωb : ω / (b : ℝ) ≤ ε / 64 := by
    have : theta 4 b * ε ≤ 1 / 64 * ε := mul_le_mul_of_nonneg_right hθ hε0.le
    linarith
  -- `t = ω/(b − 1) ≤ 2 ω/b`, and `e^t − 1 ≤ 2t`
  set t : ℝ := ω / ((b : ℝ) - 1) with ht
  have ht0 : 0 ≤ t := div_nonneg hω0 (by linarith)
  have htω : t ≤ 2 * (ω / (b : ℝ)) := by
    rw [ht, div_le_iff₀ (by linarith), ← mul_div_assoc, mul_div_assoc, mul_assoc]
    have h5 : ω / (b : ℝ) * ((b : ℝ) - 1) = ω - ω / (b : ℝ) := by field_simp
    have h6 : 0 ≤ ω / (b : ℝ) := div_nonneg hω0 (by linarith)
    have h7 : ω / (b : ℝ) ≤ ω / 2 := div_le_div_of_nonneg_left hω0 (by norm_num) hbR
    nlinarith
  have ht12 : t ≤ 1 / 2 := by linarith
  have hexp : Real.exp t - 1 ≤ 2 * t := by
    have h5 := YangMills.TraceConcentration.exp_sub_one_le t
    have h6 : Real.exp t ≤ 2 :=
      (Real.exp_le_exp.mpr ht12).trans YangMills.TraceConcentration.exp_half_le_two
    have h7 : t * Real.exp t ≤ t * 2 := mul_le_mul_of_nonneg_left h6 ht0
    linarith
  have h4 : 4 * SliceDoubling.defect (G := G) (n := n) YM.timeAxis β (n : ℕ) ≤ ε := by
    linarith
  have hr := sliceRatio_of_defect hβ n.pos hε0 hε1 h4
  have hn₀' : ((n₀ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n₀.pos.ne'
  have hbk : ((b : ℝ) ^ k) ≠ 0 := by positivity
  have e : Real.log ε / ((n : ℕ) : ℝ) = -(Real.log 16 / (n₀ : ℕ)) := by
    rw [hε, hn, Real.log_pow, one_div, Real.log_inv]
    push_cast
    field_simp
  rwa [e] at hr

end YangMills.TorusWinding
