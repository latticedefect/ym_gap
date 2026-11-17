import Mathlib
import YMGap.TripleRatio

/-!
# The Poincaré inequality on the slice gives the ratio (2026-11-17)

Tom, on `YMGap/TripleRatio.lean`: "can you think a little more carefully"; "Yes, write it".

## Where this comes from

`TripleRatio` proves the Poincaré inequality of the transfer step on the slice in every finite volume
(`slice_poincare`) and, separately, the ratio of the eigenvalues of every family of finite spectra whose traces
converge to the Wilson partition functions (`sliceRatio_finite_volume`); it joins the Poincaré form to the ratio
only on the quadrature matrices, by a hypothesis on each matrix. Its first docstring said the passage from the
slice to those matrices was out of reach. It is not, and this file writes it.

## The argument

The submission's quadrature (`YM/Analysis/Quadrature.lean`) is integration against the map `Quad.map`, which sends
each point to the tag of its cell (`Quad.count`). Let `M` be the quadrature matrix of a real symmetric continuous
kernel `H`, with masses `m_i` and tags `x_i`, and let `Ω` be a positive continuous eigenfunction, `∫ H(x, y) Ω(y) =
λ Ω(x)`. For a real vector `w` put `g(x) = Σ_j H(x, x_j) √m_j w_j`. Then `g` is continuous, `M w` is the sample
`√m_i g(x_i)`, and `∫ g Ω = λ Σ_j w_j √m_j Ω(x_j)` exactly. So if `w` is orthogonal to the sample of `Ω`, the gap of
the form on the slice applies to `g`: `∬ g H g ≤ κλ ∫ g²`. The two sides are, up to quadrature errors,
`⟨w, M³ w⟩` and `κλ ⟨w, M² w⟩`; the errors are at most a constant times the modulus of continuity of `H` at the
mesh, times `‖w‖²`, because `g` has modulus and bound those of `H` times `Σ_j √m_j |w_j| ≤ ‖w‖`. On the span of
the eigenvectors of two eigenvalues there is a nonzero `w` orthogonal to the sample of `Ω`, and there the
inequality bounds the smaller eigenvalue by `κλ + η` once the mesh is fine. The largest eigenvalue is at least
`λ − o(1)` by the Rayleigh quotient at the sample of `Ω`.

## What is here

**1. Quadrature errors** (a compact metric space, a probability measure). `shrink_dist`, `eventually_fine`: the
mesh of the quadratures the Lean uses tends to zero. `sum_mass`, `quad_sum`: the masses add to one; a quadrature
sum is the integral of the function composed with `Quad.map`. **`quad_err`**, **`quad_err2`**: the error of a
quadrature sum in one and in two variables is at most the oscillation of the function under `Quad.map`.
`modulus`, `bounded`.

**2. The sample of the step.** `skernel`: the real entries of the quadrature matrix; `mv`: a real matrix on a real
vector. **`cubic_le`**: for `w` orthogonal to the sample of `Ω`,
`form (M w) ≤ κλ Σ (M w)² + (2κλB + 4B²) ε Σ w²`, with `B` a bound and `ε` the oscillation of `H` under the map.
**`top_ge`**: the largest eigenvalue is at least `λ − ε/ω`, `ω` a lower bound of `Ω`.

**3. Eigenvalues.** `re_cubic_le_of_real`: the same inequality on complex vectors. **`eigenvalue_le_of_cubic`**: for
a positive semidefinite matrix with `⟨Aw, A(Aw)⟩ ≤ R ‖Aw‖² + e ‖w‖²` on `w ⟂ v`, an eigenvalue `θ_j > R + η` other
than a largest one has `θ_j² η ≤ e`. **`eventually_ratio`**: the gap of the form on the slice with ratio `κ` gives,
for every `r > κ`, every other eigenvalue of the quadrature matrices at most `r` times the largest, eventually.

**4. Their kernel.** **`defect_le_of_sliceGap`**: then `defect N ≤ 2 e^{defect 1} r^{N−1}`. `SlicePoincare G n β κ`:
the Poincaré inequality of the triple on the slice of side `n`, with ratio `κ`.
**`sliceRatio_of_slicePoincare`**: it gives `TimeDefectRoute.SliceRatio G β n r` for `κ < r ≤ 1`.
**`slicePoincare_finite_volume`** (`TripleRatio.slice_poincare` in this form) and
**`sliceRatio_of_finite_volume_poincare`**: the finite-volume ratio derived from the finite-volume inequality.

**5. To the terminal.** `FamilySlicePoincare` (open): along the family, at every large lattice, the Poincaré
inequality on the slice with a ratio below `exp(−Δ a_N)`. `familySliceGapInput_of_slicePoincare`;
**`jointExistenceWithGap_of_slicePoincare`** (with T7), `jointExistenceWithGap_of_slicePoincare_thermal` (T7c).

## What this is and is not

The Poincaré inequality of the triple on the slice is now an input of the route, stated on the transfer step
itself with no quadrature in it, and the finite-volume ratio is a consequence of the finite-volume inequality.
It is a restatement of the gap of the step: `FamilySlicePoincare` is of the strength of
`TimeDefectRoute.FamilySliceGap` and is open. The constants proved are finite-volume ones
(`1 − e^{−2β·#links}`), and nothing here is uniform in the volume.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.TripleJoin

open YangMills.SpectralTriple YangMills.TripleRatio

/-- A real matrix on a real vector. -/
def mv {ι : Type*} [Fintype ι] (s : ι → ι → ℝ) (w : ι → ℝ) (i : ι) : ℝ := ∑ j, s i j * w j

/-! ## 1. Quadrature errors -/

section Quadrature

open MeasureTheory Filter Function Metric
open YM.Analysis YM.TimeKernel YangMills.SliceTensor
open scoped Topology

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]
  [SecondCountableTopology X] (μ : Measure X) [IsProbabilityMeasure μ]

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- A continuous function on a compact space is bounded. -/
lemma bounded {α : Type*} [TopologicalSpace α] [CompactSpace α] {F : α → ℝ} (hF : Continuous F) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p, |F p| ≤ B := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun p => ?_⟩
  have h := hC p (Set.mem_univ p)
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_max_left _ _)

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- Uniform continuity of a kernel on a compact space, in the two variables. -/
lemma modulus {F : X × X → ℝ} (hF : Continuous F) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ x x' y y' : X, dist x x' < η → dist y y' < η → |F (x', y') - F (x, y)| < ε := by
  have hu := CompactSpace.uniformContinuous_of_continuous hF
  obtain ⟨η, hη, h⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  refine ⟨η, hη, fun x x' y y' hx hy => ?_⟩
  have hd : dist ((x', y') : X × X) (x, y) < η := by
    rw [Prod.dist_eq]
    exact max_lt (by rwa [dist_comm]) (by rwa [dist_comm])
  have := h hd
  rwa [Real.dist_eq] at this

omit [SecondCountableTopology X] in
/-- The mesh of the `k`-th quadrature is below `1/(k+1)`. -/
lemma shrink_dist (k : ℕ) (x : X) : dist x ((Quad.shrink X k).map x) < ((k : ℝ) + 1)⁻¹ :=
  (Quad.refine_ (X := X) ((k : ℝ) + 1)⁻¹ (by positivity)).choose_spec x

omit [SecondCountableTopology X] in
/-- The mesh tends to zero. -/
lemma eventually_fine {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∀ x : X, dist x ((Quad.shrink X k).map x) < η := by
  have he : Tendsto (fun i : ℕ => ((i : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  filter_upwards [he.eventually (gt_mem_nhds hη)] with k hk x
  exact (shrink_dist k x).trans hk

omit [MetricSpace X] [BorelSpace X] [CompactSpace X] [SecondCountableTopology X] in
/-- A quadrature sum is the integral of the function composed with the map of the quadrature. -/
lemma quad_sum (Q : Quad X) (F : X → ℝ) : ∑ i, Q.mass μ i * F (Q.tag i) = ∫ x, F (Q.map x) ∂μ := by
  rw [Q.count μ F]
  simp only [smul_eq_mul]

omit [MetricSpace X] [BorelSpace X] [CompactSpace X] [SecondCountableTopology X] in
/-- The masses add to one. -/
lemma sum_mass (Q : Quad X) : ∑ i, Q.mass μ i = 1 := by
  have h := quad_sum μ Q (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [h]
  simp

omit [MetricSpace X] [BorelSpace X] [CompactSpace X] [SecondCountableTopology X] in
lemma abs_integral_le {f : X → ℝ} {C : ℝ} (h : ∀ x, |f x| ≤ C) : |∫ x, f x ∂μ| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := C)
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact h x)
  simpa [Real.norm_eq_abs] using this

omit [SecondCountableTopology X] in
/-- **The error of a quadrature sum is at most the oscillation of the function under the map.** -/
lemma quad_err (Q : Quad X) {F : X → ℝ} (hF : Continuous F) {Bf e : ℝ} (hB : ∀ x, |F x| ≤ Bf)
    (he : ∀ x, |F (Q.map x) - F x| ≤ e) :
    |∑ i, Q.mass μ i * F (Q.tag i) - ∫ x, F x ∂μ| ≤ e := by
  rw [quad_sum μ Q F]
  have i1 : Integrable (fun x => F (Q.map x)) μ :=
    Integrable.of_bound ((hF.measurable.comp Q.meas_map).aestronglyMeasurable) Bf
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hB _)
  have i2 : Integrable F μ := integrable_compact μ hF
  rw [← integral_sub i1 i2]
  exact abs_integral_le μ he

omit [SecondCountableTopology X] in
/-- **The same in two variables**: the error is at most the sum of the oscillations in each variable. -/
lemma quad_err2 (Q : Quad X) {F : X → X → ℝ} (hF : Continuous fun p : X × X => F p.1 p.2) {Bf e : ℝ}
    (hB : ∀ x y, |F x y| ≤ Bf) (he : ∀ x y, |F x (Q.map y) - F x y| ≤ e)
    (he' : ∀ x y, |F (Q.map x) y - F x y| ≤ e) :
    |∑ i, ∑ j, Q.mass μ i * Q.mass μ j * F (Q.tag i) (Q.tag j) - ∫ x, ∫ y, F x y ∂μ ∂μ| ≤ 2 * e := by
  have hsum := sum_mass μ Q
  have hFa : ∀ a : X, Continuous fun y => F a y := fun a =>
    hF.comp (continuous_const.prodMk continuous_id)
  have hGc : Continuous fun a => ∫ y, F a y ∂μ :=
    continuous_integral_param μ (Φ := fun p : X × X => F p.1 p.2) hF
  have hGB : ∀ a, |∫ y, F a y ∂μ| ≤ Bf := fun a => abs_integral_le μ (hB a)
  have hin : ∀ a : X, |∑ j, Q.mass μ j * F a (Q.tag j) - ∫ y, F a y ∂μ| ≤ e := fun a =>
    quad_err μ Q (hFa a) (hB a) (he a)
  have hGm : ∀ x, |(∫ y, F (Q.map x) y ∂μ) - ∫ y, F x y ∂μ| ≤ e := by
    intro x
    rw [← integral_sub (integrable_compact μ (hFa _)) (integrable_compact μ (hFa _))]
    exact abs_integral_le μ (he' x)
  have hout : |∑ i, Q.mass μ i * (∫ y, F (Q.tag i) y ∂μ) - ∫ x, ∫ y, F x y ∂μ ∂μ| ≤ e :=
    quad_err μ Q hGc hGB hGm
  have e1 : ∑ i, ∑ j, Q.mass μ i * Q.mass μ j * F (Q.tag i) (Q.tag j) =
      ∑ i, Q.mass μ i * ∑ j, Q.mass μ j * F (Q.tag i) (Q.tag j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hmid : |∑ i, Q.mass μ i * (∑ j, Q.mass μ j * F (Q.tag i) (Q.tag j)) -
      ∑ i, Q.mass μ i * ∫ y, F (Q.tag i) y ∂μ| ≤ e := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ i, (Q.mass μ i * (∑ j, Q.mass μ j * F (Q.tag i) (Q.tag j)) -
          Q.mass μ i * ∫ y, F (Q.tag i) y ∂μ)|
        ≤ ∑ i, |Q.mass μ i * (∑ j, Q.mass μ j * F (Q.tag i) (Q.tag j)) -
            Q.mass μ i * ∫ y, F (Q.tag i) y ∂μ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, Q.mass μ i * e := Finset.sum_le_sum fun i _ => by
          rw [← mul_sub, abs_mul, abs_of_nonneg (Q.mass_nonneg μ i)]
          exact mul_le_mul_of_nonneg_left (hin _) (Q.mass_nonneg μ i)
      _ = e := by rw [← Finset.sum_mul, hsum, one_mul]
  rw [e1]
  have := abs_sub_le (∑ i, Q.mass μ i * ∑ j, Q.mass μ j * F (Q.tag i) (Q.tag j))
    (∑ i, Q.mass μ i * ∫ y, F (Q.tag i) y ∂μ) (∫ x, ∫ y, F x y ∂μ ∂μ)
  linarith

/-! ## 2. The sample of the step -/

/-- The real entries of the quadrature matrix of a real kernel. -/
def skernel (H : X → X → ℝ) (Q : Quad X) (i j : Fin Q.size) : ℝ :=
  Real.sqrt (Q.mass μ i) * H (Q.tag i) (Q.tag j) * Real.sqrt (Q.mass μ j)

omit [SecondCountableTopology X] in
/-- **The gap of the form on the slice, on the quadrature matrix.** For a real vector `w` orthogonal to the sample
of the eigenfunction, the form of the matrix at `M w` is at most `κλ ‖M w‖²` plus a multiple of the oscillation of
the kernel under the map of the quadrature. -/
theorem cubic_le (Q : Quad X) {H : X → X → ℝ} (hH : Continuous fun p : X × X => H p.1 p.2)
    (hsym : ∀ x y, H x y = H y x) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x y, |H x y| ≤ B) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hmod : ∀ x y, |H (Q.map x) y - H x y| ≤ ε) {Ω : X → ℝ} (hΩc : Continuous Ω) {lam : ℝ}
    (hΩ : ∀ x, ∫ y, H x y * Ω y ∂μ = lam * Ω x) {κ : ℝ} (hκ : 0 ≤ κ * lam)
    (hgap : ∀ g : X → ℝ, Continuous g → ∫ x, g x * Ω x ∂μ = 0 →
      ∫ x, ∫ y, g x * H x y * g y ∂μ ∂μ ≤ κ * lam * ∫ x, g x ^ 2 ∂μ)
    (w : Fin Q.size → ℝ) (hw : ∑ j, w j * (Real.sqrt (Q.mass μ j) * Ω (Q.tag j)) = 0) :
    form (skernel μ H Q) (mv (skernel μ H Q) w) ≤
      κ * lam * ∑ i, mv (skernel μ H Q) w i ^ 2 + (2 * (κ * lam) * B + 4 * B ^ 2) * ε * ∑ i, w i ^ 2 := by
  classical
  set c : Fin Q.size → ℝ := fun j => Real.sqrt (Q.mass μ j) * w j with hc
  set g : X → ℝ := fun x => ∑ j, H x (Q.tag j) * c j with hg
  set N1 : ℝ := ∑ j, |c j| with hN1
  have hN10 : 0 ≤ N1 := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hHl : ∀ b : X, Continuous fun x => H x b := fun b =>
    hH.comp (continuous_id.prodMk continuous_const)
  have hHr : ∀ a : X, Continuous fun y => H a y := fun a =>
    hH.comp (continuous_const.prodMk continuous_id)
  have hgc : Continuous g := continuous_finsetSum _ fun j _ => (hHl _).mul continuous_const
  have hgB : ∀ x, |g x| ≤ B * N1 := by
    intro x
    calc |g x| ≤ ∑ j, |H x (Q.tag j) * c j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, B * |c j| := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hB _ _) (abs_nonneg _)
      _ = B * N1 := by rw [← Finset.mul_sum]
  have hgm : ∀ x, |g (Q.map x) - g x| ≤ ε * N1 := by
    intro x
    have e : g (Q.map x) - g x = ∑ j, (H (Q.map x) (Q.tag j) - H x (Q.tag j)) * c j := by
      simp only [hg]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    calc |∑ j, (H (Q.map x) (Q.tag j) - H x (Q.tag j)) * c j|
        ≤ ∑ j, |(H (Q.map x) (Q.tag j) - H x (Q.tag j)) * c j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, ε * |c j| := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hmod _ _) (abs_nonneg _)
      _ = ε * N1 := by rw [← Finset.mul_sum]
  have hmod2 : ∀ x y, |H x (Q.map y) - H x y| ≤ ε := fun x y => by
    rw [hsym x (Q.map y), hsym x y]
    exact hmod y x
  have hN1sq : N1 ^ 2 ≤ ∑ i, w i ^ 2 := by
    have h1 : N1 = ∑ j, Real.sqrt (Q.mass μ j) * |w j| := Finset.sum_congr rfl fun j _ => by
      simp only [hc]
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => Real.sqrt (Q.mass μ j)) (fun j => |w j|)
    have h3 : ∑ j, Real.sqrt (Q.mass μ j) ^ 2 = 1 := by
      rw [← sum_mass μ Q]
      exact Finset.sum_congr rfl fun j _ => Real.sq_sqrt (Q.mass_nonneg μ j)
    have h4 : ∑ j, |w j| ^ 2 = ∑ j, w j ^ 2 := Finset.sum_congr rfl fun j _ => sq_abs _
    rw [h3, h4, one_mul] at h2
    rw [h1]
    exact h2
  have hS1 : ∀ i, mv (skernel μ H Q) w i = Real.sqrt (Q.mass μ i) * g (Q.tag i) := by
    intro i
    simp only [mv, skernel, hg, hc]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hS2 : ∑ i, mv (skernel μ H Q) w i ^ 2 = ∑ i, Q.mass μ i * g (Q.tag i) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [hS1, mul_pow, Real.sq_sqrt (Q.mass_nonneg μ i)]
  have hS3 : form (skernel μ H Q) (mv (skernel μ H Q) w) =
      ∑ i, ∑ j, Q.mass μ i * Q.mass μ j * (g (Q.tag i) * H (Q.tag i) (Q.tag j) * g (Q.tag j)) := by
    unfold form
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hS1, hS1]
    simp only [skernel]
    have hi := Real.mul_self_sqrt (Q.mass_nonneg μ i)
    have hj := Real.mul_self_sqrt (Q.mass_nonneg μ j)
    calc Real.sqrt (Q.mass μ i) * g (Q.tag i) *
          (Real.sqrt (Q.mass μ i) * H (Q.tag i) (Q.tag j) * Real.sqrt (Q.mass μ j)) *
          (Real.sqrt (Q.mass μ j) * g (Q.tag j))
        = (Real.sqrt (Q.mass μ i) * Real.sqrt (Q.mass μ i)) *
            (Real.sqrt (Q.mass μ j) * Real.sqrt (Q.mass μ j)) *
            (g (Q.tag i) * H (Q.tag i) (Q.tag j) * g (Q.tag j)) := by ring
      _ = Q.mass μ i * Q.mass μ j * (g (Q.tag i) * H (Q.tag i) (Q.tag j) * g (Q.tag j)) := by
          rw [hi, hj]
  have horth : ∫ x, g x * Ω x ∂μ = 0 := by
    have e : (fun x => g x * Ω x) = fun x => ∑ j, c j * (H (Q.tag j) x * Ω x) := by
      funext x
      simp only [hg]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [hsym x (Q.tag j)]; ring
    have hint : ∀ j ∈ Finset.univ, Integrable (fun x => c j * (H (Q.tag j) x * Ω x)) μ := fun j _ => by
      have h0 : Integrable (fun x => H (Q.tag j) x * Ω x) μ := integrable_compact μ ((hHr _).mul hΩc)
      exact h0.const_mul _
    rw [e, integral_finsetSum _ hint]
    have e2 : ∀ j, ∫ x, c j * (H (Q.tag j) x * Ω x) ∂μ = c j * (lam * Ω (Q.tag j)) := fun j => by
      rw [integral_const_mul, hΩ]
    simp_rw [e2]
    have e3 : ∑ j, c j * (lam * Ω (Q.tag j)) =
        lam * ∑ j, w j * (Real.sqrt (Q.mass μ j) * Ω (Q.tag j)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [hc]; ring
    rw [e3, hw, mul_zero]
  -- the quadrature error of `g²`
  have hq2 : |∑ i, Q.mass μ i * g (Q.tag i) ^ 2 - ∫ x, g x ^ 2 ∂μ| ≤ 2 * B * ε * N1 ^ 2 := by
    refine quad_err μ Q (F := fun x => g x ^ 2) (hgc.pow 2) (Bf := (B * N1) ^ 2)
      (fun x => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hgB x) 2) fun x => ?_
    have e : g (Q.map x) ^ 2 - g x ^ 2 = (g (Q.map x) - g x) * (g (Q.map x) + g x) := by ring
    rw [e, abs_mul]
    have h2 : |g (Q.map x) + g x| ≤ 2 * (B * N1) :=
      (abs_add_le _ _).trans (by linarith [hgB (Q.map x), hgB x])
    calc |g (Q.map x) - g x| * |g (Q.map x) + g x| ≤ (ε * N1) * (2 * (B * N1)) :=
          mul_le_mul (hgm x) h2 (abs_nonneg _) (mul_nonneg hε0 hN10)
      _ = 2 * B * ε * N1 ^ 2 := by ring
  -- the quadrature error of `g ⊗ H ⊗ g`
  have hFc : Continuous fun p : X × X => g p.1 * H p.1 p.2 * g p.2 :=
    ((hgc.comp continuous_fst).mul hH).mul (hgc.comp continuous_snd)
  have hq3 : |∑ i, ∑ j, Q.mass μ i * Q.mass μ j * (g (Q.tag i) * H (Q.tag i) (Q.tag j) * g (Q.tag j)) -
      ∫ x, ∫ y, g x * H x y * g y ∂μ ∂μ| ≤ 2 * (2 * B ^ 2 * ε * N1 ^ 2) := by
    refine quad_err2 μ Q (F := fun x y => g x * H x y * g y) hFc (Bf := (B * N1) * B * (B * N1))
      (fun x y => ?_) (fun x y => ?_) (fun x y => ?_)
    · rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hgB x) (hB x y) (abs_nonneg _) (mul_nonneg hB0 hN10)) (hgB y)
        (abs_nonneg _) (mul_nonneg (mul_nonneg hB0 hN10) hB0)
    · have e : g x * H x (Q.map y) * g (Q.map y) - g x * H x y * g y =
          g x * ((H x (Q.map y) - H x y) * g (Q.map y) + H x y * (g (Q.map y) - g y)) := by ring
      rw [e, abs_mul]
      have h1 : |(H x (Q.map y) - H x y) * g (Q.map y) + H x y * (g (Q.map y) - g y)| ≤
          ε * (B * N1) + B * (ε * N1) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          exact mul_le_mul (hmod2 x y) (hgB _) (abs_nonneg _) hε0
        · rw [abs_mul]
          exact mul_le_mul (hB _ _) (hgm y) (abs_nonneg _) hB0
      calc |g x| * |(H x (Q.map y) - H x y) * g (Q.map y) + H x y * (g (Q.map y) - g y)|
          ≤ (B * N1) * (ε * (B * N1) + B * (ε * N1)) :=
            mul_le_mul (hgB x) h1 (abs_nonneg _) (mul_nonneg hB0 hN10)
        _ = 2 * B ^ 2 * ε * N1 ^ 2 := by ring
    · have e : g (Q.map x) * H (Q.map x) y * g y - g x * H x y * g y =
          ((g (Q.map x) - g x) * H (Q.map x) y + g x * (H (Q.map x) y - H x y)) * g y := by ring
      rw [e, abs_mul]
      have h1 : |(g (Q.map x) - g x) * H (Q.map x) y + g x * (H (Q.map x) y - H x y)| ≤
          (ε * N1) * B + (B * N1) * ε := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          exact mul_le_mul (hgm x) (hB _ _) (abs_nonneg _) (mul_nonneg hε0 hN10)
        · rw [abs_mul]
          exact mul_le_mul (hgB x) (hmod x y) (abs_nonneg _) (mul_nonneg hB0 hN10)
      calc |(g (Q.map x) - g x) * H (Q.map x) y + g x * (H (Q.map x) y - H x y)| * |g y|
          ≤ ((ε * N1) * B + (B * N1) * ε) * (B * N1) :=
            mul_le_mul h1 (hgB y) (abs_nonneg _)
              (add_nonneg (mul_nonneg (mul_nonneg hε0 hN10) hB0) (mul_nonneg (mul_nonneg hB0 hN10) hε0))
        _ = 2 * B ^ 2 * ε * N1 ^ 2 := by ring
  have hG := hgap g hgc horth
  rw [hS3, hS2]
  have t1 := (abs_le.mp hq3).2
  have t2 := (abs_le.mp hq2).1
  have t3 : κ * lam * ∫ x, g x ^ 2 ∂μ ≤
      κ * lam * (∑ i, Q.mass μ i * g (Q.tag i) ^ 2 + 2 * B * ε * N1 ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hκ
  have hcoef : 0 ≤ (2 * (κ * lam) * B + 4 * B ^ 2) * ε :=
    mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg zero_le_two hκ) hB0)
      (mul_nonneg (by norm_num) (sq_nonneg B))) hε0
  have t4 := mul_le_mul_of_nonneg_left hN1sq hcoef
  linarith

end Quadrature

/-! ## 3. Eigenvalues -/

section Matrix

open Matrix
open scoped InnerProductSpace ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian)

set_option linter.deprecated false in
lemma ofLp_apply_re (s : ι → ι → ℝ) (hAs : ∀ a b, A a b = (s a b : ℂ)) (w : EuclideanSpace ℂ ι) (i : ι) :
    ((toEuclideanLin A w).ofLp i).re = mv s (fun x => (w.ofLp x).re) i := by
  rw [ofLp_toEuclideanLin_apply]
  simp only [mulVec, dotProduct, hAs, Complex.re_sum, Complex.re_ofReal_mul, mv]

set_option linter.deprecated false in
lemma ofLp_apply_im (s : ι → ι → ℝ) (hAs : ∀ a b, A a b = (s a b : ℂ)) (w : EuclideanSpace ℂ ι) (i : ι) :
    ((toEuclideanLin A w).ofLp i).im = mv s (fun x => (w.ofLp x).im) i := by
  rw [ofLp_toEuclideanLin_apply]
  simp only [mulVec, dotProduct, hAs, Complex.im_sum, Complex.im_ofReal_mul, mv]

/-- The cubic inequality on the real vectors orthogonal to a real vector is one on the complex ones. -/
theorem re_cubic_le_of_real (s : ι → ι → ℝ) (hAs : ∀ a b, A a b = (s a b : ℂ)) (vr : ι → ℝ) {R e : ℝ}
    (hR : ∀ w : ι → ℝ, ∑ x, w x * vr x = 0 →
      form s (mv s w) ≤ R * ∑ i, mv s w i ^ 2 + e * ∑ i, w i ^ 2)
    (w : EuclideanSpace ℂ ι) (hw : ⟪WithLp.toLp 2 (fun a => (vr a : ℂ)), w⟫_ℂ = 0) :
    (⟪toEuclideanLin A w, toEuclideanLin A (toEuclideanLin A w)⟫_ℂ).re ≤
      R * ‖toEuclideanLin A w‖ ^ 2 + e * ‖w‖ ^ 2 := by
  have hvX : ∑ b, (vr b : ℂ) * w.ofLp b = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hw
    rw [← hw]
    simp [dotProduct, mul_comm]
  have hre : ∑ x, (w.ofLp x).re * vr x = 0 := by
    have h := congrArg Complex.re hvX
    rw [Complex.re_sum, Complex.zero_re] at h
    rw [← h]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.re_ofReal_mul]
    ring
  have him : ∑ x, (w.ofLp x).im * vr x = 0 := by
    have h := congrArg Complex.im hvX
    rw [Complex.im_sum, Complex.zero_im] at h
    rw [← h]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.im_ofReal_mul]
    ring
  have h1 := hR _ hre
  have h2 := hR _ him
  rw [re_form_split s hAs (toEuclideanLin A w), norm_sq_split (toEuclideanLin A w), norm_sq_split w]
  simp only [ofLp_apply_re s hAs, ofLp_apply_im s hAs]
  have e1 : form s (fun x => mv s (fun x => (w.ofLp x).re) x) = form s (mv s fun x => (w.ofLp x).re) := rfl
  have e2 : form s (fun x => mv s (fun x => (w.ofLp x).im) x) = form s (mv s fun x => (w.ofLp x).im) := rfl
  rw [e1, e2]
  linarith

/-- **An eigenvalue bound from the cubic inequality.** Let `A` be positive semidefinite with
`Re ⟪Aw, A(Aw)⟫ ≤ R ‖Aw‖² + e ‖w‖²` on every `w` orthogonal to a fixed `v`. Then an eigenvalue `θ_j > R + η`
with an index other than that of a larger one satisfies `θ_j² η ≤ e`. -/
theorem eigenvalue_le_of_cubic (hpsd : ∀ i, 0 ≤ hA.eigenvalues i) (v : EuclideanSpace ℂ ι) {R e : ℝ}
    (hR : ∀ w : EuclideanSpace ℂ ι, ⟪v, w⟫_ℂ = 0 →
      (⟪toEuclideanLin A w, toEuclideanLin A (toEuclideanLin A w)⟫_ℂ).re ≤
        R * ‖toEuclideanLin A w‖ ^ 2 + e * ‖w‖ ^ 2)
    {t j : ι} (hjt : j ≠ t) (hle : hA.eigenvalues j ≤ hA.eigenvalues t) {η : ℝ} (hη : 0 < η)
    (hbig : R + η < hA.eigenvalues j) : hA.eigenvalues j ^ 2 * η ≤ e := by
  by_contra hcon
  rw [not_le] at hcon
  set b := hA.eigenvectorBasis
  obtain ⟨w, hw0, hvw, hzero⟩ : ∃ w : EuclideanSpace ℂ ι, w ≠ 0 ∧ ⟪v, w⟫_ℂ = 0 ∧
      ∀ i, i ≠ t → i ≠ j → ⟪b i, w⟫_ℂ = 0 := by
    by_cases h : ⟪v, b j⟫_ℂ = 0
    · refine ⟨b j, fun h0 => ?_, h, fun i _ hij => ?_⟩
      · have := (b.orthonormal).1 j
        rw [h0, norm_zero] at this
        exact zero_ne_one this
      · rw [OpeningSize.inner_basis_basis hA, if_neg hij]
    · refine ⟨⟪v, b j⟫_ℂ • b t - ⟪v, b t⟫_ℂ • b j, fun h0 => ?_, ?_, fun i hit hij => ?_⟩
      · have h1 := congrArg (fun z => ⟪b t, z⟫_ℂ) h0
        simp only [inner_sub_right, inner_smul_right, inner_zero_right] at h1
        rw [OpeningSize.inner_basis_basis hA, OpeningSize.inner_basis_basis hA, if_pos rfl,
          if_neg (Ne.symm hjt)] at h1
        simp at h1
        exact h h1
      · simp only [inner_sub_right, inner_smul_right]
        ring
      · simp only [inner_sub_right, inner_smul_right]
        rw [OpeningSize.inner_basis_basis hA, OpeningSize.inner_basis_basis hA, if_neg hit, if_neg hij]
        simp
  have h := hR w hvw
  have hc : ∀ i, ‖⟪b i, toEuclideanLin A w⟫_ℂ‖ ^ 2 = hA.eigenvalues i ^ 2 * ‖⟪b i, w⟫_ℂ‖ ^ 2 := fun i => by
    rw [OpeningSize.inner_basis_apply hA i w, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs]
  have h3 : (⟪toEuclideanLin A w, toEuclideanLin A (toEuclideanLin A w)⟫_ℂ).re =
      ∑ i, hA.eigenvalues i ^ 3 * ‖⟪b i, w⟫_ℂ‖ ^ 2 := by
    rw [OpeningSize.re_form_eq hA (toEuclideanLin A w)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc i]
    ring
  have h2 : ‖toEuclideanLin A w‖ ^ 2 = ∑ i, hA.eigenvalues i ^ 2 * ‖⟪b i, w⟫_ℂ‖ ^ 2 := by
    rw [← b.sum_sq_norm_inner_right (toEuclideanLin A w)]
    exact Finset.sum_congr rfl fun i _ => hc i
  have h1 : ‖w‖ ^ 2 = ∑ i, ‖⟪b i, w⟫_ℂ‖ ^ 2 := (b.sum_sq_norm_inner_right w).symm
  have hm : 0 < hA.eigenvalues j ^ 2 * η - e := by linarith
  have hterm : ∀ i, (hA.eigenvalues j ^ 2 * η - e) * ‖⟪b i, w⟫_ℂ‖ ^ 2 ≤
      hA.eigenvalues i ^ 3 * ‖⟪b i, w⟫_ℂ‖ ^ 2 -
        (R * (hA.eigenvalues i ^ 2 * ‖⟪b i, w⟫_ℂ‖ ^ 2) + e * ‖⟪b i, w⟫_ℂ‖ ^ 2) := by
    intro i
    have hc0 : 0 ≤ ‖⟪b i, w⟫_ℂ‖ ^ 2 := sq_nonneg _
    by_cases hij : i = j
    · rw [hij] at hc0 ⊢
      have h5 : 0 ≤ hA.eigenvalues j ^ 2 * (hA.eigenvalues j - R - η) * ‖⟪b j, w⟫_ℂ‖ ^ 2 :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hc0
      nlinarith
    · by_cases hit : i = t
      · rw [hit] at hc0 ⊢
        have hsq : hA.eigenvalues j ^ 2 ≤ hA.eigenvalues t ^ 2 := pow_le_pow_left₀ (hpsd j) hle 2
        have hd : η ≤ hA.eigenvalues t - R := by linarith
        have h6 : hA.eigenvalues j ^ 2 * η ≤ hA.eigenvalues t ^ 2 * (hA.eigenvalues t - R) :=
          mul_le_mul hsq hd hη.le (sq_nonneg _)
        have h7 := mul_le_mul_of_nonneg_right h6 hc0
        nlinarith
      · rw [hzero i hit hij]
        simp
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← h1, ← h2, ← h3] at hsum
  have hwpos : 0 < ‖w‖ ^ 2 := by positivity
  nlinarith [mul_pos hm hwpos]

end Matrix

/-! ## The quadrature matrices of a kernel with a gap of the form -/

section Eventually

open MeasureTheory Filter Function Metric Matrix
open YM.Analysis YM.TimeKernel YangMills.SliceTensor
open scoped Topology InnerProductSpace ComplexOrder

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]
  [SecondCountableTopology X] (μ : Measure X) [IsProbabilityMeasure μ]

omit [SecondCountableTopology X] in
/-- **The largest eigenvalue of the quadrature matrix from below**: at least `λ − ε/ω`, with `ε` the oscillation of
`H ⊗ Ω` under the map of the quadrature and `ω > 0` a lower bound of `Ω`. -/
theorem top_ge (Q : Quad X) {H : X → X → ℝ} (hH : Continuous fun p : X × X => H p.1 p.2) {Ω : X → ℝ}
    (hΩc : Continuous Ω) {lam : ℝ} (hΩ : ∀ x, ∫ y, H x y * Ω y ∂μ = lam * Ω x) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hmodΩ : ∀ x y, |H x (Q.map y) * Ω (Q.map y) - H x y * Ω y| ≤ ε) {ω : ℝ} (hω0 : 0 < ω)
    (hω : ∀ x, ω ≤ Ω x) {A : Matrix (Fin Q.size) (Fin Q.size) ℂ} (hA : A.IsHermitian)
    (hAs : ∀ i j, A i j = ((skernel μ H Q i j : ℝ) : ℂ)) {t : Fin Q.size}
    (ht : ∀ j, hA.eigenvalues j ≤ hA.eigenvalues t) : lam - ε / ω ≤ hA.eigenvalues t := by
  classical
  set vr : Fin Q.size → ℝ := fun i => Real.sqrt (Q.mass μ i) * Ω (Q.tag i) with hvr
  have hin : ∀ a : X, lam * Ω a - ε ≤ ∑ j, Q.mass μ j * (H a (Q.tag j) * Ω (Q.tag j)) := by
    intro a
    have hc : Continuous fun y => H a y * Ω y :=
      (hH.comp (continuous_const.prodMk continuous_id)).mul hΩc
    obtain ⟨Bf, -, hBf⟩ := bounded hc
    have h := quad_err μ Q hc hBf (hmodΩ a)
    rw [hΩ a] at h
    linarith [(abs_le.mp h).1]
  have hS : ∑ i, vr i ^ 2 = ∑ i, Q.mass μ i * Ω (Q.tag i) ^ 2 := Finset.sum_congr rfl fun i _ => by
    simp only [hvr]
    rw [mul_pow, Real.sq_sqrt (Q.mass_nonneg μ i)]
  have hform : form (skernel μ H Q) vr =
      ∑ i, Q.mass μ i * Ω (Q.tag i) * ∑ j, Q.mass μ j * (H (Q.tag i) (Q.tag j) * Ω (Q.tag j)) := by
    unfold form
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hvr, skernel]
    have hi := Real.mul_self_sqrt (Q.mass_nonneg μ i)
    have hj := Real.mul_self_sqrt (Q.mass_nonneg μ j)
    calc Real.sqrt (Q.mass μ i) * Ω (Q.tag i) *
          (Real.sqrt (Q.mass μ i) * H (Q.tag i) (Q.tag j) * Real.sqrt (Q.mass μ j)) *
          (Real.sqrt (Q.mass μ j) * Ω (Q.tag j))
        = (Real.sqrt (Q.mass μ i) * Real.sqrt (Q.mass μ i)) *
            (Real.sqrt (Q.mass μ j) * Real.sqrt (Q.mass μ j)) *
            (Ω (Q.tag i) * (H (Q.tag i) (Q.tag j) * Ω (Q.tag j))) := by ring
      _ = Q.mass μ i * Ω (Q.tag i) * (Q.mass μ j * (H (Q.tag i) (Q.tag j) * Ω (Q.tag j))) := by
          rw [hi, hj]
          ring
  have hlow : (lam - ε / ω) * ∑ i, vr i ^ 2 ≤ form (skernel μ H Q) vr := by
    rw [hform, hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hm := Q.mass_nonneg μ i
    have hΩi := hω (Q.tag i)
    have hΩ0 : 0 ≤ Ω (Q.tag i) := hω0.le.trans hΩi
    have h2 := mul_le_mul_of_nonneg_left (hin (Q.tag i)) (mul_nonneg hm hΩ0)
    have h3 : ε * Ω (Q.tag i) ≤ ε / ω * Ω (Q.tag i) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hω0]
      nlinarith [mul_nonneg (mul_nonneg hε0 hΩ0) (sub_nonneg.mpr hΩi)]
    have h4 := mul_le_mul_of_nonneg_left h3 hm
    nlinarith
  have hSpos : 0 < ∑ i, vr i ^ 2 := by
    rw [hS]
    have h : ∑ i, Q.mass μ i * ω ^ 2 ≤ ∑ i, Q.mass μ i * Ω (Q.tag i) ^ 2 :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hω0.le (hω _) 2) (Q.mass_nonneg μ i)
    rw [← Finset.sum_mul, sum_mass μ Q, one_mul] at h
    exact lt_of_lt_of_le (pow_pos hω0 2) h
  have e1 : (fun x => ((WithLp.toLp 2 fun a => (vr a : ℂ) : EuclideanSpace ℂ (Fin Q.size)).ofLp x).re) =
      vr := by
    funext x
    simp
  have e2 : (fun x => ((WithLp.toLp 2 fun a => (vr a : ℂ) : EuclideanSpace ℂ (Fin Q.size)).ofLp x).im) =
      fun _ => 0 := by
    funext x
    simp
  have hz0 : form (skernel μ H Q) (fun _ : Fin Q.size => (0 : ℝ)) = 0 := by simp [form]
  have hn : ‖(WithLp.toLp 2 fun a => (vr a : ℂ) : EuclideanSpace ℂ (Fin Q.size))‖ ^ 2 = ∑ x, vr x ^ 2 := by
    rw [norm_sq_split]
    simp
  have hray := OpeningSize.re_form_le hA ht (WithLp.toLp 2 fun a => (vr a : ℂ))
  rw [re_form_split (skernel μ H Q) hAs, e1, e2, hz0, add_zero, hn] at hray
  exact le_of_mul_le_mul_right (hlow.trans hray) hSpos

omit [SecondCountableTopology X] in
/-- **The gap of the form on the slice gives the ratio of the eigenvalues of the quadrature matrices.** Let `H` be
a real symmetric continuous kernel whose complex form `T` is a nonnegative kernel, `Ω` a positive continuous
eigenfunction with eigenvalue `λ > 0`, and suppose the form of `H` is at most `κλ ∫ g²` on the continuous `g`
orthogonal to `Ω` (`κ ≥ 0`). Then for every `r > κ`, eventually along the quadratures, every eigenvalue of the
quadrature matrix with an index other than that of a largest one is at most `r` times the largest. -/
theorem eventually_ratio [Nonempty X] (T : K X) (hT : NNKernel T) (H : X → X → ℝ)
    (hTH : ∀ x y, T x y = (H x y : ℂ)) (hH : Continuous fun p : X × X => H p.1 p.2)
    (hsym : ∀ x y, H x y = H y x) {Ω : X → ℝ} (hΩc : Continuous Ω) (hΩpos : ∀ x, 0 < Ω x) {lam : ℝ}
    (hlam : 0 < lam) (hΩ : ∀ x, ∫ y, H x y * Ω y ∂μ = lam * Ω x) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hgap : ∀ g : X → ℝ, Continuous g → ∫ x, g x * Ω x ∂μ = 0 →
      ∫ x, ∫ y, g x * H x y * g y ∂μ ∂μ ≤ κ * lam * ∫ x, g x ^ 2 ∂μ)
    {r : ℝ} (hr : κ < r) :
    ∀ᶠ k in atTop, ∀ (hA : (sample μ (Quad.shrink X k) T).IsHermitian) (t : Fin (Quad.shrink X k).size),
      (∀ j, hA.eigenvalues j ≤ hA.eigenvalues t) → ∀ j, j ≠ t →
        hA.eigenvalues j ≤ r * hA.eigenvalues t := by
  classical
  have hr0 : 0 < r := lt_of_le_of_lt hκ0 hr
  obtain ⟨B, hB0, hB'⟩ := bounded hH
  have hB : ∀ x y, |H x y| ≤ B := fun x y => hB' (x, y)
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hΩc.continuousOn
  have hω : ∀ x, Ω x₀ ≤ Ω x := fun x => hx₀ (Set.mem_univ x)
  have hω0 : 0 < Ω x₀ := hΩpos x₀
  have hκl : 0 ≤ κ * lam := mul_nonneg hκ0 hlam.le
  have hδ0 : 0 < lam * (r - κ) / 4 := div_pos (mul_pos hlam (sub_pos.mpr hr)) (by norm_num)
  have hA0pos : 0 < κ * lam + lam * (r - κ) / 4 := by linarith
  have hA0r : κ * lam + lam * (r - κ) / 4 < lam * r := by
    nlinarith [mul_pos hlam (sub_pos.mpr hr)]
  have hCst0 : 0 ≤ 2 * (κ * lam) * B + 4 * B ^ 2 :=
    add_nonneg (mul_nonneg (mul_nonneg zero_le_two hκl) hB0) (mul_nonneg (by norm_num) (sq_nonneg B))
  have h1pos : 0 < Ω x₀ * (lam - (κ * lam + lam * (r - κ) / 4) / r) :=
    mul_pos hω0 (by rw [sub_pos, div_lt_iff₀ hr0]; exact hA0r)
  have h2pos : 0 < lam * (r - κ) / 4 * (κ * lam + lam * (r - κ) / 4) ^ 2 /
      (2 * (κ * lam) * B + 4 * B ^ 2 + 1) :=
    div_pos (mul_pos hδ0 (pow_pos hA0pos 2)) (by linarith)
  obtain ⟨ε, hε0, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧
      ε ≤ Ω x₀ * (lam - (κ * lam + lam * (r - κ) / 4) / r) ∧
      ε ≤ lam * (r - κ) / 4 * (κ * lam + lam * (r - κ) / 4) ^ 2 / (2 * (κ * lam) * B + 4 * B ^ 2 + 1) :=
    ⟨_, lt_min h1pos h2pos, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨η₁, hη₁, hm₁⟩ := modulus hH hε0
  obtain ⟨η₂, hη₂, hm₂⟩ := modulus (F := fun p : X × X => H p.1 p.2 * Ω p.2)
    (hH.mul (hΩc.comp continuous_snd)) hε0
  filter_upwards [eventually_fine (X := X) (lt_min hη₁ hη₂)] with k hk hA t ht j hjt
  have hmod : ∀ x y, |H ((Quad.shrink X k).map x) y - H x y| ≤ ε := fun x y =>
    (hm₁ x ((Quad.shrink X k).map x) y y ((hk x).trans_le (min_le_left _ _))
      (by rw [dist_self]; exact hη₁)).le
  have hmodΩ : ∀ x y, |H x ((Quad.shrink X k).map y) * Ω ((Quad.shrink X k).map y) - H x y * Ω y| ≤ ε :=
    fun x y => (hm₂ x x y ((Quad.shrink X k).map y) (by rw [dist_self]; exact hη₂)
      ((hk y).trans_le (min_le_right _ _))).le
  have hAs : ∀ i j, sample μ (Quad.shrink X k) T i j =
      ((skernel μ H (Quad.shrink X k) i j : ℝ) : ℂ) := by
    intro i j
    simp only [sample, piece, Matrix.of_apply, hTH, skernel]
    push_cast
    ring
  have hpsd : ∀ i, 0 ≤ hA.eigenvalues i := (safe μ (Quad.shrink X k) T hT).eigenvalues_nonneg
  have hreal : ∀ w : Fin (Quad.shrink X k).size → ℝ,
      ∑ x, w x * (Real.sqrt ((Quad.shrink X k).mass μ x) * Ω ((Quad.shrink X k).tag x)) = 0 →
      form (skernel μ H (Quad.shrink X k)) (mv (skernel μ H (Quad.shrink X k)) w) ≤
        κ * lam * ∑ i, mv (skernel μ H (Quad.shrink X k)) w i ^ 2 +
          (2 * (κ * lam) * B + 4 * B ^ 2) * ε * ∑ i, w i ^ 2 :=
    fun w hw => cubic_le μ (Quad.shrink X k) hH hsym hB0 hB hε0.le hmod hΩc hΩ hκl hgap w hw
  have hθt : lam - ε / Ω x₀ ≤ hA.eigenvalues t :=
    top_ge μ (Quad.shrink X k) hH hΩc hΩ hε0.le hmodΩ hω0 hω hA hAs ht
  have hθj : hA.eigenvalues j ≤ κ * lam + lam * (r - κ) / 4 := by
    by_contra hcon
    rw [not_le] at hcon
    have h := eigenvalue_le_of_cubic hA hpsd
      (WithLp.toLp 2 fun a =>
        ((Real.sqrt ((Quad.shrink X k).mass μ a) * Ω ((Quad.shrink X k).tag a) : ℝ) : ℂ))
      (fun w hw => re_cubic_le_of_real (skernel μ H (Quad.shrink X k)) hAs
        (fun a => Real.sqrt ((Quad.shrink X k).mass μ a) * Ω ((Quad.shrink X k).tag a)) hreal w hw)
      hjt (ht j) hδ0 hcon
    have h3 : (2 * (κ * lam) * B + 4 * B ^ 2) * ε ≤
        lam * (r - κ) / 4 * (κ * lam + lam * (r - κ) / 4) ^ 2 := by
      have hD : 0 ≤ lam * (r - κ) / 4 * (κ * lam + lam * (r - κ) / 4) ^ 2 :=
        (mul_pos hδ0 (pow_pos hA0pos 2)).le
      have h5 := mul_le_mul_of_nonneg_left hε2 hCst0
      have h6 : (2 * (κ * lam) * B + 4 * B ^ 2) *
          (lam * (r - κ) / 4 * (κ * lam + lam * (r - κ) / 4) ^ 2 / (2 * (κ * lam) * B + 4 * B ^ 2 + 1)) ≤
          lam * (r - κ) / 4 * (κ * lam + lam * (r - κ) / 4) ^ 2 := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    have h4 : hA.eigenvalues j ^ 2 ≤ (κ * lam + lam * (r - κ) / 4) ^ 2 := by
      have h7 : hA.eigenvalues j ^ 2 * (lam * (r - κ) / 4) ≤
          (κ * lam + lam * (r - κ) / 4) ^ 2 * (lam * (r - κ) / 4) := by linarith
      exact le_of_mul_le_mul_right h7 hδ0
    have := (pow_le_pow_iff_left₀ (hpsd j) hA0pos.le two_ne_zero).mp h4
    linarith
  have hfin : κ * lam + lam * (r - κ) / 4 ≤ r * (lam - ε / Ω x₀) := by
    have h8 : ε / Ω x₀ ≤ lam - (κ * lam + lam * (r - κ) / 4) / r := by
      rw [div_le_iff₀ hω0]
      linarith
    have h9 : (κ * lam + lam * (r - κ) / 4) / r ≤ lam - ε / Ω x₀ := by linarith
    calc κ * lam + lam * (r - κ) / 4 = r * ((κ * lam + lam * (r - κ) / 4) / r) := by
          field_simp
      _ ≤ r * (lam - ε / Ω x₀) := mul_le_mul_of_nonneg_left h9 hr0.le
  calc hA.eigenvalues j ≤ κ * lam + lam * (r - κ) / 4 := hθj
    _ ≤ r * (lam - ε / Ω x₀) := hfin
    _ ≤ r * hA.eigenvalues t := mul_le_mul_of_nonneg_left hθt hr0.le

end Eventually

/-! ## 4. Their kernel -/

section Slice

open MeasureTheory Filter
open YM YM.Lattice YM.Wilson YM.Slice YM.Slice.Time YM.TimeKernel YM.Analysis
open YangMills.LetterFlip YangMills.SliceGaussLaw YangMills.EigenRatio YangMills.TraceConcentration
open YangMills.SliceTensor YangMills.FiniteVolumeGap
open Matrix
open scoped Topology InnerProductSpace ComplexOrder

variable {G : Gauge} {n : Side} (a : Axis)

private lemma heat_cont'' (β : ℝ) : Continuous (Function.uncurry (heat (G := G) (n := n) a β)) :=
  heat_cont a β

open scoped Matrix.Norms.Frobenius in
/-- **The time defect decays at any rate above the ratio of the gap of the form on the slice.** Let `Ω` be a
positive continuous eigenfunction of the transfer step, eigenvalue `λ > 0`, and suppose the form of the kernel is at
most `κλ ∫ g²` on the continuous `g` orthogonal to `Ω`. Then for every `r > κ` and `N ≥ 1`,
`defect N ≤ 2 e^{defect 1} r^{N−1}`. -/
theorem defect_le_of_sliceGap (β : ℝ) (hβ : 0 ≤ β) {Ω : Leaf G a n → ℝ} (hΩc : Continuous Ω)
    (hΩpos : ∀ X, 0 < Ω X) {lam : ℝ} (hlam : 0 < lam)
    (hΩ : ∀ X, transfer a β (fun Y => (Ω Y : ℂ)) X = ((lam * Ω X : ℝ) : ℂ)) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hgap : ∀ g : Leaf G a n → ℝ, Continuous g → ∫ X, g X * Ω X ∂(trans n G a) = 0 →
      formR G a β g ≤ κ * lam * ∫ X, g X ^ 2 ∂(trans n G a))
    {r : ℝ} (hr : κ < r) {N : ℕ} (hN : 0 < N) :
    SliceDoubling.defect (G := G) (n := n) a β N ≤
      2 * Real.exp (SliceDoubling.defect (G := G) (n := n) a β 1) * r ^ (N - 1) := by
  letI : @BorelSpace (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := instBorelSpaceLeaf _
  letI : @SecondCountableTopology (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace := instSecondCountableTopologyLeaf _
  letI : @CompactSpace (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (Leaf G a n))
  have hr0 : 0 ≤ r := hκ0.trans hr.le
  have hpos := step_positive a (G := G) (n := n) hβ
  have hgap' : ∀ g : Leaf G a n → ℝ, Continuous g → ∫ X, g X * Ω X ∂(trans n G a) = 0 →
      ∫ X, ∫ Y, g X * heatR G a β X Y * g Y ∂(trans n G a) ∂(trans n G a) ≤
        κ * lam * ∫ X, g X ^ 2 ∂(trans n G a) := by
    intro g hg h0
    have hc : Continuous fun p : Leaf G a n × Leaf G a n => g p.1 * heatR G a β p.1 p.2 * g p.2 :=
      ((hg.comp continuous_fst).mul (continuous_heatR G a β)).mul (hg.comp continuous_snd)
    have e : formR G a β g =
        ∫ X, ∫ Y, g X * heatR G a β X Y * g Y ∂(trans n G a) ∂(trans n G a) :=
      integral_prod _ (integrable_compact _ hc)
    rw [← e]
    exact hgap g hg h0
  haveI : Nonempty (Leaf G a n) := ⟨fun _ => 1⟩
  have hev := eventually_ratio (trans n G a) (heat (G := G) (n := n) a β) hpos (heatR G a β)
    (heat_eq_ofReal G a β) (continuous_heatR G a β) (fun X Y => heatR_symm G a β Y X) hΩc hΩpos hlam
    (eigen_row G a β hΩ) hκ0 hgap' hr
  have hl : ∀ M, 0 < M → Tendsto (fun k => Real.log (quadZ (trans n G a) _ hpos k M)) atTop
      (𝓝 (Real.log (periodZ (G := G) (n := n) a β M).re)) := fun M hM =>
    (quadZ_tendsto (trans n G a) _ hpos (heat_cont'' a β) hM).log
      (SliceDoubling.periodZ_pos (G := G) (n := n) a β hβ hM).ne'
  have hpN := ((hl N hN).const_mul 2).sub (hl (2 * N) (by omega))
  have hp1 := ((hl 1 one_pos).const_mul 2).sub (hl (2 * 1) (by omega))
  have hb := ((((Real.continuous_exp.tendsto _).comp hp1).const_mul 2).mul_const (r ^ (N - 1)))
  refine le_of_tendsto_of_tendsto hpN hb ?_
  have hZ : closed (trans n G a) (List.replicate n.val (heat (G := G) (n := n) a β)) ≠ 0 := by
    rw [partition_seen (a := a) β]
    exact_mod_cast (partition_pos (G := G) (n := n) β).ne'
  filter_upwards [(quad_trace_tendsto (trans n G a) _ (heat_cont'' a β) n.pos).eventually_ne hZ, hev]
    with k hk hratio
  obtain ⟨S, hS, hSZ'⟩ := exists_spectrum (safe (trans n G a) (Quad.shrink (Leaf G a n) k) _ hpos) n.pos hk
  have hSZ : ∀ M, S.Z M = quadZ (trans n G a) _ hpos k M := fun M => by
    have h1 := hSZ' M
    rw [← quadZ_eq (trans n G a) _ hpos k M] at h1
    exact_mod_cast h1
  have hrS : ∀ i, i ≠ S.top → S.lam i ≤ r * S.lam S.top := fun i hi => by
    have ht : ∀ j, (safe (trans n G a) (Quad.shrink (Leaf G a n) k) _ hpos).isHermitian.eigenvalues j ≤
        (safe (trans n G a) (Quad.shrink (Leaf G a n) k) _ hpos).isHermitian.eigenvalues S.top := by
      intro j; rw [← hS]; exact S.le_top j
    have := hratio (safe (trans n G a) (Quad.shrink (Leaf G a n) k) _ hpos).isHermitian S.top ht i hi
    rwa [← hS] at this
  have := OpeningSize.p_le_of_ratio S hr0 hrS hN
  unfold Spectrum.p at this
  simp only [hSZ] at this
  simpa [Function.comp, SliceDoubling.defect] using this

/-- **The Poincaré inequality of the triple on the slice of side `n`, with ratio `κ`**, in the time direction: a
positive continuous eigenfunction `Ω` of the transfer step with eigenvalue `λ > 0`, and
`(1 − κ) λ ∫ Ω² f² ≤ sliceEnergy Ω f` for every continuous `f` with `∫ Ω² f = 0`. -/
def SlicePoincare (G : Gauge) (n : Side) (β κ : ℝ) : Prop :=
  ∃ (Ω : Leaf G YM.timeAxis n → ℝ) (lam : ℝ), Continuous Ω ∧ (∀ X, 0 < Ω X) ∧ 0 < lam ∧
    (∀ X, transfer YM.timeAxis β (fun Y => (Ω Y : ℂ)) X = ((lam * Ω X : ℝ) : ℂ)) ∧
    ∀ f : Leaf G YM.timeAxis n → ℝ, Continuous f →
      ∫ X, Ω X ^ 2 * f X ∂(trans n G YM.timeAxis) = 0 →
      (1 - κ) * lam * ∫ X, Ω X ^ 2 * f X ^ 2 ∂(trans n G YM.timeAxis) ≤
        SpectralTriple.sliceEnergy G YM.timeAxis β Ω f

/-- **The Poincaré inequality on the slice gives the ratio.** With ratio `κ ≥ 0` it gives, for every `r` with
`κ < r ≤ 1` and every family of finite spectra whose traces converge to the Wilson partition functions, every
non-top eigenvalue eventually at most `r` times the top one. -/
theorem sliceRatio_of_slicePoincare {G : Gauge} {n : Side} {β : ℝ} (hβ : 0 ≤ β) {κ r : ℝ} (hκ0 : 0 ≤ κ)
    (hκr : κ < r) (hr1 : r ≤ 1) (h : SlicePoincare G n β κ) : TimeDefectRoute.SliceRatio G β n r := by
  obtain ⟨Ω, lam, hΩc, hΩpos, hlam, hΩ, hP⟩ := h
  have hgap := (SpectralTriple.slice_gap_iff_poincare G YM.timeAxis β hΩc hΩpos hΩ κ).mpr hP
  have hmid : κ < (κ + r) / 2 := by linarith
  have hmid' : (κ + r) / 2 < r := by linarith
  exact TripleRatio.sliceRatio_of_defect_decay hβ (by linarith) hmid' hr1 fun _ hN =>
    defect_le_of_sliceGap (G := G) (n := n) YM.timeAxis β hβ hΩc hΩpos hlam hΩ hκ0 hgap hmid hN

/-- **The Poincaré inequality on the slice in a finite volume** (`TripleRatio.slice_poincare`), with the ratio
`1 − e^{−2β·#links}`. -/
theorem slicePoincare_finite_volume {G : Gauge} {n : Side} {β : ℝ} (hβ : 0 ≤ β) :
    SlicePoincare G n β (OpeningSize.ratioR (n := n) YM.timeAxis β) := by
  obtain ⟨Ω, lam, hΩc, hΩpos, hlam, hΩ, hP⟩ := TripleRatio.slice_poincare G (n := n) YM.timeAxis hβ
  refine ⟨Ω, lam, hΩc, hΩpos, hlam, hΩ, fun f hf h0 => ?_⟩
  have e : 1 - OpeningSize.ratioR (n := n) YM.timeAxis β =
      Real.exp (-(2 * β * Fintype.card (Tile YM.timeAxis n))) := by
    unfold OpeningSize.ratioR OpeningSize.floorC
    ring
  rw [e]
  exact hP f hf h0

/-- **The finite-volume ratio, derived from the finite-volume inequality.** For `β ≥ 0` and
`1 − e^{−2β·#links} < r ≤ 1`. -/
theorem sliceRatio_of_finite_volume_poincare {G : Gauge} {n : Side} {β : ℝ} (hβ : 0 ≤ β) {r : ℝ}
    (hr : OpeningSize.ratioR (n := n) YM.timeAxis β < r) (hr1 : r ≤ 1) :
    TimeDefectRoute.SliceRatio G β n r :=
  sliceRatio_of_slicePoincare hβ (OpeningSize.ratioR_nonneg (n := n) YM.timeAxis hβ) hr hr1
    (slicePoincare_finite_volume hβ)

end Slice

end YangMills.TripleJoin

/-! ## 5. Along the family, to the terminal -/

namespace YangMills

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary
open MeasureTheory Filter
open scoped Topology NNReal

namespace TripleJoin

/-- **The Poincaré inequality of the triple on the slice, along the family (open).** For every family carrying
their history and every `Final` on it, a gap `Δ > 0` such that at all large lattices of the order the transfer
step, at the family's coupling and side, satisfies the Poincaré inequality on the slice with a ratio below
`exp(−Δ a_N)`. -/
def FamilySlicePoincare : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : Extraction.Order) (S : Table C.book), Final C o S → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ᶠ x in o.fuse, ∃ κ : ℝ, 0 ≤ κ ∧ κ < Real.exp (-(Δ * C.S.a x.1)) ∧
        SlicePoincare g.core (C.side x.1 x.2) (C.beta x.1 x.2) κ

/-- **The Poincaré inequality on the slice along the family gives the gap of the spectra along the family.** -/
theorem familySliceGapInput_of_slicePoincare (h : FamilySlicePoincare) :
    TimeDefectRoute.FamilySliceGapInput := by
  intro g hg C hm o S F
  obtain ⟨Δ, hΔ, hev⟩ := h g hg C hm o S F
  refine ⟨Δ, hΔ, hev.mono fun x hx => ?_⟩
  obtain ⟨κ, hκ0, hκ, hP⟩ := hx
  have hr1 : Real.exp (-(Δ * C.S.a x.1)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := mul_pos hΔ (C.S.a_pos x.1)
    linarith
  exact sliceRatio_of_slicePoincare (TimeDefectRoute.beta_nonneg hm x.1 x.2) hκ0 hκ hr1 hP

end TripleJoin

open TripleJoin TimeDefectRoute

/-- **The terminal from the Poincaré inequality of the triple on the slice along the family, and T7.** -/
theorem jointExistenceWithGap_of_slicePoincare (hA : FamilySlicePoincare) (hB : SliceTransferBridge) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_sliceGap (familySliceGapInput_of_slicePoincare hA) hB

/-- **The terminal from the Poincaré inequality of the triple on the slice along the family, and T7c.** -/
theorem jointExistenceWithGap_of_slicePoincare_thermal (hA : FamilySlicePoincare) (hC : ThermalVanishes) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_slicePoincare hA (sliceTransferBridge_of_thermalVanishes hC)

end YangMills

#print axioms YangMills.TripleJoin.quad_err2
#print axioms YangMills.TripleJoin.cubic_le
#print axioms YangMills.TripleJoin.eigenvalue_le_of_cubic
#print axioms YangMills.TripleJoin.top_ge
#print axioms YangMills.TripleJoin.eventually_ratio
#print axioms YangMills.TripleJoin.defect_le_of_sliceGap
#print axioms YangMills.TripleJoin.sliceRatio_of_slicePoincare
#print axioms YangMills.TripleJoin.slicePoincare_finite_volume
#print axioms YangMills.TripleJoin.sliceRatio_of_finite_volume_poincare
#print axioms YangMills.TripleJoin.familySliceGapInput_of_slicePoincare
#print axioms YangMills.jointExistenceWithGap_of_slicePoincare
#print axioms YangMills.jointExistenceWithGap_of_slicePoincare_thermal
