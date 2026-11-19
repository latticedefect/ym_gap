import Mathlib
import YM.Slice.Calendar
import YMGap.TraceConcentration

/-!
# Gauss's law on the Wilson transfer kernel, and its finite spectra (2026-11-16)

## Where this comes from

*The Hawking–Page transition at weak coupling* (hexagon:2611.00175v1, §2) counts open letters (fields carrying
colour indices) and then imposes Gauss's law: on a compact space only gauge singlets are states, and the projection
onto singlets is an integral over the holonomy of the gauge field around the time circle. `YMGap/HolonomyTrace.lean`
turns the outcome of that count into a gap, for a trace that is `Dominated` by a confined holonomy integral.

The submission's own words (`Letter`, `Sentence`, `SumOfWords`) are closed, gauge-invariant objects. Its open
fields are the lattice links, and its transfer operator on them is in `YM/Slice/`:

* `Leaf G a n`: the spatial links of one time slice; `Thread G a n`: the temporal links leaving it;
* `repaint X u`: the gauge transformation of a slice by `u` (`YM/Slice/Mirror.lean`);
* `heat a β X Y = ∫ u, weight a β X Y u`: the transfer kernel, the temporal link integrated
  (`YM/Slice/Positive.lean`), positive for `β ≥ 0` (`step_positive`);
* `partition_seen`: `Z = closed (replicate n heat)`, the cyclic integral of `n` kernels
  (`YM/Slice/Calendar.lean`); `TimeKernel.learns`: traces of quadrature matrices converge to cyclic integrals.

This file states what that code implies for the holonomy mechanism.

## What is here

**Gauss's law.**

* `heat_eq_gauge_average`: `heat X Y = ∫ u, weight X (repaint Y u) 1`. The temporal link is the gauge
  transformation; integrating it averages the bare kernel over the gauge group. This is the holonomy integral.
* `heat_symm`, **`heat_repaint_left`**, **`heat_repaint_right`**: the kernel is symmetric and does not change when
  either slice is gauge transformed.
* `measurePreserving_repaint`: a gauge transformation preserves the measure on slices.
* `transfer β f X = ∫ Y, heat X Y · f Y`: the transfer operator on functions of the spatial links.
  **`transfer_repaint`**: its values are gauge invariant. **`transfer_comp_repaint`**: it does not see a gauge
  transformation of its argument.
* `gaugeAverage f Y = ∫ v, f (repaint Y v)`, `gaugeAverage_repaint` (it is gauge invariant),
  **`transfer_gaugeAverage`**: `transfer f = transfer (gaugeAverage f)` for continuous `f`, and
  **`transfer_eq_zero_of_gaugeAverage_eq_zero`**: a continuous function whose gauge average vanishes is annihilated.
  An open letter does not propagate; only its singlet part does.

**Finite spectra.**

* `trace_pow_eq_sum_eigenvalues`: for a Hermitian matrix, `Tr Aᴺ = Σ λ_iᴺ`.
* `exists_spectrum`: a positive semidefinite matrix with `Tr Aᴺ ≠ 0` for some `N > 0` is a `Spectrum`
  (`YMGap/TraceConcentration.lean`) with `Z N = Tr Aᴺ` for every `N`.
* `periodZ a β N`: the cyclic integral of `N` transfer kernels, the partition function of the torus with spatial
  side `n` and time period `N`. `periodZ_side`: at `N = n` it is the Wilson partition function.
* `quad_trace_tendsto`: for any continuous kernel, so for `heat`, the traces of the powers of the quadrature
  matrices converge to the cyclic integral, `periodZ`.
* **`slice_spectrum`**: for `β ≥ 0`, all fine enough quadrature matrices of `heat` are spectra with
  `Z N = Tr Aᴺ`. These are the spectra to which `TraceConcentration` and `HolonomyTrace` apply.
* **`periodZ_im`**, **`periodZ_nonneg`**, **`periodZ_double_le`**: for `β ≥ 0` and `N > 0` the partition function
  with time period `N` is real and nonnegative, and `Z(2N) ≤ Z(N)²`: the doubling defect
  `2 log Z(N) − log Z(2N)` of the Wilson theory in the time direction is nonnegative.

## What is not here

`HolonomyTrace.Dominated` for these spectra: a bound of `Z N` by the largest eigenvalue to the `N` times a confined
holonomy integral. That needs the count of gauge-invariant states (a character expansion of `heat`), which neither
the submission nor this file has. The submission's torus has one side length, so `periodZ a β N` for `N ≠ n` is a
cyclic integral here and is not identified with a Wilson measure on a torus of unequal sides (PLAN T6).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.SliceGaussLaw

open MeasureTheory Measure Filter Function
open YM YM.Lattice YM.Wilson YM.Slice YM.Slice.Time YM.TimeKernel YM.Analysis
open scoped Topology BigOperators ComplexOrder

variable {n : Side} {G : Gauge} (a : Axis)

/-! ### Gauss's law on the kernel -/

/-- **The transfer kernel is the gauge average of the bare kernel.** The temporal link acts on the later slice as
a gauge transformation, and `heat` integrates over it. -/
theorem heat_eq_gauge_average (β : ℝ) (X Y : Leaf G a n) :
    heat a β X Y = ∫ u, ((weight a β X (repaint a Y u) 1 : ℝ) : ℂ) ∂(threads n G a) := by
  unfold heat
  apply integral_congr_ae
  filter_upwards with u
  rw [weight_second a β X Y u]

/-- The transfer kernel is symmetric. -/
theorem heat_symm (β : ℝ) (X Y : Leaf G a n) : heat a β Y X = heat a β X Y := by
  unfold heat
  have hp : MeasurePreserving (Inv.inv : Thread G a n → Thread G a n) (threads n G a) (threads n G a) :=
    measurePreserving_pi _ _ fun _ : Row a n => G.preserve_inv
  rw [← hp.integral_comp (Homeomorph.inv (Thread G a n)).measurableEmbedding
    (fun u => ((weight a β X Y u : ℝ) : ℂ))]
  apply integral_congr_ae
  filter_upwards with u
  rw [weight_reflect a β Y X u]

/-- **Gauss's law, earlier slice**: the transfer kernel does not change under a gauge transformation of the
earlier slice. -/
theorem heat_repaint_left (β : ℝ) (X Y : Leaf G a n) (v : Thread G a n) :
    heat a β (repaint a X v) Y = heat a β X Y := by
  rw [heat_eq_gauge_average, heat_eq_gauge_average,
    ← integral_mul_left_eq_self (μ := threads n G a)
      (fun u => ((weight a β X (repaint a Y u) 1 : ℝ) : ℂ)) v⁻¹]
  apply integral_congr_ae
  filter_upwards with u
  rw [← together a β (repaint a X v) (repaint a Y u) v⁻¹]
  simp only [repaint_split, inv_mul_cancel, repaint_one]

/-- **Gauss's law, later slice.** -/
theorem heat_repaint_right (β : ℝ) (X Y : Leaf G a n) (v : Thread G a n) :
    heat a β X (repaint a Y v) = heat a β X Y :=
  (heat_symm a β (repaint a Y v) X).trans ((heat_repaint_left a β Y X v).trans (heat_symm a β X Y))

/-- A gauge transformation of a slice, as a homeomorphism. -/
def repaintHomeo (v : Thread G a n) : Leaf G a n ≃ₜ Leaf G a n :=
  Homeomorph.piCongrRight fun p : Tile a n =>
    (Homeomorph.mulLeft (v p.1)).trans (Homeomorph.mulRight (v (forward a p.1 p.2))⁻¹)

lemma repaintHomeo_apply (v : Thread G a n) (X : Leaf G a n) : repaintHomeo a v X = repaint a X v := rfl

/-- **A gauge transformation preserves the measure on slices.** -/
theorem measurePreserving_repaint (v : Thread G a n) :
    MeasurePreserving (fun X : Leaf G a n => repaint a X v) (trans n G a) (trans n G a) := by
  unfold YM.Slice.trans
  exact measurePreserving_pi _ _
    (f := fun (p : Tile a n) (x : G.El) => v p.1 * x * (v (forward a p.1 p.2))⁻¹)
    (fun p => (measurePreserving_mul_right G.probHaar _).comp (measurePreserving_mul_left G.probHaar _))

/-! ### The transfer operator -/

/-- The transfer operator on functions of the spatial links of a slice. -/
def transfer (β : ℝ) (f : Leaf G a n → ℂ) (X : Leaf G a n) : ℂ :=
  ∫ Y, heat a β X Y * f Y ∂(trans n G a)

/-- **The values of the transfer operator are gauge invariant.** -/
theorem transfer_repaint (β : ℝ) (f : Leaf G a n → ℂ) (X : Leaf G a n) (v : Thread G a n) :
    transfer a β f (repaint a X v) = transfer a β f X := by
  unfold transfer
  simp_rw [heat_repaint_left]

/-- **The transfer operator does not see a gauge transformation of its argument.** -/
theorem transfer_comp_repaint (β : ℝ) (f : Leaf G a n → ℂ) (v : Thread G a n) (X : Leaf G a n) :
    transfer a β (fun Y => f (repaint a Y v)) X = transfer a β f X := by
  unfold transfer
  have he : MeasurableEmbedding (fun X : Leaf G a n => repaint a X v) := by
    have h := (repaintHomeo a v).measurableEmbedding
    rwa [show (⇑(repaintHomeo a v) : Leaf G a n → Leaf G a n) = fun X => repaint a X v from
      funext (repaintHomeo_apply a v)] at h
  have h := (measurePreserving_repaint a v).integral_comp he (fun Y => heat a β X Y * f Y)
  simp only [heat_repaint_right] at h
  exact h

/-- The average of a function of a slice over the gauge group. -/
def gaugeAverage (f : Leaf G a n → ℂ) (Y : Leaf G a n) : ℂ :=
  ∫ v, f (repaint a Y v) ∂(threads n G a)

/-- The gauge average is gauge invariant. -/
theorem gaugeAverage_repaint (f : Leaf G a n → ℂ) (Y : Leaf G a n) (w : Thread G a n) :
    gaugeAverage a f (repaint a Y w) = gaugeAverage a f Y := by
  unfold gaugeAverage
  simp_rw [repaint_split]
  have hp : MeasurePreserving (fun v : Thread G a n => v * w) (threads n G a) (threads n G a) :=
    measurePreserving_pi _ _ (f := fun (x : Row a n) (g : G.El) => g * w x)
      fun x => measurePreserving_mul_right G.probHaar (w x)
  exact hp.integral_comp (Homeomorph.mulRight w).measurableEmbedding (fun v => f (repaint a Y v))

/-- **The transfer operator factors through the gauge average.** -/
theorem transfer_gaugeAverage (β : ℝ) (f : Leaf G a n → ℂ) (hf : Continuous f) (X : Leaf G a n) :
    transfer a β (gaugeAverage a f) X = transfer a β f X := by
  have hc : Continuous fun p : Leaf G a n × Thread G a n => heat a β X p.1 * f (repaint a p.1 p.2) :=
    ((heat_cont a β).comp (continuous_const.prodMk continuous_fst)).mul (hf.comp (repaint_cont a))
  have hi : Integrable (uncurry fun (Y : Leaf G a n) (v : Thread G a n) => heat a β X Y * f (repaint a Y v))
      ((trans n G a).prod (threads n G a)) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc transfer a β (gaugeAverage a f) X
      = ∫ Y, ∫ v, heat a β X Y * f (repaint a Y v) ∂(threads n G a) ∂(trans n G a) := by
        unfold transfer gaugeAverage
        simp_rw [← integral_const_mul]
    _ = ∫ v, ∫ Y, heat a β X Y * f (repaint a Y v) ∂(trans n G a) ∂(threads n G a) :=
        integral_integral_swap hi
    _ = ∫ _v : Thread G a n, transfer a β f X ∂(threads n G a) := by
        apply integral_congr_ae
        filter_upwards with v
        exact transfer_comp_repaint a β f v X
    _ = transfer a β f X := by simp

/-- **A function with no singlet part is annihilated by the transfer operator.** -/
theorem transfer_eq_zero_of_gaugeAverage_eq_zero (β : ℝ) (f : Leaf G a n → ℂ) (hf : Continuous f)
    (h : ∀ Y, gaugeAverage a f Y = 0) (X : Leaf G a n) : transfer a β f X = 0 := by
  rw [← transfer_gaugeAverage a β f hf X]
  unfold transfer
  simp [h]

/-! ### A positive semidefinite matrix is a spectrum -/

section FiniteSpectrum

open Matrix YangMills.TraceConcentration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The trace of a power of a Hermitian matrix is the power sum of its eigenvalues.** -/
theorem trace_pow_eq_sum_eigenvalues {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (N : ℕ) :
    (A ^ N).trace = ∑ i, ((hA.eigenvalues i ^ N : ℝ) : ℂ) := by
  have h := hA.spectral_theorem
  have hp : A ^ N = (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hA.eigenvectorUnitary)
      (diagonal (RCLike.ofReal ∘ hA.eigenvalues) ^ N) := by
    rw [map_pow, ← h]
  rw [hp, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul,
    Matrix.diagonal_pow, Matrix.trace_diagonal]
  simp

/-- **A positive semidefinite matrix with a nonzero trace of some positive power is a spectrum**: its
eigenvalues are nonnegative with a positive largest one, and `Z N = Tr Aᴺ`. -/
theorem exists_spectrum {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {N₀ : ℕ} (hN : 0 < N₀)
    (h0 : (A ^ N₀).trace ≠ 0) :
    ∃ S : Spectrum ι, S.lam = hA.isHermitian.eigenvalues ∧ ∀ N, ((S.Z N : ℝ) : ℂ) = (A ^ N).trace := by
  have hnn : ∀ i, 0 ≤ hA.isHermitian.eigenvalues i := hA.eigenvalues_nonneg
  have hne : ∃ i, hA.isHermitian.eigenvalues i ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    apply h0
    rw [trace_pow_eq_sum_eigenvalues hA.isHermitian]
    exact Finset.sum_eq_zero fun i _ => by rw [hcon i, zero_pow hN.ne']; simp
  obtain ⟨j, hj⟩ := hne
  obtain ⟨t, -, ht⟩ := Finset.exists_max_image Finset.univ hA.isHermitian.eigenvalues ⟨j, Finset.mem_univ j⟩
  refine ⟨⟨hA.isHermitian.eigenvalues, hnn, t, ?_, fun i => ht i (Finset.mem_univ i)⟩, rfl, fun N => ?_⟩
  · exact lt_of_lt_of_le (lt_of_le_of_ne (hnn j) (Ne.symm hj)) (ht j (Finset.mem_univ j))
  · rw [trace_pow_eq_sum_eigenvalues hA.isHermitian]
    simp [Spectrum.Z]

end FiniteSpectrum

/-! ### Cyclic integrals of a positive kernel as limits of finite spectra -/

section Kernel

open YangMills.TraceConcentration

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  [MetricSpace X] [BorelSpace X] [CompactSpace X] [SecondCountableTopology X]

/-- The power sum of the eigenvalues of the `k`-th quadrature matrix of a positive kernel. -/
def quadZ (T : K X) (h : NNKernel T) (k N : ℕ) : ℝ :=
  ∑ i, (safe μ (Quad.shrink X k) T h).isHermitian.eigenvalues i ^ N

omit [IsFiniteMeasure μ] [SecondCountableTopology X] in
lemma quadZ_eq (T : K X) (h : NNKernel T) (k N : ℕ) :
    ((quadZ μ T h k N : ℝ) : ℂ) = ((sample μ (Quad.shrink X k) T) ^ N).trace := by
  rw [trace_pow_eq_sum_eigenvalues (safe μ (Quad.shrink X k) T h).isHermitian]
  simp [quadZ]

omit [IsFiniteMeasure μ] [SecondCountableTopology X] in
lemma quadZ_nonneg (T : K X) (h : NNKernel T) (k N : ℕ) : 0 ≤ quadZ μ T h k N :=
  Finset.sum_nonneg fun i _ => pow_nonneg ((safe μ (Quad.shrink X k) T h).eigenvalues_nonneg i) N

omit [IsFiniteMeasure μ] [SecondCountableTopology X] in
/-- `Z(2N) ≤ Z(N)²` for the eigenvalues of one quadrature matrix. -/
lemma quadZ_double_le (T : K X) (h : NNKernel T) (k N : ℕ) :
    quadZ μ T h k (2 * N) ≤ quadZ μ T h k N ^ 2 := by
  have hs := sum_sq_le_sq_sum Finset.univ
    (fun i => (safe μ (Quad.shrink X k) T h).isHermitian.eigenvalues i ^ N)
    (fun i _ => pow_nonneg ((safe μ (Quad.shrink X k) T h).eigenvalues_nonneg i) N)
  refine le_trans (le_of_eq ?_) hs
  unfold quadZ
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, pow_mul]

/-- The traces of the powers of the quadrature matrices converge to the cyclic integral. -/
theorem quad_trace_tendsto (T : K X) (hT : Continuous (uncurry T)) {N : ℕ} (hN : 0 < N) :
    Tendsto (fun k => ((sample μ (Quad.shrink X k) T) ^ N).trace) atTop
      (𝓝 (closed μ (List.replicate N T))) := by
  have h := learns μ (List.replicate N T) (by simp [hN.ne'])
    (fun i hi => (List.mem_replicate.mp hi).2 ▸ hT)
  simpa only [List.map_replicate, List.prod_replicate] using h

/-- The cyclic integral of `N` copies of a positive kernel is real. -/
theorem closed_replicate_im (T : K X) (h : NNKernel T) (hT : Continuous (uncurry T)) {N : ℕ}
    (hN : 0 < N) : (closed μ (List.replicate N T)).im = 0 := by
  have ht := (Complex.continuous_im.tendsto _).comp (quad_trace_tendsto μ T hT hN)
  refine tendsto_nhds_unique ht ?_
  have he : (Complex.im ∘ fun k => ((sample μ (Quad.shrink X k) T) ^ N).trace) = fun _ => (0 : ℝ) := by
    funext k
    simp [← quadZ_eq μ T h k N]
  rw [he]
  exact tendsto_const_nhds

/-- The eigenvalue power sums of the quadrature matrices converge to the cyclic integral. -/
theorem quadZ_tendsto (T : K X) (h : NNKernel T) (hT : Continuous (uncurry T)) {N : ℕ} (hN : 0 < N) :
    Tendsto (fun k => quadZ μ T h k N) atTop (𝓝 (closed μ (List.replicate N T)).re) := by
  have ht := (Complex.continuous_re.tendsto _).comp (quad_trace_tendsto μ T hT hN)
  have he : (Complex.re ∘ fun k => ((sample μ (Quad.shrink X k) T) ^ N).trace) =
      fun k => quadZ μ T h k N := by
    funext k
    simp [← quadZ_eq μ T h k N]
  rwa [he] at ht

/-- The cyclic integral of `N` copies of a positive kernel is nonnegative. -/
theorem closed_replicate_nonneg (T : K X) (h : NNKernel T) (hT : Continuous (uncurry T)) {N : ℕ}
    (hN : 0 < N) : 0 ≤ (closed μ (List.replicate N T)).re :=
  ge_of_tendsto' (quadZ_tendsto μ T h hT hN) fun k => quadZ_nonneg μ T h k N

/-- **Doubling the period**: `Z(2N) ≤ Z(N)²` for the cyclic integrals of a positive kernel. -/
theorem closed_replicate_double_le (T : K X) (h : NNKernel T) (hT : Continuous (uncurry T)) {N : ℕ}
    (hN : 0 < N) :
    (closed μ (List.replicate (2 * N) T)).re ≤ (closed μ (List.replicate N T)).re ^ 2 :=
  le_of_tendsto_of_tendsto' (quadZ_tendsto μ T h hT (by omega)) ((quadZ_tendsto μ T h hT hN).pow 2)
    fun k => quadZ_double_le μ T h k N

/-- **All fine enough quadrature matrices of a positive kernel with a nonzero cyclic integral are spectra.** -/
theorem eventually_spectrum (T : K X) (h : NNKernel T) (hT : Continuous (uncurry T)) {N₀ : ℕ}
    (hN₀ : 0 < N₀) (hZ : closed μ (List.replicate N₀ T) ≠ 0) :
    ∀ᶠ k in atTop, ∃ S : Spectrum (Fin (Quad.shrink X k).size), ∀ N, S.Z N = quadZ μ T h k N := by
  filter_upwards [(quad_trace_tendsto μ T hT hN₀).eventually_ne hZ] with k hk
  obtain ⟨S, hS, -⟩ := exists_spectrum (safe μ (Quad.shrink X k) T h) hN₀ hk
  exact ⟨S, fun N => by simp [Spectrum.Z, quadZ, hS]⟩

end Kernel

/-! ### The Wilson transfer kernel -/

section Wilson

open YangMills.TraceConcentration
open scoped Matrix.Norms.Frobenius

/-- The cyclic integral of `N` transfer kernels: the partition function with time period `N` over the spatial
torus of side `n`. -/
def periodZ (β : ℝ) (N : ℕ) : ℂ := closed (trans n G a) (List.replicate N (heat (G := G) (n := n) a β))

/-- At time period `n` it is the Wilson partition function of the torus of side `n`. -/
theorem periodZ_side (β : ℝ) : periodZ (G := G) (n := n) a β n.val = (partition G n β : ℂ) :=
  partition_seen (a := a) β

private lemma heat_possible (β : ℝ) : Continuous (uncurry (heat (G := G) (n := n) a β)) := heat_cont a β

/-- **The partition function with time period `N` is real.** -/
theorem periodZ_im (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) : (periodZ (G := G) (n := n) a β N).im = 0 := by
  letI : @BorelSpace (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := instBorelSpaceLeaf _
  letI : @SecondCountableTopology (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace := instSecondCountableTopologyLeaf _
  letI : @CompactSpace (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (Leaf G a n))
  exact closed_replicate_im (trans n G a) _ (step_positive a hβ) (heat_possible a β) hN

/-- **The partition function with time period `N` is nonnegative.** -/
theorem periodZ_nonneg (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) :
    0 ≤ (periodZ (G := G) (n := n) a β N).re := by
  letI : @BorelSpace (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := instBorelSpaceLeaf _
  letI : @SecondCountableTopology (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace := instSecondCountableTopologyLeaf _
  letI : @CompactSpace (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (Leaf G a n))
  exact closed_replicate_nonneg (trans n G a) _ (step_positive a hβ) (heat_possible a β) hN

/-- **Doubling the time period**: `Z(2N) ≤ Z(N)²` for the Wilson partition functions with time periods `N` and
`2N`. The doubling defect `2 log Z(N) − log Z(2N)` in the time direction is nonnegative. -/
theorem periodZ_double_le (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) :
    (periodZ (G := G) (n := n) a β (2 * N)).re ≤ (periodZ (G := G) (n := n) a β N).re ^ 2 := by
  letI : @BorelSpace (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := instBorelSpaceLeaf _
  letI : @SecondCountableTopology (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace := instSecondCountableTopologyLeaf _
  letI : @CompactSpace (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (Leaf G a n))
  exact closed_replicate_double_le (trans n G a) _ (step_positive a hβ) (heat_possible a β) hN

/-- **The Wilson partition functions are limits of finite spectra.** For `β ≥ 0` there are finite spectra `S k`
(the eigenvalues of quadrature matrices of the transfer kernel) with `(S k).Z N → Z(N)` for every time period
`N > 0`, where `Z(n)` is the Wilson partition function of the torus of side `n`. -/
theorem slice_spectrum (β : ℝ) (hβ : 0 ≤ β) :
    ∃ (d : ℕ → ℕ) (S : ∀ k, Spectrum (Fin (d k))), ∀ N, 0 < N →
      Tendsto (fun k => (S k).Z N) atTop (𝓝 (periodZ (G := G) (n := n) a β N).re) := by
  letI : @BorelSpace (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := instBorelSpaceLeaf _
  letI : @SecondCountableTopology (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace := instSecondCountableTopologyLeaf _
  letI : @CompactSpace (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (Leaf G a n))
  have hpos := step_positive a (G := G) (n := n) hβ
  have hZ : closed (trans n G a) (List.replicate n.val (heat (G := G) (n := n) a β)) ≠ 0 := by
    rw [partition_seen (a := a) β]
    exact_mod_cast (partition_pos (G := G) (n := n) β).ne'
  obtain ⟨K₀, hK⟩ := eventually_atTop.mp
    (eventually_spectrum (trans n G a) _ hpos (heat_possible a β) n.pos hZ)
  choose S hS using fun k : ℕ => hK (k + K₀) (Nat.le_add_left _ _)
  refine ⟨_, S, fun N hN => ?_⟩
  simp_rw [hS]
  exact (tendsto_add_atTop_iff_nat K₀).mpr (quadZ_tendsto (trans n G a) _ hpos (heat_possible a β) hN)

end Wilson

end YangMills.SliceGaussLaw
