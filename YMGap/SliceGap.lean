import Mathlib
import YMGap.SliceGaussLaw

/-!
# A gap in the time direction for the Wilson transfer kernel at small `β` (2026-11-16)

`YMGap/SliceGaussLaw.lean` shows that the Wilson partition functions with time period `N` over the spatial torus
of side `n` (`periodZ a β N`) are limits of the `Z N` of finite spectra, the eigenvalues of quadrature matrices of
the submission's transfer kernel `heat`. This file proves the first case in which those spectra have a gap, with no
hypothesis on the theory.

## The argument

One time step costs at most `E = 2·#(spatial plaquettes of a slice) + 2·#(spatial links of a slice)`
(`stepEnergy`): the potential of a slice and the transition between two slices are sums of plaquette prices, each
in `[0, 2]`. So for `β ≥ 0` the transfer kernel is real and pointwise between `e^{−βE}` and `1`.

A quadrature matrix `A` of a kernel with values in `[c, C]` against a probability measure has
`Tr Aᴺ = Σ_p w_p · (a product of N kernel values)` with weights `w_p ≥ 0` of total `1`
(`TimeKernel.measureWeight`), hence `cᴺ ≤ Tr Aᴺ ≤ Cᴺ`. For a spectrum this is `Z 1 ≤ C` and `c² ≤ Z 2`, so its
doubling defect at period one is `p 1 = 2 log Z 1 − log Z 2 ≤ 2 log (C/c) = 2βE`, and
`Spectrum.ratio_pow_le` (`YMGap/TraceConcentration.lean`) turns a defect `≤ 1/4` into a gap.

## What is here

* `mass_sum`, `trace_pow_succ`, **`quadZ_mem`**: `cᴺ ≤ Tr Aᴺ ≤ Cᴺ` for every quadrature matrix of a real kernel
  with values in `[c, C]`, `N ≥ 1`. **`closed_replicate_bounds`**: the same for the cyclic integrals.
* `Spectrum.p_one_le`, `Spectrum.gap_of_bounds`: a spectrum with `Z 1 ≤ C`, `c² ≤ Z 2` has `p 1 ≤ 2(log C − log c)`;
  if that is at most `1/4`, every other eigenvalue is at most `4(log C − log c)` times the largest.
* `stepEnergy`, `potential_mem`, `transition_mem`, `weight_le_one`, `exp_le_weight`, `heatR`, `heat_eq_heatR`,
  `heatR_le_one`, `exp_le_heatR`: the Wilson transfer kernel is real, in `[e^{−βE}, 1]`.
* **`periodZ_bounds`**: `e^{−βEN} ≤ Z(N) ≤ 1` for the Wilson partition functions with time period `N ≥ 1`.
* **`periodZ_defect_one`**: `Z(1)² ≤ e^{2βE} Z(2)`: the doubling defect of the Wilson theory at time period one is at
  most `2βE`.
* **`slice_spectrum_gap`**: for `β ≥ 0` with `8βE ≤ 1` there are finite spectra `S k` with `(S k).Z N → Z(N)` for
  every `N ≥ 1`, each with every other eigenvalue at most `4βE` times its largest.

## What this is not

The bound depends on the box through `E`, which grows like the spatial volume `n³`. It is the strong-coupling gap
of one finite box at `β ≲ 1/(8E)`, in the time direction, for the quadrature spectra; it is not uniform in the
volume, says nothing at the couplings of the continuum limit, and is not a step on `wordLossContraction`. It is the
first instance where the trace route's hypothesis (a small doubling defect) is proved for the Wilson kernel itself.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.SliceGap

open MeasureTheory Measure Filter Function
open YM YM.Lattice YM.Wilson YM.Slice YM.Slice.Time YM.TimeKernel YM.Analysis
open YangMills.SliceGaussLaw YangMills.TraceConcentration
open scoped Topology BigOperators ComplexOrder

/-! ### Traces of quadrature matrices of a bounded real kernel -/

section Kernel

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- The masses of a quadrature of a probability measure sum to one. -/
lemma mass_sum (Q : Quad X) : ∑ i, Q.mass μ i = 1 := by
  have h := Q.count μ (fun _ : X => (1 : ℝ))
  simpa using h.symm

omit [IsProbabilityMeasure μ] in
/-- The trace of a power of a quadrature matrix is a weighted sum of cyclic products of kernel values. -/
lemma trace_pow_succ (Q : Quad X) (T : K X) (m : ℕ) :
    ((sample μ Q T) ^ (m + 1)).trace =
      ∑ p : Fin (m + 1) → Fin Q.size,
        (∏ j, Q.mass μ (p j)) • cycle (fun _ : Fin (m + 1) => T) (Q.tag ∘ p) := by
  rw [← measureWeight μ Q m (fun _ => T)]
  simp [Holder.combine, List.ofFn_const, pow_succ']

omit [MeasurableSpace X] in
lemma cycle_real {N : ℕ} (T : K X) (t : X → X → ℝ) (ht : ∀ x y, T x y = (t x y : ℂ)) (q : Fin N → X) :
    cycle (fun _ : Fin N => T) q = ((∏ i, t (q i) (q (finRotate N i)) : ℝ) : ℂ) := by
  simp [cycle, ht]

variable [MetricSpace X] [BorelSpace X] [CompactSpace X] [SecondCountableTopology X]

omit [SecondCountableTopology X] in
/-- **`cᴺ ≤ Tr Aᴺ ≤ Cᴺ`** for every quadrature matrix of a real kernel with values in `[c, C]`, against a
probability measure. -/
theorem quadZ_mem (T : K X) (h : NNKernel T) (t : X → X → ℝ) (ht : ∀ x y, T x y = (t x y : ℂ))
    {c C : ℝ} (h0 : 0 ≤ c) (hc : ∀ x y, c ≤ t x y) (hC : ∀ x y, t x y ≤ C) (k m : ℕ) :
    c ^ (m + 1) ≤ quadZ μ T h k (m + 1) ∧ quadZ μ T h k (m + 1) ≤ C ^ (m + 1) := by
  have hq : quadZ μ T h k (m + 1) =
      ∑ p : Fin (m + 1) → Fin (Quad.shrink X k).size, (∏ j, (Quad.shrink X k).mass μ (p j)) *
        ∏ i, t ((Quad.shrink X k).tag (p i)) ((Quad.shrink X k).tag (p (finRotate _ i))) := by
    have h1 := quadZ_eq μ T h k (m + 1)
    rw [trace_pow_succ μ (Quad.shrink X k) T m] at h1
    simp_rw [cycle_real T t ht] at h1
    simp only [Complex.real_smul, Function.comp_apply] at h1
    exact_mod_cast h1
  have hw : ∑ p : Fin (m + 1) → Fin (Quad.shrink X k).size, ∏ j, (Quad.shrink X k).mass μ (p j) = 1 := by
    rw [← Fintype.prod_sum]
    simp [mass_sum μ (Quad.shrink X k)]
  have hw0 : ∀ p : Fin (m + 1) → Fin (Quad.shrink X k).size, 0 ≤ ∏ j, (Quad.shrink X k).mass μ (p j) :=
    fun p => Finset.prod_nonneg fun j _ => (Quad.shrink X k).mass_nonneg μ _
  have hlo : ∀ q : Fin (m + 1) → X, c ^ (m + 1) ≤ ∏ i, t (q i) (q (finRotate _ i)) := fun q => by
    have hp := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin (m + 1)))) (f := fun _ => c)
      (g := fun i => t (q i) (q (finRotate _ i))) (fun _ _ => h0) (fun i _ => hc _ _)
    simpa using hp
  have hhi : ∀ q : Fin (m + 1) → X, ∏ i, t (q i) (q (finRotate _ i)) ≤ C ^ (m + 1) := fun q => by
    have hp := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin (m + 1))))
      (f := fun i => t (q i) (q (finRotate _ i))) (g := fun _ => C)
      (fun i _ => h0.trans (hc _ _)) (fun i _ => hC _ _)
    simpa using hp
  constructor
  · calc c ^ (m + 1)
        = ∑ p : Fin (m + 1) → Fin (Quad.shrink X k).size,
            (∏ j, (Quad.shrink X k).mass μ (p j)) * c ^ (m + 1) := by rw [← Finset.sum_mul, hw, one_mul]
      _ ≤ quadZ μ T h k (m + 1) := by
          rw [hq]
          exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hlo _) (hw0 p)
  · calc quadZ μ T h k (m + 1)
        ≤ ∑ p : Fin (m + 1) → Fin (Quad.shrink X k).size,
            (∏ j, (Quad.shrink X k).mass μ (p j)) * C ^ (m + 1) := by
          rw [hq]
          exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hhi _) (hw0 p)
      _ = C ^ (m + 1) := by rw [← Finset.sum_mul, hw, one_mul]

/-- **`cᴺ ≤ Z(N) ≤ Cᴺ`** for the cyclic integrals of a positive real kernel with values in `[c, C]`. -/
theorem closed_replicate_bounds (T : K X) (h : NNKernel T) (hT : Continuous (uncurry T))
    (t : X → X → ℝ) (ht : ∀ x y, T x y = (t x y : ℂ)) {c C : ℝ} (h0 : 0 ≤ c)
    (hc : ∀ x y, c ≤ t x y) (hC : ∀ x y, t x y ≤ C) (m : ℕ) :
    c ^ (m + 1) ≤ (closed μ (List.replicate (m + 1) T)).re ∧
      (closed μ (List.replicate (m + 1) T)).re ≤ C ^ (m + 1) :=
  ⟨ge_of_tendsto' (quadZ_tendsto μ T h hT (Nat.succ_pos m))
      fun k => (quadZ_mem μ T h t ht h0 hc hC k m).1,
    le_of_tendsto' (quadZ_tendsto μ T h hT (Nat.succ_pos m))
      fun k => (quadZ_mem μ T h t ht h0 hc hC k m).2⟩

end Kernel

/-! ### A spectrum with bounded first two traces has a gap -/

section Spectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Spectrum ι)

omit [DecidableEq ι] in
/-- The doubling defect at period one is at most `2 (log C − log c)` when `Z 1 ≤ C` and `c² ≤ Z 2`. -/
theorem p_one_le {c C : ℝ} (hc : 0 < c) (h1 : S.Z 1 ≤ C) (h2 : c ^ 2 ≤ S.Z 2) :
    S.p 1 ≤ 2 * (Real.log C - Real.log c) := by
  have hl1 : Real.log (S.Z 1) ≤ Real.log C := Real.log_le_log (S.Z_pos 1) h1
  have hl2 : 2 * Real.log c ≤ Real.log (S.Z 2) := by
    have h := Real.log_le_log (pow_pos hc 2) h2
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  unfold Spectrum.p
  rw [show 2 * 1 = 2 from rfl]
  linarith

/-- **Every other eigenvalue is at most `4 (log C − log c)` times the largest**, when `Z 1 ≤ C`, `c² ≤ Z 2` and
`2 (log C − log c) ≤ 1/4`. -/
theorem gap_of_bounds {c C : ℝ} (hc : 0 < c) (h1 : S.Z 1 ≤ C) (h2 : c ^ 2 ≤ S.Z 2)
    (hsmall : 2 * (Real.log C - Real.log c) ≤ 1 / 4) (j : ι) (hj : j ≠ S.top) :
    S.lam j ≤ 4 * (Real.log C - Real.log c) * S.lam S.top := by
  have hp := p_one_le S hc h1 h2
  have hr := S.ratio_pow_le 1 (hp.trans hsmall) j hj
  rw [pow_one, div_le_iff₀ S.top_pos] at hr
  nlinarith [S.top_pos]

end Spectrum

/-! ### The Wilson transfer kernel is real, between `e^{−βE}` and `1` -/

section Wilson

variable {n : Side} {G : Gauge} (a : Axis)

/-- A bound on the energy of one time step: two for every spatial plaquette of a slice and two for every
spatial link of a slice (the plaquettes joining it to the next slice). -/
def stepEnergy (a : Axis) (n : Side) : ℝ :=
  2 * Fintype.card (SmallFace a n) + 2 * Fintype.card (Tile a n)

lemma potential_mem (X : Leaf G a n) :
    0 ≤ potential a X ∧ potential a X ≤ 2 * Fintype.card (SmallFace a n) := by
  unfold potential
  refine ⟨Finset.sum_nonneg fun i _ => (G.price_range _).1, ?_⟩
  calc ∑ i, G.price (smallLoop a X i) ≤ ∑ _i : SmallFace a n, (2 : ℝ) :=
        Finset.sum_le_sum fun i _ => (G.price_range _).2
    _ = 2 * Fintype.card (SmallFace a n) := by simp [mul_comm]

lemma transition_mem (X Y : Leaf G a n) (u : Thread G a n) :
    0 ≤ transition a X Y u ∧ transition a X Y u ≤ 2 * Fintype.card (Tile a n) := by
  unfold transition
  refine ⟨Finset.sum_nonneg fun i _ => (G.price_range _).1, ?_⟩
  calc ∑ v, G.price (connect a X Y u v) ≤ ∑ _i : Tile a n, (2 : ℝ) :=
        Finset.sum_le_sum fun i _ => (G.price_range _).2
    _ = 2 * Fintype.card (Tile a n) := by simp [mul_comm]

lemma weight_eq_exp (β : ℝ) (X Y : Leaf G a n) (u : Thread G a n) :
    Slice.weight a β X Y u =
      Real.exp (-β * potential a X / 2 + -β * transition a X Y u + -β * potential a Y / 2) := by
  rw [YM.Slice.weight, evenPart, evenPart, Real.exp_add, Real.exp_add]

lemma weight_le_one {β : ℝ} (hβ : 0 ≤ β) (X Y : Leaf G a n) (u : Thread G a n) : Slice.weight a β X Y u ≤ 1 := by
  rw [weight_eq_exp, Real.exp_le_one_iff]
  have h1 := mul_nonneg hβ (potential_mem a X).1
  have h2 := mul_nonneg hβ (transition_mem a X Y u).1
  have h3 := mul_nonneg hβ (potential_mem a Y).1
  linarith

lemma exp_le_weight {β : ℝ} (hβ : 0 ≤ β) (X Y : Leaf G a n) (u : Thread G a n) :
    Real.exp (-β * stepEnergy a n) ≤ Slice.weight a β X Y u := by
  rw [weight_eq_exp, Real.exp_le_exp]
  have h1 := mul_le_mul_of_nonneg_left (potential_mem a X).2 hβ
  have h2 := mul_le_mul_of_nonneg_left (transition_mem a X Y u).2 hβ
  have h3 := mul_le_mul_of_nonneg_left (potential_mem a Y).2 hβ
  unfold stepEnergy
  linarith

/-- The transfer kernel as a real number. -/
def heatR (β : ℝ) (X Y : Leaf G a n) : ℝ := ∫ u, Slice.weight a β X Y u ∂(threads n G a)

lemma heat_eq_heatR (β : ℝ) (X Y : Leaf G a n) : heat a β X Y = (heatR a β X Y : ℂ) := by
  unfold heat heatR
  exact integral_ofReal

private lemma weight_integrable (β : ℝ) (X Y : Leaf G a n) :
    Integrable (fun u => Slice.weight a β X Y u) (threads n G a) := by
  have hc : Continuous fun u : Thread G a n => Slice.weight a β X Y u := by fun_prop
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  exact hc

lemma heatR_le_one {β : ℝ} (hβ : 0 ≤ β) (X Y : Leaf G a n) : heatR a β X Y ≤ 1 := by
  have h := integral_mono (weight_integrable a β X Y) (integrable_const (1 : ℝ))
    (fun u => weight_le_one a hβ X Y u)
  simpa [heatR] using h

lemma exp_le_heatR {β : ℝ} (hβ : 0 ≤ β) (X Y : Leaf G a n) :
    Real.exp (-β * stepEnergy a n) ≤ heatR a β X Y := by
  have h := integral_mono (integrable_const (Real.exp (-β * stepEnergy a n))) (weight_integrable a β X Y)
    (fun u => exp_le_weight a hβ X Y u)
  simpa [heatR] using h

/-! ### The Wilson partition functions and the gap of the slice spectra -/

private lemma heat_possible (β : ℝ) : Continuous (uncurry (heat (G := G) (n := n) a β)) := heat_cont a β

open scoped Matrix.Norms.Frobenius in
/-- **`e^{−βEN} ≤ Z(N) ≤ 1`** for the Wilson partition functions with time period `N = m + 1`. -/
theorem periodZ_bounds (β : ℝ) (hβ : 0 ≤ β) (m : ℕ) :
    Real.exp (-β * stepEnergy a n) ^ (m + 1) ≤ (periodZ (G := G) (n := n) a β (m + 1)).re ∧
      (periodZ (G := G) (n := n) a β (m + 1)).re ≤ 1 := by
  letI : @BorelSpace (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := instBorelSpaceLeaf _
  letI : @SecondCountableTopology (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace := instSecondCountableTopologyLeaf _
  letI : @CompactSpace (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (Leaf G a n))
  have h := closed_replicate_bounds (trans n G a) _ (step_positive a hβ) (heat_possible a β)
    (heatR a β) (heat_eq_heatR a β) (Real.exp_pos _).le (exp_le_heatR a hβ) (heatR_le_one a hβ) m
  rw [one_pow] at h
  exact h

/-- **The doubling defect of the Wilson theory at time period one is at most `2βE`**: `Z(1)² ≤ e^{2βE} Z(2)`. -/
theorem periodZ_defect_one (β : ℝ) (hβ : 0 ≤ β) :
    (periodZ (G := G) (n := n) a β 1).re ^ 2 ≤
      Real.exp (2 * β * stepEnergy a n) * (periodZ (G := G) (n := n) a β 2).re := by
  have h1 := periodZ_bounds (G := G) (n := n) a β hβ 0
  have h2 := (periodZ_bounds (G := G) (n := n) a β hβ 1).1
  simp only [zero_add, pow_one] at h1
  rw [show 1 + 1 = 2 from rfl, ← Real.exp_nat_mul] at h2
  have h0 : 0 ≤ (periodZ (G := G) (n := n) a β 1).re := (Real.exp_pos _).le.trans h1.1
  have hsq : (periodZ (G := G) (n := n) a β 1).re ^ 2 ≤ 1 := by nlinarith [h1.2]
  have hone : Real.exp (2 * β * stepEnergy a n) * Real.exp (((2 : ℕ) : ℝ) * (-β * stepEnergy a n)) = 1 := by
    rw [← Real.exp_add]
    simp
    ring
  calc (periodZ (G := G) (n := n) a β 1).re ^ 2 ≤ 1 := hsq
    _ = Real.exp (2 * β * stepEnergy a n) * Real.exp (((2 : ℕ) : ℝ) * (-β * stepEnergy a n)) := hone.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le

open scoped Matrix.Norms.Frobenius in
/-- **A gap in the time direction at small `β`.** For `β ≥ 0` with `8βE ≤ 1`, the Wilson partition functions
with time period `N ≥ 1` are limits of the `Z N` of finite spectra, each of which has every other eigenvalue at
most `4βE` times its largest. -/
theorem slice_spectrum_gap (β : ℝ) (hβ : 0 ≤ β) (hsmall : 8 * β * stepEnergy a n ≤ 1) :
    ∃ (d : ℕ → ℕ) (S : ∀ k, Spectrum (Fin (d k))),
      (∀ N, 0 < N → Tendsto (fun k => (S k).Z N) atTop (𝓝 (periodZ (G := G) (n := n) a β N).re)) ∧
      ∀ k (j : Fin (d k)), j ≠ (S k).top →
        (S k).lam j ≤ 4 * β * stepEnergy a n * (S k).lam (S k).top := by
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
  refine ⟨_, S, fun N hN => ?_, fun k j hj => ?_⟩
  · simp_rw [hS]
    exact (tendsto_add_atTop_iff_nat K₀).mpr (quadZ_tendsto (trans n G a) _ hpos (heat_possible a β) hN)
  · have hb := fun m => quadZ_mem (trans n G a) _ hpos (heatR a β) (heat_eq_heatR a β) (Real.exp_pos _).le
      (exp_le_heatR a hβ) (heatR_le_one a hβ) (k + K₀) m
    have h1 : (S k).Z 1 ≤ 1 := by rw [hS]; simpa using (hb 0).2
    have h2 : Real.exp (-β * stepEnergy a n) ^ 2 ≤ (S k).Z 2 := by rw [hS]; exact (hb 1).1
    have hlog : Real.log 1 - Real.log (Real.exp (-β * stepEnergy a n)) = β * stepEnergy a n := by
      rw [Real.log_one, Real.log_exp]; ring
    have hg := gap_of_bounds (S k) (Real.exp_pos _) h1 h2 (by rw [hlog]; linarith) j hj
    rw [hlog] at hg
    linarith

end Wilson

end YangMills.SliceGap
