import Mathlib
import YMGap.SliceGap

/-!
# The doubling defect of the Wilson partition functions (2026-11-16)

`YMGap/TraceConcentration.lean` proves, for a finite spectrum, that the defect of doubling the period
`p n = 2 log Z n − log Z (2n)` squares when the period is doubled, once it is at most `1/4`
(`Spectrum.p_double_le`). `YMGap/SliceGaussLaw.lean` shows that the Wilson partition functions with time period
`N` over the spatial torus of side `n` (`periodZ a β N`) are limits of the `Z N` of finite spectra, and
`YMGap/SliceGap.lean` bounds them and their defect at period one by `2βE` (`E = stepEnergy a n`).

This file carries the doubling inequality to the limit, so that it is a statement about the Wilson partition
functions themselves, with no approximating spectrum in it.

## What is here

* **`closed_defect_double_le`**: for the cyclic integrals `Z(N)` of a positive continuous kernel, all positive: if
  `2 log Z(N) − log Z(2N) < 1/4` then `2 log Z(2N) − log Z(4N) ≤ 4 (2 log Z(N) − log Z(2N))²`.
* `defect a β N = 2 log Z(N) − log Z(2N)` for the Wilson partition functions; `periodZ_pos`, `defect_nonneg`,
  `defect_one_le` (`defect 1 ≤ 2βE`).
* **`defect_double_le`**: if `defect N < 1/4` then `defect (2N) ≤ 4 (defect N)²`.
* **`defect_pow_two_le`**: for `β ≥ 0` with `8βE < 1`, `defect (2^j) ≤ (8βE)^(2^j) / 4` for every `j`: the defect at
  time periods `1, 2, 4, 8, …` decreases doubly exponentially.
* **`periodZ_pow_two_ge`**: in terms of the partition functions,
  `exp(−(8βE)^(2^j)/4) · Z(2^j)² ≤ Z(2^(j+1)) ≤ Z(2^j)²`. The trace concentrates on the vacuum.

## What this is not

The hypothesis `8βE < 1` is the strong coupling of one finite box (`E` grows like the spatial volume). Nothing here
is uniform in the volume, and none of it is a step on `wordLossContraction`. It is the doubling criterion's
recursion (`YMGap/TraceDoubling.lean`), in the time direction, proved for the Wilson theory at one box.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.SliceDoubling

open MeasureTheory Measure Filter Function
open YM YM.Lattice YM.Wilson YM.Slice YM.Slice.Time YM.TimeKernel YM.Analysis
open YangMills.SliceGaussLaw YangMills.SliceGap YangMills.TraceConcentration
open scoped Topology BigOperators ComplexOrder

/-! ### The doubling inequality for cyclic integrals of a positive kernel -/

section Kernel

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  [MetricSpace X] [BorelSpace X] [CompactSpace X] [SecondCountableTopology X]

/-- **The defect squares when the period is doubled**, for the cyclic integrals of a positive kernel: the limit
of `Spectrum.p_double_le` along the quadrature spectra. -/
theorem closed_defect_double_le (T : K X) (h : NNKernel T) (hT : Continuous (uncurry T))
    (hpos : ∀ M, 0 < M → 0 < (closed μ (List.replicate M T)).re) {N : ℕ} (hN : 0 < N)
    (hP : 2 * Real.log (closed μ (List.replicate N T)).re -
      Real.log (closed μ (List.replicate (2 * N) T)).re < 1 / 4) :
    2 * Real.log (closed μ (List.replicate (2 * N) T)).re -
        Real.log (closed μ (List.replicate (2 * (2 * N)) T)).re ≤
      4 * (2 * Real.log (closed μ (List.replicate N T)).re -
        Real.log (closed μ (List.replicate (2 * N) T)).re) ^ 2 := by
  have hne : closed μ (List.replicate N T) ≠ 0 := fun h0 => by
    have := hpos N hN
    rw [h0] at this
    simp at this
  have hS := eventually_spectrum μ T h hT hN hne
  have hl : ∀ M, 0 < M → Tendsto (fun k => Real.log (quadZ μ T h k M)) atTop
      (𝓝 (Real.log (closed μ (List.replicate M T)).re)) :=
    fun M hM => (quadZ_tendsto μ T h hT hM).log (hpos M hM).ne'
  have hpN := ((hl N hN).const_mul 2).sub (hl (2 * N) (by omega))
  have hp2N := ((hl (2 * N) (by omega)).const_mul 2).sub (hl (2 * (2 * N)) (by omega))
  have hev := hpN.eventually (gt_mem_nhds hP)
  refine le_of_tendsto_of_tendsto hp2N ((hpN.pow 2).const_mul 4) ?_
  filter_upwards [hS, hev] with k hSk hk
  obtain ⟨S, hZ⟩ := hSk
  have hd := S.p_double_le N (by unfold Spectrum.p; rw [hZ, hZ]; exact hk.le)
  unfold Spectrum.p at hd
  simp only [hZ] at hd
  exact hd

end Kernel

/-! ### The Wilson partition functions -/

section Wilson

variable {n : Side} {G : Gauge} (a : Axis)

/-- The defect of doubling the time period of the Wilson partition function. -/
def defect (β : ℝ) (N : ℕ) : ℝ :=
  2 * Real.log (periodZ (G := G) (n := n) a β N).re - Real.log (periodZ (G := G) (n := n) a β (2 * N)).re

/-- The Wilson partition function with time period `N ≥ 1` is positive. -/
theorem periodZ_pos (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) :
    0 < (periodZ (G := G) (n := n) a β N).re := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  exact (pow_pos (Real.exp_pos _) _).trans_le (periodZ_bounds a β hβ m).1

/-- The defect is nonnegative. -/
theorem defect_nonneg (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) : 0 ≤ defect (G := G) (n := n) a β N := by
  have h := Real.log_le_log (periodZ_pos (G := G) (n := n) a β hβ (show 0 < 2 * N by omega))
    (periodZ_double_le (G := G) (n := n) a β hβ hN)
  rw [Real.log_pow, Nat.cast_ofNat] at h
  unfold defect
  linarith

/-- **The defect at time period one is at most `2βE`.** -/
theorem defect_one_le (β : ℝ) (hβ : 0 ≤ β) :
    defect (G := G) (n := n) a β 1 ≤ 2 * β * stepEnergy a n := by
  have h1 := periodZ_pos (G := G) (n := n) a β hβ (show 0 < 1 by omega)
  have h2 := periodZ_pos (G := G) (n := n) a β hβ (show 0 < 2 by omega)
  have h := Real.log_le_log (pow_pos h1 2) (periodZ_defect_one (G := G) (n := n) a β hβ)
  rw [Real.log_pow, Nat.cast_ofNat, Real.log_mul (Real.exp_pos _).ne' h2.ne', Real.log_exp] at h
  unfold defect
  rw [show 2 * 1 = 2 from rfl]
  linarith

private lemma heat_possible (β : ℝ) : Continuous (uncurry (heat (G := G) (n := n) a β)) := heat_cont a β

open scoped Matrix.Norms.Frobenius in
/-- **The defect of the Wilson partition functions squares when the time period is doubled**, once it is below
`1/4`. -/
theorem defect_double_le (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N)
    (h : defect (G := G) (n := n) a β N < 1 / 4) :
    defect (G := G) (n := n) a β (2 * N) ≤ 4 * defect (G := G) (n := n) a β N ^ 2 := by
  letI : @BorelSpace (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := instBorelSpaceLeaf _
  letI : @SecondCountableTopology (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace := instSecondCountableTopologyLeaf _
  letI : @CompactSpace (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (Leaf G a n))
  exact closed_defect_double_le (trans n G a) _ (step_positive a hβ) (heat_possible a β)
    (fun M hM => periodZ_pos (G := G) (n := n) a β hβ hM) hN h

lemma stepEnergy_nonneg : 0 ≤ stepEnergy a n := by
  unfold stepEnergy
  positivity

/-- **The defect at time periods `1, 2, 4, 8, …` decreases doubly exponentially** at small `β`:
`defect (2^j) ≤ (8βE)^(2^j) / 4`. -/
theorem defect_pow_two_le (β : ℝ) (hβ : 0 ≤ β) (hsmall : 8 * β * stepEnergy a n < 1) (j : ℕ) :
    defect (G := G) (n := n) a β (2 ^ j) ≤ (8 * β * stepEnergy a n) ^ (2 ^ j) / 4 := by
  have hr0 : 0 ≤ 8 * β * stepEnergy a n := by
    have := stepEnergy_nonneg (n := n) a
    positivity
  induction j with
  | zero =>
    have h := defect_one_le (G := G) (n := n) a β hβ
    simp only [pow_zero, pow_one]
    linarith
  | succ j ih =>
    have hlt : (8 * β * stepEnergy a n) ^ (2 ^ j) < 1 := pow_lt_one₀ hr0 hsmall (by positivity)
    have h0 := defect_nonneg (G := G) (n := n) a β hβ (show 0 < 2 ^ j by positivity)
    have hd := defect_double_le (G := G) (n := n) a β hβ (show 0 < 2 ^ j by positivity) (by linarith)
    have hsq : defect (G := G) (n := n) a β (2 ^ j) ^ 2 ≤ ((8 * β * stepEnergy a n) ^ (2 ^ j) / 4) ^ 2 :=
      pow_le_pow_left₀ h0 ih 2
    rw [pow_succ', pow_mul']
    calc defect (G := G) (n := n) a β (2 * 2 ^ j) ≤ 4 * defect (G := G) (n := n) a β (2 ^ j) ^ 2 := hd
      _ ≤ 4 * ((8 * β * stepEnergy a n) ^ (2 ^ j) / 4) ^ 2 := by linarith
      _ = ((8 * β * stepEnergy a n) ^ (2 ^ j)) ^ 2 / 4 := by ring

/-- **The trace concentrates on the vacuum**: at small `β`, doubling the time period `2^j` squares the Wilson
partition function up to a factor `exp(−(8βE)^(2^j)/4)`. -/
theorem periodZ_pow_two_ge (β : ℝ) (hβ : 0 ≤ β) (hsmall : 8 * β * stepEnergy a n < 1) (j : ℕ) :
    Real.exp (-((8 * β * stepEnergy a n) ^ (2 ^ j) / 4)) * (periodZ (G := G) (n := n) a β (2 ^ j)).re ^ 2 ≤
        (periodZ (G := G) (n := n) a β (2 ^ (j + 1))).re ∧
      (periodZ (G := G) (n := n) a β (2 ^ (j + 1))).re ≤ (periodZ (G := G) (n := n) a β (2 ^ j)).re ^ 2 := by
  have hj : 0 < 2 ^ j := by positivity
  have h1 := periodZ_pos (G := G) (n := n) a β hβ hj
  have h2 := periodZ_pos (G := G) (n := n) a β hβ (show 0 < 2 * 2 ^ j by positivity)
  have hd := defect_pow_two_le (G := G) (n := n) a β hβ hsmall j
  rw [show 2 ^ (j + 1) = 2 * 2 ^ j from pow_succ' 2 j]
  refine ⟨?_, periodZ_double_le (G := G) (n := n) a β hβ hj⟩
  unfold defect at hd
  have hlog : -((8 * β * stepEnergy a n) ^ (2 ^ j) / 4) +
      Real.log ((periodZ (G := G) (n := n) a β (2 ^ j)).re ^ 2) ≤
      Real.log (periodZ (G := G) (n := n) a β (2 * 2 ^ j)).re := by
    rw [Real.log_pow, Nat.cast_ofNat]
    linarith
  have he := Real.exp_le_exp.mpr hlog
  rwa [Real.exp_add, Real.exp_log (pow_pos h1 2), Real.exp_log h2] at he

end Wilson

end YangMills.SliceDoubling
