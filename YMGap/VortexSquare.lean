import YMGap.FluxCost

/-!
# The vortex deficit squares when the period doubles (2026-11-18)

Tom, 2026-11-18: "okay keep going to close vortex area"; "doesn't lee yang deal with this".

## What is here

The electric flux sectors of `FluxSectors` are traces of their own positive kernels (`FluxCost.closed_sector`,
`sector_nn`), so each squares when the period doubles. Summed over the excited sectors:

* **`excited_double_le`**: `Σ_{e≠0} Z_e(2P) ≤ (Σ_{e≠0} Z_e(P))²`, for any positive kernel with the twists as
  symmetries; **`excited_share_double_le`**: the excited share squares up to `Z(P)²/Z(2P)`, the exponential of the
  time defect.
* On their slice: `periodDeficit`, the vortex deficit `Φ(n; P)` of the torus of spatial side `n` and time period
  `P`; **`periodDeficit_double_le`**: `Φ(n; 2P) ≤ Φ(n; P)² · Z(n; P)²/Z(n; 2P)` at every `β ≥ 0`, every central `z`
  of finite order, every sheet; **`periodDeficit_side`**: at `P = n` it is `TomboulisYaffe.vortexDeficit`;
  **`periodDeficit_cubic_double_le`**: `Φ(n; 2n) ≤ Φ(n)² e^{2 log Z(n) − log Z(n; 2n)}`.

This is the time half of an area exponent: doubling the extent of the cross-section `(i, time)` in time squares the
deficit, at the price of the time defect, which the start of line A makes small.

## What it does not do, and what `VortexArea` still needs

* The `i` half. The sheet lies in the plane `(i, time)` and the twisted partition functions are symmetric in the two,
  so doubling the `i` side would square the deficit the same way; it needs the 't Hooft twist and its flux sectors on
  tori with four different periods (`TorusLattice` has the tori, not the twist; `FluxSectors` works on cubic slices).
* The sheet's own extent (`j`, `k`). Positivity gives only the lower bound there (the deficit grows with the sheet),
  so the iteration has to hold `j`, `k` at the final size and pay with defects that grow with the sheet's area.
* Nothing here is specific to a nonabelian group, and any proof of `VortexArea` must be: for `U(1)` in four
  dimensions at weak coupling the Wilson loops have a perimeter law, so by `WilsonAreaLaw.wilson_le_vortexDeficit`
  the deficit cannot fall with the area. Here the nonabelian input enters only through the defects.

## Lee–Yang, in Ruelle time (Tom: "doesn't lee yang deal with this"; "no lee yang is stated wrong with ruele time")

A first version of this paragraph took Lee–Yang in the fugacity of the flux polynomial `Σ_e Z_e λ^e` and concluded
that it points away from confinement. Tom: that is the wrong statement. In this folder Lee–Yang is in Ruelle time
(`ZeroPair`: time `t = log x`, a pair `x^β`, `x^{1−β}`): the vacuum is the pole pair `β = 1`, and every other pair is
on the line `β = ½` exactly when the bound of Ramanujan holds (`HalfStepFamily.ramanujan_iff_onLine`, a theorem at level
167 for the primes below 100). The pair is the two horizons of the hole (`KerrOrbits`, `SurfaceGravity`), the
ergosurfaces touch at the imaginary angle `½ log q` (`HorizonFlip.ergo_touch`), and that angle is the gap between the
block `q, 1` and the curve `2√q` (`BlockAndCurve`). On the torus a flux is a word of links: the Polyakov loop of a
representation of nonzero `N`-ality hops between the classes with its letter (`ClassHolonomy.holonomyStep_polyakov`,
`holonomyStep_contracts`), and a sheet of `A` plaquettes carries the area letter `(ℓ⁴)^A`
(`PlaquetteAngle.areaLetter`). In that language `VortexArea` is the area letter on the sheet of the twist; the bridge
from their lattice to the class model is the open input of the class doors (`ClassClock`), not built here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.VortexSquare

open MeasureTheory Filter Function
open YM YM.TimeKernel YM.Analysis
open YangMills.FluxSectors YangMills.SliceGaussLaw YangMills.FluxCost
open scoped Topology BigOperators ComplexOrder

/-! ## On a positive kernel with the twists as symmetries -/

section Kernel

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]
  [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ] {q : ℕ} [NeZero q]
  (ρ : Twists μ q) (T : K X)

/-- **The excited sectors** at the period `N + 1`: `Σ_{e ≠ 0} Z_e`, the trace over the states with electric flux. -/
def excited (N : ℕ) : ℝ := ∑ e ∈ Finset.univ.erase (0 : ZMod q), (flux ρ T N e).re

variable {ρ T}

lemma flux_re_nonneg (h : Invariant ρ T) (hN : NNKernel T) (hT : Continuous (uncurry T)) (N : ℕ) (e : ZMod q) :
    0 ≤ (flux ρ T N e).re := by
  rw [← closed_sector h hT N e]
  exact closed_replicate_nonneg μ _ (sector_nn h hN e) (sector_cont hT e) (Nat.succ_pos N)

lemma excited_nonneg (h : Invariant ρ T) (hN : NNKernel T) (hT : Continuous (uncurry T)) (N : ℕ) :
    0 ≤ excited ρ T N :=
  Finset.sum_nonneg fun e _ => flux_re_nonneg h hN hT N e

/-- **Each sector squares when the period doubles**: `Z_e(2(N + 1)) ≤ Z_e(N + 1)²`. -/
lemma flux_double_le (h : Invariant ρ T) (hN : NNKernel T) (hT : Continuous (uncurry T)) (N : ℕ) (e : ZMod q) :
    (flux ρ T (2 * N + 1) e).re ≤ (flux ρ T N e).re ^ 2 := by
  have h1 := closed_replicate_double_le μ _ (sector_nn h hN e) (sector_cont hT e) (Nat.succ_pos N)
  rw [closed_sector h hT N e, show 2 * (N + 1) = 2 * N + 1 + 1 by ring, closed_sector h hT (2 * N + 1) e] at h1
  exact h1

/-- **The excited sectors square when the period doubles**: `Σ_{e≠0} Z_e(2(N+1)) ≤ (Σ_{e≠0} Z_e(N+1))²`. -/
theorem excited_double_le (h : Invariant ρ T) (hN : NNKernel T) (hT : Continuous (uncurry T)) (N : ℕ) :
    excited ρ T (2 * N + 1) ≤ excited ρ T N ^ 2 :=
  (Finset.sum_le_sum fun e _ => flux_double_le h hN hT N e).trans
    (Finset.sum_sq_le_sq_sum_of_nonneg fun e _ => flux_re_nonneg h hN hT N e)

/-- The trace is the excited sectors plus the sector with no flux. -/
lemma closed_eq_excited_add (N : ℕ) :
    (closed μ (List.replicate (N + 1) T)).re = excited ρ T N + (flux ρ T N 0).re := by
  rw [closed_eq_sum_flux (ρ := ρ), Complex.re_sum, excited, Finset.sum_erase_add _ _ (Finset.mem_univ _)]

/-- **The excited share squares, up to the time defect**: with `Z(P)` the trace at the period `P`,
`(Σ_{e≠0} Z_e / Z)(2P) ≤ (Σ_{e≠0} Z_e / Z)(P)² · Z(P)² / Z(2P)`, `P = N + 1`. -/
theorem excited_share_double_le (h : Invariant ρ T) (hN : NNKernel T) (hT : Continuous (uncurry T)) (N : ℕ)
    (hZ2 : 0 < (closed μ (List.replicate (2 * (N + 1)) T)).re) :
    excited ρ T (2 * N + 1) / (closed μ (List.replicate (2 * (N + 1)) T)).re
      ≤ (excited ρ T N / (closed μ (List.replicate (N + 1) T)).re) ^ 2
        * ((closed μ (List.replicate (N + 1) T)).re ^ 2 / (closed μ (List.replicate (2 * (N + 1)) T)).re) := by
  have hZ1 : 0 < (closed μ (List.replicate (N + 1) T)).re := by
    have h2 := closed_replicate_double_le μ T hN hT (Nat.succ_pos N)
    rcases (closed_replicate_nonneg μ T hN hT (Nat.succ_pos N)).lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0] at h2
      linarith
  have e : (excited ρ T N / (closed μ (List.replicate (N + 1) T)).re) ^ 2
      * ((closed μ (List.replicate (N + 1) T)).re ^ 2 / (closed μ (List.replicate (2 * (N + 1)) T)).re)
      = excited ρ T N ^ 2 / (closed μ (List.replicate (2 * (N + 1)) T)).re := by
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_right (excited_double_le h hN hT N) hZ2.le

end Kernel

/-! ## On their slice: the vortex deficit of the torus of side `n` and period `P` -/

section Wilson

open YM.Lattice YM.Wilson YM.Slice
open YangMills.TomboulisYaffe
open scoped Matrix.Norms.Frobenius

variable {G : Gauge} {n : Side} {q : ℕ} [NeZero q]

/-- **The vortex deficit of the torus with spatial side `n` and time period `N + 1`**: the share of the excited flux
sectors, `Σ_{e≠0} Z_e(N + 1) / Z(n; N + 1)`, for the centre twist on the sheet `xᵢ = s`. -/
def periodDeficit (β : ℝ) {z : G.El} (hzq : z ^ q = 1) (i : Flat YM.timeAxis) (s : Per n) (N : ℕ) : ℝ :=
  (∑ e ∈ Finset.univ.erase (0 : ZMod q),
      (flux (centreTwists YM.timeAxis hzq i s) (heat YM.timeAxis β) N e).re)
    / (periodZ (G := G) (n := n) YM.timeAxis β (N + 1)).re

/-- **The vortex deficit squares when the period doubles, up to the time defect**:
`Φ(n; 2P) ≤ Φ(n; P)² · Z(n; P)² / Z(n; 2P)`, `P = N + 1`, at every `β ≥ 0`, for every central `z` with `z^q = 1`
and every sheet. -/
theorem periodDeficit_double_le {β : ℝ} (hβ : 0 ≤ β) {z : G.El} (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (i : Flat YM.timeAxis) (s : Per n) (N : ℕ) :
    periodDeficit (G := G) (n := n) β hzq i s (2 * N + 1)
      ≤ periodDeficit (G := G) (n := n) β hzq i s N ^ 2
        * ((periodZ (G := G) (n := n) YM.timeAxis β (N + 1)).re ^ 2
          / (periodZ (G := G) (n := n) YM.timeAxis β (2 * (N + 1))).re) := by
  letI : @BorelSpace (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := instBorelSpaceLeaf _
  letI : @SecondCountableTopology (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace := instSecondCountableTopologyLeaf _
  letI : @CompactSpace (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (Leaf G YM.timeAxis n))
  set ρ := centreTwists YM.timeAxis hzq i s with hρ
  have hinv : Invariant ρ (heat YM.timeAxis β) := by
    intro k X Y
    rw [hρ, centreTwists_act, centreTwists_act]
    exact heat_sheet (pow_central hz k.val) i s β X Y
  have hZ2 : 0 < (closed (trans n G YM.timeAxis) (List.replicate (2 * (N + 1)) (heat YM.timeAxis β))).re :=
    SliceDoubling.periodZ_pos YM.timeAxis β hβ (by omega)
  have h := excited_share_double_le hinv (step_positive YM.timeAxis hβ) (heat_cont YM.timeAxis β) N hZ2
  unfold periodDeficit
  rw [show 2 * N + 1 + 1 = 2 * (N + 1) by ring]
  exact h

/-- **At the cubic period it is their vortex deficit**: `Φ(n; n) = TomboulisYaffe.vortexDeficit`. -/
theorem periodDeficit_side (β : ℝ) {z : G.El} (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (i : Flat YM.timeAxis) (s : Per n) {N : ℕ} (hN : (n : ℕ) = N + 1) :
    periodDeficit (G := G) (n := n) β hzq i s N = vortexDeficit (q := q) (G := G) (n := n) YM.timeAxis β z i s := by
  letI : @BorelSpace (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := instBorelSpaceLeaf _
  letI : @SecondCountableTopology (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace := instSecondCountableTopologyLeaf _
  letI : @CompactSpace (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (Leaf G YM.timeAxis n))
  set ρ := centreTwists YM.timeAxis hzq i s with hρ
  have hZ : (periodZ (G := G) (n := n) YM.timeAxis β (N + 1)).re = partition G n β := by
    have h1 := periodZ_side (G := G) (n := n) YM.timeAxis β
    rw [hN] at h1
    rw [h1, Complex.ofReal_re]
  have hsum : (periodZ (G := G) (n := n) YM.timeAxis β (N + 1)).re
      = (∑ e ∈ Finset.univ.erase (0 : ZMod q), (flux ρ (heat YM.timeAxis β) N e).re)
        + (flux ρ (heat YM.timeAxis β) N 0).re := by
    rw [periodZ, closed_eq_sum_flux (ρ := ρ), Complex.re_sum, Finset.sum_erase_add _ _ (Finset.mem_univ _)]
    rfl
  have h0 : (flux ρ (heat YM.timeAxis β) N 0).re = noFluxZ (q := q) (G := G) (n := n) β z i s := by
    unfold flux noFluxZ
    have hk : ∀ k : ZMod q, twTrace (trans n G YM.timeAxis) (heat YM.timeAxis β) (ρ.act k) N
        = (twistZ (G := G) (n := n) (sheetTwist YM.timeAxis (z ^ k.val) i s) β : ℂ) :=
      fun k => (twistZ_eq_twTrace YM.timeAxis β hz hzq i s k hN).symm
    simp_rw [hk, mul_zero, neg_zero, AddChar.map_zero_eq_one, one_mul]
    rw [show ((q : ℂ)⁻¹) = (((q : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, Complex.re_sum]
    simp
  have hZpos := partition_pos (G := G) (n := n) β
  rw [YangMills.FluxCost.vortexDeficit_eq, periodDeficit, ← hρ]
  rw [hZ] at hsum
  rw [hZ, eq_sub_iff_add_eq, ← add_div, ← h0, ← hsum, div_self hZpos.ne']

/-- **On the cubic torus, doubling the period squares the vortex deficit, up to the time defect**:
`Φ(n; 2n) ≤ Φ(n)² · e^{2 log Z(n) − log Z(n; 2n)}`. -/
theorem periodDeficit_cubic_double_le {β : ℝ} (hβ : 0 ≤ β) {z : G.El} (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (i : Flat YM.timeAxis) (s : Per n) {N : ℕ} (hN : (n : ℕ) = N + 1) :
    periodDeficit (G := G) (n := n) β hzq i s (2 * N + 1)
      ≤ vortexDeficit (q := q) (G := G) (n := n) YM.timeAxis β z i s ^ 2
        * Real.exp (2 * Real.log (partition G n β)
          - Real.log (periodZ (G := G) (n := n) YM.timeAxis β (2 * (n : ℕ))).re) := by
  have h := periodDeficit_double_le hβ hz hzq i s N
  rw [periodDeficit_side β hz hzq i s hN] at h
  have hZ : (periodZ (G := G) (n := n) YM.timeAxis β (N + 1)).re = partition G n β := by
    have h1 := periodZ_side (G := G) (n := n) YM.timeAxis β
    rw [hN] at h1
    rw [h1, Complex.ofReal_re]
  have hZ2 := SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ (N := 2 * (N + 1)) (by omega)
  have hZpos := partition_pos (G := G) (n := n) β
  rw [hZ] at h
  have hZ2' : 0 < (periodZ (G := G) (n := n) YM.timeAxis β (2 * (n : ℕ))).re := by rw [hN]; exact hZ2
  have hexp : Real.exp (2 * Real.log (partition G n β)
        - Real.log (periodZ (G := G) (n := n) YM.timeAxis β (2 * (n : ℕ))).re)
      = partition G n β ^ 2 / (periodZ (G := G) (n := n) YM.timeAxis β (2 * (n : ℕ))).re := by
    rw [Real.exp_sub, Real.exp_log hZ2', show 2 * Real.log (partition G n β) = Real.log (partition G n β ^ 2) by
      rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
  rw [hexp, hN]
  exact h

end Wilson

end YangMills.VortexSquare
