import YMGap.SlabTwist

/-!
# The ratio in every sector from the sectors' time defects (2026-11-19)

## Where this comes from

Tom, 2026-11-19: "Yes, start them" (the sector spectra, the input left by `SlabTwist`). The input
`SlabTwist.TwistSpectraGap` asks two things in every joint flux sector of their kernel: the ratio of the spectrum and
the vanishing of the excited part of the pairs. Line A gets its ratio from a time defect
(`CubicRoute.sliceRatio_of_defect`, `PeriodRate.sliceRatio_of_rate`) by the spectral core
`TraceConcentration.Spectrum.ratio_pow_le` (`p(M) ≤ 1/4` gives `(λ_i/λ_top)^M ≤ 2p(M)`). Each sector has its own
spectrum, whose traces tend to the sector's partition function at every period, so the same core gives the ratio in
each sector from that sector's own time defect: the ratio half of the input becomes a statement about the partition
functions of the sectors, the arena where `TwistKept` and `DualStart` work.

## What is here

* **`SectorQuad.ratio_of_defect`**: for quadrature data by sectors, if the traces of `H_eᴹ` and `H_e²ᴹ` tend to
  `Z₁, Z₂ > 0` with `4(2 log Z₁ − log Z₂) ≤ ε < 1`, then eventually every non-top eigenvalue of the sector's spectrum
  is at most `ε^{1/M}` times the sector's top.
* `traces_kernelSectorQuad`: the traces of the sector matrices tend to the sector partition functions
  `closed (T_e, …, T_e)`. `sectorDefect`: the time defect of a sector, `2 log Z_e(M) − log Z_e(2M)`.
* **`kernelSectorQuad_ratio`**: the ratio in every sector from the sectors' time defects.
* `brickSectorDefect`, **`brickSumRep_ratio`**: on their kernel, for the transfer form by sectors of a slab
  observable.
* `TwistDefectGap q z i j l C o` (open): the time defect of every joint sector of `heat` at the torus's own period at
  most `e^{−ΔP}` (with positive sector partition functions), and the excited part as in `TwistSpectraGap`.
  **`twistSpectraGap_of_defect`**; door **`jointExistenceWithGap_of_twistDefect`** (`FamilyTwistDefectGap`).
* `SectorSum.unitSpec` now puts the placeholder's other states at `0` (ratio `0`), so that a sector of trace `0` does
  not break the ratio.

## Not here

* **The excited part in every sector.** Line A gets it through the chessboard (`ChessRoute`, `ChessThermal`:
  `chessDefect`, `quadThermal`) from the time defect at the own period; the excited share at the remaining period of
  the pairs (four units of time) does not vanish by itself, so a bound by the sector's time defect alone does not do.
  That chain is not redone by sectors here.
* **The sectors' time defects at `SO(3) × ℤ/2`.** They should split as `SO(3) ⊕ 1₄`'s time defect plus the `ℤ/2`
  sector's (the product of `TwistProduct`, at general periods), the latter a cluster expansion with characters
  (`DualStart` is the doubling defect of the sector `e = 0`, not its time defect).

## On the route (2026-11-19)

The ratio (`brickSumRep_ratio`, `SectorQuad.ratio_of_defect`) is used by the route. The door here
(`FamilyTwistDefectGap`) is valid but not the route, for the reason given in `SlabTwist` (its excited clause is stated
for every invariant slab). The route is `QuarterTwist.jointExistenceWithGap_of_sectorDefect`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.SectorRatio

open Matrix Filter MeasureTheory Function
open YM YM.Slice YM.Slice.Time YM.TimeKernel YM.Analysis YM.Wilson YM.Lattice
open YangMills.TimeDefectRoute YangMills.TransferTrace YangMills.SliceGaussLaw YangMills.TraceConcentration
open YangMills.FluxSectors YangMills.FluxCost YangMills.JointFlux YangMills.SectorKernel YangMills.SectorSum
open YangMills.SectorBrick YangMills.BrickPairs
open scoped Topology ComplexOrder Matrix.Norms.Frobenius

/-! ## The ratio of one sector from its time defect -/

/-- **The ratio of a sector from its time defect.** -/
theorem _root_.YangMills.SectorSum.SectorQuad.ratio_of_defect {N k : ℕ} {P0 P1 P2 : ℝ} (Q : SectorQuad N k P0 P1 P2)
    (e : Fin N) {M : ℕ} (hM : 0 < M) {Z₁ Z₂ : ℝ}
    (h1 : Tendsto (fun j => (trace (Q.H e j ^ M)).re) atTop (𝓝 Z₁))
    (h2 : Tendsto (fun j => (trace (Q.H e j ^ (2 * M))).re) atTop (𝓝 Z₂)) (hZ₁ : 0 < Z₁) (hZ₂ : 0 < Z₂)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 4 * (2 * Real.log Z₁ - Real.log Z₂) ≤ ε) :
    ∀ᶠ j in atTop, ∀ i, i ≠ (Q.specE e j).top →
      (Q.specE e j).lam i / (Q.specE e j).lam (Q.specE e j).top ≤ Real.exp (Real.log ε / M) := by
  -- eventually the sector's matrix has positive trace, so its spectrum is `specOf`
  have hev : ∀ᶠ j in atTop, 0 < (trace (Q.H e j ^ M)).re := h1.eventually (lt_mem_nhds hZ₁)
  have htr : ∀ᶠ j in atTop, 0 < (trace (Q.H e j)).re := by
    filter_upwards [hev] with j hj
    by_contra hneg
    have h0 := eq_zero_of_trace (Q.psd e j) hneg
    rw [h0, zero_pow hM.ne'] at hj
    simp at hj
  have hZ : ∀ᶠ j in atTop, ∀ L : ℕ, (Q.specE e j).Z L = (trace (Q.H e j ^ L)).re := by
    filter_upwards [htr] with j hj L
    have hS : Q.specE e j = specOf (Q.H e j) (Q.psd e j) hj := by unfold SectorQuad.specE; rw [dif_pos hj]
    rw [hS, specOf_Z]
  have hp : Tendsto (fun j => (Q.specE e j).p M) atTop (𝓝 (2 * Real.log Z₁ - Real.log Z₂)) := by
    have hlim := ((h1.log hZ₁.ne').const_mul 2).sub (h2.log hZ₂.ne')
    refine hlim.congr' ?_
    filter_upwards [hZ] with j hj
    unfold Spectrum.p
    rw [hj M, hj (2 * M)]
  have hlim : 2 * Real.log Z₁ - Real.log Z₂ < min (1 / 4) (ε / 2) := lt_min (by linarith) (by linarith)
  filter_upwards [hp.eventually (gt_mem_nhds hlim)] with j hj i hi
  have hj4 : (Q.specE e j).p M ≤ 1 / 4 := le_trans hj.le (min_le_left _ _)
  have hj2 : (Q.specE e j).p M < ε / 2 := lt_of_lt_of_le hj (min_le_right _ _)
  have hr := (Q.specE e j).ratio_pow_le M hj4 i hi
  have hx0 : 0 ≤ (Q.specE e j).lam i / (Q.specE e j).lam (Q.specE e j).top :=
    div_nonneg ((Q.specE e j).nonneg i) (Q.specE e j).top_pos.le
  have h1' : ((Q.specE e j).lam i / (Q.specE e j).lam (Q.specE e j).top) ^ M ≤ ε := by linarith
  have hexp : Real.exp (Real.log ε / M) ^ M = ε := by
    rw [← Real.exp_nat_mul]
    have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have e' : (M : ℝ) * (Real.log ε / M) = Real.log ε := by field_simp
    rw [e', Real.exp_log hε0]
  rw [← hexp] at h1'
  exact (pow_le_pow_iff_left₀ hx0 (Real.exp_pos _).le hM.ne').mp h1'

/-! ## On any compact space -/

section Kernel

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  [MetricSpace X] [BorelSpace X] [CompactSpace X] [SecondCountableTopology X] {q : ℕ} [NeZero q]
  (ρ₀ ρ₁ ρ₂ : Twists μ q)

/-- **The time defect of one joint sector**: `2 log Z_e(M) − log Z_e(2M)`, `Z_e(L)` the cyclic integral of `L` copies
of the sector kernel. -/
def sectorDefect (T : K X) (e : ZMod q × ZMod q × ZMod q) (M : ℕ) : ℝ :=
  2 * Real.log (closed μ (List.replicate M (jointKernel ρ₀ ρ₁ ρ₂ T e))).re
    - Real.log (closed μ (List.replicate (2 * M) (jointKernel ρ₀ ρ₁ ρ₂ T e))).re

/-- The traces of the sector matrices of `kernelSectorQuad` tend to the sector partition functions. -/
theorem traces_kernelSectorQuad {T P : K X} (hTr : Triple ρ₀ ρ₁ ρ₂ T) (hP₀ : Invariant ρ₀ P)
    (hP₁ : Invariant ρ₁ P) (hP₂ : Invariant ρ₂ P) (hP : Continuous (uncurry P)) (hZ1 : 0 < (closed μ [T]).re)
    {Z : ℝ} (hZ : 0 < Z) (k R : ℕ) {m0 m1 m2 : ℂ}
    (h0 : closed μ (op P :: (List.replicate 0 T ++ P :: List.replicate (R + 2 * k) T)) = (Z : ℂ) * m0)
    (h1 : closed μ (op P :: (List.replicate k T ++ P :: List.replicate (R + k) T)) = (Z : ℂ) * m1)
    (h2 : closed μ (op P :: (List.replicate (2 * k) T ++ P :: List.replicate R T)) = (Z : ℂ) * m2)
    (e : Fin (Fintype.card (ZMod q × ZMod q × ZMod q))) {L : ℕ} (hL : 0 < L) :
    Tendsto (fun j => (trace ((kernelSectorQuad μ ρ₀ ρ₁ ρ₂ hTr hP₀ hP₁ hP₂ hP hZ1 hZ k R h0 h1 h2).H e j ^ L)).re)
      atTop (𝓝 (closed μ (List.replicate L (jointKernel ρ₀ ρ₁ ρ₂ T (sectorOf q e)))).re) :=
  (tendsto_add_atTop_iff_nat _).mpr ((Complex.continuous_re.tendsto _).comp
    (quad_trace_tendsto μ _ (hTr.cont_joint (sectorOf q e)) hL))

/-- **The ratio in every sector from the sectors' time defects.** -/
theorem kernelSectorQuad_ratio {T P : K X} (hTr : Triple ρ₀ ρ₁ ρ₂ T) (hP₀ : Invariant ρ₀ P)
    (hP₁ : Invariant ρ₁ P) (hP₂ : Invariant ρ₂ P) (hP : Continuous (uncurry P)) (hZ1 : 0 < (closed μ [T]).re)
    {Z : ℝ} (hZ : 0 < Z) (k R : ℕ) {m0 m1 m2 : ℂ}
    (h0 : closed μ (op P :: (List.replicate 0 T ++ P :: List.replicate (R + 2 * k) T)) = (Z : ℂ) * m0)
    (h1 : closed μ (op P :: (List.replicate k T ++ P :: List.replicate (R + k) T)) = (Z : ℂ) * m1)
    (h2 : closed μ (op P :: (List.replicate (2 * k) T ++ P :: List.replicate R T)) = (Z : ℂ) * m2)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hpos : ∀ e, 0 < (closed μ (List.replicate M (jointKernel ρ₀ ρ₁ ρ₂ T e))).re ∧
      0 < (closed μ (List.replicate (2 * M) (jointKernel ρ₀ ρ₁ ρ₂ T e))).re)
    (hδ : ∀ e, 4 * sectorDefect μ ρ₀ ρ₁ ρ₂ T e M ≤ ε) :
    ∀ᶠ j in atTop, ∀ e i, i ≠ ((kernelSectorQuad μ ρ₀ ρ₁ ρ₂ hTr hP₀ hP₁ hP₂ hP hZ1 hZ k R h0 h1 h2).specE e j).top →
      ((kernelSectorQuad μ ρ₀ ρ₁ ρ₂ hTr hP₀ hP₁ hP₂ hP hZ1 hZ k R h0 h1 h2).specE e j).lam i
        / ((kernelSectorQuad μ ρ₀ ρ₁ ρ₂ hTr hP₀ hP₁ hP₂ hP hZ1 hZ k R h0 h1 h2).specE e j).lam
          ((kernelSectorQuad μ ρ₀ ρ₁ ρ₂ hTr hP₀ hP₁ hP₂ hP hZ1 hZ k R h0 h1 h2).specE e j).top
        ≤ Real.exp (Real.log ε / M) := by
  refine eventually_all.mpr fun e => ?_
  exact SectorQuad.ratio_of_defect _ e hM
    (traces_kernelSectorQuad μ ρ₀ ρ₁ ρ₂ hTr hP₀ hP₁ hP₂ hP hZ1 hZ k R h0 h1 h2 e hM)
    (traces_kernelSectorQuad μ ρ₀ ρ₁ ρ₂ hTr hP₀ hP₁ hP₂ hP hZ1 hZ k R h0 h1 h2 e (by omega))
    (hpos _).1 (hpos _).2 hε0 hε1 (hδ _)

end Kernel

/-! ## On their kernel -/

section Wilson

variable {G : YM.Gauge} {n : YM.Lattice.Side} {q : ℕ} [NeZero q] {z : G.El}

/-- The time defect of a joint sector of their kernel, the centre twists on the sheets at `s` of three spatial
directions. -/
def brickSectorDefect (β : ℝ) (hzq : z ^ q = 1) (i j l : Flat YM.timeAxis) (s : Per n)
    (e : ZMod q × ZMod q × ZMod q) (M : ℕ) : ℝ :=
  letI : @BorelSpace (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := instBorelSpaceLeaf _
  letI : @SecondCountableTopology (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace := instSecondCountableTopologyLeaf _
  letI : @CompactSpace (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (Leaf G YM.timeAxis n))
  sectorDefect (trans n G YM.timeAxis) (centreTwists YM.timeAxis hzq i s) (centreTwists YM.timeAxis hzq j s)
    (centreTwists YM.timeAxis hzq l s) (heat (G := G) (n := n) YM.timeAxis β) e M

/-- The partition function of a joint sector of their kernel at the time period `M`. -/
def brickSectorZ (β : ℝ) (hzq : z ^ q = 1) (i j l : Flat YM.timeAxis) (s : Per n)
    (e : ZMod q × ZMod q × ZMod q) (M : ℕ) : ℝ :=
  (closed (trans n G YM.timeAxis) (List.replicate M (jointKernel (centreTwists YM.timeAxis hzq i s)
    (centreTwists YM.timeAxis hzq j s) (centreTwists YM.timeAxis hzq l s) (heat (G := G) (n := n) YM.timeAxis β) e))).re

/-- **The ratio in every sector of the transfer form by sectors of a slab observable, from the sectors' time
defects.** -/
theorem brickSumRep_ratio (D : Brick YM.timeAxis G n) {β : ℝ} (hβ : 0 ≤ β) (b : Per n) {k R : ℕ} (hk : 0 < k)
    (h : 2 * D.width + (R + 2 * k) = n.val) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i j l : Flat YM.timeAxis)
    (s : Per n) (hD₀ : Invariant (centreTwists YM.timeAxis hzq i s) (D.pulse β))
    (hD₁ : Invariant (centreTwists YM.timeAxis hzq j s) (D.pulse β))
    (hD₂ : Invariant (centreTwists YM.timeAxis hzq l s) (D.pulse β))
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hpos : ∀ e, 0 < brickSectorZ (G := G) (n := n) β hzq i j l s e M ∧
      0 < brickSectorZ (G := G) (n := n) β hzq i j l s e (2 * M))
    (hδ : ∀ e, 4 * brickSectorDefect (G := G) (n := n) β hzq i j l s e M ≤ ε) :
    ∀ᶠ j' in atTop, (brickSumRep D hβ b hk h hz hzq i j l s s s hD₀ hD₁ hD₂).ratio (Real.exp (Real.log ε / M)) j' := by
  letI : @BorelSpace (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := instBorelSpaceLeaf _
  letI : @SecondCountableTopology (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace := instSecondCountableTopologyLeaf _
  letI : @CompactSpace (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (Leaf G YM.timeAxis n))
  exact kernelSectorQuad_ratio (trans n G YM.timeAxis) _ _ _ (triple hβ hz hzq i j l s s s) hD₀ hD₁ hD₂
    (testB_cont β D.symbol D.reads) (SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ one_pos)
    (partition_pos (G := G) (n := n) β) k R
    (pair_closed D 0 (R + 2 * k) β b (by omega)) (pair_closed D k (R + k) β b (by omega))
    (pair_closed D (2 * k) R β b (by omega)) hM hε0 hε1 hpos hδ

end Wilson

/-! ## The door with the ratio from the sectors' time defects -/

open YangMills.SlabTwist

/-- **The sectors' time defects and the excited part along a family (open).** For a central `z` with `z^q = 1` and
three spatial directions: a rate `Δ > 0` such that at all large lattices, for every sheet position, every joint sector
of their kernel has positive partition functions at the torus's own period `n` and at `2n`, and time defect at most
`e^{−ΔP}` (`P` the physical period); and, as in `TwistSpectraGap`, the excited part of the transfer form by sectors of
every invariant slab observable eventually below any `ε`. -/
def TwistDefectGap {g : GaugeGroup} (q : ℕ) [NeZero q] (z : g.core.El) (hz : ∀ h, z * h = h * z)
    (hzq : z ^ q = 1) (i j l : Flat YM.timeAxis) (C : YM.Family g.core) (o : YM.Extraction.Order) : Prop :=
  ∃ Δ : ℝ, 0 < Δ ∧
    (∀ᶠ x in o.fuse, ∀ (s : Per (C.side x.1 x.2)) (e : ZMod q × ZMod q × ZMod q),
      0 < brickSectorZ (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) hzq i j l s e (C.side x.1 x.2).val ∧
      0 < brickSectorZ (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) hzq i j l s e (2 * (C.side x.1 x.2).val) ∧
      brickSectorDefect (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) hzq i j l s e (C.side x.1 x.2).val
        ≤ Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ)))) ∧
    ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) (ε : ℝ), 0 < ε →
      ∀ᶠ x in o.fuse, ∀ (D : Brick YM.timeAxis g.core (C.side x.1 x.2)) (b : Per (C.side x.1 x.2)) (R : ℕ)
        (h : 2 * D.width + (R + 2 * (C.S.denominator x.1).val) = (C.side x.1 x.2).val)
        (s : Per (C.side x.1 x.2))
        (hD₀ : Invariant (centreTwists YM.timeAxis hzq i s) (D.pulse (C.beta x.1 x.2)))
        (hD₁ : Invariant (centreTwists YM.timeAxis hzq j s) (D.pulse (C.beta x.1 x.2)))
        (hD₂ : Invariant (centreTwists YM.timeAxis hzq l s) (D.pulse (C.beta x.1 x.2))) (hβ : 0 ≤ C.beta x.1 x.2),
        pairRe C x W W c = brickPair D (C.beta x.1 x.2) b 0 →
        pairRe C x W (fun j => shiftTest (TimeDefectRoute.half + TimeDefectRoute.half) (W j)) c
          = brickPair D (C.beta x.1 x.2) b (C.S.denominator x.1).val →
        pairRe C x W (fun j => shiftTest (TimeDefectRoute.half + TimeDefectRoute.half
            + (TimeDefectRoute.half + TimeDefectRoute.half)) (W j)) c
          = brickPair D (C.beta x.1 x.2) b (2 * (C.S.denominator x.1).val) →
        ∀ᶠ j' in atTop, (brickSumRep D hβ b (C.S.denominator x.1).pos h hz hzq i j l s s s hD₀ hD₁ hD₂).excited j' ≤ ε

/-- **The sectors' time defects give the ratio half of the sector spectra.** -/
theorem twistSpectraGap_of_defect {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order) (q : ℕ)
    [NeZero q] (z : g.core.El) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i j l : Flat YM.timeAxis)
    (h : TwistDefectGap q z hz hzq i j l C o) : TwistSpectraGap q z hz hzq i j l C o := by
  obtain ⟨Δ, hΔ, hdef, hexc⟩ := h
  obtain ⟨P₀, hP₀⟩ := exists_nat_gt (2 * Real.log 4 / Δ)
  refine ⟨Δ / 2, by positivity, fun m W c ε hε => ?_⟩
  filter_upwards [hdef, hexc m W c ε hε, eventually_period_ge C o P₀] with x hd hx hp
  intro D b R hw s hD₀ hD₁ hD₂ hβ e0 e1 e2
  refine ⟨?_, hx D b R hw s hD₀ hD₁ hD₂ hβ e0 e1 e2⟩
  have hn : 0 < (C.side x.1 x.2).val := PNat.pos _
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hPP : 2 * Real.log 4 ≤ Δ * ((C.S.period x.2 : ℕ+) : ℕ) := by
    have h1 : (P₀ : ℝ) ≤ (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) := by exact_mod_cast hp
    have h2 := (div_lt_iff₀ hΔ).mp hP₀
    have h3 := mul_le_mul_of_nonneg_left h1 hΔ.le
    linarith
  have hε0 : 0 < 4 * Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ))) := by positivity
  have hε1 : 4 * Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ))) < 1 := by
    rw [← Real.exp_log (show (0 : ℝ) < 4 by norm_num), ← Real.exp_add, Real.exp_lt_one_iff]
    linarith
  have hr := brickSumRep_ratio D hβ b (C.S.denominator x.1).pos hw hz hzq i j l s hD₀ hD₁ hD₂ hn hε0 hε1
    (fun e => ⟨(hd s e).1, (hd s e).2.1⟩) (fun e => by linarith [(hd s e).2.2])
  refine hr.mono fun j' hj' => ?_
  intro e i' hi'
  refine (hj' e i' hi').trans (Real.exp_le_exp.mpr ?_)
  have hper : C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) = (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) :=
    C.S.span_side x.1 x.2
  have hnpos : (0 : ℝ) < (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) := by exact_mod_cast hn
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, div_le_iff₀ hnpos]
  have e' : -((Δ / 2) * C.S.a x.1) * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ)
      = -(Δ / 2) * (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) := by
    rw [← hper]; ring
  rw [e']
  linarith

/-- **The sectors' time defects at every simple group (open).** -/
def FamilyTwistDefectGap : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∃ (q : ℕ) (_ : NeZero q) (z : g.core.El) (hz : ∀ h, z * h = h * z)
    (hzq : z ^ q = 1) (i j l : Flat YM.timeAxis), ∀ C : YM.Family g.core, C.Makes →
      C.path.levels.clock.kernel.penalty = 1 → ∀ (o : YM.Extraction.Order) (S : YM.Table C.book),
        YM.Spec.Final C o S → TwistDefectGap q z hz hzq i j l C o

/-- **The door from the sectors' time defects and the excited part.** -/
theorem jointExistenceWithGap_of_twistDefect (h : FamilyTwistDefectGap) : JointExistenceWithGap :=
  jointExistenceWithGap_of_twistSpectra fun g hg => by
    obtain ⟨q, hq, z, hz, hzq, i, j, l, hC⟩ := h g hg
    exact ⟨q, hq, z, hz, hzq, i, j, l, fun C hm hp o S F => twistSpectraGap_of_defect C o q z hz hzq i j l
      (hC C hm hp o S F)⟩

end YangMills.SectorRatio
