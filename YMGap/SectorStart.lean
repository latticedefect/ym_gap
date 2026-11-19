import YMGap.QuarterTwist

/-!
# The sector door at the trivial central element is line A's time defect (2026-11-19)

## Where this comes from

Tom, 2026-11-19: "lets clean it up still continue" (after `QuarterTwist`, the door from the sectors' time defects).
The next step proposed was a recursion for the sectors' time defects from a start cube, as line A has.

## Why the recursion is line A's, or none

Line A's start becomes volume uniform through its four-direction box recursion (`PenaltyOne.periodRateAt_of_ownStartAt`:
the doubling defect of a start cube in all four directions, `torus_change_of_factor`, `torus_block_defect`). A chain
in time alone on the full spatial torus cannot do it: the excited share at a fixed physical time grows with the
spatial volume. The four-direction recursion needs the partition functions to be reflection positive in every
direction; a sector's partition function is not, in the spatial directions, in general: the electric-flux projection
is made relative to time, and in a spatial transfer picture the twists of the other planes are magnetic, summed with
characters (`FluxTelescope`, "What is not here": the sectors of a new cut are not those of the old). So:

* at the trivial central element there is one sector, the whole torus, and its time defect is line A's: line A's
  start at a group gives the sector door's input there (this file);
* at `SO(3) × ℤ/2` the sectors factor through the product (`TwistProduct`): each sector's time defect is
  `SO(3) ⊕ 1₄`'s (line A at a connected group) plus the `ℤ/2` sector's, which a cluster expansion should give with no
  recursion. Not written.

## What is here

* **`sector_one`**, `jointKernel_one`: with `q = 1` the sector kernel is the kernel.
* `brickSectorZ_one`, **`brickSectorDefect_one`**: the sector partition function and time defect at `q = 1`, `z = 1`
  are their partition function and line A's time defect `SliceDoubling.defect`.
* **`sectorDefectGap_of_startAt`**: line A's start at a group gives `QuarterTwist.SectorDefectGap 1 1` there, for every
  three spatial directions. So the sector door asks no more than line A's start at any group, and at `SO(3) × ℤ/2`,
  where the start is false (`ConnectedStart.startAt₂_false`), it is not refuted.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.SectorStart

open MeasureTheory Filter Function
open YM YM.Lattice YM.Wilson YM.Slice YM.TimeKernel
open YangMills.FluxSectors YangMills.FluxCost YangMills.JointFlux YangMills.SectorRatio YangMills.QuarterTwist
open YangMills.TimeDefectRoute YangMills.SliceGaussLaw
open scoped Topology Matrix.Norms.Frobenius

/-! ## One sector -/

section Kernel

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]
  [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ]

/-- **With `q = 1` the sector kernel is the kernel.** -/
lemma sector_one (ρ : Twists μ 1) (T : K X) (e : ZMod 1) : sector ρ T e = T := by
  funext x y
  unfold sector
  rw [Finset.sum_eq_single (0 : ZMod 1) (fun b _ hb => absurd (Subsingleton.elim b 0) hb)
    (fun h => absurd (Finset.mem_univ _) h), zero_mul, neg_zero, AddChar.map_zero_eq_one, ρ.act_zero]
  simp

lemma jointKernel_one (ρ₀ ρ₁ ρ₂ : Twists μ 1) (T : K X) (e : ZMod 1 × ZMod 1 × ZMod 1) :
    jointKernel ρ₀ ρ₁ ρ₂ T e = T := by
  unfold jointKernel kernel₂
  rw [sector_one, sector_one, sector_one]

end Kernel

/-! ## On their kernel -/

section Wilson

variable {G : YM.Gauge} {n : YM.Lattice.Side}

/-- At `q = 1`, `z = 1` the sector partition function is their partition function at the period `M`. -/
lemma brickSectorZ_one (β : ℝ) (i j l : Flat YM.timeAxis) (s : Per n) (e : ZMod 1 × ZMod 1 × ZMod 1) (M : ℕ) :
    brickSectorZ (G := G) (n := n) β (one_pow 1 : (1 : G.El) ^ 1 = 1) i j l s e M
      = (periodZ (G := G) (n := n) YM.timeAxis β M).re := by
  unfold brickSectorZ periodZ
  letI : @BorelSpace (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := instBorelSpaceLeaf _
  letI : @SecondCountableTopology (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace := instSecondCountableTopologyLeaf _
  letI : @CompactSpace (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (Leaf G YM.timeAxis n))
  rw [jointKernel_one]

/-- **At `q = 1`, `z = 1` the sector time defect is line A's time defect.** -/
lemma brickSectorDefect_one (β : ℝ) (i j l : Flat YM.timeAxis) (s : Per n) (e : ZMod 1 × ZMod 1 × ZMod 1)
    (M : ℕ) :
    brickSectorDefect (G := G) (n := n) β (one_pow 1 : (1 : G.El) ^ 1 = 1) i j l s e M
      = SliceDoubling.defect (G := G) (n := n) YM.timeAxis β M := by
  unfold brickSectorDefect sectorDefect SliceDoubling.defect periodZ
  letI : @BorelSpace (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := instBorelSpaceLeaf _
  letI : @SecondCountableTopology (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace := instSecondCountableTopologyLeaf _
  letI : @CompactSpace (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (Leaf G YM.timeAxis n))
  rw [jointKernel_one]

end Wilson

/-- **Line A's start at a group gives the sector door's input there**, at the trivial central element and every
three spatial directions. -/
theorem sectorDefectGap_of_startAt (g : GaugeGroup) (h : ConnectedStart.StartAt g) (C : YM.Family g.core)
    (hm : C.Makes) (hpen : C.path.levels.clock.kernel.penalty = 1) (o : YM.Extraction.Order) (S : YM.Table C.book)
    (F : YM.Spec.Final C o S) (i j l : Flat YM.timeAxis) :
    SectorDefectGap 1 (1 : g.core.El) (one_pow 1) i j l C o := by
  have hT := h C hm hpen o S F
  have hO := PenaltyOne.ownStartAt_of_torusStartAt C _ ((CentrelessDoors.torusStartAt_iff_const C _).mpr hT)
  obtain ⟨Δ, hΔ, hev⟩ := PenaltyOne.periodRateAt_of_ownStartAt C hm _ hO
  refine ⟨Δ, hΔ, hev.mono fun x hx s e => ?_⟩
  have hβ := beta_nonneg hm x.1 x.2
  have hn : 0 < (C.side x.1 x.2).val := PNat.pos _
  refine ⟨?_, ?_, ?_⟩
  · rw [brickSectorZ_one]
    exact SliceDoubling.periodZ_pos (G := g.core) (n := C.side x.1 x.2) YM.timeAxis _ hβ hn
  · rw [brickSectorZ_one]
    exact SliceDoubling.periodZ_pos (G := g.core) (n := C.side x.1 x.2) YM.timeAxis _ hβ (by omega)
  · rw [brickSectorDefect_one]
    exact hx

end YangMills.SectorStart
