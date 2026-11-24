import YMGap.SectorCyclesQ
import YMGap.SectorProduct
import YMGap.BlockProduct
import YMGap.CycleDoor

/-!
# The sectors of a block product split, and the door at `G₀ × ℤ_q` (2026-11-24)

## Where this comes from

Tom, 2026-11-24: "Push and build it" (the `ℤ_q` sector product, after `SectorCyclesQ`). `SectorProduct` splits the
sectors of `SO(3) × ℤ/2` (`TwoComponent.gauge₂`) into `SO(3) ⊕ 1₄` and the `ℤ/2` sectors. The argument uses only
that the group is block-diagonal and that the centre twist sits in one block. This file makes it for any block product
`BlockProduct.prodGauge G₁ G₂` with a central `z₂ ∈ G₂` of order `q`, and joins it to `SectorCyclesQ` at
`G₀ × ℤ_q`.

## What is here

1. **The slices.** `leafΦ`, `threadΦ`; `potential_Φ`, `transition_Φ` (weighted by `w₁`, `w₂`,
   `BlockProduct.price_Phi`); **`weight_Φ`**, `mp_leaf`, `mp_thread`; **`heat_Φ`**: the transfer kernel of the
   product is `heat₁(w₁β) ⊗ heat₂(w₂β)`.
2. **The central element `diag(1, z₂)`.** `zP`, `zP_central`, `zP_pow`; **`act_Φ`**: its centre twist acts on the
   second block only.
3. **Product kernels.** `sector_Φ`, `jointKernel_Φ`, `mp_tuple`, **`closed_Φ`** (the cyclic integral of a product
   kernel is the product of the cyclic integrals).
4. **The sectors split.** **`brickSectorZ_prod`**: every joint sector's partition function is the first factor's
   torus at `w₁β` times the second factor's sector at `w₂β`; **`brickSectorDefect_prod`**: its time defect is the
   first factor's time defect at `w₁β` plus the second factor's sector time defect at `w₂β`.
5. **The door at a block product.** `gaugeProd G₁ G₂`, the product as a `GaugeGroup`; **`sectorDefectGap_prod`**;
   **`jointExistenceWithGapAt_prod`**: at a simple block product, the terminal from the first factor's time defect
   and the second factor's sector time defects along every family.
6. **At `G₀ × ℤ_q`.** **`jointExistenceWithGapAt_cyclesQ`**: at a simple `gaugeProd G₀ (ZqG q)`, the terminal from
   the time defect of `G₀` at `w₁β` and, for the `ℤ_q` part at `w₂β`, the cycle sums of `SectorCyclesQ` (positive
   at the periods `n` and `2n`, with `2 log S_e(n) − log S_e(2n) ≤ e^{−ΔP}`; `BlockHalvesQ`). It is the `ℤ_q` form of
   `SectorCycles.jointExistenceWithGapAt₂_cycles`.
7. **On the route** (Tom: "it should connect on the route"). P4 cut at `SO(3) × ℤ/2` and at the block products:
   `IsBlockZq`, `BlockZqInput` (the two halves at every simple `G₀ × ℤ_q`), `SOInput₂` (the time defect of
   `SO(3) ⊕ 1₄`, the only input of `CycleDoor.jointExistenceWithGapAt₂_of_SO`), `ComponentsOffBlock` (P4 at the
   other groups with several components); `jointExistenceWithGapAt_of_blockZq`; **`componentsTerminal_of_blockZq`**:
   `DoorWiring.ComponentsTerminal` from the three; **`jointExistenceWithGap_of_blockZq`**: the terminal from the
   connected terminal and the three. This door puts this file, `SectorCyclesQ`, and the record's `ℤ/2` sector chain
   (`SectorCycles`, `CycleDoor`, `CycleDefect`, `TimeCover`, `CycleCount`, `SignedTail`, `SectorProduct`, …) on a route.

## What it does not

* The simplicity of `gaugeProd G₀ (ZqG q)` is a hypothesis; for `SO(3) × ℤ/2` the record proves it
  (`TwoComponent.isSimple₂`), for these block products it is not built. That such a group has central components
  (P4a's `CentralComponents`, with `z = diag(1, e^{2πi/q})`) when `G₀` is connected is a reading, not proved here.
* The `ℤ_q` cycle sums' bounds, steps (C)–(E) for `ℤ_q`, are open; at `q = 2` the record has them on its own
  embedding (`CycleDoor`).
* The door of §7 does not weaken P4 at the other groups: `ComponentsOffBlock` is P4 there, and the connected terminal
  is a hypothesis. What it removes from P4 are `SO(3) × ℤ/2` (down to `SOInput₂`) and the block products `G₀ × ℤ_q`
  (down to `BlockZqInput`).

Standard axioms (checked 2026-11-24).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.SectorProductQ

open MeasureTheory Filter Function
open YM YM.Lattice YM.Wilson YM.Slice YM.TimeKernel
open YangMills.FluxSectors YangMills.FluxCost YangMills.JointFlux
open YangMills.SectorRatio YangMills.QuarterTwist YangMills.SliceGaussLaw YangMills.TimeDefectRoute
open YangMills.BlockProduct
open scoped Topology Matrix.Norms.Frobenius

/-! ## 1. The slices of a block product -/

section slices

variable {G₁ G₂ : Gauge} {a : Axis} {n : Side}

/-- A leaf of the block product from leaves of the factors. -/
def leafΦ (X : Leaf G₁ a n) (Y : Leaf G₂ a n) : Leaf (prodGauge G₁ G₂) a n := fun p => Phi G₁ G₂ (X p, Y p)

/-- A thread of the block product from threads of the factors. -/
def threadΦ (u : Thread G₁ a n) (v : Thread G₂ a n) : Thread (prodGauge G₁ G₂) a n := fun p => Phi G₁ G₂ (u p, v p)

lemma smallLoop_Φ (X : Leaf G₁ a n) (Y : Leaf G₂ a n) (f : SmallFace a n) :
    smallLoop a (leafΦ X Y) f = Phi G₁ G₂ (smallLoop a X f, smallLoop a Y f) := by
  simp only [smallLoop, leafΦ, ← map_inv, ← map_mul]
  congr 1

lemma connect_Φ (X₁ Y₁ : Leaf G₁ a n) (X₂ Y₂ : Leaf G₂ a n) (u₁ : Thread G₁ a n) (u₂ : Thread G₂ a n)
    (p : Tile a n) :
    connect a (leafΦ X₁ X₂) (leafΦ Y₁ Y₂) (threadΦ u₁ u₂) p
      = Phi G₁ G₂ (connect a X₁ Y₁ u₁ p, connect a X₂ Y₂ u₂ p) := by
  simp only [connect, leafΦ, threadΦ, ← map_inv, ← map_mul]
  congr 1

lemma potential_Φ (X : Leaf G₁ a n) (Y : Leaf G₂ a n) :
    potential a (leafΦ X Y) = w₁ G₁ G₂ * potential a X + w₂ G₁ G₂ * potential a Y := by
  unfold potential
  simp_rw [smallLoop_Φ, price_Phi]
  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

lemma transition_Φ (X₁ Y₁ : Leaf G₁ a n) (X₂ Y₂ : Leaf G₂ a n) (u₁ : Thread G₁ a n) (u₂ : Thread G₂ a n) :
    transition a (leafΦ X₁ X₂) (leafΦ Y₁ Y₂) (threadΦ u₁ u₂)
      = w₁ G₁ G₂ * transition a X₁ Y₁ u₁ + w₂ G₁ G₂ * transition a X₂ Y₂ u₂ := by
  unfold transition
  simp_rw [connect_Φ, price_Phi]
  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

/-- **The transfer weight of a block product splits**: the first factor at `w₁β` times the second at `w₂β`. -/
theorem weight_Φ (β : ℝ) (X₁ Y₁ : Leaf G₁ a n) (X₂ Y₂ : Leaf G₂ a n) (u₁ : Thread G₁ a n)
    (u₂ : Thread G₂ a n) :
    Slice.weight a β (leafΦ X₁ X₂) (leafΦ Y₁ Y₂) (threadΦ u₁ u₂)
      = Slice.weight a (w₁ G₁ G₂ * β) X₁ Y₁ u₁ * Slice.weight a (w₂ G₁ G₂ * β) X₂ Y₂ u₂ := by
  unfold Slice.weight evenPart
  rw [potential_Φ, potential_Φ, transition_Φ]
  simp only [← Real.exp_add]
  congr 1
  ring

theorem mp_leaf : MeasurePreserving (fun x : Leaf G₁ a n × Leaf G₂ a n => leafΦ x.1 x.2)
    ((trans n G₁ a).prod (trans n G₂ a)) (trans n (prodGauge G₁ G₂) a) := by
  have h1 := measurePreserving_arrowProdEquivProdArrow G₁.El G₂.El (Tile a n)
    (fun _ => G₁.probHaar) (fun _ => G₂.probHaar)
  have h2 := h1.symm (MeasurableEquiv.arrowProdEquivProdArrow G₁.El G₂.El (Tile a n))
  have h3 := measurePreserving_pi (fun _ : Tile a n => G₁.probHaar.prod G₂.probHaar)
    (fun _ => (prodGauge G₁ G₂).probHaar) (fun _ => measurePreserving_Phi G₁ G₂)
  exact h3.comp h2

theorem mp_thread : MeasurePreserving (fun x : Thread G₁ a n × Thread G₂ a n => threadΦ x.1 x.2)
    ((threads n G₁ a).prod (threads n G₂ a)) (threads n (prodGauge G₁ G₂) a) := by
  have h1 := measurePreserving_arrowProdEquivProdArrow G₁.El G₂.El (Row a n)
    (fun _ => G₁.probHaar) (fun _ => G₂.probHaar)
  have h2 := h1.symm (MeasurableEquiv.arrowProdEquivProdArrow G₁.El G₂.El (Row a n))
  have h3 := measurePreserving_pi (fun _ : Row a n => G₁.probHaar.prod G₂.probHaar)
    (fun _ => (prodGauge G₁ G₂).probHaar) (fun _ => measurePreserving_Phi G₁ G₂)
  exact h3.comp h2

/-- **The transfer kernel of a block product splits**: `heat(β) = heat₁(w₁β) ⊗ heat₂(w₂β)`. -/
theorem heat_Φ (β : ℝ) (X₁ Y₁ : Leaf G₁ a n) (X₂ Y₂ : Leaf G₂ a n) :
    heat a β (leafΦ X₁ X₂) (leafΦ Y₁ Y₂) = heat a (w₁ G₁ G₂ * β) X₁ Y₁ * heat a (w₂ G₁ G₂ * β) X₂ Y₂ := by
  unfold heat
  have hmp := mp_thread (G₁ := G₁) (G₂ := G₂) (a := a) (n := n)
  have hc : Continuous fun u : Thread (prodGauge G₁ G₂) a n =>
      ((Slice.weight a β (leafΦ X₁ X₂) (leafΦ Y₁ Y₂) u : ℝ) : ℂ) := by
    fun_prop
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hc.aestronglyMeasurable]
  simp only [weight_Φ, Complex.ofReal_mul]
  exact integral_prod_mul (fun u => ((Slice.weight a (w₁ G₁ G₂ * β) X₁ Y₁ u : ℝ) : ℂ))
    (fun v => ((Slice.weight a (w₂ G₁ G₂ * β) X₂ Y₂ v : ℝ) : ℂ))

end slices

/-! ## 2. A central element of the second block -/

section twists

variable {G₁ G₂ : Gauge} {q : ℕ} [NeZero q] {z₂ : G₂.El}

/-- The central element `diag(1, z₂)`. -/
def zP (G₁ : Gauge) (z₂ : G₂.El) : (prodGauge G₁ G₂).El := Phi G₁ G₂ (1, z₂)

theorem zP_central (hz : ∀ h, z₂ * h = h * z₂) : ∀ h, zP G₁ z₂ * h = h * zP G₁ z₂ := by
  intro h
  obtain ⟨x, rfl⟩ := Phi_surjective G₁ G₂ h
  rw [zP, ← map_mul, ← map_mul]
  congr 1
  exact Prod.ext (by simp) (hz x.2)

theorem zP_pow (hzq : z₂ ^ q = 1) : zP G₁ z₂ ^ q = 1 := by
  rw [zP, ← map_pow]
  have : ((1 : G₁.El), z₂) ^ q = 1 := Prod.ext (by simp) (by rw [Prod.pow_snd, hzq, Prod.snd_one])
  rw [this, map_one]

variable {a : Axis} {n : Side}

/-- **The centre twist by `diag(1, z₂)` acts on the second block only.** -/
theorem act_Φ (hzq : z₂ ^ q = 1) (i : Flat a) (s : Per n) (k : ZMod q) (X : Leaf G₁ a n) (Y : Leaf G₂ a n) :
    (centreTwists a (zP_pow (G₁ := G₁) hzq) i s).act k (leafΦ X Y)
      = leafΦ X ((centreTwists a hzq i s).act k Y) := by
  rw [centreTwists_act, centreTwists_act]
  funext p
  simp only [Pi.mul_apply, leafΦ, sheetField, zP]
  split_ifs
  · rw [← map_pow, ← map_mul]
    congr 1
    ext
    · simp
    · rfl
  · rw [one_mul, one_mul]

end twists

/-! ## 3. Product kernels and their sectors -/

section product

variable {G₁ G₂ : Gauge} {q : ℕ} [NeZero q] {a : Axis} {n : Side}

/-- **A product kernel's sector kernel** is the first factor times the second factor's sector kernel. -/
theorem sector_Φ (ρ : Twists (trans n (prodGauge G₁ G₂) a) q) (ρ' : Twists (trans n G₂ a) q)
    (hρ : ∀ k X Y, ρ.act k (leafΦ X Y) = leafΦ X (ρ'.act k Y))
    (Kt : K (Leaf (prodGauge G₁ G₂) a n)) (K₁ : K (Leaf G₁ a n)) (K₂ : K (Leaf G₂ a n))
    (hK : ∀ X₁ X₂ Y₁ Y₂, Kt (leafΦ X₁ X₂) (leafΦ Y₁ Y₂) = K₁ X₁ Y₁ * K₂ X₂ Y₂) (e : ZMod q) :
    ∀ X₁ X₂ Y₁ Y₂, sector ρ Kt e (leafΦ X₁ X₂) (leafΦ Y₁ Y₂) = K₁ X₁ Y₁ * sector ρ' K₂ e X₂ Y₂ := by
  intro X₁ X₂ Y₁ Y₂
  unfold sector
  simp_rw [hρ, hK]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem jointKernel_Φ (ρ₀ ρ₁ ρ₂ : Twists (trans n (prodGauge G₁ G₂) a) q) (ρ₀' ρ₁' ρ₂' : Twists (trans n G₂ a) q)
    (h₀ : ∀ k X Y, ρ₀.act k (leafΦ X Y) = leafΦ X (ρ₀'.act k Y))
    (h₁ : ∀ k X Y, ρ₁.act k (leafΦ X Y) = leafΦ X (ρ₁'.act k Y))
    (h₂ : ∀ k X Y, ρ₂.act k (leafΦ X Y) = leafΦ X (ρ₂'.act k Y))
    (Kt : K (Leaf (prodGauge G₁ G₂) a n)) (K₁ : K (Leaf G₁ a n)) (K₂ : K (Leaf G₂ a n))
    (hK : ∀ X₁ X₂ Y₁ Y₂, Kt (leafΦ X₁ X₂) (leafΦ Y₁ Y₂) = K₁ X₁ Y₁ * K₂ X₂ Y₂) (e : ZMod q × ZMod q × ZMod q) :
    ∀ X₁ X₂ Y₁ Y₂, jointKernel ρ₀ ρ₁ ρ₂ Kt e (leafΦ X₁ X₂) (leafΦ Y₁ Y₂)
      = K₁ X₁ Y₁ * jointKernel ρ₀' ρ₁' ρ₂' K₂ e X₂ Y₂ := by
  unfold jointKernel kernel₂
  exact sector_Φ ρ₂ ρ₂' h₂ _ K₁ _ (sector_Φ ρ₁ ρ₁' h₁ _ K₁ _ (sector_Φ ρ₀ ρ₀' h₀ Kt K₁ K₂ hK e.1) e.2.1) e.2.2

theorem mp_tuple (M : ℕ) : MeasurePreserving
    (fun x : (Fin M → Leaf G₁ a n) × (Fin M → Leaf G₂ a n) => fun i => leafΦ (x.1 i) (x.2 i))
    ((Measure.pi fun _ : Fin M => trans n G₁ a).prod (Measure.pi fun _ : Fin M => trans n G₂ a))
    (Measure.pi fun _ : Fin M => trans n (prodGauge G₁ G₂) a) := by
  have h1 := measurePreserving_arrowProdEquivProdArrow (Leaf G₁ a n) (Leaf G₂ a n) (Fin M)
    (fun _ => trans n G₁ a) (fun _ => trans n G₂ a)
  have h2 := h1.symm (MeasurableEquiv.arrowProdEquivProdArrow (Leaf G₁ a n) (Leaf G₂ a n) (Fin M))
  have h3 := measurePreserving_pi (fun _ : Fin M => (trans n G₁ a).prod (trans n G₂ a))
    (fun _ => trans n (prodGauge G₁ G₂) a) (fun _ => mp_leaf)
  exact h3.comp h2

/-- **The cyclic integral of a product kernel is the product of the cyclic integrals.** -/
theorem closed_Φ (Kt : K (Leaf (prodGauge G₁ G₂) a n)) (K₁ : K (Leaf G₁ a n)) (K₂ : K (Leaf G₂ a n))
    (hK : ∀ X₁ X₂ Y₁ Y₂, Kt (leafΦ X₁ X₂) (leafΦ Y₁ Y₂) = K₁ X₁ Y₁ * K₂ X₂ Y₂)
    (hc : Continuous (uncurry Kt)) (M : ℕ) :
    closed (trans n (prodGauge G₁ G₂) a) (List.replicate M Kt)
      = closed (trans n G₁ a) (List.replicate M K₁) * closed (trans n G₂ a) (List.replicate M K₂) := by
  rw [closed_replicate, closed_replicate, closed_replicate]
  unfold closedF
  have hmp := mp_tuple (G₁ := G₁) (G₂ := G₂) (a := a) (n := n) M
  have hcy : Continuous (cycle (fun _ : Fin M => Kt)) := cont_cycle _ fun _ => hc
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hcy.aestronglyMeasurable]
  have hprod : ∀ x : (Fin M → Leaf G₁ a n) × (Fin M → Leaf G₂ a n),
      cycle (fun _ : Fin M => Kt) (fun i => leafΦ (x.1 i) (x.2 i))
        = cycle (fun _ : Fin M => K₁) x.1 * cycle (fun _ : Fin M => K₂) x.2 := by
    intro x
    unfold cycle
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => hK _ _ _ _
  simp_rw [hprod]
  exact integral_prod_mul (cycle (fun _ : Fin M => K₁)) (cycle (fun _ : Fin M => K₂))

end product

/-! ## 4. The sectors of a block product -/

section sectors

variable {G₁ G₂ : Gauge} {q : ℕ} [NeZero q] {z₂ : G₂.El} {n : Side}

theorem jointHeat_Φ (hzq : z₂ ^ q = 1) (β : ℝ) (i j l : Flat YM.timeAxis) (s : Per n)
    (e : ZMod q × ZMod q × ZMod q) :
    ∀ X₁ X₂ Y₁ Y₂, jointKernel (centreTwists YM.timeAxis (zP_pow (G₁ := G₁) hzq) i s)
        (centreTwists YM.timeAxis (zP_pow (G₁ := G₁) hzq) j s) (centreTwists YM.timeAxis (zP_pow (G₁ := G₁) hzq) l s)
        (heat (G := prodGauge G₁ G₂) (n := n) YM.timeAxis β) e (leafΦ X₁ X₂) (leafΦ Y₁ Y₂)
      = heat (G := G₁) (n := n) YM.timeAxis (w₁ G₁ G₂ * β) X₁ Y₁
        * jointKernel (centreTwists YM.timeAxis hzq i s) (centreTwists YM.timeAxis hzq j s)
          (centreTwists YM.timeAxis hzq l s) (heat (G := G₂) (n := n) YM.timeAxis (w₂ G₁ G₂ * β)) e X₂ Y₂ :=
  jointKernel_Φ _ _ _ _ _ _ (act_Φ hzq i s) (act_Φ hzq j s) (act_Φ hzq l s) _ _ _
    (fun X₁ X₂ Y₁ Y₂ => heat_Φ β X₁ Y₁ X₂ Y₂) e

/-- **Every joint sector's partition function of a block product splits**: the first factor's torus at `w₁β`
times the second factor's sector at `w₂β`. -/
theorem brickSectorZ_prod {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z₂ * h = h * z₂) (hzq : z₂ ^ q = 1)
    (i j l : Flat YM.timeAxis) (s : Per n) (e : ZMod q × ZMod q × ZMod q) (M : ℕ) :
    brickSectorZ (G := prodGauge G₁ G₂) (n := n) β (zP_pow (G₁ := G₁) hzq) i j l s e M
      = (periodZ (G := G₁) (n := n) YM.timeAxis (w₁ G₁ G₂ * β) M).re
        * brickSectorZ (G := G₂) (n := n) (w₂ G₁ G₂ * β) hzq i j l s e M := by
  letI : @BorelSpace (Leaf (prodGauge G₁ G₂) YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf (prodGauge G₁ G₂) YM.timeAxis n)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := instBorelSpaceLeaf _
  letI : @SecondCountableTopology (Leaf (prodGauge G₁ G₂) YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf (prodGauge G₁ G₂) YM.timeAxis n)).toUniformSpace.toTopologicalSpace := instSecondCountableTopologyLeaf _
  letI : @CompactSpace (Leaf (prodGauge G₁ G₂) YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf (prodGauge G₁ G₂) YM.timeAxis n)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (Leaf (prodGauge G₁ G₂) YM.timeAxis n))
  have hc := (SectorBrick.triple (G := prodGauge G₁ G₂) (n := n) hβ (zP_central hz) (zP_pow hzq) i j l s s s).cont_joint e
  have h := closed_Φ _ _ _ (jointHeat_Φ hzq β i j l s e) hc M
  unfold brickSectorZ periodZ
  rw [h, Complex.mul_re, SectorProduct.closed_im _ (SectorProduct.heat_im _) M, zero_mul, sub_zero]

/-- **Every joint sector's time defect of a block product splits**: the first factor's time defect at `w₁β` plus
the second factor's sector time defect at `w₂β`. -/
theorem brickSectorDefect_prod {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z₂ * h = h * z₂) (hzq : z₂ ^ q = 1)
    (i j l : Flat YM.timeAxis) (s : Per n) (e : ZMod q × ZMod q × ZMod q) {M : ℕ} (hM : 0 < M)
    (h1 : 0 < brickSectorZ (G := G₂) (n := n) (w₂ G₁ G₂ * β) hzq i j l s e M)
    (h2 : 0 < brickSectorZ (G := G₂) (n := n) (w₂ G₁ G₂ * β) hzq i j l s e (2 * M)) :
    brickSectorDefect (G := prodGauge G₁ G₂) (n := n) β (zP_pow (G₁ := G₁) hzq) i j l s e M
      = SliceDoubling.defect (G := G₁) (n := n) YM.timeAxis (w₁ G₁ G₂ * β) M
        + brickSectorDefect (G := G₂) (n := n) (w₂ G₁ G₂ * β) hzq i j l s e M := by
  have hβ₁ : 0 ≤ w₁ G₁ G₂ * β := mul_nonneg (w_nonneg₁ G₁ G₂) hβ
  have hS1 := SliceDoubling.periodZ_pos (G := G₁) (n := n) YM.timeAxis _ hβ₁ hM
  have hS2 := SliceDoubling.periodZ_pos (G := G₁) (n := n) YM.timeAxis _ hβ₁ (show 0 < 2 * M by omega)
  have eZ : ∀ L, brickSectorZ (G := prodGauge G₁ G₂) (n := n) β (zP_pow (G₁ := G₁) hzq) i j l s e L
      = (periodZ (G := G₁) (n := n) YM.timeAxis (w₁ G₁ G₂ * β) L).re
        * brickSectorZ (G := G₂) (n := n) (w₂ G₁ G₂ * β) hzq i j l s e L := brickSectorZ_prod hβ hz hzq i j l s e
  have hD : ∀ (G : YM.Gauge) (β' : ℝ) (z : G.El) (hzq : z ^ q = 1) (L : ℕ),
      brickSectorDefect (G := G) (n := n) β' hzq i j l s e L
        = 2 * Real.log (brickSectorZ (G := G) (n := n) β' hzq i j l s e L)
          - Real.log (brickSectorZ (G := G) (n := n) β' hzq i j l s e (2 * L)) := fun _ _ _ _ _ => rfl
  rw [hD, hD, eZ, eZ, Real.log_mul hS1.ne' h1.ne', Real.log_mul hS2.ne' h2.ne']
  unfold SliceDoubling.defect
  ring

end sectors

/-! ## 5. The door at a block product -/

/-- **The block product as a `GaugeGroup`.** -/
def gaugeProd (G₁ G₂ : Gauge) : GaugeGroup where
  n := nb G₁ G₂
  image := image G₁ G₂
  imageClosed := isClosed_image G₁ G₂
  lieAlgebra := (prodGauge G₁ G₂).lie
  generates _ := Iff.rfl

open SectorProduct (ax0 ax1 ax2)

section door

variable {G₁ G₂ : Gauge} {q : ℕ} [NeZero q] {z₂ : G₂.El}

/-- **The two halves give the sector input at a block product.** Along a family: the first factor's time defect at
`w₁β` falling like `e^{−ΔP}`, and every sector of the second factor at `w₂β` with positive partition functions and
time defect falling like `e^{−ΔP}`. -/
theorem sectorDefectGap_prod (hz : ∀ h, z₂ * h = h * z₂) (hzq : z₂ ^ q = 1) (C : YM.Family (prodGauge G₁ G₂))
    (hm : C.Makes) (o : YM.Extraction.Order)
    (h₁ : ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse, SliceDoubling.defect (G := G₁) (n := C.side x.1 x.2) YM.timeAxis
      (w₁ G₁ G₂ * C.beta x.1 x.2) (C.side x.1 x.2).val ≤ Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ))))
    (h₂ : ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse, ∀ (s : Per (C.side x.1 x.2)) (e : ZMod q × ZMod q × ZMod q),
      0 < brickSectorZ (G := G₂) (n := C.side x.1 x.2) (w₂ G₁ G₂ * C.beta x.1 x.2) hzq ax0 ax1 ax2 s e
        (C.side x.1 x.2).val ∧
      0 < brickSectorZ (G := G₂) (n := C.side x.1 x.2) (w₂ G₁ G₂ * C.beta x.1 x.2) hzq ax0 ax1 ax2 s e
        (2 * (C.side x.1 x.2).val) ∧
      brickSectorDefect (G := G₂) (n := C.side x.1 x.2) (w₂ G₁ G₂ * C.beta x.1 x.2) hzq ax0 ax1 ax2 s e
        (C.side x.1 x.2).val ≤ Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ)))) :
    SectorDefectGap (g := gaugeProd G₁ G₂) q (zP G₁ z₂) (zP_pow hzq) ax0 ax1 ax2 C o := by
  obtain ⟨Δ₁, hΔ₁, hS⟩ := h₁
  obtain ⟨Δ₂, hΔ₂, hZ'⟩ := h₂
  set Δ := min Δ₁ Δ₂ with hΔdef
  have hΔ : 0 < Δ := lt_min hΔ₁ hΔ₂
  obtain ⟨P₀, hP₀⟩ := exists_nat_gt (2 * Real.log 2 / Δ)
  refine ⟨Δ / 2, by positivity, ?_⟩
  filter_upwards [hS, hZ', eventually_period_ge C o P₀] with x hs hz' hp s e
  have hβ := beta_nonneg hm x.1 x.2
  have hβ₁ : 0 ≤ w₁ G₁ G₂ * C.beta x.1 x.2 := mul_nonneg (w_nonneg₁ G₁ G₂) hβ
  have hn : 0 < (C.side x.1 x.2).val := PNat.pos _
  obtain ⟨hz1, hz2, hzd⟩ := hz' s e
  have hS1 := SliceDoubling.periodZ_pos (G := G₁) (n := C.side x.1 x.2) YM.timeAxis _ hβ₁ hn
  have hS2 := SliceDoubling.periodZ_pos (G := G₁) (n := C.side x.1 x.2) YM.timeAxis _ hβ₁
    (show 0 < 2 * (C.side x.1 x.2).val by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [show brickSectorZ (G := (gaugeProd G₁ G₂).core) (n := C.side x.1 x.2) (C.beta x.1 x.2) (zP_pow hzq)
        ax0 ax1 ax2 s e (C.side x.1 x.2).val = _ from brickSectorZ_prod hβ hz hzq ax0 ax1 ax2 s e _]
    exact mul_pos hS1 hz1
  · rw [show brickSectorZ (G := (gaugeProd G₁ G₂).core) (n := C.side x.1 x.2) (C.beta x.1 x.2) (zP_pow hzq)
        ax0 ax1 ax2 s e (2 * (C.side x.1 x.2).val) = _ from brickSectorZ_prod hβ hz hzq ax0 ax1 ax2 s e _]
    exact mul_pos hS2 hz2
  · rw [show brickSectorDefect (G := (gaugeProd G₁ G₂).core) (n := C.side x.1 x.2) (C.beta x.1 x.2) (zP_pow hzq)
        ax0 ax1 ax2 s e (C.side x.1 x.2).val = _ from brickSectorDefect_prod hβ hz hzq ax0 ax1 ax2 s e hn hz1 hz2]
    have hP0' : (P₀ : ℝ) ≤ (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) := by exact_mod_cast hp
    set P : ℝ := (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) with hPdef
    have hP0 : (P₀ : ℝ) ≤ P := hP0'
    have hPpos : 0 ≤ P := by positivity
    have h1 : Real.exp (-(Δ₁ * P)) ≤ Real.exp (-(Δ * P)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left Δ₁ Δ₂])
    have h2 : Real.exp (-(Δ₂ * P)) ≤ Real.exp (-(Δ * P)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right Δ₁ Δ₂])
    have hlog : Real.log 2 ≤ Δ / 2 * P := by
      have := (div_lt_iff₀ hΔ).mp hP₀
      nlinarith
    have h3 : 2 * Real.exp (-(Δ * P)) ≤ Real.exp (-(Δ / 2 * P)) := by
      have e2 : Real.exp (-(Δ * P)) = Real.exp (-(Δ / 2 * P)) * Real.exp (-(Δ / 2 * P)) := by
        rw [← Real.exp_add]; congr 1; ring
      have e3 : 2 * Real.exp (-(Δ / 2 * P)) ≤ 1 := by
        have h' : Real.exp (-(Δ / 2 * P)) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
        have h2' : Real.exp (-Real.log 2) = 1 / 2 := by
          rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
        linarith
      rw [e2]
      nlinarith [Real.exp_pos (-(Δ / 2 * P))]
    linarith

/-- **The terminal at a simple block product from its two halves**: along every family their construction
returns, the first factor's time defect at `w₁β` and the second factor's sector time defects at `w₂β` falling like
`e^{−ΔP}`. -/
theorem jointExistenceWithGapAt_prod (hg : (gaugeProd G₁ G₂).IsSimple) (hz : ∀ h, z₂ * h = h * z₂)
    (hzq : z₂ ^ q = 1)
    (h : ∀ C : YM.Family (prodGauge G₁ G₂), C.Makes → C.path.levels.clock.kernel.penalty = 1 →
      ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
        (∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse, SliceDoubling.defect (G := G₁) (n := C.side x.1 x.2) YM.timeAxis
          (w₁ G₁ G₂ * C.beta x.1 x.2) (C.side x.1 x.2).val ≤ Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ)))) ∧
        (∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse, ∀ (s : Per (C.side x.1 x.2)) (e : ZMod q × ZMod q × ZMod q),
          0 < brickSectorZ (G := G₂) (n := C.side x.1 x.2) (w₂ G₁ G₂ * C.beta x.1 x.2) hzq ax0 ax1 ax2 s e
            (C.side x.1 x.2).val ∧
          0 < brickSectorZ (G := G₂) (n := C.side x.1 x.2) (w₂ G₁ G₂ * C.beta x.1 x.2) hzq ax0 ax1 ax2 s e
            (2 * (C.side x.1 x.2).val) ∧
          brickSectorDefect (G := G₂) (n := C.side x.1 x.2) (w₂ G₁ G₂ * C.beta x.1 x.2) hzq ax0 ax1 ax2 s e
            (C.side x.1 x.2).val ≤ Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ))))) :
    ConnectedStart.JointExistenceWithGapAt (gaugeProd G₁ G₂) :=
  SectorSum.jointExistenceWithGapAt_of_sumGapAt (gaugeProd G₁ G₂) hg fun C hm hp o S F =>
    SectorBrick.sumGapFamily_of_brickSectorGap C o
      (brickSectorGap_of_sectorDefect hg C hm o S F q (zP G₁ z₂) (zP_central hz) (zP_pow hzq) ax0 ax1 ax2
        (sectorDefectGap_prod hz hzq C hm o (h C hm hp o S F).1 (h C hm hp o S F).2))

end door

/-! ## 6. At `G₀ × ℤ_q`: the door with the cycle sums -/

open SectorCyclesQ in
/-- **The two halves at `G₀ × ℤ_q`** (open): along every family, the time defect of `G₀` at `w₁β` falling like
`e^{−ΔP}`, and for every sheet coordinate and sector `e` the `ℤ_q` cycle sums at `w₂β` positive at the periods `n`
and `2n` with `2 log S_e(n) − log S_e(2n) ≤ e^{−ΔP}`. -/
def BlockHalvesQ (G₀ : Gauge) (q : ℕ) [NeZero q] : Prop :=
  ∀ C : YM.Family (prodGauge G₀ (ZqG q)), C.Makes → C.path.levels.clock.kernel.penalty = 1 →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      (∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse, SliceDoubling.defect (G := G₀) (n := C.side x.1 x.2) YM.timeAxis
        (w₁ G₀ (ZqG q) * C.beta x.1 x.2) (C.side x.1 x.2).val ≤ Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ)))) ∧
      (∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse, ∀ (s : Per (C.side x.1 x.2)) (e : ZMod q × ZMod q × ZMod q),
        0 < cycleSumQ q (C.side x.1 x.2) (w₂ G₀ (ZqG q) * C.beta x.1 x.2) ax0 ax1 ax2 s e (C.side x.1 x.2) ∧
        0 < cycleSumQ q (C.side x.1 x.2) (w₂ G₀ (ZqG q) * C.beta x.1 x.2) ax0 ax1 ax2 s e (2 * C.side x.1 x.2) ∧
        2 * Real.log (cycleSumQ q (C.side x.1 x.2) (w₂ G₀ (ZqG q) * C.beta x.1 x.2) ax0 ax1 ax2 s e
            (C.side x.1 x.2))
          - Real.log (cycleSumQ q (C.side x.1 x.2) (w₂ G₀ (ZqG q) * C.beta x.1 x.2) ax0 ax1 ax2 s e
            (2 * C.side x.1 x.2))
          ≤ Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ))))

open SectorCyclesQ in
/-- **The terminal at a simple `G₀ × ℤ_q` from the two halves** (`BlockHalvesQ`): the time defect of `G₀` and
the `ℤ_q` cycle sums. -/
theorem jointExistenceWithGapAt_cyclesQ (G₀ : Gauge) (q : ℕ) [NeZero q] (hg : (gaugeProd G₀ (ZqG q)).IsSimple)
    (h : BlockHalvesQ G₀ q) :
    ConnectedStart.JointExistenceWithGapAt (gaugeProd G₀ (ZqG q)) := by
  refine jointExistenceWithGapAt_prod hg (ez_central q) (ez_pow_q q) fun C hm hp o S F =>
    ⟨(h C hm hp o S F).1, ?_⟩
  obtain ⟨Δ, hΔ, hev⟩ := (h C hm hp o S F).2
  refine ⟨Δ, hΔ, hev.mono fun x hx s e => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hx s e
  have hβ : 0 ≤ w₂ G₀ (ZqG q) * C.beta x.1 x.2 :=
    mul_nonneg (w_nonneg₂ G₀ (ZqG q)) (beta_nonneg hm x.1 x.2)
  have hq : (0 : ℝ) < 1 / (q : ℝ) := by
    have : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [brickSectorZ_cycleSumQ hβ]
    exact mul_pos (pow_pos hq _) h1
  · rw [brickSectorZ_cycleSumQ_two hβ]
    exact mul_pos (pow_pos hq _) h2
  · rw [brickSectorDefect_cycles_q hβ _ _ _ _ _ _ h1.ne' h2.ne']
    exact h3

/-! ## 7. On the route: P4 cut at `SO(3) × ℤ/2` and at the block products `G₀ × ℤ_q` -/

open SectorCyclesQ (ZqG)

/-- **A block product `G₀ × ℤ_q`.** -/
def IsBlockZq (g : GaugeGroup) : Prop := ∃ (G₀ : Gauge) (q : ℕ) (_ : NeZero q), g = gaugeProd G₀ (ZqG q)

/-- **The input at the block products** (open): the two halves at every simple `G₀ × ℤ_q`. -/
def BlockZqInput : Prop := ∀ (G₀ : Gauge) (q : ℕ) [NeZero q], (gaugeProd G₀ (ZqG q)).IsSimple → BlockHalvesQ G₀ q

open TwoComponent in
/-- **The input at `SO(3) × ℤ/2`** (open): the time defect of `SO(3) ⊕ 1₄` along every family, the only input
`CycleDoor.jointExistenceWithGapAt₂_of_SO` asks. -/
def SOInput₂ : Prop :=
  ∀ C : YM.Family G₂, C.Makes → C.path.levels.clock.kernel.penalty = 1 →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse, SliceDoubling.defect (G := SO) (n := C.side x.1 x.2) YM.timeAxis
        (C.beta x.1 x.2) (C.side x.1 x.2).val ≤ Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ)))

/-- **P4 off these groups** (open): the terminal at every simple group with several components other than
`SO(3) × ℤ/2` and the block products `G₀ × ℤ_q`. -/
def ComponentsOffBlock : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ¬ ConnectedStart.ConnectedGroup g → g ≠ TwoComponent.gauge₂ → ¬ IsBlockZq g →
    ConnectedStart.JointExistenceWithGapAt g

/-- **The terminal at a block product `G₀ × ℤ_q`**, from the block input, through `jointExistenceWithGapAt_cyclesQ`. -/
theorem jointExistenceWithGapAt_of_blockZq (hb : BlockZqInput) {g : GaugeGroup} (hg : g.IsSimple)
    (h : IsBlockZq g) : ConnectedStart.JointExistenceWithGapAt g := by
  obtain ⟨G₀, q, _, rfl⟩ := h
  exact jointExistenceWithGapAt_cyclesQ G₀ q hg (hb G₀ q hg)

/-- **P4 cut at `SO(3) × ℤ/2` and at the block products**: `DoorWiring.ComponentsTerminal` from the input at
`SO(3) × ℤ/2` (through `CycleDoor`), the block input (through the `ℤ_q` cycle sums) and P4 off these groups. -/
theorem componentsTerminal_of_blockZq (hs : SOInput₂) (hb : BlockZqInput) (ho : ComponentsOffBlock) :
    DoorWiring.ComponentsTerminal := by
  intro g hg hnc
  by_cases h2 : g = TwoComponent.gauge₂
  · subst h2
    exact CycleDoor.jointExistenceWithGapAt₂_of_SO hs
  · by_cases h : IsBlockZq g
    · exact jointExistenceWithGapAt_of_blockZq hb hg h
    · exact ho g hg hnc h2 h

/-- **The door**: the terminal from the connected terminal, the input at `SO(3) × ℤ/2`, the block input, and P4 off
these groups. -/
theorem jointExistenceWithGap_of_blockZq (hc : ConnectedStart.JointExistenceWithGapConnected) (hs : SOInput₂)
    (hb : BlockZqInput) (ho : ComponentsOffBlock) : JointExistenceWithGap :=
  DoorWiring.jointExistenceWithGap_of_connected hc (componentsTerminal_of_blockZq hs hb ho)

end YangMills.SectorProductQ
