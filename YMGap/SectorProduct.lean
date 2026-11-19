import YMGap.SectorStart
import YMGap.TwistProduct

/-!
# At `SO(3) × ℤ/2` the sectors' time defects split: `SO(3) ⊕ 1₄` plus the `ℤ/2` sectors (2026-11-19)

## Where this comes from

Tom, 2026-11-19: "Yes, start it" (the product split of the sectors' time defects at `SO(3) × ℤ/2`, after
`SectorStart`). `TwistProduct.twistZ_eq₂` factors the cubic twisted torus of `SO(3) × ℤ/2` through `Psi`; the sector
door asks the sectors' partition functions at the time periods `n` and `2n` on the spatial cube, traces of the slice
kernel, the second not cubic. So the split is made on the slices.

## What is here

* `leafΦ`, `threadΦ`: a leaf and a thread of `SO(3) × ℤ/2` from leaves and threads of the two factors (`Phi`
  pointwise). `smallLoop_Φ`, `connect_Φ`, `potential_Φ`, `transition_Φ`, **`weight_Φ`**: the transfer weight of the
  product is the weight of `SO(3) ⊕ 1₄` at `β` times that of `ℤ/2` at `4β/7` (`TwoComponent.price_Phi`).
  `mp_leaf`, `mp_thread`: their Haar measures factor. **`heat_Φ`**: `heat₂(β) = heat_{SO}(β) ⊗ heat_{ℤ/2}(4β/7)`.
* `z₂ = Phi (1, −1)`, central of order two; **`act_Φ`**: its centre twist on a sheet acts on the `ℤ/2` factor only.
* **`sector_Φ`**, `jointKernel_Φ`: a product kernel's sector kernels are the first factor times the second's.
  **`closed_Φ`**: the cyclic integral of a product kernel is the product of the cyclic integrals. `closed_im`: a
  real kernel has real cyclic integrals.
* **`brickSectorZ₂`**, **`brickSectorDefect₂`**: at `SO(3) × ℤ/2`, with the twist by `z₂`, every joint sector's
  partition function is `SO(3) ⊕ 1₄`'s times the `ℤ/2` sector's at `4β/7`, and its time defect is `SO(3) ⊕ 1₄`'s time
  defect plus the `ℤ/2` sector's.
* **`sectorDefectGap₂`**: along a family of `SO(3) × ℤ/2`, the time defect of `SO(3) ⊕ 1₄` and those of the `ℤ/2`
  sectors falling like `e^{−ΔP}` give `QuarterTwist.SectorDefectGap`. **`jointExistenceWithGapAt₂`**: the terminal at
  `SO(3) × ℤ/2` from these two.

## What it means

At the two-component group the sector door asks two things: line A's time defect at the connected group
`SO(3) ⊕ 1₄` on the family's tori, and the time defects of the electric-flux sectors of the `ℤ/2` field at coupling
`4β/7`. The second is a weak-coupling `ℤ/2` statement; the degenerate vacua sit in different sectors.

## Not here

The `ℤ/2` sectors' time defects (a cluster expansion in the time direction, with characters for `e ≠ 0`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.SectorProduct

open MeasureTheory Filter Function
open YM YM.Lattice YM.Wilson YM.Slice YM.TimeKernel
open YangMills.Z2Gauge YangMills.TwoComponent YangMills.FluxSectors YangMills.FluxCost YangMills.JointFlux
open YangMills.SectorRatio YangMills.QuarterTwist YangMills.SliceGaussLaw YangMills.TimeDefectRoute
open scoped Topology Matrix.Norms.Frobenius

/-! ## The slices of the product -/

section slices

variable {a : Axis} {n : Side}

/-- A leaf of `SO(3) × ℤ/2` from leaves of the factors. -/
def leafΦ (X : Leaf SO a n) (Y : Leaf Z2G a n) : Leaf G₂ a n := fun p => Phi (X p, Y p)

/-- A thread of `SO(3) × ℤ/2` from threads of the factors. -/
def threadΦ (u : Thread SO a n) (v : Thread Z2G a n) : Thread G₂ a n := fun p => Phi (u p, v p)

lemma smallLoop_Φ (X : Leaf SO a n) (Y : Leaf Z2G a n) (f : SmallFace a n) :
    smallLoop a (leafΦ X Y) f = Phi (smallLoop a X f, smallLoop a Y f) := by
  simp only [smallLoop, leafΦ, ← map_inv, ← map_mul]
  congr 1

lemma connect_Φ (X₁ Y₁ : Leaf SO a n) (X₂ Y₂ : Leaf Z2G a n) (u₁ : Thread SO a n) (u₂ : Thread Z2G a n)
    (p : Tile a n) :
    connect a (leafΦ X₁ X₂) (leafΦ Y₁ Y₂) (threadΦ u₁ u₂) p
      = Phi (connect a X₁ Y₁ u₁ p, connect a X₂ Y₂ u₂ p) := by
  simp only [connect, leafΦ, threadΦ, ← map_inv, ← map_mul]
  congr 1

lemma potential_Φ (X : Leaf SO a n) (Y : Leaf Z2G a n) :
    potential a (leafΦ X Y) = potential a X + 4 / 7 * potential a Y := by
  unfold potential
  simp_rw [smallLoop_Φ, price_Phi]
  rw [Finset.sum_add_distrib, Finset.mul_sum]

lemma transition_Φ (X₁ Y₁ : Leaf SO a n) (X₂ Y₂ : Leaf Z2G a n) (u₁ : Thread SO a n) (u₂ : Thread Z2G a n) :
    transition a (leafΦ X₁ X₂) (leafΦ Y₁ Y₂) (threadΦ u₁ u₂)
      = transition a X₁ Y₁ u₁ + 4 / 7 * transition a X₂ Y₂ u₂ := by
  unfold transition
  simp_rw [connect_Φ, price_Phi]
  rw [Finset.sum_add_distrib, Finset.mul_sum]

/-- **The transfer weight of the product splits**: `SO(3) ⊕ 1₄` at `β` times `ℤ/2` at `4β/7`. -/
theorem weight_Φ (β : ℝ) (X₁ Y₁ : Leaf SO a n) (X₂ Y₂ : Leaf Z2G a n) (u₁ : Thread SO a n)
    (u₂ : Thread Z2G a n) :
    Slice.weight a β (leafΦ X₁ X₂) (leafΦ Y₁ Y₂) (threadΦ u₁ u₂)
      = Slice.weight a β X₁ Y₁ u₁ * Slice.weight a (4 / 7 * β) X₂ Y₂ u₂ := by
  unfold Slice.weight evenPart
  rw [potential_Φ, potential_Φ, transition_Φ]
  simp only [← Real.exp_add]
  congr 1
  ring

/-- Their Haar measure on the leaves of the product is the product of the factors'. -/
theorem mp_leaf : MeasurePreserving (fun x : Leaf SO a n × Leaf Z2G a n => leafΦ x.1 x.2)
    ((trans n SO a).prod (trans n Z2G a)) (trans n G₂ a) := by
  have h1 := measurePreserving_arrowProdEquivProdArrow SO.El Z2G.El (Tile a n)
    (fun _ => SO.probHaar) (fun _ => Z2G.probHaar)
  have h2 := h1.symm (MeasurableEquiv.arrowProdEquivProdArrow SO.El Z2G.El (Tile a n))
  have h3 := measurePreserving_pi (fun _ : Tile a n => SO.probHaar.prod Z2G.probHaar)
    (fun _ => G₂.probHaar) (fun _ => measurePreserving_Phi)
  exact h3.comp h2

/-- Their Haar measure on the threads of the product is the product of the factors'. -/
theorem mp_thread : MeasurePreserving (fun x : Thread SO a n × Thread Z2G a n => threadΦ x.1 x.2)
    ((threads n SO a).prod (threads n Z2G a)) (threads n G₂ a) := by
  have h1 := measurePreserving_arrowProdEquivProdArrow SO.El Z2G.El (Row a n)
    (fun _ => SO.probHaar) (fun _ => Z2G.probHaar)
  have h2 := h1.symm (MeasurableEquiv.arrowProdEquivProdArrow SO.El Z2G.El (Row a n))
  have h3 := measurePreserving_pi (fun _ : Row a n => SO.probHaar.prod Z2G.probHaar)
    (fun _ => G₂.probHaar) (fun _ => measurePreserving_Phi)
  exact h3.comp h2

/-- **Their transfer kernel of the product splits**: `heat₂(β) = heat_{SO}(β) ⊗ heat_{ℤ/2}(4β/7)`. -/
theorem heat_Φ (β : ℝ) (X₁ Y₁ : Leaf SO a n) (X₂ Y₂ : Leaf Z2G a n) :
    heat a β (leafΦ X₁ X₂) (leafΦ Y₁ Y₂) = heat a β X₁ Y₁ * heat a (4 / 7 * β) X₂ Y₂ := by
  unfold heat
  have hmp := mp_thread (a := a) (n := n)
  have hc : Continuous fun u : Thread G₂ a n => ((Slice.weight a β (leafΦ X₁ X₂) (leafΦ Y₁ Y₂) u : ℝ) : ℂ) := by
    fun_prop
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hc.aestronglyMeasurable]
  simp only [weight_Φ, Complex.ofReal_mul]
  exact integral_prod_mul (fun u => ((Slice.weight a β X₁ Y₁ u : ℝ) : ℂ))
    (fun v => ((Slice.weight a (4 / 7 * β) X₂ Y₂ v : ℝ) : ℂ))

/-- Their kernel is real. -/
lemma heat_im {G : YM.Gauge} (β : ℝ) (X Y : Leaf G a n) : (heat a β X Y).im = 0 := by
  unfold heat
  rw [integral_complex_ofReal]
  exact Complex.ofReal_im _

end slices

/-! ## The central twist of the product -/

/-- The central element `diag(1₃, −1₄)` of `SO(3) × ℤ/2`. -/
def z₂ : G₂.El := Phi (1, negEl)

lemma negEl_comm (s : Z2G.El) : negEl * s = s * negEl := by
  rcases el_cases s with rfl | rfl <;> simp

lemma negEl_sq : negEl ^ 2 = 1 := by rw [sq, negEl_mul_self]

theorem z₂_central : ∀ h : G₂.El, z₂ * h = h * z₂ := by
  intro h
  obtain ⟨x, rfl⟩ := Phi_surjective h
  rw [z₂, ← map_mul, ← map_mul]
  congr 1
  exact Prod.ext (by simp) (negEl_comm x.2)

theorem z₂_sq : z₂ ^ 2 = 1 := by
  rw [z₂, ← map_pow]
  have : ((1 : SO.El), negEl) ^ 2 = 1 := Prod.ext (by simp) (by rw [sq, Prod.snd_mul, Prod.snd_one]; exact negEl_mul_self)
  rw [this, map_one]

section twists

variable {a : Axis} {n : Side}

/-- **The centre twist of the product acts on the `ℤ/2` factor only.** -/
theorem act_Φ (i : Flat a) (s : Per n) (k : ZMod 2) (X : Leaf SO a n) (Y : Leaf Z2G a n) :
    (centreTwists a z₂_sq i s).act k (leafΦ X Y) = leafΦ X ((centreTwists a negEl_sq i s).act k Y) := by
  rw [centreTwists_act, centreTwists_act]
  funext p
  simp only [Pi.mul_apply, leafΦ, sheetField, z₂]
  split_ifs
  · rw [← map_pow, ← map_mul]
    congr 1
    ext
    · simp
    · rfl
  · rw [one_mul, one_mul]

end twists

/-! ## Product kernels and their sectors -/

section product

variable {a : Axis} {n : Side}

/-- **A product kernel's sector kernel** is the first factor times the second factor's sector kernel. -/
theorem sector_Φ (ρ : Twists (trans n G₂ a) 2) (ρ' : Twists (trans n Z2G a) 2)
    (hρ : ∀ k X Y, ρ.act k (leafΦ X Y) = leafΦ X (ρ'.act k Y))
    (Kt : K (Leaf G₂ a n)) (K₁ : K (Leaf SO a n)) (K₂ : K (Leaf Z2G a n))
    (hK : ∀ X₁ X₂ Y₁ Y₂, Kt (leafΦ X₁ X₂) (leafΦ Y₁ Y₂) = K₁ X₁ Y₁ * K₂ X₂ Y₂) (e : ZMod 2) :
    ∀ X₁ X₂ Y₁ Y₂, sector ρ Kt e (leafΦ X₁ X₂) (leafΦ Y₁ Y₂) = K₁ X₁ Y₁ * sector ρ' K₂ e X₂ Y₂ := by
  intro X₁ X₂ Y₁ Y₂
  unfold sector
  simp_rw [hρ, hK]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- A product kernel's joint sector kernels. -/
theorem jointKernel_Φ (ρ₀ ρ₁ ρ₂ : Twists (trans n G₂ a) 2) (ρ₀' ρ₁' ρ₂' : Twists (trans n Z2G a) 2)
    (h₀ : ∀ k X Y, ρ₀.act k (leafΦ X Y) = leafΦ X (ρ₀'.act k Y))
    (h₁ : ∀ k X Y, ρ₁.act k (leafΦ X Y) = leafΦ X (ρ₁'.act k Y))
    (h₂ : ∀ k X Y, ρ₂.act k (leafΦ X Y) = leafΦ X (ρ₂'.act k Y))
    (Kt : K (Leaf G₂ a n)) (K₁ : K (Leaf SO a n)) (K₂ : K (Leaf Z2G a n))
    (hK : ∀ X₁ X₂ Y₁ Y₂, Kt (leafΦ X₁ X₂) (leafΦ Y₁ Y₂) = K₁ X₁ Y₁ * K₂ X₂ Y₂) (e : ZMod 2 × ZMod 2 × ZMod 2) :
    ∀ X₁ X₂ Y₁ Y₂, jointKernel ρ₀ ρ₁ ρ₂ Kt e (leafΦ X₁ X₂) (leafΦ Y₁ Y₂)
      = K₁ X₁ Y₁ * jointKernel ρ₀' ρ₁' ρ₂' K₂ e X₂ Y₂ := by
  unfold jointKernel kernel₂
  exact sector_Φ ρ₂ ρ₂' h₂ _ K₁ _ (sector_Φ ρ₁ ρ₁' h₁ _ K₁ _ (sector_Φ ρ₀ ρ₀' h₀ Kt K₁ K₂ hK e.1) e.2.1) e.2.2

/-- Their Haar measure on tuples of leaves of the product is the product of the factors'. -/
theorem mp_tuple (M : ℕ) : MeasurePreserving
    (fun x : (Fin M → Leaf SO a n) × (Fin M → Leaf Z2G a n) => fun i => leafΦ (x.1 i) (x.2 i))
    ((Measure.pi fun _ : Fin M => trans n SO a).prod (Measure.pi fun _ : Fin M => trans n Z2G a))
    (Measure.pi fun _ : Fin M => trans n G₂ a) := by
  have h1 := measurePreserving_arrowProdEquivProdArrow (Leaf SO a n) (Leaf Z2G a n) (Fin M)
    (fun _ => trans n SO a) (fun _ => trans n Z2G a)
  have h2 := h1.symm (MeasurableEquiv.arrowProdEquivProdArrow (Leaf SO a n) (Leaf Z2G a n) (Fin M))
  have h3 := measurePreserving_pi (fun _ : Fin M => (trans n SO a).prod (trans n Z2G a))
    (fun _ => trans n G₂ a) (fun _ => mp_leaf)
  exact h3.comp h2

/-- **The cyclic integral of a product kernel is the product of the cyclic integrals.** -/
theorem closed_Φ (Kt : K (Leaf G₂ a n)) (K₁ : K (Leaf SO a n)) (K₂ : K (Leaf Z2G a n))
    (hK : ∀ X₁ X₂ Y₁ Y₂, Kt (leafΦ X₁ X₂) (leafΦ Y₁ Y₂) = K₁ X₁ Y₁ * K₂ X₂ Y₂)
    (hc : Continuous (uncurry Kt)) (M : ℕ) :
    closed (trans n G₂ a) (List.replicate M Kt)
      = closed (trans n SO a) (List.replicate M K₁) * closed (trans n Z2G a) (List.replicate M K₂) := by
  rw [closed_replicate, closed_replicate, closed_replicate]
  unfold closedF
  have hmp := mp_tuple (a := a) (n := n) M
  have hcy : Continuous (cycle (fun _ : Fin M => Kt)) := cont_cycle _ fun _ => hc
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hcy.aestronglyMeasurable]
  have hprod : ∀ x : (Fin M → Leaf SO a n) × (Fin M → Leaf Z2G a n),
      cycle (fun _ : Fin M => Kt) (fun i => leafΦ (x.1 i) (x.2 i))
        = cycle (fun _ : Fin M => K₁) x.1 * cycle (fun _ : Fin M => K₂) x.2 := by
    intro x
    unfold cycle
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => hK _ _ _ _
  simp_rw [hprod]
  exact integral_prod_mul (cycle (fun _ : Fin M => K₁)) (cycle (fun _ : Fin M => K₂))

/-- **A real kernel has real cyclic integrals.** -/
lemma closed_im {G : YM.Gauge} (Kt : K (Leaf G a n)) (hK : ∀ X Y, (Kt X Y).im = 0) (M : ℕ) :
    (closed (trans n G a) (List.replicate M Kt)).im = 0 := by
  rw [closed_replicate]
  unfold closedF
  have h : ∀ p : Fin M → Leaf G a n, cycle (fun _ : Fin M => Kt) p
      = ((∏ i, (Kt (p i) (p (finRotate M i))).re : ℝ) : ℂ) := by
    intro p
    unfold cycle
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun i _ => Complex.ext rfl (by rw [hK]; rfl)
  simp_rw [h]
  rw [integral_complex_ofReal]
  exact Complex.ofReal_im _

end product

/-! ## The sectors of `SO(3) × ℤ/2` -/

section sectors

variable {n : Side}

/-- **The joint sector kernels of the product**: `SO(3) ⊕ 1₄`'s kernel times the `ℤ/2` sector kernel at `4β/7`. -/
theorem jointHeat_Φ (β : ℝ) (i j l : Flat YM.timeAxis) (s : Per n) (e : ZMod 2 × ZMod 2 × ZMod 2) :
    ∀ X₁ X₂ Y₁ Y₂, jointKernel (centreTwists YM.timeAxis z₂_sq i s) (centreTwists YM.timeAxis z₂_sq j s)
        (centreTwists YM.timeAxis z₂_sq l s) (heat (G := G₂) (n := n) YM.timeAxis β) e
        (leafΦ X₁ X₂) (leafΦ Y₁ Y₂)
      = heat (G := SO) (n := n) YM.timeAxis β X₁ Y₁
        * jointKernel (centreTwists YM.timeAxis negEl_sq i s) (centreTwists YM.timeAxis negEl_sq j s)
          (centreTwists YM.timeAxis negEl_sq l s) (heat (G := Z2G) (n := n) YM.timeAxis (4 / 7 * β)) e X₂ Y₂ :=
  jointKernel_Φ _ _ _ _ _ _ (act_Φ i s) (act_Φ j s) (act_Φ l s) _ _ _
    (fun X₁ X₂ Y₁ Y₂ => heat_Φ β X₁ Y₁ X₂ Y₂) e

/-- **Every joint sector's partition function at `SO(3) × ℤ/2` splits**: `SO(3) ⊕ 1₄`'s at `β` times the `ℤ/2`
sector's at `4β/7`. -/
theorem brickSectorZ₂ {β : ℝ} (hβ : 0 ≤ β) (i j l : Flat YM.timeAxis) (s : Per n)
    (e : ZMod 2 × ZMod 2 × ZMod 2) (M : ℕ) :
    brickSectorZ (G := G₂) (n := n) β z₂_sq i j l s e M
      = (periodZ (G := SO) (n := n) YM.timeAxis β M).re
        * brickSectorZ (G := Z2G) (n := n) (4 / 7 * β) negEl_sq i j l s e M := by
  letI : @BorelSpace (Leaf G₂ YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G₂ YM.timeAxis n)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := instBorelSpaceLeaf _
  letI : @SecondCountableTopology (Leaf G₂ YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G₂ YM.timeAxis n)).toUniformSpace.toTopologicalSpace := instSecondCountableTopologyLeaf _
  letI : @CompactSpace (Leaf G₂ YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G₂ YM.timeAxis n)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (Leaf G₂ YM.timeAxis n))
  have hc := (SectorBrick.triple (G := G₂) (n := n) hβ z₂_central z₂_sq i j l s s s).cont_joint e
  have h := closed_Φ _ _ _ (jointHeat_Φ β i j l s e) hc M
  unfold brickSectorZ periodZ
  rw [h, Complex.mul_re, closed_im _ (heat_im β) M, zero_mul, sub_zero]

/-- **Every joint sector's time defect at `SO(3) × ℤ/2` splits**: `SO(3) ⊕ 1₄`'s time defect at `β` plus the `ℤ/2`
sector's at `4β/7`. -/
theorem brickSectorDefect₂ {β : ℝ} (hβ : 0 ≤ β) (i j l : Flat YM.timeAxis) (s : Per n)
    (e : ZMod 2 × ZMod 2 × ZMod 2) {M : ℕ} (hM : 0 < M)
    (h1 : 0 < brickSectorZ (G := Z2G) (n := n) (4 / 7 * β) negEl_sq i j l s e M)
    (h2 : 0 < brickSectorZ (G := Z2G) (n := n) (4 / 7 * β) negEl_sq i j l s e (2 * M)) :
    brickSectorDefect (G := G₂) (n := n) β z₂_sq i j l s e M
      = SliceDoubling.defect (G := SO) (n := n) YM.timeAxis β M
        + brickSectorDefect (G := Z2G) (n := n) (4 / 7 * β) negEl_sq i j l s e M := by
  have hS1 := SliceDoubling.periodZ_pos (G := SO) (n := n) YM.timeAxis β hβ hM
  have hS2 := SliceDoubling.periodZ_pos (G := SO) (n := n) YM.timeAxis β hβ (show 0 < 2 * M by omega)
  have eZ : ∀ L, brickSectorZ (G := G₂) (n := n) β z₂_sq i j l s e L
      = (periodZ (G := SO) (n := n) YM.timeAxis β L).re
        * brickSectorZ (G := Z2G) (n := n) (4 / 7 * β) negEl_sq i j l s e L := brickSectorZ₂ hβ i j l s e
  have hD : ∀ (G : YM.Gauge) (β' : ℝ) (z : G.El) (hzq : z ^ 2 = 1) (L : ℕ),
      brickSectorDefect (G := G) (n := n) β' hzq i j l s e L
        = 2 * Real.log (brickSectorZ (G := G) (n := n) β' hzq i j l s e L)
          - Real.log (brickSectorZ (G := G) (n := n) β' hzq i j l s e (2 * L)) := fun _ _ _ _ _ => rfl
  rw [hD, hD, eZ, eZ, Real.log_mul hS1.ne' h1.ne', Real.log_mul hS2.ne' h2.ne']
  unfold SliceDoubling.defect
  ring

end sectors

/-! ## The door at `SO(3) × ℤ/2` -/

/-- The three spatial directions. -/
def ax0 : Flat YM.timeAxis := ⟨0, by decide⟩
def ax1 : Flat YM.timeAxis := ⟨1, by decide⟩
def ax2 : Flat YM.timeAxis := ⟨2, by decide⟩

/-- **The two halves give the sector input at `SO(3) × ℤ/2`.** Along a family of `SO(3) × ℤ/2`: the time defect of
`SO(3) ⊕ 1₄` on its tori at its couplings falling like `e^{−ΔP}`, and every `ℤ/2` sector at `4β/7` with positive
partition functions and time defect falling like `e^{−ΔP}`. -/
theorem sectorDefectGap₂ (C : YM.Family G₂) (hm : C.Makes) (o : YM.Extraction.Order)
    (hSO : ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse, SliceDoubling.defect (G := SO) (n := C.side x.1 x.2) YM.timeAxis
      (C.beta x.1 x.2) (C.side x.1 x.2).val ≤ Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ))))
    (hZ : ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse, ∀ (s : Per (C.side x.1 x.2)) (e : ZMod 2 × ZMod 2 × ZMod 2),
      0 < brickSectorZ (G := Z2G) (n := C.side x.1 x.2) (4 / 7 * C.beta x.1 x.2) negEl_sq ax0 ax1 ax2 s e
        (C.side x.1 x.2).val ∧
      0 < brickSectorZ (G := Z2G) (n := C.side x.1 x.2) (4 / 7 * C.beta x.1 x.2) negEl_sq ax0 ax1 ax2 s e
        (2 * (C.side x.1 x.2).val) ∧
      brickSectorDefect (G := Z2G) (n := C.side x.1 x.2) (4 / 7 * C.beta x.1 x.2) negEl_sq ax0 ax1 ax2 s e
        (C.side x.1 x.2).val ≤ Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ)))) :
    SectorDefectGap (g := gauge₂) 2 z₂ z₂_sq ax0 ax1 ax2 C o := by
  obtain ⟨Δ₁, hΔ₁, hS⟩ := hSO
  obtain ⟨Δ₂, hΔ₂, hZ'⟩ := hZ
  set Δ := min Δ₁ Δ₂ with hΔdef
  have hΔ : 0 < Δ := lt_min hΔ₁ hΔ₂
  obtain ⟨P₀, hP₀⟩ := exists_nat_gt (2 * Real.log 2 / Δ)
  refine ⟨Δ / 2, by positivity, ?_⟩
  filter_upwards [hS, hZ', eventually_period_ge C o P₀] with x hs hz hp s e
  have hβ := beta_nonneg hm x.1 x.2
  have hn : 0 < (C.side x.1 x.2).val := PNat.pos _
  obtain ⟨hz1, hz2, hzd⟩ := hz s e
  have hS1 := SliceDoubling.periodZ_pos (G := SO) (n := C.side x.1 x.2) YM.timeAxis _ hβ hn
  have hS2 := SliceDoubling.periodZ_pos (G := SO) (n := C.side x.1 x.2) YM.timeAxis _ hβ
    (show 0 < 2 * (C.side x.1 x.2).val by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [show brickSectorZ (G := gauge₂.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) z₂_sq ax0 ax1 ax2 s e
        (C.side x.1 x.2).val = _ from brickSectorZ₂ hβ ax0 ax1 ax2 s e _]
    exact mul_pos hS1 hz1
  · rw [show brickSectorZ (G := gauge₂.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) z₂_sq ax0 ax1 ax2 s e
        (2 * (C.side x.1 x.2).val) = _ from brickSectorZ₂ hβ ax0 ax1 ax2 s e _]
    exact mul_pos hS2 hz2
  · rw [show brickSectorDefect (G := gauge₂.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) z₂_sq ax0 ax1 ax2 s e
        (C.side x.1 x.2).val = _ from brickSectorDefect₂ hβ ax0 ax1 ax2 s e hn hz1 hz2]
    have hP0' : (P₀ : ℝ) ≤ (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) := by exact_mod_cast hp
    set P : ℝ := (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) with hPdef
    have hP0 : (P₀ : ℝ) ≤ P := hP0'
    have hPpos : 0 ≤ P := by positivity
    have h1 : Real.exp (-(Δ₁ * P)) ≤ Real.exp (-(Δ * P)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left Δ₁ Δ₂])
    have h2 : Real.exp (-(Δ₂ * P)) ≤ Real.exp (-(Δ * P)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right Δ₁ Δ₂])
    -- `2 e^{−ΔP} ≤ e^{−(Δ/2)P}` once `(Δ/2)P ≥ log 2`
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

/-- **The terminal at `SO(3) × ℤ/2` from its two halves**: along every family their construction returns for
`SO(3) × ℤ/2`, the time defect of `SO(3) ⊕ 1₄` and those of the `ℤ/2` electric-flux sectors at `4β/7` falling like
`e^{−ΔP}`. -/
theorem jointExistenceWithGapAt₂
    (h : ∀ C : YM.Family G₂, C.Makes → C.path.levels.clock.kernel.penalty = 1 →
      ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
        (∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse, SliceDoubling.defect (G := SO) (n := C.side x.1 x.2) YM.timeAxis
          (C.beta x.1 x.2) (C.side x.1 x.2).val ≤ Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ)))) ∧
        (∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse, ∀ (s : Per (C.side x.1 x.2)) (e : ZMod 2 × ZMod 2 × ZMod 2),
          0 < brickSectorZ (G := Z2G) (n := C.side x.1 x.2) (4 / 7 * C.beta x.1 x.2) negEl_sq ax0 ax1 ax2 s e
            (C.side x.1 x.2).val ∧
          0 < brickSectorZ (G := Z2G) (n := C.side x.1 x.2) (4 / 7 * C.beta x.1 x.2) negEl_sq ax0 ax1 ax2 s e
            (2 * (C.side x.1 x.2).val) ∧
          brickSectorDefect (G := Z2G) (n := C.side x.1 x.2) (4 / 7 * C.beta x.1 x.2) negEl_sq ax0 ax1 ax2 s e
            (C.side x.1 x.2).val ≤ Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ))))) :
    ConnectedStart.JointExistenceWithGapAt gauge₂ :=
  SectorSum.jointExistenceWithGapAt_of_sumGapAt gauge₂ isSimple₂ fun C hm hp o S F =>
    SectorBrick.sumGapFamily_of_brickSectorGap C o
      (brickSectorGap_of_sectorDefect isSimple₂ C hm o S F 2 z₂ z₂_central z₂_sq ax0 ax1 ax2
        (sectorDefectGap₂ C hm o (h C hm hp o S F).1 (h C hm hp o S F).2))

end YangMills.SectorProduct
