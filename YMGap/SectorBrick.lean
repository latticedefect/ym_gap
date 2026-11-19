import YMGap.SectorKernel

/-!
# The transfer form of their pairs by the joint flux sectors (2026-11-19)

## Where this comes from

Tom, 2026-11-19: "Yes, build it" (the transfer form of their pairs split by the joint electric-flux sectors, on their
kernel). `BrickPairs.brickQuad` gives the reflected pairs of a slab observable `D` as limits of normalised traces
`tr(A* Hᵘ A Hᵛ)` of the quadrature matrices of `heat` and of the kernel of `D`. Here each joint sector `e` of three
commuting centre twists gets its own quadrature matrices, of the sector kernels `heat_e` and `(D.pulse)_e`
(`JointFlux.jointKernel`); `SectorKernel.sum_joint_pair` makes the pairs the sums over the sectors of their limits,
and `SectorSum.SectorQuad.toSumRep` gives a transfer form that is a sum over sectors, each with its own spectrum and
its own top.

## What is here

* `sectorOf`: the joint sectors `(ZMod q)³`, numbered. **`kernelSectorQuad`** (any compact space): quadrature data
  by sectors for a positive kernel `T` and a kernel `P`, both invariant under three commuting twists, from the
  cyclic integrals of the pair.
* `centreTwists_commutes`, **`triple`**: their kernel `heat` with the centre twists on three sheets of the slice is a
  `JointFlux.Triple` (the cubic form of `JointFlux.gtriple`).
* **`brickSectorQuad`**, **`brickSumRep`**: for a slab observable `D` whose kernel is invariant under the three
  twists, the pairs of `D` at the separations `0`, `k`, `2k` have a transfer form by sectors, as a sum, on their
  kernel: on a torus, in every volume, at every `β ≥ 0`, `k ≥ 1`.
* `SumRep.recast`. `BrickSectorGap C o` (open): a rate `Δ > 0` such that for every combination, at all large
  lattices, the reflected pairs are those of a slab observable invariant under three commuting centre twists,
  and the sector spectra of `heat` have ratio `≤ e^{−Δa}` with excited part below any `ε`.
  **`sumGapFamily_of_brickSectorGap`**; door **`jointExistenceWithGap_of_brickSectorGap`** (with
  `FamilyBrickSectorGap`).

## What is left

* That the slab observable `SlabPairs.slabPairs` builds for a combination of smeared words is invariant under the
  centre twists of three sheets the smearing does not reach (the words are local and gauge invariant; at large
  lattices the support is small against the torus).
* The inputs in every sector: the ratio of the spectrum of the sector kernel of `heat` and its excited part, at the
  torus's own period.

## On the route (2026-11-19)

`kernelSectorQuad`, `triple` and `brickSumRep` are used by the route; `BrickSectorGap` is the step that
`QuarterTwist.brickSectorGap_of_sectorDefect` feeds. The route is `QuarterTwist.jointExistenceWithGap_of_sectorDefect`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.SectorBrick

open Matrix Filter MeasureTheory Function
open YM YM.Slice YM.Slice.Time YM.TimeKernel YM.Analysis YM.Wilson YM.Lattice
open YangMills.TimeDefectRoute YangMills.TransferTrace YangMills.SliceGaussLaw YangMills.TraceConcentration
open YangMills.FluxSectors YangMills.FluxCost YangMills.JointFlux YangMills.SectorKernel YangMills.SectorSum
open YangMills.BrickPairs
open scoped Topology ComplexOrder Matrix.Norms.Frobenius

/-! ## Any compact space -/

section Kernel

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  [MetricSpace X] [BorelSpace X] [CompactSpace X] [SecondCountableTopology X] {q : ℕ} [NeZero q]

/-- The joint sectors, numbered. -/
def sectorOf (q : ℕ) [NeZero q] : Fin (Fintype.card (ZMod q × ZMod q × ZMod q)) ≃ ZMod q × ZMod q × ZMod q :=
  (Fintype.equivFin _).symm

variable (ρ₀ ρ₁ ρ₂ : Twists μ q)

/-- The quadrature traces of one sector converge to its cyclic integral. -/
lemma tend_sector {T P : K X} (hT : Continuous (uncurry T)) (hP : Continuous (uncurry P))
    (e : ZMod q × ZMod q × ZMod q) (u v K₀ : ℕ) {Z : ℝ} :
    Tendsto (fun j => (trace (star (sample μ (Quad.shrink X (j + K₀)) (jointKernel ρ₀ ρ₁ ρ₂ P e))
        * sample μ (Quad.shrink X (j + K₀)) (jointKernel ρ₀ ρ₁ ρ₂ T e) ^ u
        * sample μ (Quad.shrink X (j + K₀)) (jointKernel ρ₀ ρ₁ ρ₂ P e)
        * sample μ (Quad.shrink X (j + K₀)) (jointKernel ρ₀ ρ₁ ρ₂ T e) ^ v)).re / Z) atTop
      (𝓝 ((closed μ (op (jointKernel ρ₀ ρ₁ ρ₂ P e) :: (List.replicate u (jointKernel ρ₀ ρ₁ ρ₂ T e)
        ++ jointKernel ρ₀ ρ₁ ρ₂ P e :: List.replicate v (jointKernel ρ₀ ρ₁ ρ₂ T e)))).re / Z)) := by
  have hTe : Continuous (uncurry (jointKernel ρ₀ ρ₁ ρ₂ T e)) := sector_cont (sector_cont (sector_cont hT _) _) _
  have hPe : Continuous (uncurry (jointKernel ρ₀ ρ₁ ρ₂ P e)) := sector_cont (sector_cont (sector_cont hP _) _) _
  exact (tendsto_add_atTop_iff_nat K₀).mpr
    (((Complex.continuous_re.tendsto _).comp (pair_trace_tendsto μ _ _ hTe hPe u v)).div_const Z)

/-- The sum over the sectors of the quadrature traces converges to the pair. -/
lemma tend_sum {T P : K X} (hc₀₁ : Commutes ρ₀ ρ₁) (hc₀₂ : Commutes ρ₀ ρ₂) (hc₁₂ : Commutes ρ₁ ρ₂)
    (hT₀ : Invariant ρ₀ T) (hT₁ : Invariant ρ₁ T) (hT₂ : Invariant ρ₂ T)
    (hP₀ : Invariant ρ₀ P) (hP₁ : Invariant ρ₁ P) (hP₂ : Invariant ρ₂ P)
    (hT : Continuous (uncurry T)) (hP : Continuous (uncurry P)) (u v K₀ : ℕ) {Z : ℝ} (hZ : Z ≠ 0) {m : ℂ}
    (hm : closed μ (op P :: (List.replicate u T ++ P :: List.replicate v T)) = (Z : ℂ) * m) :
    Tendsto (fun j => ∑ e : Fin (Fintype.card (ZMod q × ZMod q × ZMod q)),
      (trace (star (sample μ (Quad.shrink X (j + K₀)) (jointKernel ρ₀ ρ₁ ρ₂ P (sectorOf q e)))
        * sample μ (Quad.shrink X (j + K₀)) (jointKernel ρ₀ ρ₁ ρ₂ T (sectorOf q e)) ^ u
        * sample μ (Quad.shrink X (j + K₀)) (jointKernel ρ₀ ρ₁ ρ₂ P (sectorOf q e))
        * sample μ (Quad.shrink X (j + K₀)) (jointKernel ρ₀ ρ₁ ρ₂ T (sectorOf q e)) ^ v)).re / Z) atTop
      (𝓝 m.re) := by
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin (Fintype.card (ZMod q × ZMod q × ZMod q))))
    fun e _ => tend_sector μ ρ₀ ρ₁ ρ₂ hT hP (sectorOf q e) u v K₀ (Z := Z)
  have hlim : ∑ e : Fin (Fintype.card (ZMod q × ZMod q × ZMod q)),
      (closed μ (op (jointKernel ρ₀ ρ₁ ρ₂ P (sectorOf q e)) :: (List.replicate u (jointKernel ρ₀ ρ₁ ρ₂ T (sectorOf q e))
        ++ jointKernel ρ₀ ρ₁ ρ₂ P (sectorOf q e) :: List.replicate v (jointKernel ρ₀ ρ₁ ρ₂ T (sectorOf q e))))).re / Z
      = m.re := by
    rw [Equiv.sum_comp (sectorOf q) (fun e => (closed μ (op (jointKernel ρ₀ ρ₁ ρ₂ P e) ::
      (List.replicate u (jointKernel ρ₀ ρ₁ ρ₂ T e) ++ jointKernel ρ₀ ρ₁ ρ₂ P e
        :: List.replicate v (jointKernel ρ₀ ρ₁ ρ₂ T e)))).re / Z), ← Finset.sum_div, ← Complex.re_sum,
      sum_joint_pair ρ₀ ρ₁ ρ₂ hc₀₁ hc₀₂ hc₁₂ hT₀ hT₁ hT₂ hP₀ hP₁ hP₂ hT hP u v, hm, Complex.re_ofReal_mul,
      mul_div_cancel_left₀ _ hZ]
  rw [hlim] at hsum
  exact hsum

/-- **Quadrature data by sectors for invariant kernels.** For a positive continuous kernel `T` and a continuous
kernel `P`, both invariant under three commuting twists, with `Z > 0` and the three pairs `Z · m₀`, `Z · m₁`,
`Z · m₂`: each joint sector gets the quadrature matrices of its sector kernels. -/
def kernelSectorQuad {T P : K X} (hTr : Triple ρ₀ ρ₁ ρ₂ T) (hP₀ : Invariant ρ₀ P) (hP₁ : Invariant ρ₁ P)
    (hP₂ : Invariant ρ₂ P) (hP : Continuous (uncurry P)) (hZ1 : 0 < (closed μ [T]).re) {Z : ℝ} (hZ : 0 < Z)
    (k R : ℕ) {m0 m1 m2 : ℂ}
    (h0 : closed μ (op P :: (List.replicate 0 T ++ P :: List.replicate (R + 2 * k) T)) = (Z : ℂ) * m0)
    (h1 : closed μ (op P :: (List.replicate k T ++ P :: List.replicate (R + k) T)) = (Z : ℂ) * m1)
    (h2 : closed μ (op P :: (List.replicate (2 * k) T ++ P :: List.replicate R T)) = (Z : ℂ) * m2) :
    SectorQuad (Fintype.card (ZMod q × ZMod q × ZMod q)) k m0.re m1.re m2.re :=
  have hev := eventually_atTop.mp (eventually_trace_pos μ T hTr.cont hZ1)
  { d := fun j => (Quad.shrink X (j + hev.choose)).size
    ne := fun j => by
      have := (univ_nonempty_of_trace (hev.choose_spec (j + hev.choose) (Nat.le_add_left _ _))).card_pos
      simpa using this
    H := fun e j => sample μ (Quad.shrink X (j + hev.choose)) (jointKernel ρ₀ ρ₁ ρ₂ T (sectorOf q e))
    psd := fun e j => safe μ _ _ (hTr.nn_joint _)
    A := fun e j => sample μ (Quad.shrink X (j + hev.choose)) (jointKernel ρ₀ ρ₁ ρ₂ P (sectorOf q e))
    z := fun _ => Z
    z_pos := fun _ => hZ
    R := R
    tend0 := tend_sum μ ρ₀ ρ₁ ρ₂ hTr.c₀₁ hTr.c₀₂ hTr.c₁₂ hTr.inv₀ hTr.inv₁ hTr.inv₂ hP₀ hP₁ hP₂ hTr.cont hP
      0 (R + 2 * k) hev.choose hZ.ne' h0
    tend1 := tend_sum μ ρ₀ ρ₁ ρ₂ hTr.c₀₁ hTr.c₀₂ hTr.c₁₂ hTr.inv₀ hTr.inv₁ hTr.inv₂ hP₀ hP₁ hP₂ hTr.cont hP
      k (R + k) hev.choose hZ.ne' h1
    tend2 := tend_sum μ ρ₀ ρ₁ ρ₂ hTr.c₀₁ hTr.c₀₂ hTr.c₁₂ hTr.inv₀ hTr.inv₁ hTr.inv₂ hP₀ hP₁ hP₂ hTr.cont hP
      (2 * k) R hev.choose hZ.ne' h2 }

end Kernel

/-! ## Their kernel -/

section Wilson

variable {G : YM.Gauge} {n : YM.Lattice.Side} {q : ℕ} [NeZero q] {z : G.El}

/-- **The centre twists on two sheets of the slice commute**: their fields are central. -/
theorem centreTwists_commutes {a : Axis} (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i j : Flat a) (si sj : Per n) :
    Commutes (centreTwists a hzq i si) (centreTwists (G := G) a hzq j sj) := by
  intro m m' X
  rw [centreTwists_act, centreTwists_act, centreTwists_act, centreTwists_act]
  funext p
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← mul_assoc, sheetField_central (pow_central hz m.val) i si p]

/-- **Three sheets of the slice, with their centre twists, are a triple on their kernel.** -/
theorem triple {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i j k : Flat YM.timeAxis)
    (si sj sk : Per n) :
    Triple (centreTwists YM.timeAxis hzq i si) (centreTwists YM.timeAxis hzq j sj)
      (centreTwists YM.timeAxis hzq k sk) (heat (G := G) (n := n) YM.timeAxis β) where
  inv₀ m X Y := by
    rw [centreTwists_act, centreTwists_act]
    exact heat_sheet (pow_central hz m.val) i si β X Y
  inv₁ m X Y := by
    rw [centreTwists_act, centreTwists_act]
    exact heat_sheet (pow_central hz m.val) j sj β X Y
  inv₂ m X Y := by
    rw [centreTwists_act, centreTwists_act]
    exact heat_sheet (pow_central hz m.val) k sk β X Y
  c₀₁ := centreTwists_commutes hz hzq i j si sj
  c₀₂ := centreTwists_commutes hz hzq i k si sk
  c₁₂ := centreTwists_commutes hz hzq j k sj sk
  nn := step_positive YM.timeAxis hβ
  cont := heat_cont YM.timeAxis β

/-- **Quadrature data by sectors for a slab observable.** For `β ≥ 0`, on a torus whose time period is
`2·width + R + 2k`, and a slab observable `D` whose kernel is invariant under the centre twists of three sheets:
the pairs of `D` at the separations `0`, `k`, `2k`, by the joint sectors, on their kernel. -/
def brickSectorQuad (D : Brick YM.timeAxis G n) {β : ℝ} (hβ : 0 ≤ β) (b : Per n) {k R : ℕ}
    (h : 2 * D.width + (R + 2 * k) = n.val) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i j l : Flat YM.timeAxis)
    (si sj sl : Per n) (hD₀ : Invariant (centreTwists YM.timeAxis hzq i si) (D.pulse β))
    (hD₁ : Invariant (centreTwists YM.timeAxis hzq j sj) (D.pulse β))
    (hD₂ : Invariant (centreTwists YM.timeAxis hzq l sl) (D.pulse β)) :
    SectorQuad (Fintype.card (ZMod q × ZMod q × ZMod q)) k (brickPair D β b 0) (brickPair D β b k)
      (brickPair D β b (2 * k)) := by
  letI : @BorelSpace (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := instBorelSpaceLeaf _
  letI : @SecondCountableTopology (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace := instSecondCountableTopologyLeaf _
  letI : @CompactSpace (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (Leaf G YM.timeAxis n))
  have hP : Continuous (uncurry (D.pulse β)) := testB_cont β D.symbol D.reads
  have hZ1 : 0 < (closed (trans n G YM.timeAxis) [heat (G := G) (n := n) YM.timeAxis β]).re :=
    SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ one_pos
  exact kernelSectorQuad (trans n G YM.timeAxis) _ _ _ (triple hβ hz hzq i j l si sj sl) hD₀ hD₁ hD₂ hP hZ1
    (partition_pos (G := G) (n := n) β) k R
    (pair_closed D 0 (R + 2 * k) β b (by omega)) (pair_closed D k (R + k) β b (by omega))
    (pair_closed D (2 * k) R β b (by omega))

/-- **The transfer form by sectors of a slab observable, on their kernel** (`k ≥ 1`). -/
def brickSumRep (D : Brick YM.timeAxis G n) {β : ℝ} (hβ : 0 ≤ β) (b : Per n) {k R : ℕ} (hk : 0 < k)
    (h : 2 * D.width + (R + 2 * k) = n.val) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i j l : Flat YM.timeAxis)
    (si sj sl : Per n) (hD₀ : Invariant (centreTwists YM.timeAxis hzq i si) (D.pulse β))
    (hD₁ : Invariant (centreTwists YM.timeAxis hzq j sj) (D.pulse β))
    (hD₂ : Invariant (centreTwists YM.timeAxis hzq l sl) (D.pulse β)) :
    SumRep (Fintype.card (ZMod q × ZMod q × ZMod q)) k (brickPair D β b 0) (brickPair D β b k)
      (brickPair D β b (2 * k)) :=
  (brickSectorQuad D hβ b h hz hzq i j l si sj sl hD₀ hD₁ hD₂).toSumRep hk

end Wilson

/-! ## Along the family -/

/-- A transfer form by sectors with the same spectra, for equal pairs. -/
def _root_.YangMills.SectorSum.SumRep.recast {N k : ℕ} {P0 P1 P2 P0' P1' P2' : ℝ} (Q : SumRep N k P0 P1 P2)
    (h0 : P0' = P0) (h1 : P1' = P1) (h2 : P2' = P2) : SumRep N k P0' P1' P2' :=
  { Q with tend0 := h0 ▸ Q.tend0, tend1 := h1 ▸ Q.tend1, tend2 := h2 ▸ Q.tend2 }

/-- **The gap by sectors on their kernel, along a family (open).** A rate `Δ > 0` such that for every combination of
past tests, at all large lattices: the reflected pairs are those of a slab observable `D` whose kernel is invariant
under the centre twists of three sheets (a central `z` of order dividing `q`), and the transfer form by sectors of `D`
on their kernel has every sector's ratio eventually at most `e^{−Δa}` and its excited part eventually below any
`ε`. -/
def BrickSectorGap {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order) : Prop :=
  ∃ Δ : ℝ, 0 < Δ ∧ ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) (ε : ℝ), 0 < ε →
    ∀ᶠ x in o.fuse, ∃ (D : Brick YM.timeAxis g.core (C.side x.1 x.2)) (b : Per (C.side x.1 x.2)) (R : ℕ)
      (h : 2 * D.width + (R + 2 * (C.S.denominator x.1).val) = (C.side x.1 x.2).val)
      (_ : pairRe C x W W c = brickPair D (C.beta x.1 x.2) b 0)
      (_ : pairRe C x W (fun j => shiftTest (half + half) (W j)) c
        = brickPair D (C.beta x.1 x.2) b (C.S.denominator x.1).val)
      (_ : pairRe C x W (fun j => shiftTest (half + half + (half + half)) (W j)) c
        = brickPair D (C.beta x.1 x.2) b (2 * (C.S.denominator x.1).val))
      (q : ℕ) (_ : NeZero q) (z : g.core.El) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
      (i j l : Flat YM.timeAxis) (si sj sl : Per (C.side x.1 x.2))
      (hD₀ : Invariant (centreTwists YM.timeAxis hzq i si) (D.pulse (C.beta x.1 x.2)))
      (hD₁ : Invariant (centreTwists YM.timeAxis hzq j sj) (D.pulse (C.beta x.1 x.2)))
      (hD₂ : Invariant (centreTwists YM.timeAxis hzq l sl) (D.pulse (C.beta x.1 x.2))) (hβ : 0 ≤ C.beta x.1 x.2),
      let Q := brickSumRep D hβ b (C.S.denominator x.1).pos h hz hzq i j l si sj sl hD₀ hD₁ hD₂
      (∀ᶠ j in atTop, Q.ratio (Real.exp (-(Δ * C.S.a x.1))) j) ∧ ∀ᶠ j in atTop, Q.excited j ≤ ε

/-- **The gap by sectors on their kernel gives the gap by sectors.** -/
theorem sumGapFamily_of_brickSectorGap {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order)
    (h : BrickSectorGap C o) : SumGapFamily C o := by
  obtain ⟨Δ, hΔ, hfam⟩ := h
  refine ⟨Δ, hΔ, fun m W c ε hε => ?_⟩
  filter_upwards [hfam m W c ε hε] with x hx
  obtain ⟨D, b, R, h, h0, h1, h2, q, _, z, hz, hzq, i, j, l, si, sj, sl, hD₀, hD₁, hD₂, hβ, hr, hth⟩ := hx
  exact ⟨_, (brickSumRep D hβ b (C.S.denominator x.1).pos h hz hzq i j l si sj sl hD₀ hD₁ hD₂).recast h0 h1 h2,
    hr, hth⟩

/-- The gap by sectors on their kernel at every simple group, at the families their construction returns (open). -/
def FamilyBrickSectorGap : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes → C.path.levels.clock.kernel.penalty = 1 →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S → BrickSectorGap C o

/-- **The door by sectors on their kernel.** -/
theorem jointExistenceWithGap_of_brickSectorGap (h : FamilyBrickSectorGap) : JointExistenceWithGap :=
  jointExistenceWithGap_of_sumGap fun g hg C hm hp o S F => sumGapFamily_of_brickSectorGap C o (h g hg C hm hp o S F)

end YangMills.SectorBrick
