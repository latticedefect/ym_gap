import YMGap.CubeChessSym

/-!
# A slab observable invariant under the cube has a cube-invariant kernel (2026-11-20)

## Where this comes from

Step S3a of `CubeSkeleton` asks the quarter slab of an orbit family with a kernel `D.pulse β` invariant under the cube.
Their kernel of a slab observable is `testB β B x y = ∫ B(S) · ∏ weight(S) d(middle)`, `S` the sequence of slices and
threads between the boundary leaves `x`, `y` (`YM/Slice/Segment.lean`). The cube acts on a sequence slice by slice
(`cubeSmul`) and thread by thread (`threadMove`); the slab weights are invariant (`CubePlaquettes`) and the measure of
the interior is preserved (`CubeAction`, `CubeInvariance`). So the kernel is invariant as soon as the observable is.

## What is here

* `seqMove`, `linksMove`, `seed_move` (the boundary leaves and the interior move together), `weight_move`,
  `weightFrame_move`, `linksMove_measurePreserving`.
* **`testB_invariant`**, **`pulse_invariant`**: a symbol invariant under `seqMove` gives a kernel invariant under the
  cube.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.CubeSkeleton

open YM YM.Lattice YM.Slice MeasureTheory YM.TimeKernel

variable {G : Gauge} {n : Side} {m : ℕ}

/-- **The cube on a sequence of slices and threads**: `g` on every slice, `threadMove g⁻¹` on every thread. -/
def seqMove (g : CubeG) (S : Sequence m G timeAxis n) : Sequence m G timeAxis n :=
  (fun i => cubeSmul g (S.1 i), fun i => threadMove g⁻¹ (S.2 i))

/-- The cube on the interior of a slab. -/
def linksMove (g : CubeG) (v : LinksIn m G timeAxis n) : LinksIn m G timeAxis n :=
  (fun i => cubeSmul g (v.1 i), fun i => threadMove g⁻¹ (v.2 i))

lemma packet_map {X : Type*} {k : ℕ} (f : X → X) (a : Fin k → X) (x y : X) :
    packet (fun i => f (a i)) (f x) (f y) = fun i => f (packet a x y i) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [packet]
  · refine Fin.cases ?_ (fun l => ?_) j
    · simp [packet]
    · simp only [packet]
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.cons_succ, Fin.cons_succ]

lemma seed_move (g : CubeG) (x y : Leaf G timeAxis n) (v : LinksIn m G timeAxis n) :
    seed (cubeSmul g x) (cubeSmul g y) (linksMove g v) = seqMove g (seed x y v) := by
  unfold seed linksMove seqMove
  simp only
  rw [packet_map]

/-- The slab weight is invariant under the cube on both slices and the thread. -/
lemma weight_move (β : ℝ) (g : CubeG) (X Y : Leaf G timeAxis n) (u : Thread G timeAxis n) :
    weight timeAxis β (cubeSmul g X) (cubeSmul g Y) (threadMove g⁻¹ u) = weight timeAxis β X Y u := by
  unfold weight evenPart
  rw [potential_cubeSmul, potential_cubeSmul, transition_cubeSmul]

lemma weightFrame_move (β : ℝ) (g : CubeG) (S : Sequence m G timeAxis n) :
    weightFrame β (seqMove g S) = weightFrame β S := by
  unfold weightFrame seqMove
  simp only
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [weight_move]

lemma linksMove_measurePreserving (g : CubeG) :
    MeasurePreserving (linksMove (m := m) (G := G) (n := n) g) (middle n timeAxis G m) (middle n timeAxis G m) := by
  have h1 : MeasurePreserving (fun (a : Fin m → Leaf G timeAxis n) i => cubeSmul g (a i))
      (Measure.pi fun _ : Fin m => trans n G timeAxis) (Measure.pi fun _ : Fin m => trans n G timeAxis) :=
    measurePreserving_pi _ _ fun _ => cubeSmul_measurePreserving g
  have h2 : MeasurePreserving (fun (a : Fin (m + 1) → Thread G timeAxis n) i => threadMove g⁻¹ (a i))
      (Measure.pi fun _ : Fin (m + 1) => threads n G timeAxis)
      (Measure.pi fun _ : Fin (m + 1) => threads n G timeAxis) :=
    measurePreserving_pi _ _ fun _ => threadMove_measurePreserving g⁻¹
  exact h1.prod h2

/-- **A symbol invariant under the cube gives an invariant kernel.** -/
theorem testB_invariant (β : ℝ) (B : FieldTest m G timeAxis n) (hB : Continuous B)
    (hinv : ∀ (g : CubeG) S, B (seqMove g S) = B S) (g : CubeG) (x y : Leaf G timeAxis n) :
    testB β B (cubeSmul g x) (cubeSmul g y) = testB β B x y := by
  have hmp := linksMove_measurePreserving (m := m) (G := G) (n := n) g
  have hc : Continuous (fun v : LinksIn m G timeAxis n => evaluated β B (seed (cubeSmul g x) (cubeSmul g y) v)) :=
    (eval_cont β B hB).comp (seed_cont.comp (show Continuous (fun v : LinksIn m G timeAxis n =>
      ((cubeSmul g x, cubeSmul g y), v)) from by fun_prop))
  unfold testB
  calc ∫ v, evaluated β B (seed (cubeSmul g x) (cubeSmul g y) v) ∂(middle n timeAxis G m)
      = ∫ v, evaluated β B (seed (cubeSmul g x) (cubeSmul g y) v)
          ∂(Measure.map (linksMove g) (middle n timeAxis G m)) := by rw [hmp.map_eq]
    _ = ∫ v, evaluated β B (seed (cubeSmul g x) (cubeSmul g y) (linksMove g v)) ∂(middle n timeAxis G m) :=
        integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hc.aestronglyMeasurable)
    _ = _ := by
        congr 1
        funext v
        rw [seed_move]
        unfold evaluated
        rw [hinv, weightFrame_move]

/-- **The kernel of a slab observable with a cube-invariant symbol is cube-invariant.** -/
theorem pulse_invariant (β : ℝ) (D : Brick timeAxis G n)
    (hinv : ∀ (g : CubeG) S, D.symbol (seqMove g S) = D.symbol S) (g : CubeG) (x y : Leaf G timeAxis n) :
    D.pulse β (cubeSmul g x) (cubeSmul g y) = D.pulse β x y :=
  testB_invariant β D.symbol D.reads hinv g x y

end YangMills.CubeSkeleton
