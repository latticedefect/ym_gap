import YMGap.CubeAction

/-!
# The slab kernel under the cube: reduced to the plaquette sums (2026-11-20)

## Where this comes from

Step S2 of `CubeSkeleton`: `heat β (g • X) (g • Y) = heat β X Y`. Their slab kernel is
`heat β X Y = ∫ evenPart X · e^{−β transition X Y u} · evenPart Y d(threads)(u)` (`YM/Slice/Positive.lean`,
`Hamilton.lean`), with `evenPart` the exponential of the spatial plaquette sum `potential` and `transition` the sum over
the time plaquettes of the slab. A cube move keeps the time axis, so on the time links of the slab (the thread, one link
per row) it is a permutation of the rows without inversion.

## What is here

* `rowMap` (the rows permuted by a cube move; `rowMap_injective`), **`threadMove`** (the thread pulled back),
  **`threadMove_measurePreserving`** (it preserves their `threads n G timeAxis`).
* **`heat_of_invariant`**: if the plaquette sums are invariant, `potential (g • X) = potential X` and
  `transition (g • X) (g • Y) (threadMove g⁻¹ u) = transition X Y u`, then `heat` is invariant (the change of variables
  along `threadMove`).

## Not here

The two plaquette identities (`CubeSkeleton.potential_cubeSmul`, `transition_cubeSmul`): the cube permutes the
plaquettes of a slice and of a slab, and `G.price` is invariant under the conjugation and inversion that relabel a
plaquette's holonomy (their `Wilson.energy_pull` on the whole lattice is the same statement summed over all slabs).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.CubeSkeleton

open YM YM.Lattice YM.Slice MeasureTheory

variable {G : Gauge} {n : Side}

/-- **The rows permuted by a cube move**: the row of `s · (plane 0 v)`. -/
def rowMap (s : CubeG) (v : Row timeAxis n) : Row timeAxis n := drop timeAxis ((s : Signed).act (plane timeAxis 0 v))

lemma rowMap_injective (s : CubeG) : Function.Injective (rowMap (n := n) s) := by
  intro v w h
  have hv : plane timeAxis (0 : Per n) v = plane timeAxis 0 w := by
    apply (s : Signed).act_injective
    rw [← plane_from timeAxis ((s : Signed).act (plane timeAxis 0 v)),
      ← plane_from timeAxis ((s : Signed).act (plane timeAxis 0 w))]
    unfold rowMap at h
    rw [h, act_time, act_time, plane_pos, plane_pos]
  have := congrArg (drop timeAxis) hv
  rwa [dropped, dropped] at this

/-- **The thread pulled back by a cube move**: the time link of the row `v` is that of `rowMap s v`. -/
def threadMove (s : CubeG) (u : Thread G timeAxis n) : Thread G timeAxis n := fun v => u (rowMap s v)

/-- **A cube move preserves their thread measure** (a permutation of the rows). -/
theorem threadMove_measurePreserving (s : CubeG) :
    MeasurePreserving (threadMove (G := G) (n := n) s) (threads n G timeAxis) (threads n G timeAxis) := by
  let e : Equiv.Perm (Row timeAxis n) := Equiv.ofBijective (rowMap s) ⟨rowMap_injective s,
    Finite.injective_iff_surjective.mp (rowMap_injective s)⟩
  show MeasurePreserving _ (Measure.pi fun _ : Row timeAxis n => G.probHaar)
    (Measure.pi fun _ : Row timeAxis n => G.probHaar)
  have hm := measurePreserving_piCongrLeft (fun _ : Row timeAxis n => G.probHaar) e.symm
  convert hm using 1
  funext u v
  simp [threadMove, e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]

/-- **The slab kernel is invariant once the plaquette sums are**: the change of variables along `threadMove g⁻¹`. -/
theorem heat_of_invariant (β : ℝ) (g : CubeG)
    (hpot : ∀ X : Leaf G timeAxis n, potential timeAxis (cubeSmul g X) = potential timeAxis X)
    (htr : ∀ (X Y : Leaf G timeAxis n) (u : Thread G timeAxis n),
      transition timeAxis (cubeSmul g X) (cubeSmul g Y) (threadMove g⁻¹ u) = transition timeAxis X Y u)
    (X Y : Leaf G timeAxis n) :
    heat timeAxis β (cubeSmul g X) (cubeSmul g Y) = heat timeAxis β X Y := by
  have hmp := threadMove_measurePreserving (G := G) (n := n) g⁻¹
  unfold heat
  have hw : ∀ u, weight timeAxis β (cubeSmul g X) (cubeSmul g Y) (threadMove g⁻¹ u) = weight timeAxis β X Y u := by
    intro u
    unfold weight evenPart
    rw [hpot, hpot, htr]
  have hcont : Continuous (fun u : Thread G timeAxis n =>
      ((weight timeAxis β (cubeSmul g X) (cubeSmul g Y) u : ℝ) : ℂ)) := by
    have h := (weight_cont timeAxis (G := G) (n := n) β).comp
      (show Continuous (fun u : Thread G timeAxis n => (cubeSmul g X, cubeSmul g Y, u)) from by fun_prop)
    exact Complex.continuous_ofReal.comp h
  calc ∫ u, ((weight timeAxis β (cubeSmul g X) (cubeSmul g Y) u : ℝ) : ℂ) ∂(threads n G timeAxis)
      = ∫ u, ((weight timeAxis β (cubeSmul g X) (cubeSmul g Y) u : ℝ) : ℂ)
          ∂(Measure.map (threadMove g⁻¹) (threads n G timeAxis)) := by rw [hmp.map_eq]
    _ = ∫ u, ((weight timeAxis β (cubeSmul g X) (cubeSmul g Y) (threadMove g⁻¹ u) : ℝ) : ℂ)
          ∂(threads n G timeAxis) :=
        integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hcont.aestronglyMeasurable)
    _ = _ := by simp_rw [hw]

end YangMills.CubeSkeleton
