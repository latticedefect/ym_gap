import YMGap.CubeInvariance

/-!
# The plaquette sums of a slice and of a slab are invariant under the cube (2026-11-20)

## Where this comes from

Steps S2a and S2b of `CubeSkeleton`: with them `CubeInvariance.heat_of_invariant` gives the invariance of their slab
kernel `heat` under the cube. A cube move keeps the time axis, so it permutes the spatial faces of a slice and the time
tiles of a slab, reversing a link on a flipped direction. Their `Wilson.energy_pull` is the same fact summed over the
whole lattice; here it is read face by face.

## What is here

* `act_plane_spatial`, `drop_act_plane`, `act_plane_time`: a cube move of `plane z v` keeps the time coordinate `z` and
  moves the row as at time `0`.
* `rowMap_forward_pos`, `rowMap_forward_neg`, `sliceTile_pos`, `sliceTile_neg`: the rows and tiles under a move, on an
  unflipped and a flipped direction.
* **`price_connect_move`**: the time plaquette of the moved slab at a tile has the price of the original one at the
  image tile (equal, or a conjugate of its inverse); **`transition_cubeSmul`** (S2b).
* `leaves_pull_chain`: the slice of the pulled-back lattice is the moved slice; `send_spatialFace` (their `Face.send`
  maps a spatial face of the slice at time `0` to one); **`potential_cubeSmul`** (S2a), through their
  `Slice.raw_cost` and `Face.send_price`.
* **`heat_cubeAct`**: the invariance of `heat` under the cube (with `heat_of_invariant`).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.CubeSkeleton

open YM YM.Lattice YM.Slice MeasureTheory

variable {G : Gauge} {n : Side}

section geometry

variable (s : CubeG)

lemma perm_symm_ne {j : Axis} (hj : j ≠ timeAxis) : (s : Signed).perm.symm j ≠ timeAxis := by
  intro h
  apply hj
  have := congrArg (s : Signed).perm h
  rw [Equiv.apply_symm_apply, s.2.1] at this
  exact this

/-- A cube move of `plane z v` off the time axis does not depend on `z`. -/
lemma act_plane_spatial (z : Per n) (v : Row timeAxis n) {j : Axis} (hj : j ≠ timeAxis) :
    ((s : Signed).act (plane timeAxis z v)) j = ((s : Signed).act (plane timeAxis 0 v)) j := by
  have hk := perm_symm_ne s hj
  simp only [Signed.act]
  have e : ∀ t : Per n, plane timeAxis t v ((s : Signed).perm.symm j) = v ⟨_, hk⟩ := fun t =>
    plane_row timeAxis t v ⟨_, hk⟩
  rw [e, e]

lemma drop_act_plane (z : Per n) (v : Row timeAxis n) :
    drop timeAxis ((s : Signed).act (plane timeAxis z v)) = rowMap s v := by
  funext j
  exact act_plane_spatial s z v j.2

lemma act_plane_time (z : Per n) (v : Row timeAxis n) : ((s : Signed).act (plane timeAxis z v)) timeAxis = z := by
  rw [act_time, plane_pos]

/-- The flat axis of the image direction. -/
def imAxis (i : Flat timeAxis) : Flat timeAxis := ⟨(s : Signed).perm i.val, perm_ne s i⟩

lemma act_step (i : Flat timeAxis) :
    ((s : Signed).act (step i.val : Site n)) =
      if (s : Signed).flip i.val then -step ((s : Signed).perm i.val) else step ((s : Signed).perm i.val) := by
  have h := Step.vec_rotate (R := Per n) (posDir i.val) (s : Signed)
  rw [Step.vec_pos] at h
  rw [← h]
  simp only [Step.rotate, posDir, Step.vec, Bool.false_xor]

lemma drop_step (i : Flat timeAxis) :
    drop timeAxis (step ((s : Signed).perm i.val) : Site n) = Pi.single (imAxis s i) 1 := by
  funext k
  simp only [drop, step_apply, Pi.single_apply, imAxis, Subtype.ext_iff]

lemma rowMap_forward (v : Row timeAxis n) (i : Flat timeAxis) :
    rowMap s (forward timeAxis v i) =
      if (s : Signed).flip i.val then rowMap s v - Pi.single (imAxis s i) 1
      else rowMap s v + Pi.single (imAxis s i) 1 := by
  unfold rowMap
  rw [← shift timeAxis (0 : Per n) v i, Signed.act_add, act_step]
  split_ifs
  · funext k
    have := congrFun (drop_step (n := n) s i) k
    simp only [drop, Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at this ⊢
    rw [this]; ring
  · funext k
    have := congrFun (drop_step (n := n) s i) k
    simp only [drop, Pi.add_apply] at this ⊢
    rw [this]

lemma sliceTile_eq (v : Row timeAxis n) (i : Flat timeAxis) :
    sliceTile s (v, i) =
      (if (s : Signed).flip i.val then rowMap s v - Pi.single (imAxis s i) 1 else rowMap s v, imAxis s i) := by
  unfold sliceTile sliceSite
  simp only
  split_ifs
  · congr 1
    funext k
    have := congrFun (drop_step (n := n) s i) k
    simp only [drop, Pi.sub_apply] at this ⊢
    rw [this]; rfl
  · rfl

end geometry

/-! ## S2b: the time plaquettes -/

/-- **The time plaquette of the moved slab** at a tile has the price of the original one at the image tile. -/
theorem price_connect_move (s : CubeG) (X Y : Leaf G timeAxis n) (u : Thread G timeAxis n) (p : Tile timeAxis n) :
    G.price (connect timeAxis (leafMove (s : Signed) X) (leafMove (s : Signed) Y) (threadMove s u) p)
      = G.price (connect timeAxis X Y u (sliceTile s p)) := by
  obtain ⟨v, i⟩ := p
  unfold connect threadMove
  rw [leafMove_apply, leafMove_apply, rowMap_forward, sliceTile_eq]
  simp only
  split_ifs with hf
  · -- flipped: a conjugate of the inverse
    set w := rowMap s v - Pi.single (imAxis s i) 1
    have hw : rowMap s v = forward timeAxis w (imAxis s i) := by
      simp only [w, forward, sub_add_cancel]
    rw [hw]
    set A := X (w, imAxis s i)
    set B := Y (w, imAxis s i)
    have e : A⁻¹ * u w * B⁻¹⁻¹ * (u (forward timeAxis w (imAxis s i)))⁻¹
        = A⁻¹ * (A * u (forward timeAxis w (imAxis s i)) * B⁻¹ * (u w)⁻¹)⁻¹ * A⁻¹⁻¹ := by group
    rw [e, G.price_conj, G.price_inv]
  · rfl

/-- **S2b: the time plaquette sum of a slab is invariant under the cube** acting on both slices and the thread. -/
theorem transition_cubeSmul (g : CubeG) (X Y : Leaf G timeAxis n) (u : Thread G timeAxis n) :
    transition timeAxis (cubeSmul g X) (cubeSmul g Y) (threadMove g⁻¹ u) = transition timeAxis X Y u := by
  unfold transition cubeSmul
  simp_rw [price_connect_move]
  let e : Equiv.Perm (Tile timeAxis n) := Equiv.ofBijective (sliceTile g⁻¹) ⟨sliceTile_injective g⁻¹,
    Finite.injective_iff_surjective.mp (sliceTile_injective g⁻¹)⟩
  exact Equiv.sum_comp e (fun p => G.price (connect timeAxis X Y u p))

/-! ## S2a: the spatial plaquettes -/

/-- **The slice at time `z` of the pulled-back lattice is the moved slice.** -/
lemma leaves_pull_chain (s : CubeG) (x : Circle G timeAxis n) (z : Per n) :
    (leaves timeAxis (pull (s : Signed) 0 (chain timeAxis x)) z).1 = leafMove (s : Signed) (x z).1 := by
  funext p
  obtain ⟨v, i⟩ := p
  rw [leafMove_apply, sliceTile_eq]
  change pull (s : Signed) 0 (chain timeAxis x) (plane timeAxis z v, i.val) = _
  unfold pull
  simp only [Step.rotate, posDir, Step.read, Step.used, affine, add_zero, Bool.false_xor]
  have hj : (s : Signed).perm i.val ≠ timeAxis := perm_ne s i
  split_ifs with hf
  · have ht : (((s : Signed).act (plane timeAxis z v) - step ((s : Signed).perm i.val) : Site n)) timeAxis = z := by
      rw [Pi.sub_apply, act_plane_time, step_apply, if_neg (Ne.symm hj), sub_zero]
    have hd : drop timeAxis ((s : Signed).act (plane timeAxis z v) - step ((s : Signed).perm i.val))
        = rowMap s v - Pi.single (imAxis s i) 1 := by
      funext k
      have := congrFun (drop_step (n := n) s i) k
      simp only [drop, Pi.sub_apply] at this ⊢
      rw [this, act_plane_spatial s z v k.2]; rfl
    simp only [chain, hj, dite_false, ht, hd]
    rfl
  · have hd := drop_act_plane s z v
    simp only [chain, hj, dite_false, act_plane_time, hd]
    rfl

lemma spatialFace_injective : Function.Injective (spatialFace (n := n) timeAxis (0 : Per n)) := by
  intro f f' h
  have := (calendar (n := n) timeAxis).1 (a₁ := Sum.inl ((0 : Per n), f)) (a₂ := Sum.inl ((0 : Per n), f')) h
  simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at this
  exact this

lemma min_max_ne {a b : Axis} (ha : a ≠ timeAxis) (hb : b ≠ timeAxis) :
    min a b ≠ timeAxis ∧ max a b ≠ timeAxis := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]; exact ⟨ha, hb⟩
  · rw [min_eq_right h, max_eq_left h]; exact ⟨hb, ha⟩

/-- **Their `Face.send` maps a spatial face of the slice at time `0` to one.** -/
lemma send_spatialFace (s : CubeG) (f : SmallFace timeAxis n) :
    ∃ f', spatialFace timeAxis (0 : Per n) f' = Face.send (s : Signed) 0 (spatialFace timeAxis (0 : Per n) f) := by
  set p := Face.send (s : Signed) 0 (spatialFace timeAxis (0 : Per n) f)
  have hb : (s : Signed).perm f.2.val.1.val ≠ timeAxis := perm_ne s f.2.val.1
  have hc : (s : Signed).perm f.2.val.2.val ≠ timeAxis := perm_ne s f.2.val.2
  have hax := min_max_ne hb hc
  have h1 : p.2.val.1 ≠ timeAxis := hax.1
  have h2 : p.2.val.2 ≠ timeAxis := hax.2
  have ht : p.1 timeAxis = 0 := by
    simp only [p, Face.send, Face.lower, atFace, affine, add_zero, spatialFace, Step.rotate, posDir, Step.vec,
      Bool.false_xor]
    split_ifs <;> simp [act_plane_time, step_apply, Ne.symm hb, Ne.symm hc]
  refine ⟨(drop timeAxis p.1, ⟨(⟨p.2.val.1, h1⟩, ⟨p.2.val.2, h2⟩), p.2.property⟩), ?_⟩
  unfold spatialFace
  refine Prod.ext ?_ (Subtype.ext rfl)
  simp only
  rw [← ht, plane_from]

/-- **S2a: the spatial plaquette sum of a slice is invariant under the cube.** -/
theorem potential_cubeSmul (g : CubeG) (X : Leaf G timeAxis n) :
    potential timeAxis (cubeSmul g X) = potential timeAxis X := by
  set s : CubeG := g⁻¹
  let x : Circle G timeAxis n := fun _ => (X, fun _ => 1)
  set U := chain timeAxis x
  set V := pull (s : Signed) 0 U
  have hV : chain timeAxis (leaves timeAxis V) = V := (slice (G := G) (n := n) timeAxis).left_inv V
  have hX : cubeSmul g X = (leaves timeAxis V 0).1 := by
    rw [leaves_pull_chain]; rfl
  rw [hX]
  unfold potential
  have hl : ∀ f, G.price (smallLoop timeAxis (leaves timeAxis V 0).1 f)
      = G.price (faceValue U (Face.send (s : Signed) 0 (spatialFace timeAxis 0 f))) := by
    intro f
    rw [← raw_cost timeAxis (leaves timeAxis V) 0 f, hV]
    exact Face.send_price U _ (s : Signed) 0 G.price G.price_inv (fun k h => G.price_conj h k)
  simp_rw [hl]
  choose τ hτ using send_spatialFace (n := n) s
  have hinj : Function.Injective τ := by
    intro f f' h
    have := congrArg (spatialFace timeAxis (0 : Per n)) h
    rw [hτ, hτ] at this
    exact spatialFace_injective (Face.injective_send _ _ this)
  have hbij : Function.Bijective τ := ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  have hr : ∀ f, G.price (smallLoop timeAxis X f) = G.price (faceValue U (spatialFace timeAxis 0 f)) := by
    intro f
    rw [raw_cost timeAxis x 0 f]
  simp_rw [hr]
  exact Fintype.sum_bijective τ hbij _ _ fun f => by rw [hτ]

/-- **S2: their slab kernel is invariant under the cube** acting on both leaves. -/
theorem heat_cubeAct (β : ℝ) (g : CubeG) (X Y : Leaf G timeAxis n) :
    heat timeAxis β (cubeSmul g X) (cubeSmul g Y) = heat timeAxis β X Y :=
  heat_of_invariant β g (potential_cubeSmul g) (transition_cubeSmul g) X Y

end YangMills.CubeSkeleton
