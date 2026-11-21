import YMGap.CubeTransferQuad

/-!
# The cube acting on one time slice of their lattice (2026-11-20)

## Where this comes from

Step S1 of `CubeSkeleton`. The symmetrised quadrature (`CubeTransferQuad`) needs a finite group of continuous,
measure-preserving moves of their slice space `Leaf G timeAxis n` (the configurations of the spatial links of one time
slice) with the measure `trans n G timeAxis`. Their library has the moves of the whole lattice: the pull-back
`Lattice.pull s b` by a signed permutation (`YM/Lattice/Path.lean`), with `pull_pull`, `continuous_pull` and the
measure preservation `Wilson.prior_pull`. A signed permutation that fixes the time axis without flipping it keeps the
time coordinate, so its pull-back of the slice at time `0` reads only links of that slice; this file restricts their
pull-back to the slice.

## What is here

* **`cubeGroup`**: the 48 signed permutations fixing time without flipping it, a subgroup of their `Signed`; `CubeG`.
* `extendLeaf` (a slice extended by `1`), **`leafMove`** (their `pull s 0`, read on the slice at time `0`).
* `pull_slice`: on a slice edge the pull-back reads a slice edge (`sliceEdge`), inverted on a flipped direction.
* **`leafMove_one`**, **`leafMove_mul`** (a right action), **`leafMove_continuous`**,
  **`leafMove_measurePreserving`** (a permutation of the tiles with inversion, as their `prior_pull`).
* `cubeSmul`, `cubeSmul_one`, `cubeSmul_mul`, `cubeAct`: the left action `g • X = leafMove g⁻¹ X`.

## Not here

The invariance of their slab kernel `heat` under the action (step S2).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.CubeSkeleton

open YM YM.Lattice YM.Slice MeasureTheory

/-- **The cube group**: the 48 signed permutations that fix the time axis without flipping it. -/
def cubeGroup : Subgroup Signed where
  carrier := {g | g.perm timeAxis = timeAxis ∧ g.flip timeAxis = false}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' := by
    intro a b ha hb
    refine ⟨?_, ?_⟩
    · show a.perm (b.perm timeAxis) = timeAxis
      rw [hb.1, ha.1]
    · show (a.flip (b.perm timeAxis)).xor (b.flip timeAxis) = false
      rw [hb.1, ha.2, hb.2]; rfl
  inv_mem' := by
    intro a ha
    have h1 : a.perm.symm timeAxis = timeAxis := by
      rw [Equiv.symm_apply_eq]; exact ha.1.symm
    refine ⟨h1, ?_⟩
    show a.flip (a.perm.symm timeAxis) = false
    rw [h1, ha.2]

/-- The cube group as a type. -/
abbrev CubeG : Type := ↥cubeGroup

instance : Fintype CubeG := Fintype.ofFinite _

variable {G : Gauge} {n : Side}

/-- The links of the time slice at time `0`, extended by `1` off it. -/
def extendLeaf (X : Leaf G timeAxis n) : Links (Per n) G.El := fun e =>
  if h : e.1 timeAxis = 0 ∧ e.2 ≠ timeAxis then X (drop timeAxis e.1, ⟨e.2, h.2⟩) else 1

/-- **A cube move on one time slice**: their pull-back `pull s 0`, read on the links of the slice at time `0`. -/
def leafMove (s : Signed) (X : Leaf G timeAxis n) : Leaf G timeAxis n := fun t =>
  pull s 0 (extendLeaf X) (plane timeAxis 0 t.1, t.2.val)

/-! ## The pull-back of a slice edge reads a slice edge -/

section slice

variable (s : CubeG)

lemma perm_ne (i : Flat timeAxis) : (s : Signed).perm i.val ≠ timeAxis := by
  intro h
  apply i.2
  have h2 := s.2.1
  exact (s : Signed).perm.injective (h.trans h2.symm)

lemma act_time (x : Site n) : ((s : Signed).act x) timeAxis = x timeAxis := by
  have h := Signed.act_at (s : Signed) x timeAxis
  rw [s.2.1, s.2.2] at h
  simpa using h

/-- The site of the slice edge read by the pull-back at the tile `t`. -/
def sliceSite (t : Tile timeAxis n) : Site n :=
  if (s : Signed).flip t.2.val then (s : Signed).act (plane timeAxis 0 t.1) - step ((s : Signed).perm t.2.val)
  else (s : Signed).act (plane timeAxis 0 t.1)

lemma sliceSite_time (t : Tile timeAxis n) : sliceSite s t timeAxis = 0 := by
  have hne : timeAxis ≠ (s : Signed).perm t.2.val := (perm_ne s t.2).symm
  unfold sliceSite
  split_ifs
  · simp [act_time, step_apply, hne]
  · simp [act_time]

/-- **The tile read by the pull-back at the tile `t`.** -/
def sliceTile (t : Tile timeAxis n) : Tile timeAxis n :=
  (drop timeAxis (sliceSite s t), ⟨(s : Signed).perm t.2.val, perm_ne s t.2⟩)

lemma pull_slice (U : Links (Per n) G.El) (t : Tile timeAxis n) :
    pull (s : Signed) 0 U (plane timeAxis 0 t.1, t.2.val) =
      if (s : Signed).flip t.2.val then (U (sliceSite s t, (s : Signed).perm t.2.val))⁻¹
      else U (sliceSite s t, (s : Signed).perm t.2.val) := by
  unfold pull sliceSite
  simp only [Step.rotate, posDir, Step.read, Step.used, affine, add_zero, Bool.false_xor]
  split_ifs <;> rfl

lemma extendLeaf_slice (X : Leaf G timeAxis n) (t : Tile timeAxis n) :
    extendLeaf X (sliceSite s t, (s : Signed).perm t.2.val) = X (sliceTile s t) := by
  unfold extendLeaf
  rw [dif_pos ⟨sliceSite_time s t, perm_ne s t.2⟩]
  rfl

/-- `leafMove` on the tile `t`: the slice value at `sliceTile`, inverted on a flipped direction. -/
lemma leafMove_apply (X : Leaf G timeAxis n) (t : Tile timeAxis n) :
    leafMove (s : Signed) X t =
      if (s : Signed).flip t.2.val then (X (sliceTile s t))⁻¹ else X (sliceTile s t) := by
  unfold leafMove
  rw [pull_slice, extendLeaf_slice]

/-- The pull-back of a slice depends only on the slice. -/
lemma pull_agree {U V : Links (Per n) G.El}
    (h : ∀ t : Tile timeAxis n, U (plane timeAxis 0 t.1, t.2.val) = V (plane timeAxis 0 t.1, t.2.val))
    (t : Tile timeAxis n) :
    pull (s : Signed) 0 U (plane timeAxis 0 t.1, t.2.val) = pull (s : Signed) 0 V (plane timeAxis 0 t.1, t.2.val) := by
  rw [pull_slice, pull_slice]
  have e : (sliceSite s t, (s : Signed).perm t.2.val) = (plane timeAxis 0 (sliceTile s t).1, (sliceTile s t).2.val) := by
    unfold sliceTile
    simp only
    rw [← sliceSite_time s t, plane_from]
  rw [e, h]

end slice

/-! ## The action laws -/

/-- **S1a.** The identity move is the identity. -/
theorem leafMove_one (X : Leaf G timeAxis n) : leafMove (1 : Signed) X = X := by
  funext t
  unfold leafMove
  rw [pull_id]
  unfold extendLeaf
  rw [dif_pos ⟨plane_pos timeAxis (0 : Per n) t.1, t.2.2⟩]
  rw [dropped]

/-- **S1b.** `leafMove` is a right action of the cube group. -/
theorem leafMove_mul (s r : CubeG) (X : Leaf G timeAxis n) :
    leafMove (r : Signed) (leafMove (s : Signed) X) = leafMove ((s : Signed) * r) X := by
  funext t
  show pull (r : Signed) 0 (extendLeaf (leafMove (s : Signed) X)) (plane timeAxis 0 t.1, t.2.val)
    = pull ((s : Signed) * r) 0 (extendLeaf X) (plane timeAxis 0 t.1, t.2.val)
  have hag : ∀ t' : Tile timeAxis n, extendLeaf (leafMove (s : Signed) X) (plane timeAxis 0 t'.1, t'.2.val)
      = pull (s : Signed) 0 (extendLeaf X) (plane timeAxis 0 t'.1, t'.2.val) := by
    intro t'
    unfold extendLeaf
    rw [dif_pos ⟨plane_pos timeAxis (0 : Per n) t'.1, t'.2.2⟩, dropped]
    rfl
  rw [pull_agree r hag t, pull_pull]
  simp [affine]

/-- **S1c.** A cube move is continuous on the leaf space. -/
theorem leafMove_continuous (s : CubeG) : Continuous (leafMove (G := G) (n := n) (s : Signed)) := by
  have e : leafMove (G := G) (n := n) (s : Signed) =
      fun X t => if (s : Signed).flip t.2.val then (X (sliceTile s t))⁻¹ else X (sliceTile s t) := by
    funext X t; exact leafMove_apply s X t
  rw [e]
  refine continuous_pi fun t => ?_
  split_ifs
  · exact (continuous_apply _).inv
  · exact continuous_apply _

lemma sliceTile_injective (s : CubeG) : Function.Injective (sliceTile (n := n) s) := by
  rintro ⟨v, i⟩ ⟨w, j⟩ h
  unfold sliceTile at h
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hij : i = j := Subtype.ext ((s : Signed).perm.injective h2)
  subst hij
  have hs : sliceSite s (v, i) = sliceSite s (w, i) := by
    rw [← plane_from timeAxis (sliceSite s (v, i)), ← plane_from timeAxis (sliceSite s (w, i)), h1,
      sliceSite_time, sliceSite_time]
  have hv : plane timeAxis (0 : Per n) v = plane timeAxis 0 w := by
    apply (s : Signed).act_injective
    unfold sliceSite at hs
    simp only at hs
    split_ifs at hs
    · exact sub_left_injective hs
    · exact hs
  have := congrArg (drop timeAxis) hv
  rw [dropped, dropped] at this
  rw [this]

/-- **S1d.** A cube move preserves their slice measure `trans n G timeAxis`. -/
theorem leafMove_measurePreserving (s : CubeG) :
    MeasurePreserving (leafMove (G := G) (n := n) (s : Signed)) (trans n G timeAxis) (trans n G timeAxis) := by
  let e : Equiv.Perm (Tile timeAxis n) := Equiv.ofBijective (sliceTile s) ⟨sliceTile_injective s,
    Finite.injective_iff_surjective.mp (sliceTile_injective s)⟩
  have he : MeasurePreserving (fun X : Leaf G timeAxis n => (fun t => X (e t)))
      (trans n G timeAxis) (trans n G timeAxis) := by
    show MeasurePreserving _ (Measure.pi fun _ : Tile timeAxis n => G.probHaar)
      (Measure.pi fun _ : Tile timeAxis n => G.probHaar)
    have hm := measurePreserving_piCongrLeft (fun _ : Tile timeAxis n => G.probHaar) e.symm
    convert hm using 1
    funext X t
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  let q (t : Tile timeAxis n) (u : G.El) := if (s : Signed).flip t.2.val then u⁻¹ else u
  have hq : MeasurePreserving (fun X : Leaf G timeAxis n => (fun t => q t (X t)))
      (trans n G timeAxis) (trans n G timeAxis) := by
    show MeasurePreserving _ (Measure.pi fun _ : Tile timeAxis n => G.probHaar)
      (Measure.pi fun _ : Tile timeAxis n => G.probHaar)
    refine measurePreserving_pi (fun _ => G.probHaar) (fun _ => G.probHaar) (f := q) ?_
    intro t
    cases hF : (s : Signed).flip t.2.val
    · simpa only [q, hF, Bool.false_eq_true, ↓reduceIte] using! MeasurePreserving.id G.probHaar
    · simpa only [q, hF, ↓reduceIte] using G.preserve_inv
  convert hq.comp he using 1
  funext X t
  rw [leafMove_apply]
  rfl

/-! ## The left action -/

/-- **The cube acting on the leaf space**: `g • X = leafMove g⁻¹ X`. -/
def cubeSmul (g : CubeG) (X : Leaf G timeAxis n) : Leaf G timeAxis n := leafMove ((g⁻¹ : CubeG) : Signed) X

lemma cubeSmul_one (X : Leaf G timeAxis n) : cubeSmul 1 X = X := by
  unfold cubeSmul
  rw [_root_.inv_one]; exact leafMove_one X

lemma cubeSmul_mul (a b : CubeG) (X : Leaf G timeAxis n) : cubeSmul (a * b) X = cubeSmul a (cubeSmul b X) := by
  unfold cubeSmul
  rw [leafMove_mul b⁻¹ a⁻¹ X, show ((a * b)⁻¹ : CubeG) = b⁻¹ * a⁻¹ from _root_.mul_inv_rev a b]
  rfl

/-- The action as a `MulAction`; not an instance, to keep instance search off the function type. -/
abbrev cubeAct : MulAction CubeG (Leaf G timeAxis n) where
  smul := cubeSmul
  one_smul := cubeSmul_one
  mul_smul := cubeSmul_mul

lemma cubeSmul_continuous (g : CubeG) : Continuous (cubeSmul (G := G) (n := n) g) := leafMove_continuous _

lemma cubeSmul_measurePreserving (g : CubeG) :
    MeasurePreserving (cubeSmul (G := G) (n := n) g) (trans n G timeAxis) (trans n G timeAxis) :=
  leafMove_measurePreserving _

end YangMills.CubeSkeleton
