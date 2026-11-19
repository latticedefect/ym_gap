import YMGap.ClosedGasReady

/-!
# The torus of side `2n` covers the torus of side `n` (2026-11-19)

## Where this comes from

Step 4a of the dual `ℤ/2` start (Tom: "prove both"; plan `scratch_dualstart/PLAN.md`). The doubling defect of
`closedSum` is compared on the tori of side `n` and `2n` through the covering `π : Site (2n) → Site n`
(coordinates reduced mod `n`). This file has the covering and its local injectivity.

## What is here

* `two_dvd`, `proj`: the coordinatewise cast `ZMod (2n) → ZMod n`, an additive group hom; `proj_e`.
* **`proj_zero_of_small`**: an element of `ZMod (2n)` with centred lift of size `< n` and image `0` is `0`.
* **`proj_inj`**: two sites at separation `< n` with the same image are equal.
* `liftV`, `proj_liftV`, `valMinAbs_liftV`, `pdist_liftV`: the centred lift of a displacement; `pdist_proj_le`,
  `sep_proj_le`: the covering does not increase distances; **`liftAt`**, `proj_liftAt`, `sep_liftAt`,
  **`liftAt_proj`**: the inverse of the covering on a ball of radius `< n/2`.

## Not yet

Faces, `Adj`, closedness and `Clash` through the covering, and the bijection of small clusters (plan, step 4).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TorusCover

open YM YM.Lattice Finset

variable (n : Side)

lemma two_val : (2 * n : Side).val = 2 * n.val := by simp [PNat.mul_coe]

lemma two_dvd : n.val ∣ (2 * n : Side).val := ⟨2, by rw [two_val]; ring⟩

/-- The covering on one coordinate. -/
def projC : ZMod (2 * n : Side).val →+* ZMod n.val := ZMod.castHom (two_dvd n) (ZMod n.val)

/-- **The covering** `Site (2n) → Site n`. -/
def proj : Site (2 * n) →+ Site n where
  toFun x := fun i => projC n (x i)
  map_zero' := by funext i; exact map_zero (projC n)
  map_add' x y := by funext i; exact map_add (projC n) _ _

lemma proj_apply (x : Site (2 * n)) (i : Axis) : proj n x i = projC n (x i) := rfl

lemma projC_intCast (z : ℤ) : projC n (z : ZMod (2 * n : Side).val) = (z : ZMod n.val) := map_intCast _ z

/-- **An element of `ZMod (2n)` with centred lift of size `< n` and image `0` is `0`.** -/
lemma proj_zero_of_small (a : ZMod (2 * n : Side).val) (ha : (a.valMinAbs).natAbs < n.val) (h0 : projC n a = 0) :
    a = 0 := by
  have e : projC n a = ((a.valMinAbs : ℤ) : ZMod n.val) := by
    conv_lhs => rw [← ZMod.coe_valMinAbs a]
    exact projC_intCast n _
  rw [e, ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  have hz : a.valMinAbs = 0 :=
    Int.eq_zero_of_abs_lt_dvd h0 (by rw [Int.abs_eq_natAbs]; exact_mod_cast ha)
  rw [← ZMod.coe_valMinAbs a, hz, Int.cast_zero]

/-- **Two sites at separation `< n` with the same image are equal.** -/
theorem proj_inj {x x' : Site (2 * n)} (hs : separation x x' < n.val) (h : proj n x = proj n x') : x = x' := by
  have hd : ∀ i, (x - x') i = 0 := by
    intro i
    refine proj_zero_of_small n _ ?_ ?_
    · exact lt_of_le_of_lt (component_le (x - x') i) hs
    · have := congrFun (congrArg (fun f => f) (show proj n (x - x') = 0 by rw [map_sub, h, sub_self])) i
      simpa [proj_apply] using this
  exact sub_eq_zero.mp (funext hd)

lemma proj_e (i : Axis) : proj n (YangMills.Z2Torus.e (2 * n) i) = YangMills.Z2Torus.e n i := by
  funext j
  simp only [proj_apply, YangMills.Z2Torus.e, Pi.single_apply]
  split_ifs
  · exact map_one (projC n)
  · exact map_zero (projC n)

/-- **The centred lift** of a displacement of the torus of side `n` to the torus of side `2n`. -/
def liftV (d : Site n) : Site (2 * n) := fun i => (((d i).valMinAbs : ℤ) : ZMod (2 * n : Side).val)

lemma proj_liftV (d : Site n) : proj n (liftV n d) = d := by
  funext i
  rw [proj_apply, liftV, projC_intCast, ZMod.coe_valMinAbs]

/-- The centred lift keeps the centred coordinates. -/
lemma valMinAbs_liftV (d : Site n) (i : Axis) : (liftV n d i).valMinAbs = (d i).valMinAbs := by
  rw [liftV, ZMod.valMinAbs_spec]
  refine ⟨rfl, ?_⟩
  have h := ZMod.valMinAbs_mem_Ioc (d i)
  rw [two_val]
  simp only [Set.mem_Ioc] at h ⊢
  push_cast
  constructor <;> linarith [h.1, h.2]

lemma pdist_liftV (d : Site n) : pdist (liftV n d) = pdist d := by
  unfold pdist lift
  congr 1; funext i; rw [valMinAbs_liftV]

/-- **The covering does not increase distances.** -/
lemma pdist_proj_le (v : Site (2 * n)) : pdist (proj n v) ≤ pdist v := by
  unfold pdist lift
  refine Finset.sup_le fun i _ => le_trans ?_ (Finset.le_sup (f := fun i => ((v i).valMinAbs).natAbs) (mem_univ i))
  refine ZMod.natAbs_min_of_le_div_two n.val _ _ ?_ (ZMod.natAbs_valMinAbs_le _)
  rw [ZMod.coe_valMinAbs, proj_apply]
  conv_rhs => rw [← projC_intCast, ZMod.coe_valMinAbs]

lemma sep_proj_le (x x' : Site (2 * n)) : separation (proj n x) (proj n x') ≤ separation x x' := by
  unfold separation; rw [← map_sub]; exact pdist_proj_le n _

/-- **The inverse of the covering on a ball**: `liftAt x y = x + liftV (y − π x)`. -/
def liftAt (x : Site (2 * n)) (y : Site n) : Site (2 * n) := x + liftV n (y - proj n x)

lemma proj_liftAt (x : Site (2 * n)) (y : Site n) : proj n (liftAt n x y) = y := by
  rw [liftAt, map_add, proj_liftV, add_sub_cancel]

lemma sep_liftAt (x : Site (2 * n)) (y : Site n) : separation x (liftAt n x y) = separation (proj n x) y := by
  unfold separation liftAt
  rw [sub_add_cancel_left, pdist_neg, pdist_liftV, ← pdist_neg, neg_sub]

/-- **Lifting the image of a nearby site gives it back.** -/
lemma liftAt_proj {x x' : Site (2 * n)} (hs : 2 * separation x x' < n.val) : liftAt n x (proj n x') = x' := by
  refine proj_inj n ?_ (by rw [proj_liftAt])
  calc separation (liftAt n x (proj n x')) x' ≤ separation (liftAt n x (proj n x')) x + separation x x' :=
        separation_triangle _ _ _
    _ = separation (proj n x) (proj n x') + separation x x' := by rw [separation_comm, sep_liftAt]
    _ ≤ separation x x' + separation x x' := by gcongr; exact sep_proj_le n x x'
    _ < n.val := by omega

end YangMills.TorusCover
