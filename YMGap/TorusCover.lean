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

* Faces and cubes: `projF`, `projQ`, **`d2_proj`** (the cube coboundary commutes with the covering for a nearby cube
  and face), `sep_of_d2`, `projF_inj`, **`adj_proj`**, `liftF`, **`adj_lift`** (adjacency down and up, `n > 4`),
  `d2_ind`, `liftS`, **`closed_proj`**, **`closed_lift`** (a closed set of faces within `r` of a site, `2r + 4 < n`,
  stays closed down and up).

## Not yet

Polymers and `Clash` through the covering, and the bijection of small clusters (plan, step 4).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TorusCover

open YM YM.Lattice Finset
open scoped Matrix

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

/-! ## Faces and cubes through the covering -/

open YangMills.Z2Torus in
/-- A face of the torus of side `2n` to one of side `n`. -/
def projF (p : Face (Per (2 * n))) : Face (Per n) := (proj n p.1, p.2)

open YangMills.Z2Torus in
/-- A cube of the torus of side `2n` to one of side `n`. -/
def projQ (c : Cube (2 * n)) : Cube n := (proj n c.1, c.2)

open YangMills.Z2Torus in
/-- **The cube coboundary commutes with the covering** for a cube and a face that are close. -/
lemma d2_proj {c : Cube (2 * n)} {p : Face (Per (2 * n))} (hs : separation c.1 p.1 + 1 < n.val) :
    d2 n (projQ n c) (projF n p) = d2 (2 * n) c p := by
  simp only [d2, projQ, projF]
  by_cases h0 : InQ c.2 p.2
  · simp [h0]
  rw [if_neg h0, if_neg h0]
  have hA : (proj n p.1 = proj n c.1) ↔ p.1 = c.1 := by
    constructor
    · intro h; exact proj_inj n (by rw [separation_comm]; omega) h
    · intro h; rw [h]
  have hB : (proj n p.1 = proj n c.1 + e n (thirdAx c.2 p.2)) ↔ p.1 = c.1 + e (2 * n) (thirdAx c.2 p.2) := by
    rw [← proj_e, ← map_add]
    constructor
    · intro h
      refine proj_inj n ?_ h
      calc separation p.1 (c.1 + e (2 * n) (thirdAx c.2 p.2))
          ≤ separation p.1 c.1 + separation c.1 (c.1 + e (2 * n) (thirdAx c.2 p.2)) := separation_triangle _ _ _
        _ ≤ separation p.1 c.1 + 1 := by
            gcongr
            show pdist (c.1 - (c.1 + e (2 * n) (thirdAx c.2 p.2))) ≤ 1
            rw [sub_add_cancel_left, pdist_neg]; exact pdist_step _
        _ < n.val := by rw [separation_comm]; omega
    · intro h; rw [h]
  split_ifs <;> first | rfl | (exfalso; tauto)

open YangMills.Z2Torus in
lemma sep_of_d2 {m : Side} {c : Cube m} {p : Face (Per m)} (h : d2 m c p ≠ 0) : separation c.1 p.1 ≤ 1 := by
  obtain ⟨ε, hε, j, hj⟩ := d2_ne_zero m h
  rw [hj]
  show pdist (c.1 - (c.1 + ε • e m j)) ≤ 1
  rw [sub_add_cancel_left, pdist_neg]
  rcases hε with rfl | rfl
  · simp [pdist, lift]
  · rw [one_smul]; exact pdist_step _

lemma projF_inj {p p' : Face (Per (2 * n))} (hs : separation p.1 p'.1 < n.val) (h : projF n p = projF n p') :
    p = p' := by
  simp only [projF, Prod.mk.injEq] at h
  exact Prod.ext (proj_inj n hs h.1) h.2

open YangMills.Z2Torus in
/-- **Adjacency goes down the covering.** -/
lemma adj_proj (hn : 4 < n.val) {p p' : Face (Per (2 * n))} (h : Adj (2 * n) p p') :
    Adj n (projF n p) (projF n p') := by
  obtain ⟨hne, c, h1, h2⟩ := h
  have s1 := sep_of_d2 h1
  have s2 := sep_of_d2 h2
  refine ⟨fun he => hne (projF_inj n ?_ he), projQ n c, ?_, ?_⟩
  · calc separation p.1 p'.1 ≤ separation p.1 c.1 + separation c.1 p'.1 := separation_triangle _ _ _
      _ ≤ 1 + 1 := by rw [separation_comm]; gcongr
      _ < n.val := by omega
  · rw [d2_proj n (by omega)]; exact h1
  · rw [d2_proj n (by omega)]; exact h2

/-- The lift of a face of the side-`n` torus near the image of `p`. -/
def liftF (p : Face (Per (2 * n))) (p' : Face (Per n)) : Face (Per (2 * n)) := (liftAt n p.1 p'.1, p'.2)

lemma projF_liftF (p : Face (Per (2 * n))) (p' : Face (Per n)) : projF n (liftF n p p') = p' := by
  simp [projF, liftF, proj_liftAt]

open YangMills.Z2Torus in
/-- **Adjacency lifts up the covering.** -/
lemma adj_lift (hn : 4 < n.val) {p : Face (Per (2 * n))} {p' : Face (Per n)} (h : Adj n (projF n p) p') :
    Adj (2 * n) p (liftF n p p') := by
  obtain ⟨hne, c, h1, h2⟩ := h
  have s1 := sep_of_d2 h1
  have s2 := sep_of_d2 h2
  set c' : Cube (2 * n) := (liftAt n p.1 c.1, c.2) with hc'
  have hq : projQ n c' = c := by simp [projQ, hc', proj_liftAt]
  have sc : separation c'.1 p.1 ≤ 1 := by
    rw [separation_comm, hc', sep_liftAt, separation_comm]; simpa [projF] using s1
  have sp : separation c'.1 (liftF n p p').1 ≤ 3 := by
    calc separation c'.1 (liftF n p p').1 ≤ separation c'.1 p.1 + separation p.1 (liftF n p p').1 :=
          separation_triangle _ _ _
      _ ≤ 1 + 2 := by
          gcongr
          rw [liftF, sep_liftAt]
          calc separation (proj n p.1) p'.1 ≤ separation (proj n p.1) c.1 + separation c.1 p'.1 :=
                separation_triangle _ _ _
            _ ≤ 1 + 1 := by gcongr; rw [separation_comm]; simpa [projF] using s1
  refine ⟨fun he => hne (by rw [he, projF_liftF]), c', ?_, ?_⟩
  · rw [← d2_proj n (by omega), hq]; exact h1
  · rw [← d2_proj n (by omega), hq, projF_liftF]; exact h2

open YangMills.Z2Torus in
lemma d2_ind {m : Side} (S : Finset (Face (Per m))) (c : Cube m) : (d2 m *ᵥ ind m S) c = ∑ p ∈ S, d2 m c p := by
  simp only [Matrix.mulVec, dotProduct, ind, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- The lift of a face of the side-`n` torus near the image of a site. -/
def liftS (x : Site (2 * n)) (p' : Face (Per n)) : Face (Per (2 * n)) := (liftAt n x p'.1, p'.2)

lemma projF_liftS (x : Site (2 * n)) (p' : Face (Per n)) : projF n (liftS n x p') = p' := by
  simp [projF, liftS, proj_liftAt]

open YangMills.Z2Torus in
/-- **A closed set of faces near a site stays closed down the covering.** -/
lemma closed_proj {γ : Finset (Face (Per (2 * n)))} {x : Site (2 * n)} {r : ℕ}
    (hr : ∀ p ∈ γ, separation x p.1 ≤ r) (h2r : 2 * r + 4 < n.val) (hc : d2 (2 * n) *ᵥ ind (2 * n) γ = 0) :
    d2 n *ᵥ ind n (γ.image (projF n)) = 0 := by
  have hinj : Set.InjOn (projF n) γ := fun p hp p' hp' he => projF_inj n (by
    calc separation p.1 p'.1 ≤ separation p.1 x + separation x p'.1 := separation_triangle _ _ _
      _ ≤ r + r := by rw [separation_comm]; exact add_le_add (hr p hp) (hr p' hp')
      _ < n.val := by omega) he
  funext c
  rw [d2_ind, Finset.sum_image hinj, Pi.zero_apply]
  by_cases h : ∃ p ∈ γ, d2 n c (projF n p) ≠ 0
  · obtain ⟨p, hp, hd⟩ := h
    have s1 := sep_of_d2 hd
    set c' : Cube (2 * n) := (liftAt n x c.1, c.2) with hc'
    have hq : projQ n c' = c := by simp [projQ, hc', proj_liftAt]
    have hs : ∀ p' ∈ γ, separation c'.1 p'.1 + 1 < n.val := by
      intro p' hp'
      have a1 : separation c'.1 x = separation (proj n x) c.1 := by rw [separation_comm, hc', sep_liftAt]
      have a2 : separation (proj n x) (proj n p.1) ≤ r := (sep_proj_le n _ _).trans (hr p hp)
      have a3 : separation (proj n p.1) c.1 ≤ 1 := by rw [separation_comm]; simpa [projF] using s1
      have a4 : separation (proj n x) c.1 ≤ r + 1 :=
        (separation_triangle _ _ _).trans (add_le_add a2 a3)
      have a5 := separation_triangle c'.1 x p'.1
      have a6 := hr p' hp'
      omega
    calc ∑ p' ∈ γ, d2 n c (projF n p') = ∑ p' ∈ γ, d2 (2 * n) c' p' :=
          Finset.sum_congr rfl fun p' hp' => by rw [← hq, d2_proj n (hs p' hp')]
      _ = (d2 (2 * n) *ᵥ ind (2 * n) γ) c' := (d2_ind γ c').symm
      _ = 0 := by rw [hc]; rfl
  · push Not at h
    exact Finset.sum_eq_zero fun p hp => h p hp

open YangMills.Z2Torus in
/-- **A closed set of faces near the image of a site lifts to a closed set.** -/
lemma closed_lift {γ : Finset (Face (Per n))} {x : Site (2 * n)} {r : ℕ}
    (hr : ∀ p ∈ γ, separation (proj n x) p.1 ≤ r) (h2r : 2 * r + 4 < n.val) (hc : d2 n *ᵥ ind n γ = 0) :
    d2 (2 * n) *ᵥ ind (2 * n) (γ.image (liftS n x)) = 0 := by
  have hinj : Set.InjOn (liftS n x) γ := fun p _ p' _ he => by
    rw [← projF_liftS n x p, ← projF_liftS n x p', he]
  funext c
  rw [d2_ind, Finset.sum_image hinj, Pi.zero_apply]
  by_cases h : ∃ p ∈ γ, d2 (2 * n) c (liftS n x p) ≠ 0
  · obtain ⟨p, hp, hd⟩ := h
    have s1 := sep_of_d2 hd
    have hs : ∀ p' ∈ γ, separation c.1 (liftS n x p').1 + 1 < n.val := by
      intro p' hp'
      have b1 : separation x (liftS n x p).1 ≤ r := by rw [liftS, sep_liftAt]; exact hr p hp
      have b2 : separation x (liftS n x p').1 ≤ r := by rw [liftS, sep_liftAt]; exact hr p' hp'
      have b3 := separation_triangle c.1 (liftS n x p).1 x
      have b4 := separation_triangle c.1 x (liftS n x p').1
      rw [separation_comm (liftS n x p).1 x] at b3
      omega
    calc ∑ p' ∈ γ, d2 (2 * n) c (liftS n x p') = ∑ p' ∈ γ, d2 n (projQ n c) p' :=
          Finset.sum_congr rfl fun p' hp' => by rw [← d2_proj n (hs p' hp'), projF_liftS]
      _ = (d2 n *ᵥ ind n γ) (projQ n c) := (d2_ind γ _).symm
      _ = 0 := by rw [hc]; rfl
  · push Not at h
    exact Finset.sum_eq_zero fun p hp => h p hp

end YangMills.TorusCover
