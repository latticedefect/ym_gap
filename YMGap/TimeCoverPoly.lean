import YMGap.SignedTail

/-!
# The time covering of a torus with four periods, and polymers through it (2026-11-20)

## Where this comes from

Step (D3) of `scratch_z2sectors/PLAN.md`, its first stage. The time defect `2 log G_M(0) − log G_{2M}(0)` is compared
on the tori `(M; n, n, n)` and `(2M; n, n, n)` (`SectorTorus.slabX`) through the covering that reduces the time
coordinate mod `M`. This file has the covering and what goes down and up it; the cubic analogue, with all four
periods doubled, is `TorusCover` and `TorusPoly`.

## What is proved

For periods `x`, `x'` with `x c ∣ x' c` on every axis and `x' c = x c` off the time axis (`TimeCov`):

* `td`, the time distance of two sites (centred lift of the difference of their time coordinates), with
  `td_comm`, `td_self`, `td_triangle`, `td_step`, **`td_adj`** (adjacent faces are at time distance at most one).
* **`proj`**, the covering `XSite x' → XSite x`, coordinatewise `ZMod.castHom`; `proj_add`, `proj_sub`,
  `proj_xstep`, **`proj_inj`** (two sites at time distance `< x_t` with the same image are equal), `td_proj_le`.
* `liftV`, `liftAt`, `proj_liftAt`, `td_liftAt`, **`liftAt_proj`**: the inverse of the covering on a time window.
* Faces and cubes: `projF`, `projQ`, **`d2_proj`**, `td_of_d2`, `projF_inj`, **`adj_proj`**, `liftS`, **`adj_lift`**,
  **`closed_proj`**, **`closed_lift`**.
* Polymers: `Near s r γ` (every face of `γ` within time distance `r` of `s`), **`projPoly`**, **`liftPoly`**,
  `projPoly_liftPoly`, `liftPoly_projPoly`, `card_projPoly`, **`clash_proj_iff`**, all for `2r + 4 < x_t`.

## How

As in `TorusCover`, with the separation replaced by the time distance alone: off the time axis the covering is a
bijection of the coordinates (`x' c = x c`), so only the time coordinate needs a window. A difference of two sites
whose time coordinate has centred lift smaller than `x_t`, and whose image is `0`, is `0` (`cast_zero_of_small`:
the spatial coordinates have centred lift at most `x' c / 2 < x c`).

## Not here

Clusters through the covering, the far clusters, and the assembly: `TimeCoverClusters`, `TimeCover`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.TimeCover

open YM YM.Lattice Finset Matrix
open YangMills.TorusLattice YangMills.SectorCycles YangMills.SignedGas YangMills.SignedGasReady
open YangMills.Z2Torus
open scoped Classical

/-! ## The time distance -/

section Dist

variable {x : Axis → Side}

/-- **The time distance** of two sites: the centred lift of the difference of their time coordinates. -/
def td (s s' : XSite x) : ℕ := ((s timeAxis - s' timeAxis).valMinAbs).natAbs

lemma td_comm (s s' : XSite x) : td s s' = td s' s := by
  unfold td; rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]

lemma td_self (s : XSite x) : td s s = 0 := by simp [td]

lemma td_triangle (s s' s'' : XSite x) : td s s'' ≤ td s s' + td s' s'' := by
  unfold td
  have h := ZMod.natAbs_valMinAbs_add_le (s timeAxis - s' timeAxis) (s' timeAxis - s'' timeAxis)
  rw [sub_add_sub_cancel] at h
  exact h.trans (Int.natAbs_add_le _ _)

lemma natAbs_one_le (L : ℕ) [NeZero L] : ((1 : ZMod L).valMinAbs).natAbs ≤ 1 := by
  rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_one_eq_one_mod]
  exact (min_le_left _ _).trans (Nat.mod_le _ _)

lemma natAbs_small (L : ℕ) [NeZero L] (a : ZMod L) (h : a = 0 ∨ a = 1 ∨ a = -1) : (a.valMinAbs).natAbs ≤ 1 := by
  rcases h with rfl | rfl | rfl
  · simp
  · exact natAbs_one_le L
  · rw [ZMod.natAbs_valMinAbs_neg]; exact natAbs_one_le L

lemma td_step (s : XSite x) (j : Axis) : td s (s + xstep x j) ≤ 1 := by
  unfold td
  rw [Pi.add_apply, sub_add_cancel_left, ZMod.natAbs_valMinAbs_neg]
  refine natAbs_small _ _ ?_
  rcases xstep_vals (x := x) j timeAxis with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- **Adjacent faces are at time distance at most one.** -/
lemma td_adj {p p' : XFace x} (h : SignedGas.Adj (xd2 x) p p') : td p.1 p'.1 ≤ 1 := by
  rw [td_comm]
  exact natAbs_small _ _ (adj_offset h timeAxis)

/-- A face of a cube is at time distance at most one from the cube's site. -/
lemma td_of_d2 {c : XCube x} {p : XFace x} (h : xd2 x c p ≠ 0) : td c.1 p.1 ≤ 1 := by
  rcases xd2_ne_zero h with e | e
  · rw [e, td_self]; exact Nat.zero_le _
  · rw [e]; exact td_step _ _

end Dist

/-! ## The covering -/

/-- **A time covering**: `x c ∣ x' c` on every axis, and `x' c = x c` off the time axis. -/
structure TimeCov (x x' : Axis → Side) : Prop where
  dvd : ∀ c, (x c : ℕ) ∣ (x' c : ℕ)
  same : ∀ c, c ≠ timeAxis → (x' c : ℕ) = x c

section Cover

variable {x x' : Axis → Side} (H : TimeCov x x')

lemma castHom_intCast {m L : ℕ} (h : m ∣ L) (z : ℤ) : ZMod.castHom h (ZMod m) (z : ZMod L) = (z : ZMod m) :=
  map_intCast _ z

/-- An element with centred lift smaller than `m` and image `0` in `ZMod m` is `0`. -/
lemma cast_zero_of_small {m L : ℕ} (h : m ∣ L) (a : ZMod L) (ha : (a.valMinAbs).natAbs < m)
    (h0 : ZMod.castHom h (ZMod m) a = 0) : a = 0 := by
  have e : ZMod.castHom h (ZMod m) a = ((a.valMinAbs : ℤ) : ZMod m) := by
    conv_lhs => rw [← ZMod.coe_valMinAbs a]
    exact castHom_intCast h _
  rw [e, ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  have hz : a.valMinAbs = 0 :=
    Int.eq_zero_of_abs_lt_dvd h0 (by rw [Int.abs_eq_natAbs]; exact_mod_cast ha)
  rw [← ZMod.coe_valMinAbs a, hz, Int.cast_zero]

/-- **The covering** `XSite x' → XSite x`, coordinatewise. -/
def proj (s : XSite x') : XSite x := fun c => ZMod.castHom (H.dvd c) (ZMod (x c : ℕ)) (s c)

lemma proj_add (s s' : XSite x') : proj H (s + s') = proj H s + proj H s' := funext fun _ => map_add _ _ _

lemma proj_sub (s s' : XSite x') : proj H (s - s') = proj H s - proj H s' := funext fun _ => map_sub _ _ _

lemma proj_zero : proj H (0 : XSite x') = 0 := funext fun _ => map_zero _

lemma proj_xstep (j : Axis) : proj H (xstep x' j) = xstep x j := by
  funext c
  show ZMod.castHom _ _ (xstep x' j c) = xstep x j c
  by_cases h : c = j
  · subst h; simp only [xstep]; rw [Pi.single_eq_same, Pi.single_eq_same, map_one]
  · simp only [xstep]; rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

/-- **Two sites at time distance `< x_t` with the same image are equal.** -/
theorem proj_inj {s s' : XSite x'} (hs : td s s' < (x timeAxis : ℕ)) (h : proj H s = proj H s') : s = s' := by
  have hd : ∀ c, (s - s') c = 0 := by
    intro c
    refine cast_zero_of_small (H.dvd c) _ ?_ ?_
    · by_cases hc : c = timeAxis
      · subst hc; exact hs
      · have h1 := ZMod.natAbs_valMinAbs_le ((s - s') c)
        have h2 : (x' c : ℕ) / 2 < (x c : ℕ) := by
          rw [H.same c hc]; have := (x c).pos; omega
        omega
    · exact congrFun (show proj H (s - s') = 0 by rw [proj_sub, h, sub_self]) c
  exact sub_eq_zero.mp (funext hd)

/-- **The covering does not increase time distances.** -/
lemma td_proj_le (s s' : XSite x') : td (proj H s) (proj H s') ≤ td s s' := by
  unfold td
  have e : proj H s timeAxis - proj H s' timeAxis
      = ZMod.castHom (H.dvd timeAxis) (ZMod (x timeAxis : ℕ)) (s timeAxis - s' timeAxis) := (map_sub _ _ _).symm
  rw [e]
  refine ZMod.natAbs_min_of_le_div_two _ _ _ ?_ (ZMod.natAbs_valMinAbs_le _)
  rw [ZMod.coe_valMinAbs]
  conv_rhs => rw [← castHom_intCast (H.dvd timeAxis), ZMod.coe_valMinAbs]

/-- **The centred lift** of a displacement. -/
def liftV (d : XSite x) : XSite x' := fun c => (Int.cast (ZMod.valMinAbs (d c)) : ZMod (x' c).val)

lemma proj_liftV (d : XSite x) : proj H (liftV (x' := x') d) = d := by
  funext c
  show ZMod.castHom (H.dvd c) (ZMod (x c : ℕ)) ((Int.cast (ZMod.valMinAbs (d c)) : ZMod (x' c).val)) = d c
  rw [castHom_intCast, ZMod.coe_valMinAbs]

include H in
lemma valMinAbs_liftV (d : XSite x) (c : Axis) : (liftV (x' := x') d c).valMinAbs = (d c).valMinAbs := by
  rw [liftV, ZMod.valMinAbs_spec]
  refine ⟨rfl, ?_⟩
  have h := ZMod.valMinAbs_mem_Ioc (d c)
  have hle : (x c : ℕ) ≤ (x' c : ℕ) := Nat.le_of_dvd (x' c).pos (H.dvd c)
  have hle' : ((x c : ℕ) : ℤ) ≤ ((x' c : ℕ) : ℤ) := by exact_mod_cast hle
  simp only [Set.mem_Ioc] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- **The inverse of the covering on a time window**: `liftAt s y = s + liftV (y − π s)`. -/
def liftAt (s : XSite x') (y : XSite x) : XSite x' := s + liftV (y - proj H s)

lemma proj_liftAt (s : XSite x') (y : XSite x) : proj H (liftAt H s y) = y := by
  rw [liftAt, proj_add, proj_liftV H, add_sub_cancel]

lemma td_liftAt (s : XSite x') (y : XSite x) : td s (liftAt H s y) = td (proj H s) y := by
  unfold td liftAt
  rw [Pi.add_apply, sub_add_cancel_left, ZMod.natAbs_valMinAbs_neg, valMinAbs_liftV H,
    Pi.sub_apply, ← ZMod.natAbs_valMinAbs_neg, neg_sub]

/-- **Lifting the image of a nearby site gives it back.** -/
lemma liftAt_proj {s s' : XSite x'} (hs : 2 * td s s' < (x timeAxis : ℕ)) : liftAt H s (proj H s') = s' := by
  refine proj_inj H ?_ (by rw [proj_liftAt])
  have t1 := td_triangle (liftAt H s (proj H s')) s s'
  have e1 : td (liftAt H s (proj H s')) s = td (proj H s) (proj H s') := by rw [td_comm, td_liftAt]
  have e2 := td_proj_le H s s'
  omega

/-! ### Faces and cubes -/

/-- A face down the covering. -/
def projF (p : XFace x') : XFace x := (proj H p.1, p.2)

/-- A cube down the covering. -/
def projQ (c : XCube x') : XCube x := (proj H c.1, c.2)

/-- **The cube coboundary commutes with the covering** for a cube and a face close in time. -/
lemma d2_proj {c : XCube x'} {p : XFace x'} (hs : td c.1 p.1 + 1 < (x timeAxis : ℕ)) :
    xd2 x (projQ H c) (projF H p) = xd2 x' c p := by
  simp only [xd2, projQ, projF]
  by_cases h0 : InQ c.2 p.2
  · simp [h0]
  rw [if_neg h0, if_neg h0]
  have hA : (proj H p.1 = proj H c.1) ↔ p.1 = c.1 := by
    constructor
    · intro h; exact proj_inj H (by rw [td_comm]; omega) h
    · intro h; rw [h]
  have hB : (proj H p.1 = proj H c.1 + xstep x (thirdAx c.2 p.2)) ↔ p.1 = c.1 + xstep x' (thirdAx c.2 p.2) := by
    rw [← proj_xstep H, ← proj_add]
    constructor
    · intro h
      refine proj_inj H ?_ h
      have t1 := td_triangle p.1 c.1 (c.1 + xstep x' (thirdAx c.2 p.2))
      have t2 := td_step c.1 (thirdAx c.2 p.2)
      rw [td_comm p.1 c.1] at t1
      omega
    · intro h; rw [h]
  split_ifs <;> first | rfl | (exfalso; tauto)

lemma projF_inj {p p' : XFace x'} (hs : td p.1 p'.1 < (x timeAxis : ℕ)) (h : projF H p = projF H p') : p = p' := by
  simp only [projF, Prod.mk.injEq] at h
  exact Prod.ext (proj_inj H hs h.1) h.2

/-- **Adjacency goes down the covering.** -/
lemma adj_proj (hn : 2 < (x timeAxis : ℕ)) {p p' : XFace x'} (h : SignedGas.Adj (xd2 x') p p') :
    SignedGas.Adj (xd2 x) (projF H p) (projF H p') := by
  obtain ⟨hne, c, h1, h2⟩ := h
  have s1 := td_of_d2 h1
  have s2 := td_of_d2 h2
  refine ⟨fun he => hne (projF_inj H ?_ he), projQ H c, ?_, ?_⟩
  · have := td_triangle p.1 c.1 p'.1; rw [td_comm p.1 c.1] at this; omega
  · rw [d2_proj H (by omega)]; exact h1
  · rw [d2_proj H (by omega)]; exact h2

/-- The lift of a face of the base near the image of a site. -/
def liftS (s : XSite x') (p' : XFace x) : XFace x' := (liftAt H s p'.1, p'.2)

lemma projF_liftS (s : XSite x') (p' : XFace x) : projF H (liftS H s p') = p' := by
  simp [projF, liftS, proj_liftAt]

/-- **Adjacency lifts up the covering.** -/
lemma adj_lift (hn : 4 < (x timeAxis : ℕ)) {p : XFace x'} {p' : XFace x}
    (h : SignedGas.Adj (xd2 x) (projF H p) p') : SignedGas.Adj (xd2 x') p (liftS H p.1 p') := by
  obtain ⟨hne, c, h1, h2⟩ := h
  have s1 := td_of_d2 h1
  have s2 := td_of_d2 h2
  set c' : XCube x' := (liftAt H p.1 c.1, c.2) with hc'
  have hq : projQ H c' = c := by simp [projQ, hc', proj_liftAt]
  have sc : td c'.1 p.1 ≤ 1 := by
    rw [td_comm, hc', td_liftAt, td_comm]; simpa [projF] using s1
  have sp : td c'.1 (liftS H p.1 p').1 ≤ 3 := by
    have t1 := td_triangle c'.1 p.1 (liftS H p.1 p').1
    have e : td p.1 (liftS H p.1 p').1 = td (proj H p.1) p'.1 := td_liftAt H _ _
    have t2 := td_triangle (proj H p.1) c.1 p'.1
    have s1' : td (proj H p.1) c.1 ≤ 1 := by rw [td_comm]; simpa [projF] using s1
    omega
  refine ⟨fun he => hne (by rw [he, projF_liftS]), c', ?_, ?_⟩
  · rw [← d2_proj H (by omega), hq]; exact h1
  · rw [← d2_proj H (by omega), hq, projF_liftS]; exact h2

lemma d2_ind {F C : Type*} [Fintype F] [DecidableEq F] (D : Matrix C F (ZMod 2)) (S : Finset F) (c : C) :
    (D *ᵥ SignedGas.ind S) c = ∑ p ∈ S, D c p := by
  simp only [Matrix.mulVec, dotProduct, SignedGas.ind, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- **A closed set of faces within a time window stays closed down the covering.** -/
lemma closed_proj {γ : Finset (XFace x')} {s : XSite x'} {r : ℕ} (hr : ∀ p ∈ γ, td s p.1 ≤ r)
    (h2r : 2 * r + 4 < (x timeAxis : ℕ)) (hc : xd2 x' *ᵥ SignedGas.ind γ = 0) :
    xd2 x *ᵥ SignedGas.ind (γ.image (projF H)) = 0 := by
  have hinj : Set.InjOn (projF H) γ := fun p hp p' hp' he => projF_inj H (by
    have := td_triangle p.1 s p'.1; rw [td_comm p.1 s] at this
    have := hr p hp; have := hr p' hp'; omega) he
  funext c
  rw [d2_ind, Finset.sum_image hinj, Pi.zero_apply]
  by_cases h : ∃ p ∈ γ, xd2 x c (projF H p) ≠ 0
  · obtain ⟨p, hp, hd⟩ := h
    have s1 := td_of_d2 hd
    set c' : XCube x' := (liftAt H s c.1, c.2) with hc'
    have hq : projQ H c' = c := by simp [projQ, hc', proj_liftAt]
    have hs : ∀ p' ∈ γ, td c'.1 p'.1 + 1 < (x timeAxis : ℕ) := by
      intro p' hp'
      have a1 : td c'.1 s = td (proj H s) c.1 := by rw [td_comm, hc', td_liftAt]
      have a2 : td (proj H s) (proj H p.1) ≤ r := (td_proj_le H _ _).trans (hr p hp)
      have a3 : td (proj H p.1) c.1 ≤ 1 := by rw [td_comm]; simpa [projF] using s1
      have a4 := td_triangle (proj H s) (proj H p.1) c.1
      have a5 := td_triangle c'.1 s p'.1
      have a6 := hr p' hp'
      omega
    calc ∑ p' ∈ γ, xd2 x c (projF H p') = ∑ p' ∈ γ, xd2 x' c' p' :=
          Finset.sum_congr rfl fun p' hp' => by rw [← hq, d2_proj H (hs p' hp')]
      _ = (xd2 x' *ᵥ SignedGas.ind γ) c' := (d2_ind _ γ c').symm
      _ = 0 := by rw [hc]; rfl
  · push Not at h
    exact Finset.sum_eq_zero fun p hp => h p hp

/-- **A closed set of faces within a time window of the image of a site lifts to a closed set.** -/
lemma closed_lift {γ : Finset (XFace x)} {s : XSite x'} {r : ℕ} (hr : ∀ p ∈ γ, td (proj H s) p.1 ≤ r)
    (h2r : 2 * r + 4 < (x timeAxis : ℕ)) (hc : xd2 x *ᵥ SignedGas.ind γ = 0) :
    xd2 x' *ᵥ SignedGas.ind (γ.image (liftS H s)) = 0 := by
  have hinj : Set.InjOn (liftS H s) γ := fun p _ p' _ he => by
    rw [← projF_liftS H s p, ← projF_liftS H s p', he]
  funext c
  rw [d2_ind, Finset.sum_image hinj, Pi.zero_apply]
  by_cases h : ∃ p ∈ γ, xd2 x' c (liftS H s p) ≠ 0
  · obtain ⟨p, hp, hd⟩ := h
    have s1 := td_of_d2 hd
    have hs : ∀ p' ∈ γ, td c.1 (liftS H s p').1 + 1 < (x timeAxis : ℕ) := by
      intro p' hp'
      have b1 : td s (liftS H s p).1 ≤ r := by rw [liftS, td_liftAt]; exact hr p hp
      have b2 : td s (liftS H s p').1 ≤ r := by rw [liftS, td_liftAt]; exact hr p' hp'
      have b3 := td_triangle c.1 (liftS H s p).1 s
      have b4 := td_triangle c.1 s (liftS H s p').1
      rw [td_comm (liftS H s p).1 s] at b3
      omega
    calc ∑ p' ∈ γ, xd2 x' c (liftS H s p') = ∑ p' ∈ γ, xd2 x (projQ H c) p' :=
          Finset.sum_congr rfl fun p' hp' => by rw [← d2_proj H (hs p' hp'), projF_liftS]
      _ = (xd2 x *ᵥ SignedGas.ind γ) (projQ H c) := (d2_ind _ γ _).symm
      _ = 0 := by rw [hc]; rfl
  · push Not at h
    exact Finset.sum_eq_zero fun p hp => h p hp

/-! ### Polymers -/

/-- Every face of the polymer has its base site within time distance `r` of `s`. -/
def Near {y : Axis → Side} (s : XSite y) (r : ℕ) (γ : Poly (xd2 y)) : Prop := ∀ p ∈ γ.1, td s p.1 ≤ r

lemma near_proj {s : XSite x'} {r : ℕ} {γ : Poly (xd2 x')} (h : Near s r γ) :
    ∀ q ∈ γ.1.image (projF H), td (proj H s) q.1 ≤ r := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
  exact (td_proj_le H _ _).trans (h p hp)

/-- **A polymer within a time window, down the covering.** -/
def projPoly {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ)) (γ : Poly (xd2 x')) (h : Near s r γ) :
    Poly (xd2 x) :=
  ⟨γ.1.image (projF H), by
    obtain ⟨p, hp⟩ := γ.2.1; exact ⟨_, mem_image_of_mem _ hp⟩,
   by
    intro q hq q' hq'
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    obtain ⟨p', hp', rfl⟩ := mem_image.mp hq'
    have hc := γ.2.2.1 p hp p' hp'
    induction hc with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
      exact (ih hab.2.1 (mem_image_of_mem _ hab.2.1)).tail
        ⟨adj_proj H (by omega) hab.1, mem_image_of_mem _ hab.2.1, mem_image_of_mem _ hab.2.2⟩,
   closed_proj H h h2r γ.2.2.2⟩

lemma card_projPoly {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ)) (γ : Poly (xd2 x'))
    (h : Near s r γ) : (projPoly H h2r γ h).1.card = γ.1.card := by
  refine card_image_of_injOn fun p hp p' hp' he => projF_inj H ?_ he
  have := td_triangle p.1 s p'.1; rw [td_comm p.1 s] at this
  have := h p hp; have := h p' hp'; omega

lemma liftS_liftS {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ)) {a b : XFace x}
    (ha : td (proj H s) a.1 ≤ r) (hb : td (proj H s) b.1 ≤ r) (hab : td a.1 b.1 ≤ 1) :
    liftS H (liftS H s a).1 b = liftS H s b := by
  refine projF_inj H ?_ (by rw [projF_liftS, projF_liftS])
  have e1 : td (liftS H (liftS H s a).1 b).1 (liftS H s a).1 = td a.1 b.1 := by
    rw [td_comm]
    show td (liftS H s a).1 (liftAt H (liftS H s a).1 b.1) = _
    rw [td_liftAt]
    show td (proj H (liftAt H s a.1)) b.1 = _
    rw [proj_liftAt]
  have e2 : td (liftS H s a).1 s = td (proj H s) a.1 := by rw [td_comm, liftS, td_liftAt]
  have e3 : td s (liftS H s b).1 = td (proj H s) b.1 := by rw [liftS, td_liftAt]
  have t1 := td_triangle (liftS H (liftS H s a).1 b).1 (liftS H s a).1 (liftS H s b).1
  have t2 := td_triangle (liftS H s a).1 s (liftS H s b).1
  omega

/-- **A polymer within a time window of the image of a site, up the covering.** -/
def liftPoly {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ)) (γ : Poly (xd2 x))
    (h : ∀ p ∈ γ.1, td (proj H s) p.1 ≤ r) : Poly (xd2 x') :=
  ⟨γ.1.image (liftS H s), by
    obtain ⟨p, hp⟩ := γ.2.1; exact ⟨_, mem_image_of_mem _ hp⟩,
   by
    intro q hq q' hq'
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    obtain ⟨p', hp', rfl⟩ := mem_image.mp hq'
    have hc := γ.2.2.1 p hp p' hp'
    induction hc with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
      have hadj : SignedGas.Adj (xd2 x') (liftS H s a) (liftS H s b) := by
        have := adj_lift H (by omega) (p := liftS H s a) (p' := b) (by rw [projF_liftS]; exact hab.1)
        rwa [liftS_liftS H h2r (h a hab.2.1) (h b hab.2.2) (td_adj hab.1)] at this
      exact (ih hab.2.1 (mem_image_of_mem _ hab.2.1)).tail
        ⟨hadj, mem_image_of_mem _ hab.2.1, mem_image_of_mem _ hab.2.2⟩,
   closed_lift H h h2r γ.2.2.2⟩

lemma near_lift {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ)) (γ : Poly (xd2 x))
    (h : ∀ p ∈ γ.1, td (proj H s) p.1 ≤ r) : Near s r (liftPoly H h2r γ h) := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
  rw [liftS, td_liftAt]; exact h p hp

theorem projPoly_liftPoly {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ)) (γ : Poly (xd2 x))
    (h : ∀ p ∈ γ.1, td (proj H s) p.1 ≤ r) :
    projPoly H h2r (liftPoly H h2r γ h) (near_lift H h2r γ h) = γ := by
  apply Subtype.ext
  show (γ.1.image (liftS H s)).image (projF H) = γ.1
  rw [image_image]
  conv_rhs => rw [← image_id (s := γ.1)]
  exact image_congr fun p _ => projF_liftS H s p

theorem liftPoly_projPoly {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ)) (γ : Poly (xd2 x'))
    (h : Near s r γ) : liftPoly H h2r (projPoly H h2r γ h) (near_proj H h) = γ := by
  apply Subtype.ext
  show (γ.1.image (projF H)).image (liftS H s) = γ.1
  rw [image_image]
  conv_rhs => rw [← image_id (s := γ.1)]
  refine image_congr fun p hp => ?_
  show (liftAt H s (proj H p.1), p.2) = p
  rw [liftAt_proj H (by have := h p hp; omega)]

/-- **Two polymers within a time window conflict exactly when their images do.** -/
theorem clash_proj_iff {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ)) {γ γ' : Poly (xd2 x')}
    (h : Near s r γ) (h' : Near s r γ') :
    Clash (xd2 x') γ γ' ↔ Clash (xd2 x) (projPoly H h2r γ h) (projPoly H h2r γ' h') := by
  have hsep : ∀ p ∈ γ.1, ∀ p' ∈ γ'.1, td p.1 p'.1 + 1 < (x timeAxis : ℕ) := fun p hp p' hp' => by
    have := td_triangle p.1 s p'.1
    rw [td_comm p.1 s] at this
    have := h p hp; have := h' p' hp'; omega
  constructor
  · rintro ⟨p, hp, p', hp', hc⟩
    refine ⟨projF H p, mem_image_of_mem _ hp, projF H p', mem_image_of_mem _ hp', ?_⟩
    rcases hc with he | ha
    · exact Or.inl (by rw [he])
    · exact Or.inr (adj_proj H (by omega) ha)
  · rintro ⟨q, hq, q', hq', hc⟩
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    obtain ⟨p', hp', rfl⟩ := mem_image.mp hq'
    refine ⟨p, hp, p', hp', ?_⟩
    rcases hc with he | ha
    · exact Or.inl (projF_inj H (by have := hsep p hp p' hp'; omega) he)
    · right
      have h1 := adj_lift H (by omega) ha
      have h2 : liftS H p.1 (projF H p') = p' := by
        refine projF_inj H ?_ (projF_liftS H p.1 (projF H p'))
        have e1 : td (liftS H p.1 (projF H p')).1 p.1 = td (proj H p.1) (proj H p'.1) := by
          rw [td_comm, liftS, td_liftAt]; rfl
        have e2 : td (proj H p.1) (proj H p'.1) ≤ 1 := td_adj ha
        have t := td_triangle (liftS H p.1 (projF H p')).1 p.1 p'.1
        have := hsep p hp p' hp'
        omega
      rwa [h2] at h1

end Cover

end YangMills.TimeCover
