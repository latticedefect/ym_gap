import YMGap.SignedGas

/-!
# A closed `ℤ/2` plaquette field with few faces is a coboundary (2026-11-20)

## Where this comes from

Step (D) of `scratch_z2sectors/PLAN.md`, its first part (Tom, 2026-11-20: "let attack ym"). `SignedGas` wrote
`G(τ) = Σ_{ω closed} y^{|ω|} (−1)^{τ·ω}` as a gas of connected closed polymers with the activities
`y^{|γ|} (−1)^{τ·γ}`, and proved that a polymer which is a coboundary has the activity `y^{|γ|}` for every 2-cycle
`τ` (`activity_eq_of_exact`). What was left open there: a polymer that does not wrap round the torus is a coboundary.

## What is proved

On the torus with four periods `x`, a closed field `ω` (`d2 ω = 0`) with fewer nonzero faces than each of the periods
`x 0`, `x 1`, `x 2` is `d1 s` for a field `s` on the links (`exact_of_wt_lt`). Nothing is asked of the period `x 3`
(the time axis of `slabX n M`), and connectedness is not used.

## How

Fewer faces than the period along an axis leaves a level of that axis with no face of `ω` (`exists_level`). With such
levels `t₀`, `u₀`, `v₀` on the axes `0`, `1`, `2` (`exact_of_levels`):

* On the links along `b ≠ 0`, `s` is the sum of the faces of the plane `(0, b)` down the line along `0` from the
  level `t₀` (`lineP`, a primitive on the circle: `prim`). On a face of a plane `(b, c)`, `b, c ≠ 0`, the cube
  equation telescopes the four primitives to `ω` at the face plus `ω` at the level `t₀`, which is zero (`face_bc`).
  On a face of the plane `(0, b)` the two primitives differ by `ω` at the face, except across the level `t₀`, where
  the difference is the sum over the whole line (`lineS`, `lineP_step0`).
* The sums over the whole lines are a closed field of the three transverse axes (`lineS_closed`). On the links along
  `0` that cross the level `t₀`, `s` is its primitive along the axis `1` from the level `u₀` (`hP`): the step along
  `2` or `3` telescopes by that closedness (`hP_step_ne`), and the step along `1` holds once the sum over the whole
  plane `(0, 1)` vanishes (`hP_step1`).
* The sum over the whole plane `(0, 1)` does not change along the axis `2` (`planeS_step`), so it equals its value at
  the level `v₀`, which is zero (`planeS_zero`).

## What it gives

`activity_eq_of_small`, `activity_eq_of_small_slab`: on the torus `(M; n, n, n)` a polymer with fewer than `n` faces
has the activity `y^{|γ|}` for every 2-cycle `τ`. So the gases of `G(τ)` and `G(0)` differ only at polymers with at
least `n` faces.

## Not here

The bound on the clusters that hold a polymer with at least `n` faces, the time covering of fibre two for `G(0)`,
and the count of the cycles in a coset (the rest of (D), and (E)).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.SmallExact

open Function Finset Matrix
open YM YM.Lattice YM.Wilson YM.Slice
open YangMills.TorusLattice YangMills.TorusTwist YangMills.SectorTorus YangMills.Z2Poisson YangMills.Z2Torus
open YangMills.SectorCycles YangMills.SignedGas

/-! ## Sums on the circle `ZMod L` -/

section Line

variable {L : ℕ} [NeZero L]

lemma val_succ_of_ne {w : ZMod L} (h : w + 1 ≠ 0) : (w + 1).val = w.val + 1 := by
  have hw : w + 1 = ((w.val + 1 : ℕ) : ZMod L) := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  have hlt : w.val + 1 < L := by
    by_contra hcon
    have hle := ZMod.val_lt w
    have hL : w.val + 1 = L := by omega
    exact h (by rw [hw, hL, ZMod.natCast_self])
  rw [hw, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

lemma val_wrap {w : ZMod L} (h : w + 1 = 0) : w.val + 1 = L := by
  have hw : ((w.val + 1 : ℕ) : ZMod L) = 0 := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, h]
  have hdvd : L ∣ w.val + 1 := (CharP.cast_eq_zero_iff (ZMod L) L (w.val + 1)).1 hw
  have hle := ZMod.val_lt w
  have hge := Nat.le_of_dvd (Nat.succ_pos _) hdvd
  omega

/-- The points `t, t + 1, …, t + (L − 1)` are the whole circle. -/
lemma sum_range_shift {A : Type*} [AddCommMonoid A] (t : ZMod L) (g : ZMod L → A) :
    ∑ j ∈ range L, g (t + (j : ZMod L)) = ∑ w, g w := by
  refine Finset.sum_nbij' (fun j => t + (j : ZMod L)) (fun w => (w - t).val) ?_ ?_ ?_ ?_ ?_
  · intro j _; exact mem_univ _
  · intro w _; exact mem_range.2 (ZMod.val_lt _)
  · intro j hj
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.1 hj)]
  · intro w _
    simp
  · intro j _; rfl

/-- **The primitive on the circle from the base `t`**: the sum of `g` over the points from `t` up to `z`, `z`
excluded. -/
def prim {A : Type*} [AddCommMonoid A] (t : ZMod L) (g : ZMod L → A) (z : ZMod L) : A :=
  ∑ k ∈ range (z - t).val, g (t + (k : ZMod L))

lemma prim_base {A : Type*} [AddCommMonoid A] (t : ZMod L) (g : ZMod L → A) : prim t g t = 0 := by
  simp [prim]

lemma prim_add {A : Type*} [AddCommMonoid A] (t : ZMod L) (g g' : ZMod L → A) (z : ZMod L) :
    prim t (fun w => g w + g' w) z = prim t g z + prim t g' z := by
  simp [prim, sum_add_distrib]

/-- **One step of the primitive**: it grows by `g z`, except across the base, where the two sides differ by the sum
over the whole circle. -/
lemma prim_succ {A : Type*} [AddCommMonoid A] (t : ZMod L) (g : ZMod L → A) (z : ZMod L) :
    prim t g (z + 1) + (if z + 1 = t then ∑ w, g w else 0) = prim t g z + g z := by
  have hz : t + (((z - t).val : ℕ) : ZMod L) = z := by
    rw [ZMod.natCast_zmod_val, add_sub_cancel]
  by_cases h : z + 1 = t
  · rw [if_pos h, h, prim_base, zero_add]
    have hw : (z - t).val + 1 = L := val_wrap (by rw [← h]; ring)
    have e1 : prim t g z + g z = ∑ j ∈ range ((z - t).val + 1), g (t + (j : ZMod L)) := by
      rw [sum_range_succ, hz]; rfl
    rw [e1, hw, sum_range_shift]
  · rw [if_neg h, add_zero]
    have hne : (z - t) + 1 ≠ 0 := fun h0 => h (by linear_combination h0)
    have hv : (z + 1 - t).val = (z - t).val + 1 := by
      rw [show z + 1 - t = (z - t) + 1 by ring]
      exact val_succ_of_ne hne
    unfold prim
    rw [hv, sum_range_succ, hz]

/-- The primitive of a difference telescopes. -/
lemma prim_diff {A : Type*} [AddCommGroup A] (t : ZMod L) (G : ZMod L → A) (z : ZMod L) :
    prim t (fun w => G (w + 1) - G w) z = G z - G t := by
  have key : ∀ k : ℕ, ∑ j ∈ range k, (G (t + (j : ZMod L) + 1) - G (t + (j : ZMod L)))
      = G (t + (k : ZMod L)) - G t := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih, Nat.cast_succ, ← add_assoc]
      abel
  have h := key (z - t).val
  rw [ZMod.natCast_zmod_val, add_sub_cancel] at h
  exact h

/-- The same with values in `ℤ/2`. -/
lemma prim_tele (t : ZMod L) (G : ZMod L → ZMod 2) (z : ZMod L) :
    prim t (fun w => G w + G (w + 1)) z = G z + G t := by
  have h := prim_diff t G z
  have e : (fun w => G (w + 1) - G w) = fun w => G w + G (w + 1) := by
    funext w; rw [CharTwo.sub_eq_add, add_comm]
  rw [e, CharTwo.sub_eq_add] at h
  exact h

/-- Round the whole circle the differences cancel. -/
lemma sum_tele (G : ZMod L → ZMod 2) : ∑ w, (G w + G (w + 1)) = 0 := by
  have h := Equiv.sum_comp (Equiv.addRight (1 : ZMod L)) G
  simp only [Equiv.coe_addRight] at h
  rw [sum_add_distrib, h]
  exact CharTwo.add_self_eq_zero _

/-- A function on the circle unchanged by a step is constant. -/
lemma const_of_step {A : Type*} [AddCommGroup A] (φ : ZMod L → A) (h : ∀ v, φ (v + 1) = φ v) (v w : ZMod L) :
    φ v = φ w := by
  have hd := prim_diff w φ v
  have e : (fun u => φ (u + 1) - φ u) = fun _ => (0 : A) := by
    funext u; rw [h u, sub_self]
  have h0 : prim w (fun _ : ZMod L => (0 : A)) v = 0 := by simp [prim]
  rw [e, h0] at hd
  exact sub_eq_zero.1 hd.symm

end Line

/-! ## Arithmetic in `ℤ/2` -/

lemma z2_face : ∀ a b c d W o : ZMod 2, b + W = d + o → a + c = W → a + b + c + d = o := by decide

lemma z2_cube : ∀ a a' b b' c c' : ZMod 2, a + a' + (b + b') + (c + c') = 0 → a + b' + a' + b = c + c' := by
  decide

lemma z2_four : ∀ a b c d : ZMod 2, a + b + c + d = 0 → a + c = d + b := by decide

lemma z2_cancel : ∀ a o : ZMod 2, a + (a + o) = o := by decide

lemma z2_eq : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide

/-! ## Sites, steps and lines -/

section Torus

variable {x : Axis → Side}

lemma upd_step_self (p : XSite x) (i : Axis) (z : Per (x i)) :
    update (p + xstep x i) i z = update p i z := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [update_of_ne h, xstep, Pi.single_eq_of_ne h]

lemma upd_step_ne (p : XSite x) {i c : Axis} (hc : i ≠ c) (z : Per (x i)) :
    update (p + xstep x c) i z = update p i z + xstep x c := by
  funext j
  by_cases h : j = i
  · subst h
    simp [xstep, Pi.single_eq_of_ne hc]
  · simp [update_of_ne h]

lemma upd_add_step (p : XSite x) (i : Axis) (z : Per (x i)) :
    update p i z + xstep x i = update p i (z + 1) := by
  funext j
  by_cases h : j = i
  · subst h; simp [xstep]
  · simp [update_of_ne h, xstep, Pi.single_eq_of_ne h]

lemma step_apply_self (p : XSite x) (i : Axis) : (p + xstep x i) i = p i + 1 := by simp [xstep]

lemma step_apply_ne (p : XSite x) {i c : Axis} (hc : i ≠ c) : (p + xstep x c) i = p i := by
  simp [xstep, Pi.single_eq_of_ne hc]

/-! ## The cube equations of a closed field -/

variable (ω : XFace x → ZMod 2)

lemma cube3 (hω : xd2 x *ᵥ ω = 0) (P : XSite x) :
    ω (P, q01) + ω (P + xstep x 2, q01) + (ω (P, q02) + ω (P + xstep x 1, q02))
      + (ω (P, q12) + ω (P + xstep x 0, q12)) = 0 := by
  have h : (xd2 x *ᵥ ω) (P, 3) = 0 := by rw [hω]; rfl
  rw [xd2_mulVec x ω (P, 3), sum_plaqAxes] at h
  have a1 : ¬ InQ 3 q01 := by decide
  have a2 : ¬ InQ 3 q02 := by decide
  have a3 : InQ 3 q03 := by decide
  have a4 : ¬ InQ 3 q12 := by decide
  have a5 : InQ 3 q13 := by decide
  have a6 : InQ 3 q23 := by decide
  have t1 : thirdAx 3 q01 = 2 := by decide
  have t2 : thirdAx 3 q02 = 1 := by decide
  have t4 : thirdAx 3 q12 = 0 := by decide
  dsimp only at h
  rw [if_neg a1, if_neg a2, if_pos a3, if_neg a4, if_pos a5, if_pos a6, t1, t2, t4] at h
  simp only [add_zero] at h
  exact h

lemma cube2 (hω : xd2 x *ᵥ ω = 0) (P : XSite x) :
    ω (P, q01) + ω (P + xstep x 3, q01) + (ω (P, q03) + ω (P + xstep x 1, q03))
      + (ω (P, q13) + ω (P + xstep x 0, q13)) = 0 := by
  have h : (xd2 x *ᵥ ω) (P, 2) = 0 := by rw [hω]; rfl
  rw [xd2_mulVec x ω (P, 2), sum_plaqAxes] at h
  have a1 : ¬ InQ 2 q01 := by decide
  have a2 : InQ 2 q02 := by decide
  have a3 : ¬ InQ 2 q03 := by decide
  have a4 : InQ 2 q12 := by decide
  have a5 : ¬ InQ 2 q13 := by decide
  have a6 : InQ 2 q23 := by decide
  have t1 : thirdAx 2 q01 = 3 := by decide
  have t3 : thirdAx 2 q03 = 1 := by decide
  have t5 : thirdAx 2 q13 = 0 := by decide
  dsimp only at h
  rw [if_neg a1, if_pos a2, if_neg a3, if_pos a4, if_neg a5, if_pos a6, t1, t3, t5] at h
  simp only [add_zero] at h
  exact h

lemma cube1 (hω : xd2 x *ᵥ ω = 0) (P : XSite x) :
    ω (P, q02) + ω (P + xstep x 3, q02) + (ω (P, q03) + ω (P + xstep x 2, q03))
      + (ω (P, q23) + ω (P + xstep x 0, q23)) = 0 := by
  have h : (xd2 x *ᵥ ω) (P, 1) = 0 := by rw [hω]; rfl
  rw [xd2_mulVec x ω (P, 1), sum_plaqAxes] at h
  have a1 : InQ 1 q01 := by decide
  have a2 : ¬ InQ 1 q02 := by decide
  have a3 : ¬ InQ 1 q03 := by decide
  have a4 : InQ 1 q12 := by decide
  have a5 : InQ 1 q13 := by decide
  have a6 : ¬ InQ 1 q23 := by decide
  have t2 : thirdAx 1 q02 = 3 := by decide
  have t3 : thirdAx 1 q03 = 2 := by decide
  have t6 : thirdAx 1 q23 = 0 := by decide
  dsimp only at h
  rw [if_pos a1, if_neg a2, if_neg a3, if_pos a4, if_pos a5, if_neg a6, t2, t3, t6] at h
  simp only [add_zero, zero_add] at h
  exact h

/-- The cube with the axes `0, 1, 2` along the line through `p` in the direction `0`. -/
lemma plane_pt12 (hω : xd2 x *ᵥ ω = 0) (p : XSite x) (z : Per (x 0)) :
    ω (update p 0 z, q01) + ω (update p 0 z + xstep x 1, q02) + ω (update p 0 z + xstep x 2, q01)
      + ω (update p 0 z, q02) = ω (update p 0 z, q12) + ω (update p 0 (z + 1), q12) := by
  have h := cube3 ω hω (update p 0 z)
  rw [upd_add_step p 0 z] at h
  exact z2_cube _ _ _ _ _ _ h

/-- The cube with the axes `0, 1, 3`. -/
lemma plane_pt13 (hω : xd2 x *ᵥ ω = 0) (p : XSite x) (z : Per (x 0)) :
    ω (update p 0 z, q01) + ω (update p 0 z + xstep x 1, q03) + ω (update p 0 z + xstep x 3, q01)
      + ω (update p 0 z, q03) = ω (update p 0 z, q13) + ω (update p 0 (z + 1), q13) := by
  have h := cube2 ω hω (update p 0 z)
  rw [upd_add_step p 0 z] at h
  exact z2_cube _ _ _ _ _ _ h

/-- The cube with the axes `0, 2, 3`. -/
lemma plane_pt23 (hω : xd2 x *ᵥ ω = 0) (p : XSite x) (z : Per (x 0)) :
    ω (update p 0 z, q02) + ω (update p 0 z + xstep x 2, q03) + ω (update p 0 z + xstep x 3, q02)
      + ω (update p 0 z, q03) = ω (update p 0 z, q23) + ω (update p 0 (z + 1), q23) := by
  have h := cube1 ω hω (update p 0 z)
  rw [upd_add_step p 0 z] at h
  exact z2_cube _ _ _ _ _ _ h

/-! ## The primitive along the axis `0` -/

variable (t₀ : Per (x 0)) (u₀ : Per (x 1))

/-- The faces of the plane `q` down the line along the axis `0`, from the level `t₀` to the site. -/
def lineP (q : AxPair) (p : XSite x) : ZMod 2 :=
  prim t₀ (fun z : Per (x 0) => ω (update p 0 z, q)) (p 0)

/-- The faces of the plane `q` over the whole line along the axis `0`. -/
def lineS (q : AxPair) (p : XSite x) : ZMod 2 := ∑ z : Per (x 0), ω (update p 0 z, q)

/-- Along the axis `0` the primitive grows by the face, except across the level `t₀`. -/
lemma lineP_step0 (q : AxPair) (p : XSite x) :
    lineP ω t₀ q (p + xstep x 0) + (if p 0 + 1 = t₀ then lineS ω q p else 0)
      = lineP ω t₀ q p + ω (p, q) := by
  have h := prim_succ t₀ (fun z : Per (x 0) => ω (update p 0 z, q)) (p 0)
  simp only [update_eq_self] at h
  unfold lineP lineS
  simp only [upd_step_self, step_apply_self]
  exact h

lemma lineP_step_ne (q : AxPair) (p : XSite x) {c : Axis} (hc : (0 : Axis) ≠ c) :
    lineP ω t₀ q (p + xstep x c)
      = prim t₀ (fun z : Per (x 0) => ω (update p 0 z + xstep x c, q)) (p 0) := by
  unfold lineP
  simp only [upd_step_ne p hc, step_apply_ne p hc]

/-- **A face of a plane `(b, c)` away from the axis `0`**: the four primitives telescope to the face. -/
lemma face_bc (qb qc qbc : AxPair) {b c : Axis} (hb : (0 : Axis) ≠ b) (hc : (0 : Axis) ≠ c)
    (hpt : ∀ (p : XSite x) (z : Per (x 0)),
      ω (update p 0 z, qb) + ω (update p 0 z + xstep x b, qc) + ω (update p 0 z + xstep x c, qb)
        + ω (update p 0 z, qc) = ω (update p 0 z, qbc) + ω (update p 0 (z + 1), qbc))
    (H0 : ∀ p q, p 0 = t₀ → ω (p, q) = 0) (p : XSite x) :
    lineP ω t₀ qb p + lineP ω t₀ qc (p + xstep x b) + lineP ω t₀ qb (p + xstep x c) + lineP ω t₀ qc p
      = ω (p, qbc) := by
  rw [lineP_step_ne ω t₀ qc p hb, lineP_step_ne ω t₀ qb p hc]
  unfold lineP
  rw [← prim_add, ← prim_add, ← prim_add]
  have e : (fun z : Per (x 0) => ω (update p 0 z, qb) + ω (update p 0 z + xstep x b, qc)
      + ω (update p 0 z + xstep x c, qb) + ω (update p 0 z, qc))
      = fun z : Per (x 0) => ω (update p 0 z, qbc) + ω (update p 0 (z + 1), qbc) := funext (hpt p)
  rw [e]
  have h := prim_tele t₀ (fun z : Per (x 0) => ω (update p 0 z, qbc)) (p 0)
  simp only [update_eq_self] at h
  rw [h, H0 (update p 0 t₀) qbc (by simp), add_zero]

/-! ## The sums over whole lines, and their primitive along the axis `1` -/

lemma lineS_step_ne (q : AxPair) (p : XSite x) {c : Axis} (hc : (0 : Axis) ≠ c) :
    lineS ω q (p + xstep x c) = ∑ z : Per (x 0), ω (update p 0 z + xstep x c, q) := by
  unfold lineS
  simp only [upd_step_ne p hc]

/-- **The sums over whole lines are a closed field of the transverse axes.** -/
lemma lineS_closed (qb qc qbc : AxPair) {b c : Axis} (hb : (0 : Axis) ≠ b) (hc : (0 : Axis) ≠ c)
    (hpt : ∀ (p : XSite x) (z : Per (x 0)),
      ω (update p 0 z, qb) + ω (update p 0 z + xstep x b, qc) + ω (update p 0 z + xstep x c, qb)
        + ω (update p 0 z, qc) = ω (update p 0 z, qbc) + ω (update p 0 (z + 1), qbc))
    (P : XSite x) :
    lineS ω qb P + lineS ω qc (P + xstep x b) + lineS ω qb (P + xstep x c) + lineS ω qc P = 0 := by
  rw [lineS_step_ne ω qc P hb, lineS_step_ne ω qb P hc]
  unfold lineS
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine (sum_congr rfl fun z _ => hpt P z).trans ?_
  exact sum_tele (fun z : Per (x 0) => ω (update P 0 z, qbc))

/-- The primitive along the axis `1`, from the level `u₀`, of the line sums of the plane `(0, 1)`. -/
def hP (p : XSite x) : ZMod 2 :=
  prim u₀ (fun w : Per (x 1) => lineS ω q01 (update p 1 w)) (p 1)

/-- The sum of the faces of the plane `(0, 1)` over the whole coordinate plane through the site. -/
def planeS (p : XSite x) : ZMod 2 := ∑ w : Per (x 1), lineS ω q01 (update p 1 w)

lemma hP_step1 (hF : ∀ p : XSite x, planeS ω p = 0) (p : XSite x) :
    hP ω u₀ p + hP ω u₀ (p + xstep x 1) = lineS ω q01 p := by
  have h := prim_succ u₀ (fun w : Per (x 1) => lineS ω q01 (update p 1 w)) (p 1)
  have hF' : (∑ w : Per (x 1), lineS ω q01 (update p 1 w)) = 0 := hF p
  simp only [update_eq_self, hF', ite_self, add_zero] at h
  have e : hP ω u₀ (p + xstep x 1)
      = prim u₀ (fun w : Per (x 1) => lineS ω q01 (update p 1 w)) (p 1 + 1) := by
    unfold hP
    simp only [upd_step_self, step_apply_self]
  rw [e, h]
  exact z2_cancel _ _

lemma hP_step_ne (qb : AxPair) {b : Axis} (hb : (1 : Axis) ≠ b)
    (hcl : ∀ P : XSite x,
      lineS ω q01 P + lineS ω qb (P + xstep x 1) + lineS ω q01 (P + xstep x b) + lineS ω qb P = 0)
    (hbase : ∀ P : XSite x, P 1 = u₀ → lineS ω qb P = 0) (p : XSite x) :
    hP ω u₀ p + hP ω u₀ (p + xstep x b) = lineS ω qb p := by
  have e : hP ω u₀ (p + xstep x b)
      = prim u₀ (fun w : Per (x 1) => lineS ω q01 (update p 1 w + xstep x b)) (p 1) := by
    unfold hP
    simp only [upd_step_ne p hb, step_apply_ne p hb]
  rw [e]
  unfold hP
  rw [← prim_add]
  have e2 : (fun w : Per (x 1) => lineS ω q01 (update p 1 w) + lineS ω q01 (update p 1 w + xstep x b))
      = fun w : Per (x 1) => lineS ω qb (update p 1 w) + lineS ω qb (update p 1 (w + 1)) := by
    funext w
    have h := hcl (update p 1 w)
    rw [upd_add_step p 1 w] at h
    exact z2_four _ _ _ _ h
  rw [e2]
  have h := prim_tele u₀ (fun w : Per (x 1) => lineS ω qb (update p 1 w)) (p 1)
  simp only [update_eq_self] at h
  rw [h, hbase (update p 1 u₀) (by simp), add_zero]

/-- The sum over the plane `(0, 1)` does not change along the axis `2`. -/
lemma planeS_step
    (hcl : ∀ P : XSite x,
      lineS ω q01 P + lineS ω q02 (P + xstep x 1) + lineS ω q01 (P + xstep x 2) + lineS ω q02 P = 0)
    (p : XSite x) : planeS ω (p + xstep x 2) = planeS ω p := by
  have h12 : (1 : Axis) ≠ 2 := by decide
  have h : ∑ w : Per (x 1), (lineS ω q01 (update p 1 w) + lineS ω q01 (update p 1 w + xstep x 2)) = 0 := by
    refine (sum_congr rfl fun w _ => ?_).trans (sum_tele (fun w : Per (x 1) => lineS ω q02 (update p 1 w)))
    have h := hcl (update p 1 w)
    rw [upd_add_step p 1 w] at h
    exact z2_four _ _ _ _ h
  rw [sum_add_distrib] at h
  unfold planeS
  simp only [upd_step_ne p h12]
  exact z2_eq _ _ h

/-- **The sum over the plane `(0, 1)` vanishes** when a level of the axis `2` has no face. -/
lemma planeS_zero
    (hcl : ∀ P : XSite x,
      lineS ω q01 P + lineS ω q02 (P + xstep x 1) + lineS ω q01 (P + xstep x 2) + lineS ω q02 P = 0)
    (v₀ : Per (x 2)) (H2 : ∀ p q, p 2 = v₀ → ω (p, q) = 0) (p : XSite x) : planeS ω p = 0 := by
  have hstep : ∀ v : Per (x 2), planeS ω (update p 2 (v + 1)) = planeS ω (update p 2 v) := by
    intro v
    rw [← upd_add_step p 2 v]
    exact planeS_step ω hcl _
  have hc := const_of_step (fun v : Per (x 2) => planeS ω (update p 2 v)) hstep (p 2) v₀
  simp only [update_eq_self] at hc
  rw [hc]
  unfold planeS lineS
  refine sum_eq_zero fun w _ => sum_eq_zero fun z _ => H2 _ _ ?_
  rw [update_of_ne (by decide : (2 : Axis) ≠ 0), update_of_ne (by decide : (2 : Axis) ≠ 1), update_self]

/-! ## The field on the links -/

/-- On the links along the axis `0`: zero, except across the level `t₀`, where it is `hP`. -/
def S0 (p : XSite x) : ZMod 2 := if p 0 + 1 = t₀ then hP ω u₀ p else 0

/-- **The field on the links whose coboundary is `ω`.** -/
def edge (l : XEdge x) : ZMod 2 :=
  ![S0 ω t₀ u₀ l.1, lineP ω t₀ q01 l.1, lineP ω t₀ q02 l.1, lineP ω t₀ q03 l.1] l.2

lemma edge_zero (p : XSite x) : edge ω t₀ u₀ (p, 0) = S0 ω t₀ u₀ p := rfl
lemma edge_one (p : XSite x) : edge ω t₀ u₀ (p, 1) = lineP ω t₀ q01 p := rfl
lemma edge_two (p : XSite x) : edge ω t₀ u₀ (p, 2) = lineP ω t₀ q02 p := rfl
lemma edge_three (p : XSite x) : edge ω t₀ u₀ (p, 3) = lineP ω t₀ q03 p := rfl

/-- **A face of a plane `(0, b)`**: the primitive's step and the correction across the level `t₀`. -/
lemma face_0b (qb : AxPair) {b : Axis} (hb : (0 : Axis) ≠ b)
    (hh : ∀ p : XSite x, hP ω u₀ p + hP ω u₀ (p + xstep x b) = lineS ω qb p) (p : XSite x) :
    S0 ω t₀ u₀ p + lineP ω t₀ qb (p + xstep x 0) + S0 ω t₀ u₀ (p + xstep x b) + lineP ω t₀ qb p
      = ω (p, qb) := by
  have h1 := lineP_step0 ω t₀ qb p
  have h2 : S0 ω t₀ u₀ p + S0 ω t₀ u₀ (p + xstep x b)
      = if p 0 + 1 = t₀ then lineS ω qb p else 0 := by
    unfold S0
    rw [step_apply_ne p hb]
    split_ifs with hw
    · exact hh p
    · exact add_zero 0
  exact z2_face _ _ _ _ _ _ h1 h2

/-! ## The theorem -/

variable {ω}

/-- **A closed field with an empty level on each of the axes `0`, `1`, `2` is a coboundary.** -/
theorem exact_of_levels (hω : xd2 x *ᵥ ω = 0) (t₀ : Per (x 0)) (u₀ : Per (x 1)) (v₀ : Per (x 2))
    (H0 : ∀ p q, p 0 = t₀ → ω (p, q) = 0) (H1 : ∀ p q, p 1 = u₀ → ω (p, q) = 0)
    (H2 : ∀ p q, p 2 = v₀ → ω (p, q) = 0) : ∃ s : XEdge x → ZMod 2, xd1 x *ᵥ s = ω := by
  have pt12 := plane_pt12 ω hω
  have pt13 := plane_pt13 ω hω
  have pt23 := plane_pt23 ω hω
  have cl12 : ∀ P : XSite x,
      lineS ω q01 P + lineS ω q02 (P + xstep x 1) + lineS ω q01 (P + xstep x 2) + lineS ω q02 P = 0 :=
    lineS_closed ω q01 q02 q12 (by decide) (by decide) pt12
  have cl13 : ∀ P : XSite x,
      lineS ω q01 P + lineS ω q03 (P + xstep x 1) + lineS ω q01 (P + xstep x 3) + lineS ω q03 P = 0 :=
    lineS_closed ω q01 q03 q13 (by decide) (by decide) pt13
  have hF : ∀ p : XSite x, planeS ω p = 0 := planeS_zero ω cl12 v₀ H2
  have base : ∀ (q : AxPair) (P : XSite x), P 1 = u₀ → lineS ω q P = 0 := by
    intro q P hP1
    unfold lineS
    refine sum_eq_zero fun z _ => H1 _ _ ?_
    rw [update_of_ne (by decide : (1 : Axis) ≠ 0)]
    exact hP1
  have hh1 := hP_step1 ω u₀ hF
  have hh2 := hP_step_ne ω u₀ q02 (b := 2) (by decide) cl12 (base q02)
  have hh3 := hP_step_ne ω u₀ q03 (b := 3) (by decide) cl13 (base q03)
  refine ⟨edge ω t₀ u₀, ?_⟩
  funext f
  obtain ⟨p, q⟩ := f
  rw [xd1_mulVec]
  have hq : q ∈ ({q01, q02, q03, q12, q13, q23} : Finset AxPair) := by
    rw [← univ_plaqAxes]; exact mem_univ q
  simp only [mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact face_0b ω t₀ u₀ q01 (b := 1) (by decide) hh1 p
  · exact face_0b ω t₀ u₀ q02 (b := 2) (by decide) hh2 p
  · exact face_0b ω t₀ u₀ q03 (b := 3) (by decide) hh3 p
  · exact face_bc ω t₀ q01 q02 q12 (b := 1) (c := 2) (by decide) (by decide) pt12 H0 p
  · exact face_bc ω t₀ q01 q03 q13 (b := 1) (c := 3) (by decide) (by decide) pt13 H0 p
  · exact face_bc ω t₀ q02 q03 q23 (b := 2) (c := 3) (by decide) (by decide) pt23 H0 p

variable (ω)

/-- Fewer nonzero faces than the period along `m` leaves a level of `m` with no face. -/
lemma exists_level (m : Axis) (h : wt ω < (x m : ℕ)) :
    ∃ t : Per (x m), ∀ p q, p m = t → ω (p, q) = 0 := by
  by_contra hcon
  push Not at hcon
  have hle : Fintype.card (Per (x m)) ≤ wt ω := by
    unfold wt
    calc Fintype.card (Per (x m)) = (univ : Finset (Per (x m))).card := card_univ.symm
      _ ≤ ((univ.filter fun k : XFace x => ω k ≠ 0).image fun k => k.1 m).card := by
          refine card_le_card fun t _ => ?_
          obtain ⟨p, q, hp, hne⟩ := hcon t
          exact mem_image.2 ⟨(p, q), mem_filter.2 ⟨mem_univ _, hne⟩, hp⟩
      _ ≤ _ := card_image_le
  rw [ZMod.card] at hle
  omega

variable {ω}

/-- **A closed field with fewer nonzero faces than each of the periods `x 0`, `x 1`, `x 2` is a coboundary.** On
the proof path it is the first part of step (D): the polymers that can meet a 2-cycle oddly have at least as many
faces as the shortest of these periods. -/
theorem exact_of_wt_lt (hω : xd2 x *ᵥ ω = 0) (h0 : wt ω < (x 0 : ℕ)) (h1 : wt ω < (x 1 : ℕ))
    (h2 : wt ω < (x 2 : ℕ)) : ∃ s : XEdge x → ZMod 2, xd1 x *ᵥ s = ω := by
  obtain ⟨t₀, H0⟩ := exists_level ω 0 h0
  obtain ⟨u₀, H1⟩ := exists_level ω 1 h1
  obtain ⟨v₀, H2⟩ := exists_level ω 2 h2
  exact exact_of_levels hω t₀ u₀ v₀ H0 H1 H2

/-- **A polymer with fewer faces than the periods `x 0`, `x 1`, `x 2` has the unsigned activity for every
2-cycle.** -/
theorem activity_eq_of_small (y : ℝ) {τ : XFace x → ZMod 2} (hτ : τ ∈ kerT (xd1 x)) (γ : Poly (xd2 x))
    (h0 : γ.1.card < (x 0 : ℕ)) (h1 : γ.1.card < (x 1 : ℕ)) (h2 : γ.1.card < (x 2 : ℕ)) :
    activity (xd2 x) y τ γ = y ^ γ.1.card := by
  obtain ⟨s, hs⟩ := exact_of_wt_lt (ω := SignedGas.ind γ.1) γ.2.2.2 (by rwa [SignedGas.wt_ind])
    (by rwa [SignedGas.wt_ind]) (by rwa [SignedGas.wt_ind])
  exact activity_eq_of_exact x y hτ hs.symm

end Torus

/-- **On the torus `(M; n, n, n)` a polymer with fewer than `n` faces has the unsigned activity for every
2-cycle**, whatever the time period `M`. On the proof path: `G(τ)` and `G(0)` are gases with the same activities
below `n` faces. -/
theorem activity_eq_of_small_slab {n M : Side} (y : ℝ) {τ : XFace (slabX n M) → ZMod 2}
    (hτ : τ ∈ kerT (xd1 (slabX n M))) (γ : Poly (xd2 (slabX n M))) (h : γ.1.card < (n : ℕ)) :
    activity (xd2 (slabX n M)) y τ γ = y ^ γ.1.card := by
  have e0 : slabX n M 0 = n := if_neg (by decide)
  have e1 : slabX n M 1 = n := if_neg (by decide)
  have e2 : slabX n M 2 = n := if_neg (by decide)
  exact activity_eq_of_small y hτ γ (by rw [e0]; exact h) (by rw [e1]; exact h) (by rw [e2]; exact h)

end YangMills.SmallExact
