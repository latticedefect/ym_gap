import YMGap.Z2Poisson
import YM.Lattice.Faces

/-!
# `ℤ/2` cochains on their torus (2026-11-19)

## Where this comes from

Tom, 2026-11-19, "Yes, prove it": the two-component counterexample to line A's start. A `ℤ/2` gauge field on their
torus `Site n = (ZMod n)⁴` is a `ℤ/2` 1-cochain; its plaquette field is the coboundary. This file sets up the
coboundaries on their own types (links `Edge (Site n)`, faces `Face (Per n)`), with cubes indexed by the axis they
miss, and the cycles and cocycles that carry the eight degenerate vacua.

## What is here

* `d1 : Matrix (Face) (Edge) (ZMod 2)`, the plaquette coboundary, with `d1_mulVec`: the four links of a face, in the
  order of their `square` walk.
* `d2 : Matrix (Cube) (Face) (ZMod 2)`, the cube coboundary, with `d2_mulVec`: the six faces of the cube that misses
  the axis `m` (`thirdAx m q` is the axis of the cube outside the face type `q`).
* **`d2_mul_d1`**: `d2 * d1 = 0` (every link of a cube lies on two of its faces).
* `torus q t`, the coordinate 2-torus of type `q` through `t`; **`torus_mem_kerT`**: it is a 2-cycle
  (`d1ᵀ torus = 0`).
* `cotorus q`, the faces of type `q` with both `q`-coordinates `0`; **`cotorus_mem_kerM`**: it is closed
  (`d2 cotorus = 0`); **`cotorus_dot_torus`**: `cotorus q · torus q' 0 = [q = q']`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.Z2Torus

open YM YM.Lattice Finset Matrix YangMills.Z2Poisson

variable (n : Side)

/-- Cubes: a site and the axis the cube misses. -/
abbrev Cube := Site n × Axis

/-- The unit step along an axis. -/
def e (i : Axis) : Site n := Pi.single i 1

/-- `m` is one of the two axes of the face type `q`. -/
def InQ (m : Axis) (q : PlaqAxes) : Prop := m = q.val.1 ∨ m = q.val.2

instance (m : Axis) (q : PlaqAxes) : Decidable (InQ m q) := by unfold InQ; infer_instance

/-- The axis of the cube missing `m` that is not in the face type `q` (meaningful when `m ∉ q`). -/
def thirdAx (m : Axis) (q : PlaqAxes) : Axis :=
  ⟨(6 - (m.val + q.val.1.val + q.val.2.val)) % 4, Nat.mod_lt _ (by norm_num)⟩

lemma thirdAx_spec : ∀ (m : Axis) (q : PlaqAxes), ¬ InQ m q →
    thirdAx m q ≠ m ∧ ¬ InQ (thirdAx m q) q := by decide

/-- **The plaquette coboundary**: the four links of the face, in the order of their `square` walk. -/
def d1 : Matrix (Face (Per n)) (Edge (Site n)) (ZMod 2) := fun p l =>
  (if l = (p.1, p.2.val.1) then 1 else 0) + (if l = (p.1 + e n p.2.val.1, p.2.val.2) then 1 else 0)
    + (if l = (p.1 + e n p.2.val.2, p.2.val.1) then 1 else 0) + (if l = (p.1, p.2.val.2) then 1 else 0)

lemma d1_mulVec (s : Edge (Site n) → ZMod 2) (p : Face (Per n)) :
    (d1 n *ᵥ s) p = s (p.1, p.2.val.1) + s (p.1 + e n p.2.val.1, p.2.val.2)
      + s (p.1 + e n p.2.val.2, p.2.val.1) + s (p.1, p.2.val.2) := by
  simp [mulVec, dotProduct, d1, add_mul, sum_add_distrib]

/-- **The cube coboundary**: the six faces of the cube at `x` missing the axis `m`. -/
def d2 : Matrix (Cube n) (Face (Per n)) (ZMod 2) := fun c p =>
  if InQ c.2 p.2 then 0 else
    (if p.1 = c.1 then 1 else 0) + (if p.1 = c.1 + e n (thirdAx c.2 p.2) then 1 else 0)

lemma d2_mulVec (ω : Face (Per n) → ZMod 2) (c : Cube n) :
    (d2 n *ᵥ ω) c = ∑ q : PlaqAxes, if InQ c.2 q then 0 else ω (c.1, q) + ω (c.1 + e n (thirdAx c.2 q), q) := by
  simp only [mulVec, dotProduct, d2]
  rw [Fintype.sum_prod_type_right]
  refine sum_congr rfl fun q _ => ?_
  split_ifs with h
  · simp
  · simp [add_mul, sum_add_distrib]

/-- The six face types. -/
def q01 : PlaqAxes := ⟨(0, 1), by decide⟩
def q02 : PlaqAxes := ⟨(0, 2), by decide⟩
def q03 : PlaqAxes := ⟨(0, 3), by decide⟩
def q12 : PlaqAxes := ⟨(1, 2), by decide⟩
def q13 : PlaqAxes := ⟨(1, 3), by decide⟩
def q23 : PlaqAxes := ⟨(2, 3), by decide⟩

lemma univ_plaqAxes : (univ : Finset PlaqAxes) = {q01, q02, q03, q12, q13, q23} := by decide

lemma sum_plaqAxes {M : Type*} [AddCommMonoid M] (f : PlaqAxes → M) :
    ∑ q, f q = f q01 + f q02 + f q03 + f q12 + f q13 + f q23 := by
  rw [univ_plaqAxes]
  simp [sum_insert, q01, q02, q03, q12, q13, q23, add_assoc]

lemma two_eq_zero' : (2 : ZMod 2) = 0 := rfl

/-- **Exact is closed**: `d2 (d1 s) = 0`. -/
theorem d2_d1 (s : Edge (Site n) → ZMod 2) : d2 n *ᵥ (d1 n *ᵥ s) = 0 := by
  funext c
  obtain ⟨x, m⟩ := c
  rw [d2_mulVec, sum_plaqAxes]
  simp only [d1_mulVec, Pi.zero_apply]
  fin_cases m <;>
    simp [InQ, thirdAx, q01, q02, q03, q12, q13, q23] <;>
    ring_nf <;>
    simp [two_eq_zero', add_comm, add_left_comm, add_assoc, add_right_comm]

/-- `Mᵀη = 0` exactly when `η` is orthogonal to the range of `M`. -/
lemma kerT_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] (M : Matrix κ ι (ZMod 2))
    (η : κ → ZMod 2) : Mᵀ *ᵥ η = 0 ↔ ∀ v, η ⬝ᵥ (M *ᵥ v) = 0 := by
  constructor
  · intro h v
    rw [dotProduct_mulVec, ← mulVec_transpose, h, zero_dotProduct]
  · intro h
    funext i
    have := h (Pi.single i 1)
    rw [dotProduct_mulVec, dotProduct_single, mul_one, ← mulVec_transpose] at this
    simpa using this

/-- The coordinate 2-torus of type `q` through `t`: the faces of type `q` whose coordinates off `q` are those of
`t`. -/
def torus (q : PlaqAxes) (t : Site n) : Face (Per n) → ZMod 2 := fun p =>
  if p.2 = q ∧ ∀ c, ¬ InQ c q → p.1 c = t c then 1 else 0

/-- The plane of the torus through `t`. -/
def Plane (q : PlaqAxes) (t x : Site n) : Prop := ∀ c, ¬ InQ c q → x c = t c

instance (q : PlaqAxes) (t x : Site n) : Decidable (Plane n q t x) := by unfold Plane; infer_instance

lemma dot_torus (q : PlaqAxes) (t : Site n) (w : Face (Per n) → ZMod 2) :
    torus n q t ⬝ᵥ w = ∑ x : Site n, if Plane n q t x then w (x, q) else 0 := by
  simp only [dotProduct, torus]
  rw [Fintype.sum_prod_type_right, sum_eq_single q]
  · refine sum_congr rfl fun x _ => ?_
    simp only [true_and, Plane]
    split_ifs <;> simp
  · intro r _ hr
    refine sum_eq_zero fun x _ => ?_
    simp [hr]
  · simp

lemma e_apply_ne {i c : Axis} (h : c ≠ i) : e n i c = 0 := by simp [e, Pi.single_apply, h]

lemma e_apply_self (i : Axis) : e n i i = 1 := by simp [e]

/-- A plane is invariant under the steps along `q`. -/
lemma plane_add {q : PlaqAxes} {i : Axis} (hi : InQ i q) (t x : Site n) :
    Plane n q t (x + e n i) ↔ Plane n q t x := by
  unfold Plane
  refine forall_congr' fun c => imp_congr_right fun hc => ?_
  have hci : c ≠ i := by rintro rfl; exact hc hi
  simp [e_apply_ne n hci]

/-- Summing over a plane is invariant under a step along `q`. -/
lemma sum_plane_shift {q : PlaqAxes} {i : Axis} (hi : InQ i q) (t : Site n) (f : Site n → ZMod 2) :
    (∑ x : Site n, if Plane n q t x then f (x + e n i) else 0)
      = ∑ x : Site n, if Plane n q t x then f x else 0 := by
  refine Fintype.sum_equiv (Equiv.addRight (e n i)) _ _ fun x => ?_
  simp only [Equiv.coe_addRight, plane_add n hi]

lemma inQ_fst (q : PlaqAxes) : InQ q.val.1 q := Or.inl rfl
lemma inQ_snd (q : PlaqAxes) : InQ q.val.2 q := Or.inr rfl

/-- **The coordinate 2-tori are cycles**: `d1ᵀ torus = 0`. -/
theorem torus_mem_kerT (q : PlaqAxes) (t : Site n) : (d1 n)ᵀ *ᵥ torus n q t = 0 := by
  rw [kerT_iff]
  intro s
  rw [dot_torus]
  simp only [d1_mulVec]
  have h1 := sum_plane_shift n (inQ_snd q) t (fun x => s (x, q.val.1))
  have h2 := sum_plane_shift n (inQ_fst q) t (fun x => s (x, q.val.2))
  have e : ∀ x : Site n, (if Plane n q t x then s (x, q.val.1) + s (x + e n q.val.1, q.val.2)
      + s (x + e n q.val.2, q.val.1) + s (x, q.val.2) else 0)
      = ((if Plane n q t x then s (x, q.val.1) else 0) + (if Plane n q t x then s (x + e n q.val.2, q.val.1) else 0))
        + ((if Plane n q t x then s (x, q.val.2) else 0) + (if Plane n q t x then s (x + e n q.val.1, q.val.2) else 0)) := by
    intro x; split_ifs <;> ring
  rw [sum_congr rfl fun x _ => e x, sum_add_distrib, sum_add_distrib, sum_add_distrib, h1, h2]
  rw [← two_mul, ← two_mul, two_eq_zero', zero_mul, zero_mul, add_zero]

/-- The co-torus of type `q`: the faces of type `q` whose two `q`-coordinates vanish. -/
def cotorus (q : PlaqAxes) : Face (Per n) → ZMod 2 := fun p =>
  if p.2 = q ∧ ∀ c, InQ c q → p.1 c = 0 then 1 else 0

/-- **The co-tori are closed**: `d2 cotorus = 0`. -/
theorem cotorus_mem_kerM (q : PlaqAxes) : d2 n *ᵥ cotorus n q = 0 := by
  funext c
  obtain ⟨x, m⟩ := c
  rw [d2_mulVec, Pi.zero_apply]
  refine sum_eq_zero fun r _ => ?_
  split_ifs with hm
  · rfl
  · simp only [cotorus]
    by_cases hr : r = q
    · subst hr
      have h3 := (thirdAx_spec m r hm).2
      have hsame : (∀ c, InQ c r → (x + e n (thirdAx m r)) c = 0) ↔ ∀ c, InQ c r → x c = 0 := by
        refine forall_congr' fun c => imp_congr_right fun hc => ?_
        have : c ≠ thirdAx m r := by rintro rfl; exact h3 hc
        simp [e_apply_ne n this]
      simp only [true_and, hsame]
      split_ifs <;> decide
    · simp [hr]

/-- **The pairing of co-tori and tori**: `cotorus q · torus q' 0 = [q = q']`. -/
theorem cotorus_dot_torus (q q' : PlaqAxes) :
    cotorus n q ⬝ᵥ torus n q' 0 = if q = q' then 1 else 0 := by
  rw [dotProduct_comm, dot_torus]
  split_ifs with h
  · subst h
    rw [sum_eq_single 0]
    · simp [Plane, cotorus]
    · intro x _ hx
      simp only [cotorus, true_and]
      split_ifs with h1 h2
      · exfalso; apply hx; funext c
        by_cases hc : InQ c q
        · exact h2 c hc
        · simpa using h1 c hc
      · rfl
      · rfl
    · simp
  · refine sum_eq_zero fun x _ => ?_
    simp [cotorus, Ne.symm h]

lemma comp_facts : ∀ (q : PlaqAxes) (c d : Axis), ¬ InQ c q → ¬ InQ d q → c ≠ d →
    thirdAx d q = c ∧ ∀ r : PlaqAxes, ¬ InQ d r → r ≠ q → InQ (thirdAx d r) q := by decide

lemma plane_sub_step (q : PlaqAxes) (t y : Site n) (c : Axis) :
    Plane n q t (y - e n c) ↔ Plane n q (t + e n c) y := by
  unfold Plane
  refine forall_congr' fun c' => imp_congr_right fun _ => ?_
  simp only [Pi.sub_apply, Pi.add_apply]
  constructor <;> intro h <;> [rw [← h]; rw [h]] <;> ring

/-- **One step of flux invariance**: on a closed field the flux through the torus of type `q` does not change when
the torus moves one step off `q`. -/
theorem flux_step {ω : Face (Per n) → ZMod 2} (hω : d2 n *ᵥ ω = 0) (q : PlaqAxes) {c d : Axis}
    (hc : ¬ InQ c q) (hd : ¬ InQ d q) (hcd : c ≠ d) (t : Site n) :
    torus n q (t + e n c) ⬝ᵥ ω = torus n q t ⬝ᵥ ω := by
  obtain ⟨h3, hr⟩ := comp_facts q c d hc hd hcd
  have h0 : ∑ x : Site n, (if Plane n q t x then (d2 n *ᵥ ω) (x, d) else 0) = 0 := by
    refine sum_eq_zero fun x _ => ?_
    rw [hω]; simp
  simp only [d2_mulVec] at h0
  have hsplit : ∀ x : Site n, (if Plane n q t x then ∑ r : PlaqAxes,
      (if InQ d r then 0 else ω (x, r) + ω (x + e n (thirdAx d r), r)) else 0)
      = ∑ r : PlaqAxes, (if Plane n q t x then
        (if InQ d r then 0 else ω (x, r) + ω (x + e n (thirdAx d r), r)) else 0) := by
    intro x; split_ifs <;> simp
  rw [sum_congr rfl fun x _ => hsplit x, sum_comm] at h0
  rw [sum_eq_single q] at h0
  · simp only [if_neg hd, h3] at h0
    have hA : ∀ x : Site n, (if Plane n q t x then ω (x, q) + ω (x + e n c, q) else 0)
        = (if Plane n q t x then ω (x, q) else 0) + (if Plane n q t x then ω (x + e n c, q) else 0) := by
      intro x; split_ifs <;> simp
    rw [sum_congr rfl fun x _ => hA x, sum_add_distrib] at h0
    have hB : (∑ x : Site n, if Plane n q t x then ω (x + e n c, q) else 0)
        = ∑ y : Site n, if Plane n q (t + e n c) y then ω (y, q) else 0 := by
      refine Fintype.sum_equiv (Equiv.addRight (e n c)) _ _ fun x => ?_
      simp only [Equiv.coe_addRight]
      have hP : Plane n q (t + e n c) (x + e n c) ↔ Plane n q t x := by
        rw [← plane_sub_step, add_sub_cancel_right]
      simp only [hP]
    rw [hB, ← dot_torus, ← dot_torus] at h0
    have : torus n q (t + e n c) ⬝ᵥ ω = -(torus n q t ⬝ᵥ ω) := by
      rw [eq_neg_iff_add_eq_zero, add_comm]; exact h0
    rw [this, ZMod.neg_eq_self_mod_two]
  · intro r _ hrq
    by_cases hdr : InQ d r
    · simp [hdr]
    · simp only [if_neg hdr]
      have hj := hr r hdr hrq
      have hA : ∀ x : Site n, (if Plane n q t x then ω (x, r) + ω (x + e n (thirdAx d r), r) else 0)
          = (if Plane n q t x then ω (x, r) else 0) + (if Plane n q t x then ω (x + e n (thirdAx d r), r) else 0) := by
        intro x; split_ifs <;> simp
      rw [sum_congr rfl fun x _ => hA x, sum_add_distrib,
        sum_plane_shift n hj t (fun x => ω (x, r)), ← two_mul, two_eq_zero', zero_mul]
  · simp

/-- The two axes off a face type. -/
def compA (q : PlaqAxes) : Axis := if ¬ InQ 0 q then 0 else if ¬ InQ 1 q then 1 else 2
def compB (q : PlaqAxes) : Axis := thirdAx (compA q) q

lemma comp_spec : ∀ q : PlaqAxes, ¬ InQ (compA q) q ∧ ¬ InQ (compB q) q ∧ compA q ≠ compB q ∧
    ∀ c, ¬ InQ c q → c = compA q ∨ c = compB q := by decide

lemma flux_nsmul {ω : Face (Per n) → ZMod 2} (hω : d2 n *ᵥ ω = 0) (q : PlaqAxes) {c d : Axis}
    (hc : ¬ InQ c q) (hd : ¬ InQ d q) (hcd : c ≠ d) (t : Site n) (k : ℕ) :
    torus n q (t + k • e n c) ⬝ᵥ ω = torus n q t ⬝ᵥ ω := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, ← add_assoc, flux_step n hω q hc hd hcd, ih]

lemma torus_congr (q : PlaqAxes) {t t' : Site n} (h : ∀ c, ¬ InQ c q → t c = t' c) :
    torus n q t = torus n q t' := by
  funext p
  simp only [torus]
  congr 1
  refine propext (and_congr_right fun _ => forall_congr' fun c => imp_congr_right fun hc => ?_)
  rw [h c hc]

lemma nsmul_e_apply (k : ℕ) (c j : Axis) : (k • e n c) j = if j = c then (k : ZMod n) else 0 := by
  simp only [Pi.smul_apply, e, Pi.single_apply]
  split_ifs <;> simp [nsmul_eq_mul]

/-- **Flux invariance**: on a closed field the flux through the torus of type `q` is the same through every
translate. -/
theorem flux_invariant {ω : Face (Per n) → ZMod 2} (hω : d2 n *ᵥ ω = 0) (q : PlaqAxes) (t : Site n) :
    torus n q t ⬝ᵥ ω = torus n q 0 ⬝ᵥ ω := by
  obtain ⟨hA, hB, hAB, hall⟩ := comp_spec q
  set t' : Site n := (0 + (t (compA q)).val • e n (compA q)) + (t (compB q)).val • e n (compB q) with ht'
  have hcong : torus n q t = torus n q t' := by
    refine torus_congr n q fun c hc => ?_
    rcases hall c hc with rfl | rfl
    · simp only [ht', Pi.add_apply, Pi.zero_apply, nsmul_e_apply, ↓reduceIte, if_neg hAB, zero_add, add_zero,
        ZMod.natCast_zmod_val]
    · simp only [ht', Pi.add_apply, Pi.zero_apply, nsmul_e_apply, ↓reduceIte, if_neg (Ne.symm hAB), zero_add, add_zero,
        ZMod.natCast_zmod_val]
  rw [hcong, ht', flux_nsmul n hω q hB hA (Ne.symm hAB), flux_nsmul n hω q hA hB hAB]

end YangMills.Z2Torus
