import YMGap.VolumeComparison
import YMGap.PlaquetteCount

/-!
# A box in the torus, and its depth function (2026-11-14)

To compare lattices of different sizes, a box `[0, R)⁴` is singled out in each of them (`R` at most the side). The
depth of a site is its distance to the complement of the box; it is zero outside the box and on its boundary, and
changes by at most one along a link, including across the wrap of the torus. The potential `depth − 1` then changes
by at most one across a plaquette and vanishes on every plaquette whose base site has depth zero.

## What is here

* `cval x k`: a coordinate of a site as a number; how a unit step changes it.
* `tent R v = min v (R − 1 − v)`, `depth R x = min over the four coordinates`, `le_depth_iff`.
* `depth_step`, `depth_pair`: the depth changes by at most one between the base sites of the links of a plaquette.
* `boxPot R e = depth R e.1 − 1`, `boxPot_plaq`.
* `interior R`: the plaquettes whose base site has depth at least one; `boxPot_eq_zero_of_not_interior`.
* `interior_cval`: the coordinates of the base site of an interior plaquette lie in `[1, R − 2]`.
-/

set_option autoImplicit false

namespace YangMills

variable {l : ℕ+} {R : ℕ}

/-! ## Coordinates -/

/-- A coordinate of a site, as a natural number below the side of the lattice. -/
def cval (x : Site l) (k : Axis) : ℕ := (x k).val

lemma cval_lt (x : Site l) (k : Axis) : cval x k < l.val := ZMod.val_lt _

lemma cval_add_single_of_ne (x : Site l) {j k : Axis} (h : j ≠ k) :
    cval (x + Pi.single j 1) k = cval x k := by
  unfold cval
  simp [Pi.single_eq_of_ne (Ne.symm h)]

lemma cval_add_single_self (x : Site l) (k : Axis) (h : cval x k + 1 < l.val) :
    cval (x + Pi.single k 1) k = cval x k + 1 := by
  unfold cval at h ⊢
  have hcoord : (x + (Pi.single k 1 : Site l)) k = x k + 1 := by simp
  have hone : (1 : ZMod l.val).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hcoord, ZMod.val_add, hone, Nat.mod_eq_of_lt h]

lemma cval_add_single_wrap (x : Site l) (k : Axis) (h : cval x k + 1 = l.val) :
    cval (x + Pi.single k 1) k = 0 := by
  unfold cval at h ⊢
  have hcoord : (x + (Pi.single k 1 : Site l)) k = x k + 1 := by simp
  rw [hcoord, ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod, h, Nat.mod_self]

/-! ## Depth -/

/-- The distance of a coordinate value to the complement of `[0, R)`: zero at `0`, at `R − 1` and beyond. -/
def tent (R v : ℕ) : ℕ := min v (R - 1 - v)

/-- The depth of a site in the box `[0, R)⁴`. -/
def depth (R : ℕ) (x : Site l) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty fun k : Axis => tent R (cval x k)

lemma le_depth_iff {m : ℕ} {x : Site l} : m ≤ depth R x ↔ ∀ k : Axis, m ≤ tent R (cval x k) := by
  simp [depth, Finset.le_inf'_iff]

lemma depth_le_tent (x : Site l) (k : Axis) : depth R x ≤ tent R (cval x k) :=
  le_depth_iff.mp le_rfl k

/-- A unit step changes the tent of every coordinate by at most one. -/
lemma tent_step (hR : R ≤ l.val) (x : Site l) (j k : Axis) :
    tent R (cval (x + Pi.single j 1) k) ≤ tent R (cval x k) + 1 ∧
      tent R (cval x k) ≤ tent R (cval (x + Pi.single j 1) k) + 1 := by
  by_cases hjk : j = k
  · subst hjk
    have hlt := cval_lt x j
    by_cases h : cval x j + 1 < l.val
    · rw [cval_add_single_self x j h]
      unfold tent
      omega
    · have h' : cval x j + 1 = l.val := by omega
      rw [cval_add_single_wrap x j h']
      unfold tent
      omega
  · rw [cval_add_single_of_ne x hjk]
    omega

/-- Two different unit steps from the same site give sites whose tents differ by at most one. -/
lemma tent_pair (hR : R ≤ l.val) (x : Site l) {i j : Axis} (hij : i ≠ j) (k : Axis) :
    tent R (cval (x + Pi.single i 1) k) ≤ tent R (cval (x + Pi.single j 1) k) + 1 := by
  by_cases hik : i = k
  · have hjk : j ≠ k := fun h => hij (hik.trans h.symm)
    rw [cval_add_single_of_ne x hjk]
    exact (tent_step hR x i k).1
  · rw [cval_add_single_of_ne x hik]
    exact (tent_step hR x j k).2

lemma depth_le_add_one {y y' : Site l}
    (h : ∀ k : Axis, tent R (cval y k) ≤ tent R (cval y' k) + 1) : depth R y ≤ depth R y' + 1 := by
  have h1 : depth R y - 1 ≤ depth R y' := le_depth_iff.mpr fun k => by
    have := depth_le_tent (R := R) y k
    have := h k
    omega
  omega

lemma depth_step (hR : R ≤ l.val) (x : Site l) (j : Axis) :
    depth R (x + Pi.single j 1) ≤ depth R x + 1 ∧ depth R x ≤ depth R (x + Pi.single j 1) + 1 :=
  ⟨depth_le_add_one fun k => (tent_step hR x j k).1, depth_le_add_one fun k => (tent_step hR x j k).2⟩

lemma depth_pair (hR : R ≤ l.val) (x : Site l) {i j : Axis} (hij : i ≠ j) :
    depth R (x + Pi.single i 1) ≤ depth R (x + Pi.single j 1) + 1 :=
  depth_le_add_one fun k => tent_pair hR x hij k

/-! ## The potential -/

/-- The potential of a link: the depth of its base site, less one. -/
def boxPot (R : ℕ) (e : Site l × Axis) : ℕ := depth R e.1 - 1

/-- **The potential changes by at most one across a plaquette.** -/
lemma boxPot_plaq (hR : R ≤ l.val) (p : Site l × Directions) :
    ∀ e ∈ plaqLinks p, ∀ e' ∈ plaqLinks p, boxPot R e ≤ boxPot R e' + 1 := by
  have hij : p.2.val.1 ≠ p.2.val.2 := ne_of_lt p.2.2
  have a1 := depth_step hR p.1 p.2.val.1
  have a2 := depth_step hR p.1 p.2.val.2
  have a3 := depth_pair hR p.1 hij
  have a4 := depth_pair hR p.1 hij.symm
  intro e he e' he'
  simp only [plaqLinks, Finset.mem_insert, Finset.mem_singleton] at he he'
  rcases he with rfl | rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl | rfl <;>
    simp only [boxPot] <;> omega

/-- The plaquettes whose base site has depth at least one. -/
def interior (R : ℕ) : Finset (Site l × Directions) :=
  Finset.univ.filter fun q : Site l × Directions => 1 ≤ depth R q.1

lemma mem_interior {q : Site l × Directions} : q ∈ interior R ↔ 1 ≤ depth R q.1 := by
  simp [interior]

/-- **The potential vanishes on every plaquette outside the interior.** -/
lemma boxPot_eq_zero_of_not_interior (hR : R ≤ l.val) {p : Site l × Directions}
    (hp : p ∉ interior R) : ∀ e ∈ plaqLinks p, boxPot R e = 0 := by
  have h0 : depth R p.1 = 0 := by
    rw [mem_interior] at hp
    omega
  have a1 := depth_step hR p.1 p.2.val.1
  have a2 := depth_step hR p.1 p.2.val.2
  intro e he
  simp only [plaqLinks, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp only [boxPot] <;> omega

/-- The base site of an interior plaquette has every coordinate in `[1, R − 2]`. -/
lemma interior_cval {q : Site l × Directions} (hq : q ∈ interior R) (k : Axis) :
    1 ≤ cval q.1 k ∧ cval q.1 k + 2 ≤ R := by
  have h := (depth_le_tent (R := R) q.1 k)
  rw [mem_interior] at hq
  unfold tent at h
  omega

/-- A site with every coordinate in `[m, R − 1 − m]` has depth at least `m`. -/
lemma le_depth_of_cval {m : ℕ} {x : Site l} (h : ∀ k : Axis, m ≤ cval x k ∧ cval x k + m + 1 ≤ R) :
    m ≤ depth R x :=
  le_depth_iff.mpr fun k => by
    have := h k
    unfold tent
    omega

end YangMills
