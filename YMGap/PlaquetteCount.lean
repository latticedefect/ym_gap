import YMGap.ClusterBound

/-!
# Counting plaquettes on the submission's lattice (2026-11-14; sharpened 2026-11-15)

The cluster estimate needs two numbers that do not depend on the size of the lattice: how many plaquettes contain a
given link, and how many plaquettes share a link with a given plaquette. In four dimensions they are 6 and 21:
a link lies in two plaquettes for each of the three other axes, and a plaquette shares a link with itself and with
five others through each of its four links. These are the values proved here (as upper bounds; on a very small
torus some of the plaquettes coincide).

An earlier version proved 80 and 320 by a cruder count.

## What is here

* `card_through_le`: at most 6 plaquettes contain a given link.
* `card_meeting_le`: at most 21 plaquettes share a link with a given plaquette.
* `card_touch_univ_le`: at most `6 · |X|` plaquettes have a link in `X`.
-/

set_option autoImplicit false

namespace YangMills

open scoped BigOperators

variable {l : ℕ+}

/-- The pair of directions spanned by two distinct axes, in increasing order. -/
def dirOf (k a : Axis) : Directions :=
  if h : k < a then ⟨(k, a), h⟩ else if h' : a < k then ⟨(a, k), h'⟩ else ⟨(0, 1), by decide⟩

lemma dirOf_of_lt {k a : Axis} (h : k < a) : dirOf k a = ⟨(k, a), h⟩ := by
  simp [dirOf, h]

lemma dirOf_of_gt {k a : Axis} (h : a < k) : dirOf k a = ⟨(a, k), h⟩ := by
  have h' : ¬ k < a := not_lt.mpr h.le
  simp [dirOf, h, h']

/-- The plaquette through the link `e` in the plane of `e`'s axis and the axis `a`, based at `e`'s site (`true`) or
one step back along `a` (`false`). -/
def throughCand (e : Site l × Axis) (ab : Axis × Bool) : Site l × Directions :=
  (if ab.2 then e.1 else e.1 - Pi.single ab.1 1, dirOf e.2 ab.1)

/-- A plaquette containing the link `e` is one of the six candidates. -/
lemma mem_throughCand {e : Site l × Axis} {q : Site l × Directions} (h : e ∈ plaqLinks q) :
    q ∈ ((Finset.univ.erase e.2) ×ˢ (Finset.univ : Finset Bool)).image (throughCand e) := by
  obtain ⟨x, ⟨⟨i, j⟩, hij⟩⟩ := q
  have hij' : i < j := hij
  unfold plaqLinks at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rw [Finset.mem_image]
  rcases h with h | h | h | h
  · -- e = (x, i)
    refine ⟨(j, true), ?_, ?_⟩
    · rw [Finset.mem_product]
      exact ⟨Finset.mem_erase.mpr ⟨by rw [h]; exact hij'.ne', Finset.mem_univ _⟩, Finset.mem_univ _⟩
    · rw [h]
      simp only [throughCand, if_true]
      rw [dirOf_of_lt hij']
  · -- e = (x + e_i, j)
    refine ⟨(i, false), ?_, ?_⟩
    · rw [Finset.mem_product]
      exact ⟨Finset.mem_erase.mpr ⟨by rw [h]; exact hij'.ne, Finset.mem_univ _⟩, Finset.mem_univ _⟩
    · rw [h]
      simp only [throughCand, Bool.false_eq_true, if_false, add_sub_cancel_right]
      rw [dirOf_of_gt hij']
  · -- e = (x + e_j, i)
    refine ⟨(j, false), ?_, ?_⟩
    · rw [Finset.mem_product]
      exact ⟨Finset.mem_erase.mpr ⟨by rw [h]; exact hij'.ne', Finset.mem_univ _⟩, Finset.mem_univ _⟩
    · rw [h]
      simp only [throughCand, Bool.false_eq_true, if_false, add_sub_cancel_right]
      rw [dirOf_of_lt hij']
  · -- e = (x, j)
    refine ⟨(i, true), ?_, ?_⟩
    · rw [Finset.mem_product]
      exact ⟨Finset.mem_erase.mpr ⟨by rw [h]; exact hij'.ne, Finset.mem_univ _⟩, Finset.mem_univ _⟩
    · rw [h]
      simp only [throughCand, if_true]
      rw [dirOf_of_gt hij']

/-- **At most 6 plaquettes contain a given link.** -/
lemma card_through_le (e : Site l × Axis) :
    (Finset.univ.filter fun q : Site l × Directions => e ∈ plaqLinks q).card ≤ 6 := by
  have hsub : (Finset.univ.filter fun q : Site l × Directions => e ∈ plaqLinks q)
      ⊆ ((Finset.univ.erase e.2) ×ˢ (Finset.univ : Finset Bool)).image (throughCand e) := by
    intro q hq
    exact mem_throughCand (Finset.mem_filter.mp hq).2
  calc (Finset.univ.filter fun q : Site l × Directions => e ∈ plaqLinks q).card
      ≤ (((Finset.univ.erase e.2) ×ˢ (Finset.univ : Finset Bool)).image (throughCand e)).card :=
        Finset.card_le_card hsub
    _ ≤ ((Finset.univ.erase e.2) ×ˢ (Finset.univ : Finset Bool)).card := Finset.card_image_le
    _ = 6 := by
        rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Finset.card_univ]
        simp

lemma card_plaqLinks_le (p : Site l × Directions) : (plaqLinks p).card ≤ 4 := Finset.card_le_four

/-- **At most 21 plaquettes share a link with a given plaquette**: itself, and at most five others through each of
its four links. -/
lemma card_meeting_le (p : Site l × Directions) :
    (Finset.univ.filter fun q : Site l × Directions => ∃ e ∈ plaqLinks q, e ∈ plaqLinks p).card
      ≤ 21 := by
  classical
  have hsub : (Finset.univ.filter fun q : Site l × Directions => ∃ e ∈ plaqLinks q, e ∈ plaqLinks p)
      ⊆ insert p ((plaqLinks p).biUnion fun e =>
          (Finset.univ.filter fun q : Site l × Directions => e ∈ plaqLinks q).erase p) := by
    intro q hq
    obtain ⟨-, e, he, hep⟩ := Finset.mem_filter.mp hq
    by_cases hqp : q = p
    · rw [hqp]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨e, hep, Finset.mem_erase.mpr ⟨hqp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩⟩)
  have hfive : ∀ e ∈ plaqLinks p,
      ((Finset.univ.filter fun q : Site l × Directions => e ∈ plaqLinks q).erase p).card ≤ 5 := by
    intro e he
    have hp : p ∈ Finset.univ.filter fun q : Site l × Directions => e ∈ plaqLinks q :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
    rw [Finset.card_erase_of_mem hp]
    have := card_through_le e
    omega
  calc (Finset.univ.filter fun q : Site l × Directions => ∃ e ∈ plaqLinks q, e ∈ plaqLinks p).card
      ≤ (insert p ((plaqLinks p).biUnion fun e =>
          (Finset.univ.filter fun q : Site l × Directions => e ∈ plaqLinks q).erase p)).card :=
        Finset.card_le_card hsub
    _ ≤ ((plaqLinks p).biUnion fun e =>
          (Finset.univ.filter fun q : Site l × Directions => e ∈ plaqLinks q).erase p).card + 1 :=
        Finset.card_insert_le _ _
    _ ≤ (∑ e ∈ plaqLinks p,
          ((Finset.univ.filter fun q : Site l × Directions => e ∈ plaqLinks q).erase p).card) + 1 :=
        Nat.add_le_add_right Finset.card_biUnion_le 1
    _ ≤ (∑ _e ∈ plaqLinks p, 5) + 1 := Nat.add_le_add_right (Finset.sum_le_sum hfive) 1
    _ = (plaqLinks p).card * 5 + 1 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 4 * 5 + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ (card_plaqLinks_le p)) 1

/-- **At most `6 · |X|` plaquettes have a link in `X`.** -/
lemma card_touch_univ_le (X : Finset (Site l × Axis)) :
    (touch Finset.univ X).card ≤ 6 * X.card := by
  have hsub : touch Finset.univ X
      ⊆ X.biUnion fun e => Finset.univ.filter fun q : Site l × Directions => e ∈ plaqLinks q := by
    intro q hq
    obtain ⟨-, e, he, heX⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_biUnion.mpr ⟨e, heX, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
  calc (touch Finset.univ X).card
      ≤ (X.biUnion fun e =>
          Finset.univ.filter fun q : Site l × Directions => e ∈ plaqLinks q).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ e ∈ X, (Finset.univ.filter fun q : Site l × Directions => e ∈ plaqLinks q).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ X, 6 := Finset.sum_le_sum fun e _ => card_through_le e
    _ = 6 * X.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

end YangMills
