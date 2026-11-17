import Mathlib
import YMGap.SpatialClosedSet

/-!
# The 144 pairs of links of the coarse loop, and the seven that are plaquettes (2026-11-17)

Tom, 2026-11-17, on the smallest closed set being seven plaquettes (`YMGap/SpatialClosedSet.lean`): "okay that is
really important because 12^2 - 144 modes and 7 are blocked". Asked what the 144 modes are on this loop: "Pairs
of its 12 links".

The staircase loop of a coarse plaquette of the half-step by `1 + i + j` has twelve steps: three for each of its
four sides (`steps`, `steps_length`). This file counts on the `12² = 144` ordered pairs of those steps.

## The seven plaquettes are seven pairs of links

The loop is a commutator: the first side, the second side, the first backwards, the second backwards. A step of
the first side and a step of the second side along different axes span a plaquette (`pairFace`); carried over
the two sides, these plaquettes fill the loop.

* **`parallel_card`**: of the nine pairs (step of the first side, step of the second side), exactly two are along
  a common axis and span nothing, in each of the six planes.
* **`blocked_card`**: so seven pairs span a plaquette (`blocked`). **`not_blocked_card`**: the other `144 − 7 = 137`
  pairs of steps do not.
* **`surface_spec`**, **`closedOn_surface`**, **`surface_card`**, **`surface_smallest`**: the seven plaquettes of
  those pairs are different and form a set closed on the coarse loop (`SpatialClosedSet.ClosedOn`), so one of
  the smallest closed sets. **`mem_surface_iff`**, **`pairFace_injOn`**: the plaquettes of the surface and the
  seven pairs correspond one to one.

So the seven plaquettes that the coarse loop needs are seven of the 144 pairs of its links: each is the pair of a
link of one side and a link of the next.

## All the pairs measure the same seven

* `vec`, `wedge`: the vector of a step and the six components of `u ∧ v`.
* **`pairs_area`**: summed over the pairs `i < j` of the twelve steps, `s_i ∧ s_j = 2 (a ∧ b)`, where `a` and `b`
  are the two sides (the area of a closed polygon from the pairs of its steps).
* **`area_seven`**: the six components of `a ∧ b`, the areas of the six coordinate projections of the loop, have
  absolute values that add to seven. **`area_all_planes`**: none of the six is zero. **`surface_all_planes`**: the
  surface has a plaquette in each of the six coordinate planes; a three-dimensional sublattice has three.

## What is not here

* **The reading.** That these seven pairs are the blocked modes of the thesis (`Framework.Constants.cavity_backbone`,
  `N_{B_6} − b = 144 − 7 = 137`; Chapter 8, "the modes that cannot close in 3D") is Tom's reading. What is proved
  is the count on this loop: twelve steps, 144 pairs, seven of them plaquettes of a smallest closed set, 137 not.
  The thesis's `Z_A = 12` is the kissing number of the FCC lattice and its `144` a count of non-backtracking walks
  on the level-167 graph; no statement here identifies those with the twelve steps of this loop.
* **A choice.** The pairs are taken between the first and the second side. The same plaquettes are also spanned
  by steps of the other two sides; the count of seven does not depend on the choice, the set of pairs does.
* **Every closed set of seven.** `surface` is one smallest closed set; that every smallest closed set uses all six
  coordinate planes is the script's (`scratch_closed_set/pairs.py`), not Lean's. That a spanning surface needs a
  plaquette in every plane with a nonzero projection is not formalised.
* Nothing on the measure, the order of the coarse plaquette, the gap or `WordLossContraction`: those are in
  `SpatialClosedSet.lean` and unchanged.
-/

namespace YangMills.CoarseLoopPairs

open YangMills.HalfBlock YangMills.WordHalfStep YangMills.SpatialClosedSet

/-! ### The twelve steps and their pairs -/

/-- The twelve steps of the staircase loop of the coarse plaquette of `1 + i + j` at the origin, in the plane
`k`: the first side (three steps), the second side, the first backwards, the second backwards. -/
def steps (k : Fin 6) : List (Link × Bool) :=
  fineWord (quatWord α₃) (WordHalfStep.plaquette 0 (plane k).1 (plane k).2)

set_option maxRecDepth 100000 in
/-- Twelve steps, in each of the six planes. -/
theorem steps_length : ∀ k : Fin 6, (steps k).length = 12 := by
  decide +kernel

/-- The step at the position `i`. -/
def step (k : Fin 6) (i : Fin 12) : Link × Bool := (steps k).getD i.val ((0, 0), false)

/-- The ordered pairs of the twelve steps: `144`. -/
theorem card_pairs : Fintype.card (Fin 12 × Fin 12) = 144 := by
  simp

/-- The plane of two directions, if they are different. -/
def planeOf : Fin 4 → Fin 4 → Option (Fin 6)
  | 0, 1 => some 0 | 1, 0 => some 0
  | 0, 2 => some 1 | 2, 0 => some 1
  | 0, 3 => some 2 | 3, 0 => some 2
  | 1, 2 => some 3 | 2, 1 => some 3
  | 1, 3 => some 4 | 3, 1 => some 4
  | 2, 3 => some 5 | 3, 2 => some 5
  | _, _ => none

/-- The end of the first side: `(1 + i + j) e_μ`. -/
def sideEnd (k : Fin 6) : Q4 := mul α₃ (e (plane k).1)

/-- **The plaquette of a pair of steps.** For a step of the first side (positions `0, 1, 2`) and a step of the
second side (positions `3, 4, 5`) along different axes: the plaquette they span, where the first carried along
the second side meets the second carried back along the first. The other pairs have none. -/
def pairFace (k : Fin 6) (p : Fin 12 × Fin 12) : Option Face :=
  if p.1.val < 3 ∧ 3 ≤ p.2.val ∧ p.2.val < 6 then
    (planeOf (step k p.1).1.2 (step k p.2).1.2).map fun c =>
      ((step k p.1).1.1 + (step k p.2).1.1 - sideEnd k, c)
  else none

/-- **The pairs of steps that are plaquettes.** -/
def blocked (k : Fin 6) : Finset (Fin 12 × Fin 12) :=
  Finset.univ.filter fun p => (pairFace k p).isSome

set_option maxRecDepth 100000 in
/-- **Of the nine pairs (step of the first side, step of the second side), two are along a common axis**, in
each of the six planes. -/
theorem parallel_card : ∀ k : Fin 6,
    (Finset.univ.filter fun p : Fin 12 × Fin 12 =>
      p.1.val < 3 ∧ 3 ≤ p.2.val ∧ p.2.val < 6 ∧ (step k p.1).1.2 = (step k p.2).1.2).card = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **Seven of the 144 pairs of steps are plaquettes**, in each of the six planes. -/
theorem blocked_card : ∀ k : Fin 6, (blocked k).card = 7 := by
  decide +kernel

/-- **The other 137 pairs are not.** -/
theorem not_blocked_card (k : Fin 6) : ((blocked k)ᶜ).card = 137 := by
  rw [Finset.card_compl, blocked_card k, card_pairs]

/-! ### The seven pairs are a smallest closed set -/

/-- All the ordered pairs, as a list. -/
def pairs : List (Fin 12 × Fin 12) :=
  (List.finRange 12).flatMap fun i => (List.finRange 12).map fun j => (i, j)

lemma mem_pairs (p : Fin 12 × Fin 12) : p ∈ pairs := by
  obtain ⟨i, j⟩ := p
  simp [pairs]

/-- **The surface**: the plaquettes of the pairs of steps. -/
def surface (k : Fin 6) : List Face := pairs.filterMap (pairFace k)

set_option maxRecDepth 100000 in
/-- The plaquettes of the surface are seven, all different, and closed on the coarse loop. -/
theorem surface_spec : ∀ k : Fin 6,
    (surface k).Nodup ∧ (surface k).length = 7
      ∧ isClosed ((coarseLoop k).map Prod.fst) (surface k) = true := by
  decide +kernel

/-- **The plaquettes of the seven pairs form a set closed on the coarse loop.** -/
theorem closedOn_surface (k : Fin 6) : ClosedOn faceWord (coarseLoop k) (surface k).toFinset :=
  closedOn_of_isClosed (surface_spec k).2.2

theorem surface_card (k : Fin 6) : (surface k).toFinset.card = 7 := by
  rw [List.toFinset_card_of_nodup (surface_spec k).1, (surface_spec k).2.1]

/-- **It is a smallest closed set.** -/
theorem surface_smallest (k : Fin 6) (C : Finset Face) (h : ClosedOn faceWord (coarseLoop k) C) :
    (surface k).toFinset.card ≤ C.card := by
  rw [surface_card]
  exact seven_le_card k C h

/-- A plaquette is in the surface exactly when it is the plaquette of one of the seven pairs. -/
theorem mem_surface_iff (k : Fin 6) (f : Face) :
    f ∈ surface k ↔ ∃ p ∈ blocked k, pairFace k p = some f := by
  unfold surface
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨p, _, hp⟩
    refine ⟨p, ?_, hp⟩
    simp [blocked, hp]
  · rintro ⟨p, _, hp⟩
    exact ⟨p, mem_pairs p, hp⟩

set_option maxRecDepth 100000 in
/-- Different pairs give different plaquettes. -/
theorem pairFace_injOn : ∀ k : Fin 6, ∀ p ∈ blocked k, ∀ q ∈ blocked k,
    pairFace k p = pairFace k q → p = q := by
  decide +kernel

/-! ### All the pairs measure the same seven -/

/-- The vector of a step: a unit vector, or minus one. -/
def vec (r : Link × Bool) : Q4 := if r.2 then e r.1.2 else -e r.1.2

/-- The coordinates of a point of `ℤ⁴`. -/
def coord (x : Q4) : Fin 4 → ℤ
  | 0 => x.1 | 1 => x.2.1 | 2 => x.2.2.1 | 3 => x.2.2.2

/-- The component of `u ∧ v` in the coordinate plane `c`. -/
def wedge (u v : Q4) (c : Fin 6) : ℤ :=
  coord u (plane c).1 * coord v (plane c).2 - coord u (plane c).2 * coord v (plane c).1

/-- The two sides of the coarse plaquette in the plane `k`. -/
def sideA (k : Fin 6) : Q4 := mul α₃ (e (plane k).1)

/-- The second side. -/
def sideB (k : Fin 6) : Q4 := mul α₃ (e (plane k).2)

set_option maxRecDepth 1000000 in
/-- **The pairs of steps measure the area of the loop**: summed over the pairs `i < j` of the twelve steps,
`s_i ∧ s_j` is twice `a ∧ b`, in each of the six coordinate planes. -/
theorem pairs_area : ∀ k c : Fin 6,
    (∑ p ∈ Finset.univ.filter (fun p : Fin 12 × Fin 12 => p.1 < p.2),
        wedge (vec (step k p.1)) (vec (step k p.2)) c)
      = 2 * wedge (sideA k) (sideB k) c := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **The six projected areas of the loop add to seven.** -/
theorem area_seven : ∀ k : Fin 6, ∑ c : Fin 6, (wedge (sideA k) (sideB k) c).natAbs = 7 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- None of the six projections of the loop has area zero. -/
theorem area_all_planes : ∀ k c : Fin 6, wedge (sideA k) (sideB k) c ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **The surface has a plaquette in each of the six coordinate planes.** -/
theorem surface_all_planes : ∀ k c : Fin 6, ∃ f ∈ surface k, f.2 = c := by
  decide +kernel

end YangMills.CoarseLoopPairs
