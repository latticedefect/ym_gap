import YMGap.ClosedSeven

/-!
# Every closed set of at most eight plaquettes on the coarse loop holds a Fano surface (2026-11-18)

## Where this comes from

Tom, 2026-11-18: "count only the tail sets holding a closed set".

`YMGap/ClosedSeven.lean` finds every closed set of seven on the coarse loop of `1 + i + j`: nineteen Fano surfaces.
The tail of the order-seven expansion (`YMGap/SevenOpt.lean`) is a sum over linked sets of eight or more plaquettes, of
which only those holding a closed set have a term. This file shows that a closed set of eight plaquettes or fewer
always holds one of the nineteen: the search of `allClosed`, run to depth eight, returns nothing else. So a linked set
holding a closed set either holds a Fano surface or has at least nine plaquettes.

The search to depth nine does return other closed sets, of nine plaquettes (`scratch_closed_tail/engine_mirror.py`:
79 in the six planes besides the nineteen), so eight is where this stops.

## What is here

* `allClosed_nil`: the first step of the search, from no plaquette, branches over the six plaquettes on the first link
  of the loop.
* `Branch k f` and the thirty-six `branch_k_i` (the kernel's, one per first plaquette, so that each check stays near
  16 GB): every list the search returns below the first plaquette `f`, to depth seven more, holds one of
  `ClosedSeven.closedSeven k`.
* `Searched8 k`, `searched8_0` … `searched8_5`, `searched8`; **`closed_holds_seven`**: every set of at most eight
  plaquettes closed on the coarse loop holds one of the nineteen Fano surfaces.

## What is not here

* Depth nine and beyond (the search there finds closed sets of nine that hold no Fano surface).
-/

set_option autoImplicit false

namespace YangMills.ClosedEight

open YangMills.SpatialClosedSet YangMills.ClosedSeven

/-- The first step of the search from no plaquette: it branches over the plaquettes on the first link of the loop. -/
lemma allClosed_nil {A : List Link} {u : Link} (hA : A.head? = some u) (cap n : ℕ)
    (hcap : ¬ cap * (n + 1) < A.length) :
    allClosed A cap (n + 1) [] = (around u).flatMap fun f => allClosed A cap n [f] := by
  have hu : uncov A [] = A := by
    unfold uncov
    simp
  have hd : deficient A [] = some u := by
    unfold deficient freeLinks
    rw [hu]
    simpa using hA
  simp only [allClosed]
  rw [if_neg (by rw [hu]; exact hcap), hd]
  simp [inFaces]

/-- **Below the first plaquette `f`**: every list the search returns holds one of the closed sets of seven. -/
def Branch (k : Fin 6) (f : Face) : Prop :=
  ∀ Q ∈ allClosed ((coarseLoop k).map Prod.fst) (capOf k) 7 [f], ∃ L ∈ closedSeven k, ∀ g ∈ L, g ∈ Q

instance (k : Fin 6) (f : Face) : Decidable (Branch k f) := by unfold Branch; infer_instance

/-- What the kernel checks in the plane `k`: every list the search returns to depth eight holds a closed set of
seven. -/
def Searched8 (k : Fin 6) : Prop :=
  ∀ Q ∈ allClosed ((coarseLoop k).map Prod.fst) (capOf k) 8 [], ∃ L ∈ closedSeven k, ∀ g ∈ L, g ∈ Q

lemma searched8_of (k : Fin 6) {u : Link} (hA : ((coarseLoop k).map Prod.fst).head? = some u)
    (hcap : ¬ capOf k * 8 < ((coarseLoop k).map Prod.fst).length) (hb : ∀ f ∈ around u, Branch k f) :
    Searched8 k := by
  intro Q hQ
  rw [allClosed_nil hA (capOf k) 7 hcap] at hQ
  obtain ⟨f, hf, hQf⟩ := List.mem_flatMap.mp hQ
  exact hb f hf Q hQf

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma branch_0_0 : Branch 0 ((0, 0, 0, 0), 0) := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma branch_0_1 : Branch 0 ((0, -1, 0, 0), 0) := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma branch_0_2 : Branch 0 ((0, 0, 0, 0), 1) := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma branch_0_3 : Branch 0 ((0, 0, -1, 0), 1) := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma branch_0_4 : Branch 0 ((0, 0, 0, 0), 2) := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma branch_0_5 : Branch 0 ((0, 0, 0, -1), 2) := by decide +kernel

set_option maxRecDepth 100000 in
lemma searched8_0 : Searched8 0 := by
  refine searched8_of 0 (u := ((0, 0, 0, 0), 0)) (by decide) (by decide) ?_
  intro f hf
  have e : around (((0, 0, 0, 0), 0) : Link) = [((0, 0, 0, 0), 0), ((0, -1, 0, 0), 0), ((0, 0, 0, 0), 1), ((0, 0, -1, 0), 1), ((0, 0, 0, 0), 2), ((0, 0, 0, -1), 2)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch_0_0
  · exact branch_0_1
  · exact branch_0_2
  · exact branch_0_3
  · exact branch_0_4
  · exact branch_0_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma branch_1_0 : Branch 1 ((0, 0, 0, 0), 0) := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma branch_1_1 : Branch 1 ((0, -1, 0, 0), 0) := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma branch_1_2 : Branch 1 ((0, 0, 0, 0), 1) := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma branch_1_3 : Branch 1 ((0, 0, -1, 0), 1) := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma branch_1_4 : Branch 1 ((0, 0, 0, 0), 2) := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma branch_1_5 : Branch 1 ((0, 0, 0, -1), 2) := by decide +kernel

set_option maxRecDepth 100000 in
lemma searched8_1 : Searched8 1 := by
  refine searched8_of 1 (u := ((0, 0, 0, 0), 0)) (by decide) (by decide) ?_
  intro f hf
  have e : around (((0, 0, 0, 0), 0) : Link) = [((0, 0, 0, 0), 0), ((0, -1, 0, 0), 0), ((0, 0, 0, 0), 1), ((0, 0, -1, 0), 1), ((0, 0, 0, 0), 2), ((0, 0, 0, -1), 2)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch_1_0
  · exact branch_1_1
  · exact branch_1_2
  · exact branch_1_3
  · exact branch_1_4
  · exact branch_1_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma branch_2_0 : Branch 2 ((0, 0, 0, 0), 0) := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma branch_2_1 : Branch 2 ((0, -1, 0, 0), 0) := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma branch_2_2 : Branch 2 ((0, 0, 0, 0), 1) := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma branch_2_3 : Branch 2 ((0, 0, -1, 0), 1) := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma branch_2_4 : Branch 2 ((0, 0, 0, 0), 2) := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma branch_2_5 : Branch 2 ((0, 0, 0, -1), 2) := by decide +kernel

set_option maxRecDepth 100000 in
lemma searched8_2 : Searched8 2 := by
  refine searched8_of 2 (u := ((0, 0, 0, 0), 0)) (by decide) (by decide) ?_
  intro f hf
  have e : around (((0, 0, 0, 0), 0) : Link) = [((0, 0, 0, 0), 0), ((0, -1, 0, 0), 0), ((0, 0, 0, 0), 1), ((0, 0, -1, 0), 1), ((0, 0, 0, 0), 2), ((0, 0, 0, -1), 2)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch_2_0
  · exact branch_2_1
  · exact branch_2_2
  · exact branch_2_3
  · exact branch_2_4
  · exact branch_2_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma branch_3_0 : Branch 3 ((-1, 0, 0, 0), 0) := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma branch_3_1 : Branch 3 ((-2, 0, 0, 0), 0) := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma branch_3_2 : Branch 3 ((-1, 0, 0, 0), 3) := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma branch_3_3 : Branch 3 ((-1, 0, -1, 0), 3) := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma branch_3_4 : Branch 3 ((-1, 0, 0, 0), 4) := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma branch_3_5 : Branch 3 ((-1, 0, 0, -1), 4) := by decide +kernel

set_option maxRecDepth 100000 in
lemma searched8_3 : Searched8 3 := by
  refine searched8_of 3 (u := ((-1, 0, 0, 0), 1)) (by decide) (by decide) ?_
  intro f hf
  have e : around (((-1, 0, 0, 0), 1) : Link) = [((-1, 0, 0, 0), 0), ((-2, 0, 0, 0), 0), ((-1, 0, 0, 0), 3), ((-1, 0, -1, 0), 3), ((-1, 0, 0, 0), 4), ((-1, 0, 0, -1), 4)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch_3_0
  · exact branch_3_1
  · exact branch_3_2
  · exact branch_3_3
  · exact branch_3_4
  · exact branch_3_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma branch_4_0 : Branch 4 ((-1, 0, 0, 0), 0) := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma branch_4_1 : Branch 4 ((-1, -1, 0, 0), 0) := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma branch_4_2 : Branch 4 ((-1, 0, 0, 0), 1) := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma branch_4_3 : Branch 4 ((-1, 0, -1, 0), 1) := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma branch_4_4 : Branch 4 ((-1, 0, 0, 0), 2) := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma branch_4_5 : Branch 4 ((-1, 0, 0, -1), 2) := by decide +kernel

set_option maxRecDepth 100000 in
lemma searched8_4 : Searched8 4 := by
  refine searched8_of 4 (u := ((-1, 0, 0, 0), 0)) (by decide) (by decide) ?_
  intro f hf
  have e : around (((-1, 0, 0, 0), 0) : Link) = [((-1, 0, 0, 0), 0), ((-1, -1, 0, 0), 0), ((-1, 0, 0, 0), 1), ((-1, 0, -1, 0), 1), ((-1, 0, 0, 0), 2), ((-1, 0, 0, -1), 2)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch_4_0
  · exact branch_4_1
  · exact branch_4_2
  · exact branch_4_3
  · exact branch_4_4
  · exact branch_4_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma branch_5_0 : Branch 5 ((-1, 0, 0, 0), 0) := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma branch_5_1 : Branch 5 ((-1, -1, 0, 0), 0) := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma branch_5_2 : Branch 5 ((-1, 0, 0, 0), 1) := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma branch_5_3 : Branch 5 ((-1, 0, -1, 0), 1) := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma branch_5_4 : Branch 5 ((-1, 0, 0, 0), 2) := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma branch_5_5 : Branch 5 ((-1, 0, 0, -1), 2) := by decide +kernel

set_option maxRecDepth 100000 in
lemma searched8_5 : Searched8 5 := by
  refine searched8_of 5 (u := ((-1, 0, 0, 0), 0)) (by decide) (by decide) ?_
  intro f hf
  have e : around (((-1, 0, 0, 0), 0) : Link) = [((-1, 0, 0, 0), 0), ((-1, -1, 0, 0), 0), ((-1, 0, 0, 0), 1), ((-1, 0, -1, 0), 1), ((-1, 0, 0, 0), 2), ((-1, 0, 0, -1), 2)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch_5_0
  · exact branch_5_1
  · exact branch_5_2
  · exact branch_5_3
  · exact branch_5_4
  · exact branch_5_5

theorem searched8 : ∀ k : Fin 6, Searched8 k := by
  intro k
  fin_cases k
  · exact searched8_0
  · exact searched8_1
  · exact searched8_2
  · exact searched8_3
  · exact searched8_4
  · exact searched8_5

/-- **Every set of at most eight plaquettes closed on the coarse loop holds one of the nineteen Fano surfaces.** -/
theorem closed_holds_seven (k : Fin 6) (C : Finset Face) (h : ClosedOn faceWord (coarseLoop k) C) (h8 : C.card ≤ 8) :
    ∃ L ∈ closedSeven k, L.toFinset ⊆ C := by
  have hs := searched7 k
  obtain ⟨Q, hQ, hQC⟩ := allClosed_complete (coarseLoop_nodup k) hs.1 8 [] List.nodup_nil C (by simp) h.1 h.2
    (by simpa using h8)
  obtain ⟨L, hL, hLQ⟩ := searched8 k Q hQ
  exact ⟨L, hL, fun g hg => hQC g (hLQ g (List.mem_toFinset.mp hg))⟩

end YangMills.ClosedEight
