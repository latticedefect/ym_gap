import YMGap.ClosedSeven
open YangMills YangMills.SpatialClosedSet YangMills.ClosedSeven

/-- Whether a list holds one of the given lists. -/
def holdsOne (S : List (List Face)) (Q : List Face) : Bool := S.any fun L => L.all fun f => inFaces f Q

/-- The search of `allClosed`, checking each list it would return instead of returning it. -/
def holdsAll (A : List Link) (cap : ℕ) (S : List (List Face)) : ℕ → List Face → Bool
  | 0, P => if deficient A P = none then holdsOne S P else true
  | n + 1, P =>
    if cap * (n + 1) < (uncov A P).length then true else
    match deficient A P with
    | none => holdsOne S P
    | some u => (around u).all fun f => if inFaces f P then true else holdsAll A cap S n (f :: P)

theorem holdsAll_eq (A : List Link) (cap : ℕ) (S : List (List Face)) :
    ∀ (n : ℕ) (P : List Face), holdsAll A cap S n P = (allClosed A cap n P).all (holdsOne S) := by
  intro n
  induction n with
  | zero =>
    intro P
    simp only [holdsAll, allClosed]
    split_ifs <;> simp
  | succ n ih =>
    intro P
    simp only [holdsAll, allClosed]
    split_ifs
    · simp
    · cases deficient A P with
      | none => simp
      | some u =>
        simp only [List.all_flatMap]
        refine List.all_congr fun f => ?_
        split_ifs <;> simp [ih]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma holds8_2 : holdsAll ((coarseLoop 2).map Prod.fst) (capOf 2) (closedSeven 2) 8 [] = true := by decide +kernel
