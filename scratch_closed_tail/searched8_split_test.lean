import YMGap.ClosedSeven
open YangMills YangMills.SpatialClosedSet YangMills.ClosedSeven
/-- Every list the search returns below the first face `f` holds one of the closed sets of seven. -/
def Branch8 (k : Fin 6) (f : Face) : Prop :=
  ∀ Q ∈ allClosed ((coarseLoop k).map Prod.fst) (capOf k) 7 [f], ∃ L ∈ closedSeven k, ∀ g ∈ L, g ∈ Q
instance (k : Fin 6) (f : Face) : Decidable (Branch8 k f) := by unfold Branch8; infer_instance
#eval around ((coarseLoop 2).head!.1)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma branch8_2_0 : Branch8 2 (around ((coarseLoop 2).head!.1))[0]! := by decide +kernel
