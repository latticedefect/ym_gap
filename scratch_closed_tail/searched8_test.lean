import YMGap.ClosedSeven
open YangMills YangMills.SpatialClosedSet YangMills.ClosedSeven
/-- Every list the depth-eight search returns holds one of the closed sets of seven. -/
def Searched8 (k : Fin 6) : Prop :=
  ∀ Q ∈ allClosed ((coarseLoop k).map Prod.fst) (capOf k) 8 [], ∃ L ∈ closedSeven k, ∀ f ∈ L, f ∈ Q
instance (k : Fin 6) : Decidable (Searched8 k) := by unfold Searched8; infer_instance
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma searched8_2 : Searched8 2 := by decide +kernel
