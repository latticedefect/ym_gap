import YMGap.ClosedSeven
open YangMills YangMills.SpatialClosedSet YangMills.ClosedSeven
/-- The plaquettes on the links of the coarse loop. -/
def touchLoopL (k : Fin 6) : List Face := ((coarseLoop k).map Prod.fst).flatMap around
/-- The plaquettes not in `L` on the links of the loop and of `L`. -/
def touchRootL (k : Fin 6) (L : List Face) : List Face :=
  (((coarseLoop k).map Prod.fst ++ L.flatMap faceLinks).flatMap around).filter fun f => !inFaces f L
set_option maxRecDepth 1000000 in
lemma touchLoop_le : ∀ k : Fin 6, (touchLoopL k).toFinset.card ≤ 61 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma touchRoot_le_2 : ∀ L ∈ closedSeven 2, (touchRootL 2 L).toFinset.card ≤ 80 := by decide +kernel
