import YMGap.CoarseLoopPairs
open YangMills
#eval (List.finRange 6).map fun k => (CoarseLoopPairs.surface k).map fun f =>
  ((f.1.1, f.1.2.1, f.1.2.2.1, f.1.2.2.2), (f.2 : ℕ))
#eval (List.finRange 6).map fun c => ((SpatialClosedSet.plane c).1, (SpatialClosedSet.plane c).2)
