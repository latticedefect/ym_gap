import YMGap.ClosedSeven
open YangMills YangMills.SpatialClosedSet
#eval (List.finRange 6).map fun k => (coarseLoop k).map fun r => (r.1.1, (r.1.2 : ℕ), r.2)
#eval (List.finRange 6).map fun k => (ClosedSeven.closedSeven k).map fun L => L.map fun f => (f.1, (f.2 : ℕ))
