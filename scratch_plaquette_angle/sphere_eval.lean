import YMGap.ClosedSeven
open YangMills YangMills.SpatialClosedSet YangMills.ClosedSeven
def linkEnds (u : Link) : List HalfBlock.Q4 := [u.1, u.1 + HalfBlock.e u.2]
#eval (List.finRange 6).map fun k =>
  let A := (coarseLoop k).map Prod.fst
  (closedSeven k).map fun L =>
    let all := A ++ L.flatMap faceLinks
    let E := all.dedup
    let V := (E.flatMap linkEnds).dedup
    (all.all (fun u => all.count u == 2), (V.length : ℤ) - E.length + 8)
