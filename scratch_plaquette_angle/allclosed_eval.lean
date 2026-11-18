import YMGap.CoarseFano
open YangMills YangMills.SpatialClosedSet
def allClosed (A : List Link) (cap : ℕ) : ℕ → List Face → List (List Face)
  | 0, P => if deficient A P = none then [P] else []
  | n + 1, P =>
    if cap * (n + 1) < (uncov A P).length then [] else
    match deficient A P with
    | none => [P]
    | some u => (around u).flatMap fun f => if inFaces f P then [] else allClosed A cap n (f :: P)
def planeCount (L : List Face) (c : Fin 6) : ℕ := (L.filter fun f => f.2 = c).length
#eval (List.finRange 6).map fun k =>
  let A := (coarseLoop k).map Prod.fst
  let R := allClosed A (capOf k) 7 []
  (capOK A (capOf k), R.length, R.all (fun L => isClosed A L), R.all (fun L => L.length = 7 && L.Nodup),
   R.all fun L => (List.finRange 6).all fun c => planeCount L c == if c = CoarseFano.dbl k then 2 else 1)
