import YMGap.SphereRun
import YMGap.ClosedSeven
open YangMills YangMills.SphereRun YangMills.SpatialClosedSet
variable {κ : Type} [DecidableEq κ]
def hasLink (e : κ) (w : Word κ) : Bool := w.any fun p => p.1 == e
def autoStep (S : List (Word κ)) (e : κ) : Option (List (Step κ) × List (Word κ)) :=
  let R := S.filter fun w => !hasLink e w
  match S.filter (hasLink e) with
  | [w1, w2] =>
    let i1 := w1.findIdx (fun p => p.1 == e)
    let i2 := w2.findIdx (fun p => p.1 == e)
    match w1[i1]?, w2[i2]? with
    | some (_, true), some (_, false) =>
      let st := Step.fuse R (w1.take i1) (w1.drop (i1+1)) (w2.take i2) (w2.drop (i2+1)) e
      some ([st], st.tgt)
    | some (_, false), some (_, true) =>
      let st := Step.fuse R (w2.take i2) (w2.drop (i2+1)) (w1.take i1) (w1.drop (i1+1)) e
      some ([st], st.tgt)
    | _, _ => none
  | [w] =>
    let i := w.findIdx (fun p => p.1 == e)
    match w[i]? with
    | some (_, true) =>
      let rest := w.drop (i+1)
      let j := rest.findIdx (fun p => p.1 == e)
      let st := Step.split R (w.take i) (rest.take j) (rest.drop (j+1)) e
      some ([st], st.tgt)
    | some (_, false) =>
      let rest := w.drop (i+1)
      let j := rest.findIdx (fun p => p.1 == e)
      let k := i + 1 + j
      let r := Step.rot R (w.take k) (w.drop k)
      let w' := w.drop k ++ w.take k
      let rest' := w'.drop 1
      let j' := rest'.findIdx (fun p => p.1 == e)
      let st := Step.split R [] (rest'.take j') (rest'.drop (j'+1)) e
      some ([r, st], st.tgt)
    | none => none
  | _ => none
def autoRun : List (Word κ) → List κ → Option (List (Step κ) × List (Word κ))
  | S, [] => some ([], S)
  | S, e :: es => match autoStep S e with
    | none => none
    | some (sts, S') => match autoRun S' es with
      | none => none
      | some (sts', T) => some (sts ++ sts', T)
def allLinksOf (S : List (Word κ)) : List κ := (S.flatMap fun w => w.map Prod.fst).dedup
def revW (w : Word κ) : Word κ := w.reverse.map fun p => (p.1, !p.2)
def orientW (σ : List Bool) (S : List (Word κ)) : List (Word κ) := List.zipWith (fun b w => if b then w else revW w) σ S
def consistent (S : List (Word κ)) : Bool :=
  (allLinksOf S).all fun e =>
    let os := ((S.flatMap id).filter fun p => p.1 == e).map Prod.snd
    os.length == 2 && os.contains true && os.contains false
def bits (n m : ℕ) : List Bool := (List.range m).map fun i => n.testBit i
def orientOf (S : List (Word κ)) : List Bool :=
  ((List.range (2 ^ S.length)).map fun n => bits n S.length).find? (fun σ => consistent (orientW σ S)) |>.getD []
def sys (k : Fin 6) (L : List Face) : List (Word Link) := L.map faceWord ++ [coarseLoop k]
#eval (List.finRange 6).map fun k => (ClosedSeven.closedSeven k).map fun L =>
  let S := sys k L
  let σ := orientOf S
  let Sσ := orientW σ S
  match autoRun Sσ (allLinksOf Sσ) with
  | none => (σ.length, 0, 0, false)
  | some (sts, T) => (σ.length, links sts, T.length, T.all (·.isEmpty) && decide (Chain Sσ sts T))
