import YMGap.E8Matrices
open YangMills.E8Names YangMills.E8Matrices

def isQuark (n : PName) : Bool := n == .u || n == .d || n == .s || n == .c || n == .t || n == .b
def addv (a b : List ℤ) : List ℤ := List.zipWith (· + ·) a b
def short (s : String) : String := (s.splitOn ".").getLast!

-- every colour-neutral quark–antiquark pair of roots: where their sum lands
#eval
  let roots := rs.filter (fun p => isRoot p.1)
  let qs := roots.filter (fun p => isQuark p.2.name && !p.2.bar)
  let qbs := roots.filter (fun p => isQuark p.2.name && p.2.bar)
  let res := qs.flatMap (fun a => qbs.filterMap (fun b =>
    if a.2.col == b.2.col then
      let s := addv a.1.v b.1.v
      let kind := if s.all (· == 0) then "vacuum" else
        match roots.find? (fun r => r.1.v == s) with
        | some r => "root " ++ short (toString (repr r.2.name)) ++ (if r.2.bar then "bar" else "")
        | none => "norm " ++ toString (sq s)
      some (short (toString (repr a.2.name)) ++ " " ++ short (toString (repr b.2.name)) ++ "bar", kind)
    else none))
  res.foldl (fun (acc : List ((String × String) × Nat)) x =>
    match acc.find? (·.1 == x) with
    | some _ => acc.map (fun e => if e.1 == x then (e.1, e.2 + 1) else e)
    | none => acc ++ [(x, 1)]) []
