import YMGap.E8Matrices
open YangMills.E8Names YangMills.E8Matrices
/-- For every particle name: how many of its roots fold into `H₄` and how many into `H₄/φ`, and its generation. -/
#eval (rs.filter (fun p => isRoot p.1)).foldl (fun (acc : List (String × Nat × Nat)) p =>
    let k := toString (repr p.2.name)
    let h := if has p.1 .H4 then 1 else 0
    let f := if has p.1 .H4F then 1 else 0
    match acc.find? (·.1 == k) with
    | some _ => acc.map (fun e => if e.1 == k then (e.1, e.2.1 + h, e.2.2 + f) else e)
    | none => acc ++ [(k, h, f)]) []
