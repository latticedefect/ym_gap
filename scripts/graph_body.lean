/-
scripts/graph_body.lean — the reading of the kernel environment behind `dag/`.

`scripts/graph.py` writes `import YMGap.<Module>` for every module of `YMGap/` followed by this text to
`.lake/ymgap_graph/G.lean` and runs it with `lake env lean`. Nothing here is a proof and nothing is added to the
project's modules. Outputs (paths from the environment variables `YMGAP_OUT_THEOREMS`, `YMGAP_OUT_STATEMENTS`):

One JSON line per **statement**: a definition or structure of `YMGap/` whose value is a proposition (`… → Prop`),
and the public `YangMills.JointExistence`.
  name, module, arity (0 = a closed statement such as `YangMills.MixedWordDecay`), doc, value

One JSON line per **theorem** of `YMGap/` (Lean's own equation lemmas, constructor lemmas `inj`, `injEq`,
`sizeOf_spec` and the `ext`, `ext_iff` of `@[ext]` are not counted):
  name, module,
  deps        the theorems of `YMGap/` its type or proof reaches first (walking through definitions and helper
              constants of `YMGap/`, stopping at each theorem),
  sorry       its own value uses `sorryAx`,
  reaches_sorry  it reaches `sorryAx` through `YMGap/`,
  hyps, concl the explicit hypotheses and the conclusion, printed,
  hyp_heads   the statements that are the head of a hypothesis,
  hyp_stmts   the statements that occur anywhere in a hypothesis,
  concl_head  the statement that is the head of the conclusion, if any,
  iff, iff_left, iff_right   the conclusion is `A ↔ B`, with the statement heading each side, if any,
  concl_stmts the statements that occur anywhere in the conclusion,
  axioms      what `#print axioms` prints, computed only when the conclusion's head is a terminal statement.
-/
open Lean Meta

def usedConstsG (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++ (match ci with
    | .thmInfo t => t.value.getUsedConstants | .defnInfo d => d.value.getUsedConstants
    | .opaqueInfo d => d.value.getUsedConstants | _ => #[])

def jstrG (s : String) : String := (Json.str s).compress

def truncG (n : Nat) (s : String) : String := if s.length ≤ n then s else (s.take n).toString ++ " …"

/-- An equation lemma Lean generates for a definition (`f.eq_1`, `f.eq_def`), not a theorem of a file. -/
def isEqnNameG (n : Name) : Bool := match n with
  | .str _ s => s == "eq_def" || s == "eq_unfold" || (s.startsWith "eq_" && (s.drop 3).all Char.isDigit && s.length > 3)
  | _ => false

/-- A lemma Lean generates for a structure or an inductive type, not a theorem of a file: the constructor lemmas
`C.inj`, `C.injEq`, `C.sizeOf_spec`, and the `T.ext`, `T.ext_iff` of `@[ext]`. -/
def isAutoG (env : Environment) (n : Name) : Bool := match n with
  | .str p s =>
    ((s == "inj" || s == "injEq" || s == "sizeOf_spec") &&
      (match env.find? p with | some (.ctorInfo _) => true | _ => false)) ||
    ((s == "ext" || s == "ext_iff") &&
      (match env.find? p with | some (.inductInfo _) => true | _ => false))
  | _ => false

partial def reachesSorryG (env : Environment) (isOurs : Name → Bool) (n : Name) :
    StateM (NameMap Bool) Bool := do
  if let some b := (← get).find? n then return b
  modify (·.insert n false)
  let some ci := env.find? n | return false
  let mut r := false
  for x in usedConstsG ci do
    if x == ``sorryAx then r := true
    else if isOurs x then
      if (← reachesSorryG env isOurs x) then r := true
  modify (·.insert n r)
  return r

set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  let outT := (← IO.getEnv "YMGAP_OUT_THEOREMS").getD "graph.jsonl"
  let outS := (← IO.getEnv "YMGAP_OUT_STATEMENTS").getD "statements.jsonl"
  let mods := env.header.moduleNames
  let modOf (n : Name) : Option Name := (env.getModuleIdxFor? n).bind (fun i => mods[i.toNat]?)
  let isOurs (n : Name) : Bool := match modOf n with
    | some m => (`YMGap).isPrefixOf m | none => false
  let terminals : List Name := [`YangMills.JointExistenceWithGap, `YangMills.JointExistence]
  -- our constants, by kind
  let (thms0, cands0) := env.constants.fold (init := ((#[] : Array Name), (#[] : Array Name)))
    fun (acc : Array Name × Array Name) n ci =>
      if n.isInternal || isEqnNameG n || isAutoG env n || !isOurs n then acc else
      match ci with
      | .thmInfo _ => (acc.1.push n, acc.2)
      | .defnInfo _ => (acc.1, acc.2.push n)
      | .inductInfo _ => (acc.1, acc.2.push n)
      | _ => acc
  let thms := thms0.qsort (fun a b => a.toString < b.toString)
  let cands := (cands0.push `YangMills.JointExistence).qsort (fun a b => a.toString < b.toString)
  -- statements: proposition-valued definitions and structures
  let mut preds : NameSet := {}
  let mut sOut : Array String := #[]
  for n in cands do
    let some ci := env.find? n | continue
    let r ← try
        forallTelescope ci.type fun xs b => pure (if b.isProp then some xs.size else none)
      catch _ => pure none
    let some ar := r | continue
    preds := preds.insert n
    let doc := ((← findDocString? env n).getD "")
    let val ← match ci with
      | .defnInfo d => (try pure (toString (← ppExpr d.value)) catch _ => pure "")
      | _ => pure "(structure)"
    let m := (modOf n).getD .anonymous
    sOut := sOut.push ("{" ++ s!"\"name\":{jstrG n.toString},\"module\":{jstrG m.toString},\"arity\":{ar}," ++
      s!"\"doc\":{jstrG (truncG 1200 doc)},\"value\":{jstrG (truncG 900 val)}" ++ "}")
  IO.FS.writeFile outS ("\n".intercalate sOut.toList ++ "\n")
  -- theorems
  let isNode (n : Name) : Bool := isOurs n && !n.isInternal && !isEqnNameG n && !isAutoG env n &&
    (match env.find? n with | some (.thmInfo _) => true | _ => false)
  let arr (xs : List Name) := "[" ++ ",".intercalate (xs.map (jstrG ·.toString)) ++ "]"
  let sortN (ns : NameSet) : List Name :=
    (ns.toList.map toString |>.toArray.qsort (· < ·)).toList.map String.toName
  let optN (o : Option Name) : String := match o with | some n => jstrG n.toString | none => "null"
  let headStmt (e : Expr) : Option Name := match e.getAppFn.constName? with
    | some h => if preds.contains h then some h else none
    | none => none
  let mut memo : NameMap Bool := {}
  let mut tOut : Array String := #[]
  for s in thms do
    let some ci := env.find? s | continue
    -- the theorems of ours reached first
    let mut seen : NameSet := ({} : NameSet).insert s
    let mut todo : Array Name := usedConstsG ci
    let mut deps : NameSet := {}
    while todo.size > 0 do
      let x := todo.back!
      todo := todo.pop
      if seen.contains x then continue
      seen := seen.insert x
      if isNode x then deps := deps.insert x; continue
      unless isOurs x do continue
      if let some cx := env.find? x then todo := todo ++ usedConstsG cx
    let direct := (usedConstsG ci).contains ``sorryAx
    let (rs, memo') := (reachesSorryG env isOurs s).run memo
    memo := memo'
    let (hyps, hh, hin, ch, isIff, il, ir, cin, concl) ← forallTelescope ci.type fun xs c => do
      let mut hs : Array String := #[]
      let mut hh : NameSet := {}
      let mut hin : NameSet := {}
      for x in xs do
        let d ← x.fvarId!.getDecl
        let t := d.type
        if let some h := headStmt t then hh := hh.insert h
        for u in t.getUsedConstants do
          if preds.contains u then hin := hin.insert u
        if d.binderInfo.isExplicit then
          let nm := if d.userName.hasMacroScopes then "_" else d.userName.toString
          let pp ← try pure (toString (← ppExpr t)) catch _ => pure "?"
          hs := hs.push (truncG 500 s!"({nm} : {pp})")
      let isIff := c.isAppOfArity ``Iff 2
      let ch : Option Name := if isIff then none else headStmt c
      let il : Option Name := if isIff then headStmt (c.getArg! 0) else none
      let ir : Option Name := if isIff then headStmt (c.getArg! 1) else none
      let mut cin : NameSet := {}
      for u in c.getUsedConstants do
        if preds.contains u then cin := cin.insert u
      let pc ← try pure (toString (← ppExpr c)) catch _ => pure "?"
      return (hs, hh, hin, ch, isIff, il, ir, cin, truncG 700 pc)
    let isDoor := match ch with | some h => terminals.contains h | none => false
    let axJ ← if isDoor then do
        let axs ← collectAxioms s
        let l := (axs.map toString |>.qsort (· < ·)).toList
        pure ("[" ++ ",".intercalate (l.map jstrG) ++ "]")
      else pure "null"
    let m := (modOf s).getD .anonymous
    let hypsJ := "[" ++ ",".intercalate (hyps.map jstrG).toList ++ "]"
    tOut := tOut.push ("{" ++ s!"\"name\":{jstrG s.toString},\"module\":{jstrG m.toString}," ++
      s!"\"deps\":{arr (sortN deps)},\"sorry\":{direct},\"reaches_sorry\":{rs}," ++
      s!"\"hyps\":{hypsJ},\"concl\":{jstrG concl}," ++
      s!"\"hyp_heads\":{arr (sortN hh)},\"hyp_stmts\":{arr (sortN hin)},\"concl_head\":{optN ch}," ++
      s!"\"iff\":{isIff},\"iff_left\":{optN il},\"iff_right\":{optN ir},\"concl_stmts\":{arr (sortN cin)}," ++
      s!"\"axioms\":{axJ}" ++ "}")
  IO.FS.writeFile outT ("\n".intercalate tOut.toList ++ "\n")
  logInfo s!"ym_gap graph: {thms.size} theorems, {sOut.size} statements"
