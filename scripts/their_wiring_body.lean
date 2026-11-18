/-
scripts/their_wiring_body.lean — the reading of the kernel environment behind `dag/THEIR_WIRING.md`.

Tom, 2026-11-17: "is the exisitng yangmills openai proof in the dag as well?"; "we're not looking at their other
seciotn and wiring".

`scripts/their_wiring.py` writes the imports (their `Solution` and top-level files, and every compiled module of
`YMGap/`) followed by this text to `.lake/ymgap_graph/W.lean` and runs it with `lake env lean`. Nothing here is a
proof and nothing is added to the project's modules.

Output (path from the environment variable `YMGAP_OUT_THEIRS`): one JSON line per constant of the submission
(`YM.*` and its top-level files) and of `YMGap/`:
  i   its number (the line number, from 0),
  n   its name,
  m   its module,
  s   1 = the submission, 2 = `YMGap/`,
  k   t theorem, d definition, i inductive, c constructor, r recursor, o opaque, a axiom, q quotient,
  x   Lean made it (an internal name),
  t   the numbers of the constants of either side that its type uses,
  v   the numbers of those its value uses.
Mathlib and core are not listed and not followed.
-/
open Lean Meta

def valueConstsW (ci : ConstantInfo) : Array Name := match ci with
  | .thmInfo t => t.value.getUsedConstants | .defnInfo d => d.value.getUsedConstants
  | .opaqueInfo d => d.value.getUsedConstants | _ => #[]

def kindW (ci : ConstantInfo) : String := match ci with
  | .thmInfo _ => "t" | .defnInfo _ => "d" | .inductInfo _ => "i" | .ctorInfo _ => "c" | .recInfo _ => "r"
  | .opaqueInfo _ => "o" | .axiomInfo _ => "a" | .quotInfo _ => "q"

set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  let out := (← IO.getEnv "YMGAP_OUT_THEIRS").getD "their_consts.jsonl"
  let mods := env.header.moduleNames
  let theirTop : List Name := [`ChallengeSpec, `Construction, `ContactBridge, `ContactSpec, `HierarchyBridge,
    `PublicTheory, `PublicView, `PublicWilson, `Solution, `TraceBridge, `WilsonBridge]
  let side (m : Name) : Nat :=
    if (`YMGap).isPrefixOf m then 2
    else if (`YM).isPrefixOf m || theirTop.contains m then 1 else 0
  let modOf (n : Name) : Name := ((env.getModuleIdxFor? n).bind (fun i => mods[i.toNat]?)).getD .anonymous
  let names : Array Name := env.constants.fold (init := (#[] : Array Name)) fun acc n _ =>
    if side (modOf n) == 0 then acc else acc.push n
  let mut idx : Std.HashMap Name Nat := {}
  let mut k := 0
  for n in names do
    idx := idx.insert n k
    k := k + 1
  let nums (xs : Array Name) : String :=
    "[" ++ ",".intercalate ((xs.filterMap (fun x => idx[x]?)).toList.map toString) ++ "]"
  let h ← IO.FS.Handle.mk out .write
  let mut i := 0
  for n in names do
    let some ci := env.find? n | continue
    let m := modOf n
    h.putStrLn ("{" ++ s!"\"i\":{i},\"n\":{(Json.str n.toString).compress},\"m\":{(Json.str m.toString).compress}," ++
      s!"\"s\":{side m},\"k\":\"{kindW ci}\",\"x\":{n.isInternal}," ++
      s!"\"t\":{nums ci.type.getUsedConstants},\"v\":{nums (valueConstsW ci)}" ++ "}")
    i := i + 1
  h.flush
  logInfo s!"their wiring: {names.size} constants written"
