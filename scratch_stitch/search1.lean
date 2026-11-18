import YMGap
open Lean Meta Elab Command

/-- Every constant whose type mentions all of `targets` (a Loogle-style search over the loaded environment). -/
def findMentioning (targets : List Name) (thmOnly : Bool) (showTypes : Nat := 40) : CommandElabM Unit := do
  let env ← getEnv
  for t in targets do
    unless env.contains t do
      logInfo m!"UNKNOWN {t}"
      return
  let hits := env.constants.fold (init := (#[] : Array Name)) fun acc n ci =>
    if n.isInternal then acc
    else if thmOnly && !(match ci with | .thmInfo _ => true | _ => false) then acc
    else
      let used := ci.type.getUsedConstantsAsSet
      if targets.all used.contains then acc.push n else acc
  logInfo m!"### {targets} ({if thmOnly then "theorems" else "all"}): {hits.size} hits"
  if hits.size ≤ showTypes then
    for n in hits do
      let ci := (env.find? n).get!
      let fmt ← liftTermElabM <| ppExpr ci.type
      logInfo m!"{n} : {fmt}"
  else
    logInfo m!"{hits}"

/-- Every declaration under one of `prefixes` whose lower-cased name contains one of `subs`. -/
def findName (subs : List String) (prefixes : List Name) : CommandElabM Unit := do
  let env ← getEnv
  let hits := env.constants.fold (init := (#[] : Array Name)) fun acc n _ =>
    if n.isInternal then acc
    else
      let s := n.toString.toLower
      if prefixes.any (fun p => p.isPrefixOf n) && subs.any (fun sub => (s.splitOn sub).length > 1)
      then acc.push n else acc
  logInfo m!"### names {subs} under {prefixes}: {hits.size} hits"
  logInfo m!"{hits.qsort (fun a b => a.toString < b.toString)}"

run_cmd findName ["vortex", "twist", "flux", "sector", "deficit", "tension", "confin", "winding", "polyakov",
  "centre", "center", "electric", "magnetic", "hooft", "area"] [`YangMills]
run_cmd findName ["vortex", "twist", "polyakov", "centre", "center", "confin", "tension", "electric", "hooft",
  "sector", "winding", "wilsonloop", "areal"] [`YM]
run_cmd findMentioning [`YangMills.TomboulisYaffe.vortexDeficit] false
run_cmd findMentioning [`YangMills.VortexDecay.phiAt] false
run_cmd findMentioning [`YangMills.FluxSplit.deficit] false
run_cmd findMentioning [`YangMills.FluxSectors.twistZ, `LE.le] true
run_cmd findMentioning [`YangMills.twistedPartition, `LE.le] true
run_cmd findMentioning [`YangMills.FluxSectors.twTrace] true
run_cmd findMentioning [`YangMills.FluxSplit.noFlux] true
