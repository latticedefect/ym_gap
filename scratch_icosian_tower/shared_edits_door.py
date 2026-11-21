# The class door at every layer: its lines in PLAN.md and README.md (working tree, or HEAD for staging).
# Run from ym_gap/:  python3 scratch_icosian_tower/shared_edits_door.py work|stage
import subprocess, sys
planrow = ("| B4ᵗ | **every layer of the icosian Iwasawa tower (2026-11-21, `IcosianTower`; Tom: \"now build the Iwasawa towers "
           "instead of brandt\", \"yep do both\").** The class door on a half-step family at any layer's prime (norm `N(𝔭) = ℓ^f`, "
           "`f` the residue degree): `classTimeInput_of_tower`, `jointExistenceWithGap_of_classTimeTower`. Up the tower "
           "`κ ≤ 4/ℓ^f → 0` (`kappa_le_four_div`), and beyond some layer the rate is the holonomy floor "
           "(`rate_eq_floor`, `exists_layer_rate_eq_floor`): the walk on the classes stops limiting the contraction and "
           "what is left is the holonomy within a class (the place of `IcosianOperators`). | door proved; open: "
           "`ClassTimeInputTower` (a Ramanujan family at a layer and a class model on it) |")
rowold = "`towerRungAt_sq_le`, `tower_of_family_at`. Not on a route |"
rownew = ("`towerRungAt_sq_le`, `tower_of_family_at`; the class door at every layer: `rate_eq_floor`, "
          "`exists_layer_rate_eq_floor`, `jointExistenceWithGap_of_classTimeTower`. Door, open input `ClassTimeInputTower` |")
secold = "inside `2√N(𝔭)` at every prime of every layer (`towerRungAt_sq_le`, `tower_of_family_at`)."
secnew = secold + (" **The class door at every layer** (Tom: \"yep do both\"): `κ ≤ 4/q` (`kappa_le_four_div`), so beyond some layer "
          "the class route's rate is the holonomy floor (`rate_eq_floor`, `exists_layer_rate_eq_floor`); a class model on a "
          "Ramanujan family at a layer (`ClassTimeInputTower`, open) gives reading A (`classTimeInput_of_tower`) and the terminal "
          "(`jointExistenceWithGap_of_classTimeTower`).")
routeold = "**Route.** No door of its own; `tower_of_weil` takes `WeilEveryLevel` from `IcosianBaseChange.lean`."
routenew = ("**Route.** The door `jointExistenceWithGap_of_classTimeTower` reaches the terminal with `ClassTimeInputTower`, "
            "`ProjectedInputRef` and `ConditionalInput`; `tower_of_weil` takes `WeilEveryLevel` from `IcosianBaseChange.lean`.")
def edit(path, s):
    if path == 'PLAN.md':
        lines = s.split('\n')
        if not any(l.startswith('| B4ᵗ |') for l in lines):
            i = next(k for k, l in enumerate(lines) if l.startswith('| B4ᵖ |'))
            lines.insert(i + 1, planrow)
        s = '\n'.join(lines)
    elif path == 'README.md':
        if 'Door, open input `ClassTimeInputTower` |' not in s:
            assert s.count(rowold) == 1; s = s.replace(rowold, rownew)
        if '**The class door at every layer** (Tom' not in s:
            assert s.count(secold) == 1; s = s.replace(secold, secnew)
        if routenew not in s:
            assert s.count(routeold) == 1; s = s.replace(routeold, routenew)
    return s
if __name__ == '__main__':
    mode = sys.argv[1]
    for path in ['PLAN.md', 'README.md']:
        if mode == 'work':
            s = open(path).read(); t = edit(path, s); open(path, 'w').write(t); print(path, 'work', len(t) - len(s))
        else:
            head = subprocess.run(['git', 'show', 'HEAD:ym_gap/' + path], capture_output=True, text=True, check=True).stdout
            t = edit(path, head)
            h = subprocess.run(['git', 'hash-object', '-w', '--stdin'], input=t, capture_output=True, text=True, check=True).stdout.strip()
            subprocess.run(['git', 'update-index', '--cacheinfo', '100644,%s,ym_gap/%s' % (h, path)], check=True)
            print(path, 'staged', h)
