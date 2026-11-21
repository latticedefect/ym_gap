# This module's lines in the shared files, applied to the working tree (keeping other sessions' lines) or to HEAD's
# version for staging. Run from ym_gap/:  python3 scratch_icosian_tower/shared_edits.py work|stage
import subprocess, sys
D = 'scratch_icosian_tower/'
row = ("| `YMGap/IcosianTower.lean` | on `IcosianBaseChange.lean`: **the Iwasawa tower of the icosians, the cyclotomic "
       "`ℤ₅`-tower over `ℚ(√5)`, every layer**. Theorem (definite over every layer; 2 a primitive root mod `5^{n+1}`, inert up "
       "the tower; the one-layer step `dk_comp`; Ramanujan at every layer of every level); `IwasawaZero` stated. "
       "`icosian_definite`, `two_order`, `two_inert`, `dk_comp`, `towerRung_succ`, `towerRung_sq_le`, `tower_of_weil`, "
       "`iwasawa_invariants_zero`. Not on a route |")
sec = open(D + 'readme_section.md').read()
e8 = (" **The Iwasawa tower** (`IcosianTower`, 2026-11-21; Tom: \"now build the Iwasawa towers instead of brandt\"): the "
      "icosian algebra over every layer of the cyclotomic `ℤ₅`-tower over `ℚ(√5)` (`layer n`, the maximal real subfield of "
      "`ℚ(ζ_{5^{n+1}})`) is totally definite (`icosian_definite`); 2 is a primitive root mod every `5^{n+1}` and stays inert "
      "(`two_order`, `two_inert`); one layer up is the fifth rung (`dk_comp`, `towerRung_succ`), and a Ramanujan family's "
      "eigenvalue stays inside the bound at every layer (`towerRung_sq_le`, `tower_of_weil`); Iwasawa's invariants are zero "
      "if `5 ∤ h(layer n)` (`IwasawaZero`, open).")
e8names = ("; `IcosianTower` (`icosian_definite`, `two_order`, `two_inert`, `dk_comp`, `towerRung_zero`, `towerRung_succ`, "
           "`towerRung_sq_le`, `tower_of_family`, `tower_of_weil`, `iwasawa_invariants_zero`), `scratch_icosian_tower/`")
def edit(path, s):
    if path == 'YMGap.lean':
        a = 'import YMGap.IcosianBaseChange\n'; assert s.count(a) == 1
        if 'import YMGap.IcosianTower\n' not in s: s = s.replace(a, a + 'import YMGap.IcosianTower\n')
    elif path == 'scripts/graph.py':
        a = ' IcosianBaseChange IcosianEveryLevel '; assert s.count(a) == 1
        if 'IcosianTower' not in s: s = s.replace(a, ' IcosianBaseChange IcosianTower IcosianEveryLevel ')
    elif path == 'README.md':
        lines = s.split('\n')
        if not any(l.startswith('| `YMGap/IcosianTower.lean` |') for l in lines):
            i = next(k for k, l in enumerate(lines) if l.startswith('| `YMGap/IcosianEveryLevel.lean` |'))
            lines.insert(i + 1, row)
        s = '\n'.join(lines)
        a = '### `FrobeniusPoints.lean`:'; assert s.count(a) == 1
        if '### `IcosianTower.lean`' not in s: s = s.replace(a, sec + '\n' + a)
    elif path == 'PLAN.md':
        if '**The Iwasawa tower** (`IcosianTower`' not in s:
            k = s.index('**At every prime level** (`IcosianBaseChange`')
            j = s.index('(`icoTrace_closed`).', k) + len('(`icoTrace_closed`).')
            s = s[:j] + e8 + s[j:]
            lines = s.split('\n')
            i = next(n for n, l in enumerate(lines) if '**The Iwasawa tower** (`IcosianTower`' in l)
            assert lines[i].endswith(' |')
            lines[i] = lines[i][:-2] + e8names + ' |'
            s = '\n'.join(lines)
    elif path == 'CLAUDE.md':
        a = '`ico_trace_every_level`, `shadow_every_level`)'; assert s.count(a) == 1
        if 'iwasawa_zero' not in s:
            s = s.replace(a, '`ico_trace_every_level`, `shadow_every_level`, and for the icosian Iwasawa tower `iwasawa_zero`)')
    return s
mode = sys.argv[1]
for path in ['YMGap.lean', 'scripts/graph.py', 'README.md', 'PLAN.md', 'CLAUDE.md']:
    if mode == 'work':
        s = open(path).read(); t = edit(path, s); open(path, 'w').write(t); print(path, 'work', len(t) - len(s))
    else:
        head = subprocess.run(['git', 'show', 'HEAD:ym_gap/' + path], capture_output=True, text=True, check=True).stdout
        t = edit(path, head)
        h = subprocess.run(['git', 'hash-object', '-w', '--stdin'], input=t, capture_output=True, text=True, check=True).stdout.strip()
        subprocess.run(['git', 'update-index', '--cacheinfo', '100644,%s,ym_gap/%s' % (h, path)], check=True)
        print(path, 'staged', h)
