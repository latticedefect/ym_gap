# This module's lines in the shared files, applied to the working tree (keeping other sessions' lines) or to HEAD's
# version for staging. Run from ym_gap/:  python3 scratch_icosian_basechange/shared_edits.py work|stage
import re, subprocess, sys
row = ("| `YMGap/IcosianBaseChange.lean` | on `Level167Curves.lean` and `E8Block.lean`: **the level quaternions as icosian "
       "quaternions, at every prime level**. Theorem (the second rung of any Ramanujan family; the loops of every level over "
       "three CM curves, from `Φ₂(X, X)`; the every-level door, proved); statements at every level (`WeilEveryLevel`, the "
       "closed traces in Dirichlet coins, the shadow); the guide levels 23 and 167, proved. `rung_two`, `eigen_rung_two`, "
       "`phiTwo_diag`, `loop_cm`, `icoTrace_closed`, `icosian_rung_of_weil`, `jointExistenceWithGap_of_classTimeEveryLevel`, "
       "`icosian_rung_level167`, `shadow167`, `bc23_poly`. Door, open inputs `WeilEveryLevel` and a class model |\n"
       "| `YMGap/IcosianEveryLevel.lean` | on `IcosianBaseChange.lean`, **not imported by the root**: the open inputs at every "
       "prime level as `sorry` (`weil_every_level`, `mass_every_level`, `trace_two_every_level`, `ico_trace_every_level`, "
       "`shadow_every_level`) and their consequences (`icoTrace_every_level`, `icosian_rung_every_level`, "
       "`jointExistenceWithGap_of_classTime_every_level`) |")
sec = open('scratch_icosian_basechange/readme_section.md').read()
planrow = ("| B4ᵖ | **every prime level (2026-11-21, `IcosianBaseChange`, `IcosianEveryLevel`; Tom: \"it should be for all levels\", "
           "\"the finite levels are a guide the primes level are essentall the levels\", \"with the map we can extract the closed "
           "polynominal\").** A level is any finite set of `j`'s in characteristic `p` closed under 2-isogeny with a family's "
           "multiplicities (`TwoIsogenyLevel`); at every level the loops sit over the three CM curves of `Φ₂(X, X) = −(X − 8000)"
           "(X − 1728)(X + 3375)²` (`loop_cm`, proved). **Door, proved:** `jointExistenceWithGap_of_classTimeEveryLevel` "
           "(`WeilEveryLevel` makes `ClassClock`'s door run on any prime level; κ = 8/9). The closed traces at every level in "
           "Dirichlet coins (Eichler's count, rung 1, rung 2 = the icosian trace at the inert prime 2, `icoTrace_closed`) and the "
           "Weil bound are statements; their `sorry` is in `IcosianEveryLevel` (rh-lean: `ramanujan_every_level` from FLT, "
           "`closed_polynomial`). Proved at the guide levels 23 and 167. | door proved; open: `WeilEveryLevel` (rh-lean from "
           "FLT), `ClassTimeInputEveryLevel` (the model, as for every class door) |")
e8sent = (" **At every prime level** (`IcosianBaseChange`, 2026-11-21; Tom: \"it should be for all levels\"): the level-`p` algebra "
          "`(−1, −p)` sits in the icosian algebra when `p ≡ 3, 7 (mod 20)` (`J = a j + b k`, `a² + b² = p` in `ℤ[φ]`: proved at 23 "
          "and 167, `shadow23`, `shadow167`; every level `ShadowEveryLevel`, open); a Ramanujan family's second rung `B² − 2q` is "
          "inside the bound at norm `q²` (`rung_two`, the inert base change; LMFDB `2.2.5.1-529.1-c` is `B₂(23)² − 4`, "
          "`bc23_poly`); the icosian trace at the prime 2 is one closed polynomial in the level and four Dirichlet coins "
          "(`icoTrace_closed`).")
e8names = ("; `IcosianBaseChange` (`rung_two`, `eigen_rung_two`, `phiTwo_diag`, `loop_cm`, `icoTrace_closed`, `icosian_rung_of_weil`, "
           "`icosian_rung_level23`, `icosian_rung_level167`, `shadow23`, `shadow167`, `bc23_poly`, "
           "`jointExistenceWithGap_of_classTimeEveryLevel`), `IcosianEveryLevel` (open inputs as `sorry`), `scratch_icosian_basechange/`")
claude = (",\n  and since 2026-11-21 the open inputs of the icosian base change at every prime level in\n"
          "  `YMGap/IcosianEveryLevel.lean` (`weil_every_level`, `mass_every_level`, `trace_two_every_level`,\n"
          "  `ico_trace_every_level`, `shadow_every_level`)")
def edit(path, s):
    if path == 'YMGap.lean':
        a = 'import YMGap.IcosianOperators\n'; assert s.count(a) == 1
        if 'import YMGap.IcosianBaseChange\n' not in s: s = s.replace(a, a + 'import YMGap.IcosianBaseChange\n')
    elif path == 'scripts/graph.py':
        a = ' IcosianOperators '; assert s.count(a) == 1
        if 'IcosianBaseChange' not in s: s = s.replace(a, ' IcosianOperators IcosianBaseChange IcosianEveryLevel ')
    elif path == 'README.md':
        lines = s.split('\n')
        if not any(l.startswith('| `YMGap/IcosianBaseChange.lean` |') for l in lines):
            i = next(k for k, l in enumerate(lines) if l.startswith('| `YMGap/IcosianOperators.lean` |'))
            lines.insert(i + 1, row)
        s = '\n'.join(lines)
        a = '### `FrobeniusPoints.lean`:'; assert s.count(a) == 1
        if '### `IcosianBaseChange.lean`' not in s: s = s.replace(a, sec + '\n' + a)
    elif path == 'PLAN.md':
        lines = s.split('\n')
        if not any(l.startswith('| B4ᵖ |') for l in lines):
            i = next(k for k, l in enumerate(lines) if l.startswith('| B4⁗ |'))
            lines.insert(i + 1, planrow)
        s = '\n'.join(lines)
        a = 'not on a route.' + ' | `E8Names`'
        if '**At every prime level** (`IcosianBaseChange`' not in s:
            k = s.index('**As operators** (`IcosianOperators`')
            j = s.index('not on a route.', k) + len('not on a route.')
            s = s[:j] + e8sent + s[j:]
            lines = s.split('\n')
            i = next(n for n, l in enumerate(lines) if '**At every prime level** (`IcosianBaseChange`' in l)
            assert lines[i].endswith(' |')
            lines[i] = lines[i][:-2] + e8names + ' |'
            s = '\n'.join(lines)
    elif path == 'CLAUDE.md':
        s = re.sub(r'in (two|three|four) files that nothing imports', 'in files that nothing imports', s, count=1)
        if 'IcosianEveryLevel' not in s:
            k = s.index('- **What this is.**'); j = s.index('\n- **Read first', k)
            body = s[k:j]; assert body.endswith(').')
            s = s[:k] + body[:-1] + claude + '.' + s[j:]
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
