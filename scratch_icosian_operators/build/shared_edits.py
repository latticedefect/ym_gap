# Apply this module's lines to the shared files: to the working tree (keeping other sessions' lines) and to HEAD's
# version (for staging only these lines). Run from ym_gap/:  python3 scratch_icosian_operators/build/shared_edits.py
import subprocess, sys
D = 'scratch_icosian_operators/build/'
sec = open(D + 'readme_section.md').read()
row = ("| `YMGap/IcosianOperators.lean` | on `H4Fold.lean`: **the icosian half-steps on `SU(2)` as operators**. "
       "Computation (by `decide +kernel`, in chunks); Theorem (the representation is multiplicative, the units are a group, "
       "the half-step sums from the cosets). `rep_mul`, `units_mul`, `unitSum_zero`, `unitSum_twelve`, `P_sq`, "
       "`P_hecke_two`, `P_hecke_sqrt5`, `P_hecke_eleven`, `halfSteps_nodup`, `halfSteps_sum_zero`, `halfSteps_sum_twelve`, "
       "`ramanujan_eleven`. Not on a route |")
plan_sent = (" **As operators** (`IcosianOperators`; Tom, 2026-11-18: \"Yes, build them\"; 2026-11-20: \"start and finish the "
             "icosine work\"): over `ℂ` the symmetric-power matrices of the doubled icosians are multiplicative (`rep_mul`); "
             "the 120 units are a group, from two generators and words of length at most 8 (`units_mul`); their average is "
             "the zero operator up to spin `11/2` (`unitSum_zero`: odd spins from `−1`, even ones by the kernel in chunks) and "
             "`2¹²·120` times a projection of rank one at spin 6 (`unitSum_twelve`, `P_sq`, `P_trace`); the half-steps of "
             "norms `2`, `φ√5`, `3 + φ` are `120 (N π + 1)` distinct doubled icosians of that norm, the units times `N π + 1` "
             "representatives (`halfSteps_count`, `halfSteps_nodup`), and their average is zero up to spin `11/2` and "
             "`t_π · P` at spin 6, `t = −100`, `−450 − 720φ`, `11916 + 19152φ` (`halfSteps_sum_zero`, "
             "`halfSteps_sum_twelve`, `P_hecke_two` …), inside Ramanujan's bound in both embeddings (`ramanujan_two` …). "
             "Open: that the lists are all the icosians of these norms (class number one; Sage finds the same sets), the "
             "Hilbert modular forms of weight `(14, 2)`; not on a route.")
plan_names = ("; `IcosianOperators` (`rep_mul`, `units_mul`, `words_eval`, `unitSum_zero`, `unitSum_twelve`, `P_sq`, "
              "`P_trace`, `P_hecke_two`, `P_hecke_sqrt5`, `P_hecke_eleven`, `halfSteps_count`, `halfSteps_nodup`, "
              "`halfSteps_sum_zero`, `halfSteps_sum_twelve`, `ramanujan_two`, `ramanujan_sqrt5`, `ramanujan_eleven`), "
              "`scratch_icosian_operators/`")
def edit(path, s):
    if path == 'YMGap.lean':
        a = 'import YMGap.H4Fold\n'; assert s.count(a) == 1
        if 'import YMGap.IcosianOperators\n' not in s: s = s.replace(a, a + 'import YMGap.IcosianOperators\n')
    elif path == 'scripts/graph.py':
        a = ' E8Paths H4Fold '; assert s.count(a) == 1
        if ' IcosianOperators ' not in s: s = s.replace(a, ' E8Paths H4Fold IcosianOperators ')
    elif path == 'README.md':
        lines = s.split('\n')
        i = next(k for k, l in enumerate(lines) if l.startswith('| `YMGap/H4Fold.lean` |'))
        if not any(l.startswith('| `YMGap/IcosianOperators.lean` |') for l in lines): lines.insert(i + 1, row)
        s = '\n'.join(lines)
        a = '### `FrobeniusPoints.lean`:'; assert s.count(a) == 1
        if '### `IcosianOperators.lean`' not in s: s = s.replace(a, sec + '\n' + a)
    elif path == 'PLAN.md':
        a = 'where the 24-cell\'s are first at spin 3 (`HalfStepLetters`).'; assert s.count(a) == 1, 'plan anchor'
        if '**As operators** (`IcosianOperators`' not in s:
            s = s.replace(a, a + plan_sent)
            lines = s.split('\n')
            i = next(k for k, l in enumerate(lines) if '**As operators** (`IcosianOperators`' in l)
            assert lines[i].endswith('`scratch_golay/` |'), lines[i][-60:]
            lines[i] = lines[i][:-len(' |')] + plan_names + ' |'
            s = '\n'.join(lines)
    return s
mode = sys.argv[1]
for path in ['YMGap.lean', 'scripts/graph.py', 'README.md', 'PLAN.md']:
    if mode == 'work':
        s = open(path).read(); t = edit(path, s); open(path, 'w').write(t); print(path, 'work', len(t) - len(s))
    else:
        head = subprocess.run(['git', 'show', 'HEAD:ym_gap/' + path], capture_output=True, text=True, check=True).stdout
        t = edit(path, head)
        h = subprocess.run(['git', 'hash-object', '-w', '--stdin'], input=t, capture_output=True, text=True, check=True).stdout.strip()
        subprocess.run(['git', 'update-index', '--cacheinfo', '100644,%s,ym_gap/%s' % (h, path)], check=True)
        print(path, 'staged', h)
