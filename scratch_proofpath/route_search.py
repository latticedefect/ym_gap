"""Recursive search over dag/graph.jsonl: the AND/OR graph of named statements.
A theorem with concl_head S and hyp_stmts H (no sorry reached) is an implication H ⇒ S; an iff gives both ways.
Proved statements: closure. Then for every statement, the smallest set of open leaves that gives it."""
import json, sys
L = [json.loads(l) for l in open('dag/graph.jsonl')]
edges = []   # (concl, frozenset(hyps), thm)
for t in L:
    if t['reaches_sorry']:
        continue
    hs = frozenset(t['hyp_stmts'] or [])
    if t['concl_head']:
        edges.append((t['concl_head'], hs, t['name']))
    if t['iff'] and t['iff_left'] and t['iff_right']:
        edges.append((t['iff_left'], hs | {t['iff_right']}, t['name']))
        edges.append((t['iff_right'], hs | {t['iff_left']}, t['name']))
stmts = set()
for c, hs, _ in edges:
    stmts.add(c); stmts |= hs
# closure
proved = set(); changed = True
while changed:
    changed = False
    for c, hs, _ in edges:
        if c not in proved and hs <= proved:
            proved.add(c); changed = True
# smallest open frontier
INF = None
front = {s: (frozenset() if s in proved else frozenset([s])) for s in stmts}
how = {s: None for s in stmts}
changed = True
while changed:
    changed = False
    for c, hs, nm in edges:
        if c in proved: continue
        cand = frozenset().union(*[front[h] for h in hs]) if hs else frozenset()
        if c in cand:   # circular through itself
            continue
        if len(cand) < len(front[c]) or (len(cand) == len(front[c]) and how[c] is None and cand != front[c]):
            front[c] = cand; how[c] = (nm, hs); changed = True
T = 'YangMills.JointExistenceWithGap'
print('statements', len(stmts), 'proved', len(proved), 'terminal proved?', T in proved)
print('smallest open frontier of the terminal:', len(front[T]))
for s in sorted(front[T]): print('   ', s)
# all routes: for each door theorem concluding T, its frontier size
doors = []
for c, hs, nm in edges:
    if c == T:
        cand = frozenset().union(*[front[h] for h in hs]) if hs else frozenset()
        doors.append((len(cand), nm, sorted(cand)))
doors.sort()
print('\ndoors (non-sorry) by number of open leaves:')
for n, nm, cand in doors[:25]:
    print(n, nm, '|', ', '.join(x.replace('YangMills.','') for x in cand))
# how often each open leaf appears among the 1-leaf and 2-leaf doors
import collections
cnt = collections.Counter()
for n, nm, cand in doors:
    if n <= 2:
        for x in cand: cnt[x] += 1
print('\nleaves in doors with ≤ 2 open leaves:')
for x, k in cnt.most_common(30): print(k, x.replace('YangMills.',''))
