#!/usr/bin/env python3
"""Depth nine: the two-level branches of the kernel's search (sizes), the distinct closed sets it returns (the
roots: the closed 7-sets and the closed 9-sets), whether each 9-set holds a 7-set, and the touching counts.
Writes scratch_closed_tail/depth9_roots.json. Run: /usr/bin/python3 -I scratch_closed_tail/depth9_plan.py"""
import json, sys
sys.path.insert(0, "scratch_closed_tail")
sys.argv = ["x"]
src = open("scratch_closed_tail/engine_mirror.py").read().replace("\nmain()\n", "\n")
exec(src)
from minimal_closed import read_input, face_links, around
loops, sevens = read_input("scratch_closed_tail/loops_eval.out")
out = {}
worst = 0
for k in range(6):
    A = loops[k]; Aset = set(A); cap = CAP[k]
    u0 = A[0]
    branches = []
    roots = {}
    for f1 in around(u0):
        P1 = [f1]
        d = free_links(Aset, P1) + uncov(A, P1)
        u1 = d[0]
        for f2 in around(u1):
            if f2 in P1:
                continue
            c = [0]
            res = all_closed(A, Aset, cap, 7, [f2] + P1, c)
            branches.append((f1, u1, f2, c[0]))
            worst = max(worst, c[0])
            for Q in res:
                roots.setdefault(frozenset(Q), sorted(Q))
    s7 = set(sevens[k])
    seven = [sorted(R) for R in roots if len(R) == 7]
    nine = [sorted(R) for R in roots if len(R) == 9]
    nine_hold7 = sum(1 for R in roots if len(R) == 9 and any(L <= R for L in s7))
    def touch(R):
        X = set(A) | {u for f in R for u in face_links(f)}
        return len({f for u in X for f in around(u)} - set(R))
    t7 = [touch(R) for R in seven]; t9 = [touch(R) for R in nine]
    calls = sorted(b[3] for b in branches)
    print(f"plane {k}: {len(branches)} second-level branches, calls max {calls[-1]}, sum {sum(calls)}; "
          f"roots {len(seven)} of 7 (= closedSeven: {set(map(frozenset, seven)) == s7}), {len(nine)} of 9 "
          f"({nine_hold7} hold a 7-set); touch 7: max {max(t7)}, touch 9: max {max(t9) if t9 else 0}", flush=True)
    out[k] = {"u0": u0, "branches": [[b[0], b[1], b[2], b[3]] for b in branches], "seven": seven, "nine": nine,
              "touch7": t7, "touch9": t9}
print("largest second-level branch:", worst)
json.dump(out, open("scratch_closed_tail/depth9_roots.json", "w"))
