#!/usr/bin/env python3
"""A mirror of ClosedSeven.allClosed (the kernel's collecting search), to count its calls at each depth and to see
what it returns: P is a list (newest first), deficient = (freeLinks A P ++ uncov A P).head?, the cap pruning
cap * (n + 1) < len(uncov A P). Run: /usr/bin/python3 -I scratch_closed_tail/engine_mirror.py N"""
import sys, time
sys.path.insert(0, "scratch_closed_tail")
from minimal_closed import read_input, face_links, around

CAP = {0: 2, 3: 2, 5: 2, 1: 3, 2: 3, 4: 3}

def free_links(A, P):
    out = []
    for p in P:
        for u in face_links(p):
            if u not in A and all(q == p or u not in face_links(q) for q in P):
                out.append(u)
    return out

def uncov(A, P):
    return [u for u in A if all(u not in face_links(f) for f in P)]

def all_closed(A, Aset, cap, n, P, counter):
    counter[0] += 1
    if n == 0:
        d = free_links(Aset, P) + uncov(A, P)
        return [P] if not d else []
    unc = uncov(A, P)
    if cap * n < len(unc):
        return []
    d = free_links(Aset, P) + unc
    if not d:
        return [P]
    u = d[0]
    out = []
    for f in around(u):
        if f not in P:
            out += all_closed(A, Aset, cap, n - 1, [f] + P, counter)
    return out

def main():
    n = int(sys.argv[1])
    loops, sevens = read_input("scratch_closed_tail/loops_eval.out")
    total = 0
    for k in range(6):
        A = loops[k]
        t0 = time.time(); c = [0]
        res = all_closed(A, set(A), CAP[k], n, [], c)
        total += c[0]
        sets = {frozenset(L) for L in res}
        s7 = set(sevens[k])
        new = [s for s in sets if s not in s7]
        print(f"plane {k}: depth {n}: {c[0]} calls, {len(res)} lists returned, {len(sets)} distinct sets, "
              f"{len(new)} not a closed 7-set, sizes {sorted({len(s) for s in sets})} [{time.time()-t0:.1f}s]", flush=True)
    print("total calls", total)

main()
