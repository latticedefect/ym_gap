#!/usr/bin/env python3
"""The inclusion-minimal closed sets of plaquettes on the six coarse loops of 1 + i + j, by size.

Definitions as in YMGap/SpatialClosedSet.lean: a face is (corner, plane); faceLinks; `around u` the six faces on a
link; ClosedOn: every link of the loop lies on a face of C, and every link of a face of C lies on the loop or on
another face of C. The search branches on a deficient link (a loop link on no face of P, or a face link off the loop
on no other face of P) over the faces around it; a branch stops at a closed set. Every minimal closed set of size
at most n is reached (each proper subset of it has a deficient link that one of its own faces repairs).

Input: scratch_closed_tail/loops_eval.out (the loops and the closed 7-sets, printed by Lean).
Run: /usr/bin/python3 -I scratch_closed_tail/minimal_closed.py N
"""
import ast
import re
import sys
import time

PLANE = {0: (0, 1), 1: (0, 2), 2: (0, 3), 3: (1, 2), 4: (1, 3), 5: (2, 3)}
OTHERS = {0: [(0, 1), (1, 2), (2, 3)], 1: [(0, 0), (3, 2), (4, 3)],
          2: [(1, 0), (3, 1), (5, 3)], 3: [(2, 0), (4, 1), (5, 2)]}


def e(mu):
    return tuple(1 if i == mu else 0 for i in range(4))


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def face_links(f):
    x, k = f
    mu, nu = PLANE[k]
    return [(x, mu), (add(x, e(mu)), nu), (add(x, e(nu)), mu), (x, nu)]


def around(u):
    x, mu = u
    out = []
    for k, nu in OTHERS[mu]:
        out += [(x, k), (sub(x, e(nu)), k)]
    return out


def read_input(path):
    text = open(path).read()
    blocks = [b for b in re.split(r"\n(?=\[)", text) if b.strip().startswith("[")]
    loops_raw = ast.literal_eval(blocks[0].replace("true", "True").replace("false", "False"))
    sevens_raw = ast.literal_eval(blocks[1])
    loops = [[(tuple(r[0]), r[1]) for r in lp] for lp in loops_raw]
    sevens = [[frozenset((tuple(f[0]), f[1]) for f in L) for L in plane] for plane in sevens_raw]
    return loops, sevens


def deficient(A, P):
    """A deficient link of P on the loop A, or None if P is closed."""
    cover = {}
    for f in P:
        for u in face_links(f):
            cover[u] = cover.get(u, 0) + 1
    for u in A:
        if cover.get(u, 0) == 0:
            return u
    for f in sorted(P):
        for u in face_links(f):
            if u not in A and cover[u] == 1:
                return u
    return None


def minimal_closed(A, n):
    A = set(A)
    found = {}
    seen = set()
    stack = [frozenset()]
    while stack:
        P = stack.pop()
        if P in seen:
            continue
        seen.add(P)
        u = deficient(A, P)
        if u is None:
            if P:
                found.setdefault(len(P), set()).add(P)
            continue
        if len(P) >= n:
            continue
        for f in around(u):
            if f not in P:
                stack.append(P | {f})
    return found


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 9
    loops, sevens = read_input("scratch_closed_tail/loops_eval.out")
    for k in range(6):
        t0 = time.time()
        A = [r for r in loops[k]]
        res = minimal_closed(A, n)
        s7 = set(sevens[k])
        line = [f"plane {k}: loop {len(A)} links"]
        for size in sorted(res):
            sets = res[size]
            extra = ""
            if size == 7:
                extra = " (= ClosedSeven.closedSeven)" if sets == s7 else " (DIFFERS from closedSeven)"
            line.append(f"size {size}: {len(sets)}{extra}")
        line.append(f"[{time.time() - t0:.1f}s, {len(seen_count(res))} found]")
        print("; ".join(line), flush=True)


def seen_count(res):
    return [s for v in res.values() for s in v]


if __name__ == "__main__":
    main()
