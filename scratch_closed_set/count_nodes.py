"""Size of the search trees that show no closed set on the coarse loop has six plaquettes or fewer.

The Lean file (YMGap/SpatialClosedSet.lean, `noClosed`) walks the tree "free links first, budget": at a node,
stop if the uncovered loop links are more than cap * (plaquettes still allowed); otherwise take the first
deficient link and try the six plaquettes around it that are not chosen yet. The order of the lists is the Lean
order (a new plaquette goes to the front).

Run: python3 scratch_closed_set/count_nodes.py
"""
import itertools, sys
sys.path.insert(0, 'scratch_closed_set')
from search import *

def count(W_list, depth, free_first, budget, dynamic=False):
    Wset = set(W_list); n = [0]; ok = [True]
    cap0 = max(sum(1 for l in face_links(f) if l in Wset) for u in W_list for f in around(u))
    def go(P, fuel):
        n[0] += 1
        U = [u for u in W_list if all(u not in face_links(f) for f in P)]
        cap = cap0
        if dynamic:
            cap = max([sum(1 for l in face_links(f) if l in U) for u in U for f in around(u)] + [0])
        if budget and fuel > 0 and len(U) > cap * fuel: return
        free = []
        for p in P:
            for u in face_links(p):
                if u not in Wset and all(q == p or u not in face_links(q) for q in P): free.append(u)
        D = (free + U) if free_first else (U + free)
        if not D: ok[0] = False; return
        if fuel == 0: return
        for f in around(D[0]):
            if f not in P: go([f] + P, fuel - 1)
    go([], depth)
    assert ok[0], "a closed set of six or fewer was found"
    return n[0], cap0

if __name__ == "__main__":
    alpha = (1, 1, 1, 0)
    rows = [("loop links first, no budget", (False, False)),
            ("loop links first, budget", (False, True)),
            ("free links first, budget  (the Lean tree)", (True, True)),
            ("free links first, budget with the cap recomputed on the uncovered links", (True, True, True))]
    for name, args in rows:
        out = []
        for mu, nu in itertools.combinations(range(4), 2):
            w = reduce_word(fine_word(alpha, plaquette((0,0,0,0), mu, nu)))
            W = [l for (l, s) in w]
            out.append(count(W, 6, *args))
        print(name)
        print("   nodes by plane:", [o[0] for o in out], " total", sum(o[0] for o in out),
              " cap by plane:", [o[1] for o in out])
