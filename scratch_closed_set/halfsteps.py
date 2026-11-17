"""The pair count of scratch_closed_set/pairs.py for other half-steps.

For a quaternion alpha and a coordinate plane (mu, nu) of the coarse lattice: the staircase loop of the coarse
plaquette at the origin (sides a = alpha e_mu, b = alpha e_nu), its steps and their ordered pairs, the pairs
(step of the first side, step of the second side) that are parallel and those that span a plaquette, whether
those plaquettes are closed on the loop, the six projected areas a ^ b, and the smallest closed set by search.

Tom, 2026-11-17, to "Run the same pair count for other half-steps (norm 2, norm 5)?": "Yes, count them".

Run: python3 scratch_closed_set/halfsteps.py
"""
import itertools, sys
sys.path.insert(0, 'scratch_closed_set')
from search import *

PLANES = list(itertools.combinations(range(4), 2))
NODE_CAP = 4_000_000

class Stop(Exception): pass

def exists_closed(W, d, cap):
    """is there a closed set on the links W with at most d plaquettes? (free links first, the budget, and: every
    new plaquette mends at most four deficient links)"""
    faces = set(); cnt = {}; unc = set(W); free = set(); seen = set(); nodes = [0]
    def add_face(f):
        faces.add(f)
        for l in face_links(f):
            c = cnt.get(l, 0); cnt[l] = c + 1
            if l in W: unc.discard(l)
            elif c == 0: free.add(l)
            elif c == 1: free.discard(l)
    def del_face(f):
        faces.discard(f)
        for l in face_links(f):
            c = cnt[l] - 1
            if c: cnt[l] = c
            else: del cnt[l]
            if l in W:
                if c == 0: unc.add(l)
            elif c == 1: free.add(l)
            elif c == 0: free.discard(l)
    def go(fuel):
        nodes[0] += 1
        if nodes[0] > NODE_CAP: raise Stop()
        if not free and not unc: return True
        if fuel == 0: return False
        if len(unc) > cap * fuel or len(unc) + len(free) > 4 * fuel: return False
        key = frozenset(faces)
        if key in seen: return False
        seen.add(key)
        u = min(free) if free else min(unc)
        for f in around(u):
            if f in faces: continue
            add_face(f)
            ok = go(fuel - 1)
            del_face(f)
            if ok: return True
        return False
    return go(d), nodes[0]

def smallest_closed(W, dmax):
    if not W: return 0, 0
    cap = max(sum(1 for l in face_links(f) if l in W) for u in W for f in around(u))
    total = 0
    for d in range(1, dmax + 1):
        try:
            ok, n = exists_closed(W, d, cap)
        except Stop:
            return ("> %d (search stopped at %d plaquettes)" % (d - 1, d)), total
        total += n
        if ok: return d, total
    return ("> %d" % dmax), total

def product_surface(alpha, mu, nu):
    a = qmul(alpha, E[mu])
    sa, sb = stair(a), stair(qmul(alpha, E[nu]))
    wa, wb = path_word((0,0,0,0), sa), path_word(a, sb)
    cells = {}
    for i, ((xu, ax), _) in enumerate(wa):
        for j, ((xv, bx), _) in enumerate(wb):
            if ax == bx: cells[(i, j)] = None
            else: cells[(i, j)] = (sub(add(xu, xv), a), min(ax, bx), max(ax, bx))
    return sa, sb, cells

def is_closed(C, W):
    cnt = {}
    for f in C:
        for l in face_links(f): cnt[l] = cnt.get(l, 0) + 1
    return all(l in cnt for l in W) and all(n >= 2 or l in W for l, n in cnt.items())

if __name__ == "__main__":
    ALPHAS = [((1,1,0,0), "1 + i"), ((1,1,1,0), "1 + i + j"), ((1,1,1,1), "1 + i + j + k"), ((2,0,0,0), "2"),
              ((2,1,0,0), "2 + i"), ((2,1,1,0), "2 + i + j"), ((2,1,1,1), "2 + i + j + k")]
    summary = []
    for alpha, name in ALPHAS:
        N = sum(c*c for c in alpha); L = sum(abs(c) for c in alpha)
        print(f"== alpha = {name}: norm {N}, {L} steps to a side, {4*L} steps in the loop, {(4*L)**2} ordered pairs ==")
        row = []
        for mu, nu in PLANES:
            a, b = qmul(alpha, E[mu]), qmul(alpha, E[nu])
            w = fine_word(alpha, plaquette((0,0,0,0), mu, nu))
            r = reduce_word(w)
            W = frozenset(l for (l, s) in r)
            wedge = [a[i]*b[j] - a[j]*b[i] for (i, j) in PLANES]
            l1 = sum(abs(c) for c in wedge)
            sa, sb, cells = product_surface(alpha, mu, nu)
            par = sum(1 for f in cells.values() if f is None)
            faces = [f for f in cells.values() if f is not None]
            C = frozenset(faces)
            closed = is_closed(C, W)
            m, nodes = smallest_closed(W, min(len(C), 10) if closed else 10)
            print(f"  plane ({mu},{nu}): a = {a}, b = {b}; loop {len(w)} steps, {len(r)} after cancelling; a^b = {wedge}, sum of |.| = {l1}, planes with area: {sum(1 for c in wedge if c)}")
            print(f"     pairs (side one, side two): {len(cells)}, parallel {par}, plaquettes {len(faces)} (distinct {len(C)}), closed on the loop: {closed}; smallest closed set: {m}  [{nodes} nodes]")
            row.append((l1, par, len(C), closed, m))
        summary.append((name, N, L, row))
    print()
    print("== summary: by plane (01, 02, 03, 12, 13, 23) ==")
    for name, N, L, row in summary:
        print(f"{name:14s} norm {N}, loop {4*L:2d} steps, {(4*L)**2:3d} pairs | projected areas {[r[0] for r in row]} | parallel {[r[1] for r in row]} | plaquettes of the pairs {[r[2] for r in row]} | smallest closed {[r[4] for r in row]}")

def quaternions_of_norm(N):
    """the quaternions of norm N, one of each pair alpha, -alpha"""
    out = []
    for a in itertools.product(range(-3, 4), repeat=4):
        if sum(c*c for c in a) == N and next(c for c in a if c) > 0: out.append(a)
    return out

if __name__ == "__main__":
    print()
    print("== every quaternion of norm 2, 3, 5 (up to sign) ==")
    for N in (2, 3, 5):
        res = {}
        qs = quaternions_of_norm(N)
        for alpha in qs:
            row = []
            for mu, nu in PLANES:
                w = fine_word(alpha, plaquette((0,0,0,0), mu, nu))
                W = frozenset(l for (l, s) in reduce_word(w))
                a, b = qmul(alpha, E[mu]), qmul(alpha, E[nu])
                wedge = [a[i]*b[j] - a[j]*b[i] for (i, j) in PLANES]
                sa, sb, cells = product_surface(alpha, mu, nu)
                C = frozenset(f for f in cells.values() if f is not None)
                m, _ = smallest_closed(W, 10)
                row.append((len(w), m, sum(abs(c) for c in wedge), sum(1 for c in wedge if c),
                            is_closed(C, W) and len(C) == m))
            key = (row[0][0], tuple(sorted(r[1] for r in row)), tuple(sorted(r[2] for r in row)),
                   tuple(sorted(r[3] for r in row)), all(r[4] for r in row))
            res.setdefault(key, []).append(alpha)
        for key, al in res.items():
            print(f"norm {N}: {len(al)} of {len(qs)} quaternions: {key[0]} steps; smallest closed set by plane (sorted) {key[1]}; projected areas (sorted) {key[2]}; planes with area (sorted) {key[3]}; the plaquettes of the pairs are a smallest closed set in every plane: {key[4]}")
