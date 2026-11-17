"""The 144 ordered pairs of the twelve links of the coarse loop of 1 + i + j: what is true of them.

Tom, 2026-11-17: "12^2 - 144 modes and 7 are blocked"; asked what the 144 modes are on this loop: "Pairs of its
12 links". This script counts the pairs by every relation the lattice gives, plane by plane, on the staircase
loop with its twelve steps (in the planes (1,2) and (2,3) one link is walked forwards and backwards).

Run: python3 scratch_closed_set/pairs.py
"""
import itertools, sys
sys.path.insert(0, 'scratch_closed_set')
from search import *

PLANES = list(itertools.combinations(range(4), 2))

def step_vec(link, fwd):
    x, mu = link
    v = [0, 0, 0, 0]; v[mu] = 1 if fwd else -1
    return tuple(v)

def wedge(u, v):
    return [u[i]*v[j] - u[j]*v[i] for (i, j) in PLANES]

def vertices(w):
    """the vertices the loop passes, in order: start of each step"""
    out = []
    for (link, fwd) in w:
        x, mu = link
        out.append(x if fwd else add(x, E[mu]))
    return out

if __name__ == "__main__":
    alpha = (1, 1, 1, 0)
    for mu, nu in PLANES:
        w = fine_word(alpha, plaquette((0,0,0,0), mu, nu))
        n = len(w)
        S = [step_vec(l, s) for (l, s) in w]
        links = [l for (l, s) in w]
        print(f"plane ({mu},{nu}): {n} steps, {n*n} ordered pairs; steps:", " ".join(("+" if s else "-") + str(l[1]) for (l, s) in w))
        # the area from pairs of steps
        tot = [0]*6
        nz = 0
        for i in range(n):
            for j in range(i+1, n):
                wd = wedge(S[i], S[j])
                if any(wd): nz += 1
                tot = [a+b for a, b in zip(tot, wd)]
        print("   sum over i<j of s_i ^ s_j =", tot, "; half of it:", [t//2 for t in tot],
              "; sum of |.|/2 =", sum(abs(t) for t in tot)//2, f"; unordered pairs with a nonzero wedge: {nz} of {n*(n-1)//2}")
        # ordered pairs by type
        same = sum(1 for i in range(n) for j in range(n) if i != j and links[i] == links[j])
        par = sum(1 for i in range(n) for j in range(n) if i != j and S[i] == S[j])
        anti = sum(1 for i in range(n) for j in range(n) if i != j and S[i] == tuple(-c for c in S[j]))
        diff = sum(1 for i in range(n) for j in range(n) if any(wedge(S[i], S[j])))
        print(f"   ordered pairs: i=j {n}; parallel {par}; antiparallel {anti} (same link twice: {same}); different axes {diff}")
        # pairs on a common plaquette
        faces = {}
        for i, l in enumerate(links):
            for f in around(l):
                faces.setdefault(f, set()).add(i)
        touching = len(faces)
        by = {}
        for f, s in faces.items(): by[len(s)] = by.get(len(s), 0) + 1
        common = set()
        for f, s in faces.items():
            for i in s:
                for j in s:
                    if i < j and links[i] != links[j]: common.add((i, j))
        consec = sum(1 for (i, j) in common if (j - i) % n in (1, n-1))
        print(f"   plaquettes touching the loop: {touching} (of 6*{n} = {6*n} incidences); by number of loop steps on them: {dict(sorted(by.items()))}")
        print(f"   unordered pairs of different links on a common plaquette: {len(common)} (consecutive: {consec})")
        # vertices
        V = vertices(w)
        dv = len(set(V))
        chords = 0
        for i in range(n):
            for j in range(i+1, n):
                if (j - i) % n in (1, n-1): continue
                d = sum(abs(a-b) for a, b in zip(V[i], V[j]))
                if d == 1: chords += 1
        print(f"   distinct vertices: {dv}; pairs of non-consecutive vertices one link apart: {chords}")
        # the smallest closed sets: loop links per plaquette
        r = reduce_word(w)
        W = frozenset(l for (l, s) in r)
        mins = [C for C in search(W, 7) if len(C) == 7]
        dists = set()
        for C in mins:
            d = sorted(sum(1 for l in face_links(f) if l in W) for f in C)
            interior = set(l for f in C for l in face_links(f)) - W
            vs = set()
            for f in C:
                y, a, b = f
                vs |= {y, add(y, E[a]), add(y, E[b]), add(add(y, E[a]), E[b])}
            dirs = sorted(set((f[1], f[2]) for f in C))
            dists.add((tuple(d), len(interior), len(vs), len(dirs)))
        for d in sorted(dists):
            print(f"   a smallest closed set: loop links per plaquette {list(d[0])}; interior links {d[1]}; vertices {d[2]}; coordinate planes used {d[3]}")

def product_cells(alpha, mu, nu):
    """the 3 x 3 grid of pairs (step i of side a, step j of side b): the plaquette they span, or None if the two
    steps are along the same axis. Side a is the staircase of alpha e_mu from 0, side b the staircase of
    alpha e_nu from 0; the cell (i, j) sits at (start of step i of a) + (start of step j of b)."""
    sa, sb = stair(qmul(alpha, E[mu])), stair(qmul(alpha, E[nu]))
    def starts(st):
        x = (0, 0, 0, 0); out = []
        for (ax, fwd) in st:
            out.append(x)
            x = add(x, E[ax]) if fwd else sub(x, E[ax])
        return out
    A, B = starts(sa), starts(sb)
    cells = {}
    for i, (ax, fa) in enumerate(sa):
        for j, (bx, fb) in enumerate(sb):
            if ax == bx:
                cells[(i, j)] = None; continue
            y = add(A[i], B[j])
            if not fa: y = sub(y, E[ax])
            if not fb: y = sub(y, E[bx])
            cells[(i, j)] = (y, min(ax, bx), max(ax, bx))
    return sa, sb, cells

if __name__ == "__main__":
    print()
    print("== the closing surface as pairs (step of side a, step of side b) ==")
    for mu, nu in PLANES:
        w = fine_word(alpha, plaquette((0,0,0,0), mu, nu))
        r = reduce_word(w)
        W = frozenset(l for (l, s) in r)
        sa, sb, cells = product_cells(alpha, mu, nu)
        faces = [f for f in cells.values() if f is not None]
        par = sorted(k for k, f in cells.items() if f is None)
        C = frozenset(faces)
        closed = not deficient(C, W)
        mins = [D for D in search(W, 7) if len(D) == 7]
        # the loop positions of the two links of a cell: step i of side a is step i of the loop, step j of side b is
        # step 3 + j of the loop (the second side of the loop is the staircase of b from the end of a)
        print(f"plane ({mu},{nu}): side a steps {[('+' if f else '-')+str(x) for x, f in sa]}, side b steps {[('+' if f else '-')+str(x) for x, f in sb]}")
        print(f"   pairs along the same axis (no plaquette): {par}; plaquettes: {len(faces)}, distinct: {len(C)}; closed on the loop: {closed}; is one of the smallest closed sets: {C in mins}")
        print(f"   as pairs of loop steps (i, 3 + j): {sorted((i, 3 + j) for (i, j), f in cells.items() if f is not None)}")
