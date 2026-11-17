"""The projected areas of a coarse plaquette in eight dimensions: the octonion half-step.

Tom, 2026-11-17: "the projected area should give 8 in d8 e8 it should be 2Xeach gauge field plus ergent time fwd
and back".

The octonion product is the one of YMGap/E8Block.lean (`Oct.mul`). The 240 unit octavians are generated as in
rh-lean `connect_groups/Octavians.lean` (`Omega`): in doubled coordinates, the multiplicative closure of the
units +-2 e_k and 1 + e1 + e2 + e4. For a half-step by alpha the two sides of the coarse plaquette in the plane
(mu, nu) are a = alpha e_mu, b = alpha e_nu; a ^ b has 28 components, the areas of the projections of the coarse
plaquette on the 28 coordinate planes of Z^8.

Run: python3 scratch_closed_set/eight.py
"""
import itertools
from collections import Counter

def omul(x, y):
    x0,x1,x2,x3,x4,x5,x6,x7 = x; y0,y1,y2,y3,y4,y5,y6,y7 = y
    return (x0*y0 - x1*y1 - x2*y2 - x3*y3 - x4*y4 - x5*y5 - x6*y6 - x7*y7,
            x0*y1 + y0*x1 + (x2*y3 - x3*y2 + x4*y5 - x5*y4 - x6*y7 + x7*y6),
            x0*y2 + y0*x2 + (-x1*y3 + x3*y1 + x4*y6 - x6*y4 + x5*y7 - x7*y5),
            x0*y3 + y0*x3 + (x1*y2 - x2*y1 + x4*y7 - x7*y4 - x5*y6 + x6*y5),
            x0*y4 + y0*x4 + (-x1*y5 + x5*y1 - x2*y6 + x6*y2 - x3*y7 + x7*y3),
            x0*y5 + y0*x5 + (x1*y4 - x4*y1 - x2*y7 + x7*y2 + x3*y6 - x6*y3),
            x0*y6 + y0*x6 + (x1*y7 - x7*y1 + x2*y4 - x4*y2 - x3*y5 + x5*y3),
            x0*y7 + y0*x7 + (-x1*y6 + x6*y1 + x2*y5 - x5*y2 + x3*y4 - x4*y3))

E8 = [tuple(1 if i == k else 0 for i in range(8)) for k in range(8)]
PL = list(itertools.combinations(range(8), 2))

def unit_octavians():
    """doubled coordinates; the product of the doubled u, v is (u v)/2"""
    S = set()
    for k in range(8):
        for s in (2, -2): S.add(tuple(s if i == k else 0 for i in range(8)))
    S.add((1, 1, 1, 0, 1, 0, 0, 0))
    while True:
        new = set()
        for u in S:
            for v in S:
                w = omul(u, v)
                assert all(c % 2 == 0 for c in w)
                w = tuple(c // 2 for c in w)
                if w not in S: new.add(w)
        if not new: return S
        S |= new

def wedge8(a, b): return [a[i]*b[j] - a[j]*b[i] for (i, j) in PL]

def report(name, alphas):
    tally = Counter(); ex = {}
    for alpha in alphas:
        for mu, nu in PL:
            a, b = omul(alpha, E8[mu]), omul(alpha, E8[nu])
            w = wedge8(a, b)
            pat = tuple(sorted((abs(c) for c in w if c), reverse=True))
            common = sum(1 for i in range(8) if a[i] and b[i])
            real = sum(abs(c) for c, (i, j) in zip(w, PL) if i == 0)
            key = (sum(pat), pat, common)
            tally[key] += 1
            ex.setdefault(key, (alpha, (mu, nu), a, b, real))
    print(f"== {name}: {len(alphas)} half-steps, 28 coarse planes each ==")
    for key in sorted(tally):
        s, pat, common = key
        alpha, pl, a, b, real = ex[key]
        print(f"   sum of projected areas {s}: {tally[key]} cases; areas {dict(sorted(Counter(pat).items(), reverse=True))} (area: how many planes); axes common to the two sides: {common}")
        print(f"        e.g. alpha = {alpha}, plane {pl}: a = {a}, b = {b}; area on the planes through the real axis: {real}")

if __name__ == "__main__":
    Om = sorted(unit_octavians())
    print("unit octavians:", len(Om), "; of the form +-2 e_k:", sum(1 for u in Om if max(abs(c) for c in u) == 2),
          "; with four entries +-1:", sum(1 for u in Om if max(abs(c) for c in u) == 1))
    supports = sorted(set(tuple(i for i in range(8) if u[i]) for u in Om if max(abs(c) for c in u) == 1))
    print("their supports:", len(supports), supports)
    report("the unit octavians with four entries +-1 (E8 roots, doubled coordinates, norm 4)",
           [u for u in Om if max(abs(c) for c in u) == 1 and next(c for c in u if c) > 0])
    report("the units 2 e_k (norm 4)", [u for u in Om if max(abs(c) for c in u) == 2 and sum(u) > 0])
    n3 = [a for a in itertools.product((-1, 0, 1), repeat=8) if sum(c*c for c in a) == 3 and next(c for c in a if c) > 0]
    report("every octonion of norm 3 with integer coordinates", n3)
    n2 = [a for a in itertools.product((-1, 0, 1), repeat=8) if sum(c*c for c in a) == 2 and next(c for c in a if c) > 0]
    report("every octonion of norm 2 with integer coordinates (the D8 roots e_i +- e_j)", n2)

def per_root():
    """for each E8 root with four entries +-1: how many of the 28 coarse planes give each sum; and for the sum
    8, how the four planes of area 2 sit: through the real axis or not, and which pairs of axes they join"""
    Om = sorted(unit_octavians())
    roots = [u for u in Om if max(abs(c) for c in u) == 1 and next(c for c in u if c) > 0]
    dist = Counter(); real = Counter(); shape = Counter()
    for alpha in roots:
        sums = Counter()
        has0 = alpha[0] != 0
        for mu, nu in PL:
            a, b = omul(alpha, E8[mu]), omul(alpha, E8[nu])
            w = wedge8(a, b)
            s = sum(abs(c) for c in w)
            sums[s] += 1
            if s == 8:
                planes = [p for c, p in zip(w, PL) if c]
                supp = tuple(i for i in range(8) if a[i])
                thru0 = sum(1 for (i, j) in planes if i == 0)
                real[(0 in supp, thru0)] += 1
                # the two planes of the 4-space with no area: do they split the four axes into two pairs?
                empty = [p for p in itertools.combinations(supp, 2) if p not in planes]
                shape[(len(planes), len(empty), set(empty[0]) | set(empty[1]) == set(supp) if len(empty) == 2 else None)] += 1
        dist[(has0, tuple(sorted(sums.items())))] += 1
    print()
    print("== per E8 root (four entries +-1), over the 28 coarse planes ==")
    for (has0, d), n in sorted(dist.items()):
        print(f"   {n} roots {'with' if has0 else 'without'} a real part: (sum of projected areas: number of planes) {dict(d)}")
    print("== the cases with sum 8 ==")
    for (in0, t), n in sorted(real.items()):
        print(f"   {n} cases: the common 4-space {'contains' if in0 else 'does not contain'} the real axis; planes of area 2 through the real axis: {t} of 4")
    for (np_, ne, pairs), n in sorted(shape.items(), key=str):
        print(f"   {n} cases: {np_} planes of area 2, {ne} planes of the 4-space without area, and those two split the four axes into two pairs: {pairs}")

if __name__ == "__main__":
    per_root()
    # the quaternion case beside it
    import sys
    sys.path.insert(0, 'scratch_closed_set')
    from search import qmul, E
    P4 = list(itertools.combinations(range(4), 2))
    print("== 1 + i + j + k on Z^4 (a D4 root in doubled coordinates) ==")
    for mu, nu in P4:
        a, b = qmul((1,1,1,1), E[mu]), qmul((1,1,1,1), E[nu])
        w = [a[i]*b[j] - a[j]*b[i] for (i, j) in P4]
        print(f"   plane {(mu, nu)}: a = {a}, b = {b}; a^b on (01, 02, 03, 12, 13, 23) = {w}; planes of area 2 through the real axis: {sum(1 for c, (i, j) in zip(w, P4) if c and i == 0)}")
