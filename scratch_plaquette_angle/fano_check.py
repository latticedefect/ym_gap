# The seven surface plaquettes of the coarse loop of 1+i+j (CoarseLoopPairs.surface, printed by Lean):
# which incidence on them is a Fano plane? A check only; what holds goes into Lean.
import re, itertools
txt = open('scratch_plaquette_angle/surface_eval.out').read().split('\n[(0, 1)')[0]
surfs = []
for blk in re.findall(r'\[(\(\(.*?)\]', txt, re.S):
    faces = [((int(a),int(b),int(c),int(d)), int(p)) for a,b,c,d,p in
             re.findall(r'\(\((-?\d+), (-?\d+), (-?\d+), (-?\d+)\), (\d)\)', blk)]
    surfs.append(faces)
assert len(surfs) == 6 and all(len(s) == 7 for s in surfs)
plane = [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def e(m): return tuple(1 if i == m else 0 for i in range(4))
def add(x, y): return tuple(a+b for a,b in zip(x,y))
def corners(f):
    x, c = f; m, n = plane[c]
    return {x, add(x,e(m)), add(x,e(n)), add(add(x,e(m)),e(n))}
def links(f):
    x, c = f; m, n = plane[c]
    return {(x,m), (add(x,e(m)),n), (add(x,e(n)),m), (x,n)}
def is_fano(lines):
    pairs = [frozenset(p) for L in lines for p in itertools.combinations(L,2)]
    return len(lines) == 7 and all(len(L) == 3 for L in lines) and len(pairs) == 21 and len(set(pairs)) == 21
for k, S in enumerate(surfs):
    C = [corners(f) for f in S]; Lk = [links(f) for f in S]
    # (a) triples with a common corner
    common = [T for T in itertools.combinations(range(7),3) if set.intersection(*(C[i] for i in T))]
    # (b) the K4 + 1 model: the plaquette of each plane, the extra one in the doubled plane
    byplane = {}
    for i, f in enumerate(S): byplane.setdefault(f[1], []).append(i)
    dbl = [c for c, v in byplane.items() if len(v) == 2][0]
    res = []
    for choice in (0, 1):
        pt = {c: v[0] for c, v in byplane.items() if len(v) == 1}
        pt[dbl] = byplane[dbl][choice]; inf = byplane[dbl][1-choice]
        tri = [[pt[plane.index(tuple(sorted(p)))] for p in itertools.combinations(T,2)] for T in itertools.combinations(range(4),3)]
        mat = [[pt[plane.index((0,1))], pt[plane.index((2,3))], inf], [pt[plane.index((0,2))], pt[plane.index((1,3))], inf],
               [pt[plane.index((0,3))], pt[plane.index((1,2))], inf]]
        lines = tri + mat
        geo = [bool(set.intersection(*(C[i] for i in L))) for L in lines]
        res.append((choice, is_fano(lines), geo))
    adj = sorted((i,j) for i,j in itertools.combinations(range(7),2) if Lk[i] & Lk[j])
    print(f"k={k} doubled plane {plane[dbl]}; common-corner triples: {len(common)}, Fano: {is_fano([list(T) for T in common])}")
    for choice, fano, geo in res:
        print(f"   K4+1 with extra = copy {1-choice}: Fano {fano}; lines with a common corner: {sum(geo)}/7 {geo}")
    print(f"   shared-link pairs: {len(adj)}")
