# Petrie rings: find the Coxeter element C x = -(a x b) on the fold of the E8Names roots. Run from ym_gap/.
import json, itertools
B = json.load(open('scratch_e8_appendix/appendix_b.json'))
def toV(r): return [int(round(2*x)) for x in r['e8']]
def foldIco(v):
    return (2*v[4], v[2]+v[6]-(v[1]-v[5]), v[1]+v[5]-(v[3]-v[7]), v[3]+v[7]-(v[2]-v[6]),
            v[0]-v[4], v[1]-v[5], v[3]-v[7], v[2]-v[6])
def unfold(x):
    a0,a1,a2,a3,b0,b1,b2,b3 = x
    return [(a0+b0)+b0,(a2+b2)+b1,(a1+b1)+b3,(a3+b3)+b2,(a0+b0)-b0,(a2+b2)-b1,(a1+b1)-b3,(a3+b3)-b2]
def A_(x): return sum(t*t for t in x)
gA = lambda a, b, c, d: a*c + b*d
gB = lambda a, b, c, d: a*d + b*c + b*d
def mul(al, x):
    p = lambda i: (al[i], al[i+4]); q = lambda i: (x[i], x[i+4])
    def comb(f, terms): return sum(s*f(*p(i), *q(j)) for s, i, j in terms)
    t0 = [(1,0,0),(-1,1,1),(-1,2,2),(-1,3,3)]; t1 = [(1,0,1),(1,1,0),(1,2,3),(-1,3,2)]
    t2 = [(1,0,2),(-1,1,3),(1,2,0),(1,3,1)]; t3 = [(1,0,3),(1,1,2),(-1,2,1),(1,3,0)]
    return tuple([comb(gA, t) for t in (t0, t1, t2, t3)] + [comb(gB, t) for t in (t0, t1, t2, t3)])
rows = [toV(r) for r in B]
roots = [v for v in rows if sum(t*t for t in v) == 8]
assert len(roots) == 240
img = [foldIco(v) for v in roots]
I = set(img)
units = [tuple(c//2 for c in x) for x in img if A_(x) == 16]   # doubled units 2u
one = (2,0,0,0,0,0,0,0)
def power(u, n):
    r = one
    for _ in range(n): r = tuple(c//2 for c in mul(r, u))
    return r
# a: 2Re(a) = phi^-1 = -1 + phi : doubled unit with (a0, b0) = (-1, 1); b: 2Re(b) = -1: (a0,b0) = (-1,0)
As = [u for u in units if (u[0], u[4]) == (-1, 1)]
Bs = [u for u in units if (u[0], u[4]) == (-1, 0)]
print(len(As), len(Bs))
def Cico(a, b, x):
    y = mul(mul(a, x), b)
    assert all(c % 4 == 0 for c in y)
    return tuple(-c//4 for c in y)
found = None
for a in As:
    for b in Bs:
        if all(Cico(a, b, x) in I for x in img):
            found = (a, b); break
    if found: break
a, b = found
print('a =', a, ' b =', b, ' order a', [n for n in range(1,31) if power(a,n)==one][0], ' order b', [n for n in range(1,31) if power(b,n)==one][0])
# orbits
seen = set(); orbits = []
for x in img:
    if x in seen: continue
    orb = [x]; y = Cico(a, b, x)
    while y != x: orb.append(y); y = Cico(a, b, y)
    orbits.append(orb); seen |= set(orb)
print('orbit sizes', [len(o) for o in orbits])
# C on Z^8 in the row coordinates: M v = unfold(C(foldIco v))/2
M = matrix(QQ, 8, 8, lambda i, j: 0)
for j in range(8):
    e = [0]*8; e[j] = 1
    y = mul(mul(a, foldIco(e)), b)
    col = [-QQ(c)/4 for c in y]
    # unfold is linear: unfold(x) = 2 v
    u = unfold(col)
    for i in range(8): M[i, j] = QQ(u[i])/2
print('M (row coords):'); print(M)
print('M^30 = 1', M^30 == 1, ' M^15 = -1', M^15 == -1, ' charpoly', M.charpoly())
# simple roots: find a base: pick generic linear functional, positive roots, simple = indecomposable
f = vector([1, 2.1, 3.3, 4.7, 5.9, 7.3, 8.1, 9.7])
pos = [vector(v) for v in roots if vector(v) * f > 0]
posset = set(tuple(v) for v in pos)
simple = [v for v in pos if not any(tuple(v - w) in posset for w in pos)]
print('simple count', len(simple))
S = matrix(ZZ, [list(v) for v in simple]).transpose()  # columns = simple roots (doubled coords)
Cs = S.inverse() * M * S
print('C in simple coords integral:', all(c in ZZ for c in Cs.list()))
print(Cs)
G = Cs^6 + Cs^24
print('G'); print(G); print('G^2+G-1 = 0', G^2 + G - 1 == 0)
json.dump({'a': [int(c) for c in a], 'b': [int(c) for c in b], 'M4': [[int(4*c) for c in r] for r in M.rows()]}, open('scratch_petrie/found.json', 'w'))
