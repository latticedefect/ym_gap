"""Design data for YMGap/G2Group.lean (2026-11-19).

G2 = Aut(O) acting on Im O = R^7.  Octonion table: lines {i, i+1, i+3} mod 7 with e_i e_{i+1} = e_{i+3}.
Computes: the structure constants, a check that the table is an octonion algebra, the derivation equations
(7 relations, one per point), the 14-dimensional derivation algebra, a Cartan subalgebra at the point 6 (the unit
ell), a root-adapted integer basis, the bracket table the simplicity proof needs, and the commutation certificate
for "no centre".

Run:  . research_tools/env.sh && python3 ym_gap/scratch_g2/g2_design.py
"""
import itertools, random
import sympy as sp

N = 7
lines = [(i % 7, (i + 1) % 7, (i + 3) % 7) for i in range(7)]
eps = {}
for (a, b, c) in lines:
    for (x, y, z), s in [((a, b, c), 1), ((b, c, a), 1), ((c, a, b), 1),
                         ((b, a, c), -1), ((a, c, b), -1), ((c, b, a), -1)]:
        eps[(x, y, z)] = s
E = lambda a, b, c: eps.get((a, b, c), 0)

# --- octonion check: |xy|^2 = |x|^2 |y|^2 on random integer octonions (index 0 = real unit, 1..7 = e_0..e_6)
def omul(x, y):
    z = [0] * 8
    z[0] += x[0] * y[0]
    for a in range(7):
        z[a + 1] += x[0] * y[a + 1] + x[a + 1] * y[0]
        z[0] -= x[a + 1] * y[a + 1]
    for a in range(7):
        for b in range(7):
            for c in range(7):
                z[c + 1] += E(a, b, c) * x[a + 1] * y[b + 1]
    return z
nrm = lambda x: sum(t * t for t in x)
random.seed(1)
for _ in range(200):
    x = [random.randint(-5, 5) for _ in range(8)]
    y = [random.randint(-5, 5) for _ in range(8)]
    assert nrm(omul(x, y)) == nrm(x) * nrm(y)
print("octonion table: normed (200 random checks)")

# --- matrices
def R(u, v):
    M = sp.zeros(7, 7); M[u, v] = 1; M[v, u] = -1; return M

def der_forms(X):
    """phi(Xe_a,e_b,e_c)+phi(e_a,Xe_b,e_c)+phi(e_a,e_b,Xe_c) for all a,b,c (X acts on columns: (Xe_a)_q = X[q,a])."""
    out = {}
    for a, b, c in itertools.product(range(7), repeat=3):
        s = sum(E(q, b, c) * X[q, a] + E(a, q, c) * X[q, b] + E(a, b, q) * X[q, c] for q in range(7))
        out[(a, b, c)] = sp.expand(s)
    return out

# general skew X
xs = {(u, v): sp.Symbol(f"x{u}{v}") for u in range(7) for v in range(u + 1, 7)}
X = sp.zeros(7, 7)
for (u, v), s in xs.items():
    X[u, v] = s; X[v, u] = -s
forms = der_forms(X)
eqs = [f for f in forms.values() if f != 0]
M = sp.Matrix([[sp.diff(f, s) for s in xs.values()] for f in eqs])
print("rank of derivation equations:", M.rank(), "(expect 7, so dim Der = 14)")

# --- pairs at each point: (u, v) with e_u e_v = e_p
pairs = {}
for p in range(7):
    pairs[p] = sorted([(u, v) for u in range(7) for v in range(7) if u < v and abs(E(u, v, p)) == 1])
    pairs[p] = [(u, v) if E(u, v, p) == 1 else (v, u) for (u, v) in pairs[p]]
for p in range(7):
    print("point", p, "pairs (u,v) with e_u e_v = e_p:", pairs[p])

# relations: for each point, which triple gives sum of the three entries?
for p in range(7):
    (u1, v1), (u2, v2), (u3, v3) = pairs[p]
    target = xs[tuple(sorted((u1, v1)))] * (1 if u1 < v1 else -1) + \
             xs[tuple(sorted((u2, v2)))] * (1 if u2 < v2 else -1) + \
             xs[tuple(sorted((u3, v3)))] * (1 if u3 < v3 else -1)
    hits = [k for k, f in forms.items() if f != 0 and sp.simplify(f - target) == 0 or sp.simplify(f + target) == 0 and f != 0]
    print("point", p, "relation X[u1,v1]+X[u2,v2]+X[u3,v3] = 0 is the form at", hits[:3])

# check: a R1 + b R2 + c R3 derivation iff a+b+c = 0
a, b, c = sp.symbols("a b c")
for p in range(7):
    (u1, v1), (u2, v2), (u3, v3) = pairs[p]
    D = a * R(u1, v1) + b * R(u2, v2) + c * R(u3, v3)
    fs = set(sp.factor(f) for f in der_forms(D).values() if f != 0)
    assert all(sp.simplify(f.subs(c, -a - b)) == 0 for f in fs), (p, fs)
print("a R1 + b R2 + c R3 is a derivation iff a + b + c = 0 (all seven points)")

# --- Cartan at p = 6
p0 = 6
(u1, v1), (u2, v2), (u3, v3) = pairs[p0]
H1 = R(u1, v1) - R(u2, v2)
H2 = R(u2, v2) - R(u3, v3)
br = lambda A, B: A * B - B * A
assert br(H1, H2) == sp.zeros(7, 7)

# g2 basis: T_p's
basis = []
for p in range(7):
    (s1, t1), (s2, t2), (s3, t3) = pairs[p]
    basis.append(R(s1, t1) - R(s2, t2)); basis.append(R(s2, t2) - R(s3, t3))
def coords(Y):
    """coordinates of Y in `basis` (solve)"""
    A = sp.Matrix([[B[i, j] for B in basis] for i in range(7) for j in range(7)])
    y = sp.Matrix([Y[i, j] for i in range(7) for j in range(7)])
    sol = A.solve_least_squares(y)
    assert A * sol == y, "not in g2"
    return sol
for B1 in basis:
    for B2 in basis:
        coords(br(B1, B2))
print("g2 closed under the bracket")

adH1 = sp.Matrix.hstack(*[coords(br(H1, B)) for B in basis])
adH2 = sp.Matrix.hstack(*[coords(br(H2, B)) for B in basis])
# joint eigen-planes of adH1^2, adH2^2, ad(H1+H2)^2 (the last splits the roots (1,1) and (1,-1))
H3 = H1 + H2
adH3 = adH1 + adH2
S1, S2, S3 = adH1 ** 2, adH2 ** 2, adH3 ** 2
pairs_ev = {}
for l1, _, v1 in S1.eigenvects():
    for l2, _, v2 in S2.eigenvects():
        for l3, _, v3 in S3.eigenvects():
            A1, A2, A3 = sp.Matrix.hstack(*v1), sp.Matrix.hstack(*v2), sp.Matrix.hstack(*v3)
            n1, n2 = A1.shape[1], A2.shape[1]
            K = sp.Matrix.hstack(A1, -A2, sp.zeros(14, A3.shape[1]))
            K2 = sp.Matrix.hstack(A1, sp.zeros(14, n2), -A3)
            ns = sp.Matrix.vstack(K, K2).nullspace()
            if ns:
                pairs_ev[(l1, l2, l3)] = [A1 * v[:n1, :] for v in ns]
for k, v in pairs_ev.items():
    print("eigenvalues of (adH1^2, adH2^2, adH3^2):", k, "dim", len(v))

def mat(cvec):
    Y = sp.zeros(7, 7)
    for k, B in enumerate(basis):
        Y += cvec[k] * B
    return Y

roots = []
for (l1, l2, l3), vs in pairs_ev.items():
    if l1 == 0 and l2 == 0 and l3 == 0:
        continue
    al1, al2, al3 = sp.sqrt(-l1), sp.sqrt(-l2), sp.sqrt(-l3)
    Emat = mat(vs[0])
    # normalise to integers
    den = sp.ilcm(*[sp.fraction(sp.nsimplify(x))[1] for x in Emat])
    Emat = Emat * den
    g = sp.igcd(*[int(x) for x in Emat if x != 0])
    Emat = Emat / g
    Hgen = H1 if al1 != 0 else (H2 if al2 != 0 else H3)
    alg = al1 if al1 != 0 else (al2 if al2 != 0 else al3)
    Fmat = br(Hgen, Emat) / alg
    # signs of alpha(H1), alpha(H2) relative to F
    s1 = br(H1, Emat); s2 = br(H2, Emat)
    c1 = sp.nsimplify([s1[i, j] / Fmat[i, j] for i in range(7) for j in range(7) if Fmat[i, j] != 0][0]) if s1 != sp.zeros(7, 7) else 0
    c2 = sp.nsimplify([s2[i, j] / Fmat[i, j] for i in range(7) for j in range(7) if Fmat[i, j] != 0][0]) if s2 != sp.zeros(7, 7) else 0
    assert br(H1, Emat) == c1 * Fmat and br(H2, Emat) == c2 * Fmat
    assert br(H1, Fmat) == -c1 * Emat and br(H2, Fmat) == -c2 * Emat
    EF = br(Emat, Fmat)
    # express in H1, H2
    h1, h2 = sp.symbols("h1 h2")
    sol = sp.solve(list(EF - h1 * H1 - h2 * H2), [h1, h2], dict=True)
    roots.append((c1, c2, Emat, Fmat, sol))

def show(Mx):
    return [(i, j, Mx[i, j]) for i in range(7) for j in range(7) if Mx[i, j] != 0 and i < j]

print()
print("H1 =", show(H1)); print("H2 =", show(H2))
for (c1, c2, Em, Fm, sol) in roots:
    print("root (alpha(H1), alpha(H2)) =", (c1, c2))
    print("   E =", show(Em)); print("   F =", show(Fm)); print("   [E,F] =", sol)

# --- orthogonality / coordinates: trace form
tr = lambda A, B: -(A * B).trace()
allb = [H1, H2] + [m for r in roots for m in (r[2], r[3])]
G = sp.Matrix(14, 14, lambda i, j: tr(allb[i], allb[j]))
print("\nGram matrix of (H1,H2,E1,F1,...) under -tr:\n", G)
