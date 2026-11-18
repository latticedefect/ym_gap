# Compare the thesis's Elser–Sloane matrix R (Ch 4 §4.5.2b, eq. elser-sloane-rotation-matrix) with Moxness's
# fold, eq. (1) of E8toH4fold.pdf, rows 1–4 (= the thesis's Pi of receipt 56 = ym_gap H4Fold.fold top block).
# Question left open by the thesis (§4.5.2b, review item 8): is there a symmetry g of the E8 lattice with
# g(row plane of Pi) = row plane of R or of Rbar?  Exact arithmetic over Q(sqrt5).
# Run from ym_gap/:  sage scratch_fold_compare/compare.sage
import itertools, json
K.<s> = QuadraticField(5)
phi = (1 + s)/2
vphi = phi - 1                      # Moxness's small phi = 1/phi
sig = K.hom([-s])
R = matrix(K, [[1, phi, 0, -1, phi, 0, 0, 0],
               [phi, 0, 1, phi, 0, -1, 0, 0],
               [0, 1, phi, 0, -1, phi, 0, 0],
               [0, 0, 0, 0, 0, 0, phi^2, 1/phi]])
Rb = R.apply_map(sig)
Pi = matrix(K, [[phi, 0, 0, 0, vphi^2, 0, 0, 0],
                [0, vphi, 1, 0, 0, -vphi, 1, 0],
                [0, 1, 0, vphi, 0, 1, 0, -vphi],
                [0, 0, vphi, 1, 0, 0, -vphi, 1]])
Pib = Pi.apply_map(sig)
def proj(X):
    c = (X*X.T)[0, 0]; assert X*X.T == c*identity_matrix(K, 4); return X.T*X/c
P = {'R': proj(R), 'Rbar': proj(Rb), 'Pi': proj(Pi), 'Pibar': proj(Pib)}
I8 = identity_matrix(K, 8)
assert P['R'] + P['Rbar'] == I8 and P['Pi'] + P['Pibar'] == I8
out = {}
out['same_plane_Pi_Rbar'] = bool(P['Pi'] == P['Rbar']); out['rank_Pi_minus_Rbar'] = int((P['Pi'] - P['Rbar']).rank())
out['same_plane_Pi_R'] = bool(P['Pi'] == P['R']); out['rank_Pi_minus_R'] = int((P['Pi'] - P['R']).rank())
# roots (SRE even form, as the appendix and the thesis)
roots = []
for i, j in itertools.combinations(range(8), 2):
    for a, b in itertools.product((1, -1), repeat=2):
        v = [0]*8; v[i], v[j] = a, b; roots.append(vector(QQ, v))
for sg in itertools.product((1, -1), repeat=8):
    if sg.count(-1) % 2 == 0: roots.append(vector(QQ, [x/2 for x in sg]))
assert len(roots) == 240
srm = [[2,-2,0,0,0,0,0,0],[0,2,-2,0,0,0,0,0],[0,0,2,-2,0,0,0,0],[0,0,0,2,-2,0,0,0],[-1]*8,
       [0,0,0,0,0,2,2,0],[0,0,0,0,2,-2,0,0],[0,0,0,0,0,2,-2,0]]
simple = [vector(QQ, r)/2 for r in srm]
A = matrix(QQ, simple)
C = A*A.T
order = [0]                           # a connected order of the Dynkin diagram, by breadth-first search
while len(order) < 8:
    order.append(min(b for b in range(8) if b not in order and any(C[a, b] != 0 for a in order)))
print('Cartan matrix:'); print(C); print('order', order)
assert all(any(C[order[k], order[m]] != 0 for m in range(k)) for k in range(1, 8))
def search(src, dst, want_all=False):
    Ps, Pd = P[src], P[dst]
    Gs = A*Ps*A.T                       # projected Gram of the simple roots under the source plane
    rootsK = [vector(K, r) for r in roots]
    Gd_cache = {}
    sols = []
    def gd(i, j):
        if (i, j) not in Gd_cache: Gd_cache[(i, j)] = rootsK[i]*Pd*rootsK[j]
        return Gd_cache[(i, j)]
    def rec(k, img):
        if k == 8:
            sols.append(dict(img)); return not want_all
        a = order[k]
        for r in range(240):
            if r in img.values(): continue
            if roots[r]*roots[r] != C[a, a] or gd(r, r) != Gs[a, a]: continue
            if all(roots[r]*roots[img[b]] == C[a, b] and gd(r, img[b]) == Gs[a, b] for b in img):
                img[a] = r
                if rec(k + 1, img): return True
                del img[a]
        return False
    rec(0, {})
    return sols
res = {}
for dst in ('Rbar', 'R'):
    sols = search('Pi', dst, want_all=True)
    res[dst] = len(sols)
    print('Pi ->', dst, ':', len(sols), 'lattice symmetries carry the plane of Pi to that of', dst)
    if sols:
        # g: simple root a -> root sols[0][a];  g = B^T (A^T)^{-1} as a map on column vectors, here as matrix on rows
        best = None
        for sol in sols:
            B = matrix(QQ, [roots[sol[a]] for a in range(8)])
            g = (A.inverse()*B).T          # g * simple[a] = roots[sol[a]] (column convention)
            assert all(g*simple[a] == roots[sol[a]] for a in range(8))
            nz = sum(1 for x in g.list() if x != 0)
            if best is None or nz < best[0]: best = (nz, g)
        out['g_' + dst] = [[str(x) for x in row] for row in best[1].rows()]
        out['g_' + dst + '_nonzeros'] = int(best[0])
        g = best[1]
        X = R if dst == 'R' else Rb
        gK = g.change_ring(K)
        assert gK.T*gK == I8
        U = X*gK*Pi.T/((Pi*Pi.T)[0, 0])   # X g = U Pi
        assert X*gK == U*Pi, 'X g = U Pi fails'
        out['U_' + dst] = [[str(x) for x in row] for row in U.rows()]
        out['UUt_' + dst] = str((U*U.T)[0, 0]); assert U*U.T == (U*U.T)[0, 0]*identity_matrix(K, 4)
        print('  simplest g (', best[0], 'nonzero entries):'); print(g)
        print('  U with X g = U Pi:'); print(U); print('  U U^T =', (U*U.T)[0, 0], '* I')
out['counts'] = res
json.dump(out, open('scratch_fold_compare/compare.json', 'w'), indent=1)
print(json.dumps({k: v for k, v in out.items() if not k.startswith(('g_', 'U_'))}, indent=1))

# ---- second part: the Galois partner as a lattice symmetry, and the exchange of the two shells
def simplest(src, dst):
    sols = search(src, dst, want_all=True)
    best = None
    for sol in sols:
        B = matrix(QQ, [roots[sol[a]] for a in range(8)])
        g = (A.inverse()*B).T
        nz = sum(1 for x in g.list() if x != 0)
        if best is None or nz < best[0]: best = (nz, g)
    return len(sols), best
more = {}
for src, dst in (('R', 'Rbar'), ('Pi', 'Pibar')):
    n, (nz, h) = simplest(src, dst)
    hK = h.change_ring(K)
    assert hK*P[src]*hK.T == P[dst]
    X = R if src == 'R' else Pi
    # shells of the source map: does h exchange them?
    sh = lambda v: (X*vector(K, v)).dot_product(X*vector(K, v))
    vals = sorted(set(sh(r) for r in roots), key=lambda z: float(AA(z)))
    swap = all(sh(h*r) != sh(r) for r in roots)
    minus = sum(1 for x in h.list() if x < 0)
    more[src + '->' + dst] = dict(count=n, nonzeros=int(nz), negative_entries=int(minus),
                                  exchanges_the_two_shells=bool(swap), h=[[str(x) for x in row] for row in h.rows()])
    print(src, '->', dst, ':', n, 'symmetries; simplest has', nz, 'nonzero entries,', minus, 'negative; exchanges shells:', swap)
    print(h)
# the signed-permutation pairing R g = phi S Pi, read entrywise: R[i,j] = s_i t_j phi Pi[tau i, pi j]
g = matrix(QQ, [[QQ(x) for x in row] for row in out['g_R']])
U = matrix(K, [[K(x) for x in row] for row in [[0,-1,0,0],[0,0,-1,0],[0,0,0,-1],[1,0,0,0]]])*phi
assert R*g.change_ring(K) == U*Pi
assert Rb*g.change_ring(K) == U.apply_map(sig)*Pib
more['R_g_eq_phi_S_Pi'] = True; more['Rbar_g_eq_psi_S_Pibar'] = True
json.dump(dict(out, **more), open('scratch_fold_compare/compare.json', 'w'), indent=1)
