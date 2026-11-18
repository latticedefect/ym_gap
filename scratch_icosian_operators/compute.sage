# The icosian half-steps as operators on the representations of SU(2): the Sage side of
# YMGap/IcosianOperators.lean.  Run from ym_gap/:  sage scratch_icosian_operators/compute.sage
# Units: exactly H4Fold.units600 (E8Names rows -> roots -> foldIco -> A = 16 -> halved), in that order.
import json, itertools
B = json.load(open('scratch_e8_appendix/appendix_b.json'))
def toV(r): return [int(round(2*x)) for x in r['e8']]
def foldIco(v):
    return (2*v[4], v[2]+v[6]-(v[1]-v[5]), v[1]+v[5]-(v[3]-v[7]), v[3]+v[7]-(v[2]-v[6]),
            v[0]-v[4], v[1]-v[5], v[3]-v[7], v[2]-v[6])
def A_(x): return sum(t*t for t in x)
def B_(x): return sum(2*x[k]*x[k+4] + x[k+4]^2 for k in range(4))
rows = [toV(r) for r in B]
roots = [v for v in rows if sum(t*t for t in v) == 8]
big = [foldIco(v) for v in roots if A_(foldIco(v)) == 16]
assert len(big) == 120 and all(c % 2 == 0 for x in big for c in x)
units = [tuple(c//2 for c in x) for x in big]
assert all(A_(u) == 4 and B_(u) == 0 for u in units)
# quaternion product over Z[phi] (E8Block.Ico.mul)
gA = lambda a, b, c, d: a*c + b*d
gB = lambda a, b, c, d: a*d + b*c + b*d
def mul(al, x):
    p = lambda i: (al[i], al[i+4]); q = lambda i: (x[i], x[i+4])
    def comb(f, terms): return sum(s*f(*p(i), *q(j)) for s, i, j in terms)
    t0 = [(1,0,0),(-1,1,1),(-1,2,2),(-1,3,3)]; t1 = [(1,0,1),(1,1,0),(1,2,3),(-1,3,2)]
    t2 = [(1,0,2),(-1,1,3),(1,2,0),(1,3,1)]; t3 = [(1,0,3),(1,1,2),(-1,2,1),(1,3,0)]
    return tuple([comb(gA, t) for t in (t0, t1, t2, t3)] + [comb(gB, t) for t in (t0, t1, t2, t3)])
U = set(units)
closed = all(tuple(c//2 for c in mul(u, v)) in U and all(c % 2 == 0 for c in mul(u, v)) for u in units for v in units)
print('units closed under the product (halved):', closed)
# the doubled icosian ring 2I = Z-span of the doubled units
M = matrix(ZZ, [list(u) for u in units]).change_ring(ZZ)
L = M.row_module(ZZ)
Lb = matrix(ZZ, L.basis())
print('rank', Lb.rank(), 'index in Z^8:', abs(Lb.det()))
def in2I(x): return vector(ZZ, x) in L
K.<s> = QuadraticField(5); phi = (1+s)/2; psi = (1-s)/2
def enum(Aa, Bb):
    # doubled icosians x in 2I with A = Aa, B = Bb (reduced norm 4*pi, pi = (Aa + Bb phi)/4)
    pp = RR(Aa + Bb*phi.n()); pq = RR(Aa + Bb*psi.n())
    cand = [(a, b) for b in range(-8, 9) for a in range(-12, 13)
            if (a + b*phi.n())^2 <= pp + 1e-9 and (a + b*psi.n())^2 <= pq + 1e-9]
    out = []
    def rec(k, acc, sa, sb):
        if sa > Aa: return
        if k == 4:
            if sa == Aa and sb == Bb:
                x = (acc[0][0], acc[1][0], acc[2][0], acc[3][0], acc[0][1], acc[1][1], acc[2][1], acc[3][1])
                if in2I(x): out.append(x)
            return
        for (a, b) in cand:
            rec(k+1, acc + [(a, b)], sa + a*a + b*b, sb + 2*a*b + b*b)
    rec(0, [], 0, 0)
    return out
primes = {'2': (8, 0), 'phi_sqrt5': (8, 4), '3+phi': (12, 4)}
sets = {'1': units}
for name, (Aa, Bb) in primes.items():
    xs = enum(Aa, Bb); sets[name] = xs
    print('norm', name, ':', len(xs), 'doubled icosians')
# representation: x0 + x1 i + x2 j + x3 k -> [[x0 + x1 I, x2 + x3 I], [-x2 + x3 I, x0 - x1 I]] over Q(sqrt5, i)
F.<I> = K.extension(x^2 + 1)
def coord(x, k): return F(x[k] + x[k+4]*phi)
def mat2(x):
    x0, x1, x2, x3 = [coord(x, k) for k in range(4)]
    return matrix(F, [[x0 + x1*I, x2 + x3*I], [-x2 + x3*I, x0 - x1*I]])
R.<X, Y> = F[]
def symmat(n, x):
    m = mat2(x)
    cols = []
    for k in range(n + 1):
        f = (m[0,0]*X + m[1,0]*Y)^(n - k) * (m[0,1]*X + m[1,1]*Y)^k
        cols.append([f.monomial_coefficient(X^(n - i)*Y^i) for i in range(n + 1)])
    return matrix(F, cols).T
res = {}
tvals = {}
for n in range(1, 13):
    S = {nm: sum(symmat(n, x) for x in xs) for nm, xs in sets.items()}
    zero = {nm: S[nm] == 0 for nm in S}
    print('n =', n, 'zero:', zero)
    res['zero_n%d' % n] = zero
    if n == 12:
        P = S['1']
        c = 2^12*120
        res['units_projection_12'] = bool(P*P == c*P); res['units_trace_12'] = str(P.trace()/c)
        for nm in primes:
            T = S[nm]
            # T = t * P ?
            idx = next((i, j) for i in range(13) for j in range(13) if P[i, j] != 0)
            t = T[idx]/P[idx]
            tvals[nm] = t; res['hecke_12_' + nm] = str(t); res['hecke_12_' + nm + '_is_multiple'] = bool(T == t*P)
            print('  n = 12, norm', nm, ': T =', t, '* P ?', T == t*P)
# representatives modulo the units (x ~ u x / 2), and certificates that they lie in 2I
def half(x): assert all(c % 2 == 0 for c in x); return tuple(c//2 for c in x)
basis = None
for comb in itertools.combinations(range(120), 8):
    Mb = matrix(ZZ, [units[i] for i in comb])
    if Mb.rank() == 8 and abs(Mb.det()) == abs(Lb.det()):
        basis = list(comb); break
Mb = matrix(ZZ, [units[i] for i in basis])
reps, cert = {}, {}
for name in primes:
    xs = sets[name]; left = set(xs); rs = []
    while left:
        x = min(left); rs.append(x)
        orb = {half(mul(u, x)) for u in units}
        assert orb <= set(xs) and len(orb) == 120
        left -= orb
    reps[name] = rs
    cert[name] = [[int(c) for c in Mb.solve_left(vector(ZZ, x))] for x in rs]
    assert all(vector(ZZ, c)*Mb == vector(ZZ, x) for c, x in zip(cert[name], rs))
    assert sorted(half(mul(u, x)) for x in rs for u in units) == sorted(xs)
    print('norm', name, ':', len(rs), 'representatives')
# Ramanujan at spin 6: t / pi_par^6 against 2 sqrt(N pi), in both embeddings
pis = {'2': K(2), 'phi_sqrt5': 2 + phi, '3+phi': 3 + phi}
ram = {}
for name, pi in pis.items():
    co = tvals[name].list(); assert co[1] == 0; t = K(co[0])
    Np = pi.norm()
    c = 4*Np*pi^12 - t^2
    ram[name] = dict(t=str(t), Npi=int(Np), c=str(c), c_phi=[int(2*c[0] + c[1]) - int(c[1]), int(c[1]) * 2] if False else [str(c)],
                     emb=[float(e(c)) for e in K.real_embeddings()], c_in_phi_basis=[str(c[0] - c[1]), str(2*c[1])], t_in_phi_basis=[str(t[0] - t[1]), str(2*t[1])],
                     ratio=[float(abs(e1)/abs(e2)^6) for e1, e2 in zip([e(t) for e in K.real_embeddings()], [e(pi) for e in K.real_embeddings()])],
                     bound=float(2*sqrt(Np)))
    print('Ramanujan', name, ram[name])
def J(o):
    if isinstance(o, dict): return {str(k): J(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)): return [J(v) for v in o]
    if isinstance(o, (bool, str, float)) or o is None: return o
    return int(o)
json.dump(J(dict(res, units=units, counts={k: len(v) for k, v in sets.items()}, closed=closed, basis=basis,
                 reps=reps, cert=cert, ramanujan=ram)), open('scratch_icosian_operators/compute.json', 'w'), indent=1)
json.dump(J(sets), open('scratch_icosian_operators/halfsteps.json', 'w'))
