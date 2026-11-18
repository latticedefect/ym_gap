"""scratch_lmfdb/newform_levels.sage — the L-functions of the class walk, level by level: 11, 13, 23, 167.

Tom, 2026-11-17: "Yes, level 167" (extend the model page `dag/viewer/lfun.html` to the L-functions of degree 2);
"also see how it changes level to level and then 13".

The walk on the lattice classes at a prime level `N` (ym_gap `LatticeClasses`, `Level23`, `Level167Curves`) has `h`
classes; off the constants its common eigenvectors are the newforms of weight 2 and level `N`, with the Hecke
eigenvalue `a_l` at the half-steps of norm `l`. Level by level:

    level 11:  2 classes, one newform (11.2.a.a)
    level 13:  1 class, no newform: the constants are everything
    level 23:  3 classes, one newform of dimension 2 (23.2.a.a)
    level 167: 15 classes, newforms of dimension 2 and 12 (167.2.a.a, 167.2.a.b)

`scratch_lmfdb/model.sage` (the other run) builds the eigenvalues at 167 from the walk's tables at the primes up to
131 and matches LMFDB there. The tables are slow beyond that, so this script takes the same eigenvalues from Sage's
modular symbols, where they are cheap. For each level:

  1. the number of classes (Sage's `BrandtModule(N).dimension()`) and the newform orbits;
  2. `a_p` for every prime `p <= 20000`, for each real embedding; the sign `a_N`;
  3. control: the characteristic polynomial of `a_p` on each orbit against LMFDB's at the 25 primes below 100
     (`hecke_11_23.json`, `hecke_167.json`), exactly;
  4. the local pairs: `a_p / (2 sqrt p)` at every good prime (the bound of Ramanujan is `|.| <= 1`);
  5. the zeros of each L-function up to height 32 with PARI (`lfunzeros`), from the coefficients `a_n`, n <= 6000;
     control: LMFDB lists ten zeros of each (`newform_zeros.json`); they are compared.

LMFDB data is trusted, not re-derived. Run from ym_gap (one core, about twenty seconds):
    sage scratch_lmfdb/newform_levels.sage > scratch_lmfdb/newform_levels_receipt.txt
It writes scratch_lmfdb/newform_levels_ap.json and leaves newform_levels.sage.py (delete it).
"""
import json, time

t0 = time.time()
LEVELS = [11, 13, 23, 167]
PMAX = 20000                    # eigenvalues at the primes up to here
NA = 6000                       # coefficients a_n given to PARI
HEIGHT = 32                     # zeros up to this height
RRR = RealField(128)
lm = json.load(open('scratch_lmfdb/newform_zeros.json'))
h1123 = json.load(open('scratch_lmfdb/hecke_11_23.json'))
h167 = json.load(open('scratch_lmfdb/hecke_167.json'))
Rx = PolynomialRing(QQ, 'x'); x = Rx.gen()
primes_ = prime_range(PMAX + 1)
ip = {p: i for i, p in enumerate(primes_)}
pari.set_real_precision(30)
spf = list(range(NA + 1))
for i in range(2, int(NA ** 0.5) + 1):
    if spf[i] == i:
        for j in range(i * i, NA + 1, i):
            if spf[j] == j:
                spf[j] = i

def lmfdb_charpoly(N, orbit, p):
    fac = h167['charpolys'][orbit][str(p)] if N == 167 else h1123['charpolys']['%d.2.a.%s' % (N, orbit)][str(p)]
    f = Rx(1)
    for coeffs, mult in fac:
        f *= Rx([int(c) for c in coeffs]) ** int(mult)
    return f

print("The L-functions of the class walk, level by level: sage scratch_lmfdb/newform_levels.sage, run 2026-11-17.")
print("LMFDB data: hecke_11_23.json, hecke_167.json, newform_zeros.json (trusted, not re-derived).")
out_levels = []
tot_agree = 0; tot_values = 0; tot_inside = 0; worst_all = (RRR(0), None, None); worst_zero = RRR(0); tot_lm = 0
for N in LEVELS:
    classes = int(BrandtModule(N).dimension())
    M = ModularSymbols(N, 2, sign=1).cuspidal_submodule()
    D = sorted(M.decomposition(), key=lambda A: A.dimension()) if M.dimension() > 0 else []
    print()
    print("==== level %d: %d classes; cuspidal dimension %d; newform orbits of dimensions %s ====" % (
        N, classes, M.dimension(), [A.dimension() for A in D]))
    assert classes == M.dimension() + 1
    good = [p for p in primes_ if p != N]
    if not D:
        print("   one class: no newform, no L-function. The half-step sum of the constants is p + 1 at every prime (the vacuum).")
        out_levels.append({'level': int(N), 'classes': classes, 'primes': [int(p) for p in good], 'rows': []})
        continue
    rows = []; agree = 0
    for A, orbit in zip(D, 'ab'):
        d = A.dimension()
        E, v = A.compact_system_of_eigenvalues(primes_, names='c')
        K = v.base_ring()
        aK = lambda p: (E.row(ip[p]) * v)                       # a_p in the Hecke field of the orbit
        for p in prime_range(100):
            f = Rx(aK(p).charpoly('x'))
            f = f ** (d // f.degree())                           # the characteristic polynomial on the orbit
            assert f == lmfdb_charpoly(N, orbit, p), (N, orbit, p)
            agree += 1
        eps = aK(N)
        assert eps in (1, -1)
        eps = int(eps)
        Er = E.change_ring(RRR)
        embs = K.embeddings(RRR) if d > 1 else [lambda z: RRR(z)]
        for emb in embs:
            ve = vector(RRR, [emb(z) for z in v])
            rows.append({'orbit': orbit, 'eps': eps, 'ap': Er * ve})
    tot_agree += agree
    print("   a_p at the %d primes up to %d for %d embeddings; the sign a_%d (the flip of the classes): %s" % (
        len(primes_), PMAX, len(rows), N, sorted(set((r['orbit'], r['eps']) for r in rows))))
    print("   the characteristic polynomial of a_p on each orbit against LMFDB, p < 100: equal, exactly, %d of %d" % (agree, 25 * len(D)))
    # match each embedding to its LMFDB L-function by a_2
    used = set()
    for r in rows:
        a2 = r['ap'][ip[2]]
        best = min((abs(a2 - RRR(z['a2'])), z['label']) for z in lm['rows'] if z['level'] == N)
        assert best[0] < 1e-8 and best[1] not in used, best
        used.add(best[1])
        z = [q for q in lm['rows'] if q['label'] == best[1]][0]
        assert z['sign'] == r['eps'] and (z['ov'] == 1) == (r['eps'] == -1)
        r.update(label=best[1], rank=int(z['ov']), lmfdb=z['zeros'])
    rows.sort(key=lambda r: (len(r['label']), r['label']))
    # the local pairs
    print("   L-function            a_2         sign   largest |a_p|/(2 sqrt p)   at p     mean (a_p^2/p)   mean (a_p^2/p)^2   check of f.e. (bits)   zeros to %d   LMFDB lists   largest difference" % HEIGHT)
    for r in rows:
        ap = r['ap']
        xs = [ap[ip[p]] / (2 * RRR(p).sqrt()) for p in good]
        m = max((abs(xv), p) for xv, p in zip(xs, good))
        worst_all = max(worst_all, (m[0], m[1], r['label']))
        r['x'] = xs; r['nearest'] = (float(m[0]), int(m[1]))
        tot_values += len(xs); tot_inside += sum(1 for xv in xs if abs(xv) <= 1)
        m2 = sum((2 * xv) ** 2 for xv in xs) / len(xs)
        m4 = sum((2 * xv) ** 4 for xv in xs) / len(xs)
        r['moments'] = [float(m2), float(m4)]
        # the zeros with PARI
        an = [RRR(0), RRR(1)] + [None] * (NA - 1)
        for n in range(2, NA + 1):
            p = spf[n]; mm = n; e = 0
            while mm % p == 0:
                mm //= p; e += 1
            if p == N:
                pw = ap[ip[p]] ** e
            else:
                a, b = RRR(1), ap[ip[p]]
                for _ in range(e - 1):
                    a, b = b, ap[ip[p]] * b - p * a
                pw = b
            an[n] = pw * an[mm]
        L = pari.lfuncreate(pari([pari(an[1:]), 0, [0, 1], 2, N, r['eps']]))
        fe = int(pari.lfuncheckfeq(L))
        zs = [RRR(zz) for zz in pari.lfunzeros(L, HEIGHT)]
        zs = [zz for zz in zs if zz > 1e-6]                      # the zero at the centre is counted through the sign
        dif = max(abs(a - RRR(b)) for a, b in zip(zs, r['lmfdb']))
        assert len(zs) >= len(r['lmfdb']) and dif < 1e-8 and fe < -60, (r['label'], dif, fe)
        worst_zero = max(worst_zero, dif); tot_lm += len(r['lmfdb'])
        r['zeros'] = zs
        print("   %-20s  %+.6f   %+d     %.6f                   %-6d   %.4f           %.4f             %4d                   %3d          %2d            %.1e" % (
            r['label'], ap[ip[2]], r['eps'], m[0], m[1], m2, m4, fe, len(zs), len(r['lmfdb']), dif))
    out_levels.append({'level': int(N), 'classes': classes, 'primes': [int(p) for p in good],
                       'rows': [{'label': r['label'], 'orbit': r['orbit'], 'a2': float(r['ap'][ip[2]]), 'sign': int(r['eps']),
                                 'rank': int(r['rank']), 'moments': r['moments'], 'nearest': r['nearest'],
                                 'lmfdb': int(len(r['lmfdb'])), 'zeros': [float('%.10f' % zz) for zz in r['zeros']],
                                 'x': [float('%.6f' % xv) for xv in r['x']]} for r in rows]})

print()
print("==== all levels ====")
print("   the characteristic polynomials agree with LMFDB: %d of %d" % (tot_agree, 25 * 4))
print("   local pairs: %d values, inside the bound: %d; the nearest approach is %.6f of the bound, at p = %d (%s)" % (
    tot_values, tot_inside, worst_all[0], worst_all[1], worst_all[2]))
print("   (for comparison, the second and fourth moments of the Sato-Tate law are 1 and 2)")
print("   every zero LMFDB lists is found: largest difference over the %d zeros: %.1e" % (tot_lm, worst_zero))
out = {'source': 'sage scratch_lmfdb/newform_levels.sage (%s: modular symbols; PARI lfunzeros)' % version().split(',')[0],
       'note': 'For each level: classes = the number of lattice classes (BrandtModule(N).dimension()); primes = the good primes up to 20000 (the level left out). For each L-function: x = a_p / (2 sqrt p) at those primes (the cosine of the angle of the local pair), sign = a_N, rank = the order of the zero at the centre, zeros = the positive zeros up to height 32 from PARI (the first ten, or nine, are the ones LMFDB lists), lmfdb = how many of them LMFDB lists.',
       'pmax': int(PMAX), 'height': int(HEIGHT), 'charpolys_agree': int(tot_agree), 'charpolys_checked': int(100),
       'values': int(tot_values), 'inside': int(tot_inside), 'nearest': [float(worst_all[0]), int(worst_all[1]), worst_all[2]],
       'zero_difference': float(worst_zero), 'lmfdb_zeros': int(tot_lm), 'levels': out_levels}
json.dump(out, open('scratch_lmfdb/newform_levels_ap.json', 'w'), separators=(',', ':'))
print()
print("wrote scratch_lmfdb/newform_levels_ap.json; total time %.0f s" % (time.time() - t0))
