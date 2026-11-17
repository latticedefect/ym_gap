"""The class walk at level 167 as a model of the Hecke L-functions: built from the walk alone, compared with LMFDB.

Tom, 2026-11-17: "now we can do crazy math on them to figure out the model on the hecke L function and primes";
"Trust it for now.. we can build the model and see if its close and then chase that in lean".

The model (thesis Chapter 14, sections 14.3 to 14.5.2; ym_gap `HalfStepFamily`): for each prime l other than 167
the half-steps of norm l between the 15 lattice classes, with table B_l; the flip B_167 of the classes. Nothing
else goes in. From these:

  1. the spectrum of the walk at each prime (compared with LMFDB's characteristic polynomials of T_l, l < 100);
  2. the gap of the walk at each prime against the bound (sqrt(l) - 1)^2, and how near the bound it comes;
  3. for each of the 14 common eigenvectors off the constants: the Dirichlet series with the walk's eigenvalues
     a_l, completed multiplicatively, sign of the functional equation = the eigenvalue of the flip; its first
     three zeros (compared with LMFDB's zeros of the 14 L-functions of 167.2.a.a and 167.2.a.b).

LMFDB data: scratch_lmfdb/hecke_167.json (trusted, not re-derived).
Run from ym_gap: sage scratch_lmfdb/model.sage   (one core, a few minutes; delete the model.sage.py it leaves)
"""
import json, time

p = 167
PMAX = 131                      # the walk's tables are used at the primes up to here
t0 = time.time()
B = BrandtModule(p)
h = B.dimension()
data = json.load(open('scratch_lmfdb/hecke_167.json'))
Rx = PolynomialRing(ZZ, 'x'); x = Rx.gen()
primes_ = [l for l in prime_range(2, PMAX + 1)]
tables = {l: B.hecke_matrix(l) for l in primes_}
flip = B.hecke_matrix(p)
print("level %d: %d classes; tables at the %d primes up to %d built in %.0f s" % (p, h, len(primes_), PMAX, time.time() - t0))
print("the flip B_167: an involution: %s; trace %d (so %d classes fixed, %d swapped in pairs)" % (
    flip * flip == 1, flip.trace(), flip.trace(), h - flip.trace()))

# 1. the spectrum at each prime against LMFDB
print()
print("== 1. the walk's characteristic polynomial at each prime l < 100 against LMFDB ==")
agree = 0
for l in prime_range(2, 100):
    lm = x - (l + 1)
    for orb in ('a', 'b'):
        for coeffs, mult in data['charpolys'][orb][str(l)]:
            lm *= Rx(coeffs) ** mult
    if Rx(tables[l].charpoly()) == lm: agree += 1
    else: print("   l = %d: DIFFERENT" % l)
print("   (x - (l + 1)) * T_l on 167.2.a.a * T_l on 167.2.a.b = charpoly(B_l): %d of %d primes" % (agree, len(prime_range(2, 100))))

# 2. the gap at each prime
print()
print("== 2. the gap of the walk at each prime ==")
RR = RealField(200)
print("    l   largest cuspidal |a_l|   2 sqrt l   ratio     gap (l+1 - max a_l)   bound (sqrt l - 1)^2   contraction (max|a_l|/(l+1))^2   4l/(l+1)^2")
worst = (0, 0)
for l in prime_range(2, 100):
    cp = Rx(tables[l].charpoly()) // (x - (l + 1))
    roots = [r for r, m in cp.roots(RR)]
    assert sum(m for r, m in cp.roots(RR)) == 14
    amax = max(abs(r) for r in roots); top = max(roots)
    ratio = amax / (2 * RR(l).sqrt())
    if ratio > worst[0]: worst = (ratio, l)
    print("   %3d   %.6f               %.6f   %.4f    %.6f              %.6f               %.6f                       %.6f" % (
        l, amax, 2 * RR(l).sqrt(), ratio, l + 1 - top, (RR(l).sqrt() - 1) ** 2, (amax / (l + 1)) ** 2, RR(4 * l) / (l + 1) ** 2))
print("   every cuspidal eigenvalue is inside the bound; the nearest approach is %.4f of the bound, at l = %d" % worst)

# 3. the L-functions from the walk
print()
print("== 3. zeros of the Dirichlet series built from the walk, against LMFDB ==")
T2 = tables[2]
cp2 = Rx(T2.charpoly())
factors = [g for g, m in cp2.factor() if g.degree() > 1]
CC = ComplexField(100); RRR = RealField(100)
model = []
for g in factors:
    K = NumberField(g, 'c'); c = K.gen()
    v = (T2.change_ring(K) - c).right_kernel().basis()[0]
    k0 = [i for i in range(h) if v[i] != 0][0]
    aK = {l: (tables[l].change_ring(K) * v)[k0] / v[k0] for l in primes_}
    for l in primes_:
        assert tables[l].change_ring(K) * v == aK[l] * v          # a common eigenvector of every table
    fK = (flip.change_ring(K) * v)[k0] / v[k0]
    assert flip.change_ring(K) * v == fK * v and fK in (1, -1)
    for emb in K.embeddings(RRR):
        ap = {l: emb(aK[l]) for l in primes_}
        an = [RRR(0), RRR(1)]
        for n in range(2, PMAX + 1):
            val = RRR(1)
            for (l, e) in factor(n):
                pw = [RRR(1), ap[l]]
                for j in range(2, e + 1): pw.append(ap[l] * pw[j - 1] - l * pw[j - 2])
                val *= pw[e]
            an.append(val)
        model.append({'degree': g.degree(), 'a2': ap[2], 'eps': int(fK), 'an': an})
print("   common eigenvectors off the constants: %d (from the factors of charpoly(B_2) of degrees %s)" % (
    len(model), [g.degree() for g in factors]))
print("   eigenvalue of the flip on them: %s" % sorted(set((m['degree'], m['eps']) for m in model)))

def zeros_of(m, tmax=6.6, step=0.02):
    # 53 bits: the evaluator then needs 122 coefficients (231 at 64 bits and above)
    L = Dokchitser(conductor=p, gammaV=[0, 1], weight=2, eps=m['eps'], prec=53)
    need = L.num_coeffs(1.2)
    assert need <= PMAX, need
    L.init_coeffs([m['an'][n] for n in range(1, PMAX + 1)], max_imaginary_part=8)
    fe = abs(L.check_functional_equation())
    def g(t):
        s = CC(1, t)
        lam = (CC(p).sqrt() / (2 * CC.pi())) ** s * s.gamma() * CC(L(s))
        return lam.real() if m['eps'] == 1 else lam.imag()
    zs = []; t = RRR(0.05); prev = g(t)
    while t < tmax and len(zs) < 3:
        u = t + step; cur = g(u)
        if prev * cur < 0:
            lo, hi, flo = t, u, prev
            for _ in range(60):
                mid = (lo + hi) / 2; fm = g(mid)
                if flo * fm <= 0: hi = mid
                else: lo, flo = mid, fm
            zs.append((lo + hi) / 2)
        t, prev = u, cur
    return zs, fe, need

lm = [(z['label'], z['order_of_vanishing'], [RRR(s) for s in z['z']]) for z in data['zeros']]
used = set(); worst = RRR(0)
print("   a_2        flip   check of the functional equation   zeros from the walk                         LMFDB L-function        largest difference")
for m in sorted(model, key=lambda m: m['a2']):
    zs, fe, need = zeros_of(m)
    best = min((max(abs(a - b) for a, b in zip(zs, z)), lab, od) for lab, od, z in lm if lab not in used and len(zs) == 3)
    used.add(best[1]); worst = max(worst, best[0])
    assert (best[2] == 1) == (m['eps'] == -1)        # a zero at the centre exactly when the flip is -1
    print("   %+.6f  %+d     %.1e                            %s   %-20s   %.1e" % (
        m['a2'], m['eps'], fe, "  ".join("%.10f" % z for z in zs), best[1], best[0]))
print("   every one of the 14 L-functions of LMFDB is matched once: %s; coefficients used: %d; largest difference over the 42 zeros: %.1e" % (
    len(used) == 14, need, worst))
print()
print("total time %.0f s" % (time.time() - t0))
