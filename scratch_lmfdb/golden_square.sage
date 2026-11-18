"""scratch_lmfdb/golden_square.sage — the square of the pair, built as an L-function and tested.

Tom, 2026-11-17: "but lets say this is corect what spin 2"; to "Build the square of the golden pair as its own
L-function and test it?": "Yes, build it".

The reading under test (README.md, "The primes as a model", section 11; PLAN.md, "Spin 2"). Each prime carries the
pair `(e^{i theta}, e^{-i theta})` of an eigen-observable of the class walk (`a_p = 2 sqrt(p) cos(theta_p)`); the
pair turns once each way (weight 2, Hodge type (1,0), (0,1)). Its square turns twice:

  * the symmetric square of one place:        (e^{2i theta}, 1, e^{-2i theta})
    degree 3, Hodge type (2,0), (1,1), (0,2);
  * the product of the two places of the golden newform, `f x f^sigma`:
    (e^{i(theta + theta')}, e^{i(theta - theta')}, e^{-i(theta - theta')}, e^{-i(theta + theta')})
    degree 4, Hodge type (2,0), (1,1), (1,1), (0,2): the count of the double copy, (+-1) + (+-1) = +-2, 0, 0.
    It is the one rational object: the 2-forms of the abelian surface `A_f` that are not algebraic classes
    (the product of its two 1-forms is the holomorphic 2-form).

LMFDB has neither at the levels 23 and 167 (query of 2026-11-17: degree 3 and 4, conductor 121, 529, 27889; it lists
the product `L(f) L(f^sigma)` of motivic weight 1, `4-167e2-1.1-c1e2-0-0`, order of vanishing 2). So they are built
here from the eigenvalues `a_p` (Sage's modular symbols, as in `newform_levels.sage`) and tested with PARI:

  1. the local factors: at a good prime from `a_p`; at the level `N` (Steinberg) the symmetric square has
     `(1 - N^{-s})^{-1}` and the product has `((1 - eps N^{1-s})(1 - eps N^{-s}))^{-1}`, `eps = a_N(f) a_N(g)`
     (arithmetic normalisation, centre at s = 3/2); conductor `N^2`;
  2. the functional equation, numerically (`lfuncheckfeq`), with the Gamma factor of the Hodge type above:
     `Gamma_R(s) Gamma_C(s)` for the symmetric square, `Gamma_C(s-1) Gamma_C(s)` for the product; sign +1;
  3. controls that must fail: the sign -1; the conductor `N`; the Gamma factor of two 1-forms, `Gamma_C(s)^2`
     (the product only); and a control that must agree: at level 11 the symmetric square against PARI's own
     `lfunsympow` of the elliptic curve 11a1;
  4. the value at the centre, and the zeros up to height 20.

Run from ym_gap (one core, about a minute):
    sage scratch_lmfdb/golden_square.sage > scratch_lmfdb/golden_square_receipt.txt
It writes scratch_lmfdb/golden_square.json and leaves golden_square.sage.py (delete it).
"""
import json, time

t0 = time.time()
RRR = RealField(128)
pari.set_real_precision(30)
NB = 20000                      # coefficients b_n of each square, n <= NB (PARI needs 13265 for the product at 167)
HEIGHT = 20

def eigen(N):
    """The real embeddings of the newforms of level N, weight 2: a_p for the primes up to NB."""
    primes_ = prime_range(NB + 1); ip = {p: i for i, p in enumerate(primes_)}
    M = ModularSymbols(N, 2, sign=1).cuspidal_submodule()
    out = []
    for A in sorted(M.decomposition(), key=lambda A: A.dimension()):
        E, v = A.compact_system_of_eigenvalues(primes_, names='c')
        K = v.base_ring(); d = A.dimension()
        Er = E.change_ring(RRR)
        for emb in (K.embeddings(RRR) if d > 1 else [lambda z: RRR(z)]):
            ap = Er * vector(RRR, [emb(z) for z in v])
            out.append({'dim': int(d), 'ap': {p: ap[ip[p]] for p in primes_}})
    return out

spf = list(range(NB + 1))
for i in range(2, int(NB ** 0.5) + 1):
    if spf[i] == i:
        for j in range(i * i, NB + 1, i):
            if spf[j] == j:
                spf[j] = i

def dirichlet(local):
    """b_n, n <= NB, from the local coefficients local(p, kmax) = [b_1, b_p, b_{p^2}, ...]."""
    cache = {}
    b = [RRR(0), RRR(1)] + [None] * (NB - 1)
    for n in range(2, NB + 1):
        p = spf[n]; m = n; e = 0
        while m % p == 0:
            m //= p; e += 1
        if p not in cache:
            kmax = 1
            while p ** (kmax + 1) <= NB:
                kmax += 1
            cache[p] = local(p, kmax)
        b[n] = cache[p][e] * b[m]
    return b

def sym2_local(ap, N):
    """(1 - alpha^2 T)(1 - p T)(1 - beta^2 T), alpha + beta = a_p, alpha beta = p; at N: 1 - T."""
    def loc(p, kmax):
        if p == N:
            return [RRR(1)] * (kmax + 1)
        a = ap[p]; e1 = a * a - p; e2 = p * e1; e3 = RRR(p) ** 3
        c = [RRR(1), e1]
        for k in range(2, kmax + 1):
            c.append(e1 * c[k - 1] - e2 * c[k - 2] + (e3 * c[k - 3] if k >= 3 else 0))
        return c
    return loc

def cross_local(ap, bp, N, eps):
    """prod (1 - alpha_i beta_j T) = 1 - ab T + (p a^2 + p b^2 - 2 p^2) T^2 - p^2 ab T^3 + p^4 T^4;
    at N: (1 - eps N T)(1 - eps T)."""
    def loc(p, kmax):
        if p == N:
            return [RRR(1)] + [sum(RRR(eps * N) ** i * RRR(eps) ** (k - i) for i in range(k + 1)) for k in range(1, kmax + 1)]
        a, b = ap[p], bp[p]
        q1 = a * b; q2 = p * (a * a + b * b) - 2 * p * p; q3 = p * p * a * b; q4 = RRR(p) ** 4
        c = [RRR(1)]
        for k in range(1, kmax + 1):
            v = q1 * c[k - 1]
            if k >= 2: v -= q2 * c[k - 2]
            if k >= 3: v += q3 * c[k - 3]
            if k >= 4: v -= q4 * c[k - 4]
            c.append(v)
        return c
    return loc

def check(b, vga, cond, eps):
    try:
        return int(pari.lfuncheckfeq(pari.lfuncreate(pari([pari(b[1:]), 0, vga, 3, cond, eps]))))
    except Exception as e:
        return 0

print("The square of the pair as an L-function: sage scratch_lmfdb/golden_square.sage, run 2026-11-17.")
print("Eigenvalues from Sage's modular symbols; coefficients b_n for n <= %d; PARI lfuncheckfeq, lfun, lfunzeros." % NB)
print("The functional-equation check is in bits: about -50 or below is agreement at the working precision, about 0 is failure.")
objs = []

def run(name, kind, level, b, vga, forms, eps_bad=None):
    cond = level ** 2
    L = pari.lfuncreate(pari([pari(b[1:]), 0, vga, 3, cond, 1]))
    bits = int(pari.lfuncheckfeq(L))
    wrong = {'sign -1': check(b, vga, cond, -1), 'conductor N': check(b, vga, level, 1)}
    if kind == 'product':
        wrong['Gamma factor of two 1-forms'] = check(b, [0, 1, 0, 1], cond, 1)
    else:
        wrong['Gamma factor (0,1,1)'] = check(b, [0, 1, 1], cond, 1)
    centre = RRR(pari.lfun(L, RRR(3) / 2).real())
    zs = [RRR(z) for z in pari.lfunzeros(L, HEIGHT)]
    zs = [z for z in zs if z > 1e-6]
    d = len(vga)
    formula = RRR(HEIGHT) / (2 * RRR.pi()) * log(RRR(cond) * (RRR(HEIGHT) / (2 * RRR.pi() * exp(RRR(1)))) ** d)
    print("   %-34s degree %d, conductor %d^2: check %4d bits | wrong data: %s | value at the centre %.8f | zeros below %d: %d (formula %.1f), lowest %.6f" % (
        name, d, level, bits, ', '.join('%s %d' % kv for kv in wrong.items()), centre, HEIGHT, len(zs), formula, zs[0]))
    objs.append({'name': name, 'kind': kind, 'level': int(level), 'degree': int(d), 'conductor': int(cond), 'forms': forms,
                 'eps_bad': None if eps_bad is None else int(eps_bad), 'check_bits': bits,
                 'wrong': {k: int(v) for k, v in wrong.items()}, 'centre': float(centre),
                 'formula': float(formula), 'zeros': [float('%.10f' % z) for z in zs]})
    return L, zs

# level 11: the control against PARI's own symmetric square
print()
print("== level 11: the symmetric square of 11.2.a.a, against PARI's lfunsympow of the curve 11a1 ==")
f11 = eigen(11)[0]
L, zs = run('Sym2 of 11.2.a.a', 'symmetric square', 11, dirichlet(sym2_local(f11['ap'], 11)), [0, 0, 1], ['2-11-1.1-c1-0-0'])
z2 = [RRR(z) for z in pari.lfunzeros(pari.lfunsympow(pari.ellinit([0, -1, 1, -10, -20]), 2), HEIGHT)]
dif11 = max(abs(a - c) for a, c in zip(zs, z2))
assert len(zs) == len(z2)
print("   PARI's lfunsympow has the same %d zeros below %d: largest difference %.1e" % (len(z2), HEIGHT, dif11))

for N, labels in ((23, ['2-23-1.1-c1-0-0', '2-23-1.1-c1-0-1']), (167, ['2-167-1.1-c1-0-10', '2-167-1.1-c1-0-13'])):
    print()
    print("== level %d: the golden pair (the newform %d.2.a.a over Q(sqrt 5)) ==" % (N, N))
    gold = sorted([f for f in eigen(N) if f['dim'] == 2], key=lambda f: f['ap'][2])     # a_2 = -phi first, then 1/phi
    assert len(gold) == 2 and abs(gold[0]['ap'][2] + (1 + RRR(5).sqrt()) / 2) < 1e-20
    eps = int(round(gold[0]['ap'][N] * gold[1]['ap'][N]))
    print("   a_2 = %.6f, %.6f; a_%d = %+d, %+d" % (gold[0]['ap'][2], gold[1]['ap'][2], N, round(gold[0]['ap'][N]), round(gold[1]['ap'][N])))
    for f, lab, nm in zip(gold, labels, ('-phi', '1/phi')):
        run('Sym2 of %d golden, a_2 = %s' % (N, nm), 'symmetric square', N, dirichlet(sym2_local(f['ap'], N)), [0, 0, 1], [lab])
    run('product of the two places at %d' % N, 'product', N, dirichlet(cross_local(gold[0]['ap'], gold[1]['ap'], N, eps)),
        [-1, 0, 0, 1], labels, eps)

ok = all(o['check_bits'] <= -40 for o in objs) and all(v >= -8 for o in objs for v in o['wrong'].values())
print()
print("every square passes the functional equation with its own data (<= -40 bits): %s" % all(o['check_bits'] <= -40 for o in objs))
print("every wrong datum fails (>= -8 bits): %s" % all(v >= -8 for o in objs for v in o['wrong'].values()))
print("no square vanishes at the centre: %s (values %s)" % (all(abs(o['centre']) > 1e-6 for o in objs), ', '.join('%.4f' % o['centre'] for o in objs)))
out = {'source': 'sage scratch_lmfdb/golden_square.sage (%s: modular symbols; PARI lfuncheckfeq, lfun, lfunzeros)' % version().split(',')[0],
       'note': 'Each object: kind (symmetric square of one place, or the product of the two places of the golden newform), the labels of the L-functions it is the square of, degree, conductor, check_bits (the functional equation with the Gamma factor of Hodge type (2,0),(1,1),(0,2) or (2,0),(1,1),(1,1),(0,2), sign +1, conductor N^2), wrong (the same check with one datum wrong), centre (the value at the centre), zeros (positive zeros up to height 20), formula ((T/2pi) log(conductor (T/2 pi e)^degree) at T = 20).',
       'height': int(HEIGHT), 'coefficients': int(NB), 'sympow_difference': float(dif11), 'pass': bool(ok), 'objects': objs}
json.dump(out, open('scratch_lmfdb/golden_square.json', 'w'), indent=1)
print()
print("wrote scratch_lmfdb/golden_square.json; total time %.0f s" % (time.time() - t0))
