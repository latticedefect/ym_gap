# Receipt for the small-torus study of 2026-11-16 (Tom: "yeah go for it", "sage math is good"): the exact transfer
# step T = D K D of Z2 lattice gauge theory on small spatial tori, in the submission's form (YM.Slice.heat =
# evenPart * kin * evenPart, LetterFlip.heat_eq_evenPart_mul_kin), against the two bounds of LetterFlip.lean:
#   numerator:   on Df orthogonal to 1, <f, T f> <= ell ||Df||^2   (ell = the kinetic contraction; for Z2 the
#                Doeblin constant 1 - e^{-2 beta}/linkZ equals the letter tanh beta; on the no-flux sector the
#                contraction is ell^4, the smallest contractible cycle having four links)
#   denominator: lam1 >= <1, D1>^2
# and the plaquette's letter in the vacuum's own law (ground-state transform).
#   (A) the cycle space has dimension L - S + 1; the adapted basis (plaquettes, then d lines) is a basis; every
#       plaquette lies in the span of the plaquette part
#   (B) at 2x2, beta_t = 0.5, beta_s = 0, 0.25, 1, the numbers of the Chapter 14 addendum table
#   (C) the fast operator agrees with the dense matrix of character sums (RealField(100) entries, 40-digit
#       symmetric eigensolver) at 2x2 and 2x3
#   (D) on every run: lam2(no flux) <= ell^4, the flux tops <= ell^(shortest line), lam1 >= <1,D1>^2
#   (E) the table: sizes 2D 2x2 ... 4x5 (the 3D theory) and 3D 2x2x2, 2x2x3 (the submission's 4D theory),
#       couplings beta_s = beta_t = beta (the submission's), written to _out/small_torus_z2_main.txt
#   (F) SU(2), one link: linkZ, the letters of spin 1/2 and 1 (Bessel ratios), the Doeblin constant; _out/su2_one_link.txt
# Run:  sage small_torus_transfer_2026_11_16.sage          (from this folder; add "big" for 2x2x3 and 5x5)
# Sage leaves small_torus_transfer_2026_11_16.sage.py behind; delete it.
import sys, os, json, itertools
HERE = os.path.dirname(os.path.abspath(sys.argv[0])) if sys.argv[0] else os.getcwd()
sys.path.insert(0, HERE)
import numpy as np
import torus_core as tc

ok = True
def check(name, cond):
    global ok
    ok = ok and bool(cond)
    print(("PASS  " if cond else "FAIL  ") + name)
    sys.stdout.flush()

F2 = GF(2)

def slice_data(dims):
    """GF(2) data of the torus with the given sides: the adapted cycle basis and the plaquettes in it."""
    d = len(dims)
    sites = list(itertools.product(*[range(n) for n in dims]))
    sidx = {s: i for i, s in enumerate(sites)}
    links = [(s, mu) for s in sites for mu in range(d)]
    lidx = {l: i for i, l in enumerate(links)}
    def shift(s, mu):
        t = list(s); t[mu] = (t[mu] + 1) % dims[mu]; return tuple(t)
    Lc, Sc = len(links), len(sites)
    bd = matrix(F2, Sc, Lc)
    for (s, mu), j in lidx.items():
        bd[sidx[s], j] += 1; bd[sidx[shift(s, mu)], j] += 1
    plaqs = []
    for s in sites:
        for mu in range(d):
            for nu in range(mu + 1, d):
                plaqs.append([lidx[(s, mu)], lidx[(shift(s, mu), nu)], lidx[(shift(s, nu), mu)], lidx[(s, nu)]])
    Pm = matrix(F2, len(plaqs), Lc)
    for i, p in enumerate(plaqs):
        for j in p:
            Pm[i, j] += 1
    zdim = bd.right_kernel().dimension()
    piv = Pm.pivot_rows()
    lines = []
    for mu in range(d):
        v = vector(F2, Lc)
        for k in range(dims[mu]):
            s = [0] * d; s[mu] = k
            v[lidx[(tuple(s), mu)]] = 1
        lines.append(v)
    Bm = matrix(F2, [Pm.row(i) for i in piv] + lines)
    good = (zdim == Lc - Sc + 1 and Bm.rank() == zdim and Bm.nrows() == zdim
            and (bd * Bm.transpose()).is_zero())
    mlow = len(piv)
    alphas = []
    for i in range(Pm.nrows()):
        a = Bm.solve_left(Pm.row(i))
        good = good and all(a[k] == 0 for k in range(mlow, zdim))
        alphas.append(sum(int(1) << int(k) for k in range(mlow) if a[k] != 0))
    tomask = lambda v: sum(int(1) << int(j) for j in range(Lc) if v[j] != 0)
    sl = tc.Slice([tomask(Bm.row(i)) for i in range(mlow)], [tomask(v) for v in lines], alphas, Lc)
    return sl, good, Lc, Sc, len(plaqs)

def sectors(dims):
    """Flux sectors up to permutations of equal sides (equal sides give equal spectra)."""
    d = len(dims); seen = set(); out = []
    for e in itertools.product([0, 1], repeat=d):
        key = tuple(sorted(zip(dims, e)))
        if key not in seen:
            seen.add(key); out.append(e)
    return out

# (A)
cache = {}
for dims in [(2, 2), (2, 3), (3, 3), (3, 4), (4, 4), (4, 5), (2, 2, 2)]:
    sl, good, Lc, Sc, Pc = slice_data(dims)
    cache[dims] = sl
    check("(A) %s: %d links, %d sites, %d plaquettes; cycle space of dimension %d = L - S + 1; adapted basis "
          "(%d plaquettes, %d lines); plaquettes in the plaquette span" % (
          "x".join(map(str, dims)), Lc, Sc, Pc, sl.mlow + sl.d, sl.mlow, sl.d), good)

# (B) the Chapter 14 addendum's table (Z2, 2x2, beta_t = 0.5)
sl = cache[(2, 2)]
want = {0: (0.0456, 1.0, 1.0, 0.0456, 0.214), 0.25: (0.0328, 0.424, 0.392, 0.0773, 0.262),
        1: (0.0037, 0.170, 0.052, 0.0215, 0.470)}
for bs, (s2, top, mD2, r0, rall) in want.items():
    r = tc.study(sl, 0.5, float(bs), sectors((2, 2)))
    second_all = max(r['lam2_zero'], r['flux_top'])
    check("(B) 2x2, beta_t = 0.5, beta_s = %s: second %.4f, top %.3f, <1,D1>^2 %.3f, no-flux ratio %.4f, "
          "all-sector ratio %.3f" % (bs, r['lam2_zero'], r['lam1'], r['meanD_sq'], r['ratio_zero'], second_all / r['lam1']),
          abs(r['lam2_zero'] - s2) < 6e-5 and abs(r['lam1'] - top) < 6e-4 and abs(r['meanD_sq'] - mD2) < 6e-4
          and abs(r['ratio_zero'] - r0) < 6e-5 and abs(second_all / r['lam1'] - rall) < 6e-4)

# (C) the fast operator against a dense matrix in RealField(100)
RF = RealField(100)
def dense_sector(sl, bt, bs, e):
    N = sl.N
    th = RF(bt).tanh()
    w = sl.weights(e)
    Dv = [(-RF(bs) * int(sl.frustrated[c])).exp() for c in range(N)]
    chi = lambda t, c: -1 if (bin(int(t) & int(c)).count('1') % 2) else 1
    K = matrix(RF, N, N, lambda a, b: sum(chi(t, a) * chi(t, b) * th ** int(w[t]) for t in range(N)) / N)
    Dm = diagonal_matrix(RF, Dv)
    return Dm * K * Dm
import mpmath
mpmath.mp.dps = 40
for dims in [(2, 2), (2, 3)]:
    sl = cache[dims]
    for e in sectors(dims):
        M = dense_sector(sl, 0.5, 0.25, e)
        A = mpmath.matrix([[mpmath.mpf(str(M[i, j])) for j in range(M.ncols())] for i in range(M.nrows())])
        ev = sorted([float(x) for x in mpmath.eigsy(A, eigvals_only=True)], reverse=True)
        fast = tc.top_eigs(sl, 0.5, 0.25, e, k=min(2, sl.N))
        check("(C) %s, sector %s: top eigenvalues %s (dense matrix of character sums, 40-digit symmetric solver) "
              "agree with the fast operator %s" % (
            "x".join(map(str, dims)), "".join(map(str, e)), ", ".join("%.12f" % x for x in ev[:len(fast)]),
            ", ".join("%.12f" % x for x in fast)),
            all(abs(ev[i] - float(fast[i])) < 1e-10 for i in range(len(fast))))

# (D), (E)
sizes = [(2, 2), (2, 3), (3, 3), (3, 4), (4, 4), (4, 5), (2, 2, 2)]
if len(sys.argv) > 1 and sys.argv[1] == "big":
    sizes = [(2, 2, 3), (5, 5)]
betas = [0.1, 0.25, 0.44, 0.5, 0.76, 1.0, 1.5]
os.makedirs(os.path.join(HERE, "_out"), exist_ok=True)
tag = "big" if (len(sys.argv) > 1 and sys.argv[1] == "big") else "main"
rows = []
for dims in sizes:
    if dims not in cache:
        cache[dims], good, Lc, Sc, Pc = slice_data(dims)
        check("(A) %s: adapted basis" % "x".join(map(str, dims)), good)
    sl = cache[dims]
    for b in betas:
        r = tc.study(sl, b, b, sectors(dims))
        r['dims'] = "x".join(map(str, dims)); r['beta'] = b
        rows.append(r)
        ell = r['ell']
        flux_ok = all(v <= ell ** min(dims[i] for i in range(len(dims)) if e[i] == '1') + 1e-12
                      for e, v in r['flux_tops'].items())
        check("(D) %s beta %.2f: lam2(no flux) %.3e <= ell^4 %.3e; flux tops <= ell^(shortest line); "
              "lam1 %.3e >= <1,D1>^2 %.3e" % (r['dims'], b, r['lam2_zero'], r['ell4'], r['lam1'], r['meanD_sq']),
              r['lam2_zero'] <= r['ell4'] + 1e-12 and flux_ok and r['lam1'] >= r['meanD_sq'] - 1e-12)

hdr = ("%-6s %5s %4s | %10s %10s %9s | %9s %9s | %9s %10s %11s | %8s %8s | %9s %9s | %9s %8s"
       % ("slice", "beta", "P", "lam1", "lam2(0)", "r0", "fluxtop", "rflux", "ell^4", "<1,D1>^2", "ell^4/<>^2",
          "numslk", "denslk", "f/plaq", "floor/pq", "vacLetter", "<Up>vac"))
lines_out = [hdr, "-" * len(hdr)]
for r in rows:
    lines_out.append("%-6s %5.2f %4d | %10.4e %10.4e %9.4f | %9.3e %9.4f | %9.3e %10.3e %11.3e | %8.3f %8.3e | %9.5f %9.5f | %9.5f %8.4f"
                     % (r['dims'], r['beta'], r['P'], r['lam1'], r['lam2_zero'], r['ratio_zero'], r['flux_top'],
                        r['ratio_flux'], r['ell4'], r['meanD_sq'], r['bound_ratio_zero'], r['num_slack'], r['den_slack'],
                        r['f_per_plaq'], r['f_floor_per_plaq'], r['vac_letter_plaq'], r['vac_plaq']))
txt = "\n".join(lines_out)
print(txt)
with open(os.path.join(HERE, "_out", "small_torus_z2_%s.txt" % tag), "w") as fh:
    fh.write(txt + "\n")
with open(os.path.join(HERE, "_out", "small_torus_z2_%s.json" % tag), "w") as fh:
    json.dump(rows, fh, indent=1, default=float)

# (F) SU(2), one link: the sharp letter (fundamental) against the Doeblin constant of KineticDoeblin.lean.
#     Weight e^{-beta (1 - cos theta)}, Haar (2/pi) sin^2 theta dtheta: linkZ = 2 e^{-beta} I_1(beta)/beta,
#     letter_j = I_{2j+1}(beta)/I_1(beta), Doeblin = 1 - e^{-2 beta}/linkZ.
RFb = RealField(120)
def I(nu, x):
    return RFb(bessel_I(nu, RFb(x)))
su2 = []
for b in [0.1, 0.25, 0.5, 1.0, 2.0, 3.0, 5.0, 8.0]:
    x = RFb(b)
    Z = 2 * (-x).exp() * I(1, x) / x
    # the same Z by direct integration, as a check
    Zq = RFb(numerical_integral(lambda t: (2/pi.n(120)) * exp(-b * (1 - cos(t))) * sin(t)^2, 0, pi)[0])
    l_half = I(2, x) / I(1, x); l_one = I(3, x) / I(1, x); dob = 1 - (-2 * x).exp() / Z
    su2.append((b, Z, l_half, l_one, dob))
    check("(F) SU(2), beta %s: linkZ %s (Bessel) = %s (quadrature); letter(1/2) = I2/I1 = %s > letter(1) = I3/I1 = %s; "
          "Doeblin %s >= letter(1/2)" % (b, Z.str(digits=10), Zq.str(digits=10), l_half.str(digits=8), l_one.str(digits=8),
          dob.str(digits=8)), abs(Z - Zq) < 1e-9 and l_half > l_one and dob >= l_half)
out = ["%5s | %12s | %12s %12s | %12s | %10s %10s" % ("beta", "linkZ", "letter 1/2", "letter 1", "Doeblin", "Doeb/lett", "letter^4")]
for (b, Z, lh, lo, dob) in su2:
    out.append("%5.2f | %12.6e | %12.6e %12.6e | %12.6e | %10.4f %10.4e" % (b, float(Z), float(lh), float(lo), float(dob), float(dob / lh), float(lh ** 4)))
print("\n".join(out))
with open(os.path.join(HERE, "_out", "su2_one_link.txt"), "w") as fh:
    fh.write("\n".join(out) + "\n")
print("ALL PASS" if ok else "SOME FAIL")
