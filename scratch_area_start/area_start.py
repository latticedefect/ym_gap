"""area_start.py: the start of the door FluxTelescope.FamilyAreaStart on exact tori (2026-11-19).

Tom: "Yes, measure it".  The door (YMGap/FluxTelescope.lean, section 4, committed a23f346bf) asks, on the start torus
x0 = crossTorus a i m c0 c0 (periods a: c0, i: c0, j: m, k: m),

    Phi(x0) Z(x0) <= theta * Z(cube m)^(1/W_K^2),   theta = exp(-rho (a c0)^2),   W_K = m / c0,

and then gives Phi(cube m) <= theta^(W_K^2) (FluxTelescope.deficit_le_of_rate on FluxTelescope.areaChain).  Here the
quantities are computed exactly, for Z2 and Q8, on the smallest tori.

Conventions (the Lean's; TorusLattice.boxZ, TorusTwist.xtwistZ, xsheetTwist, xvortexDeficit):
  * Z(x) = E_Haar exp(-beta sum_p price(U_p)), price(g) = 1 - Re tr g / d, Haar probability measure on every link
    (so Z is torus4.py's counting-measure Z divided by n^(#links));
  * the sheet: the plaquettes of the plane (i, a) at x_a = -1, x_i = -1, for every x_j, x_k, carry the central z
    (z = -1 for Z2 and Q8; the orientation does not matter since z = z^-1);
  * Phi(x) = 1 - (1/2) (Z(x) + Z_tw(x)) / Z(x) = (Z - Z_tw) / (2 Z),  the flux weight Z_e = Phi Z = (Z - Z_tw)/2.
Axes are named a, i, j, k (the Lean's a = TorusTwist's time axis, i the sheet's other direction, j, k the sheet's own).

Z2 by transfer along an axis t (derivation; checked against brute force below).  Write a Z2 link as a bit
(1 = -1).  The slice S (the three axes other than t) has |S| sites and n = 3|S| links; X in F2^n is a slice
configuration.  Temporal gauge: the t-links of the time steps 0 .. L-2 are gauged to 1 by the gauge transformations
of the slices 1 .. L-1, which act freely on them; the t-links of the last step are a field g on the sites of S.
With the Haar probability measure the gauge fixing costs nothing and
    Z_s = 2^(-|S|) 2^(-n L) sum_g tr(T_s^L R_{c_g + s u}),
    T_s(X, Y) = A_s(X)^(1/2) k(X + Y) A_s(Y)^(1/2),   A_s(X) = exp(-beta V_s(X)),   k(D) = exp(-2 beta |D|),
where V_s is the price of the spatial plaquettes of a slice (with the sheet's plaquettes twisted when s = 1 and the
sheet lies in the slice, t = j or k), |D| is the number of -1's, R_c is the permutation X -> X + c, c_g the coboundary
of g (c_g[l] = g(start l) + g(end l)), and u the kinetic twist: when t = a, the i-links at x_i = -1 (the sheet's
plaquettes are then the kinetic plaquettes of those links at the last step).  V is gauge invariant and invariant
under X -> X + u (a plaquette contains 0 or 2 such i-links).
  L = 1 (t = a):  tr(T R_c) = k(c) sum_X A(X), so Z_s = 2^(-|S| - n) (sum_X A(X)) sum_g k(c_g + s u).
  L = 2 (t = a):  with D = X + Y,  tr(T^2 R_c) = sum_D k(D) k(D + c) Auto(D),  Auto(D) = sum_X A(X) A(X + D).
     Walsh-Hadamard on F2^n (f^(w) = sum_D f(D) (-1)^(w.D)):  Auto = WHT(WHT(A)^2) / 2^n;  Parseval and
     sum_g (-1)^(w.c_g) = 2^|S| [div w = 0] give
        Z_s = 2^(-3n) sum_{w : div w = 0} WHT(Auto k)(w) * khat(w) * (-1)^(s w.u),
        khat(w) = (1 + e^(-2 beta))^(n - |w|) (1 - e^(-2 beta))^|w|.
     For the cube 2^4 (slice 2 x 2 x 2): n = 24, 2^24 states, 2^17 divergence-free w.  This Fourier form is used for
     Z.  For Z_tw it cancels down to ~1e-16 of Z (check.out), which at large beta is all of Z_tw, so Z_tw is taken
     from the gather form sum_g sum_D (Auto k)(D) k(D + c_g + u) (256 gathers over 2^24; every term positive).
  Any L, small n: the explicit matrix T_s and the sum over g (used to check the two formulas).
Q8: torus4.orbit_kernels' construction (the kernel on the orbits of the slice's gauge group), recomputed here with
the traces tr(T) and tr(T^2) = ||T||_F^2 taken in row chunks so that no n_O x n_O matrix but one is held.

Run (from this folder):  ../../research_tools/python/bin/python3 area_start.py check   > check.out
                         ../../research_tools/python/bin/python3 area_start.py z2      > z2.out
                         ../../research_tools/python/bin/python3 area_start.py q8      > q8.out
                         ../../research_tools/python/bin/python3 area_start.py slabs   > slabs.out
"""
import os, sys, time, math, itertools, resource
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import torus4 as t4

BETAS = [0.1, 0.25, 0.44, 0.5, 1.0, 2.0, 3.0, 4.0, 6.0, 8.0]
AXES = "aijk"
T0 = time.time()


def say(*a):
    print(*a)
    sys.stdout.flush()


def stamp():
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2 ** 30   # macOS: bytes
    return f"[{time.time() - T0:7.1f} s, peak {rss:.2f} GB]"


def pc(x):
    return np.bitwise_count(x)


# ===================================================================================== Z2: brute force
def z2_brute(per, beta):
    """(Z, Z_tw) of the 4D torus with periods per = {a, i, j, k}, normalised Haar, by the sum over every configuration."""
    P = [per[c] for c in AXES]
    sites = list(itertools.product(*[range(p) for p in P]))
    sidx = {s: k for k, s in enumerate(sites)}
    def sh(s, mu):
        t = list(s); t[mu] = (t[mu] + 1) % P[mu]; return tuple(t)
    links = [(s, mu) for s in sites for mu in range(4)]
    lidx = {l: k for k, l in enumerate(links)}
    nl = len(links)
    ia, ii = AXES.index("a"), AXES.index("i")
    plaq = []
    for mu, nu in itertools.combinations(range(4), 2):
        for s in sites:
            tw = {mu, nu} == {ia, ii} and s[ia] == P[ia] - 1 and s[ii] == P[ii] - 1
            plaq.append((lidx[(s, mu)], lidx[(sh(s, mu), nu)], lidx[(sh(s, nu), mu)], lidx[(s, nu)], tw))
    acc = [0.0, 0.0]
    chunk = 1 << 22
    for st in range(0, 1 << nl, chunk):
        x = np.arange(st, min(1 << nl, st + chunk), dtype=np.uint64)
        odd = [np.zeros(len(x), np.int32), np.zeros(len(x), np.int32)]
        for (l1, l2, l3, l4, tw) in plaq:
            par = (((x >> np.uint64(l1)) ^ (x >> np.uint64(l2)) ^ (x >> np.uint64(l3)) ^ (x >> np.uint64(l4))) & np.uint64(1)).astype(np.int32)
            odd[0] += par
            odd[1] += (1 - par) if tw else par
        for s in (0, 1):
            acc[s] += float(np.exp(-2.0 * beta * odd[s]).sum())
    return acc[0] / 2.0 ** nl, acc[1] / 2.0 ** nl


# ===================================================================================== Z2: the slice
class Slice:
    """the slice transverse to the axis t of the torus per, its links, plaquettes, gauge coboundaries and twist."""

    def __init__(self, per, t):
        self.per, self.t = dict(per), t
        self.sax = [c for c in AXES if c != t]
        self.P = [per[c] for c in self.sax]
        self.L = per[t]
        sites = list(itertools.product(*[range(p) for p in self.P]))
        self.ns = len(sites)
        sidx = {s: k for k, s in enumerate(sites)}
        def sh(s, d):
            u = list(s); u[d] = (u[d] + 1) % self.P[d]; return tuple(u)
        self.links = [(s, d) for s in sites for d in range(3)]
        lidx = {l: k for k, l in enumerate(self.links)}
        self.n = len(self.links)
        # spatial plaquettes, with the sheet's flag when the plane (i, a) lies in the slice
        self.plaq = []
        for d1, d2 in [(0, 1), (0, 2), (1, 2)]:
            for s in sites:
                tw = False
                if {self.sax[d1], self.sax[d2]} == {"i", "a"}:
                    di, da = self.sax.index("i"), self.sax.index("a")
                    tw = s[di] == self.P[di] - 1 and s[da] == self.P[da] - 1
                self.plaq.append((lidx[(s, d1)], lidx[(sh(s, d1), d2)], lidx[(sh(s, d2), d1)], lidx[(s, d2)], tw))
        # gauge: the coboundary of the site x (links with exactly one end at x; a loop has both)
        self.inc = []
        for x in sites:
            m = 0
            for k, (s, d) in enumerate(self.links):
                if (s == x) != (sh(s, d) == x):
                    m |= 1 << k
            self.inc.append(m)
        self.cg = []
        for g in range(1 << self.ns):
            m = 0
            for x in range(self.ns):
                if (g >> x) & 1:
                    m ^= self.inc[x]
            self.cg.append(m)
        # the kinetic twist: the sheet's plaquettes are kinetic when t = a (the i-links at x_i = -1) or t = i
        self.u = 0
        other = {"a": "i", "i": "a"}.get(t)
        if other is not None:
            do = self.sax.index(other)
            for k, (s, d) in enumerate(self.links):
                if d == do and s[do] == self.P[do] - 1:
                    self.u |= 1 << k
        self.potential_twist = t not in ("a", "i")

    def odd_counts(self, X):
        """for states X (uint64 array): (number of odd untwisted plaquettes, number of 'odd' twisted-sheet plaquettes
        when s = 0 and when s = 1)."""
        o0 = np.zeros(len(X), np.int16)
        o1 = np.zeros(len(X), np.int16)
        for (l1, l2, l3, l4, tw) in self.plaq:
            par = (((X >> np.uint64(l1)) ^ (X >> np.uint64(l2)) ^ (X >> np.uint64(l3)) ^ (X >> np.uint64(l4))) & np.uint64(1)).astype(np.int16)
            o0 += par
            o1 += (1 - par) if tw else par
        return o0, o1

    def norm(self):
        return 2.0 ** (-self.ns - self.n * self.L)

    # ------------------------------------------------------------- any L, small n: the explicit matrix
    def explicit(self, beta):
        assert self.n <= 14
        X = np.arange(1 << self.n, dtype=np.uint64)
        o0, o1 = self.odd_counts(X)
        kmat = np.exp(-2.0 * beta * pc(np.bitwise_xor.outer(X, X)).astype(float))
        out = []
        for s in (0, 1):
            A = np.exp(-2.0 * beta * (o1 if (s and self.potential_twist) else o0))
            h = np.sqrt(A)
            T = h[:, None] * kmat * h[None, :]
            TL = np.linalg.matrix_power(T, self.L)
            tot = 0.0
            for c in self.cg:
                c2 = c ^ (self.u if s else 0)
                tot += float(TL[X.astype(np.int64), (X ^ np.uint64(c2)).astype(np.int64)].sum())
            out.append(tot * self.norm())
        return tuple(out)

    # ------------------------------------------------------------- L = 1, t = a
    def L1(self, beta, sumA=None):
        assert self.L == 1 and not self.potential_twist
        if sumA is None:
            X = np.arange(1 << self.n, dtype=np.uint64)
            o0, _ = self.odd_counts(X)
            sumA = float(np.exp(-2.0 * beta * o0).sum())
        out = []
        for s in (0, 1):
            ks = sum(math.exp(-2.0 * beta * bin(c ^ (self.u if s else 0)).count("1")) for c in self.cg)
            out.append(self.norm() * sumA * ks)
        return tuple(out)

    # ------------------------------------------------------------- L = 2, t = a: Walsh-Hadamard
    def L2_wht(self, beta, A=None, direct_check=False, twisted=True):
        assert self.L == 2 and not self.potential_twist
        n = self.n
        N = 1 << n
        W = np.arange(N, dtype=np.uint64)
        if A is None:
            o0, _ = self.odd_counts(W)
            A = np.exp(-2.0 * beta * o0.astype(float))
            del o0
        Ah = wht(A)
        Ah *= Ah
        auto = wht(Ah)
        auto /= N
        del Ah
        wt = pc(W)
        ktab = np.exp(-2.0 * beta * np.arange(n + 1))
        f = auto * ktab[wt]
        # the gather form sum_g sum_D k(D) k(D + c_g + s u) Auto(D): every term positive.  The twisted Z is taken
        # from it; its Fourier form below cancels to ~1e-16 of Z (check.out), which is all of Z_tw at large beta.
        def gather(s):
            tot = 0.0
            for c in self.cg:
                tot += float(np.dot(f, ktab[pc(W ^ np.uint64(c ^ (self.u if s else 0)))]))
            return tot * self.norm()
        Z1_gather = gather(1) if (twisted or direct_check) else None
        direct = (gather(0), Z1_gather) if direct_check else None
        fh = wht(f)
        del f
        e = math.exp(-2.0 * beta)
        khat = ((1 + e) ** (n - np.arange(n + 1)) * (1 - e) ** np.arange(n + 1))[wt]
        div = np.zeros(N, dtype=bool)
        for x in range(self.ns):
            div |= (pc(W & np.uint64(self.inc[x])) & 1).astype(bool)
        free = ~div
        odd = (pc(W & np.uint64(self.u)) & 1).astype(bool)
        term = fh * khat
        del fh, khat
        sp, sm = float(term[free & ~odd].sum()), float(term[free & odd].sum())
        Z0 = (sp + sm) * 2.0 ** (-3 * n)
        Z1_fourier = (sp - sm) * 2.0 ** (-3 * n)
        info = dict(nfree=int(free.sum()), auto0=float(auto[0]), Z1_fourier=Z1_fourier)
        return (Z0, Z1_gather), direct, info


def wht(a):
    """the Walsh-Hadamard transform sum_D a(D) (-1)^(w.D) of a float array of length 2^n (a new array)."""
    a = np.array(a, dtype=float)
    N = a.size
    h = 1
    while h < N:
        b = a.reshape(-1, 2, h)
        x = b[:, 0, :].copy()
        b[:, 0, :] += b[:, 1, :]
        np.subtract(x, b[:, 1, :], out=b[:, 1, :])
        h *= 2
    return a


def phi(Z):
    return (Z[0] - Z[1]) / (2 * Z[0])


# ===================================================================================== Q8: orbit kernels, lean traces
def q8_traces(per3, beta, batch=128):
    """(tr T, tr T1, tr T^2, tr T1^2), counting measure, for torus4.orbit_kernels' T (and the sheet-twisted T1:
    the plaquettes (0, 1) of the slice at x_0 = x_1 = -1 times z) on the slice per3; plus the number of orbits and the
    asymmetry of T on a sample."""
    g = t4.group("Q8"); n, mul, inv, retr, z = g["n"], g["mul"], g["inv"], g["retr"], g["minus"]
    w = np.exp(-beta * (1 - retr))
    sites = list(itertools.product(*[range(p) for p in per3]))
    sidx = {s: k for k, s in enumerate(sites)}
    def sh(s, mu):
        t = list(s); t[mu] = (t[mu] + 1) % per3[mu]; return tuple(t)
    links = [(s, mu) for s in sites for mu in range(3)]
    lidx = {l: k for k, l in enumerate(links)}
    nl, ns = len(links), len(sites)
    N = n ** nl
    codes = np.arange(N, dtype=np.int64)
    st = np.stack([(codes // n ** (nl - 1 - l)) % n for l in range(nl)], axis=1)
    base = n ** np.arange(nl - 1, -1, -1)
    ls = [sidx[l[0]] for l in links]; le = [sidx[sh(l[0], l[1])] for l in links]
    canon = codes.copy()
    for gg in itertools.product(range(n), repeat=ns):
        Y = np.stack([mul[mul[gg[ls[l]], st[:, l]], inv[gg[le[l]]]] for l in range(nl)], axis=1)
        canon = np.minimum(canon, Y @ base)
    reps, orb, sizes = np.unique(canon, return_inverse=True, return_counts=True)
    nO = len(reps)
    R = st[reps]
    V = np.zeros(nO); Vk = np.zeros(nO)
    for (mu, nu) in [(0, 1), (0, 2), (1, 2)]:
        for s in sites:
            p = mul[R[:, lidx[(s, mu)]], R[:, lidx[(sh(s, mu), nu)]]]
            p = mul[p, inv[R[:, lidx[(sh(s, nu), mu)]]]]
            p = mul[p, inv[R[:, lidx[(s, nu)]]]]
            V += 1 - retr[p]
            if (mu, nu) == (0, 1) and s[0] == per3[0] - 1 and s[1] == per3[1] - 1:
                Vk += 1 - retr[mul[z, p]]
            else:
                Vk += 1 - retr[p]
    C = w[mul[np.arange(n)[:, None], inv[np.arange(n)][None, :]]]
    M = np.zeros((nO, nO))
    for o0 in range(0, nO, batch):
        o1 = min(nO, o0 + batch); B = o1 - o0
        Vb = np.zeros((N, B))
        idx = np.nonzero((orb >= o0) & (orb < o1))[0]
        Vb[idx, orb[idx] - o0] = 1.0
        for l in range(nl):
            Vb = np.matmul(C, Vb.reshape(n ** l, n, n ** (nl - 1 - l) * B)).reshape(N, B)
        M[:, o0:o1] = Vb[reps, :]
        del Vb
    kf = n ** ns / sizes
    sq = np.sqrt(sizes.astype(float))
    out = []
    for VV in (V, Vk):
        d = np.exp(-beta * VV / 2) * sq
        trT = float(np.sum(d * d * np.diag(M) * kf))
        tr2 = 0.0
        for r0 in range(0, nO, 1024):
            r1 = min(nO, r0 + 1024)
            Tb = d[r0:r1, None] * M[r0:r1] * (kf * d)[None, :]
            tr2 += float(np.sum(Tb * Tb))
        out.append((trT, tr2))
    rng = np.random.default_rng(0)
    smp = rng.choice(nO, min(200, nO), replace=False)
    d = np.exp(-beta * V / 2) * sq
    Ts = d[smp, None] * M[smp][:, smp] * (kf[smp] * d[smp])[None, :]
    asym = float(np.max(np.abs(Ts - Ts.T)) / np.max(np.abs(Ts)))
    return out[0][0], out[1][0], out[0][1], out[1][1], nO, asym


# ===================================================================================== runs
def rel(a, b):
    return abs(a - b) / abs(b)


def run_check():
    say("# area_start.py check: the transfer formulas against brute force, the explicit matrix and torus4.py")
    say(f"# Z, Z_tw normalised (Haar probability), Lean's sheet; beta in {BETAS}")
    worst = {}
    def note(key, a, b):
        worst[key] = max(worst.get(key, 0.0), rel(a, b))
    # 1. Z2 brute force against the explicit matrix, along several axes
    tori = [dict(a=2, i=2, j=1, k=1), dict(a=2, i=1, j=2, k=1), dict(a=1, i=1, j=2, k=2), dict(a=1, i=2, j=2, k=1),
            dict(a=2, i=1, j=1, k=2), dict(a=3, i=2, j=1, k=1)]
    for per in tori:
        nl = 4 * int(np.prod(list(per.values())))
        for beta in (BETAS if nl <= 16 else [0.44, 2.0]):
            Zb = z2_brute(per, beta)
            for t in "aijk":
                S = Slice(per, t)
                if S.n > 12:
                    continue
                Ze = S.explicit(beta)
                note(f"brute vs explicit, {per} along {t}", Ze[0], Zb[0])
                note(f"brute vs explicit, {per} along {t} (tw)", Ze[1], Zb[1])
            # the frozen sheet when a and i have period 1
            if per["a"] == 1 and per["i"] == 1:
                m2 = per["j"] * per["k"]
                note(f"Phi frozen (1 - e^-2b m^2)/2, {per}", phi(Zb), (1 - math.exp(-2 * beta * m2)) / 2)
        say(f"{stamp()} brute force on {per}: {nl} links")
    # 2. the L = 1 and L = 2 formulas (t = a) against the explicit matrix, on slices of up to 12 links
    for per in [dict(a=1, i=1, j=2, k=2), dict(a=1, i=2, j=2, k=1), dict(a=1, i=2, j=1, k=2),
                dict(a=2, i=2, j=1, k=1), dict(a=2, i=1, j=2, k=1), dict(a=2, i=2, j=2, k=1), dict(a=2, i=1, j=2, k=2),
                dict(a=2, i=2, j=1, k=2)]:
        S = Slice(per, "a")
        for beta in BETAS:
            Ze = S.explicit(beta)
            if S.L == 1:
                Zf = S.L1(beta)
                note(f"L=1 formula vs explicit, slice {S.P}", Zf[0], Ze[0]); note(f"L=1 formula vs explicit, slice {S.P} (tw)", Zf[1], Ze[1])
            else:
                Zf, dr, info = S.L2_wht(beta, direct_check=True)
                note(f"L=2 Z: Fourier form vs explicit, slice {S.P}", Zf[0], Ze[0])
                note(f"L=2 Z_tw: gather form (used) vs explicit, slice {S.P}", Zf[1], Ze[1])
                note(f"L=2 Z: gather form vs explicit, slice {S.P}", dr[0], Ze[0])
                worst[f"L=2 Z_tw: Fourier form vs explicit, |difference| / Z (cancellation), slice {S.P}"] = max(
                    worst.get(f"L=2 Z_tw: Fourier form vs explicit, |difference| / Z (cancellation), slice {S.P}", 0.0),
                    abs(info['Z1_fourier'] - Ze[1]) / Ze[0])
        say(f"{stamp()} formulas on {per} (slice {S.P}, n = {S.n})")
    # 3. torus4.py (counting measure; their slice (p_i, 1, 1), cut = Lean a): tr(U_0^s T^L) / 2^(#links)
    for p in (1, 2, 4):
        for beta in BETAS:
            T, T1, U = t4.slice_kernels("Z2", (p, 1, 1), beta)
            Zt = t4.sector_Z_pow(T, T1, U, [1, 2, 3])
            for L in (1, 2, 3):
                per = dict(a=L, i=p, j=1, k=1)
                S = Slice(per, "a")
                if S.n > 12:
                    continue
                Ze = S.explicit(beta)
                nl = 4 * p * L
                note(f"torus4 vs explicit, (a:L, i:{p}, 1, 1)", Ze[0], Zt[((0, 0, 0, 0), L)] / 2.0 ** nl)
                note(f"torus4 vs explicit, (a:L, i:{p}, 1, 1) (tw)", Ze[1], Zt[((0, 1, 0, 0), L)] / 2.0 ** nl)
    say(f"{stamp()} torus4 Z2 slices")
    # 4. torus4.brute (their axes (i, a, m, j), sheet on (0, 1)) against ours, two tori
    for per in [dict(a=2, i=2, j=1, k=1), dict(a=1, i=1, j=2, k=2)]:
        for beta in (0.44, 2.0):
            nl = 4 * int(np.prod(list(per.values())))
            per4 = (per["i"], per["a"], per["j"], per["k"])
            Zt0 = t4.brute("Z2", per4, beta, False, []) / 2.0 ** nl
            Zt1 = t4.brute("Z2", per4, beta, True, []) / 2.0 ** nl
            Zb = z2_brute(per, beta)
            note("torus4.brute vs z2_brute", Zb[0], Zt0); note("torus4.brute vs z2_brute (tw)", Zb[1], Zt1)
    say(f"{stamp()} torus4.brute")
    # 5. Q8: the lean traces against torus4.orbit_kernels and torus4.brute
    for beta in (0.25, 1.0, 4.0):
        a = q8_traces((1, 1, 1), beta)
        T, T1, U, nO, asym = t4.orbit_kernels("Q8", (1, 1, 1), beta)
        note("Q8 q8_traces vs orbit_kernels, (1,1,1) tr T", a[0], float(np.trace(T)))
        note("Q8 q8_traces vs orbit_kernels, (1,1,1) tr T1^2", a[3], float(np.sum(T1 * T1.T)))
        # brute: torus (a:1, i:1, j:2, k:1) = their per4 (1, 1, 1, 2), cut along j: tr(T^2), tr(T1^2) on (1,1,1)
        Bt0 = t4.brute("Q8", (1, 1, 1, 2), beta, False, []); Bt1 = t4.brute("Q8", (1, 1, 1, 2), beta, True, [])
        note("Q8 tr T^2 (1,1,1) vs brute (1,1,1,2)", a[2], Bt0); note("Q8 tr T1^2 (1,1,1) vs brute (1,1,1,2)", a[3], Bt1)
        b = q8_traces((1, 1, 2), beta)
        Bs0 = t4.brute("Q8", (1, 1, 2, 1), beta, False, []); Bs1 = t4.brute("Q8", (1, 1, 2, 1), beta, True, [])
        note("Q8 tr T (1,1,2) vs brute (1,1,2,1)", b[0], Bs0); note("Q8 tr T1 (1,1,2) vs brute (1,1,2,1)", b[1], Bs1)
        say(f"{stamp()} Q8 at beta {beta}: (1,1,2) has {b[4]} orbits, asymmetry of T {b[5]:.1e}")
    say("")
    say("## worst relative differences")
    for k_, v in worst.items():
        say(f"  {v:9.2e}  {k_}")
    say(f"{stamp()} done")


def run_z2():
    say("# area_start.py z2: the area start of FamilyAreaStart for Z2, m = 2, c0 = 1 (K = 1, b = 2)")
    say("# x0 = (a:1, i:1, j:2, k:2), y0 = (a:1, i:2, j:2, k:2), x1 = the cube 2^4; Z normalised (Haar probability)")
    say("# theta = Phi(x0) Z(x0) / Z(x1)^(1/4);  theta_J = Phi(x0) e^(24 beta) Z(x0)  (N_p(x0) = 6 vol = 24)")
    Sx0 = Slice(dict(a=1, i=1, j=2, k=2), "a")
    Sy0 = Slice(dict(a=1, i=2, j=2, k=2), "a")
    Sx1 = Slice(dict(a=2, i=2, j=2, k=2), "a")
    say(f"# slices: x0 {Sx0.P} n = {Sx0.n}; y0 {Sy0.P} n = {Sy0.n}, {len(Sy0.cg)} gauge masks; x1 {Sx1.P} n = {Sx1.n}, u has "
        f"{bin(Sx1.u).count('1')} links")
    W = np.arange(1 << 24, dtype=np.uint64)
    o0, _ = Sx1.odd_counts(W)
    del W
    rows = []
    for beta in BETAS:
        A = np.exp(-2.0 * beta * o0.astype(float))
        sumA = float(A.sum())
        Zx0 = z2_brute(dict(a=1, i=1, j=2, k=2), beta)
        Zx0t = Sx0.L1(beta)
        Zy0 = Sy0.L1(beta, sumA=sumA)
        Zx1, dr, info = Sx1.L2_wht(beta, A=A, direct_check=(beta in (0.44, 4.0)))
        del A
        P0, Py, P1 = phi(Zx0), phi(Zy0), phi(Zx1)
        F0, Fy, F1 = P0 * Zx0[0], Py * Zy0[0], P1 * Zx1[0]
        rate = Zx1[0] ** 0.25
        theta = F0 / rate
        thJ = P0 * math.exp(24 * beta) * Zx0[0]
        row = dict(beta=beta, Zx0=Zx0[0], P0=P0, P0c=(1 - math.exp(-8 * beta)) / 2, Zy0=Zy0[0], Py=Py, Zx1=Zx1[0], P1=P1,
                   step_i=math.log(F0 ** 2 / Fy), step_a=math.log(Fy ** 2 / F1),
                   sub_i=math.log(Zx0[0] ** 2 / Zy0[0]), sub_a=math.log(Zy0[0] ** 2 / Zx1[0]),
                   theta=theta, theta4=theta ** 4, thJ=thJ, rate=rate, jensen=math.log(rate) + 24 * beta,
                   x0chk=max(rel(Zx0t[0], Zx0[0]), rel(Zx0t[1], Zx0[1])),
                   gchk=(rel(dr[0], Zx1[0]) if dr else None), nfree=info["nfree"],
                   fourier_tw=abs(info["Z1_fourier"] - Zx1[1]) / Zx1[0])
        rows.append(row)
        say(f"{stamp()} beta {beta}: Phi(x0) {P0:.6g}, Phi(y0) {Py:.6g}, Phi(x1) {P1:.6g}, theta {theta:.6g}, theta_J {thJ:.6g}"
            + (f", gather check {row['gchk']:.1e}" if dr else ""))
    say("")
    say(f"divergence-free w on the 2x2x2 slice: {rows[0]['nfree']} (2^17 = {2 ** 17})")
    say("")
    say("## table 1: the three tori")
    say("| beta | Z(x0) | Phi(x0) | (1-e^-8b)/2 | Z(y0) | Phi(y0) | Z(x1) | Phi(x1) |")
    say("|---|---|---|---|---|---|---|---|")
    for r in rows:
        say(f"| {r['beta']} | {r['Zx0']:.6e} | {r['P0']:.6f} | {r['P0c']:.6f} | {r['Zy0']:.6e} | {r['Py']:.6f} | {r['Zx1']:.6e} | {r['P1']:.6e} |")
    say("")
    say("## table 2: the chain on the numbers (log of RHS/LHS; >= 0 is the Lean inequality)")
    say("| beta | step i: (Phi Z)(x0)^2 / (Phi Z)(y0) | step a: (Phi Z)(y0)^2 / (Phi Z)(x1) | Z(x0)^2/Z(y0) | Z(y0)^2/Z(x1) |")
    say("|---|---|---|---|---|")
    for r in rows:
        say(f"| {r['beta']} | {r['step_i']:+.6f} | {r['step_a']:+.6f} | {r['sub_i']:+.6f} | {r['sub_a']:+.6f} |")
    say("")
    say("## table 3: the start")
    say("| beta | rate Z(x1)^(1/4) | log rate + 24 beta (Jensen: >= 0) | theta | theta^4 | Phi(x1) | Phi(x1) <= theta^4 | theta_J | start (theta < 1) | theta_J < 1 |")
    say("|---|---|---|---|---|---|---|---|---|---|")
    for r in rows:
        say(f"| {r['beta']} | {r['rate']:.6e} | {r['jensen']:+.4f} | {r['theta']:.6f} | {r['theta4']:.6e} | {r['P1']:.6e} | "
            f"{'yes' if r['P1'] <= r['theta4'] * (1 + 1e-12) else 'NO'} | {r['thJ']:.6f} | {'holds' if r['theta'] < 1 else 'fails'} | "
            f"{'yes' if r['thJ'] < 1 else 'no'} |")
    say("")
    say(f"x0 by L=1 formula against brute force: worst {max(r['x0chk'] for r in rows):.1e}")
    gc = [r['gchk'] for r in rows if r['gchk'] is not None]
    say(f"cube Z: Fourier form against the gather sum over the 256 gauge masks (beta 0.44, 4): worst {max(gc):.1e}")
    say(f"cube Z_tw (gather form, used): its Fourier form differs by at most {max(r['fourier_tw'] for r in rows):.1e} of Z")
    # where theta and theta_J cross 1, by bisection between the grid points that bracket it
    def theta_of(beta):
        A = np.exp(-2.0 * beta * o0.astype(float))
        Zx0 = z2_brute(dict(a=1, i=1, j=2, k=2), beta)
        Zx1, _, _ = Sx1.L2_wht(beta, A=A, twisted=False)
        return phi(Zx0) * Zx0[0] / Zx1[0] ** 0.25
    def thetaJ_of(beta):
        Zx0 = z2_brute(dict(a=1, i=1, j=2, k=2), beta)
        return phi(Zx0) * math.exp(24 * beta) * Zx0[0]
    for which, f, key, its in (("theta", theta_of, "theta", 22), ("theta_J", thetaJ_of, "thJ", 40)):
        lo = hi = None
        for r0, r1 in zip(rows, rows[1:]):
            if (r0[key] - 1) * (r1[key] - 1) <= 0:
                lo, hi = r0["beta"], r1["beta"]
                break
        if lo is None and rows[0][key] >= 1:
            lo, hi = 1e-6, rows[0]["beta"]
        if lo is None:
            say(f"{which} = 1: no crossing on the grid ({rows[0][key]:.4g} ... {rows[-1][key]:.4g})")
            continue
        flo = f(lo)
        for _ in range(its):
            mid = (lo + hi) / 2
            fm = f(mid)
            if (flo - 1) * (fm - 1) <= 0:
                hi = mid
            else:
                lo, flo = mid, fm
        say(f"{which} = 1 at beta = {(lo + hi) / 2:.6f}")
    say(f"{stamp()} done")


def run_q8():
    say("# area_start.py q8: the slab x0 = (a:1, i:1, j:2, k:2) for Q8, by transfer along j (period 2)")
    say("# slice (i:1, a:1, k:2) = torus4 axes (0, 1, 2); the sheet is spatial: torus4's T1 in every j-slice")
    say("# Z = tr(T^2) / 8^16, Z_tw = tr(T1^2) / 8^16; theta_J = Phi(x0) e^(24 beta) Z(x0)")
    say("| beta | Z(x0) | Phi(x0) | Z_tw/Z | theta_J | theta_J < 1 | log(e^(24 b) Z) |")
    say("|---|---|---|---|---|---|---|")
    for beta in BETAS:
        trT, trT1, tr2, tr12, nO, asym = q8_traces((1, 1, 2), beta)
        Z = (tr2 / 8.0 ** 16, tr12 / 8.0 ** 16)
        P0 = phi(Z)
        thJ = P0 * math.exp(24 * beta) * Z[0]
        say(f"| {beta} | {Z[0]:.6e} | {P0:.6f} | {Z[1] / Z[0]:.6f} | {thJ:.6g} | {'yes' if thJ < 1 else 'no'} | {math.log(Z[0]) + 24 * beta:+.4f} |")
        sys.stderr.write(f"{stamp()} beta {beta}: {nO} orbits, asym {asym:.1e}\n")
    say(f"# {nO} gauge orbits on the slice; asymmetry of T on a sample {asym:.1e}; {stamp()}")


def ising_norm(m, beta):
    """the 2D Ising model on the m x m torus, price 1 - s s' per bond, normalised: 2^(-m^2) sum exp(-beta sum price)."""
    rows = np.arange(1 << m)
    spins = 1 - 2 * ((rows[:, None] >> np.arange(m)[None, :]) & 1)
    intra = np.sum(spins * np.roll(spins, 1, axis=1), axis=1)
    inter = spins @ spins.T
    T = np.exp(-beta * (m - intra) / 2)[:, None] * np.exp(-beta * (m - inter)) * np.exp(-beta * (m - intra) / 2)[None, :]
    return float(np.trace(np.linalg.matrix_power(T, m))) / 2.0 ** (m * m)


def run_slabs():
    say("# area_start.py slabs: Z2 slabs x0 = (a:1, i:1, j:m, k:m), m = 2, 3, 4, by transfer along j; theta_J(m, beta)")
    say("# theta_J = Phi(x0) e^(6 beta m^2) Z(x0) is sufficient for the start on every chain to the cube m^4 (Jensen on the")
    say("# cube); check: Z(x0) = Z_Ising(m)^2 Z_gauge2D(m), Z_gauge2D = (e^-b cosh b)^(m^2) (1 + tanh^(m^2) b), Phi frozen")
    say("| m | beta | Z(x0) | Phi(x0) | frozen (1-e^-2bm^2)/2 | closed-form Z rel. diff | log10 theta_J | theta_J < 1 |")
    say("|---|---|---|---|---|---|---|---|")
    for m in (2, 3, 4):
        S = Slice(dict(a=1, i=1, j=m, k=m), "j")
        for beta in BETAS:
            Z = S.explicit(beta)
            P0 = phi(Z)
            zg = (math.exp(-beta) * math.cosh(beta)) ** (m * m) * (1 + math.tanh(beta) ** (m * m))
            cf = ising_norm(m, beta) ** 2 * zg
            lthJ = math.log(P0) + 6 * beta * m * m + math.log(Z[0])
            say(f"| {m} | {beta} | {Z[0]:.6e} | {P0:.6f} | {(1 - math.exp(-2 * beta * m * m)) / 2:.6f} | {rel(Z[0], cf):.1e} | "
                f"{lthJ / math.log(10):+.3f} | {'yes' if lthJ < 0 else 'no'} |")
        # the largest beta with theta_J < 1
        lo, hi = 1e-6, 1.0
        def f(b):
            Zb = S.explicit(b)
            return phi(Zb) * math.exp(6 * b * m * m) * Zb[0]
        for _ in range(40):
            mid = (lo + hi) / 2
            if f(mid) < 1:
                lo = mid
            else:
                hi = mid
        say(f"| {m} | theta_J = 1 at beta = {lo:.6f} (beta m^2 = {lo * m * m:.4f}) | | | | | | |")
        say(f"# {stamp()} m = {m}: slice {S.P}, n = {S.n}")


if __name__ == "__main__":
    {"check": run_check, "z2": run_z2, "q8": run_q8, "slabs": run_slabs}[sys.argv[1]]()
