"""start_test.py: does a start of the induction across scales exist on exact small tori, and which quantity binds?

The question (ym_gap/PLAN.md, "How it closes against their proof ... (2026-11-18)", item 5): "One scale: a torus where
Phi and the no-flux defect are small ... and the defects R_k controlled along the chain from there."  Lab numbers for
finite groups (Z2, Q8, 2T, Z3, Delta(27)) on tori 1 x 1 x 1 x L, 2 x 1 x 1 x L, 4 x 1 x 1 x L; not proofs, not SU(2).

Geometry (torus4.py header).  The 4D axes are (i, j, k, a) = their (0, 1, 2, 3); the cut, and the Lean's time axis
`a` (TorusTwist), is axis 3; the Lean's `i` is slice axis 0.  The Lean's sheet (TorusTwist.xsheetTwist: the (i, a)
plaquettes at x_a = -1, x_i = -1) is then a twist on a plane through the cut, i.e. the insertion of the centre
symmetry U_0 (the i-links at x_i = -1 times z):  Z_twisted(z^k; L) = tr(U_0^k T^L),  T the untwisted slice kernel.
So, with P_e the projector on U_0 = omega^e (electric flux e along i):
    Z0(L) = (1/q) sum_k Z_twisted(z^k; L) = tr(P_0 T^L)          (FluxSplit.noFlux, VortexBlock xvortexDeficit_eq_noFlux)
    Phi(L) = 1 - Z0/Z = Z_e(L)/Z(L),   Z_e = Z - Z0 = sum_{e != 0} tr(P_e T^L)   (TorusTwist.xvortexDeficit)
T commutes with U_0, so T is block diagonal on the U_0 cycles: the no-flux block and the q - 1 flux blocks are
diagonalised separately (no cancellation between sectors).  With lambda the largest eigenvalue (the no-flux vacuum),
    E0(L) = sum_{no-flux, excited} (lam/lambda)^L,   Se(L) = sum_{flux} (lam/lambda)^L,
    Phi = Se/(1 + E0 + Se),   d(L) = 2 log Z(L) - log Z(2L),   d0(L) = 2 log Z0(L) - log Z0(2L).
The chain along a from period L0: m(L0, K) = -log Phi(L0) - sum_{k<K} 2^{-k-1} d(2^k L0)  (task statement); the sum
telescopes, m(L0, K) = -log Z_e(L0) + 2^{-K} log Z(2^K L0), decreasing in K, with limit m(L0, inf) = -log Se(L0).

Checks: (0) torus4.py reproduces numbers of scratch_vortex_letter/*.out; (1) the block spectra against traces by
matrix powers (sums of positive terms) and against the sum over every configuration of tiny tori; (2) the Lean
inequalities double_a, double_i, quad on the numbers.

Run:  research_tools/python/bin/python3 start_test.py main      > start_test.out
      research_tools/python/bin/python3 start_test.py q8_211    > start_test_q8_211.out   (Q8 on the slice 2 x 1 x 1)
"""
import os, sys, time, math, itertools, json
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import torus4 as t4

VL = os.path.join(HERE, "..", "scratch_vortex_letter")
BETAS = [0.1, 0.25, 0.5, 1.0, 2.0, 3.0, 4.0, 6.0, 8.0]
LS = list(range(1, 17))
L0S = [1, 2, 4, 8, 16]
KS = [1, 2, 3, 4, 8, 16]
T_START = time.time()


def say(*a):
    print(*a)
    sys.stdout.flush()


def el():
    return f"[{time.time() - T_START:6.1f} s]"


# ===================================================================================== kernels
def build(gname, per3, beta, keep_T1=False):
    """T (symmetrised), the centre maps U = [U_0, U_1, U_2], q, a basis label (and T1 if keep_T1, for repro)."""
    T1 = None
    if gname in ("Z2", "Q8", "2T"):
        q = 2
        if gname == "Q8" and per3 != (1, 1, 1):
            T, T1, U, nO, asym = t4.orbit_kernels("Q8", per3, beta, batch=256)
            basis = f"{nO} orbits of the gauge group (orbit_kernels)"
        else:
            red = gname != "Z2"
            T, T1, U = t4.slice_kernels(gname, per3, beta, reduce=red)
            basis = (f"{T.shape[0]} conjugation orbits" if red else f"{T.shape[0]} states")
    else:
        G = t4.group_q3(gname)
        Ts, U, nO, asym = t4.kernels(G, per3, beta)
        T, q = Ts[0], G["q"]
        T1 = Ts[1] if keep_T1 else None
        basis = f"{nO} orbits of the gauge group (kernels)"
    T = (T + T.T) / 2
    if not keep_T1:
        T1 = None
    return T, [np.asarray(u) for u in U], q, basis, T1


def cycles(perm, q):
    n = len(perm)
    seen = np.zeros(n, bool)
    fixed, reps = [], []
    for x in range(n):
        if seen[x]:
            continue
        c = [x]
        y = int(perm[x])
        while y != x:
            c.append(y)
            y = int(perm[y])
        seen[c] = True
        if len(c) == 1:
            fixed.append(x)
        else:
            assert len(c) == q, (len(c), q)
            reps.append(x)
    F = np.array(fixed, dtype=np.int64)
    C = [np.array(reps, dtype=np.int64)]
    for d in range(1, q):
        C.append(perm[C[-1]])
    return F, C


def invariance_error(T, perm):
    n = T.shape[0]
    idx = np.arange(n) if n <= 3000 else np.random.default_rng(0).choice(n, 400, replace=False)
    A = T[np.ix_(perm[idx], perm)]
    B = T[idx][:, np.arange(n)]
    return float(np.max(np.abs(A - B)) / np.max(np.abs(T)))


def blocks(T, perm, q):
    """eigenvalues of T on the no-flux block (U_0 = 1) and on the flux blocks (U_0 = omega^e, e != 0)."""
    F, C = cycles(perm, q)
    om = np.exp(2j * np.pi / q)
    A = T[np.ix_(F, F)]
    Bm = math.sqrt(q) * T[np.ix_(F, C[0])]
    Cm = sum(T[np.ix_(C[0], C[d])] for d in range(q))
    B0 = np.block([[A, Bm], [Bm.T, Cm]]) if len(F) else Cm
    lam0 = np.sort(np.linalg.eigvalsh((B0 + B0.T) / 2))[::-1]
    lame = []
    for e in range(1, q):
        if q == 2:
            H = T[np.ix_(C[0], C[0])] - T[np.ix_(C[0], C[1])]
            H = (H + H.T) / 2
        else:
            H = sum(om ** (d * e) * T[np.ix_(C[0], C[d])] for d in range(q))
            H = (H + H.conj().T) / 2
        lame.append(np.linalg.eigvalsh(H))
    lame = np.sort(np.concatenate(lame))[::-1]
    return lam0, lame, len(F), len(C[0])


class Spec:
    """the partition functions of the tori (slice) x L from the block spectra (counting measure)."""

    def __init__(self, lam0, lame, q):
        self.q = q
        self.lmax = float(lam0[0])
        self.loglmax = math.log(self.lmax)
        self.r0 = np.clip(lam0[1:] / self.lmax, 0, None)
        self.re = np.clip(lame / self.lmax, 0, None)
        self.g0 = float(self.r0[0]) if len(self.r0) else 0.0      # first excited no-flux ratio
        self.ge = float(self.re[0])                              # top flux ratio: the asymptotic time letter

    def E0(self, L):
        return float(np.sum(self.r0 ** float(L)))

    def Se(self, L):
        return float(np.sum(self.re ** float(L)))

    def logZ(self, L):
        return L * self.loglmax + math.log1p(self.E0(L) + self.Se(L))

    def logZ0(self, L):
        return L * self.loglmax + math.log1p(self.E0(L))

    def Phi(self, L):
        s = self.Se(L)
        return s / (1 + self.E0(L) + s)

    def logPhi(self, L):
        s = self.Se(L)
        return (math.log(s) if s > 0 else -math.inf) - math.log1p(self.E0(L) + s)

    def d(self, L):
        return 2 * math.log1p(self.E0(L) + self.Se(L)) - math.log1p(self.E0(2 * L) + self.Se(2 * L))

    def d0(self, L):
        return 2 * math.log1p(self.E0(L)) - math.log1p(self.E0(2 * L))

    def margin(self, L0, K):
        if K == "inf":
            s = self.Se(L0)
            return -math.log(s) if s > 0 else math.inf
        return -self.logPhi(L0) - sum(2.0 ** (-k - 1) * self.d(2 ** k * L0) for k in range(K))

    def delta(self, L0, K):
        return sum(2.0 ** (-k - 1) * self.d(2 ** k * L0) for k in range(K))

    def delta0(self, L0, K):
        return sum(2.0 ** (-k - 1) * self.d0(2 ** k * L0) for k in range(K))

    def Lstar(self, cap=2 ** 50):
        """least L0 >= 1 with Se(L0) < 1 (positive margin for every K); Se decreases in L0."""
        if self.Se(1) < 1:
            return 1
        lo, hi = 1, 2
        while self.Se(hi) >= 1:
            lo, hi = hi, 2 * hi
            if hi > cap:
                return None
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if self.Se(mid) < 1:
                hi = mid
            else:
                lo = mid
        return hi


def matrix_powers(T, U0, q, lmax, Lmax):
    """tr(U_0^k (T/lambda)^L) for k < q, L <= Lmax, by matrix powers (entries positive, no cancellation)."""
    n = T.shape[0]
    ids = np.arange(n)
    pk = [ids]
    for k in range(1, q):
        pk.append(U0[pk[-1]])
    P = T / lmax
    out = {}
    if Lmax <= 4 and n > 5000:
        P2 = P @ P
        for k in range(q):
            out[(k, 1)] = float(P[pk[k], ids].sum())
            out[(k, 2)] = float(np.sum(P[pk[k], :] * P))
            out[(k, 3)] = float(np.sum(P2[pk[k], :] * P))
            out[(k, 4)] = float(np.sum(P2[pk[k], :] * P2))
        del P2
    else:
        A = np.eye(n)
        for L in range(1, Lmax + 1):
            A = A @ P
            for k in range(q):
                out[(k, L)] = float(A[pk[k], ids].sum())
    return out


def three_flux(T, U, q, lmax):
    """populations of the 'electric flux' sectors e = (e_i, e_j, e_k) of U_0, U_1, U_2 (full eigh): n_e[j] per eigenvector."""
    w, V = np.linalg.eigh(T)
    n = T.shape[0]
    ids = np.arange(n)
    pw = []
    for c in range(3):
        lst = [ids]
        for k in range(1, q):
            lst.append(U[c][lst[-1]])
        pw.append(lst)
    om = np.exp(2j * np.pi / q)
    ov = {}
    for kk in itertools.product(range(q), repeat=3):
        p = ids
        for c in range(3):
            p = pw[c][kk[c]][p]
        ov[kk] = np.einsum("ij,ij->j", V, V[p, :])
    pops = {}
    for e in itertools.product(range(q), repeat=3):
        acc = np.zeros(n, complex)
        for kk, o in ov.items():
            acc += om ** (-sum(a * b for a, b in zip(kk, e))) * o
        pops[e] = (acc / q ** 3).real
    r = np.clip(w / lmax, 0, None)
    return r, pops


def flux_classes(r, pops, L, q):
    """E000 (no flux anywhere, excited), E0x (no flux along i, flux along j or k), Si0 (flux along i only), Six."""
    out = dict(E000=-1.0, E0x=0.0, Si0=0.0, Six=0.0)
    rl = r ** L
    for e, nvec in pops.items():
        s = float(np.dot(nvec, rl))
        if e[0] == 0:
            out["E000" if e[1:] == (0, 0) else "E0x"] += s
        else:
            out["Si0" if e[1:] == (0, 0) else "Six"] += s
    return out


# ===================================================================================== one case
def case(gname, per3, beta, decompose=True, Lmp=None, pre=None):
    t0 = time.time()
    T, U, q, basis, _ = pre if pre is not None else build(gname, per3, beta)
    n = T.shape[0]
    inv = invariance_error(T, U[0])
    lam0, lame, nF, nC = blocks(T, U[0], q)
    trT = float(np.trace(T))
    tr_err = abs(lam0.sum() + lame.sum() - trT) / trT
    sp = Spec(lam0, lame, q)
    if Lmp is None:
        Lmp = 16 if n <= 3000 else (8 if n <= 5000 else 4)
    mp = matrix_powers(T, U[0], q, sp.lmax, Lmp)
    # compare: Z/lambda^L = 1 + E0 + Se; (1/q) sum_k tr(U^k T^L)/lambda^L = 1 + E0
    errZ, errZ0, errPhi = 0.0, 0.0, 0.0
    for L in range(1, Lmp + 1):
        z = mp[(0, L)]
        z0 = sum(mp[(k, L)] for k in range(q)) / q
        ze, ze0 = 1 + sp.E0(L) + sp.Se(L), 1 + sp.E0(L)
        errZ = max(errZ, abs(z - ze) / ze)
        errZ0 = max(errZ0, abs(z0 - ze0) / ze0)
        errPhi = max(errPhi, abs((1 - z0 / z) - sp.Phi(L)))
    # double_a on the matrix-power numbers (independent of the block split)
    ra = []
    for L in range(1, Lmp // 2 + 1):
        z, z2 = mp[(0, L)], mp[(0, 2 * L)]
        ph = 1 - sum(mp[(k, L)] for k in range(q)) / q / z
        ph2 = 1 - sum(mp[(k, 2 * L)] for k in range(q)) / q / z2
        if ph > 1e-9 and ph2 > 1e-9:
            # Phi(2L) <= Phi(L)^2 Z(L)^2 / Z(2L); log ratio, <= 0 when it holds
            ra.append((L, math.log(ph2) - 2 * math.log(ph) - (2 * math.log(z) - math.log(z2))))
    dec = None
    if decompose:
        r, pops = three_flux(T, U, q, sp.lmax)
        dec = {L0: flux_classes(r, pops, L0, q) for L0 in [1, 2, 4]}
    sp.dec = dec
    info = dict(group=gname, slice=per3, beta=beta, q=q, basis=basis, n=n, nF=nF, nC=nC, inv=inv, tr_err=tr_err,
                errZ=errZ, errZ0=errZ0, errPhi=errPhi, Lmp=Lmp, ra=ra, dec=dec, secs=time.time() - t0,
                lam0=lam0, lame=lame)
    del T
    return sp, info


# ===================================================================================== reporting
def verdict(sp, L0):
    """'start' if m(L0, inf) > 0; else 'Phi' if Phi(L0) > (q-1)/(2q) (more than half its ceiling), else 'd0'.
    With the three-direction split: '/jk' when the no-flux excited population E0 is mostly flux along j, k (E0x >
    E000), '/glue' when it is mostly the sector with no flux at all (E000 >= E0x)."""
    m = sp.margin(L0, "inf")
    if m > 0:
        v = "start"
    else:
        phi = sp.Phi(L0)
        ceil = (sp.q - 1) / sp.q
        v = "Phi" if phi > ceil / 2 else "d0"
    dec = getattr(sp, "dec", None)
    if v != "start" and dec and L0 in dec:
        c = dec[L0]
        v += "/jk" if c["E0x"] > c["E000"] else "/glue"
    return v


def report_case(sp, info):
    q = info["q"]
    say(f"--- {info['group']} slice {info['slice']} beta={info['beta']}  ({info['basis']}; U_0: {info['nF']} fixed, "
        f"{info['nC']} cycles of {q}; {info['secs']:.1f} s) {el()}")
    say(f"    checks: T U_0-invariant to {info['inv']:.1e}; block traces vs tr T {info['tr_err']:.1e}; against matrix "
        f"powers L<={info['Lmp']}: Z {info['errZ']:.1e}, Z0 {info['errZ0']:.1e} (relative), Phi {info['errPhi']:.1e} (absolute)")
    if info["ra"]:
        worst = max(v for _, v in info["ra"])
        say(f"    double_a on the matrix-power numbers, L=1..{len(info['ra'])}: log[Phi(2L) / (Phi(L)^2 Z(L)^2/Z(2L))] "
            f"max {worst:+.3e} (holds when <= 0): " + " ".join(f"{v:+.2e}" for _, v in info["ra"]))
    say(f"    spectrum: lambda = e^{sp.loglmax:.6f}; first excited no-flux ratio {sp.g0:.6e} (no-flux gap "
        f"{-math.log(sp.g0) if sp.g0 > 0 else math.inf:.4f}); top flux ratio (asymptotic time letter) {sp.ge:.6e} "
        f"(flux gap {-math.log(sp.ge) if sp.ge > 0 else math.inf:.4f}); flux multiplicity at top "
        f"{int(np.sum(np.abs(sp.re - sp.ge) < 1e-9 * max(sp.ge, 1e-300)))}")
    say("     L   Phi(L)       Phi^(1/L)   d(L)        d0(L)       E0(L)       Se(L)")
    for L in LS:
        ph = sp.Phi(L)
        say(f"    {L:2d}   {ph:.4e}   {ph ** (1 / L) if ph > 0 else 0:.6f}   {sp.d(L):.4e}  {sp.d0(L):.4e}  "
            f"{sp.E0(L):.4e}  {sp.Se(L):.4e}")
    say("    margins m(L0, K) = -log Phi(L0) - sum_{k<K} 2^{-k-1} d(2^k L0); last column K = inf (= -log Se(L0)); "
        "p = exp(-m(inf)/L0)")
    say("     L0  " + "  ".join(f"K={K:<6}" for K in KS) + "  K=inf     check K=60   p(inf)    Phi(L0)   "
        "delta0(inf) h=log((1-Phi)/Phi) verdict")
    for L0 in L0S:
        ms = [sp.margin(L0, K) for K in KS]
        mi = sp.margin(L0, "inf")
        m60 = sp.margin(L0, 60)
        d0i = math.log1p(sp.E0(L0))
        say(f"    {L0:3d}  " + "  ".join(f"{m:+.3e}" for m in ms) + f"  {mi:+.3e}  {m60 - mi:+.1e}   "
            f"{math.exp(-mi / L0):.4e}  {sp.Phi(L0):.3e}  {d0i:.3e}   {math.log((1 - sp.Phi(L0)) / sp.Phi(L0)):+.3e}       "
            f"{verdict(sp, L0)}")
    Ls = sp.Lstar()
    say(f"    L* (least L0 with positive margin for every K) = {Ls}" +
        (f"; there p = {math.exp(-sp.margin(Ls, 'inf') / Ls):.6f}, Phi(L*) = {sp.Phi(Ls):.3e}" if Ls else ""))
    if info["dec"]:
        say("    the flux of the three directions (U_0, U_1, U_2), populations at period L0 in units of the vacuum:")
        say("     L0  E000 (no flux, excited)  E0x (flux along j,k only)  Si0 (flux along i only)  Six (i and j/k)   "
            "| check E0, Se")
        for L0, c in info["dec"].items():
            say(f"    {L0:3d}  {c['E000']:.4e}             {c['E0x']:.4e}                 {c['Si0']:.4e}              "
                f"{c['Six']:.4e}      | {abs(c['E000'] + c['E0x'] - sp.E0(L0)):.1e} {abs(c['Si0'] + c['Six'] - sp.Se(L0)):.1e}")


def area_chain(specs, beta, slices, L0, q):
    """the Lean chain xvortexDeficit_chain on slices (1,1,1) -> (2,1,1) -> (4,1,1): x_k = (2^k,1,1; 2^k L0),
    y_k = (2^{k+1},1,1; 2^k L0); log R_k = 2 [2 log Z(x_k) - log Z(y_k)] + [2 log Z(y_k) - log Z(x_{k+1})]."""
    K = len(slices) - 1
    lz = lambda s, L: specs[(s, beta)].logZ(L)
    out = []
    logR = []
    for k in range(K):
        a, b = slices[k], slices[k + 1]
        La = 2 ** k * L0
        di = 2 * lz(a, La) - lz(b, La)
        da = 2 * lz(b, La) - lz(b, 2 * La)
        logR.append(2 * di + da)
    lphi0 = specs[(slices[0], beta)].logPhi(L0)
    for Kk in range(1, K + 1):
        mA = -lphi0 - sum(4.0 ** (-k - 1) * logR[k] for k in range(Kk))
        bound = 4 ** Kk * lphi0 + sum(4 ** (Kk - 1 - k) * logR[k] for k in range(Kk))
        actual = specs[(slices[Kk], beta)].logPhi(2 ** Kk * L0)
        out.append((Kk, mA, math.exp(-mA / L0), actual, bound))
    return out, logR


def lean_checks(specs, beta, pairs):
    """double_i: Phi(x') <= Phi(x)^2 Z(x)^2/Z(x') for x = (s;L), x' = (s';L), s' doubles the i period;
    quad: Phi(x'') <= Phi(x)^4 (Z(x)^2/Z(x'))^2 Z(x')^2/Z(x''), x'' = (s'; 2L)."""
    res = []
    for (s, s2) in pairs:
        A, B = specs[(s, beta)], specs[(s2, beta)]
        wi, wq = -math.inf, -math.inf
        for L in LS:
            di = 2 * A.logZ(L) - B.logZ(L)
            vi = B.logPhi(L) - 2 * A.logPhi(L) - di
            da = 2 * B.logZ(L) - B.logZ(2 * L)
            vq = B.logPhi(2 * L) - 4 * A.logPhi(L) - 2 * di - da
            wi, wq = max(wi, vi), max(wq, vq)
        res.append((s, s2, wi, wq))
    return res


# ===================================================================================== section 0: reproduce theirs
def their_lines(fname, header, nlines=4):
    lines = open(os.path.join(VL, fname)).read().splitlines()
    for k, l in enumerate(lines):
        if l.startswith(header):
            return lines[k + 1:k + 1 + nlines]
    return None


def repro():
    say("== 0. torus4.py against the receipts of scratch_vortex_letter/ (their numbers, then ours)")
    for (gname, per3, beta, red, hdr) in [
            ("Z2", (2, 1, 1), 0.44, False, "Z2 slice (pi,pa,pm)=(2, 1, 1) (64 states) beta=0.44:"),
            ("Q8", (1, 1, 1), 1.0, False, "Q8 slice (pi,pa,pm)=(1, 1, 1) (512 states) beta=1.0:"),
            ("2T", (1, 1, 1), 4.0, True, "2T slice (pi,pa,pm)=(1, 1, 1) (1312 states) beta=4.0:")]:
        T, T1, U = t4.slice_kernels(gname, per3, beta, reduce=red)
        Z = t4.sector_Z(T, T1, U, [1, 2, 3, 4])
        mine = t4.fmt(Z, [1, 2, 3, 4])
        theirs = their_lines("ell_exchange.out", hdr)
        say(f"   ell_exchange.out, {hdr}")
        for a, b in zip(theirs, mine):
            da_t = float(a.split("d_a")[1].split()[0]); da_m = float(b.split("d_a")[1].split()[0])
            dm_t = float(a.split("d_m(l)")[1].split()[0]); dm_m = float(b.split("d_m(l)")[1].split()[0])
            say(f"      theirs {a.strip()[:60]}")
            say(f"      ours   {b.strip()[:60]}   |diff| d_a {abs(da_t - da_m):.1e}, d_m {abs(dm_t - dm_m):.1e}")
    # Delta(27), beta 4, L=1: d(red, red) for c = i and c = m
    G = t4.group_q3("D27")
    Ts, U, nO, asym = t4.kernels(G, (1, 1, 1), 4.0)
    Z = t4.sectors_Z(G, Ts, U, [1], 1)
    qq = 3
    add = lambda p, r: tuple((x + y) % qq for x, y in zip(p, r))
    lr = {p: math.log(Z[(p, 1)] / Z[((0, 0, 0, 0), 1)]) for p in itertools.product(range(qq), repeat=4)}
    dd = lambda p, r: lr[add(p, r)] - lr[p] - lr[r]
    di, dm = dd((1, 0, 0, 0), (0, 1, 0, 0)), dd((1, 0, 0, 0), (0, 0, 0, 1))
    th = their_lines("ell_delta27.out", "D27 slice (1, 1, 1) (2835 orbits) beta=4.0", 1)[0]
    say(f"   ell_delta27.out, D27 beta=4.0 L=1: theirs {th.strip()[:110]}")
    say(f"      ours   c=i: rr {di:+.3e}   c=m: rr {dm:+.3e}  ({nO} orbits)")


def brute_checks():
    say("== 1b. the spectra against the sum over every configuration of tiny tori (counting measure, beta 0.7 and 3)")
    for (gname, per3, L) in [("Z2", (1, 1, 1), 3), ("Z2", (2, 1, 1), 2), ("Z2", (4, 1, 1), 1), ("Q8", (1, 1, 1), 1),
                             ("Q8", (1, 1, 1), 2), ("2T", (1, 1, 1), 1), ("Z3", (1, 1, 1), 2), ("Z3", (2, 1, 1), 1),
                             ("D27", (1, 1, 1), 1)]:
        for beta in ([0.7, 3.0] if gname in ("Z2", "Z3") or (gname == "Q8" and L == 1) else [0.7]):
            t0 = time.time()
            T, U, q, basis, _ = build(gname, per3, beta)
            lam0, lame, _, _ = blocks(T, U[0], q)
            sp = Spec(lam0, lame, q)
            per4 = per3 + (L,)
            if q == 2:
                zb = [t4.brute(gname, per4, beta, False, []), t4.brute(gname, per4, beta, False, [0])]
            else:
                G = t4.group_q3(gname)
                zb = [t4.brute_q3(G, per4, beta, 0, [k, 0, 0]) for k in range(q)]
            lz = sp.logZ(L)
            z0 = sp.logZ0(L)
            # Z_twisted(z) = tr(U T^L) = Z0 - Se lambda^L / (q - 1)  (the flux sectors are equally populated: real T)
            ztw = math.exp(z0) - sp.Se(L) * math.exp(L * sp.loglmax) / (q - 1)
            e1 = abs(math.exp(lz) - zb[0]) / zb[0]
            e2 = abs(ztw - zb[1]) / zb[1]
            phib = 1 - sum(zb) / q / zb[0]
            say(f"   {gname} {per4} beta {beta}: Z rel diff {e1:.1e}, Z_twisted(z) rel diff {e2:.1e}; Phi brute "
                f"{phib:.6e} vs spectra {sp.Phi(L):.6e} (diff {abs(phib - sp.Phi(L)):.1e})  [{time.time() - t0:.1f} s]")


# ===================================================================================== runs
def run_group(gname, slices, betas, specs, infos, decompose_slices):
    for per3 in slices:
        for beta in betas:
            sp, info = case(gname, per3, beta, decompose=(per3 in decompose_slices))
            specs[(per3, beta)] = sp
            infos.append(info)
            report_case(sp, info)


def summary(group_specs, betas):
    say("== 4. summary: K = inf margin, L*, and the verdict (start / Phi / d0) at L0 = 1, 2, 4 on each slice")
    say("   verdict: 'start' if m(L0, inf) > 0; else 'Phi' if Phi(L0) > (q-1)/(2q) (more than half its ceiling), "
        "else 'd0'")
    say("| group | slice | beta | Phi(1) | m(1,inf) | Phi(2) | m(2,inf) | Phi(4) | m(4,inf) | delta0(inf) at L0=1 | "
        "time letter ratio | L* | verdict L0=1,2,4 |")
    say("|---|---|---|---|---|---|---|---|---|---|---|---|---|")
    for (g, per3), specs in group_specs.items():
        for beta in betas:
            sp = specs.get((per3, beta))
            if sp is None:
                continue
            Ls = sp.Lstar()
            say(f"| {g} | {per3[0]}x{per3[1]}x{per3[2]} | {beta} | {sp.Phi(1):.3e} | {sp.margin(1, 'inf'):+.3f} | "
                f"{sp.Phi(2):.3e} | {sp.margin(2, 'inf'):+.3f} | {sp.Phi(4):.3e} | {sp.margin(4, 'inf'):+.3f} | "
                f"{math.log1p(sp.E0(1)):.3f} | {sp.ge:.4f} | {Ls} | "
                f"{verdict(sp, 1)}, {verdict(sp, 2)}, {verdict(sp, 4)} |")


def save(specs_all, tag):
    out = {}
    for (g, per3, beta), sp in specs_all.items():
        key = f"{g}_{per3[0]}{per3[1]}{per3[2]}_b{beta}"
        out[key + "_lam0"] = np.concatenate([[sp.lmax], sp.r0 * sp.lmax])
        out[key + "_lame"] = sp.re * sp.lmax
    np.savez_compressed(os.path.join(HERE, f"start_test_{tag}_spectra.npz"), **out)


def main_run():
    say(f"start_test.py main, {time.strftime('%Y-%m-%d %H:%M')}, python {sys.version.split()[0]}, numpy {np.__version__}")
    repro()
    brute_checks()
    say("== 1. the cases: Phi(L), d(L), d0(L), the margins, the time letter")
    allspecs = {}
    group_specs = {}
    plan = [("Z2", [(1, 1, 1), (2, 1, 1), (4, 1, 1)], [0.1, 0.25, 0.44, 0.5, 1.0, 2.0, 3.0, 4.0, 6.0, 8.0],
             [(1, 1, 1), (2, 1, 1)]),
            ("Q8", [(1, 1, 1)], BETAS, [(1, 1, 1)]),
            ("2T", [(1, 1, 1)], BETAS, [(1, 1, 1)]),
            ("Z3", [(1, 1, 1), (2, 1, 1)], BETAS, [(1, 1, 1), (2, 1, 1)]),
            ("D27", [(1, 1, 1)], BETAS, [(1, 1, 1)])]
    for (g, slices, betas, dec) in plan:
        specs, infos = {}, []
        run_group(g, slices, betas, specs, infos, dec)
        for (per3, beta), sp in specs.items():
            allspecs[(g, per3, beta)] = sp
            group_specs.setdefault((g, per3), {})[(per3, beta)] = sp
        if len(slices) > 1:
            say(f"== 2. {g}: the Lean inequalities across slices (worst log ratio over L = 1..16; holds when <= 0), "
                f"and the area chain (xvortexDeficit_chain)")
            pairs = [(slices[k], slices[k + 1]) for k in range(len(slices) - 1)]
            for beta in betas:
                for (s, s2, wi, wq) in lean_checks(specs, beta, pairs):
                    say(f"   beta {beta}: {s} -> {s2}: double_i max {wi:+.3e}; quad max {wq:+.3e}")
            say("   area chain from x0 = (1,1,1; L0): m_A(L0, K) = -log Phi(x0) - sum_k 4^{-k-1} log R_k, area letter "
                "p_A = exp(-m_A/L0); log Phi(x_K) actual vs the chain's bound")
            for beta in betas:
                for L0 in [1, 2, 4]:
                    rows, logR = area_chain(specs, beta, slices, L0, specs[(slices[0], beta)].q)
                    say(f"   beta {beta} L0 {L0}: log R_k = " + ", ".join(f"{x:.3e}" for x in logR) + "; " +
                        "; ".join(f"K={K}: m_A {mA:+.3e} p_A {pA:.4e} log Phi(x_K) {act:.3e} <= {bd:.3e}"
                                  for (K, mA, pA, act, bd) in rows))
    summary(group_specs, sorted({b for (_, _, b) in allspecs}))
    save(allspecs, "main")
    say(f"done {el()}")


def q8_211_run():
    say(f"start_test.py q8_211, {time.strftime('%Y-%m-%d %H:%M')}, python {sys.version.split()[0]}, numpy {np.__version__}")
    say("== Q8 on the slice 2 x 1 x 1 (8960 orbits), with Q8 on 1 x 1 x 1 for double_i, quad and the area chain (K = 1)")
    specs, infos = {}, []
    run_group("Q8", [(1, 1, 1)], BETAS, specs, infos, [])
    budget = 8.5 * 60
    done = []
    pre = None
    for beta in BETAS:
        if time.time() - T_START > budget:
            say(f"   time budget reached; beta {beta} and above not run {el()}")
            break
        if beta == 1.0:
            # reproduce ell_q8_211.out at beta 1, L = 1, 2 (d_i, d_a, d_m through l), on the same kernel
            t0 = time.time()
            T, T1, U, nO, asym = t4.orbit_kernels("Q8", (2, 1, 1), beta, batch=256)
            pre = ((T + T.T) / 2, [np.asarray(u) for u in U], 2, f"{nO} orbits of the gauge group (orbit_kernels)", None)
            ids = np.arange(T.shape[0])
            Zs = {}
            for s, A in ((0, T), (1, T1)):
                for nn in [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)]:
                    p = ids
                    for c in range(3):
                        if nn[c]:
                            p = U[c][p]
                    Zs[((s,) + nn, 1)] = float(A[p, ids].sum())
                    Zs[((s,) + nn, 2)] = float(np.sum(A[p, :] * A))
            del T, T1
            th = their_lines("ell_q8_211.out", "Q8 (2, 1, 1) beta=1.0 (8960", 3)
            for L in (1, 2):
                lr = {p: math.log(Zs[(p, L)] / Zs[((0, 0, 0, 0), L)]) for p in
                      [(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 0, 0, 1),
                       (1, 0, 0, 1)]}
                dc = {c: lr[t4.add(t4.SHEET, v)] - lr[t4.SHEET] - lr[v] for c, v in t4.COL.items()}
                ref = [x for x in th if x.strip().startswith(f"L={L}:")][0]
                say(f"   repro ell_q8_211.out beta 1.0: theirs {ref.strip()[:62]}")
                say(f"                                  ours   L={L}: d_i {dc['i']:+.3e}  d_a {dc['a']:+.3e}  "
                    f"d_m(l) {dc['m']:+.3e}   [{time.time() - t0:.1f} s]")
        sp, info = case("Q8", (2, 1, 1), beta, decompose=False, Lmp=4, pre=(pre if beta == 1.0 else None))
        pre = None
        specs[((2, 1, 1), beta)] = sp
        infos.append(info)
        report_case(sp, info)
        if beta == 1.0:
            t0 = time.time()
            zb = [t4.brute("Q8", (2, 1, 1, 1), beta, False, []), t4.brute("Q8", (2, 1, 1, 1), beta, False, [0])]
            ztw = math.exp(sp.logZ0(1)) - sp.Se(1) * math.exp(sp.loglmax)
            say(f"   brute force on 2x1x1x1 (8^8 configurations, two sectors), beta 1.0: Z rel diff "
                f"{abs(math.exp(sp.logZ(1)) - zb[0]) / zb[0]:.1e}, Z_twisted(z) rel diff {abs(ztw - zb[1]) / zb[1]:.1e} "
                f"[{time.time() - t0:.1f} s]")
        done.append(beta)
    say("== Q8: the Lean inequalities across slices (1,1,1) -> (2,1,1) (worst log ratio over L = 1..16; holds when <= 0)")
    for beta in done:
        for (s, s2, wi, wq) in lean_checks(specs, beta, [((1, 1, 1), (2, 1, 1))]):
            say(f"   beta {beta}: double_i max {wi:+.3e}; quad max {wq:+.3e}")
    say("   area chain, one step (K = 1) from x0 = (1,1,1; L0) to x1 = (2,1,1; 2 L0)")
    for beta in done:
        for L0 in [1, 2, 4]:
            rows, logR = area_chain(specs, beta, [(1, 1, 1), (2, 1, 1)], L0, 2)
            (K, mA, pA, act, bd) = rows[0]
            say(f"   beta {beta} L0 {L0}: log R_0 {logR[0]:.3e}; m_A {mA:+.3e} p_A {pA:.4e}; log Phi(x_1) {act:.3e} "
                f"<= {bd:.3e}")
    gs = {("Q8", (1, 1, 1)): {k: v for k, v in specs.items() if k[0] == (1, 1, 1)},
          ("Q8", (2, 1, 1)): {k: v for k, v in specs.items() if k[0] == (2, 1, 1)}}
    summary(gs, BETAS)
    save({("Q8", k[0], k[1]): v for k, v in specs.items()}, "q8_211")
    say(f"done {el()}")


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "main"
    {"main": main_run, "q8_211": q8_211_run}[which]()
