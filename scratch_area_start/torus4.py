"""torus4.py: a frozen copy of the exact transfer-matrix code of scratch_vortex_letter/, for scratch_start_lab/.

Copied 2026-11-18 from `git show <commit>:ym_gap/scratch_vortex_letter/<file>` (the working-tree files had the same
SHA-256 at the time of the copy), so that later edits there cannot change the results here.  Nothing below is
modified except the two renames marked in section D; the `main()` functions and their `exec(open(...))` imports
are left out.

  A. ell_exchange.py @ 02841f120, lines 26-219: quat, group (Z2, Q8, 2T; z = -1), brute (the sum over every
     configuration of a 4D torus), slice_kernels (T = D K D on the 3D slice (i, a, m), the sheet-twisted T_1, the
     centre symmetries U_c as permutations; 2T reduced to conjugation orbits), sector_Z, and the sector bookkeeping
     (SECT, LINES, report, fmt) used to reproduce their .out numbers.
  B. ell_kappa.py @ 02841f120, lines 21-62: sector_Z_pow (traces by matrix powers, sums of positive terms),
     Bform, classes, kap, orient_classes.
  C. ell_q8_211.py @ 56445fc3e, lines 20-81: orbit_kernels (the kernel on the orbits of the full gauge group, for
     slices with several sites: Q8 on 2 x 1 x 1), maxrel.
  D. ell_delta27.py @ 19a1150a8, lines 27-198: W, group -> **group_q3** (Z3, Delta(27), Q8 with the centre powers zp),
     brute -> **brute_q3**, kernels (T_s on gauge orbits, U_c), sectors_Z, maxrel.

Conventions (theirs): counting measure, price 1 - Re tr g / d; the 4D axes are (i, a, m, j) = (0, 1, 2, 3) and the
cut is along axis 3.  A twist on the plane (c, 3) at x_3 = -1, x_c = -1 is the insertion tr(U_c T^L) (checked there
against brute force).  In scratch_start_lab the Lean's time axis `a` (TorusTwist) is this axis 3 and the Lean's `i`
is slice axis 0, so the Lean's sheet on (i, a) is their colour plane (0, 3): Z_twisted(z^k; x) = tr(U_0^k T^L).
"""
import itertools, math, sys
import numpy as np

# ======================================================================= A. ell_exchange.py @ 02841f120
# ---------------------------------------------------------------- groups
def quat(a, b, c, d):
    return np.array([[a + 1j * b, c + 1j * d], [-c + 1j * d, a - 1j * b]])

def group(name):
    if name == "Z2":
        els = [np.eye(1), -np.eye(1)]
    else:
        els = []
        for v in [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]:
            for sg in (1, -1):
                els.append(quat(*[sg * x for x in v]))
        if name == "2T":
            for sg in itertools.product((1, -1), repeat=4):
                els.append(quat(*[0.5 * x for x in sg]))
    n = len(els)
    def idx(M):
        for k, E in enumerate(els):
            if np.allclose(E, M):
                return k
        raise ValueError
    mul = np.array([[idx(els[a] @ els[b]) for b in range(n)] for a in range(n)])
    inv = np.array([idx(np.linalg.inv(els[a])) for a in range(n)])
    d = els[0].shape[0]
    retr = np.array([np.trace(E).real / d for E in els])
    minus = idx(-np.eye(d))
    return dict(n=n, mul=mul, inv=inv, retr=retr, minus=minus)

# ---------------------------------------------------------------- brute force on a 4D torus
def brute(gname, per4, beta, sheet, colours):
    """sum over every configuration of the torus with periods per4 = (pi, pa, pm, pj) of exp(-beta sum price),
    with the sheet's colour if `sheet`, and the colour on (c, j) for each axis c in `colours` (0 = i, 1 = a, 2 = m)."""
    g = group(gname); n, mul, inv, retr, z = g["n"], g["mul"], g["inv"], g["retr"], g["minus"]
    sites = list(itertools.product(*[range(p) for p in per4]))
    sidx = {s: k for k, s in enumerate(sites)}
    def sh(s, mu):
        t = list(s); t[mu] = (t[mu] + 1) % per4[mu]; return tuple(t)
    links = [(s, mu) for s in sites for mu in range(4)]
    lidx = {l: k for k, l in enumerate(links)}
    nl = len(links)
    total, chunk, acc = n ** nl, 1 << 21, 0.0
    plist = []
    for mu, nu in itertools.combinations(range(4), 2):
        for s in sites:
            tw = False
            if sheet and (mu, nu) == (0, 1) and s[0] == per4[0] - 1 and s[1] == per4[1] - 1:
                tw = not tw
            for c in colours:
                if (mu, nu) == (c, 3) and s[3] == per4[3] - 1 and s[c] == per4[c] - 1:
                    tw = not tw
            plist.append((lidx[(s, mu)], lidx[(sh(s, mu), nu)], lidx[(sh(s, nu), mu)], lidx[(s, nu)], tw))
    for start in range(0, total, chunk):
        k = np.arange(start, min(total, start + chunk), dtype=np.int64)
        cfg = np.stack([(k // n ** (nl - 1 - l)) % n for l in range(nl)], axis=1)
        E = np.zeros(len(k))
        for (l1, l2, l3, l4, tw) in plist:
            p = mul[cfg[:, l1], cfg[:, l2]]
            p = mul[p, inv[cfg[:, l3]]]
            p = mul[p, inv[cfg[:, l4]]]
            if tw:
                p = mul[z, p]
            E += 1 - retr[p]
        acc += float(np.exp(-beta * E).sum())
    return acc

# ---------------------------------------------------------------- the slice kernels
def slice_kernels(gname, per3, beta, reduce=False):
    """T, T_1 on the 3D slice (i, a, m) and the centre symmetries U_i, U_a, U_m as permutations of the basis.
    With reduce (one-site slices only): the basis is the orbits of simultaneous conjugation, normalised."""
    g = group(gname); n, mul, inv, retr, z = g["n"], g["mul"], g["inv"], g["retr"], g["minus"]
    w = np.exp(-beta * (1 - retr))
    sites = list(itertools.product(*[range(p) for p in per3]))
    sidx = {s: k for k, s in enumerate(sites)}
    def sh(s, mu):
        t = list(s); t[mu] = (t[mu] + 1) % per3[mu]; return tuple(t)
    links = [(s, mu) for s in sites for mu in range(3)]
    lidx = {l: k for k, l in enumerate(links)}
    nl, ns = len(links), len(sites)
    st = np.array(list(itertools.product(range(n), repeat=nl)), dtype=np.int64)
    base = n ** np.arange(nl - 1, -1, -1)
    if reduce:
        assert ns == 1
        orb = np.full(len(st), -1)
        reps, sizes = [], []
        for k in range(len(st)):
            if orb[k] >= 0:
                continue
            X = st[k]
            members = set()
            for h in range(n):
                Y = mul[mul[h, X], inv[h]]
                members.add(int(Y @ base))
            for mbr in members:
                orb[mbr] = len(reps)
            reps.append(k); sizes.append(len(members))
        R = st[np.array(reps)]; sizes = np.array(sizes, dtype=float)
    else:
        R = st; sizes = None
    N = len(R)
    def plaqs(C):
        out = []
        for (mu, nu) in [(0, 1), (0, 2), (1, 2)]:
            for s in sites:
                p = mul[C[:, lidx[(s, mu)]], C[:, lidx[(sh(s, mu), nu)]]]
                p = mul[p, inv[C[:, lidx[(sh(s, nu), mu)]]]]
                p = mul[p, inv[C[:, lidx[(s, nu)]]]]
                out.append(((mu, nu), s, p))
        return out
    P = plaqs(R)
    V = sum(1 - retr[p] for (_, _, p) in P)
    Vk = V.copy()
    for (pl, s, p) in P:
        if pl == (0, 1) and s[0] == per3[0] - 1 and s[1] == per3[1] - 1:
            Vk = Vk - (1 - retr[p]) + (1 - retr[mul[z, p]])
    ls = [sidx[l[0]] for l in links]; le = [sidx[sh(l[0], l[1])] for l in links]
    K = np.zeros((N, N))
    if gname == "Z2" and not reduce:
        # K(X, Y) = k(X xor Y) with group index 0 = +1, 1 = -1
        sig = 1 - 2 * st
        us = np.array(list(itertools.product((1, -1), repeat=ns)))
        uu = us[:, ls] * us[:, le]
        kz = np.exp(-beta * (1 - sig[:, None, :] * uu[None, :, :])).prod(axis=2).sum(axis=1)
        code = st @ (1 << np.arange(nl - 1, -1, -1))
        lut = np.zeros(1 << nl); lut[code] = kz
        K = lut[np.bitwise_xor.outer(code, code)]
    else:
        for u in itertools.product(range(n), repeat=ns):
            M = np.ones((N, N))
            for l in range(nl):
                a_ = mul[R[:, l], u[le[l]]]
                b_ = mul[a_[:, None], inv[R[:, l]][None, :]]
                M *= w[mul[b_, inv[u[ls[l]]]]]
            K += M
    D = np.exp(-beta * V / 2); Dk = np.exp(-beta * Vk / 2)
    T = D[:, None] * K * D[None, :]; T1 = Dk[:, None] * K * Dk[None, :]
    if reduce:
        sq = np.sqrt(sizes)
        T = sq[:, None] * T * sq[None, :]; T1 = sq[:, None] * T1 * sq[None, :]
    def centre(c):
        C = R.copy()
        for (s, mu) in links:
            if mu == c and s[c] == per3[c] - 1:
                C[:, lidx[(s, mu)]] = mul[z, C[:, lidx[(s, mu)]]]
        code = C @ base
        return orb[code] if reduce else code
    return T, T1, [centre(0), centre(1), centre(2)]

def sector_Z(T, T1, U, Ls):
    """Z[(s, ni, na, nm), L] = tr(U_i^ni U_a^na U_m^nm T_s^L)."""
    Z = {}
    idS = np.arange(T.shape[0])
    for s, A in ((0, T), (1, T1)):
        wv, Vv = np.linalg.eigh((A + A.T) / 2)
        wv = np.clip(wv, 0, None)
        for nn in itertools.product((0, 1), repeat=3):
            perm = idS
            for c in range(3):
                if nn[c]:
                    perm = U[c][perm]
            dd = np.einsum('ij,ij->j', Vv, Vv[perm, :])
            for L in Ls:
                Z[((s,) + nn, L)] = float(np.sum(dd * wv ** L))
    return Z

# ---------------------------------------------------------------- sectors and lines
# a sector is (s, n_i, n_a, n_m): the planes ia, ij, aj, mj
SECT = [p for p in itertools.product((0, 1), repeat=4)]
ZERO = (0, 0, 0, 0)
add = lambda p, q: tuple((x + y) % 2 for x, y in zip(p, q))
LINES = sorted({tuple(sorted([p, q, add(p, q)])) for p in SECT for q in SECT if p != ZERO and q != ZERO and p != q})
NAME = {0: "ia", 1: "ij", 2: "aj", 3: "mj"}
nm = lambda p: "+".join(NAME[k] for k in range(4) if p[k]) or "0"
SHEET = (1, 0, 0, 0)
COL = {"i": (0, 1, 0, 0), "a": (0, 0, 1, 0), "m": (0, 0, 0, 1)}

def report(Z, L):
    lr = {p: math.log(Z[(p, L)] / Z[(ZERO, L)]) for p in SECT}
    dc = {c: lr[add(SHEET, v)] - lr[SHEET] - lr[v] for c, v in COL.items()}
    worst, wl = None, None
    for l in LINES:
        for (a, b, c) in ((l[0], l[1], l[2]), (l[0], l[2], l[1]), (l[1], l[2], l[0])):
            v = lr[c] - lr[a] - lr[b]
            if worst is None or v < worst:
                worst, wl = v, (a, b, c)
    return dc, worst, wl

def fmt(Z, Ls):
    out = []
    for L in Ls:
        dc, worst, wl = report(Z, L)
        tag = "hold" if worst >= -1e-12 else f"FAIL r({nm(wl[2])}) < r({nm(wl[0])}) r({nm(wl[1])})"
        out.append(f"L={L}: d_i {dc['i']:+.3e}  d_a {dc['a']:+.3e}  d_m(l) {dc['m']:+.3e}   all 35 lines: min {worst:+.2e} ({tag})")
    return out


# ======================================================================= B. ell_kappa.py @ 02841f120
def sector_Z_pow(T, T1, U, Ls):
    Z = {}
    idS = np.arange(T.shape[0])
    perms = {}
    for nn in itertools.product((0, 1), repeat=3):
        perm = idS
        for c in range(3):
            if nn[c]:
                perm = U[c][perm]
        perms[nn] = perm
    for s, A in ((0, T), (1, T1)):
        P = np.eye(A.shape[0])
        for L in range(1, max(Ls) + 1):
            P = P @ A
            if L in Ls:
                for nn, perm in perms.items():
                    Z[((s,) + nn, L)] = float(P[perm, idS].sum())
    return Z

def Bform(p, q):
    return (p[0] * q[3] + p[3] * q[0]) % 2

def classes(Z, L):
    lr = {p: math.log(Z[(p, L)] / Z[(ZERO, L)]) for p in SECT}
    out = {0: [], 1: []}
    for l in LINES:
        b = Bform(l[0], l[1])
        for (a, bb, c) in ((l[0], l[1], l[2]), (l[0], l[2], l[1]), (l[1], l[2], l[0])):
            out[b].append(lr[c] - lr[a] - lr[bb])
    return out

kap = lambda p: p[0] * p[3]

def orient_classes(Z, L):
    """d by the intersection numbers (kappa of the two factors, kappa of the product)."""
    lr = {p: math.log(Z[(p, L)] / Z[(ZERO, L)]) for p in SECT}
    out = {}
    for l in LINES:
        for (a, bb, c) in ((l[0], l[1], l[2]), (l[0], l[2], l[1]), (l[1], l[2], l[0])):
            key = f"{min(kap(a), kap(bb))}{max(kap(a), kap(bb))}>{kap(c)}"
            out.setdefault(key, []).append(lr[c] - lr[a] - lr[bb])
    return out

# ======================================================================= C. ell_q8_211.py @ 56445fc3e
def orbit_kernels(gname, per3, beta, batch=512):
    g = group(gname); n, mul, inv, retr, z = g["n"], g["mul"], g["inv"], g["retr"], g["minus"]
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
    # the slice potential on the representatives (gauge invariant)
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
    # K0 applied to the orbit indicators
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
    K = M * (n ** ns / sizes)[None, :]
    asym = float(np.max(np.abs(K - K.T)) / np.max(np.abs(K)))
    sq = np.sqrt(sizes.astype(float))
    D = np.exp(-beta * V / 2) * sq; Dk = np.exp(-beta * Vk / 2) * sq
    T = D[:, None] * K * D[None, :]; T1 = Dk[:, None] * K * Dk[None, :]
    def centre(c):
        C2 = R.copy()
        for (s, mu) in links:
            if mu == c and s[c] == per3[c] - 1:
                C2[:, lidx[(s, mu)]] = mul[z, C2[:, lidx[(s, mu)]]]
        return orb[C2 @ base]
    return T, T1, [centre(0), centre(1), centre(2)], nO, asym

def maxrel(Za, Zb):
    return max(abs(Za[k] - Zb[k]) / Zb[k] for k in Zb)


# ======================================================================= D. ell_delta27.py @ 19a1150a8 (renames: group -> group_q3, brute -> brute_q3)
W = np.exp(2j * np.pi / 3)

def group_q3(name):
    if name == "Z3":
        els = [np.array([[W ** k]]) for k in range(3)]
        zM = np.array([[W]])
    elif name == "D27":
        A = np.diag([1, W, W ** 2]); B = np.array([[0, 0, 1], [1, 0, 0], [0, 1, 0]], dtype=complex)
        els = []
        for k, a, b in itertools.product(range(3), repeat=3):
            els.append((W ** k) * np.linalg.matrix_power(A, a) @ np.linalg.matrix_power(B, b))
        zM = W * np.eye(3)
    elif name == "Q8":
        def quat(a, b, c, d):
            return np.array([[a + 1j * b, c + 1j * d], [-c + 1j * d, a - 1j * b]])
        els = []
        for v in [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]:
            for sg in (1, -1):
                els.append(quat(*[sg * x for x in v]))
        zM = -np.eye(2)
    n = len(els)
    def idx(M):
        for k, E in enumerate(els):
            if np.allclose(E, M):
                return k
        raise ValueError
    mul = np.array([[idx(els[a] @ els[b]) for b in range(n)] for a in range(n)])
    inv = np.array([idx(np.linalg.inv(els[a])) for a in range(n)])
    d = els[0].shape[0]
    retr = np.array([np.trace(E).real / d for E in els])
    z = idx(zM)
    zp = [idx(np.eye(d)), z]
    while True:
        nxt = mul[zp[-1], z]
        if nxt == zp[0]:
            break
        zp.append(nxt)
    return dict(n=n, mul=mul, inv=inv, retr=retr, zp=np.array(zp), q=len(zp))

# ---------------------------------------------------------------- brute force
def brute_q3(G, per4, beta, s, ncol):
    """the sum over every configuration of the torus per4 = (pi, pa, pm, pj): plaquettes (0, 1) at x_0 = p0 - 1,
    x_1 = p1 - 1 times z^s; plaquettes (c, 3) at x_3 = p3 - 1, x_c = pc - 1 times z^{ncol[c]}."""
    n, mul, inv, retr, zp = G["n"], G["mul"], G["inv"], G["retr"], G["zp"]
    q = G["q"]
    sites = list(itertools.product(*[range(p) for p in per4]))
    def sh(x, mu):
        t = list(x); t[mu] = (t[mu] + 1) % per4[mu]; return tuple(t)
    links = [(x, mu) for x in sites for mu in range(4)]
    lidx = {l: k for k, l in enumerate(links)}
    nl = len(links)
    pl = []
    for mu, nu in itertools.combinations(range(4), 2):
        for x in sites:
            pw = 0
            if (mu, nu) == (0, 1) and x[0] == per4[0] - 1 and x[1] == per4[1] - 1:
                pw += s
            for c in range(3):
                if (mu, nu) == (c, 3) and x[3] == per4[3] - 1 and x[c] == per4[c] - 1:
                    pw += ncol[c]
            pl.append((lidx[(x, mu)], lidx[(sh(x, mu), nu)], lidx[(sh(x, nu), mu)], lidx[(x, nu)], pw % q))
    total, chunk, acc = n ** nl, 1 << 21, 0.0
    for start in range(0, total, chunk):
        k = np.arange(start, min(total, start + chunk), dtype=np.int64)
        cfg = np.stack([(k // n ** (nl - 1 - l)) % n for l in range(nl)], axis=1)
        E = np.zeros(len(k))
        for (l1, l2, l3, l4, pw) in pl:
            p = mul[cfg[:, l1], cfg[:, l2]]
            p = mul[p, inv[cfg[:, l3]]]
            p = mul[p, inv[cfg[:, l4]]]
            if pw:
                p = mul[zp[pw], p]
            E += 1 - retr[p]
        acc += float(np.exp(-beta * E).sum())
    return acc

# ---------------------------------------------------------------- slice kernels on gauge orbits
def kernels(G, per3, beta, reduce=True, batch=512):
    """T_s (s = 0 .. q-1) on the orthonormal basis of gauge orbits (or of states, reduce=False), and the centre
    symmetries U_c (the c-links at x_c = -1 times z) as permutations of that basis."""
    n, mul, inv, retr, zp, q = G["n"], G["mul"], G["inv"], G["retr"], G["zp"], G["q"]
    w = np.exp(-beta * (1 - retr))
    sites = list(itertools.product(*[range(p) for p in per3]))
    sidx = {x: k for k, x in enumerate(sites)}
    def sh(x, mu):
        t = list(x); t[mu] = (t[mu] + 1) % per3[mu]; return tuple(t)
    links = [(x, mu) for x in sites for mu in range(3)]
    lidx = {l: k for k, l in enumerate(links)}
    nl, ns = len(links), len(sites)
    N = n ** nl
    codes = np.arange(N, dtype=np.int64)
    st = np.stack([(codes // n ** (nl - 1 - l)) % n for l in range(nl)], axis=1)
    base = n ** np.arange(nl - 1, -1, -1)
    ls = [sidx[l[0]] for l in links]; le = [sidx[sh(l[0], l[1])] for l in links]
    gauge = []
    for gg in itertools.product(range(n), repeat=ns):
        Y = np.stack([mul[mul[gg[ls[l]], st[:, l]], inv[gg[le[l]]]] for l in range(nl)], axis=1)
        gauge.append(Y @ base)
    if reduce:
        canon = np.min(np.stack(gauge), axis=0)
        reps, orb, sizes = np.unique(canon, return_inverse=True, return_counts=True)
    else:
        reps, orb, sizes = codes, codes, np.ones(N, dtype=np.int64)
    nO = len(reps); R = st[reps]
    Vs = [np.zeros(nO) for _ in range(q)]
    for (mu, nu) in [(0, 1), (0, 2), (1, 2)]:
        for x in sites:
            p = mul[R[:, lidx[(x, mu)]], R[:, lidx[(sh(x, mu), nu)]]]
            p = mul[p, inv[R[:, lidx[(sh(x, nu), mu)]]]]
            p = mul[p, inv[R[:, lidx[(x, nu)]]]]
            sheet = (mu, nu) == (0, 1) and x[0] == per3[0] - 1 and x[1] == per3[1] - 1
            for sp in range(q):
                Vs[sp] += 1 - retr[mul[zp[sp], p]] if sheet else 1 - retr[p]
    C = w[mul[np.arange(n)[:, None], inv[np.arange(n)][None, :]]]
    if reduce:
        M = np.zeros((nO, nO))
        for o0 in range(0, nO, batch):
            o1 = min(nO, o0 + batch); B = o1 - o0
            Vb = np.zeros((N, B))
            ix = np.nonzero((orb >= o0) & (orb < o1))[0]
            Vb[ix, orb[ix] - o0] = 1.0
            for l in range(nl):
                Vb = np.matmul(C, Vb.reshape(n ** l, n, n ** (nl - 1 - l) * B)).reshape(N, B)
            M[:, o0:o1] = Vb[reps, :]
        K = M * (n ** ns / sizes)[None, :]
    else:
        K0 = np.ones((1, 1))
        for l in range(nl):
            K0 = np.kron(K0, C)
        K = sum(K0[:, gc] for gc in gauge)   # K(X, Y) = sum_u K0(X, u.Y)
    asym = float(np.max(np.abs(K - K.T)) / np.max(np.abs(K)))
    sq = np.sqrt(sizes.astype(float))
    Ts = []
    for sp in range(q):
        D = np.exp(-beta * Vs[sp] / 2) * sq
        Ts.append(D[:, None] * K * D[None, :])
    def centre(c):
        C2 = R.copy()
        for (x, mu) in links:
            if mu == c and x[c] == per3[c] - 1:
                C2[:, lidx[(x, mu)]] = mul[zp[1], C2[:, lidx[(x, mu)]]]
        return orb[C2 @ base]
    return Ts, [centre(0), centre(1), centre(2)], nO, asym

def sectors_Z(G, Ts, U, Ls, sign):
    """Z[(s, ni, na, nm), L] = tr(U_i^(sign ni) U_a^(sign na) U_m^(sign nm) T_s^L)."""
    q = G["q"]
    nO = Ts[0].shape[0]; ids = np.arange(nO)
    def power(perm, k):
        out = ids
        for _ in range(k % q):
            out = perm[out]
        return out
    perms = {}
    for nn in itertools.product(range(q), repeat=3):
        pm = ids
        for c in range(3):
            pm = power(U[c], sign * nn[c])[pm]
        perms[nn] = pm
    Z = {}
    for s, A in enumerate(Ts):
        P = np.eye(nO)
        for L in range(1, max(Ls) + 1):
            P = P @ A
            if L in Ls:
                for nn, pm in perms.items():
                    Z[((s,) + nn, L)] = float(P[pm, ids].sum())
    return Z

def maxrel(Za, Zb):
    return max(abs(Za[k] - Zb[k]) / Zb[k] for k in Zb)

