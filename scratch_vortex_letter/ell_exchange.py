"""The exchange of the sheet's colour through l, on tori with four periods (TwistFano.exchange_third).

Axes (i, a, m, j): the sheet's colour is the twist on the plane (i, a) (TorusTwist.xsheetTwist a w i (-1): the (i, a)
plaquettes at x_a = -1, x_i = -1, every x_m, every x_j); a colour c is the twist on (c, j) at x_j = -1, x_c = -1.
SheetColour.ColourExchangeAt:  Z(sheet) Z(c) <= Z(sheet . c) Z.  For c = i, a the line is the triangle of the
sublattice {i, a, j}; for c = m, the fourth axis, the product sheet . c is l (all four axes) and the line is the
matching {ia, mj, l}.  That one cannot occur on tori with three periods; it is tested here.

Cut along j: the slice is the 3D torus (i, a, m) with periods (pi, pa, pm); T = D K D, K(X, Y) = sum over the timelike
links u of prod over the slice links of w(X_l u_end Y_l^-1 u_start^-1), D = exp(-beta V / 2), V the slice potential;
T_1 the same with the sheet's (i, a) plaquettes times z = -1 in every slice.  The colour c is the centre symmetry U_c
(the c-links at x_c = -1 times z) inserted once round the sheet:  Z(s, n_i, n_a, n_m)(L) = tr(U_i^n_i U_a^n_a U_m^n_m T_s^L).
Price 1 - Re tr g / d (Z2: 1 - sigma).  Counting measure throughout, so tr(U T_s^L) is the torus sum itself; checked
against the sum over every configuration of small tori (part 1).

Groups: Z2 (slices up to 2 x 2 x 1, 4096 states), Q8 (1 x 1 x 1, 512 states), 2T (1 x 1 x 1, 13824 states, reduced to
the orbits of simultaneous conjugation; the reduction checked on Q8 against the full kernel).

Output per torus and beta, for L = 1..4: d_c = log Z(s+c) + log Z - log Z(s) - log Z(c) for c = i, a, m (the exchange
holds when d_c >= 0; d_m is the exchange through l), and the least value over all 35 lines of the sixteen sectors on
the planes {ia, ij, aj, mj} in every orientation, with the line where it is attained.
"""
import itertools, math, sys
import numpy as np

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

def main():
    Ls = [1, 2, 3, 4]
    print("== 1. checks: the slice kernels against the sum over every configuration of the torus")
    checks = [("Z2", (1, 1, 1), 1), ("Z2", (1, 1, 1), 3), ("Z2", (2, 1, 1), 2), ("Z2", (1, 2, 1), 2),
              ("Z2", (1, 1, 2), 2), ("Q8", (1, 1, 1), 1), ("Q8", (1, 1, 1), 2), ("2T", (1, 1, 1), 1)]
    for (gname, per3, L) in checks:
        worst = 0.0
        beta = 0.7
        red = gname == "2T"
        T, T1, U = slice_kernels(gname, per3, beta, reduce=red)
        Z = sector_Z(T, T1, U, [L])
        for p in SECT:
            colours = [c for c in range(3) if p[c + 1]]
            zb = brute(gname, per3 + (L,), beta, bool(p[0]), colours)
            rel = abs(Z[(p, L)] - zb) / zb
            worst = max(worst, rel)
        print(f"   {gname} slice {per3} L={L}: max relative difference over the 16 sectors {worst:.1e}")
        sys.stdout.flush()
    T, T1, U = slice_kernels("Q8", (1, 1, 1), 1.3)
    Zf = sector_Z(T, T1, U, Ls)
    T, T1, U = slice_kernels("Q8", (1, 1, 1), 1.3, reduce=True)
    Zr = sector_Z(T, T1, U, Ls)
    print(f"   Q8 slice (1,1,1): orbit reduction against the full kernel, beta 1.3, L 1..4: max relative difference "
          f"{max(abs(Zf[k] - Zr[k]) / Zf[k] for k in Zf):.1e}")
    print("== 2. the exchanges of the sheet's colour, d_c = log Z(s+c) + log Z - log Z(s) - log Z(c) (holds when >= 0)")
    sys.stdout.flush()
    runs = [("Z2", per3, [0.1, 0.2, 0.3, 0.44, 0.6, 1.0]) for per3 in
            [(1, 1, 1), (2, 1, 1), (1, 2, 1), (1, 1, 2), (2, 2, 1), (2, 1, 2), (1, 2, 2)]]
    runs += [("Q8", (1, 1, 1), [0.3, 1.0, 2.0, 4.0]), ("2T", (1, 1, 1), [0.3, 1.0, 2.0, 4.0])]
    for (gname, per3, betas) in runs:
        for beta in betas:
            T, T1, U = slice_kernels(gname, per3, beta, reduce=(gname == "2T"))
            Z = sector_Z(T, T1, U, Ls)
            print(f"{gname} slice (pi,pa,pm)={per3} ({T.shape[0]} states) beta={beta}:")
            for o in fmt(Z, Ls):
                print("    " + o)
            sys.stdout.flush()

main()
