"""Q8 on the slice 2 x 1 x 1 (tori 2 x 1 x 1 x L): the exchange through l and the kappa classes (ell_q8_211.out).

As ell_exchange.py / ell_kappa.py, with the slice (pi, pa, pm) = (2, 1, 1): two sites, six links, 8^6 = 262144 states,
reduced to the orbits of the gauge group Q8 x Q8 (one copy per site, U_l -> g_s U_l g_e^-1).
K(X, Y) = sum_u K0(X, u.Y) = |stab Y| sum_{Y' in orbit Y} K0(X, Y'), with K0 = C (x) ... (x) C over the six links,
C(x, y) = w(x y^-1): K0 is applied to the indicator of each orbit through the six one-link convolutions and read at
the representatives.  T is constant on pairs of orbits, so on the orthonormal orbit basis
T_red[O, O'] = sqrt|O| D_O K(rep O, rep O') D_O' sqrt|O'|; the centre symmetries U_c permute the orbits, and
Z(s, n)(L) = tr(U^n T_s^L) on the orbit basis, by matrix powers (sums of positive terms).

Checks: the reduction against the full kernel for Z2 on 2 x 1 x 1 and for Q8 on 1 x 1 x 1; the sixteen sectors
against the sum over every configuration (8^8) of the torus 2 x 1 x 1 x 1.
"""
import itertools, math, sys
import numpy as np

src = open("ell_kappa.py").read().split("\ndef main():")[0]
exec(src)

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

def main():
    Ls = [1, 2, 3, 4]
    print("== checks"); sys.stdout.flush()
    for (gname, per3, beta) in [("Z2", (2, 1, 1), 0.7), ("Q8", (1, 1, 1), 1.3)]:
        T, T1, U = slice_kernels(gname, per3, beta)
        Zf = sector_Z_pow(T, T1, U, Ls)
        T, T1, U, nO, asym = orbit_kernels(gname, per3, beta)
        Zo = sector_Z_pow(T, T1, U, Ls)
        print(f"   {gname} {per3} beta {beta}: {nO} orbits, kernel asymmetry {asym:.1e}; orbit reduction against the "
              f"full kernel, 16 sectors, L 1..4: max relative difference {maxrel(Zo, Zf):.1e}"); sys.stdout.flush()
    beta = 0.7
    T, T1, U, nO, asym = orbit_kernels("Q8", (2, 1, 1), beta)
    Zo = sector_Z_pow(T, T1, U, [1])
    worst = 0.0
    for p in SECT:
        colours = [c for c in range(3) if p[c + 1]]
        zb = brute("Q8", (2, 1, 1, 1), beta, bool(p[0]), colours)
        worst = max(worst, abs(Zo[(p, 1)] - zb) / zb)
    print(f"   Q8 (2, 1, 1) beta {beta}: {nO} orbits, kernel asymmetry {asym:.1e}; against the sum over every "
          f"configuration of 2x1x1x1, 16 sectors: max relative difference {worst:.1e}"); sys.stdout.flush()
    print("== Q8 on the slice 2 x 1 x 1: d_c = log Z(s+c) + log Z - log Z(s) - log Z(c) (holds when >= 0); d_m is the "
          "exchange through l")
    for beta in [0.3, 1.0, 2.0, 4.0]:
        T, T1, U, nO, asym = orbit_kernels("Q8", (2, 1, 1), beta)
        Z = sector_Z_pow(T, T1, U, Ls)
        print(f"Q8 (2, 1, 1) beta={beta} ({nO} orbits, asymmetry {asym:.1e}):")
        for L in Ls:
            lr = {p: math.log(Z[(p, L)] / Z[(ZERO, L)]) for p in SECT}
            dc = {c: lr[add(SHEET, v)] - lr[SHEET] - lr[v] for c, v in COL.items()}
            cB = classes(Z, L); o = orient_classes(Z, L)
            print(f"    L={L}: d_i {dc['i']:+.3e}  d_a {dc['a']:+.3e}  d_m(l) {dc['m']:+.3e}   "
                  f"B=0 [{min(cB[0]):+.2e}, {max(cB[0]):+.2e}]  B=1 [{min(cB[1]):+.2e}, {max(cB[1]):+.2e}]")
            print("          by kappa (factors>product): " + "  ".join(
                f"{k}: [{min(v):+.2e}, {max(v):+.2e}] ({len(v)})" for k, v in sorted(o.items())))
        sys.stdout.flush()

main()
