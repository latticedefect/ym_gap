"""z2_door.py: the start of FluxTelescope.FamilyAreaStart on exact Z2 tori (2026-11-19).

The door's smallest chain: m = 2, c0 = 1, one step b = 2.
  x0 = crossTorus m c0 c0 = periods (i:1, a:1, j:2, k:2)   (the start slab)
  y0 = crossTorus m c1 c0 = periods (i:2, a:1, j:2, k:2)   (i wound)
  x1 = crossTorus m c1 c1 = the cube 2^4                    (a wound)
Axes as in torus4.py: (i, a, m, j) = (0, 1, 2, 3); the Lean's sheet on (i, a) is torus4's plane (0, 1) at
x_0 = p_0 - 1, x_1 = p_1 - 1 (`brute(..., sheet=True)`).  Convention: counting measure, price 1 - sigma.

Method for the tori with 24 slice links: transfer along a (axis 1) in temporal gauge,
  Z = 2^{Ns (L-1)} sum_tau tr(T^L U_{c_tau}),   T(X, Y) = V(X) K(X, Y),
V(X) = exp(-2 beta #odd spatial plaquettes), K(X, Y) = exp(-2 beta #{l : X_l != Y_l}), c_tau the links flipped by the
gauge transformation tau; the twist is U_M, M = the i-links at x_i = p_i - 1 (V(X + M) = V(X)).
  L = 1: tr(T U_c) = exp(-2 beta |c|) sum_X V(X).
  L = 2: tr(T^2 U_c) = (1/N) sum_{w : w & c = 0} Vhat_w^2 (1 + e^{-4b})^{S-|c|-|w|} (1 - e^{-4b})^{|w|} (2 e^{-2b})^{|c|},
Vhat the Walsh-Hadamard transform of V (2^24 entries).  Validated below against torus4.brute and an explicit T.
"""
import itertools, math, sys, time
import numpy as np

sys.path.insert(0, __file__.rsplit('/', 1)[0])
import torus4 as t4

def slice_geometry(pi, pm, pj):
    """the slice (axes 0, 2, 3 of the torus) with periods (pi, pm, pj): links, spatial plaquettes, gauge masks, twist."""
    per = (pi, pm, pj)
    sites = list(itertools.product(*[range(p) for p in per]))
    sidx = {s: n for n, s in enumerate(sites)}
    def sh(s, mu):
        t = list(s); t[mu] = (t[mu] + 1) % per[mu]; return tuple(t)
    links = [(s, mu) for s in sites for mu in range(3)]
    lidx = {l: n for n, l in enumerate(links)}
    plaq = []
    for mu, nu in itertools.combinations(range(3), 2):
        for s in sites:
            plaq.append((lidx[(s, mu)], lidx[(sh(s, mu), nu)], lidx[(sh(s, nu), mu)], lidx[(s, nu)]))
    gauge = []
    for tau in itertools.product((0, 1), repeat=len(sites)):
        c = 0
        for (s, mu), b in lidx.items():
            if tau[sidx[s]] ^ tau[sidx[sh(s, mu)]]:
                c |= 1 << b
        gauge.append(c)
    M = 0
    for (s, mu), b in lidx.items():
        if mu == 0 and s[0] == pi - 1:
            M |= 1 << b
    return dict(S=len(links), Ns=len(sites), plaq=plaq, gauge=gauge, M=M)

def nodd(geo):
    S = geo["S"]
    X = np.arange(1 << S, dtype=np.uint32)
    cnt = np.zeros(1 << S, dtype=np.uint8)
    for (b1, b2, b3, b4) in geo["plaq"]:
        cnt += (((X >> b1) ^ (X >> b2) ^ (X >> b3) ^ (X >> b4)) & 1).astype(np.uint8)
    del X
    return cnt

def wht(v):
    v = v.copy(); n = v.size; h = 1
    while h < n:
        a = v.reshape(-1, 2, h)
        x, y = a[:, 0, :].copy(), a[:, 1, :]
        a[:, 0, :] += y
        a[:, 1, :] = x - y
        h *= 2
    return v

def popcount(a):
    a = a.astype(np.uint32)
    c = np.zeros(a.shape, dtype=np.int64)
    while np.any(a):
        c += (a & 1).astype(np.int64); a >>= 1
    return c

def Z_transfer(geo, cnt, beta, L, twist):
    """Z (counting measure, price convention) of the torus with this slice and period L along a, by the formulas."""
    S, Ns = geo["S"], geo["Ns"]
    V = np.exp(-2.0 * beta * cnt.astype(np.float64))
    cs = [c ^ geo["M"] if twist else c for c in geo["gauge"]]
    if L == 1:
        sV = V.sum()
        return float(sum(math.exp(-2 * beta * bin(c).count("1")) for c in cs) * sV)
    assert L == 2
    Vh = wht(V)
    keep = np.nonzero(np.abs(Vh) > 1e-12 * np.abs(Vh).max())[0]
    w = keep.astype(np.int64); Vh2 = Vh[keep] ** 2
    pw = popcount(w)
    p, mq = 1 + math.exp(-4 * beta), 1 - math.exp(-4 * beta)
    tot = 0.0
    for c in cs:
        nc = bin(c).count("1")
        sel = (w & c) == 0
        tot += float(np.sum(Vh2[sel] * p ** (S - nc - pw[sel]) * mq ** pw[sel])) * (2 * math.exp(-2 * beta)) ** nc
    return 2.0 ** (Ns * (L - 1)) * tot / V.size

def Z_explicit(geo, cnt, beta, L, twist):
    """the same Z by an explicit transfer matrix (small slices only)."""
    S = geo["S"]; N = 1 << S
    V = np.exp(-2.0 * beta * cnt.astype(np.float64))
    X = np.arange(N)
    D = X[:, None] ^ X[None, :]
    T = V[:, None] * np.exp(-2.0 * beta * popcount(D))
    TL = np.linalg.matrix_power(T, L)
    tot = 0.0
    for c in geo["gauge"]:
        cc = c ^ geo["M"] if twist else c
        tot += TL[X, X ^ cc].sum()
    return 2.0 ** (geo["Ns"] * (L - 1)) * float(tot)

def Z_brute(per4, beta, twist):
    return t4.brute("Z2", per4, beta, twist, [])

def torusZ(per4, beta, twist, cache):
    pi, pa, pm, pj = per4
    key = (pi, pm, pj)
    if key not in cache:
        geo = slice_geometry(pi, pm, pj)
        cache[key] = (geo, nodd(geo))
    geo, cnt = cache[key]
    return Z_transfer(geo, cnt, beta, pa, twist)

def main():
    t0 = time.time()
    cache = {}
    print("# z2_door.py: the start of FamilyAreaStart on exact Z2 tori (counting measure, price 1 - sigma)")
    print("## validation: the transfer formulas against torus4.brute and an explicit transfer matrix")
    worst = 0.0
    for per4 in [(2, 2, 1, 1), (1, 2, 2, 1), (2, 1, 2, 1), (1, 1, 2, 2), (2, 2, 1, 1), (1, 2, 1, 2)]:
        for beta in (0.25, 1.0):
            for tw in (False, True):
                a = torusZ(per4, beta, tw, cache); b = Z_brute(per4, beta, tw)
                worst = max(worst, abs(a - b) / b)
    print(f"transfer vs brute force, 6 tori x 2 couplings x (plain, twisted): worst relative difference {worst:.1e}")
    worst = 0.0
    for per3 in [(2, 2, 1), (1, 2, 2), (2, 1, 2)]:
        geo = slice_geometry(*per3); cnt = nodd(geo)
        for beta in (0.25, 1.0, 3.0):
            for tw in (False, True):
                a = Z_transfer(geo, cnt, beta, 2, tw); b = Z_explicit(geo, cnt, beta, 2, tw)
                worst = max(worst, abs(a - b) / b)
    print(f"WHT formula vs explicit transfer matrix, slices of 12 links, L = 2: worst relative difference {worst:.1e}")
    print(f"(validation {time.time() - t0:.0f} s)")
    print()
    print("## the chain x0 = (i1,a1,j2,k2) -> y0 = (i2,a1,j2,k2) -> x1 = cube 2^4")
    print("Phi = (1 - Ztw/Z)/2; F = Phi Z the flux weight; rate = Z(x1)^{1/4}; theta = F(x0)/rate;")
    print("thetaJ = Phi(x0) e^{beta Np} Z(x0)/2^{links} (Jensen: rate >= 1 in that normalisation, so thetaJ >= theta);")
    print("frozen = (1 - e^{-8 beta})/2 (the (i, a) plaquettes of x0 are commutators of period-1 links).")
    print("step_i = log(F(y0)/F(x0)^2), step_a = log(F(x1)/F(y0)^2) (both <= 0 by the Lean);")
    print("sub_i = log(Z(y0)/Z(x0)^2), sub_a = log(Z(x1)/Z(y0)^2) (<= 0).")
    hdr = ("beta", "Phi(x0)", "frozen", "Phi(y0)", "Phi(x1)", "theta", "theta^4", "thetaJ", "step_i", "step_a", "sub_i", "sub_a")
    print(" ".join(f"{h:>10}" for h in hdr))
    rows = []
    for beta in (0.1, 0.25, 0.44, 0.5, 1.0, 2.0, 3.0, 4.0, 6.0, 8.0):
        Z = {}; Zt = {}
        for name, per4 in (("x0", (1, 1, 2, 2)), ("y0", (2, 1, 2, 2)), ("x1", (2, 2, 2, 2))):
            Z[name] = torusZ(per4, beta, False, cache); Zt[name] = torusZ(per4, beta, True, cache)
        Phi = {k: (1 - Zt[k] / Z[k]) / 2 for k in Z}
        F = {k: Phi[k] * Z[k] for k in Z}
        rate = Z["x1"] ** 0.25
        theta = F["x0"] / rate
        thetaJ = Phi["x0"] * math.exp(beta * 6 * 4) * Z["x0"] / 2 ** 16
        frozen = (1 - math.exp(-8 * beta)) / 2
        r = (beta, Phi["x0"], frozen, Phi["y0"], Phi["x1"], theta, theta ** 4, thetaJ,
             math.log(F["y0"] / F["x0"] ** 2), math.log(F["x1"] / F["y0"] ** 2),
             math.log(Z["y0"] / Z["x0"] ** 2), math.log(Z["x1"] / Z["y0"] ** 2))
        rows.append(r)
        print(" ".join(f"{v:10.4g}" for v in r), flush=True)
    np.save(__file__.rsplit('/', 1)[0] + "/z2_door_rows.npy", np.array(rows))
    print(f"(total {time.time() - t0:.0f} s)")

if __name__ == "__main__":
    main()
