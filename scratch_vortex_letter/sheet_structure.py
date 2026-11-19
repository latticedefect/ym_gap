"""Which structure carries W0 <= W along the sheet at L >= 2?

(a) Random group-convolution kernels on (Z2)^n: K(X,Y) = k(X xor Y) with positive Walsh coefficients, D and rho random
    positive diagonals.  (b) The exact Z2 slice (2x2) with random couplings: each slice plaquette its own beta_p, each
    link of the step its own beta_l, the twisted plaquette flipped.  (c) As (b) but the twist on a plaquette chosen at
    random.  Count of W0 - W > 0 at L = 1..4 (b = 2).
"""
import math, itertools, numpy as np, sys
rng = np.random.default_rng(7)
def defect(ev, evk, L, b=2):
    Z = lambda e, n: np.sum(e ** n)
    Z0 = lambda n: (Z(ev, n) + Z(evk, n)) / 2
    return (b * math.log(Z0(L)) - math.log(Z0(b * L))) - (b * math.log(Z(ev, L)) - math.log(Z(ev, b * L)))
def walsh(v):
    v = v.copy(); h = 1; n = len(v)
    while h < n:
        for i in range(0, n, 2 * h):
            a = v[i:i+h].copy(); c = v[i+h:i+2*h].copy(); v[i:i+h] = a + c; v[i+h:i+2*h] = a - c
        h *= 2
    return v
nb = 6; S = np.arange(1 << nb)
X = np.bitwise_xor.outer(S, S)
cnt = np.zeros(4, int)
for t in range(1000):
    kh = rng.exponential(size=1 << nb) * np.exp(-rng.uniform(0, 3) * rng.random(1 << nb))
    k = walsh(kh) / (1 << nb)
    K = k[X]
    D = np.exp(rng.normal(scale=1.0, size=1 << nb)); rho = np.exp(rng.normal(scale=1.0, size=1 << nb))
    T = D[:, None] * K * D[None, :]; Tk = (rho * D)[:, None] * K * (rho * D)[None, :]
    ev = np.clip(np.linalg.eigvalsh(T), 0, None); evk = np.clip(np.linalg.eigvalsh(Tk), 0, None)
    for L in range(1, 5):
        if defect(ev, evk, L) > 1e-12: cnt[L - 1] += 1
print("(a) group convolution, random diagonals, 1000 draws: positive at L=1..4:", cnt.tolist())

def build_random(ni, N, bp, bl, tw):
    sites = [(x, s) for x in range(ni) for s in range(N)]
    sidx = {s: k for k, s in enumerate(sites)}
    links = [(s, mu) for s in sites for mu in range(2)]
    lidx = {l: k for k, l in enumerate(links)}
    def sh(s, mu):
        x, u = s
        return ((x + 1) % ni, u) if mu == 0 else (x, (u + 1) % N)
    nL, nS = len(links), len(sites)
    st = np.arange(1 << nL); sig = 1 - 2 * ((st[:, None] >> np.arange(nL)[None, :]) & 1)
    plaqs = [[lidx[(s, 0)], lidx[(sh(s, 0), 1)], lidx[(sh(s, 1), 0)], lidx[(s, 1)]] for s in sites]
    P = np.stack([sig[:, p].prod(axis=1) for p in plaqs], axis=1)
    V = ((1 - P) * bp[None, :]).sum(axis=1)
    Vk = V - bp[tw] * (1 - P[:, tw]) + bp[tw] * (1 + P[:, tw])
    us = np.arange(1 << nS); ub = 1 - 2 * ((us[:, None] >> np.arange(nS)[None, :]) & 1)
    ls = np.array([sidx[l[0]] for l in links]); le = np.array([sidx[sh(l[0], l[1])] for l in links])
    uu = ub[:, ls] * ub[:, le]
    kz = np.array([np.exp(-(bl[None, :] * (1 - sig[z][None, :] * uu))).prod(axis=1).sum() for z in range(len(st))])
    K = kz[np.bitwise_xor.outer(st, st)]
    D = np.exp(-V / 2); Dk = np.exp(-Vk / 2)
    return D[:, None] * K * D[None, :], Dk[:, None] * K * Dk[None, :]
for label, randtw in [("(b) exact Z2 slice 2x2, random couplings, twist at the corner", False),
                      ("(c) exact Z2 slice 2x2, random couplings, twist at a random plaquette", True)]:
    cnt = np.zeros(4, int); n = 300
    for t in range(n):
        scale = rng.uniform(0.05, 1.5)
        bp = rng.uniform(0.2, 1.8, size=4) * scale; bl = rng.uniform(0.2, 1.8, size=8) * scale
        tw = rng.integers(4) if randtw else 3
        T, Tk = build_random(2, 2, bp, bl, tw)
        ev = np.clip(np.linalg.eigvalsh(T), 0, None); evk = np.clip(np.linalg.eigvalsh(Tk), 0, None)
        for L in range(1, 5):
            if defect(ev, evk, L) > 1e-12: cnt[L - 1] += 1
    print(f"{label}, {n} draws: positive at L=1..4:", cnt.tolist()); sys.stdout.flush()
