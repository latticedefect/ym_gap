"""The twist as a jitterbug: a continuous path from the untwisted to the twisted kernel along the sheet (exact Z2).

price_theta(U_f) = 1 - Re(e^{i theta} sigma_f) = 1 - sigma_f cos(theta) on the twisted plaquette; theta = 0 untwisted,
theta = pi the 't Hooft twist of Z2.  T_theta = rho_theta T rho_theta, rho_theta = exp(-beta sigma_f (1 - cos theta)/2).
Along the path: the fraction on the areas of two copies, O/E = (Z(L)^2 - Z(2L))/(Z(L)^2 + Z(2L)), should fall
(the colour pairs close up); and its derivative is  dW/dtheta = -2 L beta sin(theta) (m(L) - m(2L)), with m(N) the
expectation of sigma_f on the twisted torus of sheet length N.  Prints O/E along theta and the sign of m(L) - m(2L).
"""
import numpy as np, math, sys
exec(open('sheet_spectra.py').read().split("def main")[0])
def parts(ni, N, beta):
    sites = [(x, t) for x in range(ni) for t in range(N)]
    sidx = {s: k for k, s in enumerate(sites)}
    links = [(s, mu) for s in sites for mu in range(2)]
    lidx = {l: k for k, l in enumerate(links)}
    def sh(s, mu):
        x, t = s
        return ((x + 1) % ni, t) if mu == 0 else (x, (t + 1) % N)
    nL, nS = len(links), len(sites)
    st = np.arange(1 << nL); sig = 1 - 2 * ((st[:, None] >> np.arange(nL)[None, :]) & 1)
    plaqs = [[lidx[(s, 0)], lidx[(sh(s, 0), 1)], lidx[(sh(s, 1), 0)], lidx[(s, 1)]] for s in sites]
    P = np.stack([sig[:, p].prod(axis=1) for p in plaqs], axis=1)
    V = (1 - P).sum(axis=1)
    sf = P[:, sidx[(ni - 1, N - 1)]]
    us = np.arange(1 << nS); ub = 1 - 2 * ((us[:, None] >> np.arange(nS)[None, :]) & 1)
    ls = np.array([sidx[l[0]] for l in links]); le = np.array([sidx[sh(l[0], l[1])] for l in links])
    uu = ub[:, ls] * ub[:, le]
    kz = np.array([np.exp(-beta * (1 - sig[z][None, :] * uu)).prod(axis=1).sum() for z in range(len(st))])
    K = kz[np.bitwise_xor.outer(st, st)]
    return K, V, sf
def frac(ev, L):
    a, b = np.sum(ev ** L), np.sum(ev ** (2 * L))
    return (a * a - b) / (a * a + b)
thetas = np.linspace(0, math.pi, 13)
for (ni, N) in [(2, 2), (2, 3)]:
    for beta in [0.2, 0.5, 1.0]:
        K, V, sf = parts(ni, N, beta)
        rows = {L: [] for L in (1, 2, 3)}
        mono = {L: True for L in (1, 2, 3)}
        msign = {L: [] for L in (1, 2, 3)}
        for th in thetas:
            D = np.exp(-beta * (V + sf * (1 - math.cos(th))) / 2)
            T = D[:, None] * K * D[None, :]
            w, U = np.linalg.eigh(T); w = np.clip(w, 0, None)
            # m(N) = <sigma_f> on the torus of sheet length N: tr(diag(sf) T^N)/tr(T^N)
            sfU = (U * sf[:, None]).T @ U   # U^T diag(sf) U, diagonal entries give <n|sf|n>
            dsf = np.diag(sfU)
            for L in (1, 2, 3):
                rows[L].append(frac(w, L))
                mL = np.sum(dsf * w ** L) / np.sum(w ** L); m2L = np.sum(dsf * w ** (2 * L)) / np.sum(w ** (2 * L))
                msign[L].append(mL - m2L)
        out = []
        for L in (1, 2, 3):
            r = np.array(rows[L]); dec = np.all(np.diff(r) <= 1e-12)
            ms = np.array(msign[L][1:])
            out.append(f"L={L}: O/E {r[0]:.4e} -> {r[-1]:.4e} monotone fall {'yes' if dec else 'NO'}; m(L)-m(2L) >= 0 on the path: {'yes' if np.all(ms >= -1e-12) else 'NO'}")
        print(f"{ni}x{N} beta={beta}:  " + "  |  ".join(out)); sys.stdout.flush()
