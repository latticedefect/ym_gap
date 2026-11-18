"""Exact Z2 transfer spectra along the twist's sheet (3D, cut along the sheet direction j).

The slice is the 2D torus (i, a) of sides n_i x N.  The step along j is T = D K D: K the convolution by the
link weight of the plaquettes joining two slices (threads summed), D = exp(-beta V/2), V the slice potential.
The twisted kernel is T_k = rho T rho, rho = exp(-beta (V_k - V)/2), with the one plaquette (i, a) at
(x_i, x_a) = (n_i - 1, N - 1) flipped (the 't Hooft twist of Z2).  Price: 1 - sigma (sigma = +-1).

Prints the normalised spectra u_n = lambda_n / lambda_0 of T and T_k (sorted), the check of the
domination u'_n <= u_n, and omega = (b log Z_k(L) - log Z_k(bL)) - (b log Z(L) - log Z(bL)) for b = 2.
"""
import itertools, sys, math
import numpy as np

def build(ni, N, beta):
    sites = [(x, t) for x in range(ni) for t in range(N)]
    sidx = {s: k for k, s in enumerate(sites)}
    links = [(s, mu) for s in sites for mu in range(2)]
    lidx = {l: k for k, l in enumerate(links)}
    def sh(s, mu):
        x, t = s
        return ((x + 1) % ni, t) if mu == 0 else (x, (t + 1) % N)
    nL, nS = len(links), len(sites)
    states = np.arange(1 << nL)
    bits = ((states[:, None] >> np.arange(nL)[None, :]) & 1)       # 0 -> +1, 1 -> -1
    sig = 1 - 2 * bits
    plaqs = [[lidx[(s, 0)], lidx[(sh(s, 0), 1)], lidx[(sh(s, 1), 0)], lidx[(s, 1)]] for s in sites]
    P = np.ones((len(states), len(plaqs)))
    for k, p in enumerate(plaqs):
        P[:, k] = sig[:, p].prod(axis=1)
    V = (1 - P).sum(axis=1)
    tw = sidx[(ni - 1, N - 1)]
    Vk = V - (1 - P[:, tw]) + (1 + P[:, tw])
    # K(X, Y) = k(X xor Y), k(Z) = sum_u prod_links exp(-beta (1 - Z_l u_s u_{s+mu}))
    us = np.arange(1 << nS)
    ubits = 1 - 2 * ((us[:, None] >> np.arange(nS)[None, :]) & 1)
    link_s = np.array([sidx[l[0]] for l in links]); link_e = np.array([sidx[sh(l[0], l[1])] for l in links])
    uu = ubits[:, link_s] * ubits[:, link_e]                       # (nu, nL)
    kz = np.zeros(len(states))
    for z in range(len(states)):
        prod = (sig[z][None, :] * uu)
        kz[z] = np.exp(-beta * (1 - prod)).prod(axis=1).sum()
    K = kz[np.bitwise_xor.outer(states, states)]
    D = np.exp(-beta * V / 2); rho = np.exp(-beta * (Vk - V) / 2)
    T = D[:, None] * K * D[None, :]
    Tk = (rho * D)[:, None] * K * (rho * D)[None, :]
    return T, Tk

def main():
    for (ni, N) in [(2, 2), (2, 3), (3, 2)]:
        for beta in [0.1, 0.2, 0.3, 0.5, 0.76, 1.0]:
            T, Tk = build(ni, N, beta)
            ev = np.sort(np.linalg.eigvalsh(T))[::-1]; evk = np.sort(np.linalg.eigvalsh(Tk))[::-1]
            ev = np.clip(ev, 0, None); evk = np.clip(evk, 0, None)
            u = ev / ev[0]; uk = evk / evk[0]
            dom = np.all(uk <= u + 1e-12)
            viol = np.max(uk - u)
            first = np.argmax(uk - u > 1e-12) if not dom else -1
            out = []
            for L in [1, 2, 3, 4]:
                Z = lambda e, n: np.sum(e ** n)
                om = (2 * math.log(Z(evk, L)) - math.log(Z(evk, 2 * L))) - (2 * math.log(Z(ev, L)) - math.log(Z(ev, 2 * L)))
                r = Z(evk, L) / Z(ev, L)
                out.append(f"L={L}: r={r:.6f} omega={om:+.3e}")
            print(f"{ni}x{N} beta={beta:4.2f}  u1={u[1]:.4f} u1'={uk[1]:.4f}  dominated={dom} (max u'-u = {viol:+.2e}, first at n={first})")
            print("     " + "  ".join(out))
            sys.stdout.flush()
main()
