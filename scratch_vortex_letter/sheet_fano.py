"""The eight twist sectors of the exact 3D Z2 torus and the Fano plane (cut along the sheet direction j).

A twist is one Z2 per coordinate plane, n = (n_ia, n_ij, n_aj) in F2^3: eight sectors, the untwisted one and seven
twisted ones, the points of the Fano plane; its lines are the triples with n + n' + n'' = 0.  Cut along j: the
twist in the plane (i, a) lies in the slices (the twisted kernel T_1 = rho T rho); the twists in (i, j) and (a, j) are
the slice's centre symmetries U_i (flip the i-links at x_i = 0) and U_a (flip the a-links at x_a = 0), inserted once
round the sheet.  So  Z_n(L) = tr(U_i^{n_ij} U_a^{n_aj} T_{n_ia}^L).

Tests at sheet length L (b = 2, the sheet direction doubled):
  item (x):   omega_n = (2 log Z_n(L) - log Z_n(2L)) - (2 log Z_0(L) - log Z_0(2L)) <= 0, for each Fano point n;
  the lines:  for each line {n, n', n''}:  d_line = log r_n'' - log r_n - log r_n'  (r = Z_n / Z_0), and the sign of
              omega_n'' - omega_n - omega_n'.
"""
import numpy as np, math, sys, itertools
exec(open('sheet_spectra.py').read().split("def main")[0])
def masks(ni, N):
    sites = [(x, t) for x in range(ni) for t in range(N)]
    links = [(s, mu) for s in sites for mu in range(2)]
    mi = sum(1 << k for k, (s, mu) in enumerate(links) if mu == 0 and s[0] == 0)
    ma = sum(1 << k for k, (s, mu) in enumerate(links) if mu == 1 and s[1] == 0)
    return mi, ma, len(links)
pts = [n for n in itertools.product((0, 1), repeat=3) if any(n)]
lines = [L3 for L3 in itertools.combinations(pts, 3) if all((L3[0][k] + L3[1][k] + L3[2][k]) % 2 == 0 for k in range(3))]
assert len(lines) == 7
name = lambda n: f"{n[0]}{n[1]}{n[2]}"
print("points n = (n_ia, n_ij, n_aj); lines:", "  ".join("{" + ",".join(name(p) for p in l) + "}" for l in lines))
for (ni, N) in [(2, 2), (2, 3), (3, 2)]:
    mi, ma, nL = masks(ni, N)
    st = np.arange(1 << nL)
    for beta in [0.1, 0.2, 0.3, 0.5, 0.76, 1.0]:
        T, Tk = build(ni, N, beta)
        Z = {}
        for m, A in ((0, T), (1, Tk)):
            w, V = np.linalg.eigh(A); w = np.clip(w, 0, None)
            for ni_, na_ in itertools.product((0, 1), repeat=2):
                msk = (mi if ni_ else 0) ^ (ma if na_ else 0)
                d = np.einsum('ij,ij->j', V, V[st ^ msk, :])   # diag of V^T U V
                for Lp in range(1, 9):
                    Z[((m, ni_, na_), Lp)] = float(np.sum(d * w ** Lp))
        out = []
        for L in (1, 2, 3, 4):
            def W(n): return 2 * math.log(Z[(n, L)]) - math.log(Z[(n, 2 * L)])
            om = {n: W(n) - W((0, 0, 0)) for n in pts}
            lr = {n: math.log(Z[(n, L)] / Z[((0, 0, 0), L)]) for n in pts}
            xok = all(om[n] <= 1e-12 for n in pts)
            worst = max(pts, key=lambda n: om[n])
            dl = [lr[l[2]] - lr[l[0]] - lr[l[1]] for l in lines]
            do = [om[l[2]] - om[l[0]] - om[l[1]] for l in lines]
            # the line relation is symmetric only up to which point is n''; test all three orientations
            dl_all = [lr[c] - lr[a] - lr[b] for l in lines for (a, b, c) in ((l[0], l[1], l[2]), (l[0], l[2], l[1]), (l[1], l[2], l[0]))]
            out.append(f"L={L}: (x) {'all 7' if xok else 'FAILS at ' + name(worst)} (max omega {om[worst]:+.2e}); "
                       f"log r_n''-log r_n-log r_n' in [{min(dl_all):+.2e}, {max(dl_all):+.2e}]")
        print(f"{ni}x{N} beta={beta:4.2f}")
        for o in out: print("    " + o)
        if beta in (0.2, 0.76) and (ni, N) == (2, 2):
            L = 2
            print("    r_n at L=2:", "  ".join(f"{name(n)}:{Z[(n, L)] / Z[((0,0,0), L)]:.6f}" for n in pts))
        sys.stdout.flush()
