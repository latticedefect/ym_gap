"""How general is W0 <= W along the sheet at L >= 2?  (No-flux sheet defect, VortexBlock.)

(1) Exact Z2 along the sheet (sheet_spectra.build), fine beta grid, b = 2 and 3, L = 1..5.
(2) Random positive kernels T = D K D (K a random positive convolution-free PSD matrix) and T_1 = rho T rho with rho
    a random positive diagonal, q = 2: is (Z(L)+Z1(L))^b / ... the same inequality, with no gauge structure.
W0 - W = (b log Z0(L) - log Z0(bL)) - (b log Z(L) - log Z(bL)),  Z0 = (Z + Z1)/2.
"""
import math, numpy as np, sys
exec(open('sheet_spectra.py').read().split("def main")[0])
def d(ev, evk, L, b):
    Z = lambda e, n: np.sum(e ** n)
    Z0 = lambda n: (Z(ev, n) + Z(evk, n)) / 2
    return (b * math.log(Z0(L)) - math.log(Z0(b * L))) - (b * math.log(Z(ev, L)) - math.log(Z(ev, b * L)))
print("(1) exact Z2: slice, beta, then W0-W for (b, L) = (2,1..5), (3,1..3); '+' marks a positive value")
for (ni, N) in [(2, 2), (2, 3)]:
    for beta in [0.05, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.76, 0.85, 1.0, 1.5, 2.0]:
        T, Tk = build(ni, N, beta)
        ev = np.clip(np.linalg.eigvalsh(T), 0, None); evk = np.clip(np.linalg.eigvalsh(Tk), 0, None)
        row = [f"{d(ev, evk, L, 2):+.1e}" for L in range(1, 6)] + ["|"] + [f"{d(ev, evk, L, 3):+.1e}" for L in range(1, 4)]
        print(f"  {ni}x{N} {beta:4.2f}  " + " ".join(row)); sys.stdout.flush()
print("(2) random positive kernels, n = 8, T_1 = rho T rho: count of W0 - W > 0 at L = 1, 2, 3, 4 (b = 2), of 2000")
rng = np.random.default_rng(1)
cnt = np.zeros(4, int); worst = np.zeros(4)
for trial in range(2000):
    A = rng.normal(size=(8, 8)); T = A @ A.T / 8 + 1e-3 * np.eye(8)
    rho = np.exp(rng.normal(scale=rng.uniform(0.05, 1.5), size=8))
    Tk = rho[:, None] * T * rho[None, :]
    ev = np.clip(np.linalg.eigvalsh(T), 0, None); evk = np.clip(np.linalg.eigvalsh(Tk), 0, None)
    for L in range(1, 5):
        v = d(ev, evk, L, 2)
        if v > 1e-12:
            cnt[L - 1] += 1; worst[L - 1] = max(worst[L - 1], v)
print("  positive counts:", cnt.tolist(), " largest:", [f"{w:.2e}" for w in worst])
