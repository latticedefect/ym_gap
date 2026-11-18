"""The excited weight of the twisted and untwisted kernels along the sheet (exact Z2, as sheet_spectra.py).

s(L) = sum_{n>0} (lambda_n/lambda_0)^L, s'(L) the same for the twisted kernel.  The sufficient condition of
SheetPurity (b = 2):  s'(L) <= s(L) - s(L)^2 (1 + s(L)) / 2   ==>   omega <= 0.
"""
import math, numpy as np, sys
sys.argv = ['x']
exec(open('sheet_spectra.py').read().split("def main")[0])
for (ni, N) in [(2, 2), (2, 3)]:
    for beta in [0.1, 0.2, 0.3, 0.5, 0.76, 1.0]:
        T, Tk = build(ni, N, beta)
        ev = np.clip(np.sort(np.linalg.eigvalsh(T))[::-1], 0, None)
        evk = np.clip(np.sort(np.linalg.eigvalsh(Tk))[::-1], 0, None)
        u, uk = ev[1:] / ev[0], evk[1:] / evk[0]
        row = []
        for L in [1, 2, 3, 4]:
            s, sk = np.sum(u ** L), np.sum(uk ** L)
            Z = lambda e, n: np.sum(e ** n)
            om = (2 * math.log(Z(evk, L)) - math.log(Z(evk, 2 * L))) - (2 * math.log(Z(ev, L)) - math.log(Z(ev, 2 * L)))
            cond = sk <= s - s ** 2 * (1 + s) / 2
            row.append(f"L={L}: s={s:.3e} s'={sk:.3e} cond={'Y' if cond else 'n'} omega={om:+.2e}")
        print(f"{ni}x{N} beta={beta:4.2f}  " + " | ".join(row)); sys.stdout.flush()
