"""The sheet's defect against the vortex deficit itself (exact Z2, as sheet_spectra.py).

For q = 2 the vortex deficit of the torus with sheet length L is Phi(L) = (1 - r(L))/2, r = Z_1/Z.  Winding the sheet
L -> 2L, VortexBlock.xvortexDeficit_sheet_le gives Phi(2L) <= 2 Phi(L) + max(0, W0 - W),
W0 - W = 2 log(1 - Phi(L)) - log(1 - Phi(2L)).  eta = max(0, W0 - W)/Phi(L): the chain needs eta bounded, not small.
"""
import math, numpy as np, sys
exec(open('sheet_spectra.py').read().split("def main")[0])
print("slice beta   L   Phi(L)       Phi(2L)/(2Phi)   W0-W          eta")
for (ni, N) in [(2, 2), (2, 3)]:
    for beta in [0.1, 0.2, 0.3, 0.5, 0.76, 1.0]:
        T, Tk = build(ni, N, beta)
        ev = np.clip(np.linalg.eigvalsh(T), 0, None); evk = np.clip(np.linalg.eigvalsh(Tk), 0, None)
        for L in [1, 2, 3, 4]:
            r1 = np.sum(evk ** L) / np.sum(ev ** L); r2 = np.sum(evk ** (2 * L)) / np.sum(ev ** (2 * L))
            p1, p2 = (1 - r1) / 2, (1 - r2) / 2
            d = 2 * math.log(1 - p1) - math.log(1 - p2)
            print(f"{ni}x{N}  {beta:4.2f}  {L}  {p1:11.4e}  {p2/(2*p1):10.4f}  {d:+12.4e}  {max(0.0, d)/p1:9.3e}")
        sys.stdout.flush()
