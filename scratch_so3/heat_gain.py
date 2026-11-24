"""The Migdal-Kadanoff map on the heat-kernel family, and its gain (2026-11-23). Laboratory, not a proof.

TorusTwoD.heat: a_n(c) = exp(-(c/4) n(n+2)), n = 2j. Decimation is exact on it: a_n -> a_n^4 is heat(4c).
Bond moving w -> w^4 leaves the family; project back by matching one coefficient (m = 1 for SU(2), m = 2 for the
SO(3) + 1_4 weight, whose odd coefficients vanish). One step is then c -> R(c) = 4 c_bm(c), with heat(c_bm).a_m equal
to a_m of w^4. In four dimensions the heat-kernel step is marginal at leading order (bond moving c -> c/4, decimation
c -> 4c); the gain G(c) = R(c) - c is the subleading correction, the source of the flow to strong coupling.
Usage: python3 heat_gain.py > heat_gain.out
"""
import math
import sys
import numpy as np
sys.path.insert(0, __file__.rsplit("/", 2)[0] + "/scratch_mkflow")
from mk_flow import coeffs, logweight, n  # noqa: E402

def heat_coeffs(c, even=False):
    a = np.exp(-(c / 4.0) * n * (n + 2.0))
    if even:
        a = np.where(n % 2 == 0, a, 0.0)
    return a

def R(c, m, even):
    a = heat_coeffs(c, even)
    b = coeffs(4 * logweight(a))            # bond moving: w -> w^4
    cbm = -math.log(b[m]) / (m * (m + 2) / 4.0)
    return 4 * cbm, b, cbm

for label, m, even in (("SU(2), matched on n = 1", 1, False), ("SO(3) + 1_4, matched on n = 2", 2, True)):
    print(label)
    print(f"{'c':>8} {'R(c)':>10} {'G = R - c':>11} {'G/c^2':>9} {'a_3 or a_4 of w^4 / heat':>26}")
    for c in [0.02, 0.05, 0.1, 0.2, 0.4, 0.8, 1.5, 3.0, 6.0]:
        r, b, cbm = R(c, m, even)
        k = 3 if not even else 4
        hk = math.exp(-(cbm / 4) * k * (k + 2))
        print(f"{c:>8.3f} {r:>10.5f} {r - c:>11.5f} {(r - c) / c**2:>9.4f} {b[k] / hk:>26.4f}")
    print()
