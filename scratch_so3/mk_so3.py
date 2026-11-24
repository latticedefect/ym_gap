"""Migdal-Kadanoff compression of their SO(3) + 1_4 weight (2026-11-23). Laboratory, not a proof.

SO3Lift.price_ad: their SO price of ad U is (4 - (Re tr U)^2)/7 = (4/7) sin^2(theta) on the class angle of U in SU(2).
So their weight exp(-beta * price) is the SU(2) class function exp(-(4 beta/7) sin^2 theta): adjoint, even under U -> -U,
so only integer spins j carry it. The MK step of scratch_mkflow (bond moving w -> w^4, decimation a_j -> a_j^4) is run on
it, and the number of steps to bring the adjoint coefficient a_1 below 0.1, and below its value at the flip's base
beta = log(19/17)/2 (WilsonFlip, every group), is counted against beta.

At weak coupling (4 beta/7) sin^2 theta ~ (8 beta/7) theta^2 / 2: the fundamental coupling of the same small-field action
is beta_F = 8 beta/7, so asymptotic freedom predicts xi ~ e^{(3 pi^2/11)(8/7) beta} = e^{3.077 beta}.
Usage: python3 mk_so3.py > mk_so3.out
"""
import math
import sys
import numpy as np
sys.path.insert(0, __file__.rsplit("/", 2)[0] + "/scratch_mkflow")
from mk_flow import coeffs, mk_step, th  # noqa: E402

def a_SO(beta):
    return coeffs(-(4.0 * beta / 7.0) * np.sin(th) ** 2)

base = a_SO(math.log(19 / 17) / 2)[2]       # a_1 (n = 2j = 2) at the flip's base
print(f"their SO(3)+1_4 weight exp(-beta (4/7) sin^2 theta); a_1 at the flip's base beta = {math.log(19/17)/2:.5f}: {base:.5f}")
print(f"half-integer coefficients vanish: a_1/2 at beta = 5 is {a_SO(5.0)[1]:.2e}")
print(f"{'beta':>6} {'a_1 start':>10} {'steps to 0.1':>13} {'steps to base':>14}")
rows = []
for beta in [2, 4, 6, 8, 10, 12, 14, 16, 20, 24]:
    a = a_SO(beta)
    start = a[2]
    s1 = s2 = None
    for k in range(1, 200):
        a = mk_step(a)
        if s1 is None and a[2] < 0.1:
            s1 = k
        if a[2] < base:
            s2 = k
            break
    rows.append((beta, s1, s2))
    print(f"{beta:>6} {start:>10.4f} {s1:>13} {s2:>14}")
b = np.array([r[0] for r in rows if r[0] >= 6], float)
s = np.array([r[2] for r in rows if r[0] >= 6], float)
slope = np.polyfit(b, s, 1)[0]
print(f"\nsteps to the base grow like {slope:.3f} beta: xi_MK ~ 2^({slope:.3f} beta) = e^({slope*math.log(2):.3f} beta)")
print(f"asymptotic freedom at beta_F = 8 beta/7: e^({3*math.pi**2/11*8/7:.3f} beta)")
