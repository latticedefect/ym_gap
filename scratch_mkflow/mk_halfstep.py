"""The half-step compression (scale sqrt 2) against the doubling (scale 2) in the Migdal-Kadanoff flow, SU(2).

One MK step with scale b in d = 4: bond moving raises the plaquette weight to the power b^(d-2), then decimation in a
plane glues b^2 plaquettes into one (a_j -> a_j^(b^2)). b = 2: power 4, a -> a^4 (mk_flow.py). b = sqrt 2, the
half-step (1 + i): power 2, a -> a^2. Two half-steps are one doubling in scale.
"""
import math
import numpy as np
from mk_flow import coeffs, logweight, mk_step, th


def half_step(a):
    lw = logweight(a)
    a1 = coeffs(2 * lw)        # bond moving with b^(d-2) = 2
    return a1 ** 2             # decimation of b^2 = 2 plaquettes


b1 = math.log(19 / 17) / 2
a_base = coeffs(b1 * (np.cos(th) - 1.0))[1]
print(" beta   doublings to base   half-steps to base   half-steps / 2")
for beta in [1.0, 2.0, 3.0, 4.0, 6.0, 8.0]:
    a = coeffs(beta * (np.cos(th) - 1.0)); k = 0
    while a[1] >= a_base and k < 400:
        a = mk_step(a); k += 1
    a = coeffs(beta * (np.cos(th) - 1.0)); h = 0
    while a[1] >= a_base and h < 800:
        a = half_step(a); h += 1
    print(f" {beta:4.1f}   {k:6d}               {h:6d}              {h / 2:6.1f}")
print("\ncorrections per half-step, c_j = log a_{j+1} - 2 log a_j (ideal p = 2), at beta = 4:")
a = coeffs(4.0 * (np.cos(th) - 1.0))
for j in range(40):
    an = half_step(a)
    if an[1] < 1e-30:
        break
    if j % 4 == 0 or an[1] < 0.2:
        print(f"  {j:2d}  a = {a[1]:.4e}   c = {math.log(an[1]) - 2 * math.log(a[1]):.4f}")
    a = an
print(f"near Haar the half-step correction is log 4 = {math.log(4):.4f}; collapse below 1/4 (p = 2: a < e^(-C))")
