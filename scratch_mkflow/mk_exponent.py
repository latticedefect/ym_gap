"""The vacuum corrections in the exponent along the MK flow (for YMGap/VacuumExponent.lean).

Ideal compression raises the plaquette coefficient to the fourth power (p = 4, as on the 2D torus). The MK step's
correction is c_j = log a_{j+1} - 4 log a_j for a = a_1/2. VacuumExponent.collapse: once
log a_j + C/(p - 1) < 0, with C a bound on the later corrections, a falls like exp(-delta 4^k).
"""
import math
import numpy as np
from mk_flow import coeffs, mk_step, th

for beta in [1.0, 2.0, 4.0, 8.0]:
    a = coeffs(beta * (np.cos(th) - 1.0))
    print(f"beta = {beta}")
    print("   j    a_1/2        c_j      log a_j + c_j/3")
    for j in range(60):
        an = mk_step(a)
        if an[1] <= 0 or a[1] <= 0:
            break
        c = math.log(an[1]) - 4 * math.log(a[1])
        print(f"  {j:2d}  {a[1]:.4e}  {c:8.4f}  {math.log(a[1]) + c / 3:8.4f}")
        a = an
        if a[1] < 1e-60:
            break
print(f"log 256 = {math.log(256):.4f};  collapse threshold 256^(-1/3) = {256 ** (-1 / 3):.4f}")
