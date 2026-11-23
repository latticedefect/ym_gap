"""The descent to the flip's base in the Migdal-Kadanoff approximation (for CompressionDoor.DescentAt).

The base of the compression door is WilsonFlip's range beta < log(19/17)/2. There a_1/2 = I_2(beta)/I_1(beta), about
beta/4. Count the MK compressions (mk_flow.mk_step) that bring a_1/2 below that value, against beta.
"""
import math
import numpy as np
from mk_flow import coeffs, mk_step, th

b1 = math.log(19 / 17) / 2
a_base = coeffs(b1 * (np.cos(th) - 1.0))[1]
print(f"base: beta < {b1:.5f}, a_1/2 there = {a_base:.6f}")
for beta in [2.0, 3.0, 4.0, 6.0, 8.0, 10.0, 12.0]:
    a = coeffs(beta * (np.cos(th) - 1.0))
    k = 0
    while a[1] >= a_base and k < 300:
        a = mk_step(a); k += 1
    print(f"beta={beta:5.1f}  compressions to the base: {k:3d}   (4 beta = {4 * beta:.0f})")
