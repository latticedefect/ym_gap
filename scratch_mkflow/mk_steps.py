"""How many MK compressions until the plaquette is near Haar (a_1/2 < 0.1), against beta. Same step as mk_flow.py."""
import numpy as np
from mk_flow import coeffs, mk_step, th
for beta in [2.0, 3.0, 4.0, 5.0, 6.0, 8.0, 10.0, 12.0]:
    a = coeffs(beta * (np.cos(th) - 1.0))
    k = 0
    while a[1] >= 0.1 and k < 200:
        a = mk_step(a); k += 1
    print(f"beta={beta:5.1f}  steps to a_1/2 < 0.1: {k:3d}   2^steps = {2.0**k:.3g}")
