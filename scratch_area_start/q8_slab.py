"""q8_slab.py: the start slab of FamilyAreaStart for Q8 (2026-11-19).

The slab x0 = (i:1, a:1, m:2, j:2) (torus4 axes (i, a, m, j)): at c0 = 1 the (i, a) plaquettes are commutators, not
frozen for a nonabelian group.  Cut along j (period 2): Z = tr(T^2), Z_twisted = tr(T1^2), with T, T1 the kernels of
torus4.orbit_kernels on the slice (i, a, m) = (1, 1, 2) (T1: the sheet twist on the slice plane (0, 1), in every
slice).  The cube 2^4 is out of reach for Q8 (slice 2 x 2 x 2: 8^24 = 4.7e21 states), so theta is not computed;
thetaJ = Phi(x0) e^{beta Np} Z(x0)/8^{links} >= theta (Jensen) is.  Convention: counting measure, price 1 - Re tr/2.
"""
import math, sys, time
import numpy as np

sys.path.insert(0, __file__.rsplit('/', 1)[0])
import torus4 as t4

def slabZ(gname, beta, L):
    T, T1, U, nO, asym = t4.orbit_kernels(gname, (1, 1, 2), beta, batch=256)
    TL = np.linalg.matrix_power(T, L); T1L = np.linalg.matrix_power(T1, L)
    return float(np.trace(TL)), float(np.trace(T1L)), nO, asym

def main():
    t0 = time.time()
    print("# q8_slab.py: Q8 on the start slab (1, 1, 2, 2) of FamilyAreaStart")
    print("## normalisation: tr(T^L), tr(T1^L) on the slice (1, 1, 2) against torus4.brute")
    worst = 0.0
    for beta in (0.25, 1.0):
        Z, Zt, nO, asym = slabZ("Z2", beta, 2)
        b, bt = t4.brute("Z2", (1, 1, 2, 2), beta, False, []), t4.brute("Z2", (1, 1, 2, 2), beta, True, [])
        worst = max(worst, abs(Z - b) / b, abs(Zt - bt) / bt)
    print(f"Z2, L = 2 (the slab itself): worst relative difference {worst:.1e}")
    worst = 0.0
    for beta in (0.25, 1.0):
        Z, Zt, nO, asym = slabZ("Q8", beta, 1)
        b, bt = t4.brute("Q8", (1, 1, 2, 1), beta, False, []), t4.brute("Q8", (1, 1, 2, 1), beta, True, [])
        worst = max(worst, abs(Z - b) / b, abs(Zt - bt) / bt)
    print(f"Q8, L = 1 (the torus (1, 1, 2, 1), 8^8 configurations): worst relative difference {worst:.1e}; "
          f"{nO} orbits, kernel asymmetry {asym:.1e}")
    print(f"(normalisation {time.time() - t0:.0f} s)")
    print()
    print("Phi = (1 - Ztw/Z)/2 on the slab; thetaJ = Phi e^{24 beta} Z / 8^16 (a sufficient start: thetaJ < 1).")
    print(f"{'beta':>6} {'Phi(x0)':>12} {'e^24b Z/8^16':>14} {'thetaJ':>12} {'Phi^(1/4)':>10}")
    rows = []
    for beta in (0.1, 0.25, 0.44, 0.5, 1.0, 2.0, 3.0, 4.0, 6.0, 8.0):
        Z, Zt, nO, asym = slabZ("Q8", beta, 2)
        Phi = (1 - Zt / Z) / 2
        J = math.exp(24 * beta) * Z / 8 ** 16
        rows.append((beta, Phi, J, Phi * J))
        print(f"{beta:6.2f} {Phi:12.5g} {J:14.5g} {Phi * J:12.5g} {Phi ** 0.25:10.4g}   [{time.time() - t0:5.0f} s]",
              flush=True)
    np.save(__file__.rsplit('/', 1)[0] + "/q8_slab_rows.npy", np.array(rows))
    print(f"(total {time.time() - t0:.0f} s)")

if __name__ == "__main__":
    main()
