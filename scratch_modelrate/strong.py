"""Their SO(3) + 1_4 time defect against the hierarchical model's, at strong coupling (2026-11-23). Laboratory, not a
proof.

HierarchicalDoor.ModelBound asks: their time defect D(beta, n) = 2 log Z(n^3 x n) - log Z(n^3 x 2n) is at most C_1
times the model's P(L) at level k, coarse side L = floor(n / 2^k). The model's level is a two-dimensional torus
(TorusTwoD): Z(A) = sum_j a_j^A over the A = L^2 plaquettes, so P(L) = 2 log Z(L^2) - log Z(2 L^2) ~ 2 a_1^{L^2}: the
area law of one sheet.

On Z^4 the strong-coupling (character) expansion writes log Z as a sum over closed surfaces; the surfaces that do not
wind around the time circle add the same free energy per site to both boxes and cancel in D (BondMoving.D_add_vol).
What winds:
  * tubes: the four time-like plaquettes around a spatial plaquette, stacked N times, 4N plaquettes, weight u_j^{4N}
    (a torus surface: Euler characteristic 0, no dimension factor); 3 n^3 positions;
  * sheets: a (t, x_i) plane, n N plaquettes, weight u_j^{nN}; 3 n^2 positions.
So D ~ 2 * 3 n^3 u_1^{4n} + 2 * 3 n^2 u_1^{n^2} at N = n (leading order in u; u_j their normalised character
coefficients, j = 1 the adjoint, the lowest for SO(3)). The model keeps one sheet and no tube.

Printed: log10 of the leading tubes, the leading sheets, the model's P at level k = 0, 1, 2 (one Migdal-Kadanoff step
of scratch_mkflow per level, coarse side n/2^k), the ratio C_1(n) = D/P that ModelBound would need, and the constant
D / q_k^{L-1} that the linear form (ModelRate) needs.

Usage: /opt/homebrew/bin/python3 strong.py > strong.out
"""
import math
import sys
import numpy as np
sys.path.insert(0, __file__.rsplit("/", 2)[0] + "/scratch_mkflow")
from mk_flow import coeffs, mk_step, th  # noqa: E402


def a_SO(beta):
    """Their weight exp(-beta price(ad U)) = exp(-(4 beta/7) sin^2 theta) (SO3Lift.price_ad), normalised coefficients."""
    return coeffs(-(4.0 * beta / 7.0) * np.sin(th) ** 2)


def log10_P2d(a, L):
    """The 2D torus defect P(L) = 2 log Z(L^2) - log Z(2L^2), Z(A) = 1 + sum_{j>=1} a_j^A (TorusTwoD.P), in log10."""
    ex = a[1:]
    ex = ex[ex > 0]
    A = L * L
    s1 = np.sum(ex ** A)
    s2 = np.sum(ex ** (2 * A))
    P = 2 * math.log1p(s1) - math.log1p(s2)
    if P > 1e-280:
        return math.log10(P)
    # P ~ 2 s1 - s1^2 - s2 ~ 2 a_max^A: use logs
    return math.log10(2.0) + A * math.log10(ex.max())


for beta in [0.5, 1.0, 2.0]:
    a0 = a_SO(beta)
    u1 = a0[2]                     # adjoint (n = 2j = 2); half-integer coefficients vanish
    print(f"beta = {beta}: adjoint coefficient u_1 = {u1:.4e}, a_1/2 = {a0[1]:.1e}")
    levels = [a0]
    for k in range(2):
        levels.append(mk_step(levels[-1]))
    print("   per level k, the excited bound q_k = a_1(k):", "  ".join(f"{lv[2]:.3e}" for lv in levels))
    print(f"{'n':>4} {'tubes':>9} {'sheets':>9} {'P(k=0)':>10} {'P(k=1)':>10} {'P(k=2)':>10} "
          f"{'log10 C1(k=0)':>14} {'log10 C1(k=1)':>14} {'rate const k=0':>15}")
    for n in [2, 4, 6, 8, 12, 16, 24, 32]:
        lt = math.log10(6 * n ** 3) + 4 * n * math.log10(u1)
        ls = math.log10(6 * n ** 2) + n * n * math.log10(u1)
        lD = max(lt, ls) + math.log10(1 + 10 ** (min(lt, ls) - max(lt, ls)))
        P = [log10_P2d(levels[k], max(n // 2 ** k, 1)) for k in range(3)]
        rate = lD - (n - 1) * math.log10(levels[0][2])
        print(f"{n:4d} {lt:9.1f} {ls:9.1f} {P[0]:10.1f} {P[1]:10.1f} {P[2]:10.1f} "
              f"{lD - P[0]:14.1f} {lD - P[1]:14.1f} {rate:15.2f}")
    print()
