"""The mixing length of the heat-kernel Migdal-Kadanoff model against their running coupling (2026-11-23).

Laboratory, not a proof. Three numbers, all at SO(3) x Z/2 (TwoComponent.gauge2):

1. Their slope. Colours orthonormal for -(1/7) tr(XY) on so(3) + 0_4 in U(7): the rotation generators A, B, C have
   tr(A^2) = -2, so |A|^2 = 2/7, and -tr(ad_A^2) = 2; casimir = 2/(2/7) = 7 (MixCount.casimir2 in Lean), and
   slope2 = 11*7/(24 pi^2).
2. The start. Their weight exp(-(4 beta/7) sin^2 theta) (SO3Lift.price_ad) matched to the heat family on the adjoint
   coefficient: a_2 = exp(-2 c0). At weak coupling c0 = 7/(4 beta); in the model's variable b = 2 beta, c0 = 7/(2b).
3. The count. Steps of the heat-kernel MK map R (scratch_so3/heat_gain.py, matched on n = 1) from c0 to c_s, against
   beta; the scale 2^k against asymptotic freedom's 1/a ~ e^{beta/slope2}. The ratio k log 2 slope2/beta tends to
   44 log 2/(3 pi^2) = 1.030: the model's correlation length grows 3% faster in the exponent than the lattice spacing
   shrinks along their families. MixCount.not_mixingLengthAt_matched in Lean.

Usage: python3 mix_count.py > mix_count.out
"""
import math
import sys
import numpy as np
sys.path.insert(0, __file__.rsplit("/", 2)[0] + "/scratch_mkflow")
from mk_flow import coeffs, logweight, n, th  # noqa: E402

slope2 = 11 * 7 / (24 * math.pi ** 2)
print("1. their slope at SO(3) x Z/2")
A = np.zeros((7, 7)); A[0, 1] = 1; A[1, 0] = -1
B = np.zeros((7, 7)); B[0, 2] = 1; B[2, 0] = -1
C = np.zeros((7, 7)); C[1, 2] = 1; C[2, 1] = -1
basis = [A, B, C]
gram = np.array([[-np.trace(X @ Y) / 7 for Y in basis] for X in basis])
def coords(M):
    return np.linalg.solve(gram, np.array([-np.trace(X @ M) / 7 for X in basis]))
def admat(X):
    return np.array([coords(X @ Y - Y @ X) for Y in basis]).T
cas = []
for X in basis:
    k = -np.trace(admat(X) @ admat(X))
    cas.append(k / (-np.trace(X @ X) / 7))
print(f"   |A|^2 = {gram[0,0]:.6f} (2/7 = {2/7:.6f}); -tr ad_A^2 = {-np.trace(admat(A) @ admat(A)):.6f}")
print(f"   casimir from A, B, C: {cas}  (7)")
print(f"   slope2 = 77/(24 pi^2) = {slope2:.6f};  1/slope2 = {1/slope2:.6f} (NOTES: e^(3.08 beta))")
cstar = 1 / (2 * math.log(2) * slope2)
print(f"   MixingExponent's threshold for mixScale c d q: 2 c log2 slope2 < 1, c < c* = {cstar:.6f}")
print(f"   in steps per unit of their beta (steps(2 beta) = 2 c beta): 2 c* = {2*cstar:.6f}")
print()

print("2. the matched start: a_2 of exp(-(4 beta/7) sin^2 theta) = exp(-2 c0)")
print(f"{'beta':>6} {'a_2':>10} {'c0':>10} {'beta*c0':>9} {'(7/4)':>7}")
def c0_of(beta):
    a = coeffs(-(4.0 * beta / 7.0) * np.sin(th) ** 2)
    return -math.log(a[2]) / 2, a[2]
for beta in [1, 2, 4, 8, 16, 32, 64]:
    c0, a2 = c0_of(beta)
    print(f"{beta:>6} {a2:>10.6f} {c0:>10.6f} {beta*c0:>9.5f} {7/4:>7.3f}")
print()

def heat_coeffs(c):
    return np.exp(-(c / 4.0) * n * (n + 2.0))
def R(c):
    b = coeffs(4 * logweight(heat_coeffs(c)))
    return 4 * (-math.log(b[1]) / 0.75)

print("3. the count from the matched start to c_s, against asymptotic freedom")
for cs in [0.4, 1.0]:
    print(f"   c_s = {cs}")
    print(f"{'beta':>6} {'c0':>9} {'steps k':>8} {'8/c0':>8} {'k log2 slope2/beta':>19}")
    rows = []
    for beta in [4, 8, 12, 16, 24, 32]:
        c0, _ = c0_of(beta)
        c, k = c0, 0
        while c < cs:
            c = R(c); k += 1
        rows.append((beta, k))
        print(f"{beta:>6} {c0:>9.5f} {k:>8} {8/c0:>8.2f} {k*math.log(2)*slope2/beta:>19.4f}")
    bb = np.array([r[0] for r in rows], float); kk = np.array([r[1] for r in rows], float)
    sl = np.polyfit(bb, kk, 1)[0]
    print(f"   fitted k = {sl:.4f} beta + O(1); exponent ratio {sl*math.log(2)*slope2:.4f}")
print(f"   leading order: k = 8/c0 = 32 beta/7 = {32/7:.4f} beta; ratio 44 log 2/(3 pi^2) = {44*math.log(2)/(3*math.pi**2):.6f}")
print()

print("4. the provable count (1 + kappa c_s)/(kappa c0), kappa = HeatSlope.kappa c_s 1 (lambda = 1)")
print(f"{'c_s':>6} {'kappa':>9} {'K=(1+k cs)/k':>13} {'ratio K/8 * 1.030':>18}")
for cs in [0.4, 0.1, 0.01, 0.001]:
    Zb = 1 + 3 * cs / 32 * (math.exp(2) - 1)
    kap = 1 / Zb / 8 * math.exp(-5 * cs / 16)
    K = (1 + kap * cs) / kap
    print(f"{cs:>6} {kap:>9.6f} {K:>13.5f} {K/8*44*math.log(2)/(3*math.pi**2):>18.5f}")
print()
print("5. the start that would put the model at the exponent: c0 * b >= 16 log2 slope2 (K = 8)")
print(f"   16 log 2 slope2 = {16*math.log(2)*slope2:.6f} against the matched 7/2: the start must be "
      f"{16*math.log(2)*slope2/3.5:.5f} times the matched heat parameter, at least")
print()

print("6. large beta (their families have beta > 3.25e5, TwoComponent): the start and the count")
# the gain (R(c) - c)/c^2 tabulated on [0.01, 1] and interpolated in log c; below 0.01 its value at 0.01
cg = np.exp(np.linspace(math.log(0.01), 0.0, 60))
gg = np.array([(R(c) - c) / c ** 2 for c in cg])
def Rint(c):
    g = np.interp(math.log(c), np.log(cg), gg) if c >= cg[0] else gg[0]
    return c + g * c * c
print(f"   gain/c^2 at c = 0.01: {gg[0]:.5f} (1/8 = 0.125)")
print(f"{'beta':>7} {'beta*c0':>9} {'steps to c_s=1':>15} {'k log2 slope2/beta':>19}")
for beta in [64, 128, 256, 512, 1024, 2048]:
    c0, _ = c0_of(beta)
    c, k = c0, 0
    while c < 1.0:
        c = Rint(c); k += 1
    print(f"{beta:>7} {beta*c0:>9.5f} {k:>15} {k*math.log(2)*slope2/beta:>19.5f}")
print("   beta*c0 - 7/4 falls like 5/beta; with beta*c0 = 7/4 exactly the ratio is 1.030 less O(log beta / beta)")
