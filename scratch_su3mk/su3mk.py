"""The heat-kernel Migdal-Kadanoff model at SU(3), against their running coupling (2026-11-24).

Laboratory, not a proof. Companion of YMGap/SU3Group.lean (which proves casimir3 = 18, slope3 = 33/(4 pi^2) and
the refutation not_mixingLengthAt_matched3 from the two numbers below, taken as hypotheses).

1. Their Casimir at SU(3), from the structure constants brk of SU3Group.lean: -tr(ad_A01^2) = 12,
   ||A01||^2 = 2/3 in -(1/3) tr(XY), casimir = 18, slope = 11*18/(24 pi^2) = 33/(4 pi^2).
2. The matched start A3 = 6: price 1 - Re tr u/3 ~ |X|^2/3 (|X|^2 = -1/2 tr X^2), the heat kernel ~ e^{-|X|^2/c},
   so e^{-beta price} is the heat kernel at c = 3/beta = 6/b, b = 2 beta.
3. The gain kappa3: the MK map R(c) of the heat kernel w_c = sum d e^{-c C2} chi (C2 the physicists' Casimir):
   bond moving w_c -> w_c^4, decimation of four, projected on the family by the fundamental character:
   e^{-C_F R} = <Re chi_F/N>_{bm}^4. On the maximal torus w_c(e^H) = j(H) e^{-|H|^2/c} up to images
   e^{-pi^2/c} (j = prod_{alpha>0} (alpha/2)/sin(alpha/2), the exact small-time formula), Haar ~ prod sin^2(alpha/2).
   Prediction: R(c) = c + (N/16) c^2 + O(c^3), kappa_2 = 1/8, kappa_3 = 3/16.
"""
import numpy as np
from fractions import Fraction as Fr

# ---- 1. Casimir from the structure constants of SU3Group.brk -------------------------------------------------
def brk(c, d):
    return [2*c[2]*d[3] - 2*c[3]*d[2] + 2*c[4]*d[5] - 2*c[5]*d[4],
            2*c[4]*d[5] - 2*c[5]*d[4] + 2*c[6]*d[7] - 2*c[7]*d[6],
            -2*c[0]*d[3] + c[1]*d[3] + 2*c[3]*d[0] - c[3]*d[1] - c[4]*d[6] - c[5]*d[7] + c[6]*d[4] + c[7]*d[5],
            2*c[0]*d[2] - c[1]*d[2] - 2*c[2]*d[0] + c[2]*d[1] + c[4]*d[7] - c[5]*d[6] + c[6]*d[5] - c[7]*d[4],
            -c[0]*d[5] - c[1]*d[5] + c[2]*d[6] - c[3]*d[7] + c[5]*d[0] + c[5]*d[1] - c[6]*d[2] + c[7]*d[3],
            c[0]*d[4] + c[1]*d[4] + c[2]*d[7] + c[3]*d[6] - c[4]*d[0] - c[4]*d[1] - c[6]*d[3] - c[7]*d[2],
            c[0]*d[7] - 2*c[1]*d[7] - c[2]*d[4] - c[3]*d[5] + c[4]*d[2] + c[5]*d[3] - c[7]*d[0] + 2*c[7]*d[1],
            -c[0]*d[6] + 2*c[1]*d[6] - c[2]*d[5] + c[3]*d[4] - c[4]*d[3] + c[5]*d[2] + c[6]*d[0] - 2*c[6]*d[1]]
u = lambda k: [Fr(int(i == k)) for i in range(8)]
A = u(2)
tr_ad2 = sum(brk(A, brk(A, u(k)))[k] for k in range(8))
normA = Fr(2, 3)                      # -Re tr(A01^2)/3 = 2/3
cas = -tr_ad2 / normA
print("1. tr(ad_A01^2) =", tr_ad2, "  ||A01||^2 =", normA, "  casimir =", cas,
      "  slope = 11*%s/(24 pi^2) = %.6f" % (cas, 11 * float(cas) / (24 * np.pi**2)))
assert tr_ad2 == -12 and cas == 18

# ---- 3. the MK gain ------------------------------------------------------------------------------------------
def gain_su2(c, n=200001):
    th = np.linspace(1e-9, 0.6 * np.pi, n)        # e^{-4 th^2/c}: negligible beyond
    j = th / np.sin(th)
    haar = np.sin(th)**2
    g = np.exp(-4 * th**2 / c)
    bm = haar * j**4 * g                         # w_c^4
    hk = haar * j * g                            # w_{c/4}
    m_bm = np.trapezoid(np.cos(th) * bm, th) / np.trapezoid(bm, th)
    m_hk = np.trapezoid(np.cos(th) * hk, th) / np.trapezoid(hk, th)
    CF = 3 / 4
    R = -4 * np.log(m_bm) / CF
    return R, m_hk, np.exp(-CF * c / 4)

def gain_su3(c, n=1601):
    s = np.sqrt(c / 8)                           # sd of each orthonormal coordinate under e^{-4|H|^2/c}
    L = 12 * s
    x = np.linspace(-L, L, n)
    t1, t2 = np.meshgrid(x, x, indexing="ij")
    t3 = -t1 - t2
    H2 = 0.5 * (t1**2 + t2**2 + t3**2)           # |H|^2 = -1/2 tr (iH)^2
    al = [t1 - t2, t1 - t3, t2 - t3]
    def jf(a):
        h = a / 2
        out = np.ones_like(h)
        nz = np.abs(h) > 1e-12
        out[nz] = h[nz] / np.sin(h[nz])
        return out
    j = jf(al[0]) * jf(al[1]) * jf(al[2])
    haar = np.prod([np.sin(a / 2)**2 for a in al], axis=0)
    g = np.exp(-4 * H2 / c)
    chi = (np.cos(t1) + np.cos(t2) + np.cos(t3)) / 3
    bm = haar * j**4 * g
    hk = haar * j * g
    m_bm = (chi * bm).sum() / bm.sum()
    m_hk = (chi * hk).sum() / hk.sum()
    CF = 4 / 3
    R = -4 * np.log(m_bm) / CF
    return R, m_hk, np.exp(-CF * c / 4)

print("\n3. The heat-kernel MK gain (R(c) - c)/c^2; check: the heat measure at c/4 has <chi_F/N> = e^{-C_F c/4}")
for name, f, pred in [("SU(2)", gain_su2, 1 / 8), ("SU(3)", gain_su3, 3 / 16)]:
    print("  %s, predicted kappa = N/16 = %.6f" % (name, pred))
    for c in [0.4, 0.2, 0.1, 0.05, 0.02, 0.01]:
        R, mh, me = f(c)
        print("    c = %-5g  (R - c)/c^2 = %.6f   heat check %.3e" % (c, (R - c) / c**2, abs(mh - me) / me))

# ---- the ratio ------------------------------------------------------------------------------------------------
print("\n4. The exponent ratio 2 log2 slope_N/(A_N kappa_N):")
for N in [2, 3, 4, 5]:
    slope = 11 * 2 * N**2 / (24 * np.pi**2)
    A, k = 2 * N, N / 16
    print("  SU(%d): A = %d, kappa = %s, slope = %.4f, ratio = %.6f" % (N, A, Fr(N, 16), slope,
          2 * np.log(2) * slope / (A * k)))
print("  SO(3) x Z/2 (A = 7/2, kappa = 1/8, slope = 77/(24 pi^2)): ratio = %.6f" %
      (2 * np.log(2) * 77 / (24 * np.pi**2) / (3.5 / 8)))
print("  44 log 2/(3 pi^2) = %.6f" % (44 * np.log(2) / (3 * np.pi**2)))
