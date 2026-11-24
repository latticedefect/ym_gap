"""Why the heat-kernel MK step gains: the tilt of bond moving (2026-11-23). Laboratory, not a proof.

w_c(theta) = sum_n (n+1) e^{-c n(n+2)/4} chi_n(theta) is TorusTwoD.heat's class function; Haar on the class angle is
(2/pi) sin^2 theta. Bond moving gives the density w_c^4 dmu; the heat weight at parameter c/4 gives w_{c/4} dmu, with
<cos theta> = a_1 = e^{-3c/16}. Write w_c^4 = r_c * w_{c/4}. If r_c is increasing on (0, pi), Chebyshev's correlation
inequality gives <cos theta>_{w_c^4} <= <cos theta>_{w_{c/4}} = e^{-3c/16}, i.e. R(c) >= c. Small c: w_c ~ (theta/sin
theta) e^{-theta^2/c}, so r_c ~ (theta/sin theta)^3, and the covariance of cos theta with it is -(3/128) c^2, i.e.
R(c) = c + c^2/8 + ...
Checks: (1) r_c increasing on a grid for c in [0.01, 20]; (2) the gain against -(16/3) log(1 + Cov/E) and against c^2/8.
"""
import math
import numpy as np

NT = 20000
th = (np.arange(NT) + 0.5) * np.pi / NT
mu = (2 / np.pi) * np.sin(th) ** 2 * (np.pi / NT)
nn = np.arange(0, 1200)

def w(c):
    a = np.exp(-(c / 4) * nn * (nn + 2.0))
    keep = a > 1e-300
    chi = np.sin(np.outer(nn[keep] + 1, th)) / np.sin(th)
    return ((nn[keep] + 1) * a[keep]) @ chi

def mean_cos(dens):
    return np.sum(dens * np.cos(th) * mu) / np.sum(dens * mu)

print(f"{'c':>7} {'r_c increasing':>15} {'min dlog r':>11} {'<cos>_w^4':>11} {'e^(-3c/16)':>11} {'R(c)-c':>10} {'c^2/8':>9}")
for c in [0.01, 0.03, 0.1, 0.3, 1.0, 2.0, 4.0, 8.0, 20.0]:
    wc, wq = w(c), w(c / 4)
    ok = (wc > 0).all() and (wq > 0).all()
    r = wc ** 4 / wq
    lr = np.log(r)
    d = np.diff(lr)
    inc = bool((d >= -1e-12 * np.abs(lr[:-1]).max()).all())
    m4 = mean_cos(wc ** 4)
    R = -(16 / 3) * math.log(m4)
    print(f"{c:>7.2f} {str(inc and ok):>15} {d.min():>11.2e} {m4:>11.6f} {math.exp(-3*c/16):>11.6f} {R - c:>10.6f} {c*c/8:>9.6f}")
