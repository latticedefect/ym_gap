"""The log-slope of the tilt, the quantity HeatSlope.TiltLogSlope asks (2026-11-23). Laboratory, not a proof.

Lambda(theta) = (d/d theta log r_c) / sin(theta),  r_c = w_c^4 / w_{c/4},  from the image sum (constants drop out).
Leading order (one image): log r = 3 log(theta / sin theta), Lambda_0 = 3 (sin - theta cos)/(theta sin^2) >= 1 (HeatSlope.curvature_slope).
Reported: min over a grid dense near 0 and near pi, and the image correction Lambda - Lambda_0 at the min.
"""
import mpmath as mp
mp.mp.dps = 80
K = 8

def g(e, th):
    return mp.fsum((th + 2*mp.pi*k) * mp.e**(-((th + 2*mp.pi*k)**2)/e) for k in range(-K, K+1))

def gp(e, th):
    return mp.fsum((1 - 2*(th + 2*mp.pi*k)**2/e) * mp.e**(-((th + 2*mp.pi*k)**2)/e) for k in range(-K, K+1))

def Lam(c, th):
    dl = 4*gp(c, th)/g(c, th) - 3*mp.cos(th)/mp.sin(th) - gp(c/4, th)/g(c/4, th)
    return dl/mp.sin(th)

def Lam0(th):
    return 3*(mp.sin(th) - th*mp.cos(th))/(th*mp.sin(th)**2)

print(f"{'c':>6} {'min Lambda':>14} {'at theta':>11} {'Lambda_0 there':>15} {'max |Lambda-Lambda_0| on (0, pi/2]':>36}")
for cv in ["0.005", "0.01", "0.02", "0.05", "0.1", "0.2", "0.4"]:
    c = mp.mpf(cv)
    grid = [mp.mpf(10)**(-e) for e in range(6, 0, -1)] + [mp.pi*j/400 for j in range(1, 400)] \
         + [mp.pi - c*s*mp.mpf(10)**(-e) for e in range(0, 12) for s in (1, 3)]
    grid = sorted(set(t for t in grid if 0 < t < mp.pi))
    vals = [(Lam(c, t), t) for t in grid]
    mn, t = min(vals)
    dev = max(abs(Lam(c, s) - Lam0(s)) for s in grid if s <= mp.pi/2)
    print(f"{cv:>6} {mp.nstr(mn, 12):>14} {mp.nstr(t, 4):>11} {mp.nstr(Lam0(t), 12):>15} {mp.nstr(dev, 4):>36}")
