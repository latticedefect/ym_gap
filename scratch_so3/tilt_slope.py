"""The slope of the tilt in h = 1 - cos(theta) (2026-11-23). Laboratory, not a proof.

r_c = w_c^4 / w_{c/4}, normalised to mean 1 under the heat measure rho_c = w_{c/4} dmu / Z. The quantitative
Chebyshev inequality with h = 1 - cos needs  r(x) - r(y) >= a (h(x) - h(y))  for x >= y, i.e. dr/dh >= a on (0, pi).
Then <cos>_{w_c^4} <= e^{-3c/16} - a Var_rho(cos), Var_rho(cos) = (1 + 3 e^{-c/2})/4 - e^{-3c/8} (characters), and
R(c) - c >= -(16/3) log(1 - a Var e^{3c/16}) >= (16/3) a Var e^{3c/16}. This computes a(c) = inf dr/dh and the bound.
"""
import mpmath as mp
mp.mp.dps = 50

def S(c, th):
    return sum((th + 2 * mp.pi * k) * mp.e ** (-((th + 2 * mp.pi * k) ** 2) / c) for k in range(-6, 7))

def w(c, th):
    return S(c, th) / mp.sin(th)

def haar(th):
    return 2 / mp.pi * mp.sin(th) ** 2

def stats(c, N=600):
    ths = [mp.pi * (i + mp.mpf(1) / 2) / N for i in range(N)]
    dth = mp.pi / N
    wq = [w(c / 4, t) for t in ths]
    w4 = [w(c, t) ** 4 for t in ths]
    Zq = sum(wq[i] * haar(ths[i]) for i in range(N)) * dth
    Z4 = sum(w4[i] * haar(ths[i]) for i in range(N)) * dth
    r = [w4[i] / wq[i] * Zq / Z4 for i in range(N)]          # mean 1 under rho
    h = [1 - mp.cos(t) for t in ths]
    slopes = [(r[i + 1] - r[i]) / (h[i + 1] - h[i]) for i in range(N - 1)]
    rho = [wq[i] * haar(ths[i]) * dth / Zq for i in range(N)]
    Ec = sum(rho[i] * mp.cos(ths[i]) for i in range(N))
    Ec2 = sum(rho[i] * mp.cos(ths[i]) ** 2 for i in range(N))
    E4 = sum(rho[i] * r[i] * mp.cos(ths[i]) for i in range(N))
    return min(slopes), Ec, Ec2 - Ec ** 2, E4

print(f"{'c':>6} {'a = min dr/dh':>14} {'<cos>_rho':>11} {'e^-3c/16':>11} {'Var_rho':>12} {'exact Var':>12} {'R-c':>10} {'bound':>10} {'c^2/8':>9}")
for cv in ["0.02", "0.05", "0.1", "0.2", "0.4", "0.8", "1.5", "3"]:
    c = mp.mpf(cv)
    a, Ec, V, E4 = stats(c)
    Vex = (1 + 3 * mp.e ** (-c / 2)) / 4 - mp.e ** (-3 * c / 8)
    R = -mp.mpf(16) / 3 * mp.log(E4)
    bound = mp.mpf(16) / 3 * a * Vex * mp.e ** (3 * c / 16)
    print(f"{cv:>6} {mp.nstr(a, 6):>14} {mp.nstr(Ec, 7):>11} {mp.nstr(mp.e**(-3*c/16), 7):>11} {mp.nstr(V, 6):>12} {mp.nstr(Vex, 6):>12} "
          f"{mp.nstr(R - c, 6):>10} {mp.nstr(bound, 6):>10} {mp.nstr(c*c/8, 6):>9}")
