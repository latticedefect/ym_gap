"""The tilt's slope everywhere on (0, pi), the edge theta -> pi resolved (2026-11-23). Laboratory, not a proof.

tilt_mp.py and tilt_slope.py used uniform grids of 300-600 points; at small c the region pi - theta ~ c, where the
k = 0 and k = -1 images cancel, was not resolved. Here df/dh is computed pointwise from the image sum,
  w_c = C g_c / sin(theta),  g_e(theta) = sum_k x_k e^{-x_k^2/e},  x_k = theta + 2 pi k,
  d log r / d theta = 4 g_c'/g_c - 3 cot(theta) - g_{c/4}'/g_{c/4},   df/dh = f * (d log r/d theta) / sin(theta),
with f = r / <r>_rho normalised by quadrature, on a grid dense near 0 (scale sqrt c) and near pi (scale c).
"""
import mpmath as mp
mp.mp.dps = 80
K = 8

def g(e, th):
    return mp.fsum((th + 2*mp.pi*k) * mp.e**(-((th + 2*mp.pi*k)**2)/e) for k in range(-K, K+1))

def gp(e, th):
    return mp.fsum((1 - 2*(th + 2*mp.pi*k)**2/e) * mp.e**(-((th + 2*mp.pi*k)**2)/e) for k in range(-K, K+1))

def haar(th):
    return 2/mp.pi * mp.sin(th)**2

def run(c):
    c = mp.mpf(c)
    w = lambda th: g(c, th)/mp.sin(th)
    wq = lambda th: g(c/4, th)/mp.sin(th)
    pts = [0, mp.sqrt(c)/4, mp.sqrt(c), 4*mp.sqrt(c), mp.pi/2, mp.pi - 4*c, mp.pi - c, mp.pi]
    pts = sorted(set(p for p in pts if 0 <= p <= mp.pi))
    Zq = mp.quad(lambda t: wq(t)*haar(t), pts)
    Z4 = mp.quad(lambda t: w(t)**4*haar(t), pts)
    def f(th):
        return (w(th)**4/Z4)/(wq(th)/Zq)
    def slope(th):
        dl = 4*gp(c, th)/g(c, th) - 3*mp.cos(th)/mp.sin(th) - gp(c/4, th)/g(c/4, th)
        return f(th)*dl/mp.sin(th)
    grid = []
    for j in range(1, 200):
        grid.append(mp.sqrt(c)*mp.mpf(j)/40)            # near 0
    for j in range(1, 200):
        grid.append(mp.pi*mp.mpf(j)/200)                # bulk
    for e in range(-12, 1):
        for s in (1, 2, 5):
            grid.append(mp.pi - c*s*mp.mpf(10)**e)      # near pi, down to 1e-12 c
    grid = sorted(set(t for t in grid if 0 < t < mp.pi))
    sl = [(slope(t), t) for t in grid]
    mn = min(sl)
    edge = [(mp.pi - t, slope(t)) for t in (mp.pi - c*mp.mpf(10)**-9, mp.pi - c/10, mp.pi - c, mp.pi - 3*c)]
    return mn, edge, f(mp.pi - c*mp.mpf(10)**-9)

print(f"{'c':>6} {'min df/dh':>12} {'at theta':>10} {'pi-theta at min':>16} {'f near pi':>14}  df/dh at pi - (1e-9 c, c/10, c, 3c)")
for c in ["0.005", "0.01", "0.02", "0.05", "0.1", "0.2", "0.4", "0.8", "1.5", "3", "6"]:
    (mn, t), edge, fpi = run(c)
    print(f"{c:>6} {mp.nstr(mn, 8):>12} {mp.nstr(t, 6):>10} {mp.nstr(mp.pi - t, 4):>16} {mp.nstr(fpi, 6):>14}  "
          + ", ".join(mp.nstr(s, 5) for _, s in edge))
