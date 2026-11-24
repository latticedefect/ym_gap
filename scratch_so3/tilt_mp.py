"""The tilt r_c = w_c^4 / w_{c/4} in high precision, from the closed form of the three-sphere's heat kernel (2026-11-23).

Jacobi's identity turns the character series into the image sum
  w_c(theta) = C(c) sum_k (theta + 2 pi k) e^{-(theta + 2 pi k)^2 / c} / sin theta,
(t = c/4 in K_t = sum (n+1) e^{-t n(n+2)} chi_n). Constants do not matter for the monotonicity of log r_c.
Check: d/dtheta log r_c >= 0 on a grid of (0, pi), c in [0.01, 20]; and the closed form against the series at c = 1.
"""
import mpmath as mp
mp.mp.dps = 60

def w_img(c, th):
    s = mp.mpf(0)
    for k in range(-6, 7):
        x = th + 2 * mp.pi * k
        s += x * mp.e ** (-(x * x) / c)
    return s / mp.sin(th)

def w_ser(c, th):
    s = mp.mpf(0)
    for n in range(0, 400):
        s += (n + 1) * mp.e ** (-(c / 4) * n * (n + 2)) * mp.sin((n + 1) * th) / mp.sin(th)
    return s

# the closed form against the series (ratio should be a constant in theta)
c = mp.mpf(1)
rs = [w_ser(c, mp.mpf(t)) / w_img(c, mp.mpf(t)) for t in (0.3, 1.1, 2.0, 2.9)]
print("series / image sum at c = 1:", [mp.nstr(x, 12) for x in rs])

N = 300
for cv in ["0.01", "0.03", "0.1", "0.3", "1", "2", "4", "8", "20"]:
    c = mp.mpf(cv)
    prev = None
    mind = mp.inf
    for i in range(1, N):
        th = mp.pi * i / N
        lr = 4 * mp.log(w_img(c, th)) - mp.log(w_img(c / 4, th))
        if prev is not None:
            mind = min(mind, lr - prev)
        prev = lr
    print(f"c = {cv:>5}: min step of log r_c on the grid = {mp.nstr(mind, 6)}  ({'increasing' if mind >= 0 else 'NOT increasing'})")
