"""Read the 4D Wilson loops against the closed 2D form (2026-11-23). Laboratory, not a proof.

In 2D, W(R, T) = u(b)^{RT}, u = I_2(b)/I_1(b): every Creutz ratio is -log u and there is no perimeter term. For each
4D coupling beta and each scale R this script finds the 2D coupling b = beta_eff(R) whose closed form reproduces the
4D Creutz ratio chi(R) = -log[W(R,R) W(R-1,R-1)/W(R,R-1)^2] (chi(1) = -log W(1,1)), and the perimeter term the 2D form
does not have. It sets this against the Migdal-Kadanoff flow (scratch_mkflow): after k steps the block plaquette of
side 2^k has coefficient a^(k), so its 2D-equivalent value per unit area is -log a^(k) / 4^k.

Usage: python3 analyze.py > analyze.out
"""
import glob
import json
import math
import sys

import numpy as np

sys.path.insert(0, __file__.rsplit("/", 2)[0] + "/scratch_mkflow")
from mk_flow import coeffs, mk_step, th  # noqa: E402


_T = (np.arange(20000) + 0.5) * np.pi / 20000


def ive(n, b):
    """I_n(b) e^{-b} = (1/pi) int_0^pi e^{b(cos t - 1)} cos(n t) dt (midpoint rule)."""
    return np.mean(np.exp(b * (np.cos(_T) - 1.0)) * np.cos(n * _T))


def u2d(b):
    return ive(2, b) / ive(1, b)


def brentq(f, lo, hi):
    """Bisection in log b (f increasing in b here)."""
    a, c = math.log(lo), math.log(hi)
    for _ in range(200):
        m = 0.5 * (a + c)
        if f(math.exp(m)) > 0:
            c = m
        else:
            a = m
    return math.exp(0.5 * (a + c))


def beta_eff(chi):
    """The 2D coupling whose letter u has -log u = chi."""
    if not np.isfinite(chi) or chi <= 0:
        return float("nan")
    target = math.exp(-chi)
    return brentq(lambda b: u2d(b) - target, 1e-9, 1e7)


def jack(series, f, nb=20):
    """Jackknife over nb bins of the function f of the mean."""
    x = np.asarray(series)
    n = (len(x) // nb) * nb
    bins = x[:n].reshape(nb, -1, *x.shape[1:]).mean(axis=1)
    full = f(bins.mean(axis=0))
    loo = np.array([f(np.delete(bins, i, axis=0).mean(axis=0)) for i in range(nb)])
    err = np.sqrt((nb - 1) * np.nanmean((loo - loo.mean(axis=0)) ** 2, axis=0))
    return full, err


def creutz(W):
    R = W.shape[0]
    c = np.full(R, np.nan)
    c[0] = -np.log(W[0, 0])
    for r in range(2, R + 1):
        num = W[r - 1, r - 1] * W[r - 2, r - 2]
        den = W[r - 1, r - 2] ** 2
        c[r - 1] = -np.log(num / den) if num > 0 and den > 0 else np.nan
    return c


def perim(W):
    """Fit -log W(R,T) = s RT + p (R+T) + c on R, T in 3..rmax (where W > 0)."""
    rows, rhs = [], []
    for R in range(3, W.shape[0] + 1):
        for T in range(3, W.shape[0] + 1):
            if W[R - 1, T - 1] > 0:
                rows.append([R * T, R + T, 1.0])
                rhs.append(-math.log(W[R - 1, T - 1]))
    sol, *_ = np.linalg.lstsq(np.array(rows), np.array(rhs), rcond=None)
    return sol


def mk_per_area(beta, kmax=2):
    a = coeffs(beta * (np.cos(th) - 1.0))
    out = [-math.log(a[1])]
    for k in range(1, kmax + 1):
        a = mk_step(a)
        out.append(-math.log(a[1]) / 4 ** k)
    return out


def main():
    runs = []
    for f in sorted(glob.glob(__file__.rsplit("/", 1)[0] + "/runs/*.json")):
        d = json.load(open(f))
        runs.append(d)
    runs.sort(key=lambda d: (d["beta"], d["L"]))
    print("SU(2) on their hypercubic torus, Wilson loops in every plane, against the closed 2D form u(b)^{RT}")
    print("chi(R): Creutz ratio (chi(1) = -log plaquette); b(R): the 2D coupling with -log u(b) = chi(R)")
    print()
    summary = []
    for d in runs:
        Wt = np.array(d["W"])
        Wm, We = jack(Wt, lambda m: m)
        chi, chie = jack(Wt, creutz)
        ok = [r for r in range(d["rmax"]) if np.isfinite(chi[r]) and chie[r] < 0.25 * abs(chi[r])]
        beta = d["beta"]
        print(f"beta = {beta}, L = {d['L']}, {d['n_meas']} measurements, plaquette {Wm[0, 0]:.4f}, "
              f"free letter u(beta) = {u2d(beta):.4f}")
        for r in ok:
            be = beta_eff(chi[r])
            lo, hi = beta_eff(chi[r] + chie[r]), beta_eff(max(chi[r] - chie[r], 1e-12))
            print(f"   R = {r + 1}:  W(R,R) = {Wm[r, r]:.3e} +- {We[r, r]:.1e}   chi = {chi[r]:.4f} +- {chie[r]:.4f}"
                  f"   b(R) = {be:8.2f}  [{lo:.2f}, {hi:.2f}]   b(R)/beta = {be / beta:.2f}")
        s, p, c = perim(Wm)
        mk = mk_per_area(beta)
        print(f"   fit on R,T >= 3: -log W = {s:.4f} RT + {p:.4f} (R+T) + {c:.3f}  (2D: perimeter 0)")
        print(f"   Migdal-Kadanoff per unit area at side 1, 2, 4: {mk[0]:.4f}, {mk[1]:.4f}, {mk[2]:.4f};"
              f"  measured chi at R = 1, 2, 4: " + ", ".join(f"{chi[r]:.4f}" for r in (0, 1, 3) if r < d["rmax"]))
        last = ok[-1]
        summary.append((beta, d["L"], last + 1, chi[last], chie[last], beta_eff(chi[last]), s, p))
        print()
    print("Summary: the largest reliable scale")
    print(f"{'beta':>5} {'L':>3} {'R':>2} {'chi(R)':>9} {'+-':>7} {'b(R)':>9} {'log b(R)':>9} {'area s':>8} {'perim p':>8}")
    for beta, L, R, x, xe, be, s, p in summary:
        print(f"{beta:>5} {L:>3} {R:>2} {x:>9.4f} {xe:>7.4f} {be:>9.2f} {math.log(be):>9.3f} {s:>8.4f} {p:>8.4f}")
    pts = [(b, math.log(be)) for b, L, R, x, xe, be, s, p in summary if L == 12 or b > 2.5]
    xs, ys = np.array(pts).T
    slope = np.polyfit(xs[xs >= 2.2], ys[xs >= 2.2], 1)[0]
    print(f"\nslope of log b(R_max) in beta for beta >= 2.2: {slope:.2f}"
          f"  (asymptotic freedom for sigma a^2, b ~ 3/(2 sigma a^2): 6 pi^2/11 = {6 * math.pi ** 2 / 11:.2f})")


if __name__ == "__main__":
    main()
