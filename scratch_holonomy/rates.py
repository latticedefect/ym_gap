"""Within-class contraction rates of the holonomy, per half-step, at SU(2) (2026-11-23; Tom: "Yes, the holonomy").

Three candidates:
* the Doeblin floor of ClassHolonomy / IcosianTower: l = 1 - e^{-2 beta} / linkZ, with
  linkZ = int e^{-beta (1 - cos th)} dHaar (dHaar = (2/pi) sin^2 th dth);
* the letter of RepLetter: on spin j the kinetic step acts by
  a_j = (1/(2j+1)) int w chi_j dHaar / linkZ = I_{2j+1}(beta)/I_1(beta), with chi_j = sin((2j+1)th)/sin th;
* the icosian half-steps of IcosianOperators: zero on spins 1/2 .. 11/2, and at spin 6 the normalised Hecke
  eigenvalue |t_pi / pi^6| over the degree N(pi) + 1 (1.56, 0.72, 4.42 from its ramanujan_* statements).
Integrals by the trapezoid rule on [0, min(pi, 60/sqrt beta)], 2*10^6 points, in log scale.
"""
import numpy as np


def rates(beta, js=(0.5, 1.0, 1.5, 6.0)):
    top = min(np.pi, 60 / np.sqrt(beta))
    th = np.linspace(0, top, 2_000_001)
    w = np.exp(beta * (np.cos(th) - 1))                  # e^{-beta (1 - cos th)}, at most 1
    haar = (2 / np.pi) * np.sin(th) ** 2
    linkZ = np.trapezoid(w * haar, th)
    out = {"log10(1-floor)": (-2 * beta - np.log(linkZ)) / np.log(10)}
    for j in js:
        d = 2 * j + 1
        chi = np.where(th > 0, np.sin(d * th) / np.where(th > 0, np.sin(th), 1), d)
        out[j] = np.trapezoid(w * chi * haar, th) / d / linkZ
    return out


if __name__ == "__main__":
    print(f"{'beta':>9} {'log10(1-floor)':>15} {'1-a(1/2)':>11} {'1-a(1)':>11} {'1-a(3/2)':>11} {'a(6)':>11} "
          f"{'steps to 1/e at spin 1/2':>25}")
    for beta in [1.0, 2.3, 4.0, 10.0, 100.0, 1e4, 6.5e5]:
        r = rates(beta)
        steps = -1 / np.log(r[0.5])
        print(f"{beta:>9.4g} {r['log10(1-floor)']:>15.6g} {1 - r[0.5]:>11.4e} {1 - r[1.0]:>11.4e} {1 - r[1.5]:>11.4e} "
              f"{r[6.0]:>11.4e} {steps:>25.5g}")
    print("\nheat-kernel check at 6.5e5: 1 - a(1/2) ~ 2 j(j+1)/beta = 1.5/beta =", 1.5 / 6.5e5)
    print("\nicosian half-steps (IcosianOperators): spins 1/2 .. 11/2 -> 0 exactly; at spin 6, |t_pi/pi^6| / (N pi + 1):")
    for name, t, N in [("pi = 2 (inert, N 4)", 1.56, 4), ("pi = phi sqrt5 (N 5)", 0.72, 5), ("pi = 3 + phi (N 11)", 4.42, 11)]:
        print(f"   {name:22s} {t / (N + 1):.3f}   Ramanujan 2 sqrt N/(N+1) = {2 * N ** 0.5 / (N + 1):.3f}")
