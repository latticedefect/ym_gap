"""The one-link step on SU(2) class functions, diagonalised (2026-11-23; Tom: "why isn't it being wired up and tested?").

Test of `HolonomyLetter`: is the best rate within a class the top letter `I_2(beta)/I_1(beta)` (what `PeterWeylBound`
gives, `letterBound_iff`), and how far is it from the Doeblin floor `1 - e^{-2 beta}/linkZ` the tower door used?

The step is `linkStep f (x) = int w(x^{-1} y) f(y) dHaar(y)` with `w(g) = e^{-beta (1 - Re tr g / 2)}`
(`LatticeLetter.linkWeight`, price `1 - Re tr / 2` for SU(2)), normalised by `linkZ = int w dHaar`. On a class
function, average over the conjugacy class of `y` (`n` uniform on the sphere, `Re tr(x^{-1} y)/2 = cos a cos b +
sin a sin b n_z`):

    K(a, b) = e^{beta (cos(a - b) - 1)} (1 - e^{-2 beta sin a sin b}) / (2 beta sin a sin b),

with the class-angle measure `(2/pi) sin^2 b db`. No Peter-Weyl is used: the operator is discretised on the class
angle (midpoints, `n` points) and diagonalised in the weighted inner product. The letters for comparison are computed
separately (`rates.py`).
"""
import importlib.util
import sys

import numpy as np

spec = importlib.util.spec_from_file_location("rates", __file__.replace("step_spectrum.py", "rates.py"))
rates = importlib.util.module_from_spec(spec)
spec.loader.exec_module(rates)


def spectrum(beta, n):
    th = (np.arange(n) + 0.5) * np.pi / n
    dth = np.pi / n
    mu = (2 / np.pi) * np.sin(th) ** 2 * dth                      # class-angle measure, sums to 1
    a, b = np.meshgrid(th, th, indexing="ij")
    z = beta * np.sin(a) * np.sin(b)
    fac = np.where(z > 1e-12, -np.expm1(-2 * z) / (2 * np.where(z > 1e-12, z, 1)), 1.0)
    K = np.exp(beta * (np.cos(a - b) - 1)) * fac
    linkZ = np.sum(np.exp(beta * (np.cos(th) - 1)) * mu)
    S = np.sqrt(mu)[:, None] * K * np.sqrt(mu)[None, :] / linkZ  # symmetric in the weighted inner product
    ev = np.sort(np.linalg.eigvalsh(S))[::-1]
    return ev, linkZ


if __name__ == "__main__":
    print(f"{'beta':>6} {'n':>5} {'lambda0':>10} {'lambda1':>12} {'letter 1/2':>12} {'lambda2':>12} {'letter 1':>12} "
          f"{'lambda3':>12} {'letter 3/2':>12} {'1-floor':>11}")
    for beta, n in [(1.0, 600), (2.3, 800), (4.0, 1000), (10.0, 1500), (30.0, 2500), (100.0, 4000)]:
        ev, linkZ = spectrum(beta, n)
        r = rates.rates(beta, js=(0.5, 1.0, 1.5))
        print(f"{beta:>6.4g} {n:>5d} {ev[0]:>10.6f} {ev[1]:>12.8f} {r[0.5]:>12.8f} {ev[2]:>12.8f} {r[1.0]:>12.8f} "
              f"{ev[3]:>12.8f} {r[1.5]:>12.8f} {10 ** r['log10(1-floor)']:>11.3e}", flush=True)
    print("\nlambda_k are the eigenvalues of the normalised step on class functions; letter j = I_{2j+1}/I_1 by quadrature.")
    print("The top is the constant (1), the next the spin-1/2 letter: the best within-class rate is the letter, not the floor.")
