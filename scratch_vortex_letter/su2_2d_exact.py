"""The vortex deficit on the 2D torus, SU(2) Wilson action exp((beta/2) tr U_p), exactly (character expansion).

On a closed surface of genus 1 with A plaquettes, Z = sum_j a_j^A with a_j = I_{2j+1}(beta)/I_1(beta) (the
normalised character coefficient of spin j); with the 't Hooft twist z = -1 on one plaquette, chi_j(-1)/d_j = (-1)^{2j},
so Z_twisted = sum_j (-1)^{2j} a_j^A. The electric sectors: Z_0 = sum_{j integer} a_j^A, Z_1 = sum_{j half-integer}
a_j^A, and the vortex deficit is Phi = Z_1 / Z.

Test: Phi against the one-letter-per-plaquette area letter ell^A (ell = a_{1/2} = I_2/I_1, the sharp letter of
LatticeLetter for SU(2)) and against areaLetter ell A = (ell^4)^A.
"""
import mpmath as mp

mp.mp.dps = 50
JMAX = 60  # spins j = 0, 1/2, ..., JMAX/2


def coeffs(beta):
    I1 = mp.besseli(1, beta)
    return [mp.besseli(k + 1, beta) / I1 for k in range(JMAX + 1)]  # k = 2j


def phi(beta, A):
    a = coeffs(beta)
    Z = mp.fsum(a[k] ** A for k in range(JMAX + 1))
    Z1 = mp.fsum(a[k] ** A for k in range(1, JMAX + 1, 2))
    return Z1 / Z, a[1]


print("beta   A    Phi            ell^A          Phi/ell^A    (ell^4)^A      Phi/(ell^4)^A")
for beta in [0.5, 1, 2, 4, 8, 16]:
    for A in [1, 4, 9, 16, 36, 64, 100]:
        p, ell = phi(mp.mpf(beta), A)
        print(f"{beta:5} {A:4}  {mp.nstr(p, 8):>13}  {mp.nstr(ell**A, 8):>13}  {mp.nstr(p / ell**A, 6):>10}"
              f"  {mp.nstr(ell**(4*A), 8):>13}  {mp.nstr(p / ell**(4*A), 6):>12}")
