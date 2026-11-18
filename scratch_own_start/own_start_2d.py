"""The start inequality of `FamilyOwnStart` (YMGap/BoxDoor.lean) in two dimensions, exactly, for SU(2).

FamilyOwnStart asks, in four dimensions, for a start cube of side n0 with

    D(n0) = log Z(n0) - log Z(2 n0) / 16  <=  c * exp(-Delta * n0 * a)

at the family's coupling, uniformly as the spacing a -> 0 (n0 * a the physical size). In four dimensions this is not
computable exactly (scratch_small_torus/RESULTS.md, "Not done"). In two dimensions the Wilson theory on an n x n
torus is solved by the character expansion (Migdal): with P = n^2 plaquettes,

    Z(n) = c_0(beta)^P * sum_j a_j(beta)^P,   a_j = I_{2j+1}(beta) / I_1(beta),

for the action (beta/2) tr U_p, so that the two-dimensional analogue (16 -> 4 copies)

    D(n) = log S(n^2) - log S(4 n^2) / 4,   S(P) = sum_{nu >= 1} (I_nu(beta) / I_1(beta))^P

has no extensive part. A continuum family: g^2 = 1, spacing a = L / n, beta = 4 / a^2 = 4 n^2 / L^2, physical side L
fixed while n doubles. Its limit is the heat kernel on the torus of area L^2, sum_j exp(-j(j+1) L^2 / 2).

Run from ym_gap/ after `. ../research_tools/env.sh`:  python3 scratch_own_start/own_start_2d.py
Writes scratch_own_start/own_start_2d.json and prints the tables.
"""
import json
import os

import numpy as np
from mpmath import mp, mpf, besseli, log, exp

mp.dps = 80
HERE = os.path.dirname(os.path.abspath(__file__))


def S(beta, P):
    beta = mpf(beta)
    i1 = besseli(1, beta)
    tot, nu = mpf(0), 1
    while True:
        t = (besseli(nu, beta) / i1) ** P
        tot += t
        if nu > 3 and t < mpf(10) ** (-70) * tot:
            return tot
        nu += 1


def defect(beta, n):
    P = n * n
    return log(S(beta, P)) - log(S(beta, 4 * P)) / 4


def defect_cont(L):
    def heat(A):
        return sum(exp(-mpf(j2) * (j2 + 2) / 4 * A / 2) for j2 in range(0, 400))  # j2 = 2j, j(j+1) = j2(j2+2)/4
    A = mpf(L) ** 2
    return log(heat(A)) - log(heat(4 * A)) / 4


# ---- check: one plaquette on the torus (n = 1: two links, U_p = U V U^-1 V^-1), against a Monte Carlo integral
def haar(rng, m):
    q = rng.normal(size=(m, 4))
    q /= np.linalg.norm(q, axis=1, keepdims=True)
    a, b, c, d = q.T
    return np.stack([np.stack([a + 1j * b, c + 1j * d], -1), np.stack([-c + 1j * d, a - 1j * b], -1)], -2)


def check_one_plaquette(beta, m=2_000_000, seed=1):
    rng = np.random.default_rng(seed)
    U, V = haar(rng, m), haar(rng, m)
    W = U @ V @ np.conj(np.swapaxes(U, -1, -2)) @ np.conj(np.swapaxes(V, -1, -2))
    w = np.exp(beta / 2 * np.real(np.trace(W, axis1=-2, axis2=-1)))
    mc, err = w.mean(), w.std() / np.sqrt(m)
    b = mpf(beta)
    c0 = 2 / b * besseli(1, b)  # coefficient of the trivial character
    exact = c0 * S(beta, 1)
    return float(mc), float(err), float(exact)


out = {"check": {}, "fixed_beta": {}, "family": {}, "continuum": {}}
print("check, one plaquette on the torus: Monte Carlo against c_0 * S(1)")
for beta in (1.0, 2.0):
    mc, err, ex = check_one_plaquette(beta)
    out["check"][str(beta)] = dict(mc=mc, err=err, exact=ex)
    print(f"  beta = {beta}: MC {mc:.5f} +- {err:.5f}, exact {ex:.5f}")

print("\nD(n) at fixed beta (the lattice side n doubling)")
for beta in (0.5, 1.0, 2.0, 4.0, 8.0):
    row = {}
    for n in (1, 2, 3, 4, 6, 8):
        row[n] = float(defect(beta, n))
    out["fixed_beta"][str(beta)] = row
    print(f"  beta = {beta}: " + ", ".join(f"n={n}: {v:.3e}" for n, v in row.items()))

print("\nthe continuum family: g^2 = 1, a = L/n, beta = 4 n^2 / L^2")
for L in (1, 2, 3, 4, 6, 8):
    row = {}
    for n in (2, 4, 8, 16, 32):
        beta = 4 * n * n / L ** 2
        row[n] = float(defect(beta, n))
    dc = float(defect_cont(L))
    out["family"][str(L)] = row
    out["continuum"][str(L)] = dc
    print(f"  L = {L}: " + ", ".join(f"n={n}: {v:.4e}" for n, v in row.items()) + f";  continuum {dc:.4e}")

print("\nthe continuum defect against the size: -log D / L and -log D / L^2")
for L in (1, 2, 3, 4, 6, 8):
    dc = out["continuum"][str(L)]
    print(f"  L = {L}: D = {dc:.4e}, -log D / L = {-np.log(dc) / L:.4f}, -log D / L^2 = {-np.log(dc) / L ** 2:.4f}")

json.dump(out, open(os.path.join(HERE, "own_start_2d.json"), "w"), indent=1)
