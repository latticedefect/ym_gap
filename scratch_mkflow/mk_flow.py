"""Compression toward Haar in four dimensions: the Migdal-Kadanoff flow for SU(2), their Wilson weight.

Laboratory for ym_gap (2026-11-23, Tom: "aren't we compressing blackhole we use th haar in the RH-lean can you try").
Not a proof. One MK step with scale 2 in d = 4: move bonds (each plaquette weight raised to the power 2^(d-2) = 4,
the step that the chessboard / reflection positivity bounds from one side), then decimate exactly in a plane (four
plaquettes glued into one: each normalized character coefficient a_j raised to the power 4, as in the 2D torus,
TorusTwoD). Haar is a_j = 0 for j > 0. Their weight exp(-beta (1 - tr U/2)) has a_j = I_{2j+1}(beta)/I_1(beta).

Usage: python3 mk_flow.py > mk_flow.out
"""
import numpy as np

NT = 4000                      # angles theta in (0, pi): U ~ diag(e^{i theta}, e^{-i theta}), tr U / 2 = cos theta
th = (np.arange(NT) + 0.5) * np.pi / NT
haar = (2 / np.pi) * np.sin(th) ** 2 * (np.pi / NT)      # Haar weights on the class angle
JMAX = 400                     # characters chi_j, j = 0, 1/2, 1, ...: n = 2j = 0..JMAX
n = np.arange(JMAX + 1)
chi = np.sin(np.outer(n + 1, th)) / np.sin(th)           # chi_n(theta) = sin((n+1) theta)/sin theta, dim n + 1


def coeffs(logw):
    """Normalized coefficients a_n = <w chi_n>/((n+1) <w>), from log w on the angles."""
    w = np.exp(logw - logw.max())
    z = np.sum(w * haar)
    return (chi @ (w * haar)) / ((n + 1) * z)


def logweight(a):
    """log w from coefficients: w = sum (n+1) a_n chi_n (it stays positive along the flow)."""
    w = ((n + 1) * a) @ chi
    if np.any(w <= 0):
        w = np.maximum(w, 1e-300)
    return np.log(w)


def mk_step(a):
    lw = logweight(a)
    a1 = coeffs(4 * lw)        # bond moving: w -> w^4
    return a1 ** 4             # decimation in a plane: a_n -> a_n^4 (a_0 = 1 stays 1)


if __name__ == "__main__":
    for beta in [1.0, 2.0, 2.3, 3.0, 4.0, 6.0, 8.0]:
        lw0 = beta * (np.cos(th) - 1.0)
        a = coeffs(lw0)
        row = [f"{a[1]:.4f}"]
        for step in range(1, 13):
            a = mk_step(a)
            row.append(f"{a[1]:.3g}")
            if a[1] < 1e-12:
                break
        print(f"beta={beta:4.1f}  a_1/2 along the flow: " + "  ".join(row))
