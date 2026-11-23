"""Where the time holonomy sits: the Polyakov-loop angle across the SU(2) crossover.

Laboratory for ym_gap (2026-11-22, Tom: "the .5 is the imaginary time", "sure"). Not a proof. The question: on the
confined side, is the holonomy round the imaginary-time circle at a half-turn (theta = pi/2, tr P = 0, the equator
of S^3 where Haar measure sin^2 theta piles up), and is the jump of the time defect the holonomy leaving it?

Same action and update as scratch_crossover/su2_lab.py (imported from there): their beta, axis 3 is time.
At each spatial site x the Polyakov loop P(x) = prod_t U_3(x, t) is a point of S^3, cos theta = tr P(x)/2.
Per configuration: Pbar = mean_x cos theta(x), its sign s, and the folded angle theta' = arccos(s cos theta(x))
(the local angle measured from the side the whole torus leans to).

Haar reference (each P(x) independent and Haar): density (2/pi) sin^2 theta, <cos^2 theta> = 1/4,
<|Pbar|> ~ sqrt(2/pi) / (2 sqrt V), the folded density symmetric about pi/2 up to O(1/sqrt V).

Usage: python3 halfturn_lab.py L0 L1 L2 L3 beta n_therm n_meas n_or seed out.json
"""

import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "scratch_crossover"))
from su2_lab import binned_error, heatbath, overrelax, parity_mask, plaquette_energy, qmul, reunit  # noqa: E402

NB = 18


def polyakov_cos(U):
    U3 = U[3]
    P = U3[:, :, :, 0, :]
    for t in range(1, U3.shape[3]):
        P = qmul(P, U3[:, :, :, t, :])
    return P[..., 0]


def main():
    L = tuple(int(v) for v in sys.argv[1:5])
    beta = float(sys.argv[5])
    n_therm, n_meas, n_or = int(sys.argv[6]), int(sys.argv[7]), int(sys.argv[8])
    seed, out = int(sys.argv[9]), sys.argv[10]
    rng = np.random.default_rng(seed)
    pm = parity_mask(L)
    masks = [pm == 0, pm == 1]
    v = rng.standard_normal((4,) + L + (4,))
    U = v / np.linalg.norm(v, axis=-1, keepdims=True)
    t0 = time.time()
    for s in range(n_therm):
        heatbath(U, beta, rng, masks)
        for _ in range(n_or):
            overrelax(U, masks)
        if s % 50 == 0:
            reunit(U)
    edges = np.linspace(0.0, np.pi, NB + 1)
    hfold = np.zeros(NB)
    hglob = np.zeros(20)
    cos2, absp, es, theta_fold = [], [], [], []
    for s in range(n_meas):
        heatbath(U, beta, rng, masks)
        for _ in range(n_or):
            overrelax(U, masks)
        if s % 50 == 0:
            reunit(U)
        c = np.clip(polyakov_cos(U), -1.0, 1.0)
        pbar = float(c.mean())
        sg = 1.0 if pbar >= 0 else -1.0
        th = np.arccos(sg * c)
        hfold += np.histogram(th, bins=edges)[0]
        hglob += np.histogram([pbar], bins=20, range=(-1.0, 1.0))[0]
        cos2.append(float((c * c).mean()))
        absp.append(abs(pbar))
        theta_fold.append(float(th.mean()))
        es.append(plaquette_energy(U))
    width = edges[1] - edges[0]
    res = {"L": L, "beta": beta, "n_therm": n_therm, "n_meas": n_meas, "n_or": n_or, "seed": seed,
           "V": int(np.prod(L[:3])),
           "cos2": float(np.mean(cos2)), "cos2_err": binned_error(cos2),
           "absP": float(np.mean(absp)), "absP_err": binned_error(absp),
           "theta_fold": float(np.mean(theta_fold)), "theta_fold_err": binned_error(theta_fold),
           "e": float(np.mean(es)), "e_err": binned_error(es),
           "hist_fold": (hfold / (hfold.sum() * width)).tolist(), "hist_edges": edges.tolist(),
           "hist_global": (hglob / hglob.sum()).tolist(),
           "seconds": time.time() - t0}
    with open(out, "w") as f:
        json.dump(res, f)


if __name__ == "__main__":
    main()
