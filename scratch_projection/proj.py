"""The 4D theory against the closed 2D form: Wilson loops of SU(2) on their hypercubic torus (2026-11-23).

Laboratory for ym_gap (Tom, 2026-11-23: "the 4D ym gaps project to 2D in reality why quarks are confined it
compresses think of those triangles rotating and compressing down then flipping which the high level are off but the
start is right"; "Yes, run it"). Not a proof.

In two dimensions the Wilson loop of area A is exactly u(beta)^A, u = I_2(beta)/I_1(beta) (TorusTwoD's model, Migdal):
no perimeter term, every Creutz ratio equal to -log u. This script measures the 4D loops W(R, T) in every plane, at
every position and both orientations, so that the analysis can read off the 2D coupling a 4D loop corresponds to.

Simulation: the crossover lab's code (scratch_crossover/su2_lab.py): their convention exp(-beta sum (1 - tr U_p/2)),
Haar prior, checkerboard heatbath (Kennedy-Pendleton) plus overrelaxation, hot start.

Usage: python3 proj.py L beta n_therm n_meas every n_or rmax seed out.json
"""
import json
import sys
import time

import numpy as np

sys.path.insert(0, __file__.rsplit("/", 2)[0] + "/scratch_crossover")
from su2_lab import heatbath, overrelax, reunit, qmul, qconj, shift, parity_mask, plaquette_energy  # noqa: E402


def lines(U, rmax):
    """lines[mu][r] = U_mu(x) U_mu(x + mu) ... U_mu(x + (r - 1) mu), r = 1..rmax."""
    out = []
    for mu in range(4):
        ls = [None, U[mu]]
        for r in range(2, rmax + 1):
            ls.append(qmul(ls[r - 1], shift(U[mu], mu, r - 1)))
        out.append(ls)
    return out


def loops(U, rmax):
    """W[R-1, T-1] = mean of tr/2 of the R x T loop over all planes, positions and both orientations."""
    ln = lines(U, rmax)
    W = np.zeros((rmax, rmax))
    cnt = np.zeros((rmax, rmax))
    for mu in range(4):
        for nu in range(4):
            if nu == mu:
                continue
            for R in range(1, rmax + 1):
                a = ln[mu][R]
                for T in range(1, rmax + 1):
                    b = shift(ln[nu][T], mu, R)          # the nu-line starting at x + R mu
                    c = shift(ln[mu][R], nu, T)          # the mu-line starting at x + T nu
                    d = ln[nu][T]
                    w = qmul(qmul(a, b), qmul(qconj(c), qconj(d)))[..., 0]
                    W[R - 1, T - 1] += w.mean()
                    cnt[R - 1, T - 1] += 1
    return W / cnt


def main():
    L = int(sys.argv[1])
    beta = float(sys.argv[2])
    n_therm, n_meas, every, n_or, rmax = (int(v) for v in sys.argv[3:8])
    seed, out = int(sys.argv[8]), sys.argv[9]
    shape = (L, L, L, L)
    rng = np.random.default_rng(seed)
    pm = parity_mask(shape)
    masks = [pm == 0, pm == 1]
    v = rng.standard_normal((4,) + shape + (4,))
    U = v / np.linalg.norm(v, axis=-1, keepdims=True)
    t0 = time.time()
    for s in range(n_therm):
        heatbath(U, beta, rng, masks)
        for _ in range(n_or):
            overrelax(U, masks)
        if s % 50 == 0:
            reunit(U)
    Ws, Es = [], []
    for s in range(n_meas * every):
        heatbath(U, beta, rng, masks)
        for _ in range(n_or):
            overrelax(U, masks)
        if s % 50 == 0:
            reunit(U)
        if s % every == every - 1:
            Ws.append(loops(U, rmax))
            Es.append(plaquette_energy(U))
    Ws = np.array(Ws)
    res = {"L": L, "beta": beta, "n_therm": n_therm, "n_meas": n_meas, "every": every, "n_or": n_or,
           "rmax": rmax, "seed": seed, "seconds": time.time() - t0,
           "W": Ws.tolist(), "e": Es}
    with open(out, "w") as f:
        json.dump(res, f)


if __name__ == "__main__":
    main()
