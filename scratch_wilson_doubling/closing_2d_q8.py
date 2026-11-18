"""The filled-plane closing of KanazawaTheorem2.DeficitClosing, tested exactly in two dimensions.

Statement tested (2D analogue): |E[(1 - F0[V]) W_fill]| <= 1 - E[F0[V]],
with W_fill = (1/2) Re tr(Q P Q^-1 P^-1), Q, P the two winding loops through the origin,
V the vortex = one plaquette, F0 = (O_0 + O_1)/2, O_k = exp(-beta (E_k - E)), E_k the Wilson energy with
plaquette V multiplied by z^k, z = -1 (the centre of Q8).

Gauge group: Q8 = {±1, ±i, ±j, ±k} in its 2-dimensional representation (unit quaternions as SU(2) matrices).
Haar measure: uniform. Lattice: L x L torus. Exact enumeration of all 8^(2 L^2) configurations.
"""
import itertools
import sys

import numpy as np

# quaternions as (a, b, c, d) = a + b i + c j + d k
ELEMS = []
for s in (1, -1):
    for axis in range(4):
        v = [0, 0, 0, 0]
        v[axis] = s
        ELEMS.append(tuple(v))


def qmul(p, q):
    a1, b1, c1, d1 = p
    a2, b2, c2, d2 = q
    return (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2,
            a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2,
            a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2,
            a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2)


IDX = {e: n for n, e in enumerate(ELEMS)}
MUL = np.array([[IDX[qmul(p, q)] for q in ELEMS] for p in ELEMS], dtype=np.int64)
INV = np.array([IDX[(p[0], -p[1], -p[2], -p[3])] for p in ELEMS], dtype=np.int64)
RE = np.array([p[0] for p in ELEMS], dtype=np.float64)  # (1/2) Re tr = real part
NEG = IDX[(-1, 0, 0, 0)]


def run(L, beta):
    nlinks = 2 * L * L

    def link(x, y, d):
        return ((x % L) * L + (y % L)) * 2 + d

    # enumerate in chunks over the first few links to keep memory small
    total = {"Z": 0.0, "Z1": 0.0, "W": 0.0, "O1W": 0.0}
    n_outer = 2
    inner = nlinks - n_outer
    grids = np.array(list(itertools.product(range(8), repeat=inner)), dtype=np.int64) if inner <= 6 else None
    if grids is None:
        raise SystemExit("lattice too large for this script")
    for outer in itertools.product(range(8), repeat=n_outer):
        U = np.empty((grids.shape[0], nlinks), dtype=np.int64)
        U[:, :n_outer] = outer
        U[:, n_outer:] = grids
        E = np.zeros(grids.shape[0])
        E1 = np.zeros(grids.shape[0])
        for x in range(L):
            for y in range(L):
                a = U[:, link(x, y, 0)]
                b = U[:, link(x + 1, y, 1)]
                c = INV[U[:, link(x, y + 1, 0)]]
                d = INV[U[:, link(x, y, 1)]]
                p = MUL[MUL[MUL[a, b], c], d]
                term = 1.0 - RE[p]
                E += term
                if x == 0 and y == 0:
                    E1 += 1.0 - RE[MUL[NEG, p]]
                else:
                    E1 += term
        Q = U[:, link(0, 0, 0)]
        for x in range(1, L):
            Q = MUL[Q, U[:, link(x, 0, 0)]]
        P = U[:, link(0, 0, 1)]
        for y in range(1, L):
            P = MUL[P, U[:, link(0, y, 1)]]
        comm = MUL[MUL[MUL[Q, P], INV[Q]], INV[P]]
        W = RE[comm]
        w = np.exp(-beta * E)
        w1 = np.exp(-beta * E1)
        total["Z"] += w.sum()
        total["Z1"] += w1.sum()
        total["W"] += (w * W).sum()
        total["O1W"] += (w1 * W).sum()
    Z = total["Z"]
    EW = total["W"] / Z
    EO1W = total["O1W"] / Z
    EG = 0.5 * (1.0 - total["Z1"] / Z)
    EGW = 0.5 * (EW - EO1W)
    return EG, EGW


if __name__ == "__main__":
    L = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    for beta in (0.25, 0.5, 1.0, 2.0, 4.0):
        EG, EGW = run(L, beta)
        print(f"L={L} beta={beta}: E[G]=1-E[F0]={EG:.10f}  E[G W_fill]={EGW:.10f}  ratio={EGW / EG:.6f}"
              f"  closing {'holds' if abs(EGW) <= EG + 1e-12 else 'FAILS'}")
