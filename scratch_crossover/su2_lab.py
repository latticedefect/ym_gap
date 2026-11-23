"""SU(2) Wilson lattice gauge theory on small tori: the mean plaquette energy across the crossover.

Laboratory for ym_gap (2026-11-22, Tom: "Attack the crossover"). Not a proof: the data says which contraction law a
finite-size criterion could rest on.

Conventions (the submission's): links in SU(2), Haar prior, weight exp(-beta * sum_p price(U_p)),
price(u) = 1 - Re tr(u)/2. So beta here is their beta, and the standard SU(2) beta = 4/g^2 (crossover near 2.2).

Quaternions: U = a0 + i (a . sigma), |a| = 1; tr U = 2 a0.
Lattice U[mu, x0, x1, x2, x3, 4]; axis 3 is time. Even sides only (checkerboard).
Update: checkerboard heatbath (Kennedy-Pendleton for a >= 2, Haar rejection below) plus overrelaxation.

Usage: python3 su2_lab.py L0 L1 L2 L3 beta n_therm n_meas n_or seed out.json
Writes the mean plaquette energy e = <1 - tr U_p / 2> at one beta and its binned standard error (20 bins).
"""

import json
import sys
import time

import numpy as np


def qmul(p, q):
    p0, p1, p2, p3 = p[..., 0], p[..., 1], p[..., 2], p[..., 3]
    q0, q1, q2, q3 = q[..., 0], q[..., 1], q[..., 2], q[..., 3]
    r0 = p0 * q0 - p1 * q1 - p2 * q2 - p3 * q3
    r1 = p0 * q1 + q0 * p1 - (p2 * q3 - p3 * q2)
    r2 = p0 * q2 + q0 * p2 - (p3 * q1 - p1 * q3)
    r3 = p0 * q3 + q0 * p3 - (p1 * q2 - p2 * q1)
    return np.stack([r0, r1, r2, r3], axis=-1)


CONJ = np.array([1.0, -1.0, -1.0, -1.0])


def qconj(p):
    return p * CONJ


def shift(a, mu, s):
    """Value at x + s * e_mu, stored at x (axes 0..3 of a are the site axes)."""
    return np.roll(a, -s, axis=mu)


def staple(U, mu):
    A = np.zeros(U.shape[1:])
    for nu in range(4):
        if nu == mu:
            continue
        Unu_xmu = shift(U[nu], mu, 1)              # U_nu(x + mu)
        Umu_xnu = shift(U[mu], nu, 1)              # U_mu(x + nu)
        up = qmul(qmul(Unu_xmu, qconj(Umu_xnu)), qconj(U[nu]))
        Unu_xmu_mnu = shift(shift(U[nu], mu, 1), nu, -1)   # U_nu(x + mu - nu)
        Umu_mnu = shift(U[mu], nu, -1)                     # U_mu(x - nu)
        Unu_mnu = shift(U[nu], nu, -1)                     # U_nu(x - nu)
        down = qmul(qmul(qconj(Unu_xmu_mnu), qconj(Umu_mnu)), Unu_mnu)
        A += up + down
    return A


def random_unit3(rng, n):
    v = rng.standard_normal((n, 3))
    return v / np.linalg.norm(v, axis=1, keepdims=True)


def sample_w(rng, a):
    """w in [-1, 1] with density proportional to sqrt(1 - w^2) exp(a w), for an array of a >= 0."""
    n = a.size
    w = np.empty(n)
    todo = np.arange(n)
    while todo.size:
        aa = a[todo]
        big = aa >= 2.0
        acc = np.zeros(todo.size, dtype=bool)
        cand = np.empty(todo.size)
        # Kennedy-Pendleton: t = lambda^2 ~ Gamma(3/2, rate 2a), accept with prob sqrt(1 - t)
        if big.any():
            ab = aa[big]
            t = rng.gamma(1.5, 1.0 / (2.0 * ab))
            r = rng.random(ab.size)
            ok = (t < 1.0) & (r * r <= 1.0 - t)
            cand[big] = 1.0 - 2.0 * t
            acc[big] = ok
        # Haar rejection: w = first coordinate of a uniform point of S^3, accept with prob exp(a (w - 1))
        sm = ~big
        if sm.any():
            asm = aa[sm]
            v = rng.standard_normal((asm.size, 4))
            ws = v[:, 0] / np.linalg.norm(v, axis=1)
            r = rng.random(asm.size)
            ok = r <= np.exp(asm * (ws - 1.0))
            cand[sm] = ws
            acc[sm] = ok
        w[todo[acc]] = cand[acc]
        todo = todo[~acc]
    return w


def parity_mask(shape):
    idx = np.indices(shape)
    return (idx.sum(axis=0) % 2)


def heatbath(U, beta, rng, masks):
    for mu in range(4):
        for par in (0, 1):
            m = masks[par]
            A = staple(U, mu)[m]
            k = np.linalg.norm(A, axis=1)
            k = np.maximum(k, 1e-300)
            V = A / k[:, None]
            w = sample_w(rng, beta * k)
            nvec = random_unit3(rng, w.size)
            X = np.concatenate([w[:, None], np.sqrt(np.maximum(0.0, 1.0 - w * w))[:, None] * nvec], axis=1)
            U[mu][m] = qmul(X, qconj(V))


def overrelax(U, masks):
    for mu in range(4):
        for par in (0, 1):
            m = masks[par]
            A = staple(U, mu)[m]
            k = np.linalg.norm(A, axis=1)
            k = np.maximum(k, 1e-300)
            V = A / k[:, None]
            Vc = qconj(V)
            U[mu][m] = qmul(qmul(Vc, qconj(U[mu][m])), Vc)


def reunit(U):
    U /= np.linalg.norm(U, axis=-1, keepdims=True)


def plaquette_energy(U):
    tot = 0.0
    cnt = 0
    for mu in range(4):
        for nu in range(mu + 1, 4):
            p = qmul(qmul(U[mu], shift(U[nu], mu, 1)), qmul(qconj(shift(U[mu], nu, 1)), qconj(U[nu])))
            tot += np.sum(1.0 - p[..., 0])
            cnt += p[..., 0].size
    return tot / cnt


def binned_error(x, nbins=20):
    x = np.asarray(x)
    nb = max(2, min(nbins, x.size // 5))
    b = x[: (x.size // nb) * nb].reshape(nb, -1).mean(axis=1)
    return float(b.std(ddof=1) / np.sqrt(nb))


def main():
    """One (torus, beta) point: python3 su2_lab.py L0 L1 L2 L3 beta n_therm n_meas n_or seed out.json"""
    L = tuple(int(v) for v in sys.argv[1:5])
    beta = float(sys.argv[5])
    n_therm, n_meas, n_or = int(sys.argv[6]), int(sys.argv[7]), int(sys.argv[8])
    seed, out = int(sys.argv[9]), sys.argv[10]
    assert all(v % 2 == 0 for v in L), "even sides only"
    rng = np.random.default_rng(seed)
    pm = parity_mask(L)
    masks = [pm == 0, pm == 1]
    v = rng.standard_normal((4,) + L + (4,))
    U = v / np.linalg.norm(v, axis=-1, keepdims=True)      # Haar (hot) start
    t0 = time.time()
    for s in range(n_therm):
        heatbath(U, beta, rng, masks)
        for _ in range(n_or):
            overrelax(U, masks)
        if s % 50 == 0:
            reunit(U)
    es = []
    for s in range(n_meas):
        heatbath(U, beta, rng, masks)
        for _ in range(n_or):
            overrelax(U, masks)
        if s % 50 == 0:
            reunit(U)
        es.append(plaquette_energy(U))
    res = {"L": L, "beta": beta, "n_therm": n_therm, "n_meas": n_meas, "n_or": n_or, "seed": seed,
           "e": float(np.mean(es)), "err": binned_error(es), "seconds": time.time() - t0}
    with open(out, "w") as f:
        json.dump(res, f)


if __name__ == "__main__":
    main()
