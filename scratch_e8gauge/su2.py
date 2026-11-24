"""SU(2) on the triangles of a root-lattice torus (2026-11-23): heat bath, the plaquette against the free letter, and
the centre twist.

Links are unit quaternions; a triangle (x, x + a, x + a + b) with edges L1: x → x+a, L2: x+a → x+a+b,
L3: x → x+a+b has holonomy U_p = U1 U2 U3⁻¹, weight exp(β w_p · ½ Re tr U_p), w_p = 1 − 2λ ω(p) (ω the centre twist,
−1 on the flux triangles at λ = 1). The staple of a link at position 0, 1, 2 of its triangle is U2 U3⁻¹, U3⁻¹ U1,
(U1 U2)⁻¹. Kennedy–Pendleton heat bath for the whole of one direction at once (they share no triangle).
"""
import math
import sys
import numpy as np
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from gauge import Torus


def qmul(a, b):
    a0, av = a[..., :1], a[..., 1:]
    b0, bv = b[..., :1], b[..., 1:]
    return np.concatenate([a0 * b0 - (av * bv).sum(-1, keepdims=True), a0 * bv + b0 * av + np.cross(av, bv)], -1)


def qinv(a):
    return a * np.array([1, -1, -1, -1])


def haar(n, rng):
    q = rng.normal(size=(n, 4))
    return q / np.linalg.norm(q, axis=1, keepdims=True)


def kp(alpha, rng):
    """w0 with density ∝ sqrt(1 − w0²) e^{α w0} (Kennedy–Pendleton), vectorised."""
    n = len(alpha)
    w0 = np.empty(n)
    todo = np.arange(n)
    small = alpha < 1e-6
    w0[small] = 2 * rng.random(small.sum()) - 1   # α ≈ 0: the Haar marginal is sqrt(1−w²); rejection below
    todo = np.nonzero(~small)[0]
    while len(todo):
        a = alpha[todo]
        r1, r2, r3, r4 = rng.random((4, len(todo)))
        lam2 = -(np.log(r1) + np.cos(2 * np.pi * r2) ** 2 * np.log(r3)) / (2 * a)
        ok = (r4 ** 2 <= 1 - lam2) & (lam2 <= 2)
        w0[todo[ok]] = 1 - 2 * lam2[ok]
        todo = todo[~ok]
    return w0


def sweep(T, U, beta, w, rng):
    N, nd = T.N, T.nd
    for k in range(nd):
        sels, others = T.upd[k]
        cols = T.updcol[k]
        A = U[others[:, :, 0]]
        B = U[others[:, :, 1]]
        S0 = qmul(A, qinv(B))
        S1 = qmul(qinv(A), B)
        S2 = qinv(qmul(A, B))
        S = np.where((cols == 0)[..., None], S0, np.where((cols == 1)[..., None], S1, S2))
        Ssum = (w[sels][..., None] * S).sum(axis=1)              # Σ_p w_p S_p
        kk = np.linalg.norm(Ssum, axis=1)
        V = Ssum / np.maximum(kk, 1e-300)[:, None]
        # weight exp(β ½ Re tr(U Σ w S)) = exp(β k (U V)_0); W = U V has density ∝ e^{β k w0} dHaar
        w0 = kp(beta * kk, rng)
        nv = rng.normal(size=(N, 3)); nv /= np.linalg.norm(nv, axis=1, keepdims=True)
        W = np.concatenate([w0[:, None], np.sqrt(np.clip(1 - w0 ** 2, 0, None))[:, None] * nv], 1)
        U[np.arange(N) * nd + k] = qmul(W, qinv(V))


def plaq(T, U):
    Up = qmul(qmul(U[T.L[:, 0]], U[T.L[:, 1]]), qinv(U[T.L[:, 2]]))
    return Up[:, 0]                                             # ½ Re tr U_p


def letter(beta):
    """the free one-link letter I₂(β)/I₁(β) (series)."""
    def logI(n, x):
        terms = [(2 * j + n) * math.log(x / 2) - math.lgamma(j + 1) - math.lgamma(j + n + 1) for j in range(200)]
        m = max(terms); return m + math.log(sum(math.exp(t - m) for t in terms))
    return math.exp(logI(2, beta) - logI(1, beta))


def run(T, beta, lam, sweeps, therm, rng, U):
    w = 1.0 - 2.0 * lam * T.om.astype(float)
    tw = T.om.astype(bool)
    P, TW = [], []
    for s in range(therm + sweeps):
        sweep(T, U, beta, w, rng)
        if s >= therm:
            p = plaq(T, U)
            P.append(p.mean()); TW.append(2 * beta * p[tw].sum())
    return np.array(P), np.array(TW), U


if __name__ == "__main__":
    kind, n, mode = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    T = Torus(kind, n).build()
    rng = np.random.default_rng(11)
    nl = T.N * T.nd
    print(f"SU(2) on {kind}/{n}{kind}: {T.N} sites, {nl} links, {T.ntri} triangles, {T.per} per link", flush=True)
    if mode == "scan":
        betas = [float(b) for b in sys.argv[4].split(",")]
        sweeps, therm = int(sys.argv[5]), int(sys.argv[6])
        print(f"{'beta':>6} {'cold <½trU>':>12} {'hot <½trU>':>12} {'free letter u':>14} {'cold/u':>8} {'hot/u':>8}", flush=True)
        for b in betas:
            Uc = np.tile([1.0, 0, 0, 0], (nl, 1))
            pc, _, _ = run(T, b, 0.0, sweeps, therm, rng, Uc)
            Uh = haar(nl, rng)
            ph, _, _ = run(T, b, 0.0, sweeps, therm, rng, Uh)
            u = letter(b)
            print(f"{b:>6.3f} {pc.mean():>12.4f} {ph.mean():>12.4f} {u:>14.4f} {pc.mean() / u:>8.3f} {ph.mean() / u:>8.3f}", flush=True)
    else:   # twist
        cases = [(float(b), s) for b, s in (c.split(":") for c in sys.argv[4].split(","))]
        sweeps, therm, nl_ = int(sys.argv[5]), int(sys.argv[6]), int(sys.argv[7])
        lams = np.linspace(0, 1, nl_)
        print(f"the centre twist on {int(T.om.sum())} triangles", flush=True)
        for b, start in cases:
            U = np.tile([1.0, 0, 0, 0], (nl, 1)) if start == "cold" else haar(nl, rng)
            Fs = []
            for direction, grid in (("up", lams), ("down", lams[::-1])):
                vals = []
                for lam in grid:
                    p, tw, U = run(T, b, lam, sweeps, therm, rng, U)
                    vals.append((lam, tw.mean(), p.mean()))
                vals.sort()
                F = np.trapezoid([v[1] for v in vals], [v[0] for v in vals]); Fs.append(F)
                print(f"  β = {b} ({start}), λ {direction}: F_tw = {F:12.2f};  <½trU> at λ = 0, 1: {vals[0][2]:.4f} {vals[-1][2]:.4f}", flush=True)
            print(f"  β = {b}: F_tw ≈ {np.mean(Fs):.2f}", flush=True)
