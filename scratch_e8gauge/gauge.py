"""Z2 gauge theory on a root-lattice torus with all its triangle plaquettes, untwisted and twisted (2026-11-23).

Tom, 2026-11-23: "are we doing all the plaquettes in e8 or just one blackhole? .. are we twisting?"; "Yes, run it".

The lattice L (D4 or E8, roots of norm 2) on the torus L/nL. Links: x -> x + r for the positive roots r. Plaquettes:
the triangles {x, x + a, x + a + b} with a, b positive and a·b = −1 (so a + b is a root): every triangle of the lattice
once, its vertices ordered by the positive roots (a branching structure: a directed cycle would be a sum of positive
roots equal to 0). Action S = −β Σ_p w_p σσσ, w_p = 1 − 2λ ω(p).

The twist ω = u ∪ v: u, v the Z2 winding cocycles of two coordinates of the torus (an edge's lift crossing a multiple
of n), cup product on the ordered triangles: ω(x, x+a, x+a+b) = u(x → x+a) v(x+a → x+a+b). It is closed (the
branching structure makes the cup product a cochain map) and represents the flux through the two cycles. λ = 0 is
untwisted, λ = 1 twisted; F_tw = −log Z_tw/Z = ∫₀¹ ⟨Σ_{ω(p)=1} 2β σσσ⟩_λ dλ.

Two links of the same direction never share a triangle (its three edges are three different roots), so all links of
one direction update together, exactly, by heat bath.
"""
import itertools
import sys
import time

import numpy as np


def roots(kind):
    R = []
    dim = {"D4": 4, "E8": 8}[kind]
    for i, j in itertools.combinations(range(dim), 2):
        for a, b in itertools.product((1, -1), repeat=2):
            v = [0.0] * dim; v[i], v[j] = a, b; R.append(v)
    if kind == "E8":
        for s in itertools.product((0.5, -0.5), repeat=8):
            if sum(x < 0 for x in s) % 2 == 0:
                R.append(list(s))
    return np.array(R)


def basis(kind):
    if kind == "D4":   # simple roots of D4
        return np.array([[1, -1, 0, 0], [0, 1, -1, 0], [0, 0, 1, -1], [0, 0, 1, 1]], float)
    # simple roots of E8 (Bourbaki)
    a1 = [0.5, -0.5, -0.5, -0.5, -0.5, -0.5, -0.5, 0.5]
    rows = [a1, [1, 1, 0, 0, 0, 0, 0, 0]] + [[(1 if k == i + 1 else -1 if k == i else 0) for k in range(8)] for i in range(6)]
    return np.array(rows, float)


class Torus:
    def __init__(self, kind, n):
        self.kind, self.n = kind, n
        R = roots(kind)
        B = basis(kind)
        C = np.linalg.solve(B.T, R.T).T           # integer coordinates of the roots in the basis
        assert np.allclose(C, np.round(C)); C = np.round(C).astype(int)
        # positive roots: first nonzero coordinate (in the simple-root basis, all of one sign) positive
        pos = [i for i in range(len(R)) if C[i][np.nonzero(C[i])[0][0]] > 0]
        self.P = C[pos]; self.Pv = R[pos]
        d = self.d = C.shape[1]
        self.nd = len(pos)
        self.N = n ** d
        self.idx = {tuple(c): k for k, c in enumerate(self.P)}
        G = self.Pv @ self.Pv.T
        # triangles per site: (a, b) positive with a·b = −1
        self.tri_ab = [(i, j, self.idx[tuple(self.P[i] + self.P[j])]) for i in range(self.nd) for j in range(self.nd)
                       if abs(G[i, j] + 1) < 1e-9]
        self.powers = n ** np.arange(d)
        coords = np.array(list(itertools.product(range(n), repeat=d)))[:, ::-1]   # site s has coords[s]
        self.coords = coords
        self.site = lambda c: (np.mod(c, n) * self.powers).sum(axis=-1)

    def build(self):
        n, N, nd = self.n, self.N, self.nd
        x = np.arange(N)
        X = self.coords
        T = len(self.tri_ab)
        L1 = np.empty((N, T), np.int32); L2 = np.empty((N, T), np.int32); L3 = np.empty((N, T), np.int32)
        om = np.empty((N, T), np.int8)
        for t, (i, j, k) in enumerate(self.tri_ab):
            a, b = self.P[i], self.P[j]
            xa = self.site(X + a)
            L1[:, t] = x * nd + i            # x -> x + a
            L2[:, t] = xa * nd + j           # x + a -> x + a + b
            L3[:, t] = x * nd + k            # x -> x + a + b
            u = ((X[:, 0] + a[0]) // n) % 2  # crossing of coordinate 0 on x -> x + a
            v = (((X + a)[:, 1] % n + b[1]) // n) % 2  # crossing of coordinate 1 on x + a -> x + a + b
            om[:, t] = (u * v).astype(np.int8)
        self.L = np.stack([L1.ravel(), L2.ravel(), L3.ravel()], 1)
        self.om = om.ravel()
        self.ntri = len(self.om)
        # for each direction, the triangles through each link of that direction, and the two other links
        Lflat = self.L
        tri_of = [[] for _ in range(nd)]
        for col in range(3):
            dirs = Lflat[:, col] % nd
            for k in range(nd):
                sel = np.nonzero(dirs == k)[0]
                tri_of[k].append((sel, Lflat[sel, col] // nd, col))
        self.upd = []
        for k in range(nd):
            sels = np.concatenate([s for s, _, _ in tri_of[k]])
            owner = np.concatenate([o for _, o, _ in tri_of[k]])
            cols = np.concatenate([np.full(len(s), c) for s, _, c in tri_of[k]])
            order = np.argsort(owner, kind="stable")
            sels, owner, cols = sels[order], owner[order], cols[order]
            per = len(sels) // N
            assert per * N == len(sels)
            others = np.stack([self.L[sels, (cols + 1) % 3], self.L[sels, (cols + 2) % 3]], 1)
            self.upd.append((sels.reshape(N, per).astype(np.int32), others.reshape(N, per, 2).astype(np.int32)))
            self.updcol = getattr(self, "updcol", []) + [cols.reshape(N, per).astype(np.int8)]
        self.per = per
        return self


def run(T, beta, lam, sweeps, therm, rng, sigma=None, record_twist=True):
    nl = T.N * T.nd
    if sigma is None:
        sigma = np.ones(nl, np.int8)
    w = beta * (1.0 - 2.0 * lam * T.om.astype(float))
    plaq, twist = [], []
    tw = T.om.astype(bool)
    for s in range(therm + sweeps):
        for k in range(T.nd):
            sels, others = T.upd[k]
            prod = sigma[others[:, :, 0]] * sigma[others[:, :, 1]]
            h = (w[sels] * prod).sum(axis=1)
            p = 1.0 / (1.0 + np.exp(-2.0 * h))
            new = np.where(rng.random(T.N) < p, 1, -1).astype(np.int8)
            sigma[np.arange(T.N) * T.nd + k] = new
        if s >= therm:
            U = sigma[T.L[:, 0]] * sigma[T.L[:, 1]] * sigma[T.L[:, 2]]
            plaq.append(U.mean())
            if record_twist:
                twist.append(2 * beta * U[tw].sum())
    return np.array(plaq), np.array(twist), sigma


if __name__ == "__main__":
    kind, n = sys.argv[1], int(sys.argv[2])
    t0 = time.time()
    T = Torus(kind, n).build()
    print(f"{kind} on L/{n}L: {T.N} sites, {T.nd} link directions, {T.N * T.nd} links, {T.ntri} triangles"
          f" ({len(T.tri_ab)} per site), {T.per} triangles on every link; twisted triangles {int(T.om.sum())}"
          f"; built in {time.time() - t0:.1f} s", flush=True)
