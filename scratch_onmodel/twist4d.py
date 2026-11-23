"""The four-dimensional twist family against its cost, on three backgrounds (2026-11-23).

Tom, 2026-11-23: "Yes, test it" (the 4D counterpart of the O(n) annulus family, NOTES.md here).

Model, not a proof. On the 4D torus of side L = 4N:
* the family: link functions F_p(x, k) = c_p eps_k exp(i P.x) along one su(2) axis a, for all modes 1 <= |p|_inf <= N,
  P = 2 pi p / L, one common polarization eps = (e1 + i e2)/sqrt 2. The unconjugated cross wedges F_p ^ F_q vanish
  identically (eps ^ eps = 0); the conjugated diagonal ones add to a constant twist of every (1,2) plaquette:
  lambda = (1/2) sum_p w_p, w_p = |c_p|^2 (the wedge at the base corner, CommutatorForm.lean).
* the twist directions, as in FourthWard.lean: on the plaquette (x; k, l) the four corner pieces F1 = F(x,k),
  F2 = F(x+e_k, l), -F3 = -F(x+e_l, k), -F4 = -F(x,l), each carried to the base point by the background:
  u_p(x) = sum_c s_c Ad(hol_c(x)) a * eta_c(p) * c_p exp(i P.x), with hol = 1, U1, U1 U2 U3^-1, U_plaq.
* the cost: ||T||_HS^2 = ||G||_F^2, G_pq = <u_p, u_q> (the Gram matrix; computed through the FFT of the corner
  correlations P(x)_{cc'} = Ad(hol_c) a . Ad(hol_c') a).
* the figure of merit: Gamma = lambda^2 * V / ||G||_F^2, the factor by which the family bound
  R(h~) <= K ||T||^2 / lambda^2 beats the trivial bound R(h~) <= beta ||h~||^2 = beta V (constants K, beta aside).

Prediction (NOTES.md): Gamma grows like log N on the trivial and smooth backgrounds, and saturates near log(1/g) on a
background rough at the lattice scale with link fluctuation g.
"""
import itertools
import sys
import time

import numpy as np

RNG = np.random.default_rng(20261123)
ORIENT = [(k, l) for k in range(4) for l in range(k + 1, 4)]
EPS = np.array([1, 1j, 0, 0]) / np.sqrt(2)
AXIS = np.array([1.0, 0.0, 0.0])          # the generator a, as a vector of su(2) ~ R^3


# ---------------------------------------------------------------- SU(2) as unit quaternions (w, x, y, z)
def qmul(p, q):
    w1, x1, y1, z1 = np.moveaxis(p, -1, 0)
    w2, x2, y2, z2 = np.moveaxis(q, -1, 0)
    return np.stack([w1 * w2 - x1 * x2 - y1 * y2 - z1 * z2,
                     w1 * x2 + x1 * w2 + y1 * z2 - z1 * y2,
                     w1 * y2 - x1 * z2 + y1 * w2 + z1 * x2,
                     w1 * z2 + x1 * y2 - y1 * x2 + z1 * w2], axis=-1)


def qinv(q):
    return q * np.array([1, -1, -1, -1])


def qexp(v):
    """exp of the su(2) element v . (i sigma / 2), as a unit quaternion: rotation by |v| about v."""
    th = np.linalg.norm(v, axis=-1, keepdims=True)
    s = np.where(th > 0, np.sin(th / 2) / np.where(th > 0, th, 1), 0.5)
    return np.concatenate([np.cos(th / 2), s * v], axis=-1)


def adj(q, v):
    """Ad(q) v: rotate the 3-vector v by the unit quaternion q."""
    qv = np.concatenate([np.zeros(v.shape[:-1] + (1,)), v], axis=-1)
    return qmul(qmul(q, qv), qinv(q))[..., 1:]


# ---------------------------------------------------------------- backgrounds: U[k] has shape (L, L, L, L, 4)
def background(kind, L, g=0.0, alpha=2 * np.pi):
    shape = (L,) * 4
    if kind == "trivial":
        return [np.broadcast_to(np.array([1.0, 0, 0, 0]), shape + (4,)).copy() for _ in range(4)]
    if kind == "rough":                      # independent links, fluctuation g per link (a stand-in for noise)
        return [qexp(g * RNG.standard_normal(shape + (3,))) for _ in range(4)]
    if kind == "smooth":                     # three low modes per direction, amplitude alpha / L per link
        X = np.stack(np.meshgrid(*[np.arange(L)] * 4, indexing="ij"), axis=-1)
        U = []
        for _ in range(4):
            A = np.zeros(shape + (3,))
            for _ in range(3):
                q = RNG.integers(-2, 3, size=4)
                n = RNG.standard_normal(3)
                n /= np.linalg.norm(n)
                A += (alpha / L) * np.cos(2 * np.pi * (X @ q) / L + RNG.uniform(0, 2 * np.pi))[..., None] * n
            U.append(qexp(A))
        return U
    raise ValueError(kind)


def shift(a, k):
    """a(x + e_k)."""
    return np.roll(a, -1, axis=k)


def corner_vectors(U, k, l):
    """The four corner generators of the plaquette (x; k, l), carried to the base point: shape (L^4, 4, 3)."""
    U1, U2, U3, U4 = U[k], shift(U[l], k), shift(U[k], l), U[l]
    h2 = U1
    h3 = qmul(qmul(U1, U2), qinv(U3))
    h4 = qmul(h3, qinv(U4))
    a = np.broadcast_to(AXIS, U1.shape[:-1] + (3,))
    v = np.stack([a, adj(h2, a), adj(h3, a), adj(h4, a)], axis=-2)
    return v.reshape(-1, 4, 3)


# ---------------------------------------------------------------- modes and their corner amplitudes eta
def modes(N):
    rng = range(-N, N + 1)
    p = np.array([q for q in itertools.product(rng, repeat=4) if max(abs(c) for c in q) >= 1])
    return p


def eta(p, L, k, l):
    """eta_c(p) for c = 1..4, signs included: [eps_k, e^{iP_k} eps_l, -e^{iP_l} eps_k, -eps_l]."""
    P = 2 * np.pi * p / L
    return np.stack([np.full(len(p), EPS[k]),
                     np.exp(1j * P[:, k]) * EPS[l],
                     -np.exp(1j * P[:, l]) * EPS[k],
                     -np.full(len(p), EPS[l])], axis=-1)


def gamma(N, U, w_power=4.0, full=True, block=16):
    L = 4 * N
    V = L ** 4
    p = modes(N)
    r = np.abs(p).max(axis=1).astype(float)
    w = r ** (-w_power)
    lam = 0.5 * w.sum()
    used = [(k, l) for (k, l) in ORIENT if EPS[k] != 0 or EPS[l] != 0]
    Phat, et = [], []
    diag = np.zeros(len(p))
    for (k, l) in used:
        v = corner_vectors(U, k, l)                       # (V, 4, 3)
        Pm = np.einsum("xci,xdi->xcd", v, v)              # (V, 4, 4)
        e = eta(p, L, k, l)                               # (M, 4)
        Pbar = Pm.sum(axis=0)                             # sum_x P(x)
        diag += np.real(np.einsum("mc,cd,md->m", e.conj(), Pbar, e))
        if full:
            Ph = np.fft.fftn(Pm.reshape((L,) * 4 + (4, 4)), axes=(0, 1, 2, 3)).reshape(V, 4, 4)
            Phat.append(Ph)
            et.append(e)
    Gdiag = w * diag                                      # G_pp = w_p * sum_x |u|^2 per unit weight
    D = float(np.sum(Gdiag ** 2))
    out = {"N": N, "L": L, "modes": len(p), "lambda": lam, "Gamma_diag": lam ** 2 * V / D,
           # the best weights for the diagonal cost, w_p = 1/d_p^2 (Cauchy-Schwarz): Gamma = (V/4) sum_p 1/d_p^2
           "Gamma_opt": V / 4 * float(np.sum(1.0 / diag ** 2))}
    if full:
        sqw = np.sqrt(w)
        F = 0.0
        for i0 in range(0, len(p), block):
            I = slice(i0, min(i0 + block, len(p)))
            d = (p[I][:, None, :] - p[None, :, :]) % L       # (B, M, 4)
            flat = np.ravel_multi_index(np.moveaxis(d, -1, 0), (L,) * 4)
            Gb = np.zeros(flat.shape, dtype=complex)
            for Ph, e in zip(Phat, et):
                for c in range(4):
                    for dd in range(4):
                        Gb += (e[I, c].conj()[:, None] * e[None, :, dd]) * Ph[:, c, dd][flat]
            Gb *= sqw[I][:, None] * sqw[None, :]
            F += float(np.sum(np.abs(Gb) ** 2))
        out["Gamma_full"] = lam ** 2 * V / F
        out["offdiag_share"] = 1 - D / F
    return out


def harmonic(N):
    return sum(1.0 / k for k in range(1, N + 1))


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    rows = []
    t0 = time.time()
    # full Gram computation at small N, diagonal only beyond
    cases = [("trivial", 0.0), ("smooth", 0.0), ("rough", 0.05), ("rough", 0.2), ("rough", 0.8)]
    for kind, g in cases:
        for N in range(2, 9):
            full = N <= 4
            U = background(kind, 4 * N, g=g)
            o = gamma(N, U, full=full)
            o.update(kind=kind, g=g)
            rows.append(o)
            msg = (f"{kind:8s} g={g:4.2f} N={N} L={o['L']:3d} modes={o['modes']:6d} "
                   f"Gamma_diag={o['Gamma_diag']:.4e} Gamma_diag/H_N={o['Gamma_diag'] / harmonic(N):.4e}")
            if full:
                msg += f" Gamma_full={o['Gamma_full']:.4e} offdiag_share={o['offdiag_share']:.3f}"
            print(msg, f"[{time.time() - t0:.0f}s]", flush=True)
