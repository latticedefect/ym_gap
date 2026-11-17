"""Exact transfer step of Z2 lattice gauge theory on a small spatial torus, in the submission's form T = D K D.

Plain Python (no Sage preparsing: `^` is XOR here). Driven by z2_torus.sage, which supplies the GF(2) data.

Conventions (as in ym_gap / the submission's YM.Slice):
  * a slice is a cubic (or rectangular) torus; a field puts g = +-1 on every link; Haar measure is uniform;
  * price(g) = 1 - g, so a plaquette costs 0 or 2; the potential V = sum over plaquettes of price;
  * D = exp(-beta_s V / 2) = exp(-beta_s * (number of frustrated plaquettes));
  * K = the kinetic step with the temporal gauge field integrated, divided by linkZ^(number of links), so K 1 = 1.
    On the character (-1)^{S.b} of a link set S it has eigenvalue tanh(beta_t)^{|S|}; the temporal gauge average
    kills every S that is not a cycle. So on gauge-invariant functions K is diagonal in the cycle characters.
  * T = D K D, acting on gauge-invariant functions, in L^2 of the uniform measure.

Gauge-invariant functions are functions of the orbit coordinates c = (z_i . b)_i for a basis z_1..z_m of the cycle
space. The basis is adapted: the first m - d cycles are plaquettes (contractible), the last d are straight lines
round the torus. The flux sector e in {0,1}^d is the span of the functions g(c_low) (-1)^{e . c_high}; T preserves
it, and on g it is  g -> D * WHT(lam_e * WHT(D * g)) / N,  lam_e(t) = tanh(beta_t)^{|S(t) + line(e)|}.
"""

import numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh


def wht(a):
    """Unnormalised Walsh-Hadamard transform over (Z/2)^m, index bits = coordinates."""
    a = np.array(a, dtype=np.float64, copy=True)
    n = a.size
    h = 1
    while h < n:
        a = a.reshape(-1, 2, h)
        x = a[:, 0, :] + a[:, 1, :]
        y = a[:, 0, :] - a[:, 1, :]
        a = np.stack((x, y), axis=1)
        h *= 2
    return a.reshape(n)


def span_masks(gens):
    """S[t] = XOR of gens[i] over the bits i of t, for t in [0, 2^len(gens))."""
    S = np.zeros(1, dtype=np.uint64)
    for g in gens:
        S = np.concatenate([S, S ^ np.uint64(g)])
    return S


class Slice:
    """The data of one slice: cycle basis (low = plaquettes, high = lines) and plaquettes in that basis."""

    def __init__(self, low_masks, line_masks, plaq_alphas, n_links):
        self.low = [int(x) for x in low_masks]          # link bitmasks of the contractible basis cycles
        self.lines = [int(x) for x in line_masks]       # link bitmasks of the d line cycles
        self.alphas = [int(x) for x in plaq_alphas]     # each plaquette in the low basis (bitmask over low bits)
        self.mlow = len(self.low)
        self.d = len(self.lines)
        self.N = 1 << self.mlow
        self.P = len(self.alphas)
        self.L = n_links
        self.S_low = span_masks(self.low)
        c = np.arange(self.N, dtype=np.uint64)
        F = np.zeros(self.N, dtype=np.int64)
        for al in self.alphas:
            F += (np.bitwise_count(c & np.uint64(al)) & 1).astype(np.int64)
        self.frustrated = F                              # number of frustrated plaquettes at each orbit point
        self._weights = {}

    def weights(self, e):
        """|S(t) + line(e)| for every low character t, in the flux sector e (a tuple of 0/1)."""
        e = tuple(e)
        if e not in self._weights:
            m = 0
            for bit, ln in zip(e, self.lines):
                if bit:
                    m ^= ln
            self._weights[e] = np.bitwise_count(self.S_low ^ np.uint64(m)).astype(np.int64)
        return self._weights[e]

    def plaquette_function(self, p):
        c = np.arange(self.N, dtype=np.uint64)
        return 1.0 - 2.0 * (np.bitwise_count(c & np.uint64(self.alphas[p])) & 1)


def sector_operator(sl, bt, bs, e):
    D = np.exp(-bs * sl.frustrated.astype(np.float64))
    lam = np.tanh(bt) ** sl.weights(e).astype(np.float64)
    N = sl.N

    def mv(v):
        v = np.asarray(v, dtype=np.float64).reshape(N)
        return D * wht(lam * wht(D * v)) / N

    return D, mv


def top_eigs(sl, bt, bs, e, k=2, vectors=False):
    """Largest k eigenvalues of T on the flux sector e (dense for small sectors, Lanczos otherwise)."""
    D, mv = sector_operator(sl, bt, bs, e)
    N = sl.N
    if N <= 2048:
        M = np.column_stack([mv(col) for col in np.eye(N)])
        M = 0.5 * (M + M.T)
        w, V = np.linalg.eigh(M)
        order = np.argsort(w)[::-1][:k]
        return (w[order], V[:, order]) if vectors else w[order]
    op = LinearOperator((N, N), matvec=mv, dtype=np.float64)
    w, V = eigsh(op, k=k, which='LA', tol=1e-12, maxiter=20000)
    order = np.argsort(w)[::-1]
    return (w[order], V[:, order]) if vectors else w[order]


def study(sl, bt, bs, sectors):
    """Both eigenvalues against both bounds, and the plaquette's letter in the vacuum's law."""
    zero = tuple([0] * sl.d)
    w0, V0 = top_eigs(sl, bt, bs, zero, k=2, vectors=True)
    lam1, lam2 = float(w0[0]), float(w0[1])
    Omega = V0[:, 0]
    Omega = Omega * np.sign(Omega.sum())
    flux = {}
    for e in sectors:
        if tuple(e) == zero:
            continue
        flux[tuple(e)] = float(top_eigs(sl, bt, bs, e, k=1)[0])
    flux_top = max(flux.values()) if flux else float('nan')
    D, mv = sector_operator(sl, bt, bs, zero)
    meanD = float(D.mean())
    ell = float(np.tanh(bt))
    # the plaquette in the vacuum's law (ground-state transform): <Omega f, T Omega f> / (lam1 <Omega f, Omega f>)
    f = sl.plaquette_function(0)
    w = Omega * Omega
    fbar = float((w * f).sum() / w.sum())
    g = Omega * (f - fbar)
    vac_letter = float(np.dot(g, mv(g)) / (lam1 * np.dot(g, g)))
    vac_plaq = fbar  # <U_p> in the vacuum
    return dict(
        lam1=lam1, lam2_zero=lam2, ratio_zero=lam2 / lam1,
        flux_tops={''.join(map(str, k)): v for k, v in flux.items()}, flux_top=flux_top,
        ratio_flux=flux_top / lam1,
        ell=ell, ell4=ell ** 4, meanD_sq=meanD ** 2,
        bound_ratio_zero=ell ** 4 / meanD ** 2,
        num_slack=ell ** 4 / lam2 if lam2 > 0 else float('inf'),
        den_slack=lam1 / meanD ** 2,
        f_per_plaq=-np.log(lam1) / sl.P, f_floor_per_plaq=-2.0 * np.log(meanD) / sl.P,
        vac_letter_plaq=vac_letter, vac_plaq=vac_plaq,
        P=sl.P, L=sl.L, dim_sector=sl.N,
    )
