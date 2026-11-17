"""Input (a) of the time-defect route (OpeningTrace.DiagonalGrowth) against its replacement
OpeningGrowth.DiagonalSquare, on exactly solvable models.  Receipt: _out_opening_growth.txt.

D(N, n) = 2 log Z(N; n) - log Z(2N; n): time defect, time period N, spatial side n.
On the diagonal (M, n) = (2^k N0, 2^k n0):
  growth ratio   g_k = D(2M, 2n) / D(2M, n)          (DiagonalGrowth with c asks g_k <= c)
  square ratio   q_k = D(2M, 2n) / D(M, n)^2          (DiagonalSquare with K asks q_k <= K when K D(M,n) < 1)
Route values at the first box (each route needs its value < 1):
  growth route   4 * max(1, c) * D(N0, n0)            c = max_k g_k over the computed k
  square route   max(4, K) * D(N0, n0)                K = max_k q_k over the computed k
Finite k only: nothing here bounds k beyond the table.

Part A: 2D Ising on N x w tori, exact (Kaufman's formula, checked against the transfer matrix), mpmath 1600 digits.
Part B: the free lattice scalar (independent modes; D = sum over modes of log coth(N E/2)), d = 1 and d = 3 spatial
        directions: growth at EVERY box against 2^d (OpeningGrowth.growth_of_imageSum predicts <= 2^d when the mode
        function has nonnegative Fourier coefficients), and those coefficients.
Part C: the exact Z2 gauge tori of ../scratch_small_torus (first step only; the only sizes computed there).
Run: . ../../research_tools/env.sh; python3 opening_growth_2026_11_17.py
"""
import itertools, json, math, os
import numpy as np
import mpmath as mp

mp.mp.dps = 1600
here = os.path.dirname(os.path.abspath(__file__))
out_lines = []
def out(s=""):
    print(s); out_lines.append(s)

# ---------------------------------------------------------------- Part A: Ising
def kaufman_logZ(K, m, n):
    K = mp.mpf(K); Ks = mp.atanh(mp.e ** (-2 * K))
    ch, sh = mp.cosh(2 * Ks) * mp.cosh(2 * K), mp.sinh(2 * Ks) * mp.sinh(2 * K)
    def gam(k):
        if k == 0:
            return 2 * (K - Ks)
        return mp.acosh(ch - sh * mp.cos(mp.pi * k / n))
    g_odd = [gam(2 * r + 1) for r in range(n)]
    g_even = [gam(2 * r) for r in range(n)]
    P1 = mp.fprod(2 * mp.cosh(m * g / 2) for g in g_odd)
    P2 = mp.fprod(2 * mp.sinh(m * g / 2) for g in g_odd)
    P3 = mp.fprod(2 * mp.cosh(m * g / 2) for g in g_even)
    P4 = mp.fprod(2 * mp.sinh(m * g / 2) for g in g_even)
    return mp.log(mp.mpf(1) / 2) + mp.mpf(m * n) / 2 * mp.log(2 * mp.sinh(2 * K)) + mp.log(P1 + P2 + P3 + P4)

def tm_logZ(beta, N, w):
    st = np.array(list(itertools.product([-1, 1], repeat=w)))
    intra = beta * np.sum(st * np.roll(st, 1, axis=1), axis=1)
    T = np.exp(beta * st @ st.T + 0.5 * intra[:, None] + 0.5 * intra[None, :])
    ev = np.linalg.eigvalsh(T)
    return float(mp.log(mp.fsum(mp.mpf(float(e)) ** N for e in ev if e > 0)))

out("Check: Kaufman against the transfer matrix (log Z), beta in {0.2, 0.44, 0.6}")
worst = 0.0
for beta in [0.2, 0.44, 0.6]:
    for (N, w) in [(3, 3), (4, 2), (5, 4), (2, 6)]:
        a, b = tm_logZ(beta, N, w), float(kaufman_logZ(beta, N, w))
        worst = max(worst, abs(a - b) / abs(a))
out(f"  largest relative difference {worst:.2e}  (pass: {worst < 1e-12})")

_cache = {}
def isingD(beta, N, n):
    key = (beta, N, n)
    if key not in _cache:
        _cache[key] = 2 * kaufman_logZ(beta, N, n) - kaufman_logZ(beta, 2 * N, n)
    return _cache[key]

def diag_table(Dfun, N0, n0, kmax):
    Ds = [Dfun(2 ** k * N0, 2 ** k * n0) for k in range(kmax + 2)]
    Es = [Dfun(2 * 2 ** k * N0, 2 ** k * n0) for k in range(kmax + 1)]
    g = [Ds[k + 1] / Es[k] for k in range(kmax + 1)]
    q = [Ds[k + 1] / Ds[k] ** 2 for k in range(kmax + 1)]
    return Ds, g, q

def f(x, p=3):
    return mp.nstr(x, p)

out("\nPart A: 2D Ising (one spatial direction, extensive c = 2), beta_c = 0.4407.")
out("  columns: (N0,n0) | D(N0,n0) | c = max g_k (and c/2) | growth route 4max(1,c)D0 | K = max q_k | square route max(4,K)D0 | kmax")
summary = []
for beta in [0.20, 0.30, 0.35, 0.40, 0.42, 0.44, 0.50]:
    out(f" beta = {beta}")
    for (N0, n0) in [(1, 2), (2, 2), (4, 2), (8, 2), (3, 3), (6, 3), (12, 3), (4, 4), (8, 4), (16, 4)]:
        kmax = 5 if n0 <= 3 else 4
        Ds, g, q = diag_table(lambda N, n: isingD(beta, N, n), N0, n0, kmax)
        c = max(g); K = max(q); D0 = Ds[0]
        gr = 4 * max(1, c) * D0; sq = max(4, K) * D0
        summary.append((beta, N0, n0, gr, sq))
        out(f"  ({N0:2d},{n0}) | {f(D0)} | c={f(c)} ({f(c/2)}) | {f(gr)}{' OK' if gr < 1 else '   '} | K={f(K)} | {f(sq)}{' OK' if sq < 1 else '   '} | {kmax}")

n_gr = sum(1 for s in summary if s[3] < 1); n_sq = sum(1 for s in summary if s[4] < 1)
n_sq_only = sum(1 for s in summary if s[4] < 1 and s[3] >= 1); n_gr_only = sum(1 for s in summary if s[3] < 1 and s[4] >= 1)
out(f"\n  boxes where the route value is < 1: growth {n_gr}, square {n_sq} of {len(summary)};"
    f" square only {n_sq_only}, growth only {n_gr_only}")

out("\n  Sequences along two diagonals (k = 0..5): D_k, g_k, q_k")
for (beta, N0, n0) in [(0.30, 2, 2), (0.40, 4, 2), (0.44, 4, 2)]:
    Ds, g, q = diag_table(lambda N, n: isingD(beta, N, n), N0, n0, 5)
    out(f"  beta {beta} (N0,n0)=({N0},{n0}): D = " + ", ".join(f(x) for x in Ds[:6]))
    out(f"      g = " + ", ".join(f(x) for x in g) + ";  q = " + ", ".join(f(x) for x in q))

# ---------------------------------------------------------------- Part B: free lattice scalar
def scalar_D(N, n, d, m):
    p = 2 * np.pi * np.arange(n) / n
    s1 = 4 * np.sin(p / 2) ** 2
    if d == 1:
        w2 = m * m + s1
    else:
        w2 = m * m + s1[:, None, None] + s1[None, :, None] + s1[None, None, :]
    E = 2 * np.arcsinh(np.sqrt(w2) / 2)          # cosh E = 1 + w^2/2: the transfer matrix of the Gaussian chain
    q = np.exp(-N * E)
    return float(np.sum(np.log1p(q) - np.log1p(-q)))

out("\nPart B: free lattice scalar, D(N,n) = sum_p log coth(N E_p / 2), cosh E = 1 + (m^2 + sum 4 sin^2(p_i/2))/2")
for d, nmax, Nmax in [(1, 64, 128), (3, 16, 64)]:
    for m in [0.25, 0.5, 1.0, 2.0]:
        worst = 0.0; arg = None
        for n in range(1, nmax + 1):
            for N in range(1, Nmax + 1):
                d1 = scalar_D(N, n, d, m); d2 = scalar_D(N, 2 * n, d, m)
                if d1 > 1e-280:
                    r = d2 / d1
                    if r > worst: worst, arg = r, (N, n)
        out(f"  d={d} m={m}: max over N<={Nmax}, n<={nmax} of D(N,2n)/D(N,n) = {worst:.6f} at (N,n)={arg}; 2^d = {2**d}; <= 2^d: {worst <= 2**d * (1 + 1e-12)}")

out("  Fourier coefficients of the mode function g_N(theta) = log coth(N E(theta)/2) (FFT on a fine grid):")
for d, L in [(1, 4096), (3, 64)]:
    for m in [0.25, 1.0]:
        for N in [1, 4, 16]:
            th = 2 * np.pi * np.arange(L) / L
            s1 = 4 * np.sin(th / 2) ** 2
            w2 = m * m + (s1 if d == 1 else s1[:, None, None] + s1[None, :, None] + s1[None, None, :])
            E = 2 * np.arcsinh(np.sqrt(w2) / 2)
            qq = np.exp(-N * E)
            gN = np.log1p(qq) - np.log1p(-qq)
            co = np.real(np.fft.fftn(gN)) / gN.size
            out(f"   d={d} m={m} N={N}: min coeff {co.min():.3e}, max coeff {co.max():.3e}, min/max {co.min()/co.max():.2e}")

out("  Square ratio along diagonals in the free model, d = 3, m = 0.5: (N0,n0) | D0 | K = max q_k (k<=2) | max(4,K) D0")
for (N0, n0) in [(1, 1), (2, 2), (4, 2), (4, 4), (8, 4)]:
    Ds, g, q = diag_table(lambda N, n: scalar_D(N, n, 3, 0.5), N0, n0, 1 if n0 >= 4 else 2)
    K = max(q)
    out(f"   ({N0},{n0}) | {Ds[0]:.3e} | g = {', '.join(f'{x:.3f}' for x in g)} | K = {K:.3e} | {max(4, K) * Ds[0]:.3e}")

# ---------------------------------------------------------------- Part C: Z2 gauge, first step
out("\nPart C: Z2 gauge theory in 3D (two spatial directions, extensive c = 4), exact, first step only:")
out("  (N0,n0) = (1,2): g_0 = D(2,4x4)/D(2,2x2), q_0 = D(2,4x4)/D(1,2x2)^2; route values 4max(1,g_0)D(1,2x2), max(4,q_0)D(1,2x2)")
rows = json.load(open(os.path.join(here, "../scratch_small_torus/_out/doubling_defect_z2.json")))["rows"]
for r in rows:
    D12, D22, D24 = r["p22"][0], r["p22"][1], r["p44"][1]
    g0 = D24 / D22; q0 = D24 / D12 ** 2
    out(f"  beta {r['beta']:.2f}: D(1,2x2)={D12:.3e}  g_0={g0:.3e}  q_0={q0:.3e}  growth {4*max(1,g0)*D12:.3e}  square {max(4,q0)*D12:.3e}")

open(os.path.join(here, "_out_opening_growth.txt"), "w").write("\n".join(out_lines) + "\n")
