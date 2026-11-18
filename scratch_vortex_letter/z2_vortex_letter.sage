# The vortex deficit of Z2 lattice gauge theory on small tori, exactly, against the area letter on the twist's sheet.
#
# Uses scratch_small_torus/torus_core.py (the submission's slice form T = D K D, split by electric flux sector) and the
# GF(2) slice data of scratch_small_torus/small_torus_transfer_2026_11_16.sage (copied below). For the torus with
# spatial sides dims and time period N:  Z_e(N) = Tr(T_e^N), computed exactly as sums over the basis of the sector
# (Tr T^{2k} = sum_a |T^k e_a|^2, Tr T^{2k+1} = sum_a <T^k e_a, T^{k+1} e_a>). The vortex deficit of the twist on the
# sheet of the plane (i, time) is  Phi_i = sum_{e : e_i = 1} Z_e / sum_e Z_e.  The area letter on that sheet is
# ell^{n_i N}, ell = tanh(beta) (one letter per plaquette of the cross-section).
import sys, itertools, json
sys.path.insert(0, '../scratch_small_torus')
import numpy as np
import torus_core as tc

F2 = GF(2)

def slice_data(dims):
    d = len(dims)
    sites = list(itertools.product(*[range(n) for n in dims]))
    sidx = {s: i for i, s in enumerate(sites)}
    links = [(s, mu) for s in sites for mu in range(d)]
    lidx = {l: i for i, l in enumerate(links)}
    def shift(s, mu):
        t = list(s); t[mu] = (t[mu] + 1) % dims[mu]; return tuple(t)
    Lc, Sc = len(links), len(sites)
    bd = matrix(F2, Sc, Lc)
    for (s, mu), j in lidx.items():
        bd[sidx[s], j] += 1; bd[sidx[shift(s, mu)], j] += 1
    plaqs = []
    for s in sites:
        for mu in range(d):
            for nu in range(mu + 1, d):
                plaqs.append([lidx[(s, mu)], lidx[(shift(s, mu), nu)], lidx[(shift(s, nu), mu)], lidx[(s, nu)]])
    Pm = matrix(F2, len(plaqs), Lc)
    for i, p in enumerate(plaqs):
        for j in p:
            Pm[i, j] += 1
    piv = Pm.pivot_rows()
    lines = []
    for mu in range(d):
        v = vector(F2, Lc)
        for k in range(dims[mu]):
            s = [0] * d; s[mu] = k
            v[lidx[(tuple(s), mu)]] = 1
        lines.append(v)
    Bm = matrix(F2, [Pm.row(i) for i in piv] + lines)
    mlow = len(piv)
    alphas = []
    for i in range(Pm.nrows()):
        a = Bm.solve_left(Pm.row(i))
        alphas.append(sum(int(1) << int(k) for k in range(mlow) if a[k] != 0))
    tomask = lambda v: sum(int(1) << int(j) for j in range(Lc) if v[j] != 0)
    return tc.Slice([tomask(Bm.row(i)) for i in range(mlow)], [tomask(v) for v in lines], alphas, Lc)

def wht_cols(A):
    """Walsh-Hadamard transform of every column of A (rows indexed by (Z/2)^m)."""
    A = np.array(A, dtype=np.float64, copy=True)
    n, c = A.shape
    h = 1
    while h < n:
        A = A.reshape(-1, 2, h, c)
        x = A[:, 0] + A[:, 1]
        y = A[:, 0] - A[:, 1]
        A = np.stack((x, y), axis=1)
        h *= 2
    return A.reshape(n, c)

def traces(sl, beta, e, Ns, block=512):
    """Tr(T_e^N) for every N in Ns, exactly, by blocks of basis vectors."""
    D = np.exp(-beta * sl.frustrated.astype(np.float64))
    lam = np.tanh(beta) ** sl.weights(e).astype(np.float64)
    n = sl.N
    kmax = max(Ns) // 2 + 1
    out = {N: 0.0 for N in Ns}
    for start in range(0, n, block):
        cols = np.arange(start, min(n, start + block))
        V = np.zeros((n, len(cols)))
        V[cols, np.arange(len(cols))] = 1.0
        pows = [V]
        for k in range(kmax):
            W = pows[-1]
            W = (D[:, None] * wht_cols(lam[:, None] * wht_cols(D[:, None] * W))) / n
            pows.append(W)
        for N in Ns:
            k = N // 2
            if N % 2 == 0:
                out[N] += float(np.sum(pows[k] * pows[k]))
            else:
                out[N] += float(np.sum(pows[k] * pows[k + 1]))
    return out

def phi_i(dims, i, betas, Ns):
    sl = slice_data(dims)
    d = len(dims)
    res = {}
    for beta in betas:
        Z = {N: 0.0 for N in Ns}
        Zi = {N: 0.0 for N in Ns}
        for e in itertools.product([0, 1], repeat=d):
            tr = traces(sl, beta, e, Ns)
            for N in Ns:
                Z[N] += tr[N]
                if e[i] == 1:
                    Zi[N] += tr[N]
        res[beta] = {N: Zi[N] / Z[N] for N in Ns}
    return res, sl.N

betas = [float(b) for b in (0.1, 0.2, 0.3, 0.44, 0.5, 0.6, 0.76, 1.0, 1.5)]
record = {}
mode = sys.argv[1] if len(sys.argv) > 1 else '3d'
if mode == '3d':
    cases = [((2, 2), list(range(1, 13))), ((3, 2), list(range(1, 11))), ((2, 3), list(range(1, 11))),
             ((4, 2), list(range(1, 9))), ((3, 3), list(range(1, 9))), ((2, 4), list(range(1, 9))),
             ((5, 2), list(range(1, 7))), ((4, 3), list(range(1, 7))), ((3, 4), list(range(1, 7))),
             ((6, 2), list(range(1, 6))), ((7, 2), list(range(1, 5)))]
else:
    cases = [((2, 2, 2), list(range(1, 9)))]
print("dims (n_i first)  N  beta   Phi_i          ell^(n_i N)    Phi/ell^A    Phi/(T*ell^A), T = transverse sites")
for dims, Ns in cases:
    res, dim = phi_i(dims, 0, betas, Ns)
    T = 1
    for m in dims[1:]:
        T *= m
    for beta in betas:
        ell = float(np.tanh(beta))
        for N in Ns:
            A = dims[0] * N
            p = res[beta][N]
            print("%-12s %3d  %4.2f  %13.6e  %13.6e  %10.4f  %10.4f" % ("x".join(map(str, dims)), N, beta, p, ell ** A,
                  p / ell ** A, p / (T * ell ** A)))
            record["%s|%d|%s" % ("x".join(map(str, dims)), N, beta)] = p
    sys.stdout.flush()
json.dump({k: float(v) for k, v in record.items()}, open('z2_vortex_letter_%s.json' % mode, 'w'), indent=1)
