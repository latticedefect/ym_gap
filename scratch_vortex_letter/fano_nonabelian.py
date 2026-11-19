"""The Fano lines for non-abelian groups with centre {+1, -1}: Q8 and the binary tetrahedral group 2T.

Slices transverse to the sheet direction j: 1 x 1 (one site, an i-link and an a-link, one plaquette, the commutator)
for Q8 and 2T, and 2 x 1 for Q8.  Wilson weight w(g) = exp(-beta (1 - Re tr g / 2)) in the 2-dim representation.
T = D K D, K(X, Y) = sum over the threads u of prod over the links of w(X_l u_end Y_l^-1 u_start^-1), D = e^{-beta V/2};
the twisted kernel T_1 has the one (i, a) plaquette multiplied by z = -1.  The (i, j) and (a, j) twists are the centre
symmetries U_i (i-links at x_i = 0 times z) and U_a (a-links at x_a = 0 times z).  Z_n(L) = tr(U_i^{n_ij} U_a^{n_aj} T_{n_ia}^L).
Tests: the Fano lines  log r_n'' - log r_n - log r_n' >= 0  (all orientations), and item (x) at each point.
"""
import numpy as np, itertools, math, sys
def quat(a, b, c, d):  # a + b i + c j + d k as a 2x2 complex matrix
    return np.array([[a + 1j * b, c + 1j * d], [-c + 1j * d, a - 1j * b]])
def elements(name):
    els = []
    for v in [(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)]:
        for sg in (1, -1): els.append(quat(*[sg * x for x in v]))
    if name == "2T":  # the 8 of Q8 and the 16 (+-1 +-i +-j +-k)/2
        for sg in itertools.product((1, -1), repeat=4): els.append(quat(*[0.5 * x for x in sg]))
    return els
def group(name):
    els = elements(name)
    n = len(els)
    def idx(M):
        for k, E in enumerate(els):
            if np.allclose(E, M): return k
        raise ValueError
    mul = np.array([[idx(els[a] @ els[b]) for b in range(n)] for a in range(n)])
    inv = np.array([idx(np.linalg.inv(els[a])) for a in range(n)])
    tr = np.array([np.trace(E).real for E in els])
    minus = idx(-np.eye(2))
    return n, mul, inv, tr, minus
def slice_kernels(name, ni, beta):
    n, mul, inv, tr, minus = group(name)
    w = np.exp(-beta * (1 - tr / 2))
    sites = list(range(ni))                       # a-period 1, i-period ni
    links = [(x, 'i') for x in sites] + [(x, 'a') for x in sites]
    nl = len(links); st = list(itertools.product(range(n), repeat=nl)); S = len(st)
    lid = {l: k for k, l in enumerate(links)}
    stA = np.array(st)
    def plaq(c, x):   # U_i(x) U_a(x+1) U_i(x)^-1 U_a(x)^-1  (a-period one)
        g = c[:, lid[(x, 'i')]]
        g = mul[g, c[:, lid[((x + 1) % ni, 'a')]]]
        g = mul[g, inv[c[:, lid[(x, 'i')]]]]
        return mul[g, inv[c[:, lid[(x, 'a')]]]]
    P = [plaq(stA, x) for x in sites]
    V = sum(1 - tr[p] / 2 for p in P)
    Vk = V - (1 - tr[P[ni - 1]] / 2) + (1 - tr[mul[minus, P[ni - 1]]] / 2)
    # K = sum_u kron over links of W_l^{(u)}, W_l^{(u)}(x, y) = w(x u_end y^-1 u_start^-1)
    K = np.zeros((S, S))
    for u in itertools.product(range(n), repeat=ni):
        M = np.ones((1, 1))
        for (x, d) in links:
            s_, e_ = x, ((x + 1) % ni if d == 'i' else x)
            W = np.array([[w[mul[mul[mul[a, u[e_]], inv[b]], inv[u[s_]]]] for b in range(n)] for a in range(n)])
            M = np.kron(M, W)
        K += M
    D = np.exp(-beta * V / 2); Dk = np.exp(-beta * Vk / 2)
    T = D[:, None] * K * D[None, :]; T1 = Dk[:, None] * K * Dk[None, :]
    # centre symmetries as permutations of the configurations
    def shift(lset):
        out = stA.copy()
        for l in lset: out[:, lid[l]] = mul[minus, out[:, lid[l]]]
        base = n ** np.arange(nl - 1, -1, -1)
        return out @ base
    Ui = shift([(0, 'i')]); Ua = shift([(x, 'a') for x in sites])
    return T, T1, Ui, Ua, S
pts = [p for p in itertools.product((0, 1), repeat=3) if any(p)]
lines = [l for l in itertools.combinations(pts, 3) if all((l[0][k] + l[1][k] + l[2][k]) % 2 == 0 for k in range(3))]
for (name, ni) in [("Q8", 1), ("2T", 1), ("Q8", 2)]:
    for beta in [0.3, 1.0, 2.0, 4.0]:
        T, T1, Ui, Ua, S = slice_kernels(name, ni, beta)
        idS = np.arange(S); Z = {}
        for m, A in ((0, T), (1, T1)):
            wv, Vv = np.linalg.eigh((A + A.T) / 2); wv = np.clip(wv, 0, None)
            for a, b in itertools.product((0, 1), repeat=2):
                perm = idS
                if a: perm = Ui[perm]
                if b: perm = Ua[perm]
                d = np.einsum('ij,ij->j', Vv, Vv[perm, :])
                for L in range(1, 9): Z[((m, a, b), L)] = float(np.sum(d * wv ** L))
        out = []
        for L in (1, 2, 3, 4):
            lr = {p: math.log(Z[(p, L)] / Z[((0, 0, 0), L)]) for p in pts}
            dl = [lr[c] - lr[a] - lr[b] for l in lines for (a, b, c) in ((l[0], l[1], l[2]), (l[0], l[2], l[1]), (l[1], l[2], l[0]))]
            W_ = lambda p: 2 * math.log(Z[(p, L)]) - math.log(Z[(p, 2 * L)])
            om = {p: W_(p) - W_((0, 0, 0)) for p in pts}
            worst = max(pts, key=lambda p: om[p])
            trip = [(a, b, c) for l in lines for (a, b, c) in ((l[0], l[1], l[2]), (l[0], l[2], l[1]), (l[1], l[2], l[0]))]
            kmin = int(np.argmin(dl)); a_, b_, c_ = trip[kmin]
            nm = lambda p: ''.join(map(str, p))
            out.append(f"L={L}: lines min {min(dl):+.2e} ({'hold' if min(dl) >= -1e-12 else 'FAIL at r_' + nm(c_) + ' vs r_' + nm(a_) + ' r_' + nm(b_)}); (x) max omega {om[worst]:+.2e} at {nm(worst)}")
        print(f"{name} slice {ni}x1 ({S} states) beta={beta}:"); [print("    " + o) for o in out]; sys.stdout.flush()
