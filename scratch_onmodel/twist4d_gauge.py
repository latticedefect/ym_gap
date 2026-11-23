"""The pinned-cell family (twist4d_cell.py) on the trivial background in a random gauge (2026-11-23).

U(x, k) = g(x) g(x + e_k)^{-1}, g Haar on SU(2) at every site: the same physical configuration as U = 1. The family
inequality is an estimate under the gauge-invariant measure, with cost bounds pointwise in the links, so the corner
frames it sees are those of an arbitrary gauge. If the gain survives only in a smooth gauge, it is not available to
the inequality.
"""
import importlib.util, time
import numpy as np
spec = importlib.util.spec_from_file_location("c", "twist4d_cell.py"); c = importlib.util.module_from_spec(spec)
spec.loader.exec_module(c)
t = c.t
rng = np.random.default_rng(11)


def haar_su2(shape):
    q = rng.standard_normal(shape + (4,))
    return q / np.linalg.norm(q, axis=-1, keepdims=True)


def random_gauge(L):
    g = haar_su2((L,) * 4)
    return [t.qmul(g, t.qinv(t.shift(g, k))) for k in range(4)]


t0 = time.time()
for N in [2, 3, 4, 6, 8, 10]:
    o0 = c.gamma_cell(N, t.background("trivial", 4 * N), full=False)
    o1 = c.gamma_cell(N, random_gauge(4 * N), full=False)
    print(f"N={N:2d} trivial: Gopt={o0['Gamma_diag_opt']:.4e}   same configuration, random gauge: Gopt={o1['Gamma_diag_opt']:.4e} "
          f"Gopt/H_N={o1['Gamma_diag_opt'] / t.harmonic(N):.4e} [{time.time() - t0:.0f}s]", flush=True)
