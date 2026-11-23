"""Full Gram matrix of the pinned-cell family (twist4d_cell.py) at N = 2..5: is the off-diagonal share stable in N?"""
import importlib.util, time
spec = importlib.util.spec_from_file_location("c", "twist4d_cell.py"); c = importlib.util.module_from_spec(spec)
spec.loader.exec_module(c)
t0 = time.time()
for kind, g in [("trivial", 0.0), ("rough", 0.2)]:
    for N in [2, 3, 4, 5]:
        o = c.gamma_cell(N, c.t.background(kind, 4 * N, g=g), full=True, block=32)
        print(f"{kind:8s} g={g:4.2f} N={N} Gfull(r^-4)={o['Gamma_full_r^-4']:.4e} G(r^-4)diag={o['Gamma_diag_r^-4']:.4e} "
              f"offdiag_share={o['offdiag_share']:.4f} ratio={o['Gamma_diag_r^-4'] / o['Gamma_full_r^-4']:.3f} [{time.time() - t0:.0f}s]", flush=True)
