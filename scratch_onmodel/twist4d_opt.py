"""Optimal diagonal weights for the 4D twist family (twist4d.py), N up to 12; the off-diagonal share was below 1%
in every full Gram computation of twist4d.out (N <= 4)."""
import importlib.util, time
spec = importlib.util.spec_from_file_location("t", "twist4d.py"); t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
t0 = time.time()
for kind, g in [("trivial", 0.0), ("smooth", 0.0), ("rough", 0.05), ("rough", 0.1), ("rough", 0.2), ("rough", 0.4), ("rough", 0.8)]:
    for N in [2, 3, 4, 6, 8, 10, 12]:
        U = t.background(kind, 4 * N, g=g)
        o = t.gamma(N, U, full=False)
        print(f"{kind:8s} g={g:4.2f} N={N:2d} Gamma_opt={o['Gamma_opt']:.4e} Gamma_opt/H_N={o['Gamma_opt'] / t.harmonic(N):.4e} "
              f"Gamma_r^-4={o['Gamma_diag']:.4e} [{time.time() - t0:.0f}s]", flush=True)
