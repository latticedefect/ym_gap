"""The free energy of the Z2 flux through two cycles, by thermodynamic integration in λ, up and back down.

F_tw = −log Z_tw/Z = ∫₀¹ ⟨Σ_{ω(p)=1} 2β σσσ⟩_λ dλ (trapezoid on the λ grid), on the branch the start selects.
"""
import sys
import numpy as np
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from gauge import Torus, run

kind, n = sys.argv[1], int(sys.argv[2])
cases = [(float(b), s) for b, s in (c.split(":") for c in sys.argv[3].split(","))]
sweeps, therm = int(sys.argv[4]), int(sys.argv[5])
lams = np.linspace(0, 1, int(sys.argv[6]))
T = Torus(kind, n).build()
rng = np.random.default_rng(7)
ntw = int(T.om.sum())
print(f"{kind} on L/{n}L: {T.ntri} triangles, of them {ntw} carry the twist cocycle (ω = 1)", flush=True)
for beta, start in cases:
    nl = T.N * T.nd
    sigma = np.ones(nl, np.int8) if start == "cold" else np.where(rng.random(nl) < 0.5, 1, -1).astype(np.int8)
    curves = {}
    for direction, grid in (("up", lams), ("down", lams[::-1])):
        vals = []
        for lam in grid:
            plaq, tw, sigma = run(T, beta, lam, sweeps, therm, rng, sigma)
            vals.append((lam, tw.mean(), tw.std() / np.sqrt(len(tw)), plaq.mean()))
        vals.sort()
        curves[direction] = vals
        F = np.trapezoid([v[1] for v in vals], [v[0] for v in vals])
        print(f"  β = {beta} ({start} start), λ {direction}: F_tw = {F:12.2f}   ⟨Σ_tw 2βU⟩ at λ = 0, ½, 1:"
              f" {vals[0][1]:10.2f} {vals[len(vals) // 2][1]:10.2f} {vals[-1][1]:10.2f};  ⟨U⟩ at λ = 0, 1:"
              f" {vals[0][3]:.4f} {vals[-1][3]:.4f}", flush=True)
    Fu = np.trapezoid([v[1] for v in curves["up"]], [v[0] for v in curves["up"]])
    Fd = np.trapezoid([v[1] for v in curves["down"]], [v[0] for v in curves["down"]])
    print(f"  β = {beta}: F_tw ≈ {(Fu + Fd) / 2:.2f} (up {Fu:.2f}, down {Fd:.2f}); per twisted triangle"
          f" {(Fu + Fd) / 2 / ntw:.4f}; e^(−F_tw) = {np.exp(-(Fu + Fd) / 2):.3e}", flush=True)
