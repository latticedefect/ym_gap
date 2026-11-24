"""β scan, hot and cold starts: the plaquette average and the transition."""
import sys
import numpy as np
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from gauge import Torus, run

kind, n = sys.argv[1], int(sys.argv[2])
betas = [float(b) for b in sys.argv[3].split(",")]
sweeps, therm = int(sys.argv[4]), int(sys.argv[5])
T = Torus(kind, n).build()
rng = np.random.default_rng(20261123)
print(f"{kind} on L/{n}L: {T.N} sites, {T.N * T.nd} links, {T.ntri} triangles, {T.per} per link", flush=True)
print(f"{'beta':>7} {'cold <U>':>10} {'hot <U>':>10}", flush=True)
for b in betas:
    pc, _, _ = run(T, b, 0.0, sweeps, therm, rng, None, record_twist=False)
    hot = np.where(rng.random(T.N * T.nd) < 0.5, 1, -1).astype(np.int8)
    ph, _, _ = run(T, b, 0.0, sweeps, therm, rng, hot, record_twist=False)
    print(f"{b:>7.3f} {pc.mean():>10.4f} {ph.mean():>10.4f}", flush=True)
