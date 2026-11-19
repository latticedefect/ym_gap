"""(d) Translation-invariant but anisotropic couplings on the exact Z2 slice (2x2 and 2x3): one beta for the slice
plaquettes, one for the step's i-links, one for its a-links, drawn at random.  Count of W0 - W > 0 at L = 1..4."""
import numpy as np, sys
exec(open('sheet_structure.py').read().split("for label, randtw")[0].split("nb = 6")[0])
exec("def build_random" + open('sheet_structure.py').read().split("def build_random")[1].split("for label, randtw")[0])
rng = np.random.default_rng(11)
for (ni, N) in [(2, 2), (2, 3)]:
    cnt = np.zeros(4, int); n = 200 if (ni, N) == (2, 2) else 60
    nP = ni * N; nL = 2 * nP
    for t in range(n):
        scale = rng.uniform(0.05, 2.0)
        bp = np.full(nP, rng.uniform(0.2, 1.8) * scale)
        bi, ba = rng.uniform(0.2, 1.8, size=2) * scale
        bl = np.array([bi if mu == 0 else ba for s in range(nP) for mu in range(2)])
        T, Tk = build_random(ni, N, bp, bl, nP - 1)
        ev = np.clip(np.linalg.eigvalsh(T), 0, None); evk = np.clip(np.linalg.eigvalsh(Tk), 0, None)
        for L in range(1, 5):
            if defect(ev, evk, L) > 1e-12: cnt[L - 1] += 1
    print(f"(d) {ni}x{N} translation-invariant anisotropic couplings, {n} draws: positive at L=1..4:", cnt.tolist())
    sys.stdout.flush()
