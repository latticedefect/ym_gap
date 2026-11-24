"""Scan: the doubling defect P(b), its slope and curvature, and the complex-coupling ratio R(y), SU(2), n = 2, 4, 6.

P(b) = 2 log Z(n^4) - log Z(2n x n^3) with Z(0) = 1 (Haar), so P(b) = ∫_0^b D1, D1 = <E>_long - 2 <E>_cube = P'(b).
D2 = Var_long - 2 Var_cube = -P''(b). At complex b + iy: log|ratio| = -P(b) + (y²/2) P''(b) + O(y⁴)
= -P - (y²/2) D2 + ...; measured directly as log R(y) = log|<e^{-iyE}>_long| - 2 log|<e^{-iyE}>_cube|.
Errors: jackknife over 20 bins.
"""
import sys, time, json
import numpy as np
from multiprocessing import Pool
import strip

YS = [0.05, 0.1, 0.2]

def jack(f, x, nb=20):
    m = len(x) // nb
    bins = [np.concatenate([x[:i * m], x[(i + 1) * m: nb * m]]) for i in range(nb)]
    full = f(x[: nb * m])
    vals = np.array([f(b) for b in bins])
    return full, np.sqrt((nb - 1) * np.mean((vals - vals.mean(axis=0)) ** 2, axis=0))

def task(args):
    n, b, kind, nmeas, seed = args
    strip.rng = np.random.default_rng(seed)
    dims = (n, n, n, n) if kind == "cube" else (2 * n, n, n, n)
    if b == 0.0:
        # Haar: independent plaquette prices are not independent; sample Haar links directly
        Es = []
        for _ in range(nmeas):
            L = strip.Lattice(dims)
            q = strip.rng.normal(size=L.U.shape); q /= np.linalg.norm(q, axis=-1)[..., None]
            L.U = q; Es.append(L.energy())
        Es = np.array(Es)
    else:
        Es = strip.run(dims, b, max(200, nmeas // 10), nmeas)
    return (n, b, kind, Es)

if __name__ == "__main__":
    ns = [int(a) for a in sys.argv[1].split(",")]
    nmeas = int(sys.argv[2])
    betas = [round(0.25 * k, 2) for k in range(13)]
    tasks = [(n, b, kind, nmeas, 1000 * n + int(100 * b) + (7 if kind == "long" else 0))
             for n in ns for b in betas for kind in ("cube", "long")]
    tasks.sort(key=lambda t: -t[0] ** 4 * (2 if t[2] == "long" else 1))
    t0 = time.time()
    with Pool() as pool:
        res = pool.map(task, tasks, chunksize=1)
    E = {(n, b, k): Es for n, b, k, Es in res}
    out = {}
    for n in ns:
        print(f"\n== n = {n}: cube {n}^4, long {2*n}x{n}^3, {nmeas} measurements ==")
        print("   b     <e>cube   D1=P'(b)            D2=-P''(b)          logR(y=.05)  logR(.1)    logR(.2)    gauss(.1)")
        D1s, D1e = [], []
        rows = []
        for b in betas:
            Ec, El = E[(n, b, "cube")], E[(n, b, "long")]
            m = min(len(Ec), len(El))
            d1c, e1c = jack(np.mean, Ec); d1l, e1l = jack(np.mean, El)
            v_c, ev_c = jack(np.var, Ec); v_l, ev_l = jack(np.var, El)
            D1 = d1l - 2 * d1c; eD1 = np.sqrt(e1l ** 2 + 4 * e1c ** 2)
            D2 = v_l - 2 * v_c; eD2 = np.sqrt(ev_l ** 2 + 4 * ev_c ** 2)
            lr = []
            for y in YS:
                rc = strip.reweight(Ec, y); rl = strip.reweight(El, y)
                noise = 3 / np.sqrt(len(Ec))
                lr.append((np.log(rl) - 2 * np.log(rc)) if (rc > noise and rl > noise) else float("nan"))
            D1s.append(D1); D1e.append(eD1)
            rows.append(dict(b=b, D1=D1, eD1=eD1, D2=D2, eD2=eD2, logR=lr))
            print(f"  {b:4.2f}  {d1c / (6 * n ** 4):.4f}  {D1:+9.4f} ± {eD1:7.4f}  {D2:+9.3f} ± {eD2:7.3f}  "
                  + "  ".join(f"{v:+9.4f}" for v in lr) + f"   {-(0.1 ** 2 / 2) * D2:+9.4f}")
        # P(b) by the trapezoid rule, P(0) = 0
        P = np.concatenate([[0.0], np.cumsum([(betas[i + 1] - betas[i]) * (D1s[i] + D1s[i + 1]) / 2
                                               for i in range(len(betas) - 1)])])
        eP = np.sqrt(np.concatenate([[0.0], np.cumsum([((betas[i + 1] - betas[i]) / 2) ** 2 * (D1e[i] ** 2 + D1e[i + 1] ** 2)
                                                       for i in range(len(betas) - 1)])]))
        print("   the doubling defect P(b) = ∫ D1:", "  ".join(f"{b:.2f}:{p:+.3f}±{e:.3f}" for b, p, e in zip(betas, P, eP)))
        out[n] = dict(rows=rows, P=list(P), eP=list(eP))
    json.dump({str(k): v for k, v in out.items()}, open(f"scan_{'_'.join(map(str, ns))}.json", "w"), indent=1)
    print(f"\n[{time.time() - t0:.0f}s]")
