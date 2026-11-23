"""Integrate the plaquette energies of su2_lab.py into the time defect, the spin of the holes and the doubling defect.

  d/dbeta log Z(torus) = -(number of plaquettes) * e,   Z = 1 at beta = 0 (Haar prior).

  P(n)  = 2 log Z(n^4) - log Z(n^3 x 2n)   = int_0^beta 12 n^4 (e[n^3 x 2n] - e[n^4])      the time defect
  spin  = (a/M)^2 = 2 (1 - exp(-P(n)))                                                    the spin of the holes
  D(n)  = log Z(n^4) - log Z((2n)^4)/16    = int_0^beta  6 n^4 (e[(2n)^4]   - e[n^4])      the doubling defect

Checks against proved statements: D(n) >= P(n)/2 (FluxCost.doublingDefect_ge_time), P >= 0, D >= 0.
Trapezoid rule on the beta grid; errors from the binned errors of each point, taken independent.
Usage: python3 analyze.py runs/ > RESULTS.txt
"""

import glob
import json
import math
import os
import sys

runs = sys.argv[1] if len(sys.argv) > 1 else "runs"
data = {}
for f in glob.glob(os.path.join(runs, "*.json")):
    r = json.load(open(f))
    data.setdefault(tuple(r["L"]), {})[round(r["beta"], 6)] = (r["e"], r["err"])


def series(L):
    pts = data.get(L, {})
    bs = sorted(pts)
    return [0.0] + bs, [1.0] + [pts[b][0] for b in bs], [0.0] + [pts[b][1] for b in bs]


def integrate(La, Lb, coef):
    """int_0^beta coef * (e_b - e_a), cumulative, on the common grid."""
    ba, ea, sa = series(La)
    bb, eb, sb = series(Lb)
    grid = [b for b in ba if b in set(bb)]
    ia = {b: (e, s) for b, e, s in zip(ba, ea, sa)}
    ib = {b: (e, s) for b, e, s in zip(bb, eb, sb)}
    out = []
    acc, var = 0.0, 0.0
    for k, b in enumerate(grid):
        if k > 0:
            b0 = grid[k - 1]
            h = b - b0
            f0 = coef * (ib[b0][0] - ia[b0][0])
            f1 = coef * (ib[b][0] - ia[b][0])
            acc += h * (f0 + f1) / 2
            for bb_, w in ((b0, h / 2), (b, h / 2)):
                var += (w * coef) ** 2 * (ia[bb_][1] ** 2 + ib[bb_][1] ** 2)
        out.append((b, acc, math.sqrt(var)))
    return out


def main():
    print("# SU(2), their beta (price = 1 - tr/2). Columns: beta, value, error.\n")
    for n in (2, 4):
        P = integrate((n, n, n, n), (n, n, n, 2 * n), 12 * n ** 4)
        D = integrate((n, n, n, n), (2 * n, 2 * n, 2 * n, 2 * n), 6 * n ** 4)
        Dd = {b: (v, e) for b, v, e in D}
        print(f"## n = {n}: time defect P, spin (a/M)^2 = 2(1 - e^-P), doubling defect D, check D - P/2 >= 0")
        print(f"{'beta':>5} {'P':>9} {'+-':>7} {'spin':>7} {'D':>9} {'+-':>7} {'D-P/2':>8}")
        for b, p, pe in P:
            spin = 2 * (1 - math.exp(-p))
            d, de = Dd.get(b, (float('nan'), float('nan')))
            print(f"{b:5.2f} {p:9.4f} {pe:7.4f} {spin:7.4f} {d:9.4f} {de:7.4f} {d - p / 2:8.4f}")
        print()
    # contraction tests at each beta: compare the n = 4 defects with the squares of the n = 2 ones
    P2 = {b: v for b, v, _ in integrate((2, 2, 2, 2), (2, 2, 2, 4), 12 * 16)}
    P4 = {b: v for b, v, _ in integrate((4, 4, 4, 4), (4, 4, 4, 8), 12 * 256)}
    D2 = {b: v for b, v, _ in integrate((2, 2, 2, 2), (4, 4, 4, 4), 6 * 16)}
    D4 = {b: v for b, v, _ in integrate((4, 4, 4, 4), (8, 8, 8, 8), 6 * 256)}
    print("## one doubling: n = 2 -> 4. Ratios P(4)/P(2), P(4)/P(2)^2, D(4)/D(2), D(4)/D(2)^2")
    print(f"{'beta':>5} {'P4/P2':>8} {'P4/P2^2':>9} {'D4/D2':>8} {'D4/D2^2':>9}")
    for b in sorted(set(P2) & set(P4) & set(D2) & set(D4)):
        if b == 0:
            continue
        def r(a, c):
            return a / c if abs(c) > 1e-12 else float('nan')
        print(f"{b:5.2f} {r(P4[b], P2[b]):8.3f} {r(P4[b], P2[b] ** 2):9.3f} {r(D4[b], D2[b]):8.3f} "
              f"{r(D4[b], D2[b] ** 2):9.3f}")


def P_LN(L, N):
    """P_L(N) = 2 log Z(L^3 x N) - log Z(L^3 x 2N) = int 12 L^3 N (e[L^3 x 2N] - e[L^3 x N])."""
    return {b: (v, e) for b, v, e in integrate((L, L, L, N), (L, L, L, 2 * N), 12 * L ** 3 * N)}


def laws():
    print("\n## the two laws a finite-size criterion needs")
    print("time contraction at fixed space: P_L(2N) <= 4 P_L(N)^2 once P_L(N) <= 1/4 (spectral, proved for finite spectra)")
    print("spatial extensivity: P_2L(N) / P_L(N), 8 if the excitations are local")
    P22, P24, P42, P44 = P_LN(2, 2), P_LN(2, 4), P_LN(4, 2), P_LN(4, 4)
    print(f"{'beta':>5} {'P2(2)':>8} {'P2(4)':>8} {'P4(2)':>8} {'P4(4)':>8} {'P2(4)/P2(2)^2':>14} {'P4(4)/P4(2)^2':>14} "
          f"{'P4(2)/P2(2)':>12}")
    for b in sorted(set(P22) & set(P24) & set(P42) & set(P44)):
        if b == 0:
            continue
        a, c, d, e = P22[b][0], P24[b][0], P42[b][0], P44[b][0]
        def r(x, y):
            return x / y if abs(y) > 1e-12 else float('nan')
        print(f"{b:5.2f} {a:8.4f} {c:8.4f} {d:8.4f} {e:8.4f} {r(c, a * a):14.3f} {r(e, d * d):14.3f} {r(d, a):12.3f}")
    print("errors (last beta):", {k: round(v[max(v)][1], 4) for k, v in
                                   (("P2(2)", P22), ("P2(4)", P24), ("P4(2)", P42), ("P4(4)", P44)) if v})


if __name__ == "__main__":
    main()
    laws()
