"""The ladder value of a trace, on the exact Z2 tori (2026-11-17).

Receipt for YMGap/TraceLadder.lean. No new spectra: it reads the doubling defects p(n) of
scratch_small_torus/_out/doubling_defect_z2.json (doubling_defect_2026_11_17.sage) and prints

    s(n) = Z(n)^2 / O(n) = 2 / (1 - exp(-p(n))),

the ladder value of the trace at the time period n, for each slice and coupling.

Controls, printed first:
  (A) for k equal eigenvalues s = 2k/(k-1), in exact arithmetic, at several periods;
  (B) for two eigenvalues s = (x+y)^2/(xy) (KerrOrbits.ladder), against the definition;
  (C) the three scale factors (x, 1-x, x^2+y^2-x)/y: their sum is Hartnoll and Yang's g, their pair sum is 1,
      and g^2 is the ladder value of the three;
  (D) the point of three numbers: (a/(a+b), sqrt(ab+ac+bc)/(a+b)) has scale factors proportional to (a, b, c).

Run from this folder:  python3 trace_ladder_2026_11_17.py
Writes _out_trace_ladder.txt and _out_trace_ladder.json.
"""
import json
import math
import os
import random
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, "..", "scratch_small_torus", "_out", "doubling_defect_z2.json")
lines = []


def out(s=""):
    print(s)
    lines.append(s)


def ladder_of(lams, n):
    """s(n) = Z(n)^2 / O(n), O = (Z(n)^2 - Z(2n))/2, for exact eigenvalues."""
    Z = sum(l ** n for l in lams)
    Z2 = sum(l ** (2 * n) for l in lams)
    return Z * Z / ((Z * Z - Z2) / 2)


ok = True

# (A) k equal eigenvalues
for k in (2, 3, 4, 8, 27):
    for n in (1, 2, 5):
        ok &= ladder_of([F(3, 7)] * k, n) == F(2 * k, k - 1)
out(f"(A) k equal eigenvalues give 2k/(k-1) exactly (k = 2, 3, 4, 8, 27; n = 1, 2, 5): {ok}")
out("    values: " + ", ".join(f"k={k}: {F(2 * k, k - 1)}" for k in (2, 3, 4, 8, 27)))

# (B) two eigenvalues
okB = True
for x, y in ((F(5, 3), F(2, 7)), (F(1), F(1)), (F(9), F(1, 9))):
    for n in (1, 2, 3):
        a, b = x ** n, y ** n
        okB &= ladder_of([x, y], n) == (a + b) ** 2 / (a * b)
ok &= okB
out(f"(B) two eigenvalues: s = (x+y)^2/(xy), exactly: {okB}")

# (C) the three scale factors of a point of the half-plane
random.seed(20261117)
worst = 0.0
for _ in range(2000):
    x = random.uniform(-3, 3)
    y = random.uniform(0.1, 5)
    f = (x / y, (1 - x) / y, (x * x + y * y - x) / y)
    g = (x * x - x + 1 + y * y) / y
    pair = f[0] * f[1] + f[0] * f[2] + f[1] * f[2]
    worst = max(worst, abs(sum(f) - g), abs(pair - 1), abs(g * g - sum(f) ** 2 / pair) / (1 + g * g))
okC = worst < 1e-9
ok &= okC
out(f"(C) scale factors (x, 1-x, x^2+y^2-x)/y: sum = g, pair sum = 1, g^2 = Z^2/O; largest error {worst:.2e}: {okC}")

# (D) the point of three numbers
worst = 0.0
for _ in range(2000):
    a, b, c = (random.uniform(0.01, 4) for _ in range(3))
    P = a * b + a * c + b * c
    x, y = a / (a + b), math.sqrt(P) / (a + b)
    f = (x / y, (1 - x) / y, (x * x + y * y - x) / y)
    r = math.sqrt(P)
    worst = max(worst, abs(f[0] - a / r), abs(f[1] - b / r), abs(f[2] - c / r))
okD = worst < 1e-9
ok &= okD
out(f"(D) the point (a/(a+b), sqrt(P)/(a+b)) has scale factors (a, b, c)/sqrt(P); largest error {worst:.2e}: {okD}")
out()

# The exact Z2 tori
rows = json.load(open(SRC))["rows"]
s = lambda p: 2.0 / (1.0 - math.exp(-p))
fmt = lambda v: f"{v:10.3f}" if v < 1e5 else f"{v:10.2e}"
out("ladder value of the trace, s(n) = 2/(1 - exp(-p(n))); the edge is 4; four equal states give 8/3 = 2.6667")
out("source: scratch_small_torus/_out/doubling_defect_z2.json (isotropic Z2 gauge theory, slices 2x2, 3x3, 4x4)")
out("  beta |  2x2: n=1        n=2        n=4 |  3x3: n=1        n=2        n=4 |  4x4: n=1        n=2")
table = []
for r in rows:
    cells = []
    rec = {"beta": r["beta"]}
    for key in ("p22", "p33", "p44"):
        vals = [s(p) for p in r[key]]
        rec[key.replace("p", "s")] = vals
        cells.append(" ".join(fmt(v) for v in vals))
    table.append(rec)
    out(f"  {r['beta']:.2f} | " + " | ".join(cells))
out()
out("first period at which the trace is beyond the edge (s > 4), by slice; '-' if none of the periods computed")
for r in table:
    marks = []
    for key, periods in (("s22", (1, 2, 4)), ("s33", (1, 2, 4)), ("s44", (1, 2))):
        hit = [n for n, v in zip(periods, r[key]) if v > 4]
        marks.append(str(hit[0]) if hit else "-")
    out(f"  {r['beta']:.2f} |  2x2: {marks[0]}   3x3: {marks[1]}   4x4: {marks[2]}")
out()
out(f"all controls pass: {ok}")

with open(os.path.join(HERE, "_out_trace_ladder.txt"), "w") as fh:
    fh.write("\n".join(lines) + "\n")
with open(os.path.join(HERE, "_out_trace_ladder.json"), "w") as fh:
    json.dump({"rows": table, "controls_pass": bool(ok)}, fh, indent=1)
