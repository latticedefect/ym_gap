"""Tables for halfturn_lab.py: where the time holonomy sits, torus by torus.

Columns: beta; <cos^2 theta> of the local Polyakov loop (Haar: 1/4); sqrt(V) <|Pbar|> (independent Haar sites:
sqrt(2/pi)/2 = 0.40); the mean folded angle theta' in units of pi (Haar: just below 1/2); the peak of the folded
density (bin centre, units of pi); the folded density at the bin holding pi/2 against Haar's 2/pi = 0.64.
"""
import glob
import json
import math
import os

here = os.path.dirname(os.path.abspath(__file__))
rows = {}
for f in glob.glob(os.path.join(here, "runs", "*.json")):
    r = json.load(open(f))
    rows.setdefault(tuple(r["L"]), []).append(r)
for L in sorted(rows, key=lambda t: (t[3], t[0])):
    print(f"\n## {L[0]}^3 x {L[3]} (V = {L[0]**3} spatial sites)\n")
    print("| beta | <cos^2> | ± | sqrt(V)<|P|> | ± | theta'/pi | peak/pi | density at pi/2 |")
    print("|---|---|---|---|---|---|---|---|")
    for r in sorted(rows[L], key=lambda r: r["beta"]):
        e = r["hist_edges"]
        h = r["hist_fold"]
        c = [(e[i] + e[i + 1]) / 2 for i in range(len(h))]
        k = max(range(len(h)), key=lambda i: h[i])
        mid = min(range(len(h)), key=lambda i: abs(c[i] - math.pi / 2))
        sv = math.sqrt(r["V"])
        print(f"| {r['beta']:.1f} | {r['cos2']:.3f} | {r['cos2_err']:.3f} | {sv*r['absP']:.2f} | {sv*r['absP_err']:.2f} "
              f"| {r['theta_fold']/math.pi:.3f} | {c[k]/math.pi:.2f} | {h[mid]:.2f} |")
