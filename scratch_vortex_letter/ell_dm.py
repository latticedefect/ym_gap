"""d_m (the exchange through l) and d_i, d_a by matrix powers, for every torus of ell_exchange.py (ell_dm.out)."""
import math, sys
src = open("ell_kappa.py").read().split("\ndef main():")[0]
exec(src)
Ls = [1, 2, 3, 4]
runs = [("Z2", per3, [0.1, 0.2, 0.3, 0.44, 0.6, 1.0]) for per3 in
        [(1, 1, 1), (2, 1, 1), (1, 2, 1), (1, 1, 2), (2, 2, 1), (2, 1, 2), (1, 2, 2)]]
runs += [("Q8", (1, 1, 1), [0.3, 1.0, 2.0, 4.0]), ("2T", (1, 1, 1), [0.3, 1.0, 2.0, 4.0])]
summary = {}
for (gname, per3, betas) in runs:
    for beta in betas:
        T, T1, U = slice_kernels(gname, per3, beta, reduce=(gname == "2T"))
        Z = sector_Z_pow(T, T1, U, Ls)
        cells = []
        for L in Ls:
            lr = {p: math.log(Z[(p, L)] / Z[(ZERO, L)]) for p in SECT}
            dc = {c: lr[add(SHEET, v)] - lr[SHEET] - lr[v] for c, v in COL.items()}
            cells.append(f"L={L} d_i {dc['i']:+.2e} d_a {dc['a']:+.2e} d_m {dc['m']:+.2e}")
            s = summary.setdefault(gname, {"m": [], "ia": []})
            s["m"].append(dc["m"]); s["ia"] += [dc["i"], dc["a"]]
        print(f"{gname} {per3} beta={beta}: " + " | ".join(cells)); sys.stdout.flush()
for g, s in summary.items():
    print(f"{g}: d_m in [{min(s['m']):+.2e}, {max(s['m']):+.2e}], max |d_m| {max(abs(x) for x in s['m']):.1e}; "
          f"d_i, d_a in [{min(s['ia']):+.2e}, {max(s['ia']):+.2e}]")
