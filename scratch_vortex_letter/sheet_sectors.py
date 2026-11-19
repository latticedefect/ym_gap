"""Sector spectra of the untwisted and twisted kernels along the sheet (exact Z2, slice (i, a) of n_i x N).

Both kernels commute with the slice's centre symmetries: Ui (flip the i-links at x_i = 0, every a) and Ua (flip the
a-links at x_a = 0, every i).  Split into sectors (e_i, e_a) and compare the top eigenvalues and the excited weights.
"""
import numpy as np, sys, math
exec(open('sheet_spectra.py').read().split("def main")[0])
def sectors(ni, N, beta):
    T, Tk = build(ni, N, beta)
    sites = [(x, t) for x in range(ni) for t in range(N)]
    links = [(s, mu) for s in sites for mu in range(2)]
    nL = len(links)
    mi = sum(1 << k for k, (s, mu) in enumerate(links) if mu == 0 and s[0] == 0)
    ma = sum(1 << k for k, (s, mu) in enumerate(links) if mu == 1 and s[1] == 0)
    st = np.arange(1 << nL)
    out = {}
    for ei in (0, 1):
        for ea in (0, 1):
            # projector onto the sector: average over the group {1, Ui, Ua, UiUa} with characters
            P = np.zeros((len(st), len(st)))
            for gi in (0, 1):
                for ga in (0, 1):
                    m = (mi if gi else 0) ^ (ma if ga else 0)
                    c = ((-1) ** (ei * gi)) * ((-1) ** (ea * ga))
                    P[st, st ^ m] += c / 4
            for name, A in (("T", T), ("T1", Tk)):
                M = P @ A @ P
                ev = np.sort(np.clip(np.linalg.eigvalsh((M + M.T) / 2), 0, None))[::-1]
                ev = ev[ev > 1e-14 * max(1e-300, ev[0])]
                out[(name, ei, ea)] = ev
    return out
for (ni, N) in [(2, 2), (2, 3)]:
    for beta in [0.2, 0.5, 1.0]:
        out = sectors(ni, N, beta)
        top = max(out[("T", 0, 0)][0], 1e-300)
        print(f"{ni}x{N} beta={beta}: top eigenvalue per sector (normalised by T's vacuum), and dims")
        for name in ("T", "T1"):
            row = []
            for ei in (0, 1):
                for ea in (0, 1):
                    ev = out[(name, ei, ea)]
                    row.append(f"({ei}{ea}) {ev[0]/top:.6f} n={len(ev)}")
            print(f"   {name:3s} " + "  ".join(row))
        # compare the full sector spectra of T1 against T, sector by sector, after the best permutation of sectors
        for ei in (0, 1):
            for ea in (0, 1):
                a = out[("T1", ei, ea)] / top
                for fi in (0, 1):
                    for fa in (0, 1):
                        b = out[("T", fi, fa)] / top
                        if len(a) == len(b) and np.allclose(np.sort(a), np.sort(b), rtol=1e-8, atol=1e-12):
                            print(f"   T1 sector ({ei}{ea}) has exactly the spectrum of T sector ({fi}{fa})")
        sys.stdout.flush()
