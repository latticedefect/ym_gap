"""swap_check.py: TorusTwist.xvortexDeficit_swap on the numbers of start_test.py (swap_check.out).

The swap says Phi of the torus (p_i, 1, 1; p_a) equals Phi of (p_a, 1, 1; p_i): the same torus cut along a or along i.
Here the two sides come from different kernels (the slice p_i x 1 x 1 at period p_a, the slice p_a x 1 x 1 at period
p_i), read from the spectra saved by start_test.py (start_test_main_spectra.npz, start_test_q8_211_spectra.npz).
"""
import numpy as np, itertools
def phi(lam0, lame, L):
    lmax = lam0[0]
    r0 = np.clip(lam0[1:] / lmax, 0, None); re = np.clip(lame / lmax, 0, None)
    se = np.sum(re ** float(L)); e0 = np.sum(r0 ** float(L))
    return se / (1 + e0 + se)
S = dict(np.load("start_test_main_spectra.npz")); S.update(np.load("start_test_q8_211_spectra.npz"))
get = lambda g, s, b: (S[f"{g}_{s}_b{b}_lam0"], S[f"{g}_{s}_b{b}_lame"])
worst = 0.0
for g, pairs in [("Z2", [("211", 1, "111", 2), ("411", 1, "111", 4), ("411", 2, "211", 4)]),
                 ("Z3", [("211", 1, "111", 2)]), ("Q8", [("211", 1, "111", 2)])]:
    for b in [0.1, 0.25, 0.5, 1.0, 2.0, 3.0, 4.0, 6.0, 8.0]:
        for (s1, L1, s2, L2) in pairs:
            a = phi(*get(g, s1, b), L1); c = phi(*get(g, s2, b), L2)
            rel = abs(a - c) / c
            worst = max(worst, rel)
            print(f"{g} beta {b}: Phi({s1[0]}x1x1; {L1}) = {a:.15e}   Phi({s2[0]}x1x1; {L2}) = {c:.15e}   rel diff {rel:.1e}")
print(f"worst relative difference {worst:.1e}")
