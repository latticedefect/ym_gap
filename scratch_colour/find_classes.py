"""The half-step classes of E8 and their colours (2026-11-24). Lab for YMGap/ColourClasses.lean.

E8's 240 roots in doubled coordinates u = 2v (E8Names.rows: (±1)^8 with an even number of minus signs... as listed,
and ±2e_i ± 2e_j). The half-step hs(a, b) = (a − b, a + b) on each pair (FoldCycle.hs). Classes: E8 / hs(E8) = F2^4.
A functional v ↦ <f, v> mod 2 kills hs(E8) iff f ∈ hs(E8); four such f independent mod 2E8 give the class map.
"""
import itertools, sys
import numpy as np

R = []
for i, j in itertools.combinations(range(8), 2):
    for a, b in itertools.product((2, -2), repeat=2):
        u = [0]*8; u[i], u[j] = a, b; R.append(tuple(u))
for s in itertools.product((1, -1), repeat=8):
    if sum(x < 0 for x in s) % 2 == 0:
        R.append(tuple(s))
R = np.array(R)
assert len(R) == 240
def hs(u):
    u = np.asarray(u); w = u.copy()
    for k in range(4):
        a, b = u[2*k], u[2*k+1]; w[2*k], w[2*k+1] = a - b, a + b
    return w
# candidate f's: hs of roots (doubled coords); <f, v> = <F, U>/4 with F = hs(u_root) doubled, U doubled root
H = np.array([hs(u) for u in R])
def bits(F, U):
    ip = int(np.dot(F, U))
    assert ip % 4 == 0, (F, U, ip)
    return (ip // 4) % 2
# choose 4 F's greedily giving independent bit-vectors over the 240 roots
chosen = []; vecs = []
def rank2(M):
    M = [list(r) for r in M]; r = 0
    for c in range(len(M[0]) if M else 0):
        piv = next((i for i in range(r, len(M)) if M[i][c]), None)
        if piv is None: continue
        M[r], M[piv] = M[piv], M[r]
        for i in range(len(M)):
            if i != r and M[i][c]: M[i] = [(x ^ y) for x, y in zip(M[i], M[r])]
        r += 1
    return r
for F in H:
    v = [bits(F, U) for U in R]
    if rank2(vecs + [v]) > len(vecs):
        chosen.append(F); vecs.append(v)
    if len(chosen) == 4: break
print("functionals (doubled coords):", [list(map(int, F)) for F in chosen])
cls = [tuple(bits(F, U) for F in chosen) for U in R]
from collections import Counter
cnt = Counter(cls)
print("classes:", len(cnt), "sizes:", sorted(cnt.values()), "zero class:", cnt.get((0,0,0,0), 0))
# the half-step image is in the zero class
print("hs(roots) all in the zero class:", all(tuple(bits(F, hs(U)) for F in chosen) == (0,0,0,0) for U in R))
# simpler functionals? search small integer F in hs(E8) with entries in {0, ±2}: try F = hs of D8 roots only
