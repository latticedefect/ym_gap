"""Transverse growth of the time doubling defect (OpeningTrace.lean, the input TransverseGrowth).

D(N, w) = 2 log Z(N, w) - log Z(2N, w): the time defect at time period N, spatial side w.
TransverseGrowth with constant c: D(N, 2w) <= c * D(N, w)  (c = 2^(#spatial directions) is the extensive value).

Part 1: the exact Z2 gauge tori of ../scratch_small_torus (slice 2x2 -> 4x4, two spatial directions, c = 4).
Part 2: the 2D Ising model on N x w tori, exact transfer matrix (one spatial direction, c = 2).
Run: python3 transverse_growth_2026_11_17.py  (numpy only).
"""
import json, itertools, math, os
import numpy as np

here = os.path.dirname(os.path.abspath(__file__))
print("Part 1: Z2 gauge, 3D, slice 2x2 -> 4x4; ratio D(N,4x4)/D(N,2x2), extensive value 4")
rows = json.load(open(os.path.join(here, "../scratch_small_torus/_out/doubling_defect_z2.json")))["rows"]
worst1 = 0.0
for r in rows:
    rat = [r["p44"][k] / r["p22"][k] for k in range(2)]
    worst1 = max(worst1, *rat)
    print(f"  beta {r['beta']:.2f}: N=1 {rat[0]:.4f}  N=2 {rat[1]:.4f}   time defect at the box 2^3 (N=2, 2x2): {r['p22'][1]:.3e}")
print(f"  largest ratio {worst1:.4f} (<= 4: {worst1 <= 4})")

def ising_eigs(beta, w):
    states = np.array(list(itertools.product([-1, 1], repeat=w)))
    intra = beta * np.sum(states * np.roll(states, 1, axis=1), axis=1)  # spatial bonds, periodic
    inter = beta * states @ states.T                                      # time bonds
    T = np.exp(inter + 0.5 * intra[:, None] + 0.5 * intra[None, :])
    ev = np.linalg.eigvalsh(T)
    return ev[::-1]

def logZ(ev, N):
    lam0 = ev[0]
    return N * math.log(lam0) + math.log(np.sum((ev / lam0) ** N))

print("\nPart 2: 2D Ising, beta_c = 0.4407; max over N in 1..32 of D(N,2w)/(2 D(N,w)) (Sub with c=2 iff <= 1)")
for beta in [0.1, 0.2, 0.3, 0.4, 0.44, 0.5, 0.6, 0.8]:
    line = []
    for w in [2, 3, 4, 5, 6]:
        e1, e2 = ising_eigs(beta, w), ising_eigs(beta, 2 * w)
        worst = 0.0; argN = None
        for N in range(1, 33):
            d1 = 2 * logZ(e1, N) - logZ(e1, 2 * N)
            d2 = 2 * logZ(e2, N) - logZ(e2, 2 * N)
            if d1 > 1e-13:
                q = d2 / (2 * d1)
                if q > worst: worst, argN = q, N
        line.append(f"w={w}->{2*w}: {worst:.3f} (N={argN})")
    print(f"  beta {beta:.2f}: " + "; ".join(line))

print("\nPart 3: 2D Ising along a fixed aspect ratio N = t*w (the only boxes the reduction uses);"
      " D(N,2w)/(2 D(N,w)), and D(N,w) itself")
for beta in [0.2, 0.3, 0.4, 0.44, 0.5, 0.6]:
    for t in [1, 2, 4]:
        cells = []
        for w in [2, 3, 4, 5, 6]:
            e1, e2 = ising_eigs(beta, w), ising_eigs(beta, 2 * w)
            N = t * w
            d1 = 2 * logZ(e1, N) - logZ(e1, 2 * N)
            d2 = 2 * logZ(e2, N) - logZ(e2, 2 * N)
            cells.append(f"w={w}: {d2/(2*d1):.3f} [D={d1:.2e}]")
        print(f"  beta {beta:.2f} t={t}: " + "; ".join(cells))
