"""Does positivity with two commuting symmetries force the Fano line inequality p00 p11 >= p01 p10?

(a) random positive matrices commuting with two commuting involutions (built sector by sector);
(b) T = D K D with K a positive group convolution on (Z2)^n and D invariant under both flips (the gauge-theory shape).
p_e = tr(P_e T^L).  Count violations at L = 1..4.
"""
import numpy as np
rng = np.random.default_rng(3)
def walsh(v):
    v = v.copy(); h = 1; n = len(v)
    while h < n:
        for i in range(0, n, 2 * h):
            a = v[i:i+h].copy(); c = v[i+h:i+2*h].copy(); v[i:i+h] = a + c; v[i+h:i+2*h] = a - c
        h *= 2
    return v
# (a): sector by sector random PSD blocks
cnt = np.zeros(4, int)
for t in range(2000):
    ev = {e: np.abs(rng.normal(size=rng.integers(1, 5))) * rng.uniform(0.1, 1.0) for e in ((0,0),(0,1),(1,0),(1,1))}
    for L in range(1, 5):
        p = {e: np.sum(v ** L) for e, v in ev.items()}
        if p[(0,0)] * p[(1,1)] < p[(0,1)] * p[(1,0)] - 1e-15: cnt[L-1] += 1
print("(a) random sector spectra, 2000 draws: violations at L=1..4:", cnt.tolist())
# (b): convolution kernels with invariant diagonal
nb = 6; S = np.arange(1 << nb); X = np.bitwise_xor.outer(S, S)
mi, ma = 0b000011, 0b001100
cnt = np.zeros(4, int)
for t in range(1000):
    kh = rng.exponential(size=1 << nb) * np.exp(-rng.uniform(0, 3) * rng.random(1 << nb))
    k = walsh(kh) / (1 << nb); K = k[X]
    # D invariant under both flips: a function of the orbit of {x, x^mi, x^ma, x^mi^ma}
    base = rng.normal(size=1 << nb); D = np.exp(0.25 * (base + base[S ^ mi] + base[S ^ ma] + base[S ^ mi ^ ma]))
    T = D[:, None] * K * D[None, :]
    w, V = np.linalg.eigh(T); w = np.clip(w, 0, None)
    tr = {}
    for gi in (0, 1):
        for ga in (0, 1):
            m = (mi if gi else 0) ^ (ma if ga else 0)
            tr[(gi, ga)] = np.einsum('ij,ij->j', V, V[S ^ m, :])
    for L in range(1, 5):
        t_ = {g: np.sum(d * w ** L) for g, d in tr.items()}
        lhs = t_[(1,1)] * t_[(0,0)] - t_[(1,0)] * t_[(0,1)]
        if lhs < -1e-12 * abs(t_[(0,0)]) ** 2: cnt[L-1] += 1
print("(b) T = D K D, K a positive convolution, D invariant, 1000 draws: violations at L=1..4:", cnt.tolist())
