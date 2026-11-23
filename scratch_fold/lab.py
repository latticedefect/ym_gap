"""The fold and the half-step on E8's nodes, projected down level by level (2026-11-23).

Tom, 2026-11-23: "if you apply the fold wick rotation at the half step down compressing the e8 nodes can you see if
it opens up a gap or what the defect is"; "remember we project down through this stuff fractually".

1. The walk on the 240 roots (edges at inner product 1, 56 neighbours): its spectrum.
2. The golden fold (H4Fold.fold, Moxness eq. (1)), iterated: the part off the H4 slice against the part on it, step by
   step; which E8 edges survive as 600-cell edges on the slice.
3. The half-step 1 + i on each pair of coordinates (HalfStepClock.halfStep_eq): its eigenvalues, the classes of E8
   modulo its image, and the walk on the classes.
4. The theta series as a partition function, Z(t) = Θ_E8(it) = Σ_x e^{−π t |x|²}: its doubling defect
   D(t) = 2 log Z(t) − log Z(2t), level by level down the half-steps, and at the fixed points of the Wick fold.
"""
import itertools
import math

import numpy as np

phi = (1 + 5 ** 0.5) / 2
vphi = phi - 1      # ϕ = 1/φ

# E8 roots, true coordinates
R = []
for i, j in itertools.combinations(range(8), 2):
    for a, b in itertools.product((1, -1), repeat=2):
        v = [0.0] * 8; v[i], v[j] = a, b; R.append(v)
for s in itertools.product((0.5, -0.5), repeat=8):
    if sum(x < 0 for x in s) % 2 == 0:
        R.append(list(s))
R = np.array(R)
G = R @ R.T
A = (np.abs(G - 1) < 1e-9).astype(float)
ev = np.sort(np.linalg.eigvalsh(A))[::-1]
vals, counts = np.unique(np.round(ev, 6), return_counts=True)
print("== 1. the walk on E8's 240 nodes (56 neighbours) ==")
print("   spectrum:", ", ".join(f"{v:g}^{c}" for v, c in sorted(zip(vals, counts), reverse=True)))
print(f"   gap of the walk: 1 − 28/56 = {1 - 28 / 56:.3f} (second eigenvalue 28)")

# 2. the fold
F = np.array([[phi, 0, 0, 0, vphi ** 2, 0, 0, 0], [0, vphi, 1, 0, 0, -vphi, 1, 0], [0, 1, 0, vphi, 0, 1, 0, -vphi],
              [0, 0, vphi, 1, 0, 0, -vphi, 1], [vphi ** 2, 0, 0, 0, phi, 0, 0, 0], [0, -vphi, 1, 0, 0, vphi, 1, 0],
              [0, 1, 0, -vphi, 0, 1, 0, vphi], [0, 0, -vphi, 1, 0, 0, vphi, 1]])
w, V = np.linalg.eigh(F)
print("\n== 2. the golden fold, iterated (projecting down) ==")
print("   eigenvalues of the fold:", ", ".join(f"{x:.4f}" for x in sorted(w)))
top = V[:, np.abs(np.abs(w) - 2) < 1e-6]          # the ±2 block: the vectors (u, u) (fold_eigen)
bot = V[:, np.abs(np.abs(w) - 2 * vphi) < 1e-6]   # the ±2ϕ block: the vectors (w, −w), the twin
X = R.copy()
prev = None
for n in range(7):
    par = np.sum((X @ top) ** 2); perp = np.sum((X @ bot) ** 2)
    r = perp / par
    print(f"   step {n}: Σ|off the block|² / Σ|on it|² = {r:.6e}" + (f"   ratio to step {n - 1}: {r / prev:.6f}" if prev else ""))
    prev = r
    X = X @ F.T / 2
print(f"   the off-block part shrinks by ϕ² = {vphi ** 2:.6f} in square length (ϕ in length) per fold: the fold has a gap")
on = np.round(np.sum((R @ top) ** 2, axis=1), 6)
print("   the 240 nodes under the iterated fold:", {f"keep {x:g} of 2": int(np.sum(on == x)) for x in sorted(set(on))},
      "— 24 lie in the twin and are annihilated, 24 lie in the block and survive whole, 192 keep half their square length")
# Moxness's projection: the rows 1–4, onto two 600-cells
H = R @ F[:4].T
hn = np.round(np.sum(H ** 2, axis=1), 6)
hs = sorted(set(hn))
print("   Moxness's projection (rows 1–4): shells", [f"{x:.4f}" for x in hs], "counts", [int(np.sum(hn == x)) for x in hs],
      f", ratio of radii {math.sqrt(hs[1] / hs[0]):.6f} = φ")
Hn = H / np.linalg.norm(H, axis=1, keepdims=True)
C = Hn @ Hn.T
kept = 0
cross = 0
for i in range(240):
    same = [j for j in range(240) if j != i and hn[j] == hn[i]]
    cmax = max(C[i, j] for j in same)
    nn = {j for j in same if abs(C[i, j] - cmax) < 1e-6}
    nb = set(np.nonzero(A[i])[0])
    kept += len(nb & nn)
    cross += sum(1 for j in nb if hn[j] != hn[i])
print(f"   each projected node has {len(nn)} nearest neighbours on its 600-cell; E8 edges that are 600-cell edges:"
      f" {kept // 2}; E8 edges between the two 600-cells: {cross // 2}; the rest of the 6720 become longer chords")

# 3. the half-step
M = np.zeros((8, 8))
for k in range(4):
    M[2 * k, 2 * k], M[2 * k, 2 * k + 1], M[2 * k + 1, 2 * k], M[2 * k + 1, 2 * k + 1] = 1, -1, 1, 1
mw = np.linalg.eigvals(M)
print("\n== 3. the half-step 1 + i on each pair ==")
print("   |eigenvalues|:", sorted(set(np.round(np.abs(mw), 6))), " — the same √2 in every direction: a similarity")
img = R @ M.T
print("   images of the roots: square lengths", sorted(set(np.round(np.sum(img ** 2, axis=1), 6))),
      "(each root goes to the diagonal of 7 squares)")
Minv = np.linalg.inv(M)
def cls(x):
    y = Minv @ x                                 # x ≡ y mod M·E8 when M⁻¹(x − y) ∈ E8
    return y
def inE8(y):
    d = 2 * y
    if np.max(np.abs(d - np.round(d))) > 1e-9: return False
    d = np.round(d).astype(int)
    if not (np.all(d % 2 == 0) or np.all(d % 2 == 1)): return False
    return int(d.sum()) % 4 == 0
classes = []
lab = [-1] * 240
for i in range(240):
    for c, rep in enumerate(classes):
        if inE8(Minv @ (R[i] - rep)):
            lab[i] = c; break
    else:
        classes.append(R[i]); lab[i] = len(classes) - 1
k = len(classes)
Q = np.zeros((k, k))
for i in range(240):
    for j in np.nonzero(A[i])[0]:
        Q[lab[i], lab[j]] += 1
sizes = np.bincount(lab)
Qn = Q / sizes[:, None]
qv = np.sort(np.real(np.linalg.eigvals(Qn)))[::-1]
equit = all(len(set(np.round([sum(A[i, j] for j in range(240) if lab[j] == b) for i in range(240) if lab[i] == a], 6))) == 1
            for a in range(k) for b in range(k))
print(f"   the 240 roots fall into {k} classes modulo the half-step's image, sizes {sorted(set(sizes))};"
      f" the partition is equitable: {equit}")
print("   walk on the classes:", ", ".join(f"{x:.3f}" for x in qv), f"; normalised second {qv[1] / qv[0]:.3f}"
      " (the E8 walk's is 0.500)")

# 4. the theta series as a partition function
def sigma3(n): return sum(d ** 3 for d in range(1, n + 1) if n % d == 0)
def Z(t, N=60): return 1 + 240 * sum(sigma3(n) * math.exp(-2 * math.pi * n * t) for n in range(1, N))
def D(t): return 2 * math.log(Z(t)) - math.log(Z(2 * t))
print("\n== 4. the theta series as a partition function, Z(t) = Θ_E8(it) ==")
print(f"   modular check Z(1/t) = t⁴ Z(t) at t = 1.7: {Z(1 / 1.7):.6f} vs {1.7 ** 4 * Z(1.7):.6f}")
print(f"   the gap: Z(t) − 1 ≈ 240 e^(−2πt), energy 2π (the shell of norm 2)")
for name, t in [("the Wick fold's fixed point t = 1 (τ = i)", 1.0), ("the half-step's fixed point t = 1/√2 (2t = 1/t)", 2 ** -0.5)]:
    print(f"   D at {name}: {D(t):.6f}")
print("   down the half-steps (level k: the lattice scaled by 2^(-k/2), so t → 2^(-k) t at fixed physical t = 1):")
for kk in range(0, 7):
    t = 2.0 ** (-kk)
    print(f"     level {kk}: D = {D(t):10.4f}   (−4 log t + 4 log 2 = {-4 * math.log(t) + 4 * math.log(2):.4f} at small t)")
print("   at each level's own period, t = 1, D is the same number: the defect does not fold away.")
