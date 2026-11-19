# Turyn's construction of the Golay code from two extended Hamming codes, against ym_gap's GolayCode.encode.
# Writes the relabelling sigma and the twelve basis sums for scratch_turyn -> YMGap/GolayTuryn.lean.
import itertools
F = GF(2)
H = [0, 240, 204, 195, 170, 165, 153, 150, 105, 102, 90, 85, 60, 51, 15, 255]   # E8Names.hammingWords
def bits8(n): return [ (n >> k) & 1 for k in range(8) ]
def mask8(b): return sum(int(b[k]) << k for k in range(8))
Hset = set(H)
# a second copy H' = H permuted, meeting H only in 0 and 255
found = None
for p in itertools.permutations(range(8)):
    Hp = set(mask8([bits8(w)[p[k]] for k in range(8)]) for w in H)
    if Hp & Hset == {0, 255}:
        found = (p, sorted(Hp)); break
p, Hp = found
print("perm for H':", p); print("H' =", Hp)
basisH = [255, 240, 204, 170]
# a basis of H' from its words
M = matrix(F, [bits8(w) for w in Hp]); Bp = [mask8(r) for r in M.row_space().basis()]
print("basis H' =", Bp)
def w24(u, v, w): return [F(x) for x in bits8(u) + bits8(v) + bits8(w)]
gens = [w24(a, 0, a) for a in basisH] + [w24(0, b, b) for b in basisH] + [w24(x, x, x) for x in Bp]
T = LinearCode(matrix(F, gens))
print("Turyn code:", T.length(), T.dimension(), T.minimum_distance())
# ym_gap's Golay: generator (I | X)
sq = {1, 3, 4, 5, 9}
def bip(i, j): return 1 if ((j - i) % 11) in sq else 0
X = matrix(F, 12, 12)
for i in range(12):
    for j in range(12):
        if i == 0: X[i, j] = 0 if j == 0 else 1
        else: X[i, j] = 1 if j == 0 else 1 + bip(i - 1, j - 1)
G = LinearCode(identity_matrix(F, 12).augment(X))
print("Golay:", G.length(), G.dimension(), G.minimum_distance())
ok, perm = T.is_permutation_equivalent(G, algorithm="verbose")
print("equivalent:", ok, perm)

# --- convention of GolayQR: new word at k = old word at sigma(k); find sigma from perm (1-indexed)
Gspace = G.vector_space() if False else None
Gset = set(tuple(c) for c in G)
def relabel(t, s): return tuple(t[s[k]] for k in range(24))
cands = []
pf = [perm(k + 1) - 1 for k in range(24)]
pinv = [0] * 24
for k in range(24): pinv[pf[k]] = k
for name, s in (("perm", pf), ("inverse", pinv)):
    if all(relabel(vector(F, g), s) in Gset for g in gens):
        cands.append((name, s))
print("sigma candidates:", [c[0] for c in cands])
name, sigma = cands[0]
print("sigma =", sigma)
# basis sums: encode(e_i) = relabel(sum_{k in K_i} gen_k)
Rg = matrix(F, [relabel(vector(F, g), sigma) for g in gens])
Ggen = identity_matrix(F, 12).augment(X)
K = []
for i in range(12):
    sol = Rg.solve_left(Ggen.row(i))
    K.append([k for k in range(12) if sol[k] == 1])
print("basisK =", K)
for i in range(12):
    assert sum((Rg.row(k) for k in K[i]), vector(F, 24)) == Ggen.row(i)
print("checked")
