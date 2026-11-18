# scratch_golay/qr23.sage — the extended quadratic-residue code mod 23 against the Golay code of YMGap/GolayCode.lean.
#
# The QR code of length 23 is taken as the span over GF(2) of the 23 cyclic shifts of one indicator vector (of the
# nonzero squares Q mod 23, or of the nonsquares N, with or without 0); the one of dimension 12 whose parity
# extension has minimum distance 8 is used. The Golay code is the row space of (I | X), X exactly as the Lean `X`.
# Found here, and printed for the Lean: a permutation sigma of the 24 coordinates with g_k = ext(u)_{sigma(k)}
# carrying the extended QR code onto the Golay code, and for each Golay generator row encode(e_i) a set K_i of shifts
# whose sum maps to it. Everything found is checked again below by brute force over all 4096 words.
# Run from the ym_gap folder: sage scratch_golay/qr23.sage
import json, itertools
F = GF(2)
p = 23
Q = sorted(set((x * x) % p for x in range(1, p)))
N = sorted(set(range(1, p)) - set(Q))

def shift(S, k):
    v = [0] * p
    for s in S:
        v[(s + k) % p] = 1
    return v

def ext(v):                       # parity bit appended at index 23
    return list(v) + [sum(v) % 2]

choice = None
for name, S in [('Q', Q), ('Q0', [0] + Q), ('N', N), ('N0', [0] + N)]:
    M = matrix(F, [shift(S, k) for k in range(p)])
    r = M.rank()
    E = matrix(F, [ext(row) for row in M.rows()])
    C = LinearCode(E.row_space().basis_matrix())
    d = C.minimum_distance() if r > 0 else None
    print(name, 'rank', r, 'extended: dim', C.dimension(), 'min distance', d)
    if r == 12 and d == 8 and choice is None:
        choice = (name, S)
name, S = choice
print('using', name, S)

sq11 = {1, 3, 4, 5, 9}
def bip(i, j):
    return 1 if (j - i) % 11 in sq11 else 0
def X(i, j):
    if i == 0:
        return 0 if j == 0 else 1
    if j == 0:
        return 1
    return (1 + bip(i - 1, j - 1)) % 2
G = matrix(F, [[1 if j == i else 0 for j in range(12)] + [X(i, j) for j in range(12)] for i in range(12)])
Cg = LinearCode(G)
Eq = matrix(F, [ext(shift(S, k)) for k in range(p)])
Cq = LinearCode(Eq.row_space().basis_matrix())
ok, perm = Cq.is_permutation_equivalent(Cg, algorithm="verbose")
print('permutation equivalent:', ok)

def in_golay(w):                  # systematic: w is a codeword iff its right half is the parity of its left half
    m = w[:12]
    return all(sum(m[i] * X(i, j) for i in range(12)) % 2 == w[12 + j] for j in range(12))

qr_words = [list(v) for v in Cq]
cands = []
pl = [perm(k + 1) - 1 for k in range(24)]
inv = [0] * 24
for k in range(24):
    inv[pl[k]] = k
for sigma in (pl, inv):
    if all(in_golay([u[sigma[k]] for k in range(24)]) for u in qr_words):
        cands.append(sigma)
sigma = cands[0]
print('sigma (g_k = ext(u)_{sigma(k)}):', sigma)
assert sorted(sigma) == list(range(24))

shifts = matrix(F, [shift(S, k) for k in range(p)])
K = []
for i in range(12):
    r = list(G.row(i))
    u = [0] * 24
    for k in range(24):
        u[sigma[k]] = int(r[k])          # ext(u) = r ∘ sigma^{-1}
    w = vector(F, u[:23])
    assert sum(u[:23]) % 2 == u[23]
    c = shifts.solve_left(w)
    Ki = [k for k in range(p) if c[k] == 1]
    tot = [0] * p
    for k in Ki:
        tot = [(a + b) % 2 for a, b in zip(tot, shift(S, k))]
    assert tot == [int(x) for x in w]
    K.append(Ki)
print('K:', K)

# brute-force check over all 4096 words of both codes
gol = set()
for m in itertools.product((0, 1), repeat=12):
    par = [sum(m[i] * X(i, j) for i in range(12)) % 2 for j in range(12)]
    gol.add(tuple(list(m) + par))
img = set(tuple(u[sigma[k]] for k in range(24)) for u in qr_words)
print('Golay words', len(gol), 'QR words', len(qr_words), 'image equals Golay:', img == gol)
json.dump({'generator': name, 'S': [int(x) for x in S], 'Q': [int(x) for x in Q], 'sigma': [int(x) for x in sigma], 'K': [[int(x) for x in k] for k in K]}, open('scratch_golay/qr23.json', 'w'))
