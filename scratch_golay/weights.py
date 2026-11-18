#!/usr/bin/env python3
"""scratch_golay/weights.py — the numbers of the concrete Golay code of YMGap/GolayCode.lean, by enumeration.

The matrix X is built exactly as the Lean `X` (Fin.cases: row 0 is 0 then eleven 1s; row 1 + i' is 1 then
1 + biplaneIncidence i' j', with biplaneIncidence i j = 1 iff j − i ∈ {1, 3, 4, 5, 9} mod 11). The code is the range of
encode m = (m | m X) over all 2^12 messages. Prints: the row weights of X, the number of ones in X, the weight
distribution of the code. Standard library only. Run from the ym_gap folder: /usr/bin/python3 scratch_golay/weights.py"""
from collections import Counter
from itertools import product

SQ = {1, 3, 4, 5, 9}
assert SQ == {(x * x) % 11 for x in range(1, 11)}            # the squares mod 11 (squareSet_eq_squares)


def biplane(i, j):
    return 1 if (j - i) % 11 in SQ else 0


def X(i, j):
    if i == 0:
        return 0 if j == 0 else 1
    if j == 0:
        return 1
    return (1 + biplane(i - 1, j - 1)) % 2


rows = [[X(i, j) for j in range(12)] for i in range(12)]
row_w = [sum(r) for r in rows]
ones = sum(row_w)
dist = Counter()
for m in product((0, 1), repeat=12):
    par = [sum(m[i] * rows[i][j] for i in range(12)) % 2 for j in range(12)]
    dist[sum(m) + sum(par)] += 1

print('X: 12 x 12 =', 12 * 12, 'entries; row weights', row_w, '; ones', ones, '; zeros', 144 - ones)
print('generator rows (I | X): weights', [1 + w for w in row_w])
print('codewords', sum(dist.values()), '; weight distribution', dict(sorted(dist.items())))
print('minimum nonzero weight', min(w for w in dist if w > 0))
