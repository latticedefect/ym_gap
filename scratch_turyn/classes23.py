# The three supersingular j's mod 23 (0, 1728 = 3, 19) as three coordinates of the QR code mod 23:
# find shift sets whose sums restrict to the unit vectors there (so the restriction is onto F_2^3).
import itertools
qr = {1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18}
pos = [0, 3, 19]
def shift(k): return [1 if ((j - k) % 23) in qr else 0 for j in range(23)]
S = [shift(k) for k in range(23)]
target = {(1,0,0): None, (0,1,0): None, (0,0,1): None}
for r in range(1, 4):
    for ks in itertools.combinations(range(23), r):
        v = tuple(sum(S[k][p] for k in ks) % 2 for p in pos)
        if v in target and target[v] is None:
            target[v] = ks
    if all(t is not None for t in target.values()): break
print(target)
