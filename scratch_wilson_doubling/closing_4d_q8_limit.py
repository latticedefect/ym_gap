"""The filled-plane closing in four dimensions, for Q8, in the limit beta -> infinity.

As beta -> infinity the Wilson law concentrates on the configurations of zero energy: all plaquettes 1 (untwisted) or,
for the twisted action E_1 (the sheet V of the plane (i, t) multiplied by z = -1), all plaquettes 1 except those of V,
which are -1. On a connected lattice the zero-energy configurations are counted by gauge orbits times holonomies:
N_flat = |G|^(V-1) * #{(h_0, h_1, h_2, h_3) pairwise commuting},
N_tw   = |G|^(V-1) * #{(h_0, .., h_3): [h_i, h_t] = z, all other pairs commuting}   (i = 0, t = 3).
On the untwisted ones the filled loop W = (1/2) Re tr(Q P Q^-1 P^-1) = 1; on the twisted ones the commutator of the two
winding loops is the product of the plaquettes of the plane, which contains one plaquette of V: W = -1.
So, with r = N_tw / N_flat:
  E[1 - F0]          -> (1 - r)/2,
  E[(1 - F0) W_fill] -> (E[W] - E[O_1 W])/2 -> (1 + r)/2,
and the closing |E[(1 - F0) W]| <= E[1 - F0] fails in the limit as soon as r > 0.
"""
import itertools

ELEMS = []
for s in (1, -1):
    for axis in range(4):
        v = [0, 0, 0, 0]
        v[axis] = s
        ELEMS.append(tuple(v))


def qmul(p, q):
    a1, b1, c1, d1 = p
    a2, b2, c2, d2 = q
    return (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2,
            a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2,
            a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2,
            a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2)


def inv(p):
    return (p[0], -p[1], -p[2], -p[3])


def comm(p, q):
    return qmul(qmul(qmul(p, q), inv(p)), inv(q))


ONE = (1, 0, 0, 0)
Z = (-1, 0, 0, 0)

n_flat = 0
n_tw = 0
for h in itertools.product(ELEMS, repeat=4):
    pairs_ok_flat = all(comm(h[a], h[b]) == ONE for a in range(4) for b in range(a + 1, 4))
    if pairs_ok_flat:
        n_flat += 1
    ok_tw = True
    for a in range(4):
        for b in range(a + 1, 4):
            want = Z if (a, b) == (0, 3) else ONE
            if comm(h[a], h[b]) != want:
                ok_tw = False
    if ok_tw:
        n_tw += 1
r = n_tw / n_flat
print(f"commuting 4-tuples N_flat = {n_flat}, twisted 4-tuples N_tw = {n_tw}, r = {r:.6f}")
print(f"limit beta -> inf: E[1 - F0] -> {(1 - r) / 2:.6f}, E[(1 - F0) W_fill] -> {(1 + r) / 2:.6f}, "
      f"ratio -> {(1 + r) / (1 - r):.6f}: closing {'FAILS' if r > 0 else 'holds'}")
