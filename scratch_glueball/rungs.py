"""Plaquettes against the theta series on every rung we can enumerate (2026-11-23).

Tom: "prove it in lean for all levels and you'll find it ... it ties out". For each lattice with minimal norm m, at a
vertex: triangles are pairs of minimal vectors with r·s = m/2 (third side r − s minimal), squares pairs with r·s = 0.
A triangle's sum r + s has norm 3m, a square's diagonal norm 2m. The question: do the triangles fill the shell of
norm 3m, and how many squares share a diagonal?
"""
import itertools
from collections import Counter


def counts(name, vecs, scale, shell):
    """vecs: integer coordinates; scale: divide dot products by it; shell: {norm: count} of the lattice's theta
    series where known."""
    dot = lambda a, b: sum(x * y for x, y in zip(a, b)) // scale
    m = dot(vecs[0], vecs[0])
    dist = Counter(dot(vecs[0], s) for s in vecs)
    tri = [(r, s) for r, s in itertools.combinations(vecs, 2) if 2 * dot(r, s) == m]
    sq = [(r, s) for r, s in itertools.combinations(vecs, 2) if dot(r, s) == 0]
    add = lambda a, b: tuple(x + y for x, y in zip(a, b))
    tri_sums = Counter(add(r, s) for r, s in tri)
    sq_sums = Counter(add(r, s) for r, s in sq)
    print(f"{name}: {len(vecs)} minimal vectors of norm {m}; inner products with one: {dict(sorted(dist.items()))}")
    print(f"   triangles at a vertex {len(tri)} (sums distinct: {len(tri_sums) == len(tri)}); shell of norm {3 * m}:"
          f" {shell.get(3 * m, '?')}" + (f"  -> fills it: {len(tri_sums) == shell.get(3 * m)}" if 3 * m in shell else ""))
    fib = sorted(set(sq_sums.values()))
    print(f"   squares at a vertex {len(sq)}; diagonals {len(sq_sums)} (shell of norm {2 * m}: {shell.get(2 * m, '?')});"
          f" squares per diagonal {fib}")


# A2 (hexagonal, roots of norm 2), as vectors in the plane x + y + z = 0 of Z^3
A2 = [v for v in itertools.product((-1, 0, 1), repeat=3) if sum(v) == 0 and sum(x * x for x in v) == 2]
counts("A2", A2, 1, {2: 6, 4: 0, 6: 6, 8: 6})
# D4 (roots ±e_i ± e_j), theta 1 + 24q + 24q^2 + 96q^3 + 24q^4 + 144q^5 (norm 2n at q^n)
D4 = []
for i, j in itertools.combinations(range(4), 2):
    for a, b in itertools.product((1, -1), repeat=2):
        v = [0] * 4; v[i], v[j] = a, b; D4.append(tuple(v))
counts("D4", D4, 1, {2: 24, 4: 24, 6: 96, 8: 24})
# E8 (doubled coordinates), theta 1 + 240 sigma_3(n) q^n
E8 = []
for i, j in itertools.combinations(range(8), 2):
    for a, b in itertools.product((1, -1), repeat=2):
        v = [0] * 8; v[i], v[j] = 2 * a, 2 * b; E8.append(tuple(v))
for s in itertools.product((1, -1), repeat=8):
    if s.count(-1) % 2 == 0:
        E8.append(s)
sig = lambda k, n: sum(d ** k for d in range(1, n + 1) if n % d == 0)
counts("E8", E8, 4, {2 * n: 240 * sig(3, n) for n in range(1, 5)})
# E8 + E8 (rank 16), theta = E_8 = 1 + 480 sigma_7(n) q^n
E16 = [v + (0,) * 8 for v in E8] + [(0,) * 8 + v for v in E8]
counts("E8+E8", E16, 4, {2 * n: 480 * sig(7, n) for n in range(1, 5)})
# Leech (rank 24, minimal norm 4): not enumerated here; Conway–Sloane: inner products of a minimal vector with the
# 196560 are 4:1, 2:4600, 1:47104, 0:93150, -1:47104, -2:4600, -4:1; shells N(8) = 398034000, N(12) = 34417656000.
tri_leech = 196560 * 4600 // 2
sq_leech = 196560 * 93150 // 2
print(f"Leech (from Conway–Sloane's counts): triangles at a vertex {tri_leech}; shell of norm 12: 34417656000 -> fills"
      f" {tri_leech / 34417656000:.2%}; squares at a vertex {sq_leech}; shell of norm 8: 398034000")
