"""The packed holes against the lattice glueball spectrum (2026-11-23).

Tom, 2026-11-23: "the lattice is packing of kerr black hole the most irreducibel object"; "they shirnk and show by
dimenions not size"; "they self assmeble"; "so they must all be transfering enregy prefectly to form a gluball";
"we know how many plaquettes are within e8"; "yes" (to: test it numerically against the lattice glueball spectrum).

Part 1, E8's own plaquettes (the record does not set them up: ProjectedAreas, "What is not here"). From the 240
roots: at a vertex, the pairs of roots with inner product 1 close triangles (r - s is a root), and those with inner
product 0 close squares. Each is checked against the theta series 1 + 240q + 2160q^2 + 6720q^3 + ...: r + s has norm
6 for a triangle and norm 4 for a square.

Part 2, mass ratios. The rules are fixed here from the record's formulas, before the comparison. Two near-misses were
seen while reading the tables (SU(2) 2++/0++ = 1.4147 against sqrt 2, and log 15/log 7 = 1.392 against SU(3)), so
every rule is scored and the score is set against random rules of the same size (the look-elsewhere baseline).
  R1  m ∝ touch(D) = ½ log(D − 1), the rungs D = 8, 16, 24, 32 (E8, E8², Leech, rank 32), 0++ at D = 8
      (rh-lean RungsTouch; "the decay rate is the Wick distance", LadderGap).
  R1' the same from D = 4 (D4): D = 4, 8, 16, 24, 32.
  R2  m ∝ touch(D)², the gap as the square of the Wick distance (LadderGap.tree_gap_scaling), D = 8, 16, 24, 32.
  R3  m ∝ the radius of the E8 shells, sqrt(n) for the shells of norm 2n, n = 1..5 (the theta series).
  R4  m ∝ the energy −log λ_j of the 600-cell's nearest-neighbour step on spin j, λ_j = sin((2j+1)π/5)/((2j+1) sin(π/5)),
      j = 1/2, 1, 3/2 (the 12 neighbours at angle π/5; per link, not a bound state).
A rule's predictions are its ratios to its first value. A prediction matches a state when it lies within 2σ of the
state's ratio to 0++ (σ propagated from both masses), or within 1% where 2σ is smaller. The score of a rule is the
number of its predictions that match some state. The baseline draws the same number of predictions log-uniformly
in [1.2, 3.0], 20000 times.
"""
import itertools
import json
import math
import pathlib
import random

HERE = pathlib.Path(__file__).resolve().parent

# ---------- Part 1: E8's plaquettes from its roots ----------
roots = []
for i, j in itertools.combinations(range(8), 2):
    for si, sj in itertools.product((1, -1), repeat=2):
        v = [0] * 8
        v[i], v[j] = 2 * si, 2 * sj          # doubled coordinates
        roots.append(tuple(v))
for signs in itertools.product((1, -1), repeat=8):
    if signs.count(-1) % 2 == 0:
        roots.append(tuple(signs))
assert len(roots) == 240
dot = lambda a, b: sum(x * y for x, y in zip(a, b)) / 4   # undo the doubling: roots have norm 2
r0 = roots[0]
dist = {}
for s in roots:
    d = dot(r0, s)
    dist[d] = dist.get(d, 0) + 1
tri_pairs = [(r, s) for r, s in itertools.combinations(roots, 2) if dot(r, s) == 1]
sq_pairs = [(r, s) for r, s in itertools.combinations(roots, 2) if dot(r, s) == 0]
norm = lambda v: dot(v, v)
add = lambda a, b: tuple(x + y for x, y in zip(a, b))
tri_sums = {add(r, s) for r, s in tri_pairs}
sq_sums = {}
for r, s in sq_pairs:
    sq_sums[add(r, s)] = sq_sums.get(add(r, s), 0) + 1
print("== Part 1: E8's own plaquettes, from its 240 roots ==")
print("inner products of one root with all 240:", dict(sorted(dist.items())))
print(f"triangles at a vertex (root pairs with r·s = 1): {len(tri_pairs)}; per site {len(tri_pairs) // 3}")
print(f"  r + s has norm {sorted({norm(add(r, s)) for r, s in tri_pairs})}; distinct sums {len(tri_sums)}"
      f" = the q^3 coefficient 6720 of the theta series: each norm-6 vector is one triangle")
print(f"squares at a vertex (root pairs with r·s = 0): {len(sq_pairs)}; per site {len(sq_pairs) // 4}")
print(f"  r + s has norm {sorted({norm(k) for k in sq_sums})}; distinct sums {len(sq_sums)} = 2160, the q^2 coefficient,"
      f" each the sum of {sorted(set(sq_sums.values()))} orthogonal pairs")
print("  (Z^4 for comparison: 8 links and 24 plaquettes at a vertex, 6 plaquettes per site)")

# ---------- Part 2: mass ratios ----------
data = json.loads((HERE / "data.json").read_text())


def ratios(table):
    m0, e0 = table["0++"][0], table["0++"][1]
    out = []
    for k, v in table.items():
        if k == "0++":
            continue
        m, e = v[0], v[1]
        r = m / m0
        s = r * math.sqrt((e / m) ** 2 + (e0 / m0) ** 2)
        out.append((k, r, s, v[2] if len(v) > 2 else ""))
    return sorted(out, key=lambda t: t[1])


touch = lambda D: 0.5 * math.log(D - 1)
lam = lambda j: math.sin((2 * j + 1) * math.pi / 5) / ((2 * j + 1) * math.sin(math.pi / 5))
rules = {
    "R1 touch, D=8..32": [touch(D) for D in (8, 16, 24, 32)],
    "R1' touch, D=4..32": [touch(D) for D in (4, 8, 16, 24, 32)],
    "R2 touch^2, D=8..32": [touch(D) ** 2 for D in (8, 16, 24, 32)],
    "R3 E8 shell radius": [math.sqrt(n) for n in range(1, 6)],
    "R4 600-cell per link": [-math.log(lam(j)) for j in (0.5, 1.0, 1.5)],
}


def preds(vals):
    return [v / vals[0] for v in vals[1:]]


def matches(pr, obs):
    hit = []
    for p in pr:
        best = None
        for k, r, s, flag in obs:
            tol = max(2 * s, 0.01 * r)
            if abs(p - r) <= tol and (best is None or abs(p - r) / s < best[2]):
                best = (k, r, abs(p - r) / s)
        hit.append(best)
    return hit


random.seed(20261123)
print("\n== Part 2: mass ratios to 0++ ==")
for name in ("SU2_AT", "SU3_AT", "SUinf_AT", "SU3_MP_r0"):
    obs = ratios(data[name])
    print(f"\n-- {name}: {len(obs)} states; ratios to 0++:")
    print("   " + ", ".join(f"{k} {r:.3f}±{s:.3f}{'(' + f + ')' if f else ''}" for k, r, s, f in obs))
    lo, hi = math.log(1.2), math.log(3.0)
    for rname, vals in rules.items():
        pr = preds(vals)
        hit = matches(pr, obs)
        score = sum(h is not None for h in hit)
        # baseline: random rules with the same number of predictions
        ge = 0
        N = 20000
        for _ in range(N):
            rp = [math.exp(random.uniform(lo, hi)) for _ in pr]
            if sum(h is not None for h in matches(rp, obs)) >= score:
                ge += 1
        desc = "; ".join(f"{p:.3f}→" + (f"{h[0]} ({h[1]:.3f}, {h[2]:.1f}σ)" if h else "none") for p, h in zip(pr, hit))
        print(f"   {rname:22s} score {score}/{len(pr)}   P(random ≥ score) = {ge / N:.2f}   {desc}")
    # how much of [1.2, 3.0] the windows cover
    grid = [1.2 + i * (1.8 / 18000) for i in range(18001)]
    cov = sum(any(abs(x - r) <= max(2 * s, 0.01 * r) for _, r, s, _ in obs) for x in grid) / len(grid)
    print(f"   the 2σ windows cover {cov:.0%} of [1.2, 3.0]")
