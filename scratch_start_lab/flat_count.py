"""flat_count.py: the conjugation classes of commuting triples (the flat configurations of the one-site slice), the
number of states a frozen finite group makes degenerate with the vacuum at beta -> infinity (flat_count.out)."""
import itertools
import torus4 as t4
for name in ["Z2", "Z3", "Q8", "2T", "D27"]:
    g = t4.group(name) if name in ("Z2", "Q8", "2T") else t4.group_q3(name)
    n, mul, inv = g["n"], g["mul"], g["inv"]
    comm = lambda a, b: mul[a, b] == mul[b, a]
    trip = [t for t in itertools.product(range(n), repeat=3) if comm(t[0], t[1]) and comm(t[0], t[2]) and comm(t[1], t[2])]
    seen, orbits = set(), 0
    for t in trip:
        if t in seen:
            continue
        orbits += 1
        for h in range(n):
            seen.add(tuple(int(mul[mul[h, x], inv[h]]) for x in t))
    print(f"{name}: {len(trip)} commuting triples, {orbits} classes under simultaneous conjugation")
