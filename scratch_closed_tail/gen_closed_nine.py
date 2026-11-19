#!/usr/bin/env python3
"""Generate YMGap/ClosedNine.lean: the kernel's search to depth nine, split into lemmas of at most LEAF calls each
(each a `decide +kernel` on `Cert k n P`), assembled by `cert_step` up to `Cert k 9 []`. The roots are the distinct
lists the search returns (scratch_closed_tail/depth9_roots.json). Run: /usr/bin/python3 -I scratch_closed_tail/gen_closed_nine.py"""
import json, sys
sys.path.insert(0, "scratch_closed_tail")
sys.argv = ["x"]
src = open("scratch_closed_tail/engine_mirror.py").read().replace("\nmain()\n", "\n")
exec(src)
from minimal_closed import read_input, around
LEAF = 3000
loops, _ = read_input("scratch_closed_tail/loops_eval.out")
data = json.load(open("scratch_closed_tail/depth9_roots.json"))

def lit(f):
    (a, b, c, d), k = f
    return f"(({a}, {b}, {c}, {d}), {k})"

def llist(P):
    return "[" + ", ".join(lit(f) for f in P) + "]"

def tup(f):
    return (tuple(f[0]), f[1])

lemmas = []
stats = {"leaves": 0, "nodes": 0, "maxleaf": 0}

def node(k, n, P, A, Aset, cap, name):
    c = [0]
    all_closed(A, Aset, cap, n, P, c)
    unc = uncov(A, P)
    d = free_links(Aset, P) + unc
    if c[0] <= LEAF or n == 0 or not d or cap * n < len(unc):
        stats["leaves"] += 1; stats["maxleaf"] = max(stats["maxleaf"], c[0])
        lemmas.append(f"set_option maxRecDepth 1000000 in\nset_option maxHeartbeats 0 in\n"
                      f"lemma {name} : Cert {k} {n} {llist(P)} := by decide +kernel\n")
        return
    stats["nodes"] += 1
    u = d[0]
    fs = around(u)
    cases = []
    for i, f in enumerate(fs):
        if f in P:
            cases.append("  · exact absurd hin (by decide)")
        else:
            child = f"{name}_{i}"
            node(k, n - 1, [f] + P, A, Aset, cap, child)
            cases.append(f"  · exact {child}")
    ulit = f"(({u[0][0]}, {u[0][1]}, {u[0][2]}, {u[0][3]}), {u[1]})"
    lemmas.append(
        f"set_option maxRecDepth 100000 in\n"
        f"lemma {name} : Cert {k} {n} {llist(P)} := by\n"
        f"  refine cert_step {k} {n - 1} {llist(P)} ({ulit} : Link) (by decide) (by decide) ?_\n"
        f"  intro f hf hin\n"
        f"  have e : around ({ulit} : Link) = {llist(fs)} := by decide\n"
        f"  rw [e] at hf\n"
        f"  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf\n"
        f"  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl\n" + "\n".join(cases) + "\n")

for k in range(6):
    A = loops[k]
    node(k, 9, [], A, set(A), CAP[k], f"cert_{k}")

roots_defs = []
for k in range(6):
    sets = data[str(k)]["seven"] + data[str(k)]["nine"]
    body = ",\n    ".join(llist([tup(f) for f in R]) for R in sets)
    roots_defs.append(f"  | {k} => [\n    {body}]")

header = open("scratch_closed_tail/closed_nine_header.lean").read()
text = header + "\n".join(roots_defs) + "\n\n" + open("scratch_closed_tail/closed_nine_middle.lean").read() \
    + "\n".join(lemmas) + "\n" + open("scratch_closed_tail/closed_nine_tail.lean").read()
open("YMGap/ClosedNine.lean", "w").write(text)
print(stats, "lemmas:", len(lemmas))
