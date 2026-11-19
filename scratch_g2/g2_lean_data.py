"""Lean data for YMGap/G2Group.lean: the root basis as integer matrices, the tables, and the certificate for
"no centre" (2026-11-19).  Run:  . research_tools/env.sh && python3 ym_gap/scratch_g2/g2_lean_data.py"""
import itertools
import sympy as sp

def E(a, b, c):
    a, b, c = a % 7, b % 7, c % 7
    pos = [((a + 1) % 7, (a + 3) % 7), ((a + 2) % 7, (a + 6) % 7), ((a + 4) % 7, (a + 5) % 7)]
    if (b, c) in pos: return 1
    if (c, b) in pos: return -1
    return 0

def R(u, v):
    M = sp.zeros(7, 7); M[u, v] = 1; M[v, u] = -1; return M

H1 = R(0, 2) - R(1, 5)
H2 = R(1, 5) - R(3, 4)
# roots (alpha(H1), alpha(H2)): long (2,-1), (1,-2), (1,1); short (1,-1), (1,0), (0,1)
roots = [
    ("1", (2, -1), R(0, 1) + R(2, 5), R(0, 5) + R(1, 2)),
    ("2", (1, -2), R(1, 3) - R(4, 5), -R(1, 4) - R(3, 5)),
    ("3", (1, 1), -R(0, 3) - R(2, 4), -R(0, 4) + R(2, 3)),
    ("4", (1, -1), -R(0, 3) + R(2, 4) - 2 * R(5, 6), R(0, 4) + 2 * R(1, 6) + R(2, 3)),
    ("5", (1, 0), -R(1, 3) + 2 * R(2, 6) - R(4, 5), 2 * R(0, 6) - R(1, 4) + R(3, 5)),
    ("6", (0, 1), R(0, 1) - R(2, 5) - 2 * R(4, 6), -R(0, 5) + R(1, 2) + 2 * R(3, 6)),
]
br = lambda A, B: A * B - B * A
basis = [("H1", H1), ("H2", H2)]
for nm, al, Em, Fm in roots:
    a1, a2 = al
    assert br(H1, Em) == a1 * Fm and br(H2, Em) == a2 * Fm, nm
    assert br(H1, Fm) == -a1 * Em and br(H2, Fm) == -a2 * Em, nm
    basis += [("E" + nm, Em), ("F" + nm, Fm)]

def derB(M, i, j, k):
    return sum(E(p, j, k) * M[p, i] + E(i, p, k) * M[p, j] + E(i, j, p) * M[p, k] for p in range(7))
for nm, M in basis:
    assert all(derB(M, *t) == 0 for t in itertools.product(range(7), repeat=3)), nm
print("all fourteen are derivations")

def lean_mat(M):
    rows = ["; ".join(",".join(str(int(M[i, j])) for j in range(7)) for i in [0])]
    return "!![" + "; ".join(", ".join(str(int(M[i, j])) for j in range(7)) for i in range(7)) + "]"

print("\n-- basis")
for nm, M in basis:
    print(f"def {nm}z : Matrix I7 I7 ℤ := {lean_mat(M)}")

print("\n-- [E,F]")
for nm, al, Em, Fm in roots:
    h1, h2 = sp.symbols("h1 h2")
    sol = sp.solve(list(br(Em, Fm) - h1 * H1 - h2 * H2), [h1, h2], dict=True)[0]
    print(nm, al, sol)

# --- no centre certificate: z commuting with chosen basis elements is scalar
zs = sp.Matrix(7, 7, lambda i, j: sp.Symbol(f"z{i}{j}"))
eqs = {}
for nm, M in basis:
    C = zs * M - M * zs
    for i in range(7):
        for j in range(7):
            if C[i, j] != 0:
                eqs[(nm, i, j)] = sp.expand(C[i, j])
syms = list(zs)
keys = list(eqs)
A = sp.Matrix([[sp.diff(eqs[k], s) for s in syms] for k in keys])
print("\nrank of commutation equations:", A.rank(), "(expect 48: z scalar)")

def certificate(target):
    """coefficients c with target = sum c_k eq_k, using as few equations as found greedily"""
    tv = sp.Matrix([[sp.diff(target, s) for s in syms]])
    # solve A^T c = tv^T with sparse search: try subsets by basis element
    sol = None
    # least-norm exact solution via pinv on rational matrix is heavy; use gauss on the transposed system
    c = sp.symbols(f"c0:{len(keys)}")
    return None

# a simpler route: show it with entry reasoning; print the commutation equations of H1, H2, E1, E5 compactly
for nm in ["H1", "H2", "E1", "E4", "E5"]:
    print("\n", nm)
    for k in keys:
        if k[0] == nm:
            print("  ", k[1:], eqs[k])

# --- single-equation certificates: each off-diagonal z_ij is alone in some equation; diagonal differences too
print("\n-- single-equation certificates")
single = {}
for k, e in eqs.items():
    terms = e.as_ordered_terms()
    if len(terms) == 1:
        s = list(e.free_symbols)[0]
        single.setdefault(str(s), (k, e))
    if len(terms) == 2:
        fs = sorted(str(x) for x in e.free_symbols)
        if all(f[1] == f[2] for f in fs):   # two diagonal entries
            single.setdefault("diff_" + "_".join(fs), (k, e))
miss = [f"z{i}{j}" for i in range(7) for j in range(7) if i != j and f"z{i}{j}" not in single]
print("off-diagonal entries with no single equation:", miss)
for key in sorted(single):
    if key.startswith("diff"):
        print(key, single[key])
for i in range(7):
    for j in range(7):
        if i != j and f"z{i}{j}" in single:
            print(f"z{i}{j}", single[f"z{i}{j}"][0], single[f"z{i}{j}"][1])

# --- Lean lines for the no-centre facts
idx = {nm: k for k, (nm, _) in enumerate(basis)}
print("\n-- lean: off-diagonal facts")
for i in range(7):
    for j in range(7):
        if i != j:
            (nm, a, b), e = single[f"z{i}{j}"]
            print(f"  have f{i}{j} : Z {i} {j} = 0 := by fact {idx[nm]} {a} {b}")
print("-- lean: diagonal facts")
for i in range(1, 7):
    (nm, a, b), e = single[f"diff_z00_z{i}{i}"]
    print(f"  have d{i} : Z {i} {i} = Z 0 0 := by fact {idx[nm]} {a} {b}")
