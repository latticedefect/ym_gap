"""Exploration of Moxness (2014) eqs. (11)-(13) (PDF numbering) on the 240 roots of E8Names.rows.
Run from ym_gap/: python3 -I scratch_e8_matrices/explore.py"""
import json, os
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__))
B = json.load(open(os.path.join(HERE, "..", "scratch_e8_appendix", "appendix_b.json")))
V = [tuple(int(round(2 * x)) for x in r["e8"]) for r in B]          # doubled vectors
Q = [int(r["bits"], 2) for r in B]                                   # 0apggsscc
roots = [i for i, v in enumerate(V) if sum(x * x for x in v) == 8]
assert len(roots) == 240
rootset = {V[i]: i for i in roots}

def mat(rows, d=1): return [[F(x, d) for x in r] for r in rows]
def mul(M, v): return tuple(sum(M[i][j] * v[j] for j in range(8)) for i in range(8))
def T(M): return [[M[j][i] for j in range(8)] for i in range(8)]
def mm(A, Bm): return [[sum(A[i][k] * Bm[k][j] for k in range(8)) for j in range(8)] for i in range(8)]
I8 = mat([[int(i == j) for j in range(8)] for i in range(8)])

FT = mat([[-1, 1, 1, -1, 0, 0, 0, 0], [-1, 1, -1, 1, 0, 0, 0, 0], [-1, -1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0],
          [0, 0, 0, 0, -1, -1, -1, -1], [0, 0, 0, 0, 1, 1, -1, -1], [0, 0, 0, 0, 1, -1, 1, -1], [0, 0, 0, 0, 1, -1, -1, 1]], 2)
BT = mat([[3, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, -3, 0, 0, 0, 0], [0, 3, 0, 0, 0, 0, 0, 0], [0, 0, -3, 0, 0, 0, 0, 0],
          [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, -2, -1, 2], [0, 0, 0, 0, 0, 2, -1, -1], [0, 0, 0, 0, 0, -1, 2, -1]], 3)

def report(name, M):
    print("==", name)
    M2 = mm(M, M); M3 = mm(M2, M)
    print(" M^3 == I:", M3 == I8, " M M^T == I:", mm(M, T(M)) == I8)
    for lab, A in (("M.v", M), ("v.M", T(M))):
        imgs = [mul(A, V[i]) for i in roots]
        ok = sum(1 for w in imgs if all(x.denominator == 1 for x in w) and tuple(int(x) for x in w) in rootset)
        print(" ", lab, "roots mapped to roots:", ok, "/ 240")
        bad = [(B[i]["seq"], V[i], tuple(str(x) for x in mul(A, V[i]))) for i in roots
               if not (all(x.denominator == 1 for x in mul(A, V[i])) and tuple(int(x) for x in mul(A, V[i])) in rootset)]
        if bad: print("   first failure:", bad[0])
    return M3

report("fermionic (12)", FT)
report("bosonic (13)", BT)

# ---- generation cycle of the fermionic triality
def qb(i):  # 0apggsscc -> dict
    q = Q[i]
    return dict(a=(q >> 7) & 1, p=(q >> 6) & 1, g=(q >> 4) & 3, s=(q >> 2) & 3, c=q & 3)
from collections import Counter
for lab, A in (("M.v", FT), ("v.M", T(FT))):
    cnt = Counter(); keep = Counter()
    for i in roots:
        w = tuple(int(x) for x in mul(A, V[i])); j = rootset[w]
        a, b = qb(i), qb(j)
        cnt[(a["g"], b["g"])] += 1
        keep[all(a[k] == b[k] for k in "apsc")] += 1
    print("fermionic", lab, "gen transitions", sorted(cnt.items()), "other bits kept:", dict(keep))
    # restricted to fermions
    keepf = Counter()
    for i in roots:
        if qb(i)["g"] == 0: continue
        w = tuple(int(x) for x in mul(A, V[i])); j = rootset[w]; a, b = qb(i), qb(j)
        keepf[(all(a[k] == b[k] for k in "apsc"), b["g"] == a["g"] % 3 + 1)] += 1
    print("   on the 192 fermions (others kept, g -> g mod 3 + 1):", dict(keepf))

# ---- the bosonic triality: the printed matrix against P (I - J/3), and a reconstruction
print("== bosonic reconstruction")
def perm_block(p):  # (Pv)_{5+k} = v_{5+p[k]}, k = 0,1,2 (0-based coords 5,6,7)
    M = [[F(0)] * 8 for _ in range(8)]
    for i, r in enumerate([[3, 0, 0, 0], [0, 0, 0, -3], [0, 3, 0, 0], [0, 0, -3, 0]]):
        for j in range(4): M[i][j] = F(r[j], 3)
    M[4][4] = F(1)
    for k in range(3): M[5 + k][5 + p[k]] = F(1)
    return M
for p in ([2, 0, 1], [1, 2, 0]):
    M = perm_block(p)
    M3 = mm(mm(M, M), M)
    imgs = [mul(M, V[i]) for i in roots]
    ok = all(tuple(int(x) for x in w) in rootset for w in imgs)
    trans = Counter(); keep = Counter()
    for i in roots:
        j = rootset[tuple(int(x) for x in mul(M, V[i]))]; a, b = qb(i), qb(j)
        trans[(a["g"] == 0, a["c"], b["c"])] += 1
        keep[(a["g"] == 0, all(a[k] == b[k] for k in "apsg"))] += 1
    print(" perm", p, "M^3=I", M3 == I8, "roots->roots", ok)
    print("   (boson?, c, c'):", sorted(trans.items()))
    print("   (boson?, a p s g kept):", sorted(keep.items()))
# printed vs P(I - J/3)
p = [2, 0, 1]
PJ = [[(F(1) if p[i] == j else F(0)) - F(1, 3) for j in range(3)] for i in range(3)]
print(" P(I-J/3) block:", [[str(x) for x in r] for r in PJ])
print(" printed block :", [[str(BT[5 + i][5 + j]) for j in range(3)] for i in range(3)])

print("== the 48 bosons (g = 0 roots)")
for i in roots:
    if qb(i)["g"] == 0:
        print(B[i]["seq"], B[i]["sym"], V[i], format(Q[i], "09b"), qb(i))

print("== orbit counts")
def orbits(M, idx):
    fixed = 0; cyc = 0; seen = set()
    for i in idx:
        if i in seen: continue
        j = rootset.get(tuple(int(x) for x in mul(M, V[i])) if all(x.denominator == 1 for x in mul(M, V[i])) else None)
        if j == i: fixed += 1; seen.add(i); continue
        orb = [i]; k = i
        while True:
            w = mul(M, V[k])
            if not all(x.denominator == 1 for x in w) or tuple(int(x) for x in w) not in rootset: orb = None; break
            k = rootset[tuple(int(x) for x in w)]
            if k == i: break
            orb.append(k)
            if len(orb) > 10: orb = None; break
        if orb is None: continue
        seen.update(orb); cyc += 1
    return fixed, cyc
bos = [i for i in roots if qb(i)["g"] == 0]
ferm = [i for i in roots if qb(i)["g"] != 0]
def diagM(up, p, mid=1):
    M = [[F(0)] * 8 for _ in range(8)]
    for i in range(4):
        for j in range(4): M[i][j] = F(up[i][j])
    M[4][4] = F(mid)
    for k in range(3): M[5 + k][5 + p[k]] = F(1)
    return M
A = [[1, 0, 0, 0], [0, 0, 0, -1], [0, 1, 0, 0], [0, 0, -1, 0]]
Id4 = [[int(i == j) for j in range(4)] for i in range(4)]
for name, M in (("fermionic", FT), ("diag(A,1,P201)", diagM(A, [2, 0, 1])), ("diag(A,1,P120)", diagM(A, [1, 2, 0])),
                ("diag(I,1,P201)", diagM(Id4, [2, 0, 1])), ("diag(A,1,I)", diagM(A, [0, 1, 2]))):
    print(name, "bosons (fixed, 3-cycles):", orbits(M, bos), " fermions:", orbits(M, ferm))

print("== bit changes")
for name, M in (("diag(A,1,P201)", diagM(A, [2, 0, 1])), ("diag(I,1,P201)", diagM(Id4, [2, 0, 1])),
                ("diag(I,1,P120)", diagM(Id4, [1, 2, 0]))):
    ch = Counter()
    for i in roots:
        j = rootset[tuple(int(x) for x in mul(M, V[i]))]; a, b = qb(i), qb(j)
        kind = "boson" if a["g"] == 0 else ("lepton" if a["c"] == 0 else "quark")
        ch[(kind, tuple(k for k in "apgsc" if a[k] != b[k]), (a["c"], b["c"]) if a["c"] != b["c"] else None)] += 1
    print(name)
    for k, n in sorted(ch.items(), key=str): print("   ", k, n)

print("== eq (14) basis, numerically")
import math
r2, r3 = math.sqrt(2), math.sqrt(3)
H = [2 - 4 / r3, 0, 0, r2 - math.sqrt(2 / 3), 0, 0, r2, 0]
Vv = [0, 4 / r3 - 2, math.sqrt(2 / 3) - r2, 0, 0, 0, 0, -r2]
PH = [[1,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0],[0,0,1/r2,-1/r2,0,0,0,0],[0,0,1/r2,1/r2,0,0,0,0],[0,0,0,0,1,0,0,0],
      [0,0,0,0,0,1/r3,1/r3,1/r3],[0,0,0,0,0,-1/r2,1/r2,0],[0,0,0,0,0,-1/math.sqrt(6),-1/math.sqrt(6),math.sqrt(2/3)]]
def fmul(M, v): return [sum(M[i][j] * v[j] for j in range(8)) for i in range(8)]
def fT(M): return [[M[j][i] for j in range(8)] for i in range(8)]
def dot(a, b): return sum(x * y for x, y in zip(a, b))
print(" |H|^2, |V|^2, H.V:", dot(H, H), dot(Vv, Vv), dot(H, Vv))
FTf = [[float(x) for x in r] for r in FT]
BRf = [[float(x) for x in r] for r in diagM(A, [2, 0, 1])]
BRIf = [[float(x) for x in r] for r in diagM(Id4, [2, 0, 1])]
for lab, (h, v) in (("SRE frame", (H, Vv)), ("Phys^T frame", (fmul(fT(PH), H), fmul(fT(PH), Vv)))):
    for nm, M in (("FT", FTf), ("diag(A,1,P)", BRf), ("diag(I,1,P)", BRIf)):
        # plane invariance: M^T h, M^T v in span(h, v)?  projection of Mx onto (h,v) = (h.Mx, v.Mx) = (M^T h . x, ...)
        Mh, Mv = fmul(fT(M), h), fmul(fT(M), v)
        n = dot(h, h)
        a, b = dot(Mh, h) / n, dot(Mh, v) / n
        c, d = dot(Mv, h) / n, dot(Mv, v) / n
        res = sum((Mh[i] - a * h[i] - b * v[i]) ** 2 + (Mv[i] - c * h[i] - d * v[i]) ** 2 for i in range(8))
        print(" ", lab, nm, "residual", round(res, 6), "2x2", [[round(a, 4), round(b, 4)], [round(c, 4), round(d, 4)]])

print("== sign masks (17), (18)")
SM = [[0x00,0x07,0x19,0x1E,0x2A,0x2D,0x33,0x34],[0x01,0x06,0x18,0x1F,0x2B,0x2C,0x32,0x35],
      [0x02,0x05,0x1B,0x1C,0x28,0x2F,0x31,0x36],[0x03,0x04,0x1A,0x1D,0x29,0x2E,0x30,0x37],
      [0x08,0x0F,0x11,0x16,0x22,0x25,0x3B,0x3C],[0x09,0x0E,0x10,0x17,0x23,0x24,0x3A,0x3D],
      [0x0A,0x0D,0x13,0x14,0x20,0x27,0x39,0x3E],[0x0B,0x0C,0x12,0x15,0x21,0x26,0x38,0x3F]]
S2F = [5,8,4,3,7,6,3,2,6,5,1,4,6,7,3,3,8,6,3,1,6,6,2,3,5,8,4,3,7,6]
print(" partition of 0..63:", sorted(x for g in SM for x in g) == list(range(64)), "len sm2fpi", len(S2F))
ok = Counter(); grp = Counter()
for r in B:
    for f, (k, h) in zip(r["fpi"], r["sm"]):
        f = int(f); m = int(h, 16); k = int(k)
        g = SM[S2F[f - 1] - 1]
        ok[(m in g, (127 - m) in g)] += 1
        grp[k == S2F[f - 1]] += 1
print(" (mask in group, inverted mask in group):", dict(ok), " printed fp_sm == sm2fpi[fpi]:", dict(grp))

print("== charge Q = v.(0,0,0,-3,0,1,1,1)/3; 6Q on doubled v")
W = (0, 0, 0, -3, 0, 1, 1, 1)
vals = Counter(sum(a * b for a, b in zip(V[i], W)) for i in roots)
print(" values of 6Q on the 240 roots:", sorted(vals.items()))
bad = [(B[i]["seq"], V[i], qb(i)) for i in roots if abs(sum(a * b for a, b in zip(V[i], W))) > 6]
print(" |Q| > 1:", len(bad), bad[:4])
print(" by generation, values of 6Q:")
for g in range(4):
    print("  g =", g, sorted(Counter(sum(a * b for a, b in zip(V[i], W)) for i in roots if qb(i)["g"] == g).items()))
