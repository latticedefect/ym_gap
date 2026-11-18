"""The half-step walk on the gauge group, by spin, and the golden curve at 167 (2026-11-17).

Receipt for YMGap/HalfStepLetters.lean, GoldenCurve.lean, HalfStepOperators.lean and GoldenJacobian.lean. LMFDB's numbers are in lmfdb_rows.json (read
through the MCP connector; the queries are recorded there). This script recomputes the other side from scratch.

(1) Hurwitz quaternions a w + b i + c j + d k, w = (1+i+j+k)/2, norm a^2 + ab + b^2 + ac + c^2 + ad + d^2,
    trace a. For norm p = 1, 2, 3 and n = 0..14: S(n, p) = sum over the elements of norm p of the trace of the
    element on the n-th symmetric power (symTr n T p: 1, T, T*S_{n-1} - p*S_{n-2}).
    Compared with 24 * (sum of a_p over the newforms of level 2 and weight n + 2).
(2) The curve y^2 + (x^3 + x + 1) y = x^5 - x^2 - x - 1 (LMFDB 27889.a.27889.1): points over F2, F4, F3, F9
    (two points at infinity), its Euler factor at 2 and 3 from the counts, compared with LMFDB's.

Run from this folder:  python3 half_step_letters_2026_11_17.py     (writes _out_half_step_letters.txt)
"""
import json
import os
from itertools import product

HERE = os.path.dirname(os.path.abspath(__file__))
L = json.load(open(os.path.join(HERE, "lmfdb_rows.json")))
lines = []


def out(s=""):
    print(s)
    lines.append(s)


ok = True

# (1) the half-steps
def norm(a, b, c, d):
    return a * a + a * b + b * b + a * c + c * c + a * d + d * d


R = range(-3, 4)
H = {n: [x for x in product(R, repeat=4) if norm(*x) == n] for n in (1, 2, 3)}


def symTr(n, T, p):
    s0, s1 = 1, T
    if n == 0:
        return 1
    for _ in range(n - 1):
        s0, s1 = s1, T * s1 - p * s0
    return s1


by_weight = {}
for f in L["newforms"]:
    if f["level"] == 2:
        w = by_weight.setdefault(f["weight"], {1: 0, 2: 0, 3: 0})
        w[1] += f["a1"]
        w[2] += f["a2"]
        w[3] += f["a3"]

out("(1) sum over the Hurwitz quaternions of norm p of the trace on Sym^n; LMFDB: 24 * (sum of a_p, level 2, weight n+2)")
out(f"    counts: {dict((n, len(H[n])) for n in H)}")
out("     n | norm 1 | norm 2 | norm 3 | LMFDB 24*a_1, 24*a_2, 24*a_3 | agree")
table = []
for n in range(0, 15):
    row = [sum(symTr(n, x[0], p) for x in H[p]) for p in (1, 2, 3)]
    wt = n + 2
    if n == 0:
        expect, note = None, "(the counts)"
    elif wt in by_weight:
        expect = [24 * by_weight[wt][p] for p in (1, 2, 3)]
        note = ""
    else:
        expect = [0, 0, 0]
        note = "(odd n, or no newform of level 2 at this weight)" if (n % 2 == 1 or wt in L["no_level2_newform_at_weight"]) else "(not in the table)"
    agree = (expect is None) or (row == expect)
    if expect is not None and note != "(not in the table)":
        ok &= agree
    table.append({"n": n, "sums": row, "lmfdb": expect})
    out(f"    {n:2d} | {row[0]:6d} | {row[1]:6d} | {row[2]:7d} | {expect if expect is not None else '-'} {note} | {agree}")
coords = {p: tuple(sum(x[i] for x in H[p]) for i in range(4)) for p in H}
okc = all(v == (0, 0, 0, 0) for v in coords.values())
ok &= okc
out(f"    the sum of the half-steps of each norm is zero, coordinate by coordinate: {okc}")
out("    letters (sum / ((n+1) * count * p^(n/2))): spin 3 at norm 3: 288/(7*96*27) = 1/63; at norm 2: -192/(7*24*8) = -1/7;")
out("      spin 4 at norm 3: -3744/(9*96*81) = -13/243; at norm 2: 384/(9*24*16) = 1/9")
out()

# (2) the curve
def field(p, quad=None):
    if quad is None:
        els = list(range(p))
        add = lambda u, v: (u + v) % p
        mul = lambda u, v: (u * v) % p
        emb = lambda n: n % p
    else:
        a, b = quad  # t^2 = a t + b
        els = [(u, v) for u in range(p) for v in range(p)]
        add = lambda x, y: ((x[0] + y[0]) % p, (x[1] + y[1]) % p)

        def mul(x, y):
            c0 = x[0] * y[0]
            c1 = x[0] * y[1] + x[1] * y[0]
            c2 = x[1] * y[1]
            return ((c0 + b * c2) % p, (c1 + a * c2) % p)

        emb = lambda n: (n % p, 0)
    return els, add, mul, emb


def count(p, quad=None):
    els, add, mul, emb = field(p, quad)

    def pw(x, n):
        r = emb(1)
        for _ in range(n):
            r = mul(r, x)
        return r

    def lin(*terms):
        r = emb(0)
        for t in terms:
            r = add(r, t)
        return r

    n = 0
    for x in els:
        h = lin(pw(x, 3), x, emb(1))
        f = lin(pw(x, 5), mul(emb(-1), pw(x, 2)), mul(emb(-1), x), emb(-1))
        for y in els:
            if lin(mul(y, y), mul(h, y)) == f:
                n += 1
    return n + 2


out("(2) the curve y^2 + (x^3 + x + 1) y = x^5 - x^2 - x - 1 (LMFDB 27889.a.27889.1)")
for q, quad in ((2, (1, 1)), (3, (0, 2))):
    n1, n2 = count(q), count(q, quad)
    c1 = n1 - q - 1
    c2 = (n2 - q * q - 1 + c1 * c1) // 2
    ef = [1, c1, c2, q * c1, q * q]
    lm = L["euler_factors_curve_and_form_167_2_a_a"][str(q)]
    s = q + 1 - n1
    pr = (s * s - (q * q + 1 - n2) - 4 * q) // 2
    good = ef == lm and (s, pr) == (-1, -1)
    ok &= good
    out(f"    q = {q}: {n1} points over F_{q}, {n2} over F_{q*q}; Euler factor {ef}, LMFDB {lm}; "
        f"traces: sum {s}, product {pr} (x^2 + x - 1): {good}")
# (3) the half-steps as operators on Sym^n (YMGap/HalfStepOperators.lean), in doubled coordinates
def pmul(u, v):
    w = [0j] * (len(u) + len(v) - 1)
    for i, a in enumerate(u):
        for j, b in enumerate(v):
            w[i + j] += a * b
    return w


def ppow(u, k):
    r = [1 + 0j]
    for _ in range(k):
        r = pmul(r, u)
    return r


def sym(n, x):
    a, b, c, d = x
    x0, x1, x2, x3 = a, a + 2 * b, a + 2 * c, a + 2 * d
    m11, m12, m21, m22 = complex(x0, x1), complex(x2, x3), complex(-x2, x3), complex(x0, -x1)
    return [pmul(ppow([m11, m21], n - k), ppow([m12, m22], k)) for k in range(n + 1)]


def msum(n, p):
    S = [[0j] * (n + 1) for _ in range(n + 1)]
    for x in H[p]:
        M = sym(n, x)
        for k in range(n + 1):
            for j in range(n + 1):
                S[k][j] += M[k][j]
    return S


iszero = lambda M: all(abs(v) < 1e-9 for row in M for v in row)
eqs = lambda M, lam, N: all(abs(M[k][j] - lam * N[k][j]) < 1e-6 for k in range(len(M)) for j in range(len(M)))
out("(3) the sums over the half-steps as matrices on Sym^n")
z = all(iszero(msum(n, p)) for n in (1, 2, 3, 4, 5, 10) for p in (1, 2, 3))
ok &= z
out(f"    zero matrix for n = 1..5 and n = 10, at the norms 1, 2, 3: {z}")
for n, ap in ((6, {2: -8, 3: 12}), (8, {2: 16, 3: -156}), (14, {2: -128, 3: 6252})):
    M1 = msum(n, 1)
    good = all(eqs(msum(n, pp), a, M1) for pp, a in ap.items())
    ok &= good
    out(f"    n = {n}: the sum at norm p is a_p times the sum over the units, a_2, a_3 = {ap[2]}, {ap[3]}: {good}")
out()

# (4) the curve over F_167 (YMGap/GoldenJacobian.lean)
P = 167
hh = [1, 1, 0, 1]
ff = [-1, -1, -1, 0, 0, 1]
ev = lambda poly, x: sum(c * pow(x, i, P) for i, c in enumerate(poly)) % P
gg = lambda x: (4 * ev(ff, x) + ev(hh, x) ** 2) % P
fact = all(gg(x) == ((x - 6) ** 2 * (x - 24) ** 2 * (x * x + 64 * x + 149)) % P for x in range(P))
nonsq = all(pow((r * r + 64 * r + 149) % P, 83, P) == P - 1 for r in (6, 24))
aff = sum(1 for x in range(P) for y in range(P) if (y * y + ev(hh, x) * y - ev(ff, x)) % P == 0)
sing = [(x, y) for x in range(P) for y in range(P)
        if (y * y + ev(hh, x) * y - ev(ff, x)) % P == 0 and (2 * y + ev(hh, x)) % P == 0
        and ((3 * x * x + 1) * y - (5 * x ** 4 - 2 * x - 1)) % P == 0]
good = fact and nonsq and aff == 168 and sing == [(6, 139), (24, 6)]
ok &= good
out("(4) the curve over F_167")
out(f"    4f + h^2 = (x-6)^2 (x-24)^2 (x^2+64x+149): {fact}; the quadratic at 6 and 24 is not a square: {nonsq}")
out(f"    singular points: {sing}; solutions: {aff}; points: {aff + 2} = 167 + 1 + 2: {good}")
out()

# (5) the curve over F_p and F_{p^2}, p = 5, 7, 11, 13
out("(5) the curve at 5, 7, 11, 13 (quadratic fields i^2 = 2, -1, -1, 2)")
lm = {5: [1, 2, 11, 10, 25], 7: [1, 5, 19, 35, 49], 11: [1, 0, 22, 0, 121], 13: [1, 5, 31, 65, 169]}
want = {5: (-2, 1), 7: (-5, 5), 11: (0, 0), 13: (-5, 5)}
for q, sq in ((5, 2), (7, -1), (11, -1), (13, 2)):
    n1, n2 = count(q), count(q, (0, sq))
    c1 = n1 - q - 1
    c2 = (n2 - q * q - 1 + c1 * c1) // 2
    sm = q + 1 - n1
    pr = (sm * sm - (q * q + 1 - n2) - 4 * q) // 2
    good = [1, c1, c2, q * c1, q * q] == lm[q] and (sm, pr) == want[q]
    ok &= good
    out(f"    q = {q}: {n1} and {n2} points; Euler factor {[1, c1, c2, q * c1, q * q]}, LMFDB {lm[q]}; "
        f"traces: sum {sm}, product {pr}: {good}")
out()
out(f"all checks pass: {ok}")
with open(os.path.join(HERE, "_out_half_step_letters.txt"), "w") as fh:
    fh.write("\n".join(lines) + "\n")
