"""The half-step walk on the gauge group, by spin, and the golden curve at 167 (2026-11-17).

Receipt for YMGap/HalfStepLetters.lean and YMGap/GoldenCurve.lean. LMFDB's numbers are in lmfdb_rows.json (read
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
out()
out(f"all checks pass: {ok}")
with open(os.path.join(HERE, "_out_half_step_letters.txt"), "w") as fh:
    fh.write("\n".join(lines) + "\n")
