"""Cross-checks of symbols.json against appendix_b.json (run from ym_gap/: python3 -I scratch_e8_matrices/check_symbols.py)."""
import json, os
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
S = json.load(open(os.path.join(HERE, "symbols.json")))
B = json.load(open(os.path.join(HERE, "..", "scratch_e8_appendix", "appendix_b.json")))
V = [tuple(int(round(2 * x)) for x in r["e8"]) for r in B]
Q = [int(r["bits"], 2) for r in B]
idx = {v: i for i, v in enumerate(V)}
root = [sum(x * x for x in v) == 8 for v in V]
a = [(q >> 7) & 1 for q in Q]; g = [(q >> 4) & 3 for q in Q]
print("bar == a bit:", Counter(S[i]["bar"] == bool(a[i]) for i in range(256)))
print("  rows where bar != a:", [(i + 1, S[i]["name"], g[i]) for i in range(256) if S[i]["bar"] != bool(a[i])])
neg = [idx[tuple(-x for x in V[i])] for i in range(256)]
print("negation: bar toggles", Counter(S[i]["bar"] != S[neg[i]]["bar"] for i in range(256)))
print("negation: q3 negates", Counter(S[i]["q3"] == -S[neg[i]]["q3"] for i in range(256)))
print("negation: same name", Counter(S[i]["name"] == S[neg[i]]["name"] for i in range(256)))
print("  name pairs differing:", sorted({(S[i]["name"], S[neg[i]]["name"]) for i in range(256) if S[i]["name"] != S[neg[i]]["name"]}))
print("negation: qbits complement (8 bits)", Counter((Q[i] ^ 0xFF) == Q[neg[i]] for i in range(256)))
print("negation: binary word complement", Counter((int(B[i]["bn"], 2) ^ 0xFF) == int(B[neg[i]]["bn"], 2) for i in range(256)))
W = (0, 0, 0, -3, 0, 1, 1, 1)
cmp = Counter(); bad = []
for i in range(256):
    if not root[i]: continue
    sixQ = sum(x * y for x, y in zip(V[i], W))
    ok = sixQ == 2 * S[i]["q3"]
    cmp[(g[i], ok)] += 1
    if not ok: bad.append((i + 1, S[i]["name"], S[i]["bar"], S[i]["q3"], sixQ / 2))
print("formula 3Q == printed superscript (by generation, ok):", sorted(cmp.items()))
print("  disagreements (seq, name, bar, printed q3, formula 3Q):", bad)

print("== 3-bit structure (10)")
p = [(q >> 6) & 1 for q in Q]; g0 = [(q >> 4) & 1 for q in Q]
half = [all(abs(x) == 1 for x in v) for v in V]
print("g0 == half-integer:", Counter(bool(g0[i]) == half[i] for i in range(256)))
print("gen of half rows:", Counter(g[i] for i in range(256) if half[i]), " gen of D8 roots:", Counter(g[i] for i in range(256) if root[i] and not half[i]))
up = {"nuE", "nuMu", "nuTau", "u", "c", "t"}; down = {"e", "mu", "tau", "d", "s", "b"}
print("fermions: p == 1 iff nu/u-type name:", Counter((p[i] == 1) == (S[i]["name"] in up) for i in range(256) if g[i] != 0 and root[i]))
print("  failures:", [(i + 1, S[i]["name"], p[i], g[i]) for i in range(256) if g[i] != 0 and root[i] and (p[i] == 1) != (S[i]["name"] in up)])
three = [4 * g0[i] + 2 * p[i] + a[i] for i in range(256)]
print("3bit of simple-root rows 206,194,184,176,1,169,170,166:", [three[n - 1] for n in (206, 194, 184, 176, 1, 169, 170, 166)])
print("which qbits flip under negation:", Counter(tuple(k for k, sh in (("a", 7), ("p", 6), ("g1", 5), ("g0", 4), ("s1", 3), ("s0", 2), ("c1", 1), ("c0", 0)) if ((Q[i] >> sh) & 1) != ((Q[neg[i]] >> sh) & 1)) for i in range(256)))
print("name vs generation:", sorted(Counter((S[i]["name"], g[i]) for i in range(256)).items()))
c = [q & 3 for q in Q]; s = [(q >> 2) & 3 for q in Q]
print("fermions (g != 0): (cc, bar) -> colour letter:", sorted(Counter((c[i], S[i]["bar"], S[i]["col"]) for i in range(256) if g[i] != 0).items()))
print("all rows: ss -> (hat, hand):", sorted(Counter((s[i], S[i]["hat"], S[i]["hand"]) for i in range(256)).items()))
print("all rows: (hat, hand) -> shade:", sorted(Counter((S[i]["hat"], S[i]["hand"], S[i]["shade"]) for i in range(256)).items()))
print("bosons (g = 0): (cc, name, col):", sorted(Counter((c[i], S[i]["name"], S[i]["col"]) for i in range(256) if g[i] == 0).items()))
print("== sign-mask position vs (a, p, s)")
SM = [[0x00,0x07,0x19,0x1E,0x2A,0x2D,0x33,0x34],[0x01,0x06,0x18,0x1F,0x2B,0x2C,0x32,0x35],
      [0x02,0x05,0x1B,0x1C,0x28,0x2F,0x31,0x36],[0x03,0x04,0x1A,0x1D,0x29,0x2E,0x30,0x37],
      [0x08,0x0F,0x11,0x16,0x22,0x25,0x3B,0x3C],[0x09,0x0E,0x10,0x17,0x23,0x24,0x3A,0x3D],
      [0x0A,0x0D,0x13,0x14,0x20,0x27,0x39,0x3E],[0x0B,0x0C,0x12,0x15,0x21,0x26,0x38,0x3F]]
S2F = [5,8,4,3,7,6,3,2,6,5,1,4,6,7,3,3,8,6,3,1,6,6,2,3,5,8,4,3,7,6]
fn = {}; clash = 0
for i, r in enumerate(B):
    for fl, (f, (k, h)) in enumerate(zip(r["fpi"], r["sm"])):
        m = int(h, 16); grp = SM[S2F[int(f) - 1] - 1]
        inv = m >= 64; pos = grp.index(m ^ 127 if inv else m)
        key = (fl, a[i], p[i], s[i]); val = (pos, inv)
        if key in fn and fn[key] != val: clash += 1
        fn.setdefault(key, val)
print(" (flipslot, a, p, s) -> (pos, inv) function?", clash == 0, len(fn))
fn2 = {}; clash2 = 0
for i, r in enumerate(B):
    for fl, (f, (k, h)) in enumerate(zip(r["fpi"], r["sm"])):
        m = int(h, 16); grp = SM[S2F[int(f) - 1] - 1]
        inv = m >= 64; pos = grp.index(m ^ 127 if inv else m)
        key = (a[i], p[i], s[i]); val = (pos, inv)
        if key in fn2 and fn2[key] != val: clash2 += 1
        fn2.setdefault(key, val)
print(" (a, p, s) -> (pos, inv) function (ignoring slot)?", clash2 == 0)
for key in sorted(fn): print("  ", key, fn[key])
print("== fermionic triality on symbols")
from fractions import Fraction as Fr
FT2 = [[-1, 1, 1, -1, 0, 0, 0, 0], [-1, 1, -1, 1, 0, 0, 0, 0], [-1, -1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0],
       [0, 0, 0, 0, -1, -1, -1, -1], [0, 0, 0, 0, 1, 1, -1, -1], [0, 0, 0, 0, 1, -1, 1, -1], [0, 0, 0, 0, 1, -1, -1, 1]]
nxt = {"e": "mu", "mu": "tau", "tau": "e", "nuE": "nuMu", "nuMu": "nuTau", "nuTau": "nuE", "u": "c", "c": "t", "t": "u", "d": "s", "s": "b", "b": "d"}
res = Counter()
for i in range(256):
    if not root[i] or g[i] == 0: continue
    w = tuple(sum(FT2[k][j] * V[i][j] for j in range(8)) // 2 for k in range(8)); j = idx[w]
    want = dict(S[i]); want["name"] = nxt[S[i]["name"]]; want["seq"] = S[j]["seq"]
    res[want == S[j]] += 1
    if want != S[j] and res[False] < 4: print("  ", S[i], "->", S[j])
print(" image symbol == symbol with next-generation name:", dict(res))
print("slot (11, 0) in rows:", [r["seq"] for r in B if any(int(f) == 11 and int(h, 16) == 0 for f, (k, h) in zip(r["fpi"], r["sm"]))])
