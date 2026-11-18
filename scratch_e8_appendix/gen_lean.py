"""Generate the data blocks of YMGap/E8Names.lean and YMGap/E8Paths.lean from the appendices of
J. G. Moxness, "The 3D Visualization of E8 using an H4 Folding Matrix" (2014),
rh-lean/literature/papers/E8toH4fold.pdf.

Inputs (in this folder, made with poppler's pdftotext from that PDF):
  appendix_a.txt   pdftotext -layout -f 15 -l 16   (Appendix A: Cartan matrix, the 120 positive roots)
  appendix_b.txt   pdftotext -raw    -f 21 -l 39   (Appendix B: the 256 rows of the integrated list)

Run from ym_gap/:  python3 scratch_e8_appendix/gen_lean.py
It runs parse_appendix_b.py, checks the data, writes appendix_b.json, appendix_a.json and receipt.txt,
and replaces the text between the GENERATED markers in the two Lean files.
"""
import json, os, re, subprocess, sys, collections, itertools

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)

# ---------------------------------------------------------------- Appendix B
subprocess.run([sys.executable, "-I", os.path.join(HERE, "parse_appendix_b.py"),
                os.path.join(HERE, "appendix_b.txt"), os.path.join(HERE, "appendix_b.json")], check=True)
B = json.load(open(os.path.join(HERE, "appendix_b.json")))
assert len(B) == 256

NAMES = [("BC8", "BC8"), ("E7", "E7"), ("H4", "H4"), ("H4F", "H4F"), ("D8", "D8"), ("snub24", "snub24"),
         ("altSnub24", "altSnub24"), ("dualSnub24", "dualSnub24"), ("snub24E8", "snub24E8"),
         ("snub24H4", "snub24H4"), ("snub24H4F", "snub24H4F"), ("D7", "D7"), ("E6", "E6"), ("6Cube", "cube6"),
         ("D6", "D6"), ("D4", "D4"), ("E5", "E5"), ("D5", "D5"), ("C4", "C4"), ("24cell", "cell24"),
         ("24cellH4", "cell24H4"), ("24cellE8F", "cell24E8F"), ("F4s", "F4s"), ("D3", "D3"),
         ("24cellH4F", "cell24H4F"), ("F4", "F4"), ("E4", "E4"), ("8Cell", "cell8"), ("Hamming", "Hamming"),
         ("Idempot", "Idempot"), ("8Ortho", "ortho8"), ("cellE8", "cellE8"), ("3Cube", "cube3"),
         ("16Cell", "cell16"), ("16cellH4", "cell16H4"), ("16cellE8F", "cell16E8F"), ("16cellH4F", "cell16H4F"),
         ("16cellE8", "cell16E8"), ("G2s", "G2s"), ("B2=C2", "B2C2"), ("D2", "D2")]
LEAN = dict(NAMES)
seen = {g for r in B for g in r["groups"]}
assert seen == set(LEAN), (seen ^ set(LEAN))

rows = []
for r in B:
    v = [int(round(2 * x)) for x in r["e8"]]
    assert len(v) == 8 and all(abs(2 * x - round(2 * x)) < 1e-9 for x in r["e8"])
    root = sum(t * t for t in v) == 8
    rt = [int(x) for x in r["rt"]] if root else []
    assert (not root) or len(rt) == 8
    fpi = [int(x) for x in r["fpi"]] if root else []
    mask = [int(h, 16) for (_, h) in r["sm"]] if root else []
    assert len(fpi) == len(mask)
    assert len(r["bits"]) == 9 and r["bits"][0] == "0"
    rows.append(dict(seq=r["seq"], bits=int(r["bn"], 2), qbits=int(r["bits"], 2), v=v, rt=rt, ht=r["ht"],
                     names=[LEAN[g] for g in r["groups"]], fpi=fpi, mask=mask))

# ---------------------------------------------------------------- Appendix A
cartan, pos = [], {}
for line in open(os.path.join(HERE, "appendix_a.txt")):
    toks = re.findall(r"-?\d+", line.split("|")[-1] if "Appendix_A" in line else line)
    if len(toks) == 26:
        cartan.append([int(t) for t in toks[:8]])
        toks = toks[8:]
    elif len(toks) == 8 and not pos:
        cartan.append([int(t) for t in toks])
        continue
    if len(toks) == 18:
        n = int(toks[0])
        rec = ([int(t) for t in toks[1:9]], [int(t) for t in toks[9:17]], int(toks[17]))
        if n in pos:
            assert pos[n] == rec
        pos[n] = rec
assert len(cartan) == 8, len(cartan)
assert sorted(pos) == list(range(1, 121)), (len(pos))
posroots = [pos[n][1] for n in range(1, 121)]
heights = [pos[n][2] for n in range(1, 121)]
weights = [pos[n][0] for n in range(1, 121)]

# one path for each positive root, read off the Hasse diagram: a root of height h is a root of height h - 1
# plus one simple root (one letter); the word is the letters in order, starting at a simple root
idx = {tuple(p): k for k, p in enumerate(posroots)}
words = {}
for k in sorted(range(120), key=lambda k: heights[k]):
    p = posroots[k]
    if heights[k] == 1:
        words[k] = [p.index(1)]
        continue
    for i in range(8):
        q = list(p); q[i] -= 1
        if tuple(q) in idx and idx[tuple(q)] in words:
            words[k] = words[idx[tuple(q)]] + [i]
            break
assert len(words) == 120

# ---------------------------------------------------------------- eq. (16): the 30 Fano planes
fano = {}
for line in open(os.path.join(HERE, "fano_table.txt")):
    m = re.match(r"\s*(?:fpi =\s*)?(\d+)\s+(\{\{.*\}\})", line)
    if m:
        fano[int(m.group(1))] = [[int(x) - 1 for x in t]
                                 for t in re.findall(r"\{(\d+), (\d+), (\d+)\}", m.group(2))]
assert sorted(fano) == list(range(1, 31)) and all(len(f) == 7 for f in fano.values())

# ---------------------------------------------------------------- checks (the receipt)
lines = []
def say(s):
    lines.append(s)
    print(s)

srm = [[2, -2, 0, 0, 0, 0, 0, 0], [0, 2, -2, 0, 0, 0, 0, 0], [0, 0, 2, -2, 0, 0, 0, 0], [0, 0, 0, 2, -2, 0, 0, 0],
       [-1] * 8, [0, 0, 0, 0, 0, 2, 2, 0], [0, 0, 0, 0, 2, -2, 0, 0], [0, 0, 0, 0, 0, 2, -2, 0]]
C = [[sum(srm[i][k] * srm[j][k] for k in range(8)) // 4 for j in range(8)] for i in range(8)]
say(f"cartan (Appendix A) = srm srm^T / 4 (eq. 8, doubled srm of eq. 7): {C == cartan}")
say(f"positive roots: {len(posroots)}, distinct {len(set(map(tuple, posroots)))}, "
    f"height = sum: {all(sum(r) == h for r, h in zip(posroots, heights))}, "
    f"weight = Cartan root: {all([sum(cartan[i][j] * r[j] for j in range(8)) for i in range(8)] == w for r, w in zip(posroots, weights))}")
roots = [r for r in rows if r["rt"]]
say(f"Appendix B: {len(rows)} rows, {len(roots)} roots (doubled norm 8), "
    f"{sum(1 for r in rows if sum(t*t for t in r['v']) == 4)} of doubled norm 4")
say(f"  v = srm^T rt for every root: {all([sum(r['rt'][i] * srm[i][j] for i in range(8)) for j in range(8)] == r['v'] for r in roots)}")
P = {tuple(p) for p in posroots}
say(f"  rt or -rt a positive root of Appendix A: {all(tuple(r['rt']) in P or tuple(-x for x in r['rt']) in P for r in roots)}")
say(f"  height = |sum rt|: {all(abs(sum(r['rt'])) == r['ht'] for r in roots)}")
slots = [(f, m) for r in roots for f, m in zip(r["fpi"], r["mask"])]
say(f"  octonion slots: {len(slots)}, distinct {len(set(slots))}, per Fano plane {sorted(set(collections.Counter(f for f, _ in slots).values()))}")
cnt = collections.Counter(n for r in rows for n in set(r["names"]))  # rows, not mentions (12 rows list D3 twice)
say("  name counts: " + ", ".join(f"{LEAN[a]} {cnt[LEAN[a]]}" for a, _ in NAMES))
json.dump(dict(cartan=cartan, posroots=posroots, heights=heights, weights=weights),
          open(os.path.join(HERE, "appendix_a.json"), "w"))
open(os.path.join(HERE, "receipt.txt"), "w").write("\n".join(lines) + "\n")

# ---------------------------------------------------------------- Lean text
def zl(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"

row_lines = []
for r in rows:
    row_lines.append(
        f"  ⟨{r['seq']}, {r['bits']}, {r['qbits']}, {zl(r['v'])}, {zl(r['rt'])}, {r['ht']}, "
        f"[{', '.join('.' + n for n in r['names'])}], {zl(r['fpi'])}, {zl(r['mask'])}⟩")
rows_text = "def rows : List Row := [\n" + ",\n".join(row_lines) + "]\n"
name_ctors = "inductive Name where\n  | " + " | ".join(n for _, n in NAMES) + "\n  deriving DecidableEq, Repr\n"
all_names = "def allNames : List Name :=\n  [" + ", ".join("." + n for _, n in NAMES) + "]\n"
counts = "def appendixCounts : List ℕ :=\n  " + zl([cnt[n] for _, n in NAMES]) + "\n"

pos_text = ("def posRoots : List (List ℤ) := [\n" +
            ",\n".join("  " + zl(p) for p in posroots) + "]\n")
cart_text = "def cartan : List (List ℤ) :=\n  [" + ",\n   ".join(zl(c) for c in cartan) + "]\n"
path_text = ("def paths : List (List (Fin 8)) := [\n" +
             ",\n".join("  " + zl(words[k]) for k in range(120)) + "]\n")
fano_text = ("def fanoTable : List (List (List (Fin 7))) := [\n" +
             ",\n".join("  [" + ", ".join(zl(t) for t in fano[k]) + "]" for k in range(1, 31)) + "]\n")

def splice(path, tag, text):
    s = open(path).read()
    a, b = f"-- BEGIN GENERATED {tag}\n", f"-- END GENERATED {tag}\n"
    i, j = s.index(a) + len(a), s.index(b)
    open(path, "w").write(s[:i] + text + s[j:])

splice(os.path.join(ROOT, "YMGap", "E8Names.lean"), "names", name_ctors + "\n" + all_names + "\n" + counts)
splice(os.path.join(ROOT, "YMGap", "E8Names.lean"), "rows", rows_text)
splice(os.path.join(ROOT, "YMGap", "E8Names.lean"), "fano", fano_text)
splice(os.path.join(ROOT, "YMGap", "E8Paths.lean"), "appendixA", cart_text + "\n" + pos_text + "\n" + path_text)
print("spliced")
