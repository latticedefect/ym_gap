"""The particle-symbol column of Moxness (2014) appendix B, for scratch_e8_matrices/E8Matrices.lean.

Sources:
  * every field but the overbar: the PDF's text layer, scratch_e8_appendix/appendix_b.txt
    (pdftotext -raw -f 21 -l 39 of rh-lean literature/papers/E8toH4fold.pdf), the lines between the row number and
    the Groups column; the hat glyphs are 'ï' = ∧ and 'î' = ∨ (checked against the rendered rows 1-9);
  * the overbar (antiparticle bar over the whole symbol), which the text layer does not carry: read by eye from the
    pages rendered at 400 dpi (pdftoppm -r 400), the symbol cell of each row cropped by its pdftotext -bbox position;
    BARRED below, the rows with the bar drawn.
Writes symbols.json and the Lean block symbols_lean.txt. Run from ym_gap/: python3 -I scratch_e8_matrices/symbols.py
"""
import json, os, re, collections
HERE = os.path.dirname(os.path.abspath(__file__))
L = [l.rstrip().split("\x0c")[-1] for l in open(os.path.join(HERE, "..", "scratch_e8_appendix", "appendix_b.txt"))]
anc = [i for i, l in enumerate(L) if l.startswith("0apggsscc")]
assert len(anc) == 256
hdr = []
for r, n in enumerate(anc):
    h = next(j for j in range(n - 1, max(n - 45, -1), -1) if re.match(r"^%d( |$)" % (r + 1), L[j]))
    hdr.append(h)

BARRED = ([2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34,
           38, 39, 40, 41, 45, 46, 47, 50, 52, 53, 54, 58, 59, 60, 62, 63, 64] +                      # 1-64
          [65, 69, 70, 71, 74, 78, 79, 80, 82, 83, 84, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105,
           109, 110, 111, 112, 113, 114, 115, 119, 120, 121] +                                         # 65-128
          [129, 130, 131, 132, 133, 134, 135, 139, 140, 141, 149, 150, 151, 163, 164, 165, 166, 167, 168, 169,
           170, 171, 172, 176, 180, 181, 182, 184, 185, 189, 190, 191] +                               # 129-192
          [196, 200, 201, 202, 206, 208, 209, 213, 214, 215, 220, 221, 222, 234, 239, 240, 245, 246, 247, 256])
BARS = "".join("1" if n in BARRED else "0" for n in range(1, 257))
assert len(BARS) == 256, len(BARS)

NAMES = {"Νe": "nuE", "ΝΜ": "nuMu", "ΝΤ": "nuTau", "e": "e", "Μ": "mu", "Τ": "tau", "u": "u", "d": "d", "c": "c",
         "s": "s", "t": "t", "b": "b", "W": "W", "B": "B"}
CHARGE = {"0": 0, "-": -3, "+": 3, "1\x903": 1, "-1\x903": -1, "2\x903": 2, "-2\x903": -2}
out = []
for r in range(256):
    seg = []
    for x in L[hdr[r]:anc[r]]:
        m = re.match(r"^(.*?)\s*9([A-Z0-9][A-Za-z0-9]*[,=].*)$", x)
        if m:
            if m.group(1): seg.append(m.group(1))
            break
        seg.append(x)
    first = seg[0].split(None, 1)
    assert first[0] == str(r + 1)
    toks = [first[1]] + seg[1:]
    q3 = CHARGE[toks[-1]]; hat = {"ï": "up", "î": "down"}[toks[-2]]; body = toks[:-2]
    nm = body[0]
    if nm == "Ex": name = "ex" + body[1]; rest = body[2:]
    elif nm == "Fx": name = "phix" + body[1]; rest = body[2:]
    elif nm == "Ω": name = "omega" + body[1]; rest = body[2:]  # U+2126 (Ohm sign) in the text layer
    elif nm in ("grg", "grb", "ggb"): assert body[1] == "_"; name = {"grg": "gRGbar", "grb": "gRBbar", "ggb": "gGBbar"}[nm]; rest = body[2:]
    elif nm == "e" and len(body) > 2 and body[2] == "Φ": name = "e" + body[1] + "phi"; rest = body[3:]
    else: name = NAMES[nm]; rest = body[1:]
    s = " ".join(rest)
    m = re.fullmatch(r'(?:(" ")|([wyrgbocm]))\s*([ldm])?\s*([LR])', s)
    assert m, (r + 1, s)
    col = "none" if m.group(1) else m.group(2)
    shade = m.group(3) or "none"
    out.append(dict(seq=r + 1, name=name, bar=BARS[r] == "1", q3=q3, col=col, shade=shade, hat=hat, hand=m.group(4)))
json.dump(out, open(os.path.join(HERE, "symbols.json"), "w"), indent=0)
print(collections.Counter(o["name"] for o in out))
lean = []
for o in out:
    lean.append("⟨.%s, %s, %d, .%s, .%s, .%s, .%s⟩" % (o["name"], "true" if o["bar"] else "false", o["q3"],
                ("c" + o["col"]) if o["col"] != "none" else "cnone", ("s" + o["shade"]) if o["shade"] != "none" else "snone",
                o["hat"], o["hand"]))
txt = "def symbols : List Sym := [\n" + ",\n".join("  " + ", ".join(lean[k:k + 4]) for k in range(0, 256, 4)) + "]\n"
open(os.path.join(HERE, "symbols_lean.txt"), "w").write(txt)
print(txt[:600])
