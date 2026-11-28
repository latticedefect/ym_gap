#!/usr/bin/env python3
"""Content check of an olean against the present source through its .ilean (2026-11-21). Read-only.
An .ilean written with the olean records, for every declaration, the line and column of its name. If the present
source has, at each recorded line and column, the last component of that name, and the source declares no
theorem/def/structure name the .ilean lacks, the olean was compiled from text with the same declarations at the
same places. Prints MATCH / MISMATCH per module (modules whose .ilean is not the olean's age are skipped)."""
import json, pathlib, re, sys
ROOT = pathlib.Path(__file__).resolve().parent.parent
LIB = ROOT / ".lake/build/lib/lean/YMGap"
DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:private |protected |noncomputable |partial |unsafe )*"
                  r"(?:theorem|lemma|def|abbrev|structure|class|inductive|instance)\s+([^\s:({\[]+)", re.M)
mods = sys.argv[1:] or sorted(p.stem for p in (ROOT / "YMGap").glob("*.lean"))
for m in mods:
    il, ol = LIB / f"{m}.ilean", LIB / f"{m}.olean"
    if not il.exists() or not ol.exists() or abs(il.stat().st_mtime - ol.stat().st_mtime) > 120:
        print(f"SKIP {m} (no .ilean of the olean's age)"); continue
    lines = (ROOT / "YMGap" / f"{m}.lean").read_text().split("\n")
    d = json.loads(il.read_text())["decls"]
    bad = []
    for name, pos in d.items():
        ln, col = pos[4], pos[5]          # selection range start (0-based line)
        last = name.split(".")[-1]
        if ln >= len(lines) or last not in lines[ln][col:col + len(last) + 40]:
            bad.append(name)
    src_names = set(DECL.findall("\n".join(lines)))
    il_last = {n.split(".")[-1] for n in d} | {n.split(".", 1)[-1] for n in d} | set(d)
    extra = sorted(n for n in src_names if n.split(".")[-1] not in il_last and n not in il_last)
    if bad or extra:
        print(f"MISMATCH {m}: {len(bad)} moved/absent {bad[:3]} ; {len(extra)} new {extra[:3]}")
    else:
        print(f"MATCH {m} ({len(d)} decls)")
