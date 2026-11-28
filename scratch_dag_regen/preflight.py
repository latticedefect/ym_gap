#!/usr/bin/env python3
"""Pre-flight for the dag regeneration (2026-11-21): imports, areas, olean freshness. Read-only."""
import pathlib, re, sys
ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import graph
LIB = ROOT / ".lake/build/lib/lean/YMGap"
mods = graph.modules()
root = set(re.findall(r"^import YMGap\.(\S+)", (ROOT / "YMGap.lean").read_text(), re.M))
area_of, unfiled, ghosts = graph.areas({"YMGap." + m for m in mods})
imps = {}
for m in mods:
    txt = (ROOT / "YMGap" / f"{m}.lean").read_text()
    imps[m] = [i[len("YMGap."):] for i in re.findall(r"^import (YMGap\.\S+)", txt, re.M)]
print("modules:", len(mods))
print("not imported by YMGap.lean:", sorted(set(mods) - root))
print("imported but no file:", sorted(root - set(mods)))
print("unfiled:", unfiled)
print("ghosts:", ghosts)
# topological order
order, seen = [], set()
def visit(m):
    if m in seen: return
    seen.add(m)
    for d in imps.get(m, []): visit(d)
    order.append(m)
for m in mods: visit(m)
def mt(p): return p.stat().st_mtime if p.exists() else None
stale = set()
missing = []
for m in order:
    if m not in imps: continue
    o = LIB / f"{m}.olean"
    src = mt(ROOT / "YMGap" / f"{m}.lean")
    om = mt(o)
    why = None
    if om is None:
        why = "missing"; missing.append(m)
    elif om < src:
        why = "older than source"
    else:
        for d in imps[m]:
            dm = mt(LIB / f"{d}.olean")
            if d in stale or dm is None or dm > om:
                why = f"older than (or dep stale) {d}"; break
    if why:
        stale.add(m); print("NEEDS:", m, "-", why)
print("rebuild order:", [m for m in order if m in stale])
