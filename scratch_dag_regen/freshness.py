#!/usr/bin/env python3
"""Content-based olean freshness (2026-11-21). Read-only.

Source mtimes are not usable alone: 81 sources share the mtime 2026-11-16 16:32:18 (a checkout re-applied the
sparse patterns and rewrote them). For each module the time e at which its present text came to be is bounded:
  e <= min(source mtime, time of the last commit that changed it)      (clean tracked file)
  e  = source mtime                                                     (untracked or modified)
  e  > time of the commit before that (the text differs from it)       (lower bound)
An olean written at o is FRESH if o >= the upper bound of e, STALE if o < the lower bound, else AMBIGUOUS
(compiled between the previous commit and the last one: the usual compile-then-commit order).
A module is also stale when the text of a module it imports (transitively, via stale) came to be after its olean.
"""
import pathlib, re, subprocess, sys
ROOT = pathlib.Path(__file__).resolve().parent.parent
LIB = ROOT / ".lake/build/lib/lean/YMGap"
mods = sorted(p.stem for p in (ROOT / "YMGap").glob("*.lean"))
def git(*a): return subprocess.run(["git", *a], cwd=ROOT, capture_output=True, text=True).stdout
dirty = set()
import os
DOC_ONLY = set(os.environ.get("DOC_ONLY", "").split())
for line in git("status", "--porcelain", "--", "YMGap").splitlines():
    p = line[3:].strip()
    if p.startswith("ym_gap/"): p = p[len("ym_gap/"):]
    if p.startswith("YMGap/") and p.endswith(".lean"): dirty.add(pathlib.Path(p).stem)
imps, hi, lo, o = {}, {}, {}, {}
for m in mods:
    src = ROOT / "YMGap" / f"{m}.lean"
    imps[m] = [i[6:] for i in re.findall(r"^import (YMGap\.\S+)", src.read_text(), re.M)]
    mt = src.stat().st_mtime
    ol = LIB / f"{m}.olean"
    o[m] = ol.stat().st_mtime if ol.exists() else None
    if m in dirty:
        hi[m] = lo[m] = mt
    else:
        ts = [int(x) for x in git("log", "--format=%ct", "-n", "2", "--", f"YMGap/{m}.lean").split()]
        if not ts:
            hi[m] = lo[m] = mt
        else:
            hi[m] = min(mt, ts[0]); lo[m] = ts[1] if len(ts) > 1 else 0
            if m in DOC_ONLY:   # the last commit changed the module docstring only (checked with git diff)
                lo[m] = 0
order, seen = [], set()
def visit(m):
    if m in seen: return
    seen.add(m)
    for d in imps[m]:
        if d in imps: visit(d)
    order.append(m)
for m in mods: visit(m)
need, amb = {}, {}
for m in order:
    if o[m] is None: need[m] = "no olean"; continue
    if o[m] < lo[m]: need[m] = "source changed after olean"; continue
    for d in imps[m]:
        if d in need: need[m] = f"imports {d}, which is recompiled"; break
        if o[d] is not None and lo[d] > o[m]: need[m] = f"import {d} changed after this olean"; break
    else:
        if o[m] < hi[m]: amb[m] = "olean between the last two commits of the source"
        else:
            for d in imps[m]:
                if hi[d] > o[m]: amb[m] = f"import {d} may have changed after this olean"; break
import datetime
f = lambda t: datetime.datetime.fromtimestamp(t).strftime("%m-%d %H:%M") if t else "-"
print("modules", len(mods), "dirty", sorted(dirty))
print("\nNEED (in order):")
for m in order:
    if m in need: print(f"  {m}: {need[m]}  [olean {f(o[m])}, text in ({f(lo[m])}, {f(hi[m])}]]")
print("\nAMBIGUOUS:")
for m in order:
    if m in amb: print(f"  {m}: {amb[m]}  [olean {f(o[m])}, text in ({f(lo[m])}, {f(hi[m])}]]")
