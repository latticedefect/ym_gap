#!/usr/bin/env python3
"""Which files a commit changed only inside comments (2026-11-21). Read-only; local objects only.
    doc_only.py <old> <new> [paths...]   (paths default: the YMGap/*.lean the commit pair changed)"""
import os, re, subprocess, sys
env = dict(os.environ, GIT_NO_LAZY_FETCH="1")
def git(*a): return subprocess.run(["git", *a], capture_output=True, text=True, env=env)
def strip(t):
    out, i, depth = [], 0, 0
    while i < len(t):
        if t.startswith("/-", i): depth += 1; i += 2; continue
        if depth and t.startswith("-/", i): depth -= 1; i += 2; continue
        if not depth and t.startswith("--", i):
            j = t.find("\n", i); i = len(t) if j < 0 else j; continue
        if not depth: out.append(t[i])
        i += 1
    return re.sub(r"\s+", " ", "".join(out)).strip()
old, new = sys.argv[1], sys.argv[2]
paths = sys.argv[3:] or [p for p in git("diff", "--name-only", old, new, "--", "YMGap").stdout.split()
                         if p.endswith(".lean")]
for p in paths:
    a, b = git("show", f"{old}:{p}"), git("show", f"{new}:{p}")
    if a.returncode or b.returncode:
        print("UNKNOWN", p, (a.stderr or b.stderr).strip()[:80]); continue
    print("DOC-ONLY" if strip(a.stdout) == strip(b.stdout) else "CODE", p)
