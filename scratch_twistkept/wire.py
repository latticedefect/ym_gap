"""Apply this session's lines (TwistKept, Z2FluxFano) to a shared file's text, leaving other sessions' lines alone.
Used twice per file: on HEAD's version (staged with git hash-object / update-index) and on the working tree.
Usage: python3 scratch_twistkept/wire.py <path> <in> <out>"""
import sys

path, src, dst = sys.argv[1], sys.argv[2], sys.argv[3]
s = open(src).read()

def once(s, old, new):
    assert s.count(old) == 1, (path, old[:60], s.count(old))
    return s.replace(old, new)

if path == "YMGap.lean":
    s = once(s, "import YMGap.ConnectedStart\n",
             "import YMGap.ConnectedStart\nimport YMGap.TwistKept\nimport YMGap.Z2FluxFano\n")
elif path == "scripts/graph.py":
    s = once(s, "Z2Gauge TwoComponent ConnectedStart", "Z2Gauge TwoComponent ConnectedStart TwistKept Z2FluxFano")
elif path == "PLAN.md":
    old = "the discrete part's degenerate vacua keep the defect above `(29/16) log 2`.**"
    new = old + open("scratch_twistkept/plan_f7.txt").read().rstrip("\n")
    s = once(s, old, new)
elif path == "README.md":
    old = "The connected start is open, and the terminal at a\ngroup with several components is not reached by it.\n"
    new = old + "\n" + open("scratch_twistkept/readme.txt").read().rstrip("\n") + "\n"
    s = once(s, old, new)
else:
    raise SystemExit("unknown path " + path)
open(dst, "w").write(s)
