"""Insert symbols_lean.txt between the GENERATED markers of E8Matrices.lean (run from ym_gap/)."""
import os
HERE = os.path.dirname(os.path.abspath(__file__))
p = os.path.join(HERE, "E8Matrices.lean")
s = open(p).read()
a = s.index("-- BEGIN GENERATED symbols\n") + len("-- BEGIN GENERATED symbols\n")
b = s.index("-- END GENERATED symbols")
blk = open(os.path.join(HERE, "symbols_lean.txt")).read()
blk = blk.replace("def symbols : List Sym :=", "/-- The particle symbols of appendix B, row by row. -/\ndef symbols : List Sym :=")
open(p, "w").write(s[:a] + blk + s[b:])
print("inserted", blk.count("⟨"), "symbols")
