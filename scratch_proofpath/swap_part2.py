# Set the level-167 Part II aside (kept in a scratch file) and put the squeeze Part II in its place.
import sys
p = 'YMGap/ProofPath.lean'
src = open(p).read()
h0 = src.index('\n## Part II: the strong and the weak frequency in the code compression')
h1 = src.index('\n-/\n\nset_option autoImplicit false')
c0 = src.index('/-! ## Part II. The strong and the weak frequency in the code compression -/')
c1 = src.index('end hecke\n') + len('end hecke\n')
old_header = src[h0:h1]
old_code = src[c0:c1]
old_imports = 'import YMGap.StiffnessConnected\nimport YMGap.Ramanujan167a\nimport YMGap.ClassClock\nimport YMGap.HeckeStep\n'
assert src.startswith(old_imports)
open('scratch_proofpath/PartII_level167_set_aside.lean.txt', 'w').write(
    '-- Set aside 2026-11-21 (Tom: "you\'re ... doing finit again"); not used. Imports it needed:\n'
    '-- import YMGap.Ramanujan167a, import YMGap.ClassClock, import YMGap.HeckeStep\n\n'
    '/-! (module-docstring section)\n' + old_header + '\n-/\n\n' + old_code)
new_header = open('scratch_proofpath/new_part2_header.txt').read().rstrip('\n')
new_code = open('scratch_proofpath/new_part2_code.txt').read()
out = src[:h0] + new_header + src[h1:c0] + new_code + src[c1:]
out = out.replace(old_imports, 'import YMGap.StiffnessConnected\nimport YMGap.CubeSkeleton\nimport YMGap.E8Touch\n', 1)
assert len(out) > 0
open(p, 'w').write(out)
print(len(src), len(out))
