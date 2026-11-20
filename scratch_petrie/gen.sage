# Generate the Lean literals of YMGap/PetrieRings.lean in the paper's simple-root coordinates (E8Names.srm).
# Run from ym_gap/ after find.sage.
import json
F = json.load(open('scratch_petrie/found.json'))
B = json.load(open('scratch_e8_appendix/appendix_b.json'))
M = matrix(QQ, F['M4']) / 4
srm = [[2,-2,0,0,0,0,0,0],[0,2,-2,0,0,0,0,0],[0,0,2,-2,0,0,0,0],[0,0,0,2,-2,0,0,0],
       [-1,-1,-1,-1,-1,-1,-1,-1],[0,0,0,0,0,2,2,0],[0,0,0,0,2,-2,0,0],[0,0,0,0,0,2,-2,0]]
S = matrix(ZZ, srm).transpose()
C = S.inverse() * M * S
assert all(c in ZZ for c in C.list())
C = C.change_ring(ZZ)
P = {k: C^k for k in range(31)}
assert P[30] == 1 and P[15] == -1
G = P[6] + P[24]
assert G^2 + G - 1 == 0
roots = []
for r in B:
    v = [int(round(2*x)) for x in r['e8']]
    if sum(t*t for t in v) == 8:
        rt = [int(x) for x in r['rt']]
        assert S * vector(rt) == vector(v)
        roots.append(tuple(rt))
R = set(roots)
seen = set(); rings = []
for x in roots:
    if x in seen: continue
    orb = [x]; y = tuple(C * vector(x))
    while y != x: orb.append(y); y = tuple(C * vector(y))
    rings.append(orb); seen |= set(orb)
assert [len(o) for o in rings] == [30]*8 and seen == R
def mat(Mx): return '!![' + ';\n     '.join(', '.join(str(c) for c in row) for row in Mx.rows()) + ']'
out = {}
for k in [1,2,3,4,5,6,7,8,10,12,15,24]: out[k] = mat(P[k])
with open('scratch_petrie/literals.txt', 'w') as f:
    for k, s in out.items(): f.write('-- C^%d\n%s\n\n' % (k, s))
    f.write('-- G\n%s\n\n' % mat(G))
    f.write('-- S\n%s\n\n' % mat(S))
    for i, o in enumerate(rings):
        f.write('-- ring %d\n[%s]\n\n' % (i, ', '.join('[' + ', '.join(str(c) for c in x) + ']' for x in o)))
print('C ='); print(C); print('G ='); print(G)
print('charpoly', C.charpoly(), ' det', C.det())
print('ring reps', [o[0] for o in rings])
print('max |entry| of powers', max(abs(c) for k in out for c in P[k].list()))
# the fold of S n as two integer 4x8 matrices: (foldS n).a = foldA n, (foldS n).b = foldB n
def foldIco(v):
    return (2*v[4], v[2]+v[6]-(v[1]-v[5]), v[1]+v[5]-(v[3]-v[7]), v[3]+v[7]-(v[2]-v[6]),
            v[0]-v[4], v[1]-v[5], v[3]-v[7], v[2]-v[6])
cols = [foldIco(list(S.column(j))) for j in range(8)]
FA = matrix(ZZ, 4, 8, lambda i, j: cols[j][i]); FB = matrix(ZZ, 4, 8, lambda i, j: cols[j][i+4])
assert FA * G == FB - FA and FB * G == FA
with open('scratch_petrie/literals.txt', 'a') as f:
    f.write('-- FA\n%s\n\n-- FB\n%s\n\n' % (mat(FA), mat(FB)))
print('FA'); print(FA); print('FB'); print(FB)
