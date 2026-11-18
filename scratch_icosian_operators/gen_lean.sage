# Data for YMGap/IcosianOperators.lean, from compute.json (made by compute.sage); checks P * T_pi = 2^12 t_pi P
# with T_pi the sum over the coset representatives, and writes the GENERATED blocks.
# Run from ym_gap/:  sage scratch_icosian_operators/gen_lean.sage
import json
d = json.load(open('scratch_icosian_operators/compute.json'))
H = json.load(open('scratch_icosian_operators/halfsteps.json'))
K.<s> = QuadraticField(5); phi = (1+s)/2
F.<I> = K.extension(x^2 + 1)
def coord(x, k): return F(x[k] + x[k+4]*phi)
def mat2(x):
    x0, x1, x2, x3 = [coord(x, k) for k in range(4)]
    return matrix(F, [[x0 + x1*I, x2 + x3*I], [-x2 + x3*I, x0 - x1*I]])
R.<X, Y> = F[]
def symmat(n, x):
    m = mat2(x); cols = []
    for k in range(n + 1):
        f = (m[0,0]*X + m[1,0]*Y)^(n - k) * (m[0,1]*X + m[1,1]*Y)^k
        cols.append([f.monomial_coefficient(X^(n - i)*Y^i) for i in range(n + 1)])
    return matrix(F, cols).T
units = [tuple(u) for u in d['units']]
P = sum(symmat(12, u) for u in units)
def kphi(k):   # k in K -> (a, b) with k = a + b phi
    a, b = k[0] - k[1], 2*k[1]
    assert a in ZZ and b in ZZ; return int(a), int(b)
def zphii(z):  # z in F -> (a, b, c, d): (a + b phi) + (c + d phi) i
    re, im = z.list(); return kphi(K(re)) + kphi(K(im))
tv = {'2': -100, 'phi_sqrt5': -810 - 360*s, '3+phi': 21492 + 9576*s}
for nm, t in tv.items():
    T = sum(symmat(12, tuple(a)) for a in d['reps'][nm])
    assert P*T == 2^12*t*P, nm
    print('P T =', '2^12 *', t, '* P at norm', nm, ': ok;  t =', kphi(K(t)))
def ico(x): return '⟨%s⟩' % ', '.join(str(int(c)) for c in x)
def lst(name, xs, ty='Ico'):
    body = ',\n  '.join(ico(x) for x in xs)
    return 'def %s : List %s := [\n  %s]\n' % (name, ty, body)
P_cols = [[P[i, k] for i in range(13)] for k in range(13)]
ptxt = 'def P12 : List (List Zφi) := [\n' + ',\n'.join(
    '  [' + ', '.join('⟨%d, %d, %d, %d⟩' % zphii(z) for z in col) + ']' for col in P_cols) + ']\n'
names = {'2': 'Two', 'phi_sqrt5': 'Sqrt5', '3+phi': 'Eleven'}
blocks = {'units': lst('units', units)}
blocks['P12'] = ptxt
for nm, tag in names.items():
    blocks['reps' + tag] = lst('reps' + tag, d['reps'][nm]) + 'def cert%s : List (List ℤ) := [\n  %s]\n' % (
        tag, ',\n  '.join('[' + ', '.join(str(c) for c in row) + ']' for row in d['cert'][nm]))
    blocks['half' + tag] = lst('halfSteps' + tag, H[nm])
blocks['basis'] = 'def basisIdx : List ℕ := [%s]\n' % ', '.join(str(i) for i in d['basis'])
p = 'YMGap/IcosianOperators.lean'
src = open(p).read()
for tag, text in blocks.items():
    a, b = '-- BEGIN GENERATED %s\n' % tag, '-- END GENERATED %s\n' % tag
    i, j = src.index(a) + len(a), src.index(b)
    src = src[:i] + text + src[j:]
open(p, 'w').write(src)
print('spliced', list(blocks))
