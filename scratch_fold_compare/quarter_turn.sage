# Third part, on the results of compare.sage: the lattice symmetry h carrying the plane of R to that of Rbar
# (Galois partner = perpendicular plane) is a quarter turn, h^2 = -1; the frame change that goes with it; and the
# same for Moxness's Pi through g.  Run from ym_gap/:  sage scratch_fold_compare/quarter_turn.sage
import json, itertools
K.<s> = QuadraticField(5)
phi = (1 + s)/2; vphi = phi - 1; sig = K.hom([-s])
R = matrix(K, [[1, phi, 0, -1, phi, 0, 0, 0], [phi, 0, 1, phi, 0, -1, 0, 0], [0, 1, phi, 0, -1, phi, 0, 0],
               [0, 0, 0, 0, 0, 0, phi^2, 1/phi]])
Rb = R.apply_map(sig)
Pi = matrix(K, [[phi, 0, 0, 0, vphi^2, 0, 0, 0], [0, vphi, 1, 0, 0, -vphi, 1, 0], [0, 1, 0, vphi, 0, 1, 0, -vphi],
                [0, 0, vphi, 1, 0, 0, -vphi, 1]])
Pib = Pi.apply_map(sig)
d = json.load(open('scratch_fold_compare/compare.json'))
g = matrix(QQ, [[QQ(x) for x in r] for r in d['g_R']]).change_ring(K)
h = matrix(QQ, [[QQ(x) for x in r] for r in d['R->Rbar']['h']]).change_ring(K)
I8 = identity_matrix(K, 8)
res = {}
res['h_sq_minus_one'] = bool(h*h == -I8)
U2 = Rb*h*R.T/(5 + s)
res['Rbar_h_eq_U2_R'] = bool(Rb*h == U2*R)
res['U2'] = [[str(x) for x in r] for r in U2.rows()]
res['U2_U2t'] = str((U2*U2.T)[0, 0])
hP = g.T*h*g
res['hPi_sq_minus_one'] = bool(hP*hP == -I8)
U3 = Pib*hP*Pi.T/(5 - s)
res['Pibar_hPi_eq_U3_Pi'] = bool(Pib*hP == U3*Pi)
res['hPi'] = [[str(x) for x in r] for r in hP.rows()]
res['U3'] = [[str(x) for x in r] for r in U3.rows()]
res['U3_U3t'] = str((U3*U3.T)[0, 0])
roots = []
for i, j in itertools.combinations(range(8), 2):
    for a, b in itertools.product((1, -1), repeat=2):
        v = [0]*8; v[i], v[j] = a, b; roots.append(vector(K, v))
for sg in itertools.product((1, -1), repeat=8):
    if sg.count(-1) % 2 == 0: roots.append(vector(K, [K(x)/2 for x in sg]))
n = lambda X, v: (X*v).dot_product(X*v)
res['h_roots_to_roots'] = all(h*r in roots for r in roots)
res['R_shell_of_hr_is_conjugate_scaled'] = sorted(set(str(n(R, h*r)/sig(n(R, r))) for r in roots))
res['Pi_shell_of_hr_over_conjugate'] = sorted(set(str(n(Pi, hP*r)/sig(n(Pi, r))) for r in roots))
json.dump(res, open('scratch_fold_compare/quarter_turn.json', 'w'), indent=1)
print(json.dumps(res, indent=1))
