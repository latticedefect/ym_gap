# (C): is the plane of eq. (3)'s X, Y an eigenplane of the element C of PetrieRings (row coordinates)? Run from ym_gap/.
import json
F = json.load(open('scratch_petrie/found.json'))
M = matrix(QQ, F['M4']) / 4
R = RealField(200)
phi = (1 + sqrt(R(5))) / 2
s60 = sin(2*pi.n(200)/60); s30 = sin(2*pi.n(200)/30); s15 = sin(2*pi.n(200)/15)
X = vector(R, [s60/2, 1/4, 0, -phi/4, -phi^3*s60/2, 1/4, 0, phi/4])
Y = vector(R, [0, -phi^2*s30/2, phi*(s30 - s15)/2, s15/2, 0, phi^2*s30/2, phi*(s30 + s15)/2, s15/2])
P = matrix(R, [X, Y])
Mr = M.change_ring(R)
# invariance: rows of P*M in the row space of P?  (P M^T acting on columns: X . (M v) = (M^T X) . v)
for k in range(1, 30):
    Q = (Mr^k).transpose()
    A = matrix(R, [Q * X, Q * Y])
    res = (A - (A * P.transpose()) * (P * P.transpose()).inverse() * P).norm()
    if res < 1e-30: print('plane invariant under (M^T)^k for k =', k)
# eigen-angles of M on the plane spanned by X, Y if invariant under M^T
B = json.load(open('scratch_e8_appendix/appendix_b.json'))
roots = [vector(QQ, [int(round(2*x)) for x in r['e8']]) for r in B if sum(int(round(2*x))^2 for x in r['e8']) == 8]
r2 = sorted(set(round(float((X*v.change_ring(R))^2 + (Y*v.change_ring(R))^2), 9) for v in roots))
print('distinct squared radii in the (X, Y) plane:', len(r2), r2)
# Find a Coxeter element C' of the lattice that rotates the (X, Y) plane: map each root to the root whose projection is
# the rotated projection.
proj = {tuple(v): (X*v.change_ring(R), Y*v.change_ring(R)) for v in roots}
pts = list(proj.items())
print('projection injective:', len(set((round(float(a),9), round(float(b),9)) for _, (a, b) in pts)) == 240)
srm = [[2,-2,0,0,0,0,0,0],[0,2,-2,0,0,0,0,0],[0,0,2,-2,0,0,0,0],[0,0,0,2,-2,0,0,0],
       [-1,-1,-1,-1,-1,-1,-1,-1],[0,0,0,0,0,2,2,0],[0,0,0,0,2,-2,0,0],[0,0,0,0,0,2,-2,0]]
S = matrix(QQ, srm).transpose()
nX = X.norm(); nY = Y.norm(); print('|X|, |Y|, X.Y:', nX.n(30), nY.n(30), (X*Y).n(30))
def find_root(a, b):
    best = min(pts, key=lambda kv: (kv[1][0]-a)^2 + (kv[1][1]-b)^2)
    return vector(QQ, best[0]), ((best[1][0]-a)^2 + (best[1][1]-b)^2)
for j in [1]:
    th = 2*pi.n(200)*j/30
    for sgn in [1, -1]:
        c, s = cos(th), sgn*sin(th)
        imgs = []; err = 0
        for col in range(8):
            v = S.column(col); a, b = proj[tuple(v)]
            w, e = find_root(c*a - s*b, s*a + c*b); imgs.append(w); err = max(err, e)
        Cp = matrix(QQ, imgs).transpose() * S.inverse()
        ok = all(tuple(Cp*v) in proj for v in roots)
        print('rotation j=%d sign %d: max err %.3e, maps roots to roots %s' % (j, sgn, float(err), ok))
        if ok:
            print('charpoly', Cp.charpoly(), ' Cp^30 = 1', Cp^30 == 1)
            Cs = S.inverse()*Cp*S; print('in simple coords integral', all(x in ZZ for x in Cs.list())); print(Cs)
            # relation to the element C of PetrieRings: conjugate?
            print("Cp == M^k for some k:", [k for k in range(30) if M^k == Cp])
            print('4 Cp:'); print(4*Cp)
