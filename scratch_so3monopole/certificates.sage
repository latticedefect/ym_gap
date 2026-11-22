# Certificates: for R in SO(3) with t = 1 + tr R, q' = (t, r01-r10, r20-r02, r12-r21) has
#   |q'|^2 = 4t  and  rot(q') = 4t R   modulo the ideal of R R^T = 1, R^T R = 1, det R = 1.
P = PolynomialRing(QQ, ['r%d%d'%(i,j) for i in range(3) for j in range(3)])
r = matrix(P, 3, 3, P.gens())
RRt = r*r.transpose(); RtR = r.transpose()*r
gens = []; names = []
for i in range(3):
    for j in range(i,3):
        gens.append(RRt[i,j] - (1 if i==j else 0)); names.append('hA%d%d'%(i,j))
for i in range(3):
    for j in range(i,3):
        gens.append(RtR[i,j] - (1 if i==j else 0)); names.append('hB%d%d'%(i,j))
gens.append(r.det() - 1); names.append('hdet')
I = P.ideal(gens)
def rot(a1,a2,b1,b2):
    return matrix(P, [[a1^2 - a2^2 - b1^2 + b2^2, 2*a1*a2 + 2*b1*b2, -2*a1*b1 + 2*a2*b2],
                      [-2*a1*a2 + 2*b1*b2, a1^2 - a2^2 + b1^2 - b2^2, 2*a2*b1 + 2*a1*b2],
                      [2*a1*b1 + 2*a2*b2, 2*a2*b1 - 2*a1*b2, a1^2 + a2^2 - b1^2 - b2^2]])
t = 1 + r.trace()
q = (t, r[0,1]-r[1,0], r[2,0]-r[0,2], r[1,2]-r[2,1])
def cert(f, label):
    assert f in I, label
    co = f.lift(I)
    terms = []
    for c, nm in zip(co, names):
        if c != 0:
            terms.append("(%s) * %s" % (str(c).replace('^','^'), nm))
    print(label, ":", " + ".join(terms) if terms else "0")
cert(sum(x^2 for x in q) - 4*t, "norm")
Rq = rot(*q)
for i in range(3):
    for j in range(3):
        cert(Rq[i,j] - 4*t*r[i,j], "e%d%d"%(i,j))
