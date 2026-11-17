# Receipt for YMGap/Level167Curves.lean: the fifteen supersingular j's mod 167 in GF(167)[i], Phi_2 on them,
# Frobenius as the flip (4 6)(7 8), and the spectrum of B_2(167) on the flip-odd and flip-even sectors.
p = 167
from sage.schemes.elliptic_curves.ell_finite_field import supersingular_j_polynomial
F.<i> = GF(p^2, modulus=x^2 + 1)
S = supersingular_j_polynomial(p).change_ring(F)
roots = sorted(S.roots(multiplicities=False), key=str)
print("supersingular_j_polynomial(167): degree", S.degree(), " roots in GF(167^2) (+ 0, 1728 if supersingular):")
print("p mod 3 =", p % 3, " p mod 4 =", p % 4)
# ours, in the row order of brandt167: (a, b) means a + b i
ours = [(58,0),(89,0),(59,0),(131,0),(88,22),(30,0),(88,145),(79,140),(79,27),(112,0),(15,0),(0,0),(132,0),(27,0),(151,0)]
J = [F(a) + F(b)*i for (a, b) in ours]
ss = set(S.roots(multiplicities=False)) | {F(0), F(1728)}
print("number of supersingular j's:", len(ss), " ours all supersingular:", all(j in ss for j in J), " distinct:", len(set(J)) == 15)
print("j_0 = 1728:", J[0] == F(1728), "  j_11 = 0:", J[11] == F(0))
# Phi_2 (FLT's phiTwo): the neighbours of j_k are the roots of Phi_2(j_k, Y), counted with multiplicity
R.<X, Y> = ZZ[]
Phi2 = Y^3 + (-X^2 + 1488*X - 162000)*Y^2 + (1488*X^2 + 40773375*X + 8748000000)*Y + (X^3 - 162000*X^2 + 8748000000*X - 157464000000000)
Bt = matrix(ZZ, [
 [1,2,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,0,1,1,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0,1,0,1,0,0,0],
 [0,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,0,0,1,0,1,0,0,1,0,0,0,0,0,0],[0,0,0,0,1,0,1,0,0,0,1,0,0,0,0],
 [0,0,0,1,0,1,0,1,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,0,0,0,1,0,0,1,0,0,0,0,0,1,0],
 [0,0,1,0,0,0,0,0,0,0,1,0,1,0,0],[0,0,0,0,0,1,0,0,0,1,0,0,0,0,1],[0,0,3,0,0,0,0,0,0,0,0,0,0,0,0],
 [0,0,0,0,0,0,0,0,0,1,0,0,2,0,0],[0,0,0,0,0,0,0,1,1,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1,0,0,1,1]])
P.<T> = F[]
ok = True
for k in range(15):
    coeffs = [Phi2.coefficient({Y: d}) for d in range(4)]
    poly = sum(P(coeffs[d].univariate_polynomial().change_ring(F)(J[k])) * T^d if coeffs[d].degree() > 0 else F(coeffs[d].constant_coefficient()) * T^d for d in range(4))
    target = prod((T - J[l])^Bt[k, l] for l in range(15))
    ok = ok and (poly == target)
print("Phi_2(j_k, Y) = prod_l (Y - j_l)^B[k,l] for all k:", ok)
# Frobenius
sigma = [0,1,2,3,6,5,4,8,7,9,10,11,12,13,14]
print("j_sigma(k) = j_k^167 for all k:", all(J[sigma[k]] == J[k]^p for k in range(15)), "  fixed:", sum(1 for k in range(15) if sigma[k] == k))
print("in GF(167):", [k for k in range(15) if J[k]^p == J[k]])
# B_2(167) from Sage and ours
B = BrandtModule(p)
print("monodromy weights:", B.monodromy_weights())
print("charpoly ours:", Bt.charpoly().factor())
print("charpoly Sage hecke_matrix(2):", B.hecke_matrix(2).charpoly().factor())
# the two sectors: odd = span(e4 - e6, e7 - e8)
Pm = matrix(QQ, 15, 15, lambda a, b: 1 if sigma[a] == b else 0)
odd = (Pm + 1).right_kernel()
even = (Pm - 1).right_kernel()
Bq = Bt.change_ring(QQ)
print("odd sector dimension:", odd.dimension(), " even:", even.dimension())
Bo = matrix(QQ, [odd.coordinate_vector(Bq * v) for v in odd.basis()]).transpose()
Be = matrix(QQ, [even.coordinate_vector(Bq * v) for v in even.basis()]).transpose()
print("B on odd sector, charpoly:", Bo.charpoly().factor())
print("B on even sector, charpoly:", Be.charpoly().factor())
ev = sorted([e for e in Be.charpoly().roots(AA, multiplicities=False)], reverse=True)
print("even-sector eigenvalues:", [e.n(digits=6) for e in ev])
lam = max(abs(e) for e in ev if e != 3)
print("largest |eigenvalue| off the constants, even sector:", lam.n(digits=6), "  rate (lam/3)^2 =", (lam/3)^2 .n(digits=6))
print("odd-sector rate (phi/3)^2 = (3+sqrt5)/18 =", ((3 + sqrt(5))/18).n(digits=6), "  8/9 =", (8/9).n(digits=6))
