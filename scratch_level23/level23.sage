# Receipt for YMGap/Level23.lean: the supersingular j's mod 23, B_2(23), the masses, the golden identity.
p = 23
F = GF(p)
from sage.schemes.elliptic_curves.ell_finite_field import supersingular_j_polynomial
S = supersingular_j_polynomial(p)
print("supersingular_j_polynomial(23) =", S, " roots:", S.roots())
# j = 0 (p = 2 mod 3) and j = 1728 (p = 3 mod 4) are supersingular too
print("p mod 3 =", p % 3, " p mod 4 =", p % 4)
# Phi_2 classical modular polynomial (FLT's phiTwo), roots in Y over GF(23)
R.<X, Y> = ZZ[]
Phi2 = Y^3 + (-X^2 + 1488*X - 162000)*Y^2 + (1488*X^2 + 40773375*X + 8748000000)*Y + (X^3 - 162000*X^2 + 8748000000*X - 157464000000000)
js = [F(0), F(1728), F(19)]
P.<T> = F[]
for a in js:
    f = P([F(c) for c in Phi2.subs(X=ZZ(a)).polynomial(Y).list()])
    print("j =", a, " Phi2(j, Y) factors:", f.factor())
B = BrandtModule(p)
H = B.hecke_matrix(2)
print("BrandtModule(23).hecke_matrix(2) =\n", H)
print("monodromy weights:", B.monodromy_weights())
print("charpoly B2:", H.charpoly().factor())
print("eigenvalues:", [ (e, e.n(digits=6)) for e in H.charpoly().roots(QQbar, multiplicities=False)])
# genus of X0(23) = (#ss) - 1
print("genus X0(23):", Gamma0(23).genus())
# elliptic curve isogeny factor: newforms at level 23
print("newforms level 23 weight 2:", Newforms(23, 2, names='a'))
# Our table and masses
Bt = matrix(ZZ, [[0,0,3],[0,1,2],[1,1,1]])
m = vector(ZZ, [2,3,6])
print("ours: charpoly", Bt.charpoly().factor(), " row sums", [sum(r) for r in Bt.rows()])
print("diag(m) B symmetric:", (diagonal_matrix(m)*Bt).is_symmetric())
print("B^2 + B - 1 =\n", Bt^2 + Bt - 1)
