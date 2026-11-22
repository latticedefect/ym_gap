# Adjoint representation of SU(2) on the Pauli basis: Ad_ij = (1/2) tr(s_i U s_j U^dagger)
K.<i> = QuadraticField(-1)
R.<a1,a2,b1,b2> = PolynomialRing(K)
def conj(p):
    # coefficients conjugated; variables real
    return sum(c.conjugate()*m for c,m in zip(p.coefficients(), p.monomials()))
a = a1 + i*a2; b = b1 + i*b2
U = matrix(R, [[a, b], [-conj(b), conj(a)]])
Ud = matrix(R, [[conj(U[j,k]) for j in range(2)] for k in range(2)])
s = [matrix(R,[[0,1],[1,0]]), matrix(R,[[0,-i],[i,0]]), matrix(R,[[1,0],[0,-1]])]
Ad = matrix(R, 3, 3, lambda p,q: ((s[p]*U*s[q]*Ud).trace())/2)
print(Ad)
print("trace:", Ad.trace(), " vs (trU)^2-1:", expand((U.trace())^2 - (a1^2+a2^2+b1^2+b2^2)))
print("det:", factor(Ad.det()))
