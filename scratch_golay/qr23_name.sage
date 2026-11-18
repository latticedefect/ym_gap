# Which of Sage's binary quadratic-residue codes of length 23 is the span of the shifts of the indicator of the squares?
F = GF(2); p = 23
Q = sorted(set((x * x) % p for x in range(1, p)))
def shift(S, k):
    v = [0] * p
    for s in S: v[(s + k) % p] = 1
    return v
span = matrix(F, [shift(Q, k) for k in range(p)]).row_space()
C1 = codes.QuadraticResidueCode(p, F)
C2, C3 = codes.QuadraticResidueCodeOddPair(p, F)[0], codes.QuadraticResidueCodeOddPair(p, F)[1]
print('equals QuadraticResidueCode(23, GF(2)):', span == C1.generator_matrix().row_space())
print('dims of the odd pair:', C2.dimension(), C3.dimension())
P = PolynomialRing(F, 'x'); x = P.gen()
g = C1.generator_polynomial() if hasattr(C1, 'generator_polynomial') else None
print('Sage QR generator polynomial:', g)
print('x^23 - 1 =', factor(x^23 - 1))
