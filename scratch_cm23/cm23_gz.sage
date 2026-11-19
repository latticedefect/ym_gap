# Gross–Zagier at the two special points, and the CM divisor in Gross's form (divisor, weights w = |Aut|/2).
R.<x> = ZZ[]
H = R(hilbert_class_polynomial(-23))
print("H(0)    =", H(0), "=", factor(H(0)))
print("H(1728) =", H(1728), "=", factor(H(1728)))
print("disc H  =", factor(H.discriminant()))
B = matrix(ZZ, [[0,0,3],[0,1,2],[1,1,1]]); m = vector(ZZ, [2,3,6]); w = vector(ZZ, [3,2,1])
d = vector(ZZ, [0,1,2]); c = 11*d - (d*vector([1,1,1]))*m
print("divisor d =", d, " cusp part c = 11d - deg(d) m =", c, " deg c =", sum(c))
Bt = B.transpose(); print("B^T c =", Bt*c, " (B^T)^2 c + B^T c == c:", Bt*Bt*c + Bt*c == c)
print("det[c, B^T c] on coords 0,1:", matrix([[c[0], (Bt*c)[0]],[c[1], (Bt*c)[1]]]).det())
print("height <c,c>_w =", sum(w[i]*c[i]^2 for i in range(3)))
K.<s5> = QuadraticField(5); al = (-1+s5)/2; be = (-1-s5)/2
ca = (Bt*c - be*c)/(al-be); cb = c - ca
print("components:", ca, "|", cb, " heights:", sum(w[i]*ca[i]^2 for i in range(3)), sum(w[i]*cb[i]^2 for i in range(3)))
