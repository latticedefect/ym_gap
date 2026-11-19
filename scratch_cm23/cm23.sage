# The Hilbert class polynomial of discriminant -23 and its reduction mod 23 onto the supersingular j's.
R.<x> = ZZ[]
H = R(hilbert_class_polynomial(-23))
print("H_{-23} =", H)
G = (x - 3) * (x - 19)^2
Q = (H - G)
assert all(c % 23 == 0 for c in Q.list())
print("R = (H - (x-3)(x-19)^2)/23 =", Q // 23)
print("H mod 23 =", H.change_ring(GF(23)).factor())
# the multiplicity vector on (0, 1728, 19) and its part off the constants (masses 2, 3, 6)
B = matrix(ZZ, [[0,0,3],[0,1,2],[1,1,1]]); m = vector(QQ, [2, 3, 6]); v = vector(QQ, [0, 1, 2])
mean = (m * v) / sum(m); u = 11 * (v - mean * vector(QQ, [1,1,1]))
print("mean", mean, " u = 11(v - mean) =", u, " B^2 u + B u == u:", B*B*u + B*u == u)
