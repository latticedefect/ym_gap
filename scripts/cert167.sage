# scripts/cert167.sage — the data of YMGap/LatticeClasses.lean at level 167.
#
#   sage scripts/cert167.sage        # half-steps of norm 2
#   sage scripts/cert167.sage 3      # half-steps of norm 3
#
# Prints the Brandt matrix B_q(167), the masses, and a certificate for the bound of Ramanujan at (167, q):
# N * G = sum_k a_k v_k v_k^T with a_k >= 0, where G = T (4q M - B^T M B) + (q - 1)^2 m m^T, T = sum(m).
# G is the form of "sum m (Bu)^2 <= 4q sum m u^2 on the u with sum m u = 0"; its kernel is the constants.
# Sage leaves a file scripts/cert167.sage.py behind; delete it.
import sys
q = int(sys.argv[1]) if len(sys.argv) > 1 else 2
p = 167
B = BrandtModule(p); T = B.hecke_matrix(q); w = B.monodromy_weights()
m = vector(ZZ, [6 // x for x in w]); M = diagonal_matrix(m); Tot = sum(m)
h = B.dimension()
assert all(sum(r) == q + 1 for r in T.rows())
assert all(m[i] * T[i, j] == m[j] * T[j, i] for i in range(h) for j in range(h))
G = Tot * (4 * q * M - T.transpose() * M * T) + (q - 1)**2 * m.column() * m.row()
assert G * vector([1] * h) == 0
S = G.change_ring(QQ); ds = []; ls = []
for k in range(h - 1):
    d = S[k, k]; assert d > 0
    l = S.column(k) / d; ds.append(d); ls.append(l); S = S - d * l.column() * l.row()
assert S == 0
vs = []; coefs = []
for d, l in zip(ds, ls):
    c = lcm([x.denominator() for x in l]); v = (c * l).change_ring(ZZ); vs.append(v); coefs.append(d / c**2)
N = lcm([x.denominator() for x in coefs]); a = [ZZ(N * x) for x in coefs]
assert all(x >= 0 for x in a)
assert N * G == sum(a[k] * vs[k].column() * vs[k].row() for k in range(h - 1))
ev = sorted(abs(x) for x in T.change_ring(RDF).eigenvalues())
print("-- level %d, norm %d: %d classes, total mass %d, largest |eigenvalue| off the constants %.4f, 2 sqrt q = %.4f"
      % (p, q, h, Tot, ev[-2], float(2 * sqrt(q))))
print("-- N has %d digits, the a_k at most %d, the entries of the v_k at most %d"
      % (len(str(N)), max(len(str(x)) for x in a), max(len(str(abs(x))) for v in vs for x in v)))
print("table :=\n  ![" + ",\n    ".join("![" + ", ".join(str(x) for x in r) + "]" for r in T.rows()) + "]")
print("mass := ![" + ", ".join(str(x) for x in m) + "]")
print("N := %s" % N)
print("a := ![" + ", ".join(str(x) for x in a) + "]")
print("V :=\n  ![" + ",\n    ".join("![" + ", ".join(str(x) for x in v) + "]" for v in vs) + "]")
