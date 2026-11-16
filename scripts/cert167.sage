# scripts/cert167.sage — run with `sage scripts/cert167.sage`; prints the data of YMGap/LatticeClasses.lean.
# Certificate for the bound at (167, 2): N * G = sum_k a_k v_k v_k^T with a_k >= 0,
# G = 83 (8 M - B^T M B) + m m^T, the form of "sum m (Bu)^2 <= 8 sum m u^2 off the constants".
B = BrandtModule(167); T = B.hecke_matrix(2); w = B.monodromy_weights()
m = vector(ZZ, [6 // x for x in w]); M = diagonal_matrix(m)
G = 83 * (8 * M - T.transpose() * M * T) + m.column() * m.row()
assert G * vector([1] * 15) == 0
S = G.change_ring(QQ); ds = []; ls = []
for k in range(14):
    d = S[k, k]; assert d > 0
    l = S.column(k) / d; ds.append(d); ls.append(l); S = S - d * l.column() * l.row()
assert S == 0
vs = []; coefs = []
for d, l in zip(ds, ls):
    c = lcm([x.denominator() for x in l]); v = (c * l).change_ring(ZZ); vs.append(v); coefs.append(d / c**2)
N = lcm([x.denominator() for x in coefs]); a = [ZZ(N * x) for x in coefs]
assert all(x >= 0 for x in a)
assert N * G == sum(a[k] * vs[k].column() * vs[k].row() for k in range(14))
print("N digits:", len(str(N)), " max a digits:", max(len(str(x)) for x in a), " max v digits:", max(len(str(abs(x))) for v in vs for x in v))
print("def cert167N : ℤ :=", N)
print("def cert167a : Fin 14 → ℤ := ![" + ", ".join(str(x) for x in a) + "]")
print("def cert167V : Fin 14 → Fin 15 → ℤ :=\n  ![" + ",\n    ".join("![" + ", ".join(str(x) for x in v) + "]" for v in vs) + "]")
