# The theta chain at 23, checked on the LMFDB pull (scratch_theta23/pull_2026-11-19.json).
import json
d = json.load(open('scratch_theta23/pull_2026-11-19.json'))
tau = d['forms']['1.12.a.a']; eta = d['forms']['23.1.b.a']
# 1. Wilton: Delta = eta(z) eta(23z) mod 23 (n coprime to 23, n <= 40)
bad = [n for n in range(1, 41) if n % 23 and (tau[n-1] - eta[n-1]) % 23]
print("Wilton tau(n) = a_n(23.1.b.a) mod 23 for n <= 40 coprime to 23; failures:", bad)
# 2. Brandt B_n(23) from theta: orders .1,.2,.6 (j = 0, 1728, 19; units 6, 4, 2), joins .3 (0-1728), .4 (0-19), .5 (1728-19)
L = {r['label'][-1]: r for r in d['lattices']}
units = {'0': 6, '1728': 4, '19': 2}; order = {'0': '1', '1728': '2', '19': '6'}
join = {frozenset(['0','1728']): '3', frozenset(['0','19']): '4', frozenset(['1728','19']): '5'}
cls = ['0', '1728', '19']
def B(n):
    M = matrix(ZZ, 3, 3)
    for a, i in enumerate(cls):
        for b, j in enumerate(cls):
            lab = order[i] if i == j else join[frozenset([i, j])]
            M[a, b] = L[lab]['theta'][2*n] // units[j]
    return M
B2 = B(2); B3 = B(3)
print("B_2 from theta:\n", B2); print("B_3 from theta:\n", B3)
print("Level23.brandt23 (Phi_2): rows j=0 [0,0,3], j=1728 [0,1,2], j=19 [1,1,1]; equal:", B2 == matrix(ZZ, [[0,0,3],[0,1,2],[1,1,1]]))
print("charpoly B_2:", B2.charpoly().factor(), "  charpoly B_3:", B3.charpoly().factor())
print("B_2 B_3 = B_3 B_2:", B2*B3 == B3*B2, "  traces vs 23.2.a.a: tr B_2 =", B2.trace(), "= 3 +", d['forms']['23.2.a.a_traces'][1], "; tr B_3 =", B3.trace(), "= 4 +", d['forms']['23.2.a.a_traces'][2])
# 3. the three ideal classes of Q(sqrt -23) land on the three supersingular curves?
H = hilbert_class_polynomial(-23)
print("H_{-23} =", H); print("H_{-23} mod 23 =", H.change_ring(GF(23)).factor())
print("supersingular j mod 23:", [j for j in GF(23) if EllipticCurve_from_j(j).is_supersingular()] if True else None)
print("class group of Q(sqrt-23):", QuadraticField(-23).class_number(), "; binary forms:", BinaryQF_reduced_representatives(-23, primitive_only=True))
