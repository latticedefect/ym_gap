# The class pencil at level 167, norm 2: P(u) = 8 sum m u^2 - sum m (Bu)^2 = u^T G u, G = 8M - B^T M B.
import json
d = json.load(open('brandt167.json'))
B = matrix(ZZ, d['B']); M = diagonal_matrix(ZZ, d['M'])
G = 8*M - B.transpose()*M*B
assert G == G.transpose()
one = vector(ZZ, [1]*15)
print("P(photon) =", one*G*one)
print("rank", G.rank(), " det", G.det())
ev = G.change_ring(RDF).eigenvalues()
print("signature (+,-,0):", sum(1 for e in ev if e > 1e-9), sum(1 for e in ev if e < -1e-9), sum(1 for e in ev if abs(e) <= 1e-9))
print("diagonal", list(G.diagonal()))
print("even:", all(x % 2 == 0 for x in G.diagonal()))
print("gcd of entries", gcd(G.list()))
print("Smith form diag", [x for x in G.smith_form()[0].diagonal() if x != 1])
print("G =", G.rows())
json.dump({'G': [list(map(int, r)) for r in G.rows()]}, open('G167.json', 'w'))
