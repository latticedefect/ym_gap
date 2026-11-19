# For each Gram matrix G: is G - I/2 positive semidefinite? Give 2 G - I = L^T D L with D >= 0 (rational), and an
# integer form m (2Q - |x|^2) = sum e_k l_k(x)^2 for nlinarith.
import json
d = json.load(open('scratch_theta23/pull_2026-11-19.json'))
for r in d['lattices']:
    G = matrix(QQ, 4, 4, r['gram'])
    M = 2*G - identity_matrix(QQ, 4)
    print(r['label'], "min eigenvalue of G:", min(G.change_ring(RDF).eigenvalues()), " 2G - I pos def:", M.is_positive_definite())

# LDL: M = 2G - I = L D L^T, L unit lower triangular; x^T M x = sum_k D_k (sum_j L[j,k] x_j)^2.
print("--- certificates: x^T (2G - I) x = sum_k D_k * l_k(x)^2 ---")
names = ['x 0', 'x 1', 'x 2', 'x 3']
for r in d['lattices']:
    G = matrix(QQ, 4, 4, r['gram']); M = 2*G - identity_matrix(QQ, 4)
    # Cholesky-free LDL by elimination
    n = 4; L = identity_matrix(QQ, n); D = [0]*n; A = copy(M)
    for k in range(n):
        D[k] = A[k, k]
        for i in range(k+1, n):
            L[i, k] = A[i, k] / D[k]
        for i in range(k+1, n):
            for j in range(k+1, n):
                A[i, j] -= L[i, k] * D[k] * L[j, k]
    assert L * diagonal_matrix(D) * L.transpose() == M and all(x > 0 for x in D)
    terms = []
    for k in range(n):
        coeffs = [L[j, k] for j in range(n)]          # l_k(x) = sum_j L[j,k] x_j
        den = lcm([c.denominator() for c in coeffs])
        ic = [ZZ(c * den) for c in coeffs]
        terms.append((D[k] / den^2, ic))
    print(r['label'], [(str(w), ic) for w, ic in terms])
