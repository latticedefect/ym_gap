# Z2 gauge field on the 4-torus of side n at beta = infinity: the flat fields are ker(delta: C^1 -> C^2).
# Z(n) = 2^{-E} |ker delta| (normalised Haar on Z2), so D(n) = log Z(n) - log Z(2n)/16.
import itertools
def flat_count_log2(n):
    sites = list(itertools.product(range(n), repeat=4)); idx = {s:i for i,s in enumerate(sites)}
    link = lambda s,mu: 4*idx[s] + mu
    rows = []
    for s in sites:
        for mu in range(4):
            for nu in range(mu+1,4):
                sp = list(s); sp[mu]=(sp[mu]+1)%n; sn = list(s); sn[nu]=(sn[nu]+1)%n
                rows.append([link(s,mu), link(tuple(sp),nu), link(tuple(sn),mu), link(s,nu)])
    E = 4*len(sites)
    M = matrix(GF(2), len(rows), E, sparse=True)
    for r,ls in enumerate(rows):
        for l in ls: M[r,l] += 1
    return E - M.rank(), E
for n in [2,3,4]:
    k,E = flat_count_log2(n)
    print("n =", n, " log2|ker delta| =", k, " = V + 3 ?", k == n^4 + 3, "  log2 Z(n) =", k - E)
k2,E2 = flat_count_log2(2); k4,E4 = flat_count_log2(4)
D = (k2-E2) - (k4-E4)/16
print("D(2) at beta=infinity, in units of log 2:", D, "= 45/16 ?", D == 45/16)
