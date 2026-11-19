import itertools
G=[(p,f) for p in itertools.permutations(range(3)) for f in itertools.product([0,1],repeat=3)]
def act(g,x):
    perm,fl=g; y=[0,0,0]
    for j in range(3): y[perm[j]] = -x[j] if fl[j] else x[j]
    return y
p0=(3,2,1)
cands=[(2,3,6,7),(1,4,8,9),(2,6,9,11),(6,6,7,11),(2,10,11,15),(1,12,12,17),(2,14,23,27),(4,13,16,21),(3,4,12,13),(8,9,12,17),(2,5,14,15),(3,6,22,23),(7,24,24,25)]
for (n0,n1,n2,d) in cands:
    hs=sorted(n0*v[0]+n1*v[1]+n2*v[2] for v in (act(g,p0) for g in G))
    gaps=[b-a for a,b in zip(hs,hs[1:])]
    print((n0,n1,n2,d), "distinct" if len(set(hs))==48 else "repeats", "min gap", min(gaps))
