import itertools
# group elements: (perm, flips) acting on R^3: (g x)_{perm[j]} = (-1)^{flip[j]} x_j
def act(g,x):
    perm,fl=g; y=[0,0,0]
    for j in range(3): y[perm[j]] = -x[j] if fl[j] else x[j]
    return tuple(y)
def mul(a,b):  # (a*b) x = a(b x)
    # compute as function then recover
    imgs=[act(a,act(b,e)) for e in [(1,0,0),(0,1,0),(0,0,1)]]
    perm=[0,0,0]; fl=[0,0,0]
    for j,v in enumerate(imgs):
        k=[i for i in range(3) if v[i]!=0][0]; perm[j]=k; fl[j]=1 if v[k]<0 else 0
    return (tuple(perm),tuple(fl))
G=[(p,f) for p in itertools.permutations(range(3)) for f in itertools.product([0,1],repeat=3)]
e=((0,1,2),(0,0,0))
s=[((0,1,2),(1,0,0)), ((1,0,2),(0,0,0)), ((0,2,1),(0,0,0))]
lam=[lambda x:x[0], lambda x:x[1]-x[0], lambda x:x[2]-x[1]]
p0=(1,2,3)
print("nonzero:", all(lam[i](act(g,p0))!=0 for g in G for i in range(3)))
def fold(i,g): return g if lam[i](act(g,p0))>0 else mul(s[i],g)
seq=[0,1,2]*6
def comp(seq,g):
    for i in reversed(seq): g=fold(i,g)
    return g
for k in range(1,25):
    ok=[ (seq:= [0,1,2]*k) ] 
    if all(comp([0,1,2]*k,g)==e for g in G): print("cycles needed:",k); break
print(len(G))
