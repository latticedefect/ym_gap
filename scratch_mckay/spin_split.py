# SU(2) spin-j restricted to the binary icosahedral group 2I (the 120 unit icosians):
# multiplicities of its nine irreps (the nodes of affine E8, McKay), from characters.
import math
phi=(1+5**0.5)/2
# classes of 2I by rotation half-angle theta (SU(2) eigenvalues e^{+-i theta}) and size
classes=[(0,1),(math.pi,1),(math.pi/2,30),(math.pi/3,20),(2*math.pi/3,20),
         (math.pi/5,12),(2*math.pi/5,12),(3*math.pi/5,12),(4*math.pi/5,12)]
def chi(j,t):
    n=int(round(2*j+1))
    return float(n) if abs(math.sin(t))<1e-12 else math.sin(n*t)/math.sin(t)*(1 if True else 1)
def chi_spin(j,t):
    n=int(round(2*j+1))
    if abs(math.sin(t))<1e-12:
        return n*(math.cos(t))**(n-1) if True else n
    return math.sin(n*t)/math.sin(t)
def ip(f,g): return sum(s*f(t)*g(t) for t,s in classes)/120
# irreps from spins 0..5/2 (dims 1..6), then the Galois conjugates 2',3',4' from spin 3 and 7/2
spins=[k/2 for k in range(0,16)]
irr={}
for j in [0,0.5,1,1.5,2,2.5]:
    irr[f"{int(2*j+1)}"]=(lambda j: (lambda t: chi_spin(j,t)))(j)
# 2' : Galois conjugate of 2 (theta -> 3 theta on the order-5/10 classes, i.e. phi -> -1/phi)
def gal(t):
    for a,b in [(math.pi/5,3*math.pi/5),(3*math.pi/5,math.pi/5),(2*math.pi/5,4*math.pi/5),(4*math.pi/5,2*math.pi/5)]:
        if abs(t-a)<1e-9: return b
    return t
for d in ["2","3"]:
    f=irr[d]; irr[d+"'"]=(lambda f: (lambda t: f(gal(t))))(f)
# the second 4-dim irrep is 2 ⊗ 2' (4 itself is rational, its Galois conjugate is 4)
irr["4'"]=lambda t: irr["2"](t)*irr["2'"](t)
names=list(irr)
print("orthonormality check (should be identity):")
for a in names:
    print(a.ljust(3), [round(ip(irr[a],irr[b]),6) for b in names])
print("\nspin j  dim  decomposition over 2I irreps")
for j in spins:
    f=lambda t,j=j: chi_spin(j,t)
    dec={n:round(ip(f,irr[n])) for n in names}
    print(f"{j:5}  {int(2*j+1):3}  ", " + ".join(f"{m}·{n}" if m>1 else n for n,m in dec.items() if m))
print("\neigenvalues of tensoring with spin 1/2 (affine E8 adjacency) = values of the 2-dim character:")
print(sorted(round(chi_spin(0.5,t),6) for t,_ in classes))
print("phi =",round(phi,6),", 1/phi =",round(1/phi,6))
