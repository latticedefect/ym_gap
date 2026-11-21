# SheetBit exploration (2026-11-20). Pure Python; nothing here counts until it is a Lean theorem.
import itertools
# E8Block.Oct.mul cross-product terms: coordinate k gets sum of s * x_i y_j
cross = {
 1: [(2,3,1),(3,2,-1),(4,5,1),(5,4,-1),(6,7,-1),(7,6,1)],
 2: [(1,3,-1),(3,1,1),(4,6,1),(6,4,-1),(5,7,1),(7,5,-1)],
 3: [(1,2,1),(2,1,-1),(4,7,1),(7,4,-1),(5,6,-1),(6,5,1)],
 4: [(1,5,-1),(5,1,1),(2,6,-1),(6,2,1),(3,7,-1),(7,3,1)],
 5: [(1,4,1),(4,1,-1),(2,7,-1),(7,2,1),(3,6,1),(6,3,-1)],
 6: [(1,7,1),(7,1,-1),(2,4,1),(4,2,-1),(3,5,-1),(5,3,1)],
 7: [(1,6,-1),(6,1,1),(2,5,1),(5,2,-1),(3,4,1),(4,3,-1)],
}
lines = sorted({tuple(sorted((i,j,k))) for k,ts in cross.items() for (i,j,s) in ts})
print("Fano lines of E8Block.Oct.mul (units 1..7):", lines)
thesisFano = [[0,1,2],[0,3,4],[0,5,6],[1,3,5],[1,4,6],[2,3,6],[2,4,5]]
print("shifted to 0..6 equals thesisFano:", sorted(tuple(x-1 for x in l) for l in lines) == sorted(map(tuple,thesisFano)))
def is_aut_sign(S):  # sign -1 on units in S (subset of 1..7): automorphism iff every line meets S evenly
    return all(len(set(l)&S)%2==0 for l in lines)
print("sign on {4,5,6,7} (U(7) coords 3..6) automorphism of Oct.mul:", is_aut_sign({4,5,6,7}))
# G2Group.epsZ lines {i,i+1,i+3} mod 7 on coords 0..6
g2lines = [sorted({i,(i+1)%7,(i+3)%7}) for i in range(7)]
print("G2Group lines:", g2lines)
print("sign on coords {3,4,5,6} preserves G2Group.phi:", all(len(set(l)&{3,4,5,6})%2==0 for l in g2lines))
# E8 in doubled coordinates
D8 = [v for v in itertools.product([-2,0,2],repeat=8) if sum(1 for x in v if x)==2]
H = [v for v in itertools.product([-1,1],repeat=8) if sum(1 for x in v if x==1)%2==0]
E8 = set(D8)|set(H)
print("roots:", len(D8), len(H), len(E8))
def flip(w,v): return tuple(-x if (w>>(7-i))&1 else x for i,x in enumerate(v))
def sheet(v): return v[0]%2!=0
for w in [15, 128, 120]:
    img = [flip(w,v) for v in E8]
    print(f"word {w:08b}: preserves E8 {all(u in E8 for u in img)}; preserves sheets {all(sheet(flip(w,v))==sheet(v) for v in E8)}")
# flips preserving E8: exactly even weight
ev = [w for w in range(256) if all(flip(w,v) in E8 for v in E8)]
print("flips preserving E8:", len(ev), "all even weight:", all(bin(w).count('1')%2==0 for w in ev))
print("no flip preserving E8 changes a sheet:", all(sheet(flip(w,v))==sheet(v) for w in ev for v in E8))
