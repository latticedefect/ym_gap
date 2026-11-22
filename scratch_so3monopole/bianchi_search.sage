# Search for the cube Bianchi identity in the convention of their faceValue:
#   P_ij(y) = U(y,i) U(y+i,j) U(y+j,i)^-1 U(y,j)^-1.
# Find an order, orientations and conjugating paths (from x to the face's base) with product of the six = 1.
import itertools
F.<A0,B0,C0,Ba,Ca,Ab,Cb,Ac,Bc,Cab,Bac,Abc> = FreeGroup()
P = {
 'ab_x':  (A0*Ba*Ab^-1*B0^-1, [F.one()]),
 'ab_c':  (Ac*Bac*Abc^-1*Bc^-1, [C0]),
 'ac_x':  (A0*Ca*Ac^-1*C0^-1, [F.one()]),
 'ac_b':  (Ab*Cab*Abc^-1*Cb^-1, [B0]),
 'bc_x':  (B0*Cb*Bc^-1*C0^-1, [F.one()]),
 'bc_a':  (Ba*Cab*Bac^-1*Ca^-1, [A0]),
}
names = list(P.keys())
found = []
for perm in itertools.permutations(names):
    if perm[0] != 'ab_x': continue   # fix the first factor (cyclic symmetry)
    for signs in itertools.product([1,-1], repeat=6):
        for gs in itertools.product(*[P[n][1] for n in perm]):
            w = F.one()
            for n, e, g in zip(perm, signs, gs):
                w = w * g * P[n][0]^e * g^-1
            if w == F.one():
                found.append((perm, signs))
print(len(found))
for f in found[:10]: print(f)
