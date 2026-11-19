"""Which lines of the sixteen sectors fail: sorted by the intersection of the two twists (ell_exchange.py).

The sectors are twists on the planes ia, ij, aj, mj of the four-period torus.  Their 't Hooft intersection number is
kappa(n) = n.n~/4 = n_01 n_23 + n_02 n_13 + n_03 n_12 mod 2; among these four planes only ia and mj are complementary,
so kappa(n) = n_ia n_mj.  Its polarisation B(p, q) = p_ia q_mj + p_mj q_ia is the same for the three pairs of a line.
The exchange through l (SheetColour.ColourExchangeAt with c = m, TwistFano.exchange_third) is the line
{ia, mj, ia + mj}, with B = 1; the exchanges with c = i, a have B = 0.

Here Z(s, n)(L) = tr(U^n T_s^L) is computed by matrix powers (all entries positive, no cancellation), so that equality
can be told from a sign.  For each torus, beta, L: the least and greatest d = log r(p+q) - log r(p) - log r(q) over
the lines with B = 0 and over those with B = 1 (all orientations); for Q8 and 2T also by the intersection numbers of
the two factors and of the product (e.g. "00>1": both factors kappa 0, the product kappa 1; the exchange through l is
of this kind), with the number of orientations of that kind.
"""
import itertools, math, sys
import numpy as np

src = open("ell_exchange.py").read().split("def main")[0]
exec(src)

def sector_Z_pow(T, T1, U, Ls):
    Z = {}
    idS = np.arange(T.shape[0])
    perms = {}
    for nn in itertools.product((0, 1), repeat=3):
        perm = idS
        for c in range(3):
            if nn[c]:
                perm = U[c][perm]
        perms[nn] = perm
    for s, A in ((0, T), (1, T1)):
        P = np.eye(A.shape[0])
        for L in range(1, max(Ls) + 1):
            P = P @ A
            if L in Ls:
                for nn, perm in perms.items():
                    Z[((s,) + nn, L)] = float(P[perm, idS].sum())
    return Z

def Bform(p, q):
    return (p[0] * q[3] + p[3] * q[0]) % 2

def classes(Z, L):
    lr = {p: math.log(Z[(p, L)] / Z[(ZERO, L)]) for p in SECT}
    out = {0: [], 1: []}
    for l in LINES:
        b = Bform(l[0], l[1])
        for (a, bb, c) in ((l[0], l[1], l[2]), (l[0], l[2], l[1]), (l[1], l[2], l[0])):
            out[b].append(lr[c] - lr[a] - lr[bb])
    return out

kap = lambda p: p[0] * p[3]

def orient_classes(Z, L):
    """d by the intersection numbers (kappa of the two factors, kappa of the product)."""
    lr = {p: math.log(Z[(p, L)] / Z[(ZERO, L)]) for p in SECT}
    out = {}
    for l in LINES:
        for (a, bb, c) in ((l[0], l[1], l[2]), (l[0], l[2], l[1]), (l[1], l[2], l[0])):
            key = f"{min(kap(a), kap(bb))}{max(kap(a), kap(bb))}>{kap(c)}"
            out.setdefault(key, []).append(lr[c] - lr[a] - lr[bb])
    return out

def main():
    Ls = [1, 2, 3, 4]
    nB = {0: sum(1 for l in LINES if Bform(l[0], l[1]) == 0), 1: sum(1 for l in LINES if Bform(l[0], l[1]) == 1)}
    print(f"lines with B = 0: {nB[0]}, with B = 1: {nB[1]} (of 35)")
    runs = [("Z2", per3, [0.1, 0.3, 0.44, 0.6, 1.0]) for per3 in [(2, 1, 1), (2, 2, 1), (2, 1, 2), (1, 2, 2)]]
    runs += [("Q8", (1, 1, 1), [0.3, 1.0, 2.0, 4.0]), ("2T", (1, 1, 1), [0.3, 1.0, 2.0, 4.0])]
    for (gname, per3, betas) in runs:
        for beta in betas:
            T, T1, U = slice_kernels(gname, per3, beta, reduce=(gname == "2T"))
            Z = sector_Z_pow(T, T1, U, Ls)
            row = []
            for L in Ls:
                c = classes(Z, L)
                row.append(f"L={L}: B=0 [{min(c[0]):+.2e}, {max(c[0]):+.2e}]  B=1 [{min(c[1]):+.2e}, {max(c[1]):+.2e}]")
                if gname != "Z2":
                    o = orient_classes(Z, L)
                    row.append("      by kappa (factors>product): " + "  ".join(
                        f"{k}: [{min(v):+.2e}, {max(v):+.2e}] ({len(v)})" for k, v in sorted(o.items())))
            print(f"{gname} {per3} beta={beta}:")
            for r in row:
                print("    " + r)
            sys.stdout.flush()

main()
