"""A forward tilt of the time circle: does it split colour from anti-colour?  (Z3; ell_tilt.out)

Tom, 2026-11-18: "is there a prefered time direction"; "Forward tilt"; "Test the tilt".

The torus with a tilt delta along the axis x: going once round the time circle j also steps delta sites along x,
(x_j + L, x_x) ~ (x_j, x_x + delta).  Cut along j: Z(n; delta)(L) = tr(U^n S_x^delta T_s^L), S_x the translation of
the slice by one site along x.  Reversing j reverses the tilt, so a torus with delta != 0, -delta has a direction of
time.  On the untilted tori red with red equals red with anti-red (ell_delta27.out) because some reflection reverses
one of the two planes alone; with a tilt, the reflections that reverse x or j also reverse delta.

Two tilts.
* Along m, on the slice (pi, pa, pm) = (1, 1, 3): every twist stays a closed sheet (the sheet's colour on (i, a) has its
  vortex sheet along j and m).  Here, for every pair of the four planes, a reflection of an axis outside {j, m} with
  the charge conjugation reverses one plane alone and keeps delta; so red = anti-red is still expected.
* Along a, on the slice (1, 3, 1): the sheet's colour, at fixed x_a, no longer closes round the tilted time circle;
  the seam carries the open edge of its vortex sheet (a 't Hooft loop), so the sectors with the sheet's colour are
  not twist sectors there.

Checks: the tilted traces against the sum over every configuration of the tilted tori 1x1x3x1 and 1x3x1x1 (3^12), with
S^delta or S^-delta; U before or after S.  Output: for delta = 0, 1, 2, beta, L: the largest |d(z, z) - d(z, z^-1)| over
all pairs of the four planes, the same for the pairs with the sheet's colour, the exchange through l (z, z), and the
least d over all exchanges.
"""
import itertools, math, sys
import numpy as np

src = open("ell_delta27.py").read().split("\ndef main():")[0]
exec(src)

def translations(G, per3):
    """the translations of the slice by one site along each axis, as permutations of the gauge orbits of kernels()."""
    n, mul, inv = G["n"], G["mul"], G["inv"]
    sites = list(itertools.product(*[range(p) for p in per3]))
    sidx = {x: k for k, x in enumerate(sites)}
    def sh(x, mu, k=1):
        t = list(x); t[mu] = (t[mu] + k) % per3[mu]; return tuple(t)
    links = [(x, mu) for x in sites for mu in range(3)]
    lidx = {l: k for k, l in enumerate(links)}
    nl, ns = len(links), len(sites)
    N = n ** nl
    codes = np.arange(N, dtype=np.int64)
    st = np.stack([(codes // n ** (nl - 1 - l)) % n for l in range(nl)], axis=1)
    base = n ** np.arange(nl - 1, -1, -1)
    ls = [sidx[l[0]] for l in links]; le = [sidx[sh(l[0], l[1])] for l in links]
    gauge = []
    for gg in itertools.product(range(n), repeat=ns):
        Y = np.stack([mul[mul[gg[ls[l]], st[:, l]], inv[gg[le[l]]]] for l in range(nl)], axis=1)
        gauge.append(Y @ base)
    canon = np.min(np.stack(gauge), axis=0)
    reps, orb, sizes = np.unique(canon, return_inverse=True, return_counts=True)
    R = st[reps]
    out = []
    for ax in range(3):
        # (S X)(x, mu) = X(x - e_ax, mu)
        Y = np.stack([R[:, lidx[(sh(x, ax, -1), mu)]] for (x, mu) in links], axis=1)
        out.append(orb[Y @ base])
    return out

def brute_tilt(G, per4, beta, s, ncol, tax, delta):
    """the tilted torus: the neighbour of x along j = 3 at x_3 = p3 - 1 is x_3 = 0 with x_tax + delta."""
    n, mul, inv, retr, zp, q = G["n"], G["mul"], G["inv"], G["retr"], G["zp"], G["q"]
    sites = list(itertools.product(*[range(p) for p in per4]))
    def sh(x, mu):
        t = list(x)
        if mu == 3 and t[3] == per4[3] - 1:
            t[tax] = (t[tax] + delta) % per4[tax]
        t[mu] = (t[mu] + 1) % per4[mu]
        return tuple(t)
    links = [(x, mu) for x in sites for mu in range(4)]
    lidx = {l: k for k, l in enumerate(links)}
    nl = len(links)
    pl = []
    for mu, nu in itertools.combinations(range(4), 2):
        for x in sites:
            pw = 0
            if (mu, nu) == (0, 1) and x[0] == per4[0] - 1 and x[1] == per4[1] - 1:
                pw += s
            for c in range(3):
                if (mu, nu) == (c, 3) and x[3] == per4[3] - 1 and x[c] == per4[c] - 1:
                    pw += ncol[c]
            pl.append((lidx[(x, mu)], lidx[(sh(x, mu), nu)], lidx[(sh(x, nu), mu)], lidx[(x, nu)], pw % q))
    total, chunk, acc = n ** nl, 1 << 21, 0.0
    for start in range(0, total, chunk):
        k = np.arange(start, min(total, start + chunk), dtype=np.int64)
        cfg = np.stack([(k // n ** (nl - 1 - l)) % n for l in range(nl)], axis=1)
        E = np.zeros(len(k))
        for (l1, l2, l3, l4, pw) in pl:
            p = mul[cfg[:, l1], cfg[:, l2]]
            p = mul[p, inv[cfg[:, l3]]]
            p = mul[p, inv[cfg[:, l4]]]
            if pw:
                p = mul[zp[pw], p]
            E += 1 - retr[p]
        acc += float(np.exp(-beta * E).sum())
    return acc

def tilted_Z(G, Ts, U, S, Ls, sign, delta, order):
    q = G["q"]
    nO = Ts[0].shape[0]; ids = np.arange(nO)
    def power(perm, k, mod):
        out = ids
        for _ in range(k % mod):
            out = perm[out]
        return out
    Sd = power(S, delta, 10 ** 6) if delta >= 0 else None
    perms = {}
    for nn in itertools.product(range(q), repeat=3):
        pu = ids
        for c in range(3):
            pu = power(U[c], sign * nn[c], q)[pu]
        perms[nn] = pu[Sd] if order == "US" else Sd[pu]
    Z = {}
    for s_, A in enumerate(Ts):
        P = np.eye(nO)
        for L in range(1, max(Ls) + 1):
            P = P @ A
            if L in Ls:
                for nn, pm in perms.items():
                    Z[((s_,) + nn, L)] = float(P[pm, ids].sum())
    return Z

def stats(G, Z, L):
    q = G["q"]
    SECT = list(itertools.product(range(q), repeat=4)); ZERO = (0, 0, 0, 0)
    add = lambda p, r: tuple((x + y) % q for x, y in zip(p, r))
    lr = {p: math.log(Z[(p, L)] / Z[(ZERO, L)]) for p in SECT}
    d = lambda p, r: lr[add(p, r)] - lr[p] - lr[r]
    singles = []
    for k in range(4):
        v = [0, 0, 0, 0]; v[k] = 1; singles.append(tuple(v))
    gap_all, gap_sheet = 0.0, 0.0
    for a_ in range(4):
        for b_ in range(4):
            if a_ == b_:
                continue
            P = singles[a_]; Q1 = singles[b_]; Q2 = tuple((q - 1) * x for x in Q1)
            g_ = abs(d(P, Q1) - d(P, Q2))
            gap_all = max(gap_all, g_)
            if 0 in (a_, b_):
                gap_sheet = max(gap_sheet, g_)
    dm = d(singles[0], singles[3])
    worst = min(d(p, r) for p in SECT for r in SECT if p != ZERO and r != ZERO and p != r and add(p, r) != ZERO)
    return gap_all, gap_sheet, dm, worst

def main():
    Z3 = group("Z3")
    print("== 1. checks against the sum over every configuration of the tilted torus (L = 1)")
    conv = {}
    for (per3, tax) in [((1, 1, 3), 2), ((1, 3, 1), 1)]:
        beta = 0.9
        Ts, U, nO, asym = kernels(Z3, per3, beta)
        S = translations(Z3, per3)[tax]
        for delta in (1, 2):
            zb = {p: brute_tilt(Z3, per3 + (1,), beta, p[0], list(p[1:]), tax, delta)
                  for p in itertools.product(range(3), repeat=4)}
            res = {}
            for sign in (1, -1):
                for dsg in (1, -1):
                    for order in ("US", "SU"):
                        Z = tilted_Z(Z3, Ts, U, S, [1], sign, (dsg * delta) % per3[tax], order)
                        res[(sign, dsg, order)] = max(abs(Z[(p, 1)] - zb[p]) / zb[p] for p in zb)
            best = min(res, key=res.get)
            conv[(per3, delta)] = best
            print(f"   slice {per3}, tilt {delta} along axis {'iam'[tax]}: {nO} orbits; best convention "
                  f"U^({'+' if best[0] > 0 else '-'}n) S^({'+' if best[1] > 0 else '-'}delta) order {best[2]}: max "
                  f"relative difference {res[best]:.1e}; the others: "
                  + ", ".join(f"{v:.1e}" for k, v in sorted(res.items(), key=lambda kv: kv[1])[1:4]))
            sys.stdout.flush()
    print("== 2. Z3, tilted: |d(z, z) - d(z, z^-1)| over all pairs (all) and over the pairs with the sheet's colour "
          "(sheet); d_m(l) = d(z on ia, z on mj); the least d over all exchanges")
    Ls = [1, 2, 3, 4]
    for (per3, tax) in [((1, 1, 3), 2), ((1, 3, 1), 1)]:
        for beta in [0.3, 1.0, 2.0]:
            Ts, U, nO, asym = kernels(Z3, per3, beta)
            S = translations(Z3, per3)[tax]
            for delta in (0, 1, 2):
                if delta == 0:
                    sign, dsg, order = 1, 1, "US"
                else:
                    sign, dsg, order = conv[(per3, delta)]
                Z = tilted_Z(Z3, Ts, U, S, Ls, sign, (dsg * delta) % per3[tax], order)
                row = []
                for L in Ls:
                    ga, gs, dm, worst = stats(Z3, Z, L)
                    row.append(f"L={L}: all {ga:.1e} sheet {gs:.1e} d_m {dm:+.2e} least {worst:+.2e}")
                print(f"slice {per3} tilt {delta} along {'iam'[tax]} beta={beta}: " + " | ".join(row))
                sys.stdout.flush()

main()
