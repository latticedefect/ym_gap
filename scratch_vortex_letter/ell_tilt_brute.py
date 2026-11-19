"""The tilt along a (the sheet's colour cut at the seam), from the sum over every configuration of the tilted torus
1 x 3 x 1 x 1 (3^12 configurations), and the tilt along m on 1 x 1 x 3 x 1 for comparison (ell_tilt_brute.out).

The transfer form of ell_tilt.py does not reproduce the tilted torus along a (its check: 0.21): the kernel splits each
slice's potential half to either side, and across the seam the sheet's colour sits at x_a = -1 on one side and at
-1 + delta on the other.  Here only the full sum is used, at L = 1.
"""
import itertools, math, sys
src = open("ell_tilt.py").read().split("\ndef main():")[0]
exec(src)
Z3 = group("Z3")
for (per3, tax) in [((1, 3, 1), 1), ((1, 1, 3), 2)]:
    for beta in [0.3, 1.0, 2.0]:
        for delta in (0, 1, 2):
            Z = {(p, 1): brute_tilt(Z3, per3 + (1,), beta, p[0], list(p[1:]), tax, delta)
                 for p in itertools.product(range(3), repeat=4)}
            ga, gs, dm, worst = stats(Z3, Z, 1)
            # which pairs split: list those with |d(z,z) - d(z,z^-1)| > 1e-9
            q = 3; lr = {p: math.log(Z[(p, 1)] / Z[((0, 0, 0, 0), 1)]) for p in itertools.product(range(3), repeat=4)}
            add = lambda p, r: tuple((x + y) % q for x, y in zip(p, r))
            d = lambda p, r: lr[add(p, r)] - lr[p] - lr[r]
            names = ["ia", "ij", "aj", "mj"]
            split = []
            for a_ in range(4):
                for b_ in range(a_ + 1, 4):
                    P = tuple(1 if k == a_ else 0 for k in range(4))
                    Q1 = tuple(1 if k == b_ else 0 for k in range(4)); Q2 = tuple(2 if k == b_ else 0 for k in range(4))
                    g_ = d(P, Q1) - d(P, Q2)
                    if abs(g_) > 1e-9:
                        split.append(f"{names[a_]}&{names[b_]}: rr-ra {g_:+.2e}")
            print(f"tilt {delta} along {'iam'[tax]} (torus {per3 + (1,)}) beta={beta}: |rr-ra| all {ga:.1e}, d_m {dm:+.2e}, "
                  f"least d {worst:+.2e}; split pairs: {', '.join(split) if split else 'none'}")
            sys.stdout.flush()
