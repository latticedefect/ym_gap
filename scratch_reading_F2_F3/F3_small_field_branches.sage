# F3 of ym_gap/PLAN.md "The attack": the branches of their small-field condition (YM/RG/History.lean, Calendar):
#   threshold m = hatCoupling m * monitor m = beta^(-1/2) * exp((log log beta)^2) <= 1   (Fits.smallField)
# i.e. with u = log beta > 0:  (log u)^2 <= u/2.  Solve the crossings to 40 digits.
# Run: sage F3_small_field_branches.sage   (leaves F3_small_field_branches.sage.py; delete it)
R = RealField(140)
u = var('u')
f = lambda x: (log(x))^2 - x/2
roots = []
for (a, b) in [(0.3, 0.999), (1.01, 8.0), (8.0, 40.0)]:
    r = find_root(f(u), a, b)
    # refine in RealField(140) by bisection on the sign of f
    lo, hi = R(r) - R(1e-6), R(r) + R(1e-6)
    flo = R(lo).log()^2 - lo/2
    for _ in range(200):
        mid = (lo + hi)/2
        fm = R(mid).log()^2 - mid/2
        if (fm > 0) == (flo > 0):
            lo, flo = mid, fm
        else:
            hi = mid
    roots.append((lo + hi)/2)
u1, u2, u3 = roots
print("crossings of (log u)^2 = u/2:  u1 = %s, u2 = %s, u3 = %s" % (u1.str(digits=25), u2.str(digits=25), u3.str(digits=25)))
for name, x in [("u1", u1), ("u2", u2), ("u3", u3)]:
    print("  beta = e^%s = %s" % (name, x.exp().str(digits=25)))
# the sign of the condition between and outside
for x in [0.2, 0.7, 2.0, 4.0, 5.0, 10.0, 13.0, 15.0, 30.0, 100.0]:
    xx = R(x)
    print("  u = %6.2f  beta = %.4e  threshold = %s  %s" % (x, float(xx.exp()), ((-xx/2).exp() * (xx.log()^2).exp()).str(digits=8),
          "holds" if xx.log()^2 <= xx/2 else "fails"))
# f increasing past u3: f'(u) = 2 log u / u - 1/2 < 0 for u > u*, so (log u)^2 - u/2 stays negative
us = find_root(2*log(u)/u - 1/2, 2.0, 20.0)
print("(log u)^2 - u/2 is decreasing for u > %.6f < u3, so the upper branch is [u3, infinity)" % us)
# slope constants 11 C/(24 pi^2) for C = N (adjoint Casimir in the normalisation C(SU(N)) = N)
for N in [2, 3]:
    s = R(11*N) / (24 * R(pi)^2)
    gap = u3.exp() - u2.exp()
    print("SU(%d): slope 11N/(24 pi^2) = %s; one block step jumping from beta <= e^u2 to beta >= e^u3 needs log(block) >= %s"
          % (N, s.str(digits=8), (gap / s).str(digits=8)))
