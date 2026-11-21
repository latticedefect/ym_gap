# Evidence (not proof) for IcosianLadder.FinitePeriodTick k above the edge s > 4 (t = s - 2 > 2):
#   t(a^k) >= dk(t(a), 1, k),  t(a) = p2(a)/e2(a),  a a finite list of nonnegative numbers.
# Part 1: exact rationals, random spectra of 3..6 eigenvalues, k = 3, 4, 5, 7 (k = 4 is a theorem: two doublings).
# Part 2: floating-point local search for the smallest relative margin (e2 summed directly, entries >= 1e-3).
# Run: /usr/bin/python3 tick_check.py > tick_check.out
import random
from fractions import Fraction as F

def dk(t, k):
    a, b = 2 * t ** 0, t
    if k == 0:
        return a
    for _ in range(k - 1):
        a, b = b, t * b - a
    return b

def tt(a):
    p2 = sum(x * x for x in a)
    e2 = sum(a[i] * a[j] for i in range(len(a)) for j in range(i + 1, len(a)))
    return p2 / e2 if e2 > 0 else None

def margin(a, k):
    t = tt(a)
    if t is None or t <= 2:
        return None
    l = tt([x ** k for x in a])
    if l is None:
        return None
    return (l - dk(t, k)) / dk(t, k)

random.seed(2)
def rnd():
    return F(random.randint(0, 1000), 1000)

print("Part 1: exact rationals")
for k in [3, 4, 5, 7]:
    worst, tested, neg = None, 0, 0
    for _ in range(20000):
        n = random.randint(3, 6)
        mode = random.random()
        if mode < 0.3:
            a = [rnd() for _ in range(n)]
        elif mode < 0.6:
            a = [F(1)] + [rnd() ** random.choice([1, 2, 3]) for _ in range(n - 1)]
        else:
            a = [random.choice([F(1), rnd()]) for _ in range(n)]
        r = margin(a, k)
        if r is None:
            continue
        tested += 1
        if r < 0:
            neg += 1
        if worst is None or r < worst[0]:
            worst = (r, a)
    print(f"k={k}: spectra above the edge tested {tested}, violations {neg}, smallest margin {float(worst[0]):.3g} at",
          [float(x) for x in worst[1]])

print("Part 2: local search (floats)")
random.seed(5)
for k in [3, 5, 7]:
    best = None
    for _ in range(400):
        n = random.randint(3, 10)
        a = [1.0] + [random.uniform(0.05, 1) ** random.choice([1, 2]) for _ in range(n - 1)]
        g = margin(a, k)
        tries = 0
        while g is None and tries < 60:
            a = [1.0] + [x * 0.8 for x in a[1:]]
            g = margin(a, k)
            tries += 1
        if g is None:
            continue
        step = 0.4
        for it in range(600):
            b = [1.0] + [min(1.0, max(1e-3, x * (1 + step * (random.random() - 0.5)))) for x in a[1:]]
            gb = margin(b, k)
            if gb is not None and gb < g:
                a, g = b, gb
            if it % 150 == 149:
                step *= 0.5
        if best is None or g < best[0]:
            best = (g, a)
    print(f"k={k}: smallest margin found {best[0]:.4g} at", [round(x, 4) for x in best[1]],
          "(entries at the floor 1e-3 are a pair plus negligible eigenvalues)")

print("Below the edge (exact): four equal eigenvalues, t = 2/3, dk(2/3,1,5) =", dk(F(2, 3), 5),
      "> t(a^5) = 2/3; five equal, t = 1/2, dk(1/2,1,4) =", dk(F(1, 2), 4), "> 1/2")
