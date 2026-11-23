"""The tower's rates in the pullback (2026-11-23), for the norms q of the record's pages.

kappa = 4q/(q+1)^2 (HalfStepFamily.kappa); the lazy half-step L = (1 + P)/2 has its matter spectrum in
[(1 - sqrt kappa)/2, (1 + sqrt kappa)/2]. On their chamber the pullback gives the step rate (1 + sqrt kappa)/2
(TowerPullbackAt.offGround_contract); a gap m gives pullbacks page by page once exp(-h m) <= (1 - sqrt kappa)/2
(PagePullback.ofContract), i.e. at h >= -log((1 - sqrt kappa)/2)/m: h_min * m below.
"""
import math

print(f"{'q':>8} {'kappa':>10} {'rate (1+sk)/2':>14} {'floor (1-sk)/2':>15} {'gap from rate: -log rate':>25} {'h_min*m':>9}")
for q in [2, 3, 4, 5, 9, 11, 23, 167, 2 ** 10, 2 ** 50]:
    k = 4 * q / (q + 1) ** 2
    sk = math.sqrt(k)
    rate, floor = (1 + sk) / 2, (1 - sk) / 2
    print(f"{q:>8.3g} {k:>10.6f} {rate:>14.6f} {floor:>15.3e} {-math.log(rate):>25.6f} {-math.log(floor):>9.3f}")
print("\nAt their lattice step h = a the pullback asks exp(-a m) <= rate < 1, i.e. a m >= -log rate: a gap of order one")
print("in lattice units, where asymptotic freedom puts a m near exp(-bar/slope). With h free it is the gap.")
