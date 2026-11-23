# The crossover laboratory: SU(2) on small tori (2026-11-22)

Tom, 2026-11-22: "Attack the crossover". A laboratory, not a proof. It measures the merged statement of
`HolonomyLevels` and `StrongThermal` (the thermal holonomy near Haar = the excited weight = the time defect = the spin
of the holes) across the SU(2) crossover, and tests which contraction law a finite-size criterion could rest on.

## Method

* `su2_lab.py`: SU(2) Wilson action in the submission's convention, `exp(−β Σ_p price(U_p))`, `price = 1 − tr/2`, Haar
  prior (so `β` is their `β` and the standard SU(2) `β = 4/g²`). Checkerboard heatbath (Kennedy–Pendleton for
  `βk ≥ 2`, Haar rejection below) plus two overrelaxation steps per sweep. One `(torus, β)` point per job: 500 sweeps
  to thermalize from a Haar start, 20000 measured (8000 on `8⁴`), error from 20 bins.
* `analyze.py`: `d/dβ log Z = −(plaquettes) · ē` and `Z = 1` at `β = 0`, so
  `P(n) = 2 log Z(n⁴) − log Z(n³ × 2n) = ∫ 12 n⁴ (ē[n³×2n] − ē[n⁴])`, the spin `(a/M)² = 2(1 − e^{−P})`, and
  `D(n) = log Z(n⁴) − log Z((2n)⁴)/16 = ∫ 6 n⁴ (ē[(2n)⁴] − ē[n⁴])`, trapezoid on `β = 0, 0.1, …, 3.0`.
* Jobs: `jobs_sorted.txt` (tori `2⁴, 2³×4, 4⁴, 4³×8, 8⁴`), `jobs2.txt`/`jobs3.txt` (`4³×2`, `2³×8`, for the two laws).
  Each run's receipt is `runs/<torus>_b<β>.json`.

## Checks

* Plaquette `⟨tr/2⟩` on `8⁴` at `β = 2.3, 2.4, 2.5`: `0.6023, 0.6302, 0.6525` (the literature: `0.6022, 0.6300,
  0.6522`).
* Strong coupling: `ē = 1 − β/4 + …` (`0.9236` measured at `β = 0.3` on `4⁴`, `0.925` predicted).
* The proved inequality `D(n) ≥ P(n)/2` (`FluxCost.doublingDefect_ge_time`) holds at every `β`, within the errors
  below `β ≈ 2` and clearly above.

## n = 4 (complete)

| β | P(4) | ± | spin² | D(4) | ± |
|---|---|---|---|---|---|
| 0.5 | 0.13 | 0.05 | 0.24 | 0.02 | 0.02 |
| 1.0 | 0.12 | 0.07 | 0.23 | 0.04 | 0.03 |
| 1.5 | 0.12 | 0.09 | 0.22 | 0.05 | 0.04 |
| 2.0 | 0.19 | 0.12 | 0.34 | 0.07 | 0.06 |
| 2.1 | 0.33 | 0.13 | 0.56 | 0.21 | 0.06 |
| 2.2 | 1.07 | 0.15 | 1.32 | 0.81 | 0.07 |
| 2.3 | 2.06 | 0.16 | 1.74 | 1.84 | 0.07 |
| 2.4 | 2.64 | 0.16 | 1.86 | 2.72 | 0.07 |
| 2.6 | 3.18 | 0.17 | 1.92 | 3.51 | 0.08 |
| 3.0 | 3.73 | 0.17 | 1.95 | 4.19 | 0.08 |

Up to `β ≈ 2.0`, `P(4)` is zero within about 2σ of the cumulative error; strong coupling predicts it is essentially
zero there. Above, it jumps, and the spin is near its largest value `2` by `β ≈ 2.4`.

## Reading (not proved)

* **The merged thermal quantity is an order parameter of deconfinement.** The jump of `P(4)` sits at `β ≈ 2.2–2.3`,
  where SU(2) deconfines at time extent `N_t = 4` (literature `β_c ≈ 2.299`). Confined at temperature `1/n`, the
  thermal state is pure and the holes do not spin (the small holes below Hawking–Page). Deconfined, the state is mixed
  over about `e^{3.7} ≈ 40` states, and the spin is near its maximum.
* **The crossover along the family, restated.** A torus of physical size above `1/T_c` stays confined as `a → 0`. In
  lattice units: the critical time extent `N_t,c(β)` of the deconfinement transition grows like the correlation length.
  A reformulation, not a proof.
* **For a finite-size criterion.** Time contraction at fixed space is proved for countable spectra
  (`CSpectrum.p_double_le`). The missing law is spatial extensivity, `P_{2L}(N) ≈ 8 P_L(N)`. In the confined region
  `P` is too small to resolve here, so the extensivity test can only speak on the deconfined side, where it is expected
  to fail (sector degeneracy does not grow with the volume).

## Still running when this was written

`n = 2` (`2³×4`, `2⁴`: the jump should sit near `β_c(N_t = 2) ≈ 1.88`) and the shapes `4³×2`, `2³×8`. To finish:

    cd scratch_crossover && /opt/homebrew/bin/python3 analyze.py runs > RESULTS.txt
