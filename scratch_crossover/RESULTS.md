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
  `P` is too small to resolve here, so the extensivity test can only speak on the deconfined side. (Corrected by the
  data below: there the excited weight does grow with the volume, ratio about `4.5`, like a plasma's entropy, not a
  fixed sector degeneracy as first expected.)

## n = 2 (complete)

| β | P(2) | ± | spin² | D(2) | ± |
|---|---|---|---|---|---|
| ≤ 0.6 | ≈ 0 | 0.01 | ≈ 0 | ≈ 0 | 0.006 |
| 1.0 | 0.07 | 0.02 | 0.14 | 0.09 | 0.01 |
| 1.4 | 0.39 | 0.02 | 0.65 | 0.40 | 0.01 |
| 1.8 | 1.58 | 0.03 | 1.59 | 1.60 | 0.01 |
| 2.2 | 2.89 | 0.04 | 1.89 | 3.73 | 0.02 |
| 3.0 | 3.87 | 0.04 | 1.96 | 5.19 | 0.02 |

On the 2-torus the spin rises smoothly from `β ≈ 0.7`; `D ≥ P/2` at every point.

## One doubling, n = 2 → 4

| β | P(2) | P(4) | D(4)/D(2) | D(4)/D(2)² |
|---|---|---|---|---|
| 1.4 | 0.39 | 0.07 | 0.09 | 0.22 |
| 1.6 | 0.83 | 0.18 | 0.09 | 0.11 |
| 1.8 | 1.58 | 0.17 | 0.03 | 0.02 |
| 2.0 | 2.37 | 0.19 | 0.03 | 0.009 |
| 2.2 | 2.89 | 1.07 | 0.22 | 0.06 |
| 2.6 | 3.47 | 3.18 | 0.75 | 0.16 |

Where the doubled torus is past the crossover and the small one is not (`β ≈ 1.6–2.0`), one doubling crushes the
defect, far below its square. Once both are deconfined (`β ≥ 2.2`) the ratio levels off and there is no contraction.
Below `β ≈ 1.3` the `n = 4` values are below their noise (about `0.1`), so the ratios there say nothing.

## The two laws

`P_L(N) = 2 log Z(L³ × N) − log Z(L³ × 2N)`, from the extra tori `4³×2` and `2³×8`.

| β | P₂(2) | P₂(4) | P₄(2) | P₄(4) | P₄(2)/P₂(2) |
|---|---|---|---|---|---|
| 1.2 | 0.18 | 0.06 | −0.09 | 0.14 | — |
| 1.7 | 1.17 | 0.21 | 0.34 | 0.18 | 0.29 |
| 1.8 | 1.58 | 0.37 | 0.93 | 0.17 | 0.59 |
| 1.9 | 2.00 | 0.61 | 2.42 | 0.18 | 1.21 |
| 2.0 | 2.37 | 0.89 | 5.39 | 0.19 | 2.27 |
| 2.2 | 2.89 | 1.49 | 12.46 | 1.07 | 4.31 |
| 3.0 | 3.87 | 2.36 | 17.24 | 3.73 | 4.46 |

(errors at `β = 3`: `0.04, 0.06, 0.13, 0.17`.)

* **The `N_t = 2` deconfinement point.** `P₄(2)` (spatial side 4, period 2) jumps at `β ≈ 1.8–1.9`, where SU(2)
  deconfines at `N_t = 2` (literature `β_c ≈ 1.880`). With `P₄(4)` at `β ≈ 2.2` (literature `2.299` at `N_t = 4`),
  the crossing moves to larger `β` as the period doubles, as asymptotic freedom says.
* **Time contraction at fixed space** (`CSpectrum.p_double_le`, proved: `P(2N) ≤ 4 P(N)²` once `P(N) ≤ ¼`). Consistent
  within the errors where it applies: at `β = 1.1`, `4 P₂(2)² = 0.051` and `P₂(4) = 0.048`; at `β = 1.2`, `0.125`
  against `0.063`.
* **Spatial extensivity.** In the deconfined phase the excited weight grows with the volume. `P₄(2)/P₂(2)` levels off
  near `4.5`, below the `8` of a free plasma at these sizes. In the confined phase `P₄(2)` is below its noise, so the
  law a finite-size criterion needs cannot be read off here.

## With route R9 (another session, same day: `InertiaFlow`, `ResonanceDoor`, `SectorResonance`)

R9 reads the gap along the path `[0, β]` as the absence of a crossing. At `β = 0` the excited flux sectors are empty;
the open input `FamilySectorResonanceFree` is that no flux sector crosses the threshold `e^{−Δa}·λ_top` on the way.
The jump of the time defect here is that crossing: the excited flux sectors come up to the vacuum and the thermal
state mixes. In these data the crossing is monotone in `β` (no spurious crossing, then a return), and it sits at a
physical size: at `β ≈ 2.2` the 4-torus is about `0.8 fm` across, near `1/T_c ≈ 0.7 fm` for SU(2). Reading (not
proved): R9's input holds for families whose tori stay physically larger than about `1/T_c` and fails for smaller
ones. Proving it is the same open crossover: tori above `1/T_c` stay confined as `a → 0`.
