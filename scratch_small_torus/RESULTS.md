# Small-torus study of the transfer step (2026-11-16)

Tom: "we need to try and understand this", "yeah go for it", "sage math is good". Question: in the bound of
`LetterFlip.lean`, the second eigenvalue `λ₂ ≤ ℓ` (Haar measure) and the top eigenvalue `λ₁ ≥ ⟨1, D1⟩²`, which one
loses what, and what does the true ratio `λ₂/λ₁` (the gap) do as the volume grows?

Receipt: `small_torus_transfer_2026_11_16.sage` (run from this folder: `sage small_torus_transfer_2026_11_16.sage`),
numerics in `torus_core.py`. Outputs: `_out/small_torus_z2_main.txt` (and `.json`), `_out/su2_one_link.txt`.
All checks (A)–(F) pass.

## The model

ℤ₂ lattice gauge theory, the submission's slice form `T = D K D` (`LetterFlip.heat_eq_evenPart_mul_kin`):
`D = e^{−β_s V/2}`, `V` the sum of plaquette prices (`1 − g`, so 0 or 2); `K` the kinetic step with the temporal
gauge field integrated, normalised so `K1 = 1`. On gauge-invariant functions `K` is diagonal in the cycle characters,
eigenvalue `tanh(β_t)^{|cycle|}`. Exact, in gauge-orbit coordinates (a GF(2) cycle basis computed by Sage: plaquettes,
then one line per direction), split by electric-flux sector. Isotropic coupling `β_s = β_t = β`, as in the submission.

Slices: 2D tori 2×2 … 4×5 (the 3D theory, up to 20 plaquettes, sector dimension up to 2¹⁹) and the 3D torus 2×2×2
(the submission's 4D theory, 24 plaquettes). For ℤ₂ the Doeblin constant `1 − e^{−2β}/linkZ` equals the letter
`tanh β`; on the no-flux sector the kinetic contraction is `ℓ⁴` (the shortest contractible cycle is a plaquette).

Checks: (A) cycle bases; (B) the 2×2 table of the Chapter 14 addendum, reproduced to all its digits; (C) the fast
operator against a dense matrix of character sums with a 40-digit symmetric eigensolver (2×2, 2×3, every sector);
(D) on every run `λ₂(no flux) ≤ ℓ⁴`, flux tops `≤ ℓ^{shortest period}`, `λ₁ ≥ ⟨1,D1⟩²`; (F) SU(2) one-link constants,
Bessel against quadrature.

## What it shows

**1. The true gap is stable in volume away from the transition.** No-flux ratio `r₀ = λ₂/λ₁`:

| β | 2×2 | 2×3 | 3×3 | 3×4 | 4×4 | 4×5 |
|---|---|---|---|---|---|---|
| 0.25 | 0.0062 | 0.0052 | 0.0035 | 0.0035 | 0.0035 | 0.0035 |
| 0.50 | 0.079 | 0.099 | 0.066 | 0.059 | 0.053 | 0.053 |
| 0.76 | 0.086 | 0.138 | 0.197 | 0.250 | 0.302 | 0.347 |
| 1.00 | 0.032 | 0.042 | 0.050 | 0.055 | 0.058 | 0.061 |

β = 0.76 is the critical coupling of 3D ℤ₂ gauge theory (≈ 0.7614, dual to 3D Ising); there the ratio climbs with the
volume, as a closing gap should. On both sides it settles.

**2. The slack is mostly in the numerator, not the denominator.** Both eigenvalues carry the vacuum's free energy,
`λ ~ e^{−f·P}` (`P` plaquettes). The proved bound `λ₂ ≤ ℓ⁴` is absolute: it has no `e^{−fP}`. So its slack `ℓ⁴/λ₂`
grows like `e^{fP}`; the floor `⟨1,D1⟩²` loses only `e^{(f_floor − f)P}`. At β = 0.5:

| slice | P | numerator slack `ℓ⁴/λ₂` | denominator slack `λ₁/⟨1,D1⟩²` | ratio bound `ℓ⁴/⟨1,D1⟩²` | true `r₀` |
|---|---|---|---|---|---|
| 2×2 | 4 | 2.4 | 1.4 | 0.26 | 0.079 |
| 3×3 | 9 | 19 | 1.9 | 2.4 | 0.066 |
| 4×4 | 16 | 313 | 3.0 | 51 | 0.053 |
| 4×5 | 20 | 1383 | 4.0 | 291 | 0.053 |

Per plaquette: `f = 0.369` (the numerator's loss rate) against `f_floor − f = 0.069` (the denominator's). Which loss
dominates depends on the coupling: `f` against `f_floor − f` is 0.369 vs 0.069 at β = 0.5, 0.379 vs 0.240 at 0.76,
0.253 vs 0.507 at 1.0, 0.097 vs 0.886 at 1.5. Below the transition the numerator loses more; above it the
denominator does. This refines the Chapter 14 addendum, which says the bound "succeeds for the numerator, fails for
the denominator": the numerator bound is volume-independent, but `λ₂` is exponentially small, so in the ratio it is
the larger loss in the confined phase.

**3. In the vacuum's own law the letter is about right at small coupling, and too small above it.** In the
ground-state frame (`T/λ₁` conjugated by the vacuum `Ω`, a Markov step for the law `Ω²`), the mean-zero plaquette has
Rayleigh quotient (its "vacuum letter") 0.0446, 0.0420, 0.0416, 0.0416 at β = 0.5 on 2×2, 3×3, 4×4, 4×5: stable, and
close to the Haar letter `ℓ⁴ = 0.0456`. But the gap is not the plaquette's: on 4×5, `r₀` against `ℓ⁴` is
9.78e−5 < 9.87e−5 (β = 0.1), 3.48e−3 < 3.60e−3 (0.25), **0.0309 > 0.0293 (0.44)**, **0.0528 > 0.0456 (0.5)**, and
0.347 against 0.169 at the transition. So "`λ₂/λ₁ ≤ ℓ⁴`", the Haar letter used as the constant in the vacuum's law, is
true at small β and false from about β = 0.4. A vacuum-law bound needs a coupling-dependent constant above the letter,
reaching 1 at the transition.

**4. Flux sectors.** Confined side: the top flux ratio falls with the shortest period (β = 0.5: 0.36, 0.19, 0.095 on
2×2, 3×3, 4×4), a string tension times a length. Deconfined side (β ≥ 1): it goes to 1 (0.92, 0.98, 0.995, 0.999),
flux states degenerate with the vacuum. These are the states that close the all-sector gap in a small box; a local
observable does not reach them.

**5. The 3D slice (the submission's 4D theory), 2×2×2 only.** `r₀` = 0.0084, 0.22, 0.13, 0.0046 at β = 0.25, 0.44, 0.5,
0.76, and `⟨U_p⟩` in the vacuum jumps 0.26 → 0.76 → 0.94 across β = 0.25, 0.44, 0.5: the first-order transition of 4D
ℤ₂ gauge theory at the self-dual β = ½ log(1 + √2) ≈ 0.4407. One volume only, so no volume dependence; the numerator
slack is already 80–470 at P = 24 for β between 0.25 and 0.5.

**6. SU(2), one link.** The Doeblin constant of `KineticDoeblin.lean` against the sharp letter `I₂/I₁`:

| β | 0.1 | 0.5 | 1 | 2 | 5 | 8 |
|---|---|---|---|---|---|---|
| letter `I₂/I₁` | 0.025 | 0.124 | 0.240 | 0.433 | 0.719 | 0.819 |
| Doeblin | 0.096 | 0.412 | 0.675 | 0.915 | 0.9993 | 0.999997 |
| Doeblin / letter | 3.85 | 3.33 | 2.81 | 2.11 | 1.39 | 1.22 |

For ℤ₂ the two coincide (`tanh β`); for SU(2) Doeblin is several times larger, and `1 − Doeblin ≈ 3·10⁻⁶` at β = 8
against `1 − letter = 0.18`. The higher letter `I₃/I₁` is below `I₂/I₁` at every β, so the fundamental is the sharp
constant. And through `TensorContraction` the route gives one power of the constant on the whole complement, where the
plaquette sector's true contraction is `letter⁴` (`3.5·10⁻²` against 0.915 at β = 2).

## What it means for `KineticContraction`

Finishing it gives `λ₂ ≤ linkZ^N · ℓ` on the submission's kernel. On these tori that bound is already off from `λ₂`
by a factor growing like `e^{fP}` (1383 at 20 plaquettes, β = 0.5), because it is in Haar normalisation; no statement
normalised by the vacuum can come from it. The quantity a gap needs is `r₀`, the ratio in the vacuum's frame.
Numerically it is stable in volume off the transition, close to `ℓ⁴` at small coupling, above `ℓ⁴` from about
β = 0.4, and climbing towards 1 at the transition. A bound on it is a letter in the vacuum's law with a constant that
is not the Haar letter: the open statement of the route (contraction off the vacuum), seen on small tori.

## Not done

* SU(2) on a slice. Exact diagonalisation is out of reach even with the 120-element binary icosahedral group on a
  2×2 slice (about 120⁵ gauge-fixed configurations). Only the one-link constants are computed.
* Larger tori: 5×5 (sector dimension 2²⁴) and 2×2×3 (2²²) are coded (`sage small_torus_transfer_2026_11_16.sage big`)
  but not run (about an hour of CPU).
* Anisotropic couplings beyond the 2×2 check.

# The doubling defect on the same tori (2026-11-17)

Laboratory step of `PLAN.md`, "The attack", order item 2 (Tom: "and go"). Question, registered in the script before
the run: the trace route reduces the gap to the doubling defect being below a threshold at one box (T8); how large is
the three-direction defect at the smallest box, `Δ₃(2) = 8 log Z(2,2,2) − log Z(4,4,4)`, on these exact tori, against
the two-direction yardstick `2⁻¹⁰` of `TraceDoubling.lean`?

Receipt: `doubling_defect_2026_11_17.sage`; outputs `_out/doubling_defect_z2.txt`, `.json`. `Z = linkZ^(#links·n) ·
S(slice, n)` with `S = Σ_flux Tr T_eⁿ`; the power of `linkZ` cancels in `Δ₃`.

Checks. (B) traces from batched columns against dense spectra on 3×3: agree to `8.6·10⁻¹⁶`. (C) cycle bases: pass.
(A) the formula for `Z` against a brute-force sum over the `2²⁴` fields of the 2×2×2 torus: **failed in the first
run, through an error in the check itself** (Sage reads `^` as a power, so the plaquette masks were all zero and the
brute-force mean was 1; first output kept as `_out/doubling_defect_z2_run1_checkA_bug.txt`). With `^^` the check
passes to all twelve printed digits at β = 0.25 and 0.5 (`_out/doubling_defect_z2_checkA.txt`). The table code was
not changed; the full script was rerun for a receipt with all checks in one file.

## What it shows

| β | `Δ₃(2)` | below `2⁻¹⁰ = 9.77·10⁻⁴` | `r₀` (4×4, no flux) | box side 2 in no-flux correlation lengths |
|---|---|---|---|---|
| 0.05 | `2.99·10⁻⁴` | yes | `6.2·10⁻⁶` | 24.0 |
| 0.10 | `4.74·10⁻³` | no | `9.8·10⁻⁵` | 18.5 |
| 0.15 | `2.38·10⁻²` | no | `4.8·10⁻⁴` | 15.3 |
| 0.20 | `7.46·10⁻²` | no | `1.5·10⁻³` | 13.0 |
| 0.25 | `0.183` | no | `3.5·10⁻³` | 11.3 |
| 0.30 | `0.385` | no | `7.0·10⁻³` | 9.9 |
| 0.40 | `1.32` | no | `2.1·10⁻²` | 7.7 |
| 0.50 | `3.49` | no | `5.3·10⁻²` | 5.9 |
| 0.76 | `9.91` | no | `0.30` | 2.4 |
| 1.00 | `9.75` | no | `5.8·10⁻²` | 5.7 |

**1. At the smallest box the input is not met at any coupling of the table.** `Δ₃(2) ≤ 2⁻¹⁰` at β = 0.05 and not
from β = 0.10 on. But `2⁻¹⁰` is the two-direction number. The three-direction threshold was proved after the run was
registered (`YMGap/TraceDoublingFour.lean`, `θ_d = 4^{−(d+3)}`): `2⁻¹² = 2.44·10⁻⁴`, and `Δ₃(2) = 2.99·10⁻⁴` at
β = 0.05 is above it. The thresholds are sufficient ones; nothing says they are sharp.

**2. The no-flux correlation length is the wrong yardstick here.** At β = 0.10 the box is 18.5 no-flux correlation
lengths wide and the defect is still five times the yardstick, against 9.4 (two dimensions) and 12.4 (four) for the
scalar calibrations of Chapter 14 §14.4. *[reading, not tested]* The defect at period 2 is carried by the flux
sectors, whose top ratio is `ℓ^{period} = tanh(β)²` (0.0099 at β = 0.1), far above `r₀ ≈ 10⁻⁴`: the states "with flux
round a period, which a scalar does not have" of the Chapter 14 addendum. A no-flux-only defect was not computed.

**3. The time defects square, as proved, on the confined side.** `p(n) = 2 log S(n) − log S(2n)`:

| β | 2×2: `p(1)`, `p(2)`, `p(4)` | 3×3: `p(1)`, `p(2)`, `p(4)` | 4×4: `p(1)`, `p(2)` |
|---|---|---|---|
| 0.10 | `8.2·10⁻²`, `7.9·10⁻⁴`, `7.8·10⁻⁸` | `1.4·10⁻²`, `1.2·10⁻⁵`, `1.2·10⁻¹¹` | `5.0·10⁻³`, `4.6·10⁻⁷` |
| 0.25 | `0.54`, `3.0·10⁻²`, `1.2·10⁻⁴` | `0.32`, `3.0·10⁻³`, `6.2·10⁻⁷` | `0.24`, `6.1·10⁻⁴` |
| 0.50 | `1.69`, `0.55`, `6.9·10⁻²` | `2.70`, `0.30`, `6.3·10⁻³` | `3.90`, `0.18` |
| 0.76 | `1.80`, `1.30`, `1.00` | `3.34`, `1.54`, `1.23` | `5.72`, `2.01` |
| 1.00 | `1.58`, `1.38`, `1.34` | `2.42`, `1.41`, `1.38` | `4.02`, `1.48` |

Every `p(2n) ≤ 4 p(n)²` once `p(n) ≤ ¼`, as `SliceDoubling.defect_double_le` says. On the confined side the time
defect falls with the spatial size at fixed period (β = 0.1, period 1: `8.2·10⁻²`, `1.4·10⁻²`, `5.0·10⁻³` on 2×2,
3×3, 4×4); at β = 0.5 it rises with it.

**4. On the deconfined side the defect counts the flux sectors.** At β = 1 the time defect does not fall: it sits at
`1.34`–`1.38` on 2×2 and `1.38` on 3×3, and `log 4 = 1.3863`. The slice has `2² = 4` flux sectors, degenerate with
the vacuum there (finding 4 above: flux ratio 0.92 to 0.999), so `Z(n) ≈ 4 λⁿ` and `p → log 4`. The defect is the
logarithm of the number of degenerate vacua on the torus, and the criterion fails there as it must: the trace does
not concentrate on one state.

## What it means for the trace route

The doubling criterion's input on a gauge torus is governed by the lightest state round a period, which is a flux
state, with energy string tension times the period, and not by the no-flux gap. So T8 at a box of side `L` asks for
`(number of flux directions) · e^{−σL·L}` small, not `e^{−L/ξ}` with the glueball's `ξ`: the scalar calibration
(twelve correlation lengths) does not carry over. This is `ℤ₂` in three dimensions at the smallest box; it says
nothing about the size of the defect for Yang–Mills in four.

## Not done

* The defect restricted to the no-flux sector (the test of reading 2).
* The 3×3 → 6×6 doubling (a 6×6 slice has sector dimension `2³⁵`).
* The four-direction defect: the 2×2×2 slice is coded, 4×4×4 is out of reach by this method.
