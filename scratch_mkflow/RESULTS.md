# Compression toward Haar in four dimensions: the Migdal–Kadanoff flow for SU(2) (2026-11-23)

Tom, 2026-11-23: "aren't we compressing blackhole we use th haar in the RH-lean can you try". A laboratory, not a
proof.

## The picture, and where it already stands in the record

* **rh-lean** (`hecke_touch/NOTES.md`, reading, not Lean): down the rungs the hole goes dark. At the Hawking–Page rest
  rung (`z → 0`) only the Haar repulsion of the holonomy is left, and `E|tr Uⁿ|² = n` holds (Diaconis–Shahshahani).
  Haar is the confined end.
* **Compression in time** is proved here, and it squares toward Haar: `CSpectrum.p_double_le`, `ThermalWiring.P_sq`.
* **In two dimensions** compression is exact: gluing plaquettes raises each character coefficient to the power of
  the area (`TorusTwoD`).
* **The SU(2) lab** (`scratch_halfturn`): confined, the time holonomy is Haar.
* **What is open** is compression in space at weak coupling.

## Method

`mk_flow.py`, `mk_steps.py`. Their weight is `exp(−β(1 − tr U/2))`, with normalized character coefficients
`a_j = I_{2j+1}(β)/I_1(β)`. One Migdal–Kadanoff step with scale 2 in four dimensions has two parts:
* **bond moving**: each plaquette weight is raised to the power `2^{d−2} = 4`. Reflection positivity, the chessboard
  (`ThermalWiring.wilson_chess`), bounds this step, but from one side only;
* **exact decimation in a plane**: four plaquettes are glued into one, `a_j → a_j⁴`, as on the 2D torus.

Haar is `a_j = 0` for `j > 0`. The class angle uses 4000 points and the characters run to `2j = 400`.

## Results

`a_{1/2}` along the flow (`mk_flow.out`): it decreases from every `β`, slowly at first, then collapses
doubly-exponentially once it is small (compression squares).

| β | 1 | 2 | 3 | 4 | 6 | 8 |
|---|---|---|---|---|---|---|
| start | 0.240 | 0.433 | 0.568 | 0.658 | 0.763 | 0.819 |
| after 6 steps | 5e−20 | 0.169 | 0.450 | 0.595 | 0.736 | 0.805 |
| after 12 steps | — | 1e−26 | 0.002 | 0.324 | 0.641 | 0.757 |

Compressions needed to reach `a_{1/2} < 0.1` (`mk_steps.out`):

| β | 2 | 3 | 4 | 5 | 6 | 8 | 10 | 12 |
|---|---|---|---|---|---|---|---|---|
| steps | 6 | 10 | 14 | 18 | 22 | 30 | 38 | 46 |

The count is exactly `4β − 2`, so the length at which the plaquette reaches Haar is `ξ ∝ 2^{4β} = e^{2.773 β}`.
One-loop asymptotic freedom for SU(2) (`β = 4/g²`, `b₀ = 11/(24π²)`) gives `ξ ∝ e^{(3π²/11)β} = e^{2.692 β}`. The
two exponents agree within 3%.

## Reading (not proved)

* **Compression drives every coupling to Haar.** In this approximation the theory is confined at every `β`, and the
  number of compressions needed grows linearly in `β`.
* **This is the dynamical scale the two Anthropic papers lack** (PLAN §2 I). `2^{4β}` lattice steps is a fixed
  physical length, `1/Λ`, whose exponent is that of asymptotic freedom. A torus larger than that is confined at the
  temperature of its own size, which is the open input `PeriodRateConnected` in this approximation.
* **Why it is not a proof.**
  * Bond moving is an approximation. Reflection positivity bounds it from one side only: the partition function
    from above.
  * The time defect needs two-sided control. That was Tomboulis's 2007 route: Migdal–Kadanoff upper and lower bounds
    joined by an interpolation. As I recall, Ito and Seiler pointed out a gap in that interpolation.
  * The step the record would need is the same: a two-sided bound on bond moving at their couplings.

## The descent to the flip's base (`mk_descent.py`, `mk_descent.out`; for `CompressionDoor.DescentAt`)

The base of the compression door is `WilsonFlip`'s range, `β < log(19/17)/2 = 0.05561`, where `a_{1/2} = 0.0139`.
Compressions needed to bring `a_{1/2}` below that:

| β | 2 | 3 | 4 | 6 | 8 | 10 | 12 |
|---|---|---|---|---|---|---|---|
| compressions | 7 | 11 | 15 | 23 | 31 | 39 | 47 |

That is exactly `4β − 1`, one more than the count to `0.1`: once small, the coefficient collapses. In this
approximation the descent reaches the base after `log₂ ξ + O(1)` blockings, `ξ ∝ e^{2.773β}`.

## The two-sided bound, tried (`YMGap/BondMoving.lean`, standard axioms)

* **Exact compression keeps the time defect** (`D_add_vol`). An exact blocking changes the action by a constant per
  site, and a doubling defect does not see a constant per site. In 2D this is a theorem (`TorusTwoD.P_compressN`,
  `q_compressN`): exact compression down to Haar.
* **Two-sided bounds of one shape leave a slack equal to the volume** (`D_le_of_sandwich`, sharp by
  `D_sandwich_sharp`).
  * If the fine log-partition function sits between two blocked ones whose free energies per site differ by
    `c₁ − c₂`, the time defect of the cube of side `n` is bounded only up to `2(c₁ − c₂) n⁴` (`wilson_slack`).
  * Tomboulis's interpolation matches the fine partition function at a parameter that depends on the box. The two
    boxes of the time defect, `n⁴` and `n³ × 2n`, can get different parameters, so `c₁ ≠ c₂`. This is, as I recall,
    the gap Ito and Seiler pointed out.
* **So two-sided bond moving alone cannot give `CompressionAt`.** The blocked normalizations would have to agree on
  both boxes to `O(n⁻⁴)`. That is exponentially small finite-size corrections, the gap itself.

## The vacuum corrections in the exponent (`mk_exponent.py`, `mk_exponent.out`; for `YMGap/VacuumExponent.lean`)

Ideal compression raises the coefficient to the fourth power. The MK step's correction is
`c_j = log a_{j+1} − 4 log a_j`.

| β | `c_j` at the start | near Haar |
|---|---|---|
| 1 | 4.03 | 5.545 |
| 2 | 2.55 | 5.545 |
| 4 | 1.29 | 5.545 |
| 8 | 0.61 | 5.545 |

* **Near Haar the correction is exactly `log 256 = 5.5452`.** Bond moving multiplies a small coefficient by four, and
  decimation raises that to the fourth power: `a ↦ 256 a⁴`.
* **At weak coupling it is small but nonzero.** The flow there is marginal: the corrected exponent
  `S_j = log a₀ + Σ c_i/4^{i+1}` goes down by about `0.002` per step at `β = 8`.
* **The collapse starts once `a < 256^{−1/3} = 0.157`** (`VacuumExponent.collapse` with `C = log 256`). In every
  run, `a` then falls like `exp(−δ 4^k)`.

The last entry of each run (`c` in the tens or hundreds) is below the quadrature's precision floor, not the flow.

## The half-step compression, scale `√2` (`mk_halfstep.py`, `mk_halfstep.out`; for `YMGap/HalfStepKernel.lean`)

The half-step `1 + i` is a compression by `√2`. In MK with `b = √2`: bond moving raises the weight to the power
`b^{d−2} = 2`, and decimation glues `b² = 2` plaquettes, `a ↦ a²`. Two half-steps are one doubling in scale.

| β | doublings to the flip's base | half-steps | half-steps / 2 |
|---|---|---|---|
| 2 | 7 | 10 | 5.0 |
| 4 | 15 | 21 | 10.5 |
| 6 | 23 | 33 | 16.5 |
| 8 | 31 | 45 | 22.5 |

* **Near Haar the correction per half-step is exactly `log 4`.** Bond moving doubles a small coefficient and
  decimation squares it. The collapse starts below `1/4`.
* **At weak coupling the correction is small and the flow is marginal:** `0.44` at `β = 4`.
* **The two step sizes disagree on the scale.** The half-step reaches the base after `2^{2.8β}` lattice spacings; the
  doubling needs `2^{4β}`. Their exponents are `1.94` and `2.77`, against one-loop asymptotic freedom's `2.69`.
* **So the MK error depends on the step.** The `b = 2` flow is close to asymptotic freedom; the half-step is not. The
  true descent is fixed by the physics, and choosing the step only changes the approximation, not the open bridge.
