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
