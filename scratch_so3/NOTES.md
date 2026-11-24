# The SO(3) ⊕ 1₄ time defect: Migdal–Kadanoff on their weight (2026-11-23)

Tom, 2026-11-23: "Yes, aim there", at the one input left at `SO(3) × ℤ/2` after `CycleDoor.cycleInput₂` (the `ℤ/2` cycle
sums, proved): `SO3Defect.SOTimeMixing X K`, the time defect of `SO(3) ⊕ 1₄` at most `K e^{−n/X(2β)}` at every coupling
and every side `n ≥ X(2β)`, with `MixingLengthAt gauge₂ X`. A laboratory, not a proof. Files: `mk_so3.py`, `mk_so3.out`.

## The weight

`SO3Lift.price_ad`: their SO price of `ad U` is `(4 − (Re tr U)²)/7 = (4/7) sin²θ` on the class angle of `U ∈ SU(2)`. Their
weight `e^{−β · price}` is the SU(2) class function `e^{−(4β/7) sin²θ}`, even under `U ↦ −U`, so only integer spins carry
it (`a_{1/2} = 5·10⁻¹⁷` at `β = 5`). At small fields it is the fundamental action at `β_F = 8β/7`, so asymptotic freedom
predicts a correlation length `e^{(3π²/11)(8/7)β} = e^{3.08 β}`.

## Results

`scratch_mkflow`'s step (bond moving `w ↦ w⁴`, then decimation `a_j ↦ a_j⁴`), on the adjoint coefficient `a₁`:

| β | 2 | 4 | 6 | 8 | 10 | 12 | 16 | 20 | 24 |
|---|---|---|---|---|---|---|---|---|---|
| `a₁` at the start | 0.108 | 0.238 | 0.373 | 0.495 | 0.593 | 0.667 | 0.761 | 0.814 | 0.847 |
| steps to `a₁ < 0.1` | 1 | 9 | 18 | 27 | 36 | 45 | 64 | 82 | 100 |
| steps to the flip's base | 3 | 10 | 20 | 29 | 38 | 47 | 65 | 84 | 102 |

The flip's base is `β = log(19/17)/2 = 0.0556` (`WilsonFlip`, every group), where `a₁ = 0.00266`.

* **Compression reaches the base from every coupling.** In this approximation the time defect of `SO(3) ⊕ 1₄` falls to
  the strong-coupling regime, where the record proves it decays, after a number of blockings linear in `β`.
* **The count is `4.56 β + O(1)`,** so the scale is `2^{4.56β} = e^{3.16β}`, within 3% of asymptotic freedom's `e^{3.08β}`.
  This is the same agreement as for SU(2)'s fundamental weight (`scratch_mkflow`).

## What it says, against the door

* The hierarchical model, where bond moving and decimation are exact, carries `SOTimeMixing` with `X` at the
  asymptotic-freedom scale. So the open input is right in kind: a defect that decays on the correlation length, from
  every coupling.
* `MixingExponent`'s verdict stands. The exponential door `X = C₀e^{κb}` holds for the families only when
  `2κ · slope < 1`, and a mixing length is at least a correlation length, which sits at the exponent. The MK scale is 3%
  above it. So the door with a pure exponential is marginal, and `soTimeDefectAt_of_mixing` with the true scale (two-loop
  running included) is the form to aim at.
* **Not shown.** That the true 4D lattice obeys the MK recursion. Bond moving is bounded from one side only, and
  `BondMoving` shows a two-sided sandwich cannot give the defect. The step from this model to their lattice is
  `CompressionAt`.

## The heat-kernel Migdal–Kadanoff map and its gain (`heat_gain.py`, `heat_gain.out`)

On `TorusTwoD`'s heat-kernel weights `a_n = e^{−(c/4) n(n+2)}` decimation is exact (`c ↦ 4c`). Bond moving `w ↦ w⁴` leaves
the family; matching `a₁` (`a₂` for `SO(3) ⊕ 1₄`) projects it back. One step is then `c ↦ R(c)`.

| c | 0.02 | 0.05 | 0.1 | 0.2 | 0.4 | 0.8 | 1.5 | 3 | 6 |
|---|---|---|---|---|---|---|---|---|---|
| `(R − c)/c²`, SU(2) | 0.1254 | 0.1261 | 0.1271 | 0.1293 | 0.1340 | 0.1448 | 0.1697 | 0.2592 | 0.2949 |
| `(R − c)/c²`, `SO(3) ⊕ 1₄` | 0.1254 | 0.1261 | 0.1271 | 0.1293 | 0.1340 | 0.1875 | 0.6589 | 0.6895 | 0.4230 |

* **The heat-kernel step is marginal at leading order** (bond moving `c/4`, decimation `4c`). The gain is
  `R(c) − c = c²/8 + …`, positive at every `c` tested.
* **The projection is accurate at weak coupling.** The next coefficient of `w⁴` agrees with the heat weight's to 10⁻⁴ for
  `c ≤ 0.4`. It drifts at strong coupling, where the descent has already reached the base.
* **The gain gives the count.** `1/c` falls by about `1/8` per step, so from `c₀ ≈ 2/β` the base is reached in about
  `8/c₀ = 4β` steps: `scratch_mkflow`'s `4β − 2`. In Lean: `HeatDescent.descent_reach` (`(1 + κc_s)/(κc₀)` steps),
  `descentCount_heat`, `sBounded_heat`, and the terminal at `SO(3) × ℤ/2` from the gain,
  `jointExistenceWithGapAt₂_of_heatGain`.

## Why the step gains: the tilt of bond moving (`gain_mechanism.py`, `tilt_mp.py`, `tilt_slope.py`)

The heat weight at `c/4` is a probability measure `ρ_c` on the class angle (Haar `(2/π) sin²θ dθ`), with `⟨cos θ⟩ = e^{−3c/16}`.
Bond moving is `ρ_c` tilted by `r_c = w_c⁴/w_{c/4}`. If `r_c` rises on `(0, π)`, Chebyshev's correlation inequality gives
`⟨cos θ⟩_{w_c⁴} ≤ e^{−3c/16}`, that is `R(c) ≥ c`.

* **`gain_mechanism.py`** (double precision, the character series). The gains agree with `heat_gain.py`. Its monotonicity
  column is not usable below `c = 2`: `w_c⁴` underflows near `θ = π`, hence the `False`/`nan`. `tilt_mp.py` settles it.
* **`tilt_mp.py`** (60 digits, the image sum `w_c ∝ Σ_k (θ + 2πk) e^{−(θ+2πk)²/c}/sin θ`, Jacobi). The closed form agrees with
  the series up to a constant (4.55175158894 at four angles, `c = 1`). `log r_c` increases on a 300-point grid of `(0, π)` at
  every `c` from 0.01 to 20.
* **`tilt_slope.py`** (50 digits). `a(c) = min dr/dh` in `h = 1 − cos θ`, `r` normalised to mean `1` under `ρ_c`:

| c | 0.02 | 0.05 | 0.1 | 0.2 | 0.4 | 0.8 | 1.5 | 3 |
|---|---|---|---|---|---|---|---|---|
| `a(c)` | 0.9963 | 0.9907 | 0.9814 | 0.9629 | 0.9266 | 0.8560 | 0.7388 | 0.5171 |
| `R − c` | 5.017e-5 | 3.151e-4 | 1.2712e-3 | 5.173e-3 | 0.02145 | 0.09265 | 0.3818 | 2.333 |
| `(16/3) a Var e^{3c/16}` | 4.971e-5 | 3.080e-4 | 1.2141e-3 | 4.716e-3 | 0.01779 | 0.06324 | 0.1801 | 0.4487 |
| `c²/8` | 5.0e-5 | 3.125e-4 | 1.25e-3 | 5.0e-3 | 0.02 | 0.08 | 0.2813 | 1.125 |

  `⟨cos θ⟩_ρ` and `Var_ρ(cos θ)` agree with `e^{−3c/16}` and `(1 + 3e^{−c/2})/4 − e^{−3c/8}` to every digit printed.

* **The bound is the gain at weak coupling.** `a → 1` as `c → 0`, and `(16/3) a Var e^{3c/16} → c²/8`. In Lean (`HeatGain`):
  quantitative Chebyshev (`chebyshev_quant`), `Var ≥ (3/128)c²e^{−c/2}` (`varC_ge`), and `R ≥ c + (m/8)c²e^{−5c/16}` for a tilt
  of slope `m` (`Rval_gain`). The slope itself, for the actual heat kernel, is not proved.

## The edge at θ → π and the log-slope (`tilt_edge.py`, `tilt_logslope.py`)

`tilt_mp.py` and `tilt_slope.py` used uniform grids of 300–600 points. At small `c` they did not resolve `π − θ ~ c`,
where the `k = 0` and `k = −1` images cancel. `tilt_edge.py` computes `df/dh` pointwise from the image sum (80 digits) on
a grid dense near `0` (scale `√c`) and near `π` (down to `10⁻¹² c`).

* **The edge is steep, not flat.** At `c = 0.005` the slope of the normalised tilt is `7.8·10¹⁷` at `π − 10⁻⁹c`,
  `3.0·10¹³` at `π − c`. The minimum is always at `θ → 0`: 0.99907 (`c = 0.005`), 0.98139 (0.1), 0.92670 (0.4), 0.35056 (6),
  about `1 − 3c/16` at small `c`, the normalisation `1/⟨(θ/sin θ)³⟩`.
* **`tilt_logslope.py`: the log-slope** `Λ = (d log r/dθ)/sin θ`, the quantity `HeatSlope.TiltLogSlope` asks, with no
  normalisation. Its minimum is `1` at `θ → 0` for every `c` from 0.005 to 0.4, the curvature factor's
  (`3 log(θ/sin θ)`, `HeatSlope.curvature_slope`). The images move it by at most `5·10⁻⁶⁹` on `(0, π/2]` for `c ≤ 0.1`,
  `10⁻⁴⁰` at `c = 0.2`, `1.4·10⁻¹⁹` at `c = 0.4`.
* **Near `π`, two images.** With `φ = π − θ` and `ψ = 2πφ/c`, the two nearest images give
  `r ∝ [π sinh ψ − φ cosh ψ]⁴/(sin³φ [π sinh 4ψ − φ cosh 4ψ])`; the Gaussians cancel here too. At leading order this is
  `(2π/c)³ sinh⁴ψ/(ψ³ sinh 4ψ)`, which falls in `ψ` (log-derivative `4 coth ψ − 3/ψ − 4 coth 4ψ < 0`), so `r` rises toward `π`.
