# Area start lab: the start of `FluxTelescope.FamilyAreaStart` on exact tori (2026-11-19)

Tom: "Yes, measure it"; "can you just do it please and get it done". The numbers are exact, for the finite groups `ℤ₂`
and `Q8` on the only chains that fit. They are not proofs. They say nothing about `SU(2)` at weak coupling, and nothing
about the starts the door actually needs. The last section, *What the numbers do not say*, lists the limits.

## The question

The door `vortexArea_of_areaStart` (`YMGap/FluxTelescope.lean`, commit `a23f346bf`) runs the area chain with the
twist's sheet (`j`, `k`) held at the final size `m`.

* **The chain.** It starts from the slab `x₀ = crossTorus m c₀ c₀`, with periods `i : c₀`, `a : c₀`, `j : m`, `k : m`.
  It winds `i` and then `a` by `b`, up to the cube `m⁴`.
* **Its one input.** `Φ(x₀) Z(x₀) ≤ θ · Z(m⁴)^{1/W²}` with `W = m/c₀`. Here `Φ` is the mean vortex deficit of the
  twist on the plane `(i, a)` at `x_i = x_a = −1`, and `θ = e^{−ρ(ac₀)²}`.
* **The conclusion.** Then `Φ(m⁴) ≤ θ^{W²}` (`deficit_le_of_rate`).

The question is whether `θ < 1` holds on exact tori, and where.

## What was computed

* **The `ℤ₂` chain (`z2_door.py`, `z2_door.out`).** The only chain of the door that fits is `m = 2`, `c₀ = 1`, `b = 2`:
  * the start slab `x₀ = (1, 1, 2, 2)`;
  * the middle torus `y₀ = (2, 1, 2, 2)`;
  * the cube `x₁ = 2⁴`.

  Periods are in `torus4.py`'s axis order `(i, a, m, j)`.
* **Method for `y₀` and `x₁`.** The transfer matrix runs along `a` in temporal gauge, on the slice `2 × 2 × 2`
  (24 links, `2²⁴` states).
  * At `L = 1`: `Z = Σ_τ e^{−2β|c_τ|} Σ_X V(X)`, where `c_τ` are the links that the gauge transformation `τ` flips.
  * At `L = 2`: `Z = 2^{N_s} Σ_τ (1/N) Σ_{w ∩ c_τ = ∅} V̂_w² (1 + e^{−4β})^{24−|c|−|w|} (1 − e^{−4β})^{|w|} (2e^{−2β})^{|c|}`,
    with `V̂` the Walsh–Hadamard transform of the slice weight.
  * The twist is the centre insertion `U_M`, with `M` the `i`-links at `x_i = −1`.
* **The `Q8` slab (`q8_slab.py`, `q8_slab.out`).** The slab `x₀ = (1, 1, 2, 2)`, cut along `j`, using
  `torus4.orbit_kernels` on the slice `(1, 1, 2)` (8960 gauge orbits). `Z = tr T²` and `Z_twisted = tr T₁²`.
* **Couplings.** `β = 0.1, 0.25, 0.44, 0.5, 1, 2, 3, 4, 6, 8`.
* **Two measures of the start.**
  * `θ = Φ(x₀) Z(x₀) / Z(x₁)^{1/4}`, the door's own number, computed for `ℤ₂` only.
  * `θ_J = Φ(x₀) · e^{βN_p} Z(x₀)/|G|^{links}`. By Jensen, the Haar mean of `e^{β Σ Re tr/d}` is at least 1, so every
    rate is at least 1 in that normalisation. Hence `θ_J ≥ θ` on every chain, and `θ_J < 1` is a sufficient start
    computable from the slab alone.
* **Resources.** `ℤ₂`: 25 s, 0.8 GB peak. `Q8`: 343 s, 4.9 GB peak. `torus4.py` is a byte-for-byte copy of
  `scratch_start_lab/torus4.py`, SHA-256 `f359ec88…`, as of commit `b6c176934`.

## Sanity checks

* **Against brute force.** The transfer formulas match `torus4.brute` to `4.9·10⁻¹⁶`. The tori were six of 16 links,
  at two couplings each, plain and twisted.
* **Against an explicit matrix.** The `L = 2` Walsh–Hadamard formula matches an explicit transfer matrix to
  `4.6·10⁻¹⁴`, on three slices of 12 links.
* **The `Q8` normalisation.** `tr Tᴸ` and `tr T₁ᴸ` match brute force to `7·10⁻¹⁶`: `ℤ₂` on the slab, and `Q8` on
  `(1, 1, 2, 1)` with `8⁸` configurations.
* **The Lean inequalities hold on every number, with room.** In logarithms, both steps of `areaChain` are at most
  `−1.39`, and both `Z(bN) ≤ Z(N)^b` at most `−0.26`.

## Results

**Table A. `ℤ₂`, the door's chain `m = 2`, `c₀ = 1`.**

| β | Φ(x₀) | (1−e^{−8β})/2 | Φ(x₁) (cube) | θ | θ⁴ (the bound on Φ(x₁)) | θ_J |
|---|---|---|---|---|---|---|
| 0.1 | 0.2753 | 0.2753 | 4.0·10⁻⁴ | **0.437** | 0.036 | 0.493 |
| 0.25 | 0.4323 | 0.4323 | 0.0162 | 1.77 | 9.7 | 3.8 |
| 0.44 | 0.4852 | 0.4852 | 0.342 | 5.39 | 843 | 105 |
| 0.5 | 0.4908 | 0.4908 | 0.437 | 4.92 | 584 | 352 |
| 1 | 0.4998 | 0.4998 | 0.4993 | 2.65 | 49 | 2.9·10⁷ |
| 2–8 | 0.5 | 0.5 | 0.5 | 2.378 | 32 | ≥ 6.9·10¹⁷ |

**Table B. `Q8`, the slab `(1, 1, 2, 2)`.**

| β | 0.1 | 0.25 | 0.44 | 0.5 | 1 | 2 | 4 | 8 |
|---|---|---|---|---|---|---|---|---|
| Φ(x₀) | 0.0910 | 0.2011 | 0.3099 | 0.3389 | 0.4737 | 0.4574 | 0.4353 | 0.4348 |
| θ_J | **0.106** | **0.354** | 1.34 | 2.16 | 820 | 6.8·10¹¹ | 2.9·10³² | 1.4·10⁷⁴ |

**Table C. `ℤ₂` slabs `(1, 1, m, m)`: the slab-only start `θ_J` as the sheet grows** (`area_start.py slabs`,
`slabs.out`). This was run by the lab agent before it was stopped (00:23–00:34). It checks
`Z(x₀) = Z_Ising(m)² · Z_gauge2D(m)` in closed form to `5·10⁻¹⁴`, and the frozen `Φ` to every digit; at `m = 2` its
numbers match `z2_door.out` to the digits shown.

| m | θ_J at β = 0.1 | β where θ_J = 1 | β m² there |
|---|---|---|---|
| 2 | 0.493 | 0.153 | 0.61 |
| 3 | 1.30 | 0.085 | 0.77 |
| 4 | 3.56 | below 0.1 | — |

`check.out` is the same agent's validation log (brute force against its formulas on 16- and 24-link tori). It ended
when the agent was stopped; `z2_door.py` repeats those checks in full.

## What the numbers say

1. **At `c₀ = 1` an abelian start is frozen.** For `ℤ₂`, `Φ(x₀) = (1 − e^{−8β})/2` to every digit. The plaquettes
   of `(i, a)` are commutators of period-1 links, so they are identically 1. The twist therefore costs exactly
   `e^{−2β m²}` and cannot fluctuate. So the start holds only at strong coupling: `θ = 0.437 < 1` at `β = 0.1`, and
   `θ > 1` from `β = 0.25` on. For a nonabelian group the commutator fluctuates: `Q8` has `Φ(x₀) = 0.091` at
   `β = 0.1`, against `0.275` for `ℤ₂`.
2. **Where the start holds, the door works, but loosely.** At `β = 0.1`, `θ⁴ = 0.036` bounds the cube's deficit,
   while the true value is `4.0·10⁻⁴`. At large `β`, `θ → 8^{3/4}/2 = 2.378`: `Φ → ½`, and `Z(x₀)/Z(x₁)^{1/4}` tends
   to the ratio of the flat-class counts.
3. **`ℤ₂` deconfines, so the door's input is false for `ℤ₂` at weak coupling, as it must be.** The cube's own deficit
   tends to `½` from `β ≈ 0.5` (the 4D `ℤ₂` transition is near `0.44`). No start can give an area law that `ℤ₂`
   does not have. This is a check of the door, not a failure of it; the same is expected of every finite group at
   large `β`.
4. **At `c₀ = 1` the start shrinks as the sheet grows.** The slab-only start needs `β m² ≲ 0.6–0.8`, because the
   frozen deficit is `½(1 − e^{−2βm²})`. This is why the door needs `c₀` to grow with `m`.
5. **The Jensen start is a strong-coupling statement.** `θ_J < 1` holds up to `β = 0.1` for `ℤ₂` and `β = 0.25` for
   `Q8`. Beyond that, `e^{βN_p}Z/|G|^{links}` grows like the flat classes' weight, and `θ_J ≥ θ` becomes useless.

## What the numbers do not say

* **The door's real start.** The door needs `c₀` growing like `√(log m)`, so `c₀ ≥ 2` with `m > c₀`. The smallest such
  slab, `2 × 2 × 4 × 4`, has a smallest slice of 48 links (`2⁴⁸` states for `ℤ₂`), and its cube `4⁴` has slices of 192
  links. Neither is within exact reach. Nothing was computed there, and no Monte Carlo was run.
* **`θ` for `Q8`.** It needs the `Q8` cube `2⁴`, whose slice has `8²⁴ ≈ 4.7·10²¹` states. Only the slab-only
  `θ_J` is given.
* **`SU(2)`.** Nothing here concerns `SU(2)`. Finite groups deconfine at weak coupling, and `SU(2)` does not.
