# The start inequality of `FamilyOwnStart`, measured where it can be (2026-11-18)

Tom: "Yes, measure it", after the path to `JointExistenceWithGap` was read off as one open statement,
`FamilyOwnStart` (`YMGap/BoxDoor.lean`): at the family's coupling, a start cube of side `n₀` (in their blocks) with

    D(n₀) = log Z(n₀) − log Z(2n₀)/16 ≤ c · e^{−Δ n₀ a},

`n₀ a` the cube's physical size, at all large lattices of the order.

## What can be computed exactly

* **Four dimensions: nothing.** The exact transfer method stops at a 2×2×2 slice; the doubled 4×4×4 slice is out of
  reach (`scratch_small_torus/RESULTS.md`, "Not done"). A Monte Carlo cannot see it either where it matters: `D` is an
  exponentially small difference of free energies, `D = ∫₀^β 6n₀⁴ (⟨P⟩_{n₀} − ⟨P⟩_{2n₀}) dβ′`, and the plaquette
  difference it needs is far below the statistical error of any affordable run once `D` is small.
* **Three dimensions, ℤ₂, side 2:** already in `scratch_small_torus/RESULTS.md`, second part. Its `Δ₃(2)` is `8D`
  in this normalisation (8 copies in three dimensions). Finding there: the defect is carried by the flux states round
  a period, and on the deconfined side it tends to `log` of the number of degenerate vacua.
* **Two dimensions, SU(2), every side, exactly** (this folder): the Wilson theory on an `n × n` torus is
  `Z(n) = c₀^{n²} Σ_j a_j^{n²}`, `a_j = I_{2j+1}(β)/I₁(β)` (Migdal), so `D(n) = log S(n²) − log S(4n²)/4` with
  `S(P) = Σ_ν (I_ν/I₁)^P`, the four copies of two dimensions in place of sixteen. A continuum family: `g² = 1`,
  spacing `a = L/n`, `β = 4n²/L²`, the physical side `L` fixed while `n` doubles.

Receipt: `own_start_2d.py` (mpmath, 80 digits), output `own_start_2d.log`, `own_start_2d.json`. Check: the one-plaquette
torus against a Monte Carlo integral over SU(2)², 2·10⁶ samples: `1.45261 ± 0.00047` against `1.45222` (β = 1) and
`2.55562 ± 0.00147` against `2.55474` (β = 2).

## What it shows (two dimensions)

| physical side `L` | `n = 2` | `n = 4` | `n = 8` | `n = 16` | `n = 32` | continuum |
|---|---|---|---|---|---|---|
| 1 | `0.756` | `0.764` | `0.766` | `0.767` | `0.767` | `0.767` |
| 2 | `0.183` | `0.206` | `0.214` | `0.215` | `0.216` | `0.216` |
| 3 | `2.43·10⁻²` | `2.66·10⁻²` | `3.18·10⁻²` | `3.33·10⁻²` | `3.36·10⁻²` | `3.38·10⁻²` |
| 4 | `3.33·10⁻³` | `1.24·10⁻³` | `2.05·10⁻³` | `2.36·10⁻³` | `2.45·10⁻³` | `2.48·10⁻³` |
| 6 | `1.48·10⁻⁴` | `3.58·10⁻⁷` | `5.26·10⁻⁷` | `1.08·10⁻⁶` | `1.29·10⁻⁶` | `1.37·10⁻⁶` |
| 8 | `1.51·10⁻⁵` | `1.23·10⁻¹⁰` | `2.34·10⁻¹²` | `1.77·10⁻¹¹` | `3.13·10⁻¹¹` | `3.78·10⁻¹¹` |

1. **The inequality has the right form, and holds along the family once the cube is physically large.** At fixed `L`
   the lattice defect converges to the continuum one as the spacing goes to zero, and the continuum defect falls as
   `e^{−(3/8)L²}` (`−log D / L² = 0.3750` from `L = 4` on): `3/8 = C₂(½)·g²/2`, the string tension of the
   fundamental flux. A Gaussian beats every `c·e^{−ΔL}`, so the two-dimensional analogue of `FamilyOwnStart` is true,
   with any `Δ`, for cubes of physical side a few units of `1/g`.
2. **It fails for physically small cubes.** At `L = 1` the defect is `0.77` at every spacing, and does not get small
   as the lattice is refined. The start cube must be large in physical units, not in lattice units.
3. **The decay is set by the flux, not by a glueball mass.** It is `e^{−σL²}`, the area law, as the ℤ₂ tori found in
   three dimensions (the flux states round a period dominate). In two dimensions there are no glueballs at all.
4. **At coarse spacing the lattice is far from the continuum.** At `L = 8` the defect runs from `1.5·10⁻⁵` (`n = 2`,
   β = 0.25, strong coupling) to `2.3·10⁻¹²` (`n = 8`) before settling at `3.8·10⁻¹¹`: "at all large lattices" in the
   statement is needed, and the bound is not uniform in the spacing for small `n`.

## What it means, and what it does not

The statement `FamilyOwnStart` is not mis-stated: in the one dimension where it can be followed exactly along a
continuum family, it holds, with the start cube physically large, and the rate comes from the string tension. That
is the check that could be made. Two-dimensional Yang–Mills has no propagating gluons and its gap is exact, so this
says nothing about the four-dimensional inequality itself, which is the open mathematics. No four-dimensional number
is measured here, and none can be by these methods at the sizes where the inequality bites.
