# The packed holes against the lattice glueball spectrum (2026-11-23)

Tom, 2026-11-23:
- "the lattice is packing of kerr black hole the most irreducibel object";
- "they shirnk and show by dimenions not size";
- "they self assmeble";
- "so they must all be transfering enregy prefectly to form a gluball";
- "we know how many plaquettes are within e8";
- "yes", to testing the picture numerically against the lattice glueball spectrum.

Files: `lab.py` (the script), `lab.out` (its output), `data.json` (the lattice data, with sources).

## Part 1: E₈'s own plaquettes are counted by its theta series (exact)

The record does not set up E₈'s own links and plaquettes (`ProjectedAreas`, "What is not here"). From the 240 roots:
- **Inner products.** A root meets the 240 roots at inner products `2, 1, 0, −1, −2`, with multiplicities
  `1, 56, 126, 56, 1`.
- **Triangles.** At a vertex there are 6720: the root pairs with `r·s = 1`, closed by the root `r − s`. Their third
  sides `r + s` are exactly the 6720 vectors of norm 6, the `q³` coefficient of
  `θ = 1 + 240q + 2160q² + 6720q³ + …`, one triangle each.
- **Squares.** At a vertex there are 15120: the pairs with `r·s = 0`. Their diagonals `r + s` are the 2160 vectors of
  norm 4, the `q²` coefficient, each the diagonal of exactly 7 squares.
- **Per site.** 2240 triangles and 3780 squares, against 6 plaquettes per site on `ℤ⁴`.

So the series gives the plaquettes: 240 links (`q`), `7 · 2160` squares (`q²`), 6720 triangles (`q³`). It is
checked numerically here, not in Lean.

## Part 2: mass ratios (no rule beats chance)

**Data.**
- Athenodorou–Teper 2021 (arXiv:2106.00364): continuum `M/√σ`, Table 34 (SU(2), SU(3)) and Table 38 (SU(∞)), read
  from the PDF.
- Morningstar–Peardon 1999 (hep-lat/9901004): Table VII, `r₀ m_G`, through a fetch tool's extraction (not checked
  against the PDF).

**The rules,** fixed from the record before the comparison:

| rule | mass proportional to | source |
|---|---|---|
| R1 | `touch(D) = ½ log(D − 1)` on the rungs `D = 8, 16, 24, 32` | rh-lean `RungsTouch`; "the decay rate is the Wick distance" |
| R1′ | the same from `D = 4` | |
| R2 | `touch(D)²` | `LadderGap.tree_gap_scaling` |
| R3 | the E₈ shell radius `√n` | the theta series |
| R4 | the 600-cell's per-link energies `−log λ_j`, `λ_j = sin((2j+1)π/5)/((2j+1) sin(π/5))` | per link, not a bound state |

Two near-misses were seen while reading the tables, before the rules were fixed: SU(2) 2⁺⁺/0⁺⁺ = 1.4147 against √2,
and `log 15/log 7 = 1.392` against SU(3). So every rule is scored, and the score is set against 20000 random rules of
the same size.

**Result.**
- No rule beats chance: every `P(random ≥ score)` is at least 0.32.
- The spectra are dense. The 2σ windows of the observed ratios cover 37% (SU(2)), 59% (SU(3), A–T), 43% (SU(∞)) and
  88% (SU(3), M–P) of `[1.2, 3.0]`. An unassigned ratio landing on some state is expected.
- The ratios move with the group: 2⁺⁺/0⁺⁺ is 1.415 (SU(2)), 1.437 (SU(3)) and 1.497 (SU(∞)). A rule that does not
  depend on N can follow at most one of them. R3's √2 matches SU(2) to 0.0σ, but misses SU(3) (2.1σ) and SU(∞).
- R4, the 600-cell per link, predicts nothing in range: one link is not a glueball.

## What a test would need

1. **Quantum numbers.** A rule that assigns `J^PC`: which rung or shell is the 0⁺⁺, which the 2⁺⁺, which the
   0⁻⁺. For example from the irreps of the binary icosahedral group, or the cubic group's `A₁, E, T₂` that the lattice
   states are classified by.
2. **The group.** A dependence on N. The 600-cell belongs to SU(2), and SU(2) is where √2 lands; a rule for SU(3)
   would need its own object.
3. **Predictions before looking.** All SU(2) and SU(3) states in these tables have now been seen. A rule should
   predict several of them at once from one principle, with its significance computed as here.
