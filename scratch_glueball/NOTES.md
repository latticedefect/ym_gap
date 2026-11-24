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

## The third A₁⁺⁺ state against the E₈ ladder (2026-11-23)

Tom, 2026-11-23: "what happens if it is bounded by the phi closure the quasi crystal of the e8 node with the eslcer sloan
projecition why its confied and resonances via holmony"; "holographic resonance". Data: `data.json`, `SU2_AT_A1pp_tower`
(Athenodorou–Teper 2021, Table 23, read from the PDF text).

**Before.** SU(2) `0⁺⁺*/0⁺⁺ = 6.126/3.781 = 1.620(14)` is near `φ = 1.618`. That was noticed after the tables were read, so it
is post hoc. Zamolodchikov's E₈ masses run `1, φ, 2cos(π/30) = 1.989, 2.405, …`. In the session the third was named as the
next test, `3.781 × 1.989 = 7.52√σ`, before Table 23 was read. It was not written into the record before now.

**Table 23.** SU(2)'s continuum A₁⁺⁺ states are 3.781(23), 6.126(38) and **7.54(10)**.
* **E₈.** The third ratio is 1.994(29), 0.2σ from 1.989.
* **The hard-wall holographic model.** It puts 0⁺⁺ masses at the zeros of `J₂` (5.136, 8.417, 11.620), with ratios 1.639
  and 2.262. Its second ratio is 1.3σ off; its third, `8.55√σ`, is 10σ off.

**The caveat, from the source.** The authors' Table 33 assigns the third A₁⁺⁺ state, with E⁺⁺ ex2, T₁⁺⁺ and T₂⁺⁺ states,
to the 4⁺⁺ ground state. Their text: it is "most likely part of the nonet" of the 4⁺⁺, "if not then it would probably be the
third scalar glueball". Their Table 34 lists no third 0⁺⁺ for SU(2).
* SU(2)'s candidate partners are E⁺⁺ ex2 7.722(82), T₂⁺⁺ ex2 8.23(10), and T₁⁺⁺ 8.14(10) / 8.46(12).
* So the match holds only on the source's less likely reading, the third scalar.

**Against chance and the other groups.**
* **Chance.** One pre-named target, hit within 1σ, in a plausible range of ratios of about `[1.7, 2.6]`, is about 1 in 15.
* **SU(3).** `0⁺⁺*/0⁺⁺ = 1.720(16)` is 6σ from φ. So the φ ratio is SU(2)'s, not every SU(N)'s.

**Predictions, if E₈ governs SU(2)'s scalar channel.** A fourth 0⁺⁺ at `2.405 × 3.781 = 9.09√σ`, and no scalar between 7.54
and 9.09. A lattice separation of the 4⁺⁺ from the third scalar would also settle the state at 7.54.

**Reading, not shown.** SU(2)'s centre is Z₂. Its deconfinement is in the Ising class (Svetitsky–Yaffe). Zamolodchikov's E₈
is the 2D Ising model in a magnetic field. The chain from the 4D theory, through its projection to 2D (`scratch_projection`)
and the centre vortices' piercings of the plane as Ising spins, to E₈ in a field, is a conjecture. Nothing in the record
derives it.

## The scalar ratio across N (2026-11-23)

Tom, 2026-11-23: "so the other reason could be the 2d blackholes spinning in e8 are making 3d spacetime"; "and higher due
to werid blackhole shit". Athenodorou–Teper 2021, Tables 23, 24 and 38 (`data.json`; SU(3)'s A₁⁺⁺ tower read from Table 24).

| group | `0⁺⁺*/0⁺⁺` | third A₁⁺⁺ / ground |
|---|---|---|
| SU(2) | 1.620(14) | 1.994(29) (7.54) |
| SU(3) | 1.720(16) | 2.167(35) (7.38), then 2.207(21) (7.515) |
| SU(∞) | 1.903(18) | — |

* **The ratio rises with N,** toward the large-N theory, where holography is expected to apply.
* **The thesis's Chebyshev dictionary** (Ch9 §9.1.2c) pairs the weak force with `2cos(π/5) = φ` and the strong with
  `2cos(π/6) = √3`. SU(2) is 0.1σ from `φ`, SU(3) 0.8σ from `√3`. This was noticed after reading, so it is post hoc. Near 2
  the values `2cos(π/n)` are about 0.02 apart, which is the size of the errors, so SU(∞)'s 1.90 (`2cos(π/10) = 1.902`)
  cannot test anything.
* **A test that failed.** If SU(3)'s tower were the A-type ladder with Coxeter number 6 (masses `sin(aπ/6)/sin(π/6)`:
  1, √3, 2), its third state would sit at `2 × 3.405 = 6.81√σ`. The table has no A₁⁺⁺ state between 5.855 and 7.38, and
  the third is at ratio 2.167. That ladder is ruled out. SU(2)'s E₈ ladder survives on its third state only on the
  source's less likely reading (above).
* **The holographic reading, not computed here.** In the holographic models of confinement the extra dimension is the
  scale. Confinement is that dimension capping off at the tip of a cigar, a Euclidean 2D black hole, and the glueballs
  are its normal modes. The running 2D coupling of `scratch_projection` is the radial profile in that reading. Those
  models are large-N supergravity computations; none of their ratios is computed or compared here.
