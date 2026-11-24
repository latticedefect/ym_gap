# A Z₂ gauge field on all of E₈'s plaquettes, untwisted and twisted (2026-11-23)

Tom, 2026-11-23: "are we doing all the plaquettes in e8 or just one blackhole? .. are we twisting?"; "Yes, run it".

Files: `gauge.py` (the lattice, the plaquettes, the twist, the heat bath), `scan.py`, `twist.py`; `scan_*.out`,
`twist_*.out`. Numerical.

## The setup

* **The lattice.** E₈ on the torus `E₈/3E₈`: 6561 sites, 120 link directions (the positive roots), 787,320 links.
* **The plaquettes.** All its triangles, `{x, x + a, x + a + b}` with `a, b` positive and `a·b = −1`: 14,696,640 of
  them, 2240 per site, 56 on every link. These are the 2-faces of E₈'s Delaunay cells, the record's 6720 triangles at a
  vertex (`LatticePlaquettes.e8_triangles`).
* **The action.** `S = −β Σ_p σσσ`, with `σ = ±1`.
* **The twist.** A Z₂ flux through two cycles of the torus. It is the cup product `ω = u ∪ v` of the winding cocycles
  of two coordinates, on the triangles ordered by the positive roots. That ordering is a branching structure, so the
  cup product is a closed cocycle. 714,420 triangles carry `ω = 1`.
* **Measured.** `F_tw = −log Z_tw/Z = ∫₀¹ ⟨Σ_{ω=1} 2β σσσ⟩_λ dλ`, integrated in λ up and back down.
* **The update.** Two links of the same direction never share a triangle, so a direction updates at once, exactly, by
  heat bath.
* **The check.** The same code on `D₄/6D₄` (the roots of `D₄` are the diagonals of their plaquettes): 32 triangles per
  site, 8 per link.

## Results

**The transition is very strongly first order, at β ≈ 0.04–0.08.**
* The hot start stays disordered, `⟨U⟩ ≈ β` (strong coupling), up to `β = 0.06`.
* The cold start is ordered from `β = 0.04` (`⟨U⟩ = 0.91`).
* The two branches split from 0.035 to 0.08.

`D₄` (8 per link): near 0.25. Their hypercubic `ℤ⁴` (6 per link): 0.44 (literature). The packing orders the field at
about a tenth of their coupling.

**The twist:**

| β | branch | F_tw (up / down) | |
|---|---|---|---|
| 0.03 | disordered | −4.4 / −3.6 | ≈ 0: free, confined |
| 0.05 | disordered | −1.9 / −2.7 | ≈ 0: free, confined |
| 0.06 | ordered | 48,410 / 48,407 | about 66 per site of the 729-site cross-section: rigid |
| 0.10 | ordered | 85,571 / 84,368 | about 117 per site of the cross-section |

`D₄` at 0.15 (disordered): `F ≈ 0.4`; at 0.4 (ordered): `F ≈ 170`.

In the ordered phase, at `λ = 1`, the field gives back only part of the cost: `−20.8·10³` of the `−85·10³` the
marked triangles would carry. It moves the flux toward a sheet. The integration's two directions agree to 0.01% at
0.06 and 1.4% at 0.10.

## What it says, and what it does not

* **With all the plaquettes packed in, the field is either free to twist or does not twist at all.** On the
  disordered side the flux spreads at no cost: the 't Hooft criterion for confinement. On the ordered side it costs
  `~10⁵`, growing with β.
* **The packing pushes the boundary to a tenth of their coupling.** Fifty-six triangles on every link make the field
  rigid almost at once. That is the irreducibility in the lattice's own terms: once ordered, the packed E₈ resists the
  twist.
* **Z₂ is not their gauge group.** A Z₂ field always deconfines at weak coupling. SU(N) in four dimensions stays
  confined at every coupling, and the non-abelian binding (the within-class step of `ClassDefect`) has no Z₂ analogue,
  since Z₂'s classes are points.
* **The torus is small.** It has period 3, so no masses can be read from correlations along it. A non-abelian field
  (SU(2) on the same triangles) is the next run, at about one second a sweep.

# SU(2) on the same plaquettes (2026-11-23)

Tom, 2026-11-23: "Yes, run SU(2)". Files: `su2.py` (unit quaternions on the links, Kennedy–Pendleton heat bath for a
whole direction at once, the plaquette `½ tr U₁U₂U₃⁻¹`), `su2_scan_D4.out`, `su2_scan_E8.out`, `su2_twist_E8.out`.
`gauge.py` gained `updcol`, the position of each link in its triangles. Numerical.

## The scan against the free letter

The free letter is the one-link value `u(β) = I₂(β)/I₁(β)`, what `⟨½ tr U⟩` would be if each triangle were one free link.

`D₄/6D₄` (8 per link, 40 + 20 sweeps): hot and cold agree at every β. The ratio to the letter rises to 1.65 at
`β = 2` and falls back toward 1: an ordinary crossover, as on their `ℤ⁴` (about `β ≈ 2.2`).

`E₈/3E₈` (56 per link, 15 + 15 sweeps, 47 minutes):

| β | cold | hot | free letter | cold / letter | hot / letter |
|---|---|---|---|---|---|
| 0.1 | 0.0254 | 0.0254 | 0.0250 | 1.02 | 1.02 |
| 0.2 | 0.513 | 0.054 | 0.050 | 10.3 | 1.08 |
| 0.3 | 0.706 | 0.493 | 0.075 | 9.5 | 6.6 |
| 0.4 | 0.787 | 0.710 | 0.099 | 7.9 | 7.1 |
| 0.6 | 0.862 | 0.788 | 0.148 | 5.8 | 5.3 |
| 1.0 | 0.918 | 0.849 | 0.240 | 3.8 | 3.5 |

* At `β = 0.1` both starts sit on the free letter: strong coupling, each triangle about one free link.
* Between 0.1 and 0.3 the field orders. The cold start is ordered from 0.2, while the hot start stays on the letter at
  0.2 and jumps at 0.3. That is a first-order transition with wide hysteresis, as for Z₂.
* Above 0.3 the hot branch stays 0.06–0.08 below the cold one through `β = 1`. With 15 + 15 sweeps that is most likely
  frozen-in defects, not a second phase. It was not run longer.

**The count of plaquettes per link explains the shift.** `β_c` times the triangles per link is about the same on
every lattice: 0.2 × 56 ≈ 11 on E₈, 2 × 8 = 16 on D₄, 2.2 × 6 ≈ 13 on `ℤ⁴` (SU(2)). For Z₂ it is 0.06 × 56 ≈ 3.4,
0.25 × 8 = 2, 0.44 × 6 ≈ 2.6. So E₈ orders early because each link sits in 56 triangles. A hypercubic lattice has
`2(d − 1)` plaquettes per link, so 56 is the count of `d = 29`. Lattice gauge theories with that many plaquettes per
link have strongly first-order bulk transitions (the large-`d` limit, Drouffe–Zuber).

**What this is and is not.** `E₈/3E₈` is an eight-dimensional torus. SU(2) above four dimensions has a bulk first-order
transition into a Coulomb (deconfined) phase at weak coupling (Creutz 1979, five dimensions). So these runs are an
eight-dimensional lattice gauge theory on E₈'s triangles. They test nothing about four-dimensional confinement or the
gap of their theory, and the transition is the one standard theory expects at this coordination.

## The SU(2) centre twist on E₈ (`su2_twist_E8.out`, 1 h 53 min)

The centre twist on the same 714,420 triangles: their weight is multiplied by `w = 1 − 2λ` (`−1` at `λ = 1`, the element
`−1` of the centre). `F_tw = ∫₀¹ ⟨Σ_tw 2β · ½ tr U⟩_λ dλ` on 9 values of `λ`, 10 + 5 sweeps each, up and then down.

| β | start | F up | F down | reading |
|---|---|---|---|---|
| 0.1 | hot (disordered) | +10.7 | −16.6 | `F ≈ −3 ± 14`: zero, the twist is free (confined) |
| 0.4 | cold (ordered) | +104,972 | −99,445 | the two paths disagree in sign: not measured |
| 1.0 | cold (ordered) | +308,268 | −263,377 | the same: not measured |

* **Disordered side.** As for Z₂, the flux spreads at no cost: the 't Hooft criterion for confinement holds at strong
  coupling.
* **Ordered side.** The integration is not reversible. Going up from the untwisted field, the marked triangles stay near
  `U = 1` and the work grows to `+10⁵`. Coming down from `λ = 1`, the field has taken the flux in and stays so, and the work is
  `−10⁵`. The equilibrium `F` lies between the two and is not determined: each path is a different branch, and 15 sweeps
  per point are too few for the sheet to move. For Z₂ the two paths agreed to 0.01% at `β = 0.06`. A continuous group lets
  the field rotate into the twist and get stuck there. Measuring it would need far longer runs, or a method that changes
  the twist in steps (a "snake" of sheets).
* **What it says.** At `β = 0.1` the SU(2) field on E₈ is confined, as at strong coupling on any lattice. On the ordered
  side there is no measurement. The scan's reading stands: eight dimensions, a bulk transition, and nothing about 4D
  confinement.
