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
