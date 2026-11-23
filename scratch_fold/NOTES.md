# The fold and the half-step on E₈'s nodes, projected down level by level (2026-11-23)

Tom, 2026-11-23: "if you apply the fold wick rotation at the half step down compressing the e8 nodes can you see if
it opens up a gap or what the defect is"; "remember we project down through this stuff fractually".

`lab.py`, `lab.out`. Numerical; the fold and its eigenvalues are `H4Fold.fold`, `fold_eigen`; the half-step is
`HalfStepClock.halfStep_eq` on each pair of coordinates.

## Results

**1. The walk on the 240 nodes** (edges at inner product 1, 56 neighbours).
* Spectrum: `56¹, 28⁸, 8³⁵, −2¹¹², −4⁸⁴`.
* Normalised second eigenvalue `½`.

**2. The golden fold, iterated: it has a gap, ϕ per fold.**
* **The rate.** The fold is `2` on the vectors `(u, u)` and `2ϕ` on the twin `(w, −w)`. Iterated, the part off the
  `(u, u)` block shrinks by exactly `ϕ² = 0.381966` in square length per fold, every step.
* **Where the nodes go.**
  * 24 nodes lie in the twin and are annihilated.
  * 24 lie in the block and survive whole.
  * 192 keep half their square length.
* **Moxness's projection** (rows 1–4) puts the 240 on two 600-cells with radii in the ratio `φ`, 12 nearest
  neighbours each. Of E₈'s 6720 edges:
  * 720 are 600-cell edges;
  * 2880 join the two cells;
  * the rest become longer chords.

**3. The half-step opens no gap by itself, and the classes it compresses to hide the slow mode.**
* **No gap.** The half-step `1 + i` is a similarity, `√2` in every direction.
* **The classes.** Modulo its image the 240 nodes fall into 15 classes of 16, an equitable partition. The walk on the
  classes is the complete graph on 15, with spectrum `56` and `−4` (14 times): normalised `−1/14`. The classes mix at
  once.
* **The slow mode.** The slow eigenvalues `28, 8, −2` are not seen on the classes: they live inside them. The defect
  is within a class, the same split as the tower (`IcosianTower.rate_eq_floor`: the walk on the classes stops
  limiting, and what is left is the holonomy within a class; `HolonomyLetter`).

**4. The theta series as a partition function** (`Z(t) = Θ_{E₈}(it)`, the Wick fold `t ↦ 1/t` with
`Z(1/t) = t⁴ Z(t)`).
* **The gap.** Energy `2π`, the shell of norm 2.
* **The doubling defect** `D(t) = 2 log Z(t) − log Z(2t)`.
  * At the Wick fold's fixed point `t = 1`: `0.750`.
  * At the half-step's fixed point `t = 1/√2`: `2.805`.
* **At each level's own period** the defect is the same number: it does not fold away.
* **Down the half-steps at a fixed physical scale** it grows by `4 log 2` per level. `4` is the weight, half the rank:
  it is set by the dimension, not the size.

## What it says

Compression opens a gap on what it compresses to: `ϕ` per fold, `−1/14` on the classes. The defect does not go
away. The fold discards the twin (the Galois conjugate). The half-step moves the slow mode (`½`) inside the classes.
At each level's own scale the theta defect is unchanged.

This is the lattice with no field on it. The gap of the compressed walk is not the gap of their transfer operator.
What the lab shows is where the slow part goes under compression: into a class, as the record found for the tower.
