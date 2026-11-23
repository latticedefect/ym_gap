# Where the time holonomy sits: SU(2) across the crossover (2026-11-22)

Tom, 2026-11-22: "8d mery's perry black hole 3.5 spin axis the .5 is the imaginary time", "chiral too", "sure". A
laboratory, not a proof. The question: on the confined side, is the holonomy round the imaginary-time circle at a
half-turn, and is the jump of the time defect (`scratch_crossover/RESULTS.md`) the holonomy leaving it?

## Method

* `halfturn_lab.py`: the action and update of `scratch_crossover/su2_lab.py`, imported from there. Their `β`, axis 3
  is time. 500 sweeps to thermalize from a Haar start, 6000 measured, errors from 20 bins.
* At each spatial site the Polyakov loop `P(x) = Π_t U_3(x, t)` is a point of `S³`, with `cos θ = tr P(x)/2`. For each
  configuration it records the spatial mean `P̄`, its sign, and the folded angle `θ' = arccos(sign(P̄) cos θ)`. The
  folded angle is the local angle measured from the side the whole torus leans to.
* Haar reference (each `P(x)` independent and Haar):
  * the density is `(2/π) sin²θ`, with peak `π/2`;
  * `⟨cos²θ⟩ = 1/4`;
  * `√V ⟨|P̄|⟩ ≈ 0.40`;
  * the folded density at `π/2` is `2/π = 0.64`.
* Jobs: `jobs.txt`, tori `4³×2`, `8³×2`, `4³×4` and `8³×4` at 14 couplings from `0.5` to `3.0`. Receipts are in
  `runs/`, and the tables of `analyze.py` in `RESULTS.txt`.

## Summary (the larger spatial volume, `V = 512`)

| | `8³ × 2` | `8³ × 4` |
|---|---|---|
| confined (`β ≤ 1.8` / `≤ 2.2`): `⟨cos²θ⟩` | `0.250`–`0.257` | `0.250`–`0.251` |
| confined: folded density at `π/2` (Haar `0.64`) | `0.63`–`0.64` | `0.63`–`0.64` |
| the jump of `√V ⟨|P̄|⟩` | `1.86 → 6.22` between `β = 1.8` and `1.9` | `1.17 → 3.30` between `2.2` and `2.3` |
| literature `β_c` | `1.880` | `2.299` |
| the jump of the time defect (`scratch_crossover`) | `P₄(2)`: `0.93 → 2.42` between `1.8` and `1.9` | `P(4)`: `1.07 → 2.06` between `2.2` and `2.3` |
| at `β = 3`: `⟨cos²θ⟩`, peak of the folded density | `0.578`, `0.19π` | `0.349`, `0.31π` |

## Reading (not proved)

* **Confined, the time holonomy is Haar, centred on the half-turn.** Up to the crossover:
  * `⟨cos²θ⟩` is `1/4` to three digits;
  * the folded density at `π/2` is Haar's `2/π`;
  * the mean trace is `0`.

  The holonomy is not pinned at `π/2`. It is spread as `sin²θ`, the round measure of `S³`, whose mode and mean sit
  at the half-turn `θ = π/2`, eigenvalues `±i`. This is the record's "thermal holonomy near Haar"
  (`HolonomyLevels`) seen directly.
* **The jump of the time defect is the holonomy leaving the half-turn.** On both periods the folded peak leaves `π/2`
  at the same coupling where the time defect jumped, and at the literature's deconfinement point. It moves toward `0`
  (toward the centre element `1`; the other sign leans to `−1`). At `β = 3` on `N_t = 2` the density at `π/2` is down
  to `0.07`.
* **The spatial Polyakov loops decorrelate on the confined side.** There `√V ⟨|P̄|⟩` stays near the
  independent-sites value `0.40`, rising only as the crossover nears (`0.69` at `β = 2.1` on `8³×4`).
* **What it does not show.** That the half-turn survives as `a → 0` on tori larger than `1/T_c`, the open crossover
  (`ThermalWiring`, `PeriodRateConnected`). And nothing about chirality: these runs see only the time holonomy.
