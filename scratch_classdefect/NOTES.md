# The within-class defect on their kernel: SU(2) (2026-11-23)

Tom, 2026-11-23: "Yes, onto their kernel". This follows `scratch_fold`: compressing E₈'s nodes by the half-step
leaves the slow mode inside the classes, as up the tower (`IcosianTower.rate_eq_floor`).

`lab.py`, `lab.out`. Numerical. The data are from the literature, the extrapolation is two-loop asymptotic freedom
(physics, not Lean).

## The test

The class route needs a class model of their reference-level theory (`ClassClock.ClassTimeModel`). Its field `time`
asks that their truncated two-point function at time distance `t`, in level-0 lattice steps, be
`⟨EΦ, Sᵗ E₀Ψ⟩`. Here `S` is the half-step with a holonomy, and its rate is `max(κ, a²)`. Up the tower `κ → 0`, so the
within-class step `a` is all that is left.

The time field then forces `a` to decay at their physical rate per lattice step, `a·m(0⁺⁺)`. The free within-class
step at their own coupling is the spin-½ letter of their link weight, `ℓ(β) = I₂(β)/I₁(β)`: the step's eigenvalues are
the letters (`scratch_holonomy`), and the best one-link rate is the top letter (`HolonomyLetter.letterBound_iff`). The
defect is the ratio of the two rates. `β_eff` is the coupling at which the letter's rate equals `a·m`.

**Data.** SU(2), Wilson action, `β = 4/g²`:
* `a√σ = 0.1871(10)` at `β = 2.50` and `0.0911(4)` at `2.74` (Teper's review, hep-th/9812187; Bali et al.,
  hep-lat/9308003);
* `m(0⁺⁺)/√σ = 3.781(23)` in the continuum (Athenodorou–Teper 2021, Table 34).

Two-loop scaling from 2.74 down to 2.50 is off by 0.89×.

## Results

| β | `a·m(0⁺⁺)` | free step `−log ℓ(β)` | defect (step / glueball) | `β_eff` |
|---|---|---|---|---|
| 2.50 | 0.707 | 0.679 | 0.96 | 2.40 |
| 2.74 | 0.344 | 0.620 | 1.80 | 4.80 |
| 10 (two-loop) | `e^{−20.1}` | 0.158 | `e^{18.2}` | `e^{20.5}` |
| 6.5·10⁵, their reference coupling (two-loop) | `e^{−1.75·10⁶}` | `2.3·10⁻⁶` | `e^{1.75·10⁶}` | `e^{1.75·10⁶}` |

**At β = 2.5 the free within-class step matches the glueball to 4%.** That is the crossover, and the match is not
strong coupling's: there the lightest glueball is a tube of four plaquettes, `a·m ≈ −4 log ℓ`, 3.8 times the measured
value at 2.5 and 7.2 times at 2.74.

**Above it the defect grows like `e^{β/(8 b₀)} = e^{2.69 β}`**, the exponent of asymptotic freedom. At their reference
coupling a class model must put its holonomy at `β_eff ≈ e^{1.75·10⁶}`. The one-link step at their own coupling decays
correlations `e^{1.75·10⁶}` times too fast.

## What it says

The within-class defect on their kernel is dimensional transmutation. The holonomy within a class, with the plaquettes
on, moves as slowly as the glueball. One free link at any coupling polynomial in theirs moves far faster.

So a class model (`ClassTimeInputTower`) can exist only with its within-class step at an exponentially larger
effective coupling. That is the binding of the plaquettes, not a property of one link. The tower's Ramanujan bound and
the letter bound are true and do not touch it. This is the open content of the class route, located: the step from
the classes to their fields (Γ12) is a step from the free letter to the bound state.
