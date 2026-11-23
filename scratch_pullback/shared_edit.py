"""Apply this session's lines to a copy of a shared file (HEAD's in the worktree, or the working copy)."""
import sys

kind, path = sys.argv[1], sys.argv[2]
s = open(path).read()


def once(old, new):
    global s
    assert s.count(old) == 1, (kind, old[:60])
    s = s.replace(old, new)


if kind == "YMGap.lean":
    assert "import YMGap.TowerPullback" not in s
    once("import YMGap.LossContraction\n", "import YMGap.LossContraction\nimport YMGap.TowerPullback\n")
elif kind == "graph.py":
    assert "TowerPullback" not in s
    once("LossContraction OpeningWord", "LossContraction TowerPullback OpeningWord")
elif kind == "PLAN.md":
    assert "TowerPullback" not in s
    old = "| R1 | `WordLossContraction` (the `sorry`) | its forms are proved equivalent (`MixedWordDecay`, `WordCompressionRate`, `WordLossRate`) | the terminal |"
    once(old, old[: -len(" | the terminal |")] + (
        "; the tower's pullback gives it (2026-11-23, `TowerPullback.wordLossContraction_of_towerPullback`): Ramanujan "
        "pages pulled back into their chamber in the Born-rule norm form (isometric on matter, one step `e^{−hH}` "
        "dominated by the lazy half-step, images dense off the ground space), not an intertwining because of "
        "compression; with the step `h` free it is the gap (`PagePullback.ofContract`), and tied to their lattice step "
        "it is false at weak coupling (`scratch_pullback/rates.out`) | the terminal |"))
    once("No such map exists in either repository",
         "No such map exists in either repository (2026-11-23: stated, open, in the norm form, "
         "`TowerPullback.TowerPullbackAt`: with the step free it is the gap)")
elif kind == "README.md":
    assert "YMGap/TowerPullback.lean" not in s
    lines = s.split("\n")
    lc = [i for i, l in enumerate(lines) if l.startswith("| `YMGap/LossContraction.lean` |")]
    assert len(lc) == 1
    lines.insert(lc[0] + 1, (
        "| `YMGap/TowerPullback.lean` | on `LossContraction.lean` and `LatticeClasses.lean`: **the tower's pullback "
        "as the contraction of words**. Theorem (`step_sq_le`, `lazy_sq_le`, `lazy_sq_ge`, `PagePullback.E_le`, "
        "`PagePullback.ofContract`, `TowerPullbackAt.offGround_contract`, `wordLossContraction_of_towerPullback`); "
        "Conjecture (`PagePullback`, `TowerPullbackAt`, `FamilyTowerPullback`). |"))
    s = "\n".join(lines)
    sec = """## The tower's pullback as the contraction of words (2026-11-23)

Tom, 2026-11-23: "we have the light cones and the pull back which is wordcontraction"; "Yes, state it"; "that's the
gap", "its not pure intertwin because of compression", "yes use the norm-matching born rule". Module
`TowerPullback`; axioms receipt `scratch_pullback/axioms.out` (standard axioms); rates `scratch_pullback/rates.out`.

**The statement** (open). A pullback of a tower page into their chamber at the time step `h` is a real-linear map `J`
from the page's fields to the chamber. On matter (mass-weighted sum zero) it is
* isometric;
* off the ground space;
* dominated by the tower: `‖e^{−hH} J u‖² ≤ Σ m (L u)²`, with `L = (1 + P)/2` the lazy averaged half-step.

This is the Born rule `C(2t) = ‖e^{−tH}z‖²` matched against the tower, as a bound. The tower's version has a sequence
of Ramanujan pages (`κ ≤ κ₀ < 1`) whose images are dense off the ground space (`TowerPullbackAt`, `FamilyTowerPullback`).

**Not an intertwining, because of compression.** Exact intertwining on finite pages with dense images would give
their Hamiltonian pure point spectrum off the vacuum.

**The lazy step, not `P`.** Their step is positive and injective. `P` has negative and possibly zero eigenvalues on
matter, so the Born rule against `P` fails at any zero Hecke eigenvalue.

**Proved.**
* The half-steps keep matter.
* Ramanujan gives `Σ m (P u)² ≤ κ Σ m u²`. Cauchy–Schwarz for the masses gives
  `((1 − √κ)/2)² ≤ ‖L u‖²/‖u‖² ≤ ((1 + √κ)/2)²`.
* The pullback contracts their semigroup off the ground space by `(1 + √κ₀)/2`, by density and continuity
  (`TowerPullbackAt.offGround_contract`).
* So the loss of every word contracts by `((1 + √κ₀)/2)²` at the step `2h`, and **`FamilyTowerPullback →
  WordLossContraction`** (`wordLossContraction_of_towerPullback`), hence the terminal.

**What it is: the gap.**
* Conversely, on a page, a contraction of their step by `(1 − √κ)/2` off the ground space makes every isometry a
  pullback (`PagePullback.ofContract`). A gap `m` gives that at `h ≥ −log((1 − √κ)/2)/m`: at `q = 2`,
  `h·m ≥ 3.56`.
* With the step free, the pullback asks the gap and no more. What is left is to choose isometries of pages of unbounded
  dimension with dense images, which is not done in Lean here.
* Tied to their lattice step `h = a`, it asks `a·m ≥ −log((1 + √κ₀)/2)`, at least `0.029` at `q = 2`. That is a gap
  of order one in lattice units, where asymptotic freedom puts it near `e^{−bar/slope}`: false at weak coupling.
* The tower gives a rate per step and no scale. As in R8ʰ, a count needs a second scale.

"""
    once("## Build\n", sec + "## Build\n")
open(path, "w").write(s)
print("ok", kind, path)
