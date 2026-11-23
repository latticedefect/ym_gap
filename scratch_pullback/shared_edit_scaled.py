"""Apply this session's lines for ScaledPullback to a copy of a shared file (HEAD's in the worktree, or the working copy)."""
import sys

kind, path = sys.argv[1], sys.argv[2]
s = open(path).read()


def once(old, new):
    global s
    assert s.count(old) == 1, (kind, old[:60])
    s = s.replace(old, new)


if kind == "YMGap.lean":
    assert "import YMGap.ScaledPullback" not in s
    once("import YMGap.TowerPullback\n", "import YMGap.TowerPullback\nimport YMGap.ScaledPullback\n")
elif kind == "graph.py":
    assert "ScaledPullback" not in s
    once("LossContraction TowerPullback OpeningWord", "LossContraction TowerPullback ScaledPullback OpeningWord")
elif kind == "PLAN.md":
    assert "ScaledPullback" not in s
    old = "it is false at weak coupling (`scratch_pullback/rates.out`) | the terminal |"
    once(old, old[: -len(" | the terminal |")] + (
        "; scaled (`ScaledPullback`; Tom: \"if you go backwards the half steps gets smaller wick rotation\"): going "
        "backwards the step and the half-step's weight halve together, the same physical rate `ε₀(1 − √κ₀)/h₀` from "
        "every level (`ScaledPullbackAt.offGround_exp`), consistent at weak coupling, and a gap gives it at every level "
        "(`PagePullbackW.ofGap`); the scale is placed by their running (`ProofPath.planck_gap_eq`, `e^{−bar/slope}` in "
        "their units; the Kerr hole near extremality gives its shape) and its value is not what is missing" + " | the terminal |"))
elif kind == "README.md":
    assert "YMGap/ScaledPullback.lean" not in s
    lines = s.split("\n")
    tp = [i for i, l in enumerate(lines) if l.startswith("| `YMGap/TowerPullback.lean` |")]
    assert len(tp) == 1
    lines.insert(tp[0] + 1, (
        "| `YMGap/ScaledPullback.lean` | on `TowerPullback.lean`: **the scaled pullback: backwards, the half-step gets "
        "smaller**. Theorem (`lazyW_sq_le`, `lazyW_sq_ge`, `TowerPullbackW.offGround_contract`, `iterate_le`, "
        "`ScaledPullbackAt.offGround_exp`, `floor_of_gap`, `PagePullbackW.ofGap`, `wordLossContraction_of_scaledPullback`); "
        "Conjecture (`PagePullbackW`, `TowerPullbackW`, `ScaledPullbackAt`, `FamilyScaledPullback`). |"))
    s = "\n".join(lines)
    sec = """## The scaled pullback: backwards, the half-step gets smaller (2026-11-23)

Tom, 2026-11-23: "if you take a half step and your are double.. if you go backwards the half steps gets smaller wick
rotation"; "Yes, state it"; "with the kerr black hole plank scale and exttreaml at C and we have the angle can't you
work it out". Module `ScaledPullback`; axioms receipt `scratch_pullback/axioms.out` (standard axioms).

**Why.** `TowerPullback` fixes a rate per step, `(1 + √κ₀)/2`. Tied to their lattice step it is false at weak
coupling.

**The statement** (open). At every level `k`, a pullback of the tower at the step `h₀/2^k`, dominated by the
half-step of weight `ε₀/2^k`, `L_ε = (1 − ε) + εP`. Going backwards the time step and the half-step's weight halve
together. The page, its norm `q` and the bound of Ramanujan are kept; only the weight shrinks. It is the discrete
form of the walk in imaginary time `e^{−t(1 − P)}`.

**Proved.**
* `(1 − ε(1 + √κ))² ≤ ‖L_ε u‖²/‖u‖² ≤ (1 − ε(1 − √κ))²` on matter.
* From any one level, `‖e^{−h₀H} v‖ ≤ e^{−ε₀(1 − √κ₀)} ‖v‖` off the ground space: the `2^k` steps give
  `(1 − ε₀δ/2^k)^{2^k} ≤ e^{−ε₀δ}`. So the physical rate is the same from every level, and **`FamilyScaledPullback →
  WordLossContraction`**.
* Conversely, a gap `m` makes every isometry off the ground space a pullback of every page at every level once
  `ε₀(1 + √κ) ≤ m h₀/(1 + m h₀)` (`floor_of_gap`, `PagePullbackW.ofGap`).

So it is the gap in a form that holds at every scale, with no contradiction at weak coupling.

**The scale.** `c = ε₀/h₀` is placed by their running coupling. `ProofPath.planck_gap_eq`: a gap `φ^{−n}` per Planck
length is `e^{−bar/slope}` per unit of their length, for every `n`. Near extremality the Kerr hole gives its shape:
`κ₊ = tanh(touch)/p` falls linearly in the angle while the gap falls as its square (rh-lean `ErgoTemp`,
`LadderGap.tree_gap_scaling`).

The value of `c` is not what is missing. The theorems need some `c > 0`, and the pullback has to be shown across
`84 < β < 8.9·10⁵`, where `reference_weak` fails.

"""
    once("## Build\n", sec + "## Build\n")
open(path, "w").write(s)
print("ok", kind, path)
