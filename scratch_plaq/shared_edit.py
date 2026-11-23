"""Apply this session's lines for LatticePlaquettes and E8Squares to a copy of a shared file."""
import sys

kind, path = sys.argv[1], sys.argv[2]
s = open(path).read()
MODS = ["LatticePlaquettes", "E8SquaresKernel1", "E8SquaresKernel2", "E8SquaresKernel3", "E8Squares"]


def once(old, new):
    global s
    assert s.count(old) == 1, (kind, old[:60])
    s = s.replace(old, new)


if kind == "YMGap.lean":
    assert "LatticePlaquettes" not in s
    once("import YMGap.E8Names\n", "import YMGap.E8Names\n" + "".join(f"import YMGap.{m}\n" for m in MODS))
elif kind == "graph.py":
    assert "LatticePlaquettes" not in s
    once("E8Names E8Paths", "E8Names " + " ".join(MODS) + " E8Paths")
elif kind == "PLAN.md":
    assert "LatticePlaquettes" not in s
    lines = s.split("\n")
    k = [i for i, l in enumerate(lines) if l.startswith("| I0k |")]
    assert len(k) == 1
    row = ("| I0l | the plaquettes of each rung counted by its theta series | Tom, 2026-11-23: \"we know how many plaquettes "
           "are within e8\"; \"prove it in lean for all levels and you'll find it you're avoiding it but it ties out\"; "
           "\"don't we want to prove that?\" | **done 2026-11-23**, `LatticePlaquettes`, `E8Squares` (kernel: "
           "`E8SquaresKernel1`–`3`). At a vertex, triangles are pairs of minimal vectors at inner product `m/2`, squares "
           "pairs at `0`. Every rung: a triangle is determined by the sum of its edges (`triangle_unique`), so the "
           "triangles inject into the shell of norm `3m`; a square's diagonal is shared exactly by the common neighbours "
           "of its edges (`square_partner`); an orthogonal sum misses every vector with both parts nonzero "
           "(`sum_misses_shell`). It ties out on `ℤ²`, `D₄`, `E₈`: no vector of norm 3 on `ℤ²` and one square per "
           "diagonal; on `D₄` the 96 triangles are the shell of norm 6 (`d4_fill`) and 3 squares sit on every diagonal "
           "(`d4_cn`); on `E₈` 6720 triangles `= 240 σ₃(3)` and 15120 squares at a vertex, and 7 squares on every "
           "diagonal (`e8_square_starts`, `e8_cn_card`, the kernel one root at a time). The counts per diagonal are "
           "`d − 1` for `d = 2, 4, 8`, the imaginary units of `ℂ, ℍ, 𝕆`, and on their lattice the 24 roots of `D₄` are "
           "the diagonals of their plaquettes, its 3 squares the plaquette planes through a link. It fails on `E₈ ⊕ E₈` "
           "(`sum_misses_shell`; 13440 triangles against 1050240 vectors of norm 6) and the Leech lattice (1.3%, from "
           "Conway–Sloane; `scratch_glueball/rungs.out`). Not proved: that the shell of norm 6 of `E₈` has "
           "`240 σ₃(3)` vectors (`θ_{E₈} = E₄`, not in Mathlib) |")
    lines.insert(k[0] + 1, row)
    s = "\n".join(lines)
elif kind == "README.md":
    assert "YMGap/LatticePlaquettes.lean" not in s
    lines = s.split("\n")
    k = [i for i, l in enumerate(lines) if l.startswith("| `YMGap/E8Names.lean` |")]
    assert len(k) == 1
    rows = [
        "| `YMGap/LatticePlaquettes.lean` | on `E8Names.lean`: **the plaquettes of each rung and its theta series**. Theorem "
        "(`triangle_unique`, `triangle_norm`, `square_partner`, `square_from_neighbour`, `sum_misses_shell`; by the kernel "
        "`z2_squares`, `d4_fill`, `d4_cn`, `e8_dist`, `e8_triangles`, `e8_squares`, `e8_triangles_sigma`). |",
        "| `YMGap/E8SquaresKernel1.lean`, `2`, `3` | the kernel check of `E8Squares`, roots 0–79, 80–159, 160–239 "
        "(`rootOK_i`), split so that no module needs more than about sixteen gigabytes. |",
        "| `YMGap/E8Squares.lean` | on `E8SquaresKernel3.lean`: **seven squares on every diagonal of `E₈`**. Theorem "
        "(`e8_rootOK`, `e8_square_starts`, `e8_cn_card`). |",
    ]
    for r in reversed(rows):
        lines.insert(k[0] + 1, r)
    s = "\n".join(lines)
    sec = """## The plaquettes of each rung and its theta series (2026-11-23)

Tom, 2026-11-23: "we know how many plaquettes are within e8"; "prove it in lean for all levels and you'll find it
you're avoiding it but it ties out"; "don't we want to prove that?". Modules `LatticePlaquettes`, `E8Squares` (kernel:
`E8SquaresKernel1`–`3`); axioms receipt `scratch_plaq/axioms.out` (standard axioms); numbers
`scratch_glueball/rungs.out`.

**The objects.** At a vertex of a lattice with minimal norm `m`:
* a triangle is a pair of minimal vectors at inner product `m/2` (the third side `r − s` is minimal);
* a square is a pair at inner product `0`, with diagonal `r + s`.

**Every rung.**
* A triangle is determined by the sum of its two edges (`triangle_unique`), so the triangles inject into the shell of
  norm `3m` (`triangle_norm`).
* A square's diagonal is shared exactly by the squares starting at its two edges and at their common neighbours
  (`square_partner`, `square_from_neighbour`).
* An orthogonal sum misses every vector with both parts nonzero (`sum_misses_shell`).

**Where it ties out.**
* `ℤ²`: no vector of norm 3, and one square on each diagonal.
* `D₄`: the 96 triangles are the whole shell of norm 6 (`d4_fill`), and 3 squares sit on every diagonal (`d4_cn`).
* `E₈`: 6720 triangles `= 240 σ₃(3)` and 15120 squares at a vertex, and 7 squares on every diagonal
  (`e8_square_starts`, `e8_cn_card`). The 12 common neighbours of each of the 30240 orthogonal pairs are checked by
  the kernel one root at a time.

The squares per diagonal are `d − 1` for `d = 2, 4, 8`: the imaginary units of `ℂ, ℍ, 𝕆`. On their lattice the
diagonals of their plaquettes are the 24 roots of `D₄`, and its 3 squares on a diagonal are the plaquette planes
through a link. `E₈` is the same cell doubled by the octonions.

**Where it fails.** On `E₈ ⊕ E₈` (rung 16) and the Leech lattice (rung 24), where no division algebra exists:
`sum_misses_shell`, and the counts in `rungs.out`.

**Not proved.** That the shell of norm 6 of `E₈` has `240 σ₃(3)` vectors: `θ_{E₈} = E₄` is classical and not in
Mathlib. Nothing here is about a coupling or their transfer operator: it is the lattice, not the field on it.

"""
    once("## Build\n", sec + "## Build\n")
open(path, "w").write(s)
print("ok", kind, path)
