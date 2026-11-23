"""Apply this session's lines to a copy of a shared file (HEAD's in the worktree, or the working copy)."""
import sys
kind, path = sys.argv[1], sys.argv[2]
s = open(path).read()
if kind == "YMGap.lean":
    a = "import YMGap.IcosianTower\n"
    assert s.count(a) == 1 and "import YMGap.HolonomyLetter" not in s
    s = s.replace(a, a + "import YMGap.HolonomyLetter\n")
elif kind == "graph.py":
    a = "ClassHolonomy WordHalfStep "
    assert s.count(a) == 1 and "HolonomyLetter" not in s
    s = s.replace(a, "ClassHolonomy HolonomyLetter WordHalfStep ")
elif kind == "PLAN.md":
    work_r8 = sys.argv[3]   # the R8 row as it stands in the working copy (this session's lines on HEAD's row)
    lines = s.split("\n")
    idx = [i for i, l in enumerate(lines) if l.startswith("| R8 | P1, P2, P3")]
    assert len(idx) == 1
    if lines[idx[0]] != work_r8:
        assert work_r8.startswith(lines[idx[0]].rsplit(" | the connected terminal |", 1)[0][:200])
        lines[idx[0]] = work_r8
    s = "\n".join(lines)
    a = "and what is left is the holonomy within a class (the place of `IcosianOperators`)."
    assert s.count(a) == 1
    s = s.replace(a, a + " **The rate within a class at the letters (2026-11-23, `HolonomyLetter`):** the one-link bound at any rate `a` (`LetterBound`), the floor one such (`letterBound_floor`), no rate below a nontrivial letter (`letter_sq_le`, the character as test function), the chain at `max κ a²` and up the tower `a²` (`holonomyStep_contracts_of_letter`, `exists_layer_rateL_eq`); under Peter–Weyl, a named classical input (`PeterWeylBound`), the best rate is the top letter (`letterBound_iff`): for SU(2) at `bar`, `1 − 2.31·10⁻⁶` against the floor's `1 − 10^{−564574}` (`scratch_holonomy/rates.out`). The free letter, with no spatial plaquette: with them on, the rate within a class is set by tunnelling between the centre sectors.")
elif kind == "README.md":
    a = "| `YMGap/IcosianTower.lean` |"
    assert s.count(a) == 1
    row = ("| `YMGap/HolonomyLetter.lean` | on `IcosianTower.lean`: **the holonomy within a class at the rate of its letters**. "
           "Theorem (`LetterBound`, `letterBound_floor`, `letter_sq_le`, `letter_defining_sq_le`, `holonomyStep_contracts_of_letter`, "
           "`exists_layer_rateL_eq`); Conjecture (`PeterWeylBound`, classical, not in Mathlib; `letterBound_iff`). |\n")
    s = s.replace(a, row + a, 1)
    sec = """## The holonomy within a class, at the rate of its letters (2026-11-23)

Tom, 2026-11-23: "Yes, the holonomy"; "Yes, prove it". Module `HolonomyLetter`; axioms receipt
`scratch_holonomy/axioms.out` (`propext`, `Classical.choice`, `Quot.sound`); numbers `scratch_holonomy/rates.out`.

**What it was.** Up the icosian Iwasawa tower the class part of the half-step with a holonomy drops out, and the
rate is the Doeblin floor of the link weight (`IcosianTower.rate_eq_floor`). The floor is built from the denominator
alone. At their reference coupling it is `1 − 10^{−564574}`. The kinetic step acts on each irreducible representation
by its letter exactly (`RepLetter.kinetic_rep_entry`); for SU(2) at spin ½ that is `I₂(β)/I₁(β)`, which is
`1 − 2.31·10⁻⁶ = 1 − 1.5/β` there.

**What is proved.**
* **The one-link bound at any rate.** `LetterBound G β a`, of which the floor is one (`letterBound_floor`).
* **No rate below a letter.** `letter_sq_le`: every rate is at least every nontrivial irreducible letter. The test
  function is the character, which the step multiplies by its numerator and whose mean is zero.
  `letter_defining_sq_le`: for the defining representation, `LatticeLetter.letter`.
* **The chain at any valid rate.** The half-step with a holonomy contracts every mean-zero observable by `max κ a²`
  (`holonomyStep_contracts_of_letter`). Up the tower the rate is `a²` (`exists_layer_rateL_eq`).
* **The top letter, under Peter–Weyl.** With the completeness of the representations' entries in `L²` as a named
  classical input (`PeterWeylBound`; not in Mathlib), the one-link rates are exactly the bounds of the letters
  (`letterBound_iff`). So the best rate within a class is the top nontrivial letter.

**What it does not change.** The doors already hold with any rate below one, and `ClassTimeInputTower` is open. This
is the free letter, of the theory with no spatial plaquette. With the plaquettes on, the rate within a class is set by
tunnelling between the centre sectors: the half-turn lab sees the holonomy leave Haar at weak coupling on tori of
fixed time extent (`scratch_halfturn`).

"""
    a = "## Build\n"
    assert s.count(a) == 1
    s = s.replace(a, sec + a, 1)
open(path, "w").write(s)
