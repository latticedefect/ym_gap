"""Apply this session's lines for ClassDefect to a copy of a shared file."""
import sys

kind, path = sys.argv[1], sys.argv[2]
s = open(path).read()


def once(old, new):
    global s
    assert s.count(old) == 1, (kind, old[:60])
    s = s.replace(old, new)


if kind == "YMGap.lean":
    assert "import YMGap.ClassDefect" not in s
    once("import YMGap.HolonomyLetter\n", "import YMGap.HolonomyLetter\nimport YMGap.ClassDefect\n")
elif kind == "graph.py":
    assert "ClassDefect" not in s
    once("ClassHolonomy HolonomyLetter ", "ClassHolonomy HolonomyLetter ClassDefect ")
elif kind == "PLAN.md":
    assert "ClassDefect" not in s
    old = "so the within-class defect is dimensional transmutation, the binding of the plaquettes, not a one-link rate | the terminal |"
    once(old, old[: -len(" | the terminal |")] + (
        "; as a theorem (`ClassDefect`, 2026-11-23; Tom: \"okay so prove it\"): every class model is at least as slow as "
        "their correlations, `ρ² ≤ max(κ, a²)` when their truncated correlation stays above `c ρᵗ` (`rateL_ge_of_slow`), "
        "so `ρ² ≤ a²` once `κ < ρ²` (`letter_ge_of_slow`), and under Peter–Weyl no model sits at a coupling whose letters "
        "are faster than their correlations (`no_model_of_fast`); on correlations that do not decay the rate is one "
        "(`light_rate_one`); the lower bound on their correlations is the glueball, physics at their coupling" + " | the terminal |"))
elif kind == "README.md":
    assert "YMGap/ClassDefect.lean" not in s
    lines = s.split("\n")
    k = [i for i, l in enumerate(lines) if l.startswith("| `YMGap/HolonomyLetter.lean` |")]
    assert len(k) == 1
    lines.insert(k[0] + 1, (
        "| `YMGap/ClassDefect.lean` | on `HolonomyLetter.lean`: **a class model is no faster than their correlations**. "
        "Theorem (`rate_ge_of_slow`, `rateL_ge_of_slow`, `letter_ge_of_slow`, `no_model_of_fast` under `PeterWeylBound`, "
        "`light_rate_one`). |"))
    s = "\n".join(lines)
    sec = """## A class model is no faster than their correlations (2026-11-23)

Tom, 2026-11-23: "Yes, onto their kernel"; "okay so prove it"; "trust that it is my mechanistic insights.. light
moving … perfectly through the 111 phase … if its pushed off then it compressed and forms mass"; "the gluons exchange
and bind and compress agaist the natural spacing". Module `ClassDefect`; axioms receipt
`scratch_classdefect/axioms.out` (standard axioms); numbers `scratch_classdefect/lab.out`.

**The class route.** It asks a class model whose `time` field makes their truncated two-point function the pairing
`⟨E Φ, Sᵗ E₀ Ψ⟩` of the half-step with a holonomy. With a one-link bound `a` at the model's coupling, `S` contracts by
`max(κ, a²)` (`HolonomyLetter`).

**Proved.**
* If their correlation of `Φ` against observables local on at most `k` sites, `t` apart, stays above `c ρᵗ` at
  arbitrarily late `t`, then every class model has `ρ² ≤ max(κ, a²)` (`rateL_ge_of_slow`).
* So `ρ² ≤ a²` once `κ < ρ²` (`letter_ge_of_slow`).
* Under Peter–Weyl, no model sits at a coupling whose letters are all below `ρ` (`no_model_of_fast`).
* On correlations that do not decay, the rate is one (`light_rate_one`): the light on the [111] phase, no gap. Mass is
  the compression, `ρ < 1`.

**With the numbers.** For SU(2) their glueball decays at `ρ = e^{−a m}` per lattice step. The free letter at their
reference coupling is faster by `e^{1.75·10⁶}` in rate, so no class model sits there. Its within-class step must run
at `β_eff ≈ e^{β/(8 b₀)}`. The binding pushes the holonomy's effective coupling away from the natural spacing's.

**Not proved.** That their correlations stay above `c ρᵗ`: that is the glueball existing at their coupling, physics.
The gap, the upper bound, is the open problem.

"""
    once("## Build\n", sec + "## Build\n")
open(path, "w").write(s)
print("ok", kind, path)
