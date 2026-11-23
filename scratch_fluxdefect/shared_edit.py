"""Apply this session's lines to a copy of a shared file (HEAD's in the worktree, or the working copy)."""
import sys

kind, path = sys.argv[1], sys.argv[2]
s = open(path).read()


def once(old, new):
    global s
    assert s.count(old) == 1, (kind, old[:60])
    s = s.replace(old, new)


if kind == "YMGap.lean":
    assert "import YMGap.FluxDefect" not in s
    once("import YMGap.SectorFourier\n", "import YMGap.SectorFourier\nimport YMGap.FluxDefect\n")
elif kind == "graph.py":
    assert "FluxDefect" not in s
    once("SectorProduct SectorFourier", "SectorProduct SectorFourier FluxDefect")
elif kind == "PLAN.md":
    assert "FluxDefect" not in s
    lines = s.split("\n")
    r2 = [i for i, l in enumerate(lines) if l.startswith("| R2 | `ConnectedStart.FamilyStartConnected`")]
    assert len(r2) == 1
    tail = " | the connected terminal |"
    assert lines[r2[0]].endswith(tail)
    lines[r2[0]] = lines[r2[0]][: -len(tail)] + (
        "; S5 is exactly the joint vortex deficit and the no-flux defect at the own period, both tending to zero "
        "(`FluxDefect.periodDefectAt_iff`, any central `z`; open, both); the start gives both open steps of the cube "
        "route, S5 and S6 (`ProofPath.periodDefectConnected_of_path`, `ProofPath.a1gRungConnected_of_path`), so the "
        "cube route asks less than the start" + tail)
    a4r = [i for i, l in enumerate(lines) if l.startswith("| A4ʳ |")]
    assert len(a4r) == 1
    row = ("| A4ᵖᶠ | **S5 split by the centre (2026-11-23, `FluxDefect`; Tom: \"chase it and go to close\").** "
           "`FluxSplit` and `VortexDecay` split the start; this splits S5, the own-period time defect with no rate, by "
           "the joint flux sectors of `JointFlux` along the three spatial sheets. Sectors `a_e` at period `n`, `b_e` "
           "at `2n`, each squaring (`gjoint_mul_le`), the no-flux sector the largest (`joint_le_zero`, the twisted "
           "traces real and nonnegative; `joint_zero_ge`, `Z₀ ≥ Z/q³`): with `D` the defect, `D₀` the no-flux "
           "defect and `Φ` the joint vortex deficit, `Φ ≤ D`, `D₀ ≤ D − log(1 − D e^D)`, `D ≤ D₀ − 2 log(1 − Φ)`. "
           "**`periodDefectAt_iff`**: S5 at a group ⟺ `FluxConfinedAt` (the deficit at the own period → 0) ∧ "
           "`NoFluxGapAt` (the no-flux defect → 0), any central `z`, content only for `z ≠ 1`. Along one sheet "
           "`Φ ≤ D` is `FluxCost.timeDefect_ge` again. With eight equal SU(2) sectors `D ≥ log 8`: S5 needs the "
           "family's boxes physically large. Axioms: `propext`, `Classical.choice`, `Quot.sound` | "
           "**proved; both halves open** |")
    lines.insert(a4r[0] + 1, row)
    s = "\n".join(lines)
elif kind == "README.md":
    assert "YMGap/FluxDefect.lean" not in s
    lines = s.split("\n")
    dw = [i for i, l in enumerate(lines) if l.startswith("| `YMGap/DoorWiring.lean` |")]
    assert len(dw) == 1
    lines.insert(dw[0] + 1, (
        "| `YMGap/FluxDefect.lean` | on `SectorFourier.lean` and `DoorWiring.lean`: **S5 split by the centre: "
        "confinement and the no-flux gap at the own period**. Theorem (`deficit_le_defect`, `defect_le`, `noFlux_le`, "
        "`joint_le_zero`, `joint_zero_ge`, `cube_sectors`, `periodDefectAt_iff`, `periodDefectConnected_of_split`); "
        "Conjecture (`FluxConfinedAt`, `NoFluxGapAt`). |"))
    s = "\n".join(lines)
    sec = """## S5 split by the centre, and the cube route from the start (2026-11-23)

Tom, 2026-11-23: "chase it and go to close"; "is this a real proof?"; "didn't we already do all the slices already and
tie this up"; "Yes, wire and audit". Modules `FluxDefect`, `ProofPath` (four theorems); axioms receipt
`scratch_fluxdefect/axioms.out`; the audit `scratch_audit/` (`audit.py`, `audit.out`, `NOTES.md`).

**What was there.** The start is already split by the centre, with rates: `FluxSplit` and `SplitDoor` (the mean
vortex deficit and a no-flux part); `VortexDecay` names the halves, `VortexArea` (Tomboulis–Yaffe) and
`NoFluxDecay`. `FluxCost.timeDefect_ge` already shows the own-period defect forcing the flux down along one sheet.
`JointFlux` has the joint flux sectors along three sheets.

**What `FluxDefect` adds.** The same split at S5, the own-period time defect with no rate, and in both directions.
* **The algebra.** Sectors `a_e` at the period `n` and `b_e` at `2n`, with `b_e ≤ a_e²` and the no-flux sector the
  largest. With `D` the defect, `D₀` the no-flux defect and `Φ` the deficit:
  `Φ ≤ D`, `D₀ ≤ D − log(1 − D e^D)`, `D ≤ D₀ − 2 log(1 − Φ)`.
  Linear forms: `D₀ ≤ 4D` for `D ≤ 1/6`, and `D ≤ D₀ + 4Φ` for `Φ ≤ 1/2`.
* **On their kernel.** Every twisted trace is real and nonnegative, so the no-flux sector is the largest
  (`joint_le_zero`) and carries at least `1/q³` of the trace (`joint_zero_ge`). The joint sectors of the cube at
  `n` and `2n` satisfy the algebra (`cube_sectors`), and their defect is `SliceDoubling.defect` (`cube_D`).
* **At their families.** `periodDefectAt_iff`: `PeriodDefectAt g ↔ FluxConfinedAt g ∧ NoFluxGapAt g`, for any
  central `z` of finite order. It has content only for `z ≠ 1`: at `z = 1` the deficit is zero and the no-flux
  defect is the defect. `periodDefectConnected_of_split` gives S5 from the two halves at one central element per
  group.

Neither half is proved. With the eight SU(2) sectors equal, `Φ = 7/8` and `D ≥ log 8`, so S5 needs the family's
boxes physically large against the confinement length.

**The cube route from the start.** An audit of the record (`scratch_audit/`) looked for proved pieces that reach no
door. It found one missing join: `CubeSkeleton.a1gRungAt_of_periodRate` (S6 from the period rate, at one family) had
no user. `ProofPath.a1gRungConnected_of_periodRate` and `a1gRungConnected_of_path` now join it. With
`periodDefectConnected_of_path`, which composes `PeriodRateConnected.periodRateConnected_of_start` and
`DoorWiring.periodDefectConnected_of_periodRate`, both open steps of the cube route follow from P1–P3.

`CubeA1gFull` and `CubeSkeleton` already said so in prose. The cube route asks less than the start. It is a route
apart only if S5 and S6 are proved without it.

**What the audit rules out, and what it cannot see.**
* It rules out joins visible by statement name or by exact body text. The other candidates were RAW (they still
  ask the thermal input), from refuted statements, or between inputs that each reach the terminal alone.
* `TransferForm` (T7a) is proved and no door names it. The routes use its lemmas directly.
* It cannot see joins that need a lemma in between.

"""
    s = "\n".join(lines)
    once("## Build\n", sec + "## Build\n")
open(path, "w").write(s)
print("ok", kind, path)
