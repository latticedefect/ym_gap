# The icosian ladder (IcosianLadder.lean): its lines in YMGap.lean, scripts/graph.py, PLAN.md and README.md
# (working tree, or HEAD for staging). Run from ym_gap/:  python3 scratch_icosian_ladder/shared_edits_ladder.py work|stage
import subprocess, sys

imp_old = "import YMGap.IcosianTower\n"
imp_new = "import YMGap.IcosianTower\nimport YMGap.IcosianLadder\n"

area_old = "IcosianTower IcosianEveryLevel"
area_new = "IcosianTower IcosianLadder IcosianEveryLevel"

planrow = ("| A4ˡ | **the icosian ladder: the tower's rungs on the braid ladder of the time steps (2026-11-21, `IcosianLadder`, "
           "an Opus agent's module, checked here; Tom: \"yep do both dispacthc and agent\").** The braid ladder is the rung "
           "sequence of `λ = 3` at `q = 1` (`braid_eq_dk`), `braid (mk) = dk (braid m) 1 k` (`braid_mul`), and at the "
           "residue degrees `2·5ⁿ` of the prime 2 one layer up the tower is the ×5 step (`braid_layer_succ`). For a pair the "
           "period `kN` is exactly rung `k` (`pair_rung_pow`). On their kernel the tick of period `k` above the edge `t > 2` "
           "(`PeriodTick k`) composes (`periodTick_mul`), so their kernel ticks at every period `2ᵃ` (`periodTick_two_pow`); "
           "the tick of period 5 reduces to finite spectra (`periodTick_of_finite`) and is false below the edge "
           "(`not_tick_five_below_edge`). Doors at `SO(3) × ℤ/2`: `jointExistenceWithGapAt₂_of_dyadic` (no input beyond the "
           "start), `jointExistenceWithGapAt₂_of_quinary` (with `FinitePeriodTick 5`). They restate the time defect: the "
           "same rung at `n/kᵉ` at the same rate, so the ×5 step adds starting points, not rate. | proved; open: "
           "`FinitePeriodTick 5` (no violation in an exact check of 3–6 eigenvalues, `scratch_icosian_ladder/tick_check.out`; "
           "evidence, not proof), the start `SORungTowerAt` |")

row_after = "Door, open input `ClassTimeInputTower` |"
readmerow = ("| `YMGap/IcosianLadder.lean` | on `IcosianTower.lean`, `BraidTime.lean`: **the icosian ladder: the rungs of the "
             "tower on the braid ladder of the time steps**. Theorem (the braid ladder is the rung sequence of `λ = 3`, "
             "`q = 1`; one layer up the tower is the ×5 step; a pair at the period `kN` is rung `k`; the ticks of their "
             "kernel compose, every period `2ᵃ`); Refutation (the tick of period 5 below the edge); `PeriodTick`, "
             "`FinitePeriodTick`, `SORungTowerAt` stated. `braid_eq_dk`, `braid_mul`, `braid_five_pow`, `braid_layer_succ`, "
             "`braid_cosh`, `dk_one_mono`, `pair_rung_pow`, `periodTick_mul`, `periodTick_two_pow`, `periodTick_of_finite`, "
             "`not_tick_five_below_edge`, `soBraidRungAt_of_tower`, `jointExistenceWithGapAt₂_of_dyadic`, "
             "`jointExistenceWithGapAt₂_of_quinary`. Door at `SO(3) × ℤ/2`, open inputs `FinitePeriodTick 5` and the start "
             "`SORungTowerAt` |")

sec_before = "### `FrobeniusPoints.lean`: The distance `N(π − 1)` as a number of points"
section = """### `IcosianLadder.lean`: The icosian ladder: the rungs of the Iwasawa tower on the braid ladder of the time steps

**Kind.** Theorem (the braid ladder as rungs, the ×5 step up the tower, the pair at the period `kN`, the ticks of their
kernel at every period `2ᵃ`, the doors); Refutation (the ticks of period 5 and 4 are false below the edge for finite
spectra); statements used only as hypotheses (`PeriodTick`, `FinitePeriodTick`, `SORungTowerAt`). An Opus agent's
module, checked here: no `sorry`, the standard axioms (`scratch_icosian_ladder/axioms_recheck.out`).

**What it proves.** Tom, 2026-11-21: "can we wire this up now", "yep do both dispacthc and agent": the rungs of
`IcosianTower.lean` joined to the braid ladder of `BraidLadder.lean` and `BraidTime.lean`. **`braid_eq_dk`**: the
braid ladder `2, 3, 7, 18, 47, …` is the rung sequence `dk 3 1 n` of `λ = 3` at the norm `1`; **`braid_mul`**:
`braid (mk) = dk (braid m) 1 k`, so doubling and tripling (`BraidTime`) are the cases `k = 2, 3`, and
**`braid_five_pow`**: `braid (5ᵉm)` is `t ↦ t⁵ − 5t³ + 5t` iterated. **`braid_layer_succ`**: at the residue degrees
`2·5ⁿ` of the inert prime 2, one layer up the tower is the ×5 step, at the norm `1` of the unit `φ²` where `towerRung`
has `2^{2·5ⁿ}`; **`braid_cosh`**, **`braid_sq_gt`**: the braid rungs are boosts, outside Ramanujan's bound at every
rung, where the tower's rungs are rotations. **`pair_rung_pow`**: for two eigenvalues the ladder value at the period
`kN` is exactly `dk (t(N)) 1 k`. **`periodTick_mul`**, **`periodTick_two_pow`**: the tick of period `k` on their
kernel above the edge `t > 2` composes, and their kernel ticks at every period `2ᵃ`. **`periodTick_of_finite`**: the
tick on their kernel follows from the same inequality for finite spectra. **`not_tick_five_below_edge`**: below the
edge the tick of period 5 is false (four equal eigenvalues, `t = 2/3`, `dk(2/3, 1, 5) = 482/243`). The doors:
**`soBraidRungAt_of_tower`** (with `PeriodTick k`, a rung at `n/kᵉ` gives `BraidTime.SOBraidRungAt`),
**`jointExistenceWithGapAt₂_of_dyadic`** (no input beyond the start) and **`jointExistenceWithGapAt₂_of_quinary`**
(with `FinitePeriodTick 5`), both to `ConnectedStart.JointExistenceWithGapAt` at `SO(3) × ℤ/2`.

**The proof, in words.** A rung is `αˣ + βˣ`; with `α + β = 3`, `αβ = 1` it is `φ^{2x} + φ^{−2x}`, and `dk_comp`
makes the rung of the rung. For a pair the ladder value is `x/y + y/x`, and raising both to the `k`-th power is the
rung `k`. The tick composes because `t ↦ dk t 1 k` is monotone on `[2, ∞)` (`dk_one_mono`) and the edge is kept by
each tick; their partition functions are limits of finite spectra (`SliceGaussLaw.slice_spectrum`), so a finite tick
passes to the limit (`tendsto_dk`).

**Route.** The doors `jointExistenceWithGapAt₂_of_dyadic` and `jointExistenceWithGapAt₂_of_quinary` reach the
terminal at `SO(3) × ℤ/2` through `BraidTime.jointExistenceWithGapAt₂_of_braidRung`; inputs: the start
`SORungTowerAt` (and `FinitePeriodTick 5` for the quinary door).

**Status.** Proved: the ladder as rungs, the ×5 step, the pair, the ticks at every `2ᵃ`, the reduction to finite
spectra, the refutations below the edge, the doors. Open: `FinitePeriodTick 5` (believed true: an equality for every
pair, and an exact check of random spectra with 3 to 6 eigenvalues found no violation at `k = 3, 5, 7`,
`scratch_icosian_ladder/tick_check.out`; evidence, not proof); the start `SORungTowerAt`; that the ladder value grows
with the period between the periods `kᵉN₀`. The doors restate the time defect: `SORungTowerAt k` asks the same rung at
the smaller period at the same rate, so the ×5 step adds the divisors `n/5ᵉ` as starting points and does not raise
the rate; where `5 ∤ n` it is `SOBraidRungAt` itself.

"""

def edit(path, s):
    if path == 'YMGap.lean':
        if imp_new not in s:
            assert s.count(imp_old) == 1; s = s.replace(imp_old, imp_new)
    elif path == 'scripts/graph.py':
        if area_new not in s:
            assert s.count(area_old) == 1; s = s.replace(area_old, area_new)
    elif path == 'PLAN.md':
        lines = s.split('\n')
        if not any(l.startswith('| A4ˡ |') for l in lines):
            i = next(k for k, l in enumerate(lines) if l.startswith('| A4ᵒʰ |'))
            lines.insert(i + 1, planrow)
        s = '\n'.join(lines)
    elif path == 'README.md':
        lines = s.split('\n')
        if not any(l.startswith('| `YMGap/IcosianLadder.lean` |') for l in lines):
            i = next(k for k, l in enumerate(lines) if l.startswith('| `YMGap/IcosianTower.lean` |'))
            lines.insert(i + 1, readmerow)
        s = '\n'.join(lines)
        if '### `IcosianLadder.lean`' not in s:
            assert s.count(sec_before) == 1; s = s.replace(sec_before, section + sec_before)
    return s

if __name__ == '__main__':
    mode = sys.argv[1]
    for path in ['YMGap.lean', 'scripts/graph.py', 'PLAN.md', 'README.md']:
        if mode == 'work':
            s = open(path).read(); t = edit(path, s); open(path, 'w').write(t); print(path, 'work', len(t) - len(s))
        else:
            head = subprocess.run(['git', 'show', 'HEAD:ym_gap/' + path], capture_output=True, text=True, check=True).stdout
            t = edit(path, head)
            h = subprocess.run(['git', 'hash-object', '-w', '--stdin'], input=t, capture_output=True, text=True, check=True).stdout.strip()
            subprocess.run(['git', 'update-index', '--cacheinfo', '100644,%s,ym_gap/%s' % (h, path)], check=True)
            print(path, 'staged', h)
