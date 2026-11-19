import YMGap.ClosedSeven

/-!
# Every closed set of at most nine plaquettes on the coarse loop holds a root (2026-11-18)

## Where this comes from

Tom, 2026-11-18: "do depth nine".

`YMGap/ClosedEight.lean`: every closed set of at most eight plaquettes on the coarse loop of `1 + i + j` holds one of
the nineteen Fano surfaces. To depth nine the search of `allClosed` returns other closed sets too: seventy-nine
closed sets of nine plaquettes (8, 11, 13, 18, 11, 18 in the six planes), none holding a Fano surface. This file
lists them with the nineteen (`rootsL`) and shows that every closed set of at most nine plaquettes holds one of them.

## What is here

* `rootsL k`: the closed sets the search returns to depth nine in the plane `k`, as lists: the Fano surfaces of
  `ClosedSeven.closedSeven k`, then the closed sets of nine (from `scratch_closed_tail/depth9_plan.py`,
  `depth9_roots.json`). `rootsL_spec`: each has distinct plaquettes and seven or nine of them.
* `holdsRoot k Q`, `Cert k n P` (every list the search returns from `P` to depth `n` holds a root),
  **`cert_step`** (one step of the search, from `allClosed_step`), the certificate split into lemmas of at most
  three thousand calls each (`scratch_closed_tail/gen_closed_nine.py`, which writes this file), `cert_k` for the six
  planes; **`closed_holds_root`**: every set of at most nine plaquettes closed on the coarse loop holds one of
  `rootsL k`.

## What is not here

* Depth ten and beyond.
-/

set_option autoImplicit false

namespace YangMills.ClosedNine

open YangMills.SpatialClosedSet YangMills.ClosedSeven

/-- **The roots of the plane `k`**: the closed sets the search returns to depth nine. -/
def rootsL : Fin 6 → List (List Face)
  | 0 => [
    [((-1, 0, 0, 0), 0), ((-1, 1, 0, -1), 2), ((0, 0, 0, 0), 0), ((0, 1, 0, -1), 4), ((0, 1, 0, 0), 1), ((0, 1, 0, 0), 3), ((0, 2, 0, -1), 5)],
    [((-1, 0, 0, 0), 0), ((-1, 1, 0, -1), 2), ((0, 0, 0, 0), 0), ((0, 1, 0, -1), 3), ((0, 1, 0, -1), 5), ((0, 1, 0, 0), 1), ((0, 1, 1, -1), 4)],
    [((-1, 0, 0, 0), 0), ((-1, 1, 0, -1), 2), ((0, 0, 0, 0), 0), ((0, 1, 0, -1), 4), ((0, 1, 0, 0), 0), ((0, 1, 1, 0), 0), ((0, 2, 0, -1), 5), ((0, 2, 0, 0), 1), ((1, 1, 0, 0), 3)],
    [((-1, 0, 0, 0), 0), ((-1, 1, 0, -1), 1), ((-1, 1, 0, -1), 5), ((-1, 1, 0, 0), 1), ((-1, 1, 1, -1), 2), ((0, 0, 0, 0), 0), ((0, 1, 0, -1), 3), ((0, 1, 0, 0), 1), ((0, 1, 1, -1), 4)],
    [((-1, 0, 0, 0), 0), ((-1, 1, 0, -1), 0), ((-1, 1, 0, -1), 4), ((-1, 1, 0, 0), 0), ((-1, 2, 0, -1), 2), ((0, 0, 0, 0), 0), ((0, 1, 0, 0), 1), ((0, 1, 0, 0), 3), ((0, 2, 0, -1), 5)],
    [((-1, 0, 0, -1), 0), ((-1, 0, 0, -1), 2), ((-1, 0, 0, -1), 4), ((0, 0, 0, -1), 4), ((0, 0, 0, 0), 0), ((0, 1, 0, -1), 4), ((0, 1, 0, 0), 1), ((0, 1, 0, 0), 3), ((0, 2, 0, -1), 5)],
    [((-1, 0, 0, -1), 0), ((-1, 0, 0, -1), 2), ((-1, 0, 0, -1), 4), ((0, 0, 0, -1), 4), ((0, 0, 0, 0), 0), ((0, 1, 0, -1), 3), ((0, 1, 0, -1), 5), ((0, 1, 0, 0), 1), ((0, 1, 1, -1), 4)],
    [((-1, 0, 0, 0), 0), ((-1, 1, 0, -1), 2), ((0, 0, 0, 0), 0), ((0, 1, 0, -1), 1), ((0, 1, 0, -1), 2), ((0, 1, 0, -1), 3), ((0, 1, 1, -1), 2), ((0, 1, 1, -1), 4), ((1, 1, 0, -1), 5)],
    [((-1, 0, 0, 0), 0), ((-1, 1, 0, -1), 2), ((0, 0, 0, 0), 1), ((0, 0, 0, 0), 3), ((0, 0, 1, 0), 0), ((0, 1, 0, -1), 4), ((0, 1, 0, 0), 3), ((0, 2, 0, -1), 5), ((1, 0, 0, 0), 3)],
    [((-1, 0, 0, 0), 0), ((-1, 1, 0, -1), 2), ((0, 0, 0, 0), 1), ((0, 0, 0, 0), 3), ((0, 0, 1, 0), 0), ((0, 1, 0, -1), 3), ((0, 1, 0, -1), 5), ((0, 1, 1, -1), 4), ((1, 0, 0, 0), 3)]]
  | 1 => [
    [((-1, 0, 0, 0), 1), ((-1, 0, 1, 0), 2), ((0, 0, 0, 0), 0), ((0, 0, 0, 0), 3), ((0, 0, 1, 0), 4), ((0, 1, 0, 0), 1), ((0, 1, 1, 0), 5)],
    [((-1, 0, 0, 0), 1), ((-1, 0, 1, 0), 2), ((0, 0, 0, 0), 1), ((0, 0, 1, 0), 0), ((0, 0, 1, 0), 4), ((0, 1, 1, 0), 5), ((1, 0, 0, 0), 3)],
    [((-1, 0, 0, 0), 0), ((-1, 0, 0, 0), 3), ((-1, 0, 1, 0), 0), ((-1, 0, 1, 0), 2), ((-1, 1, 0, 0), 1), ((0, 0, 0, 0), 0), ((0, 0, 1, 0), 4), ((0, 1, 0, 0), 1), ((0, 1, 1, 0), 5)],
    [((-1, 0, 0, 0), 0), ((-1, 0, 0, 0), 3), ((-1, 0, 1, 0), 4), ((-1, 0, 1, 1), 0), ((-1, 1, 0, 0), 1), ((-1, 1, 1, 0), 2), ((0, 0, 0, 0), 0), ((0, 1, 0, 0), 1), ((0, 1, 1, 0), 5)],
    [((-1, 0, 0, 0), 1), ((-1, 0, 1, 0), 0), ((-1, 0, 1, 0), 4), ((-1, 0, 1, 1), 0), ((-1, 1, 1, 0), 2), ((0, 0, 0, 0), 0), ((0, 0, 0, 0), 3), ((0, 1, 0, 0), 1), ((0, 1, 1, 0), 5)],
    [((-1, 0, 0, 0), 1), ((-1, 0, 1, 0), 2), ((0, 0, 0, 0), 0), ((0, 0, 0, 0), 3), ((0, 0, 1, 0), 3), ((0, 0, 1, 0), 5), ((0, 0, 1, 1), 3), ((0, 0, 2, 0), 4), ((0, 1, 0, 0), 1)],
    [((-1, 0, 0, 0), 2), ((-1, 0, 0, 0), 5), ((-1, 0, 0, 1), 1), ((0, 0, 0, 0), 0), ((0, 0, 0, 0), 3), ((0, 0, 0, 0), 5), ((0, 0, 1, 0), 4), ((0, 1, 0, 0), 1), ((0, 1, 1, 0), 5)],
    [((-1, 0, 0, 0), 2), ((-1, 0, 0, 0), 5), ((-1, 0, 0, 1), 1), ((0, 0, 0, 0), 0), ((0, 0, 0, 0), 4), ((0, 0, 0, 1), 3), ((0, 1, 0, 0), 1), ((0, 1, 0, 0), 5), ((0, 1, 1, 0), 5)],
    [((-1, 0, 0, 0), 1), ((-1, 0, 1, 0), 2), ((0, 0, 0, 0), 0), ((0, 0, 0, 0), 4), ((0, 0, 0, 0), 5), ((0, 0, 0, 1), 3), ((0, 1, 0, 0), 1), ((0, 1, 0, 0), 5), ((0, 1, 1, 0), 5)],
    [((-1, 0, 0, 0), 1), ((-1, 0, 1, 0), 0), ((-1, 0, 1, 0), 4), ((-1, 0, 1, 1), 0), ((-1, 1, 1, 0), 2), ((0, 0, 0, 0), 1), ((0, 0, 1, 0), 0), ((0, 1, 1, 0), 5), ((1, 0, 0, 0), 3)],
    [((-1, 0, 0, 0), 1), ((-1, 0, 1, 0), 2), ((0, 0, 0, 0), 1), ((0, 0, 1, 0), 0), ((0, 0, 1, 0), 3), ((0, 0, 1, 0), 5), ((0, 0, 1, 1), 3), ((0, 0, 2, 0), 4), ((1, 0, 0, 0), 3)],
    [((-1, 0, 0, 0), 2), ((-1, 0, 0, 0), 5), ((-1, 0, 0, 1), 1), ((0, 0, 0, 0), 1), ((0, 0, 0, 0), 5), ((0, 0, 1, 0), 0), ((0, 0, 1, 0), 4), ((0, 1, 1, 0), 5), ((1, 0, 0, 0), 3)],
    [((-1, 0, 0, 0), 1), ((-1, 0, 1, 0), 2), ((0, 0, 0, 0), 1), ((0, 0, 1, 0), 2), ((0, 0, 1, 1), 0), ((0, 1, 1, 0), 2), ((0, 1, 1, 0), 5), ((1, 0, 0, 0), 3), ((1, 0, 1, 0), 4)]]
  | 2 => [
    [((0, 0, 0, 0), 0), ((0, 1, -1, 0), 1), ((0, 1, -1, 0), 2), ((1, 1, -1, 0), 3), ((1, 1, -1, 0), 4), ((1, 1, 0, 0), 3), ((1, 2, -1, 0), 5)],
    [((0, 0, 0, 0), 0), ((0, 1, -1, 0), 1), ((0, 1, -1, 0), 2), ((1, 1, -1, 0), 5), ((1, 1, -1, 1), 3), ((1, 1, 0, 0), 3), ((1, 1, 0, 0), 4)],
    [((0, 0, 0, 0), 0), ((0, 1, -1, 0), 5), ((0, 1, -1, 1), 1), ((0, 1, 0, 0), 2), ((1, 1, -1, 1), 3), ((1, 1, 0, 0), 3), ((1, 1, 0, 0), 4)],
    [((0, 0, 0, 0), 0), ((0, 1, -1, 0), 0), ((0, 1, -1, 0), 2), ((0, 1, -1, 0), 3), ((0, 1, 0, 0), 0), ((0, 2, -1, 0), 1), ((1, 1, -1, 0), 4), ((1, 1, 0, 0), 3), ((1, 2, -1, 0), 5)],
    [((0, 0, 0, 0), 0), ((0, 1, -1, 0), 3), ((0, 1, -1, 0), 4), ((0, 1, -1, 1), 0), ((0, 1, 0, 0), 0), ((0, 2, -1, 0), 1), ((0, 2, -1, 0), 2), ((1, 1, 0, 0), 3), ((1, 2, -1, 0), 5)],
    [((0, 0, 0, 0), 0), ((0, 1, -1, 0), 5), ((0, 1, -1, 1), 1), ((0, 1, 0, 0), 0), ((0, 1, 0, 0), 4), ((0, 1, 0, 1), 0), ((0, 2, 0, 0), 2), ((1, 1, -1, 1), 3), ((1, 1, 0, 0), 3)],
    [((0, 0, 0, 0), 0), ((0, 1, -1, 0), 5), ((0, 1, -1, 1), 0), ((0, 1, -1, 1), 3), ((0, 1, 0, 0), 0), ((0, 1, 0, 0), 4), ((0, 2, -1, 1), 1), ((0, 2, 0, 0), 2), ((1, 1, 0, 0), 3)],
    [((0, 0, 0, 0), 0), ((0, 1, -1, 0), 3), ((0, 1, -1, 0), 4), ((0, 1, -1, 1), 0), ((0, 1, 0, 0), 0), ((0, 2, -1, 0), 5), ((0, 2, -1, 1), 1), ((0, 2, 0, 0), 2), ((1, 1, 0, 0), 3)],
    [((0, 0, 0, 0), 0), ((0, 1, -1, 0), 0), ((0, 1, -1, 0), 1), ((0, 1, -1, 0), 4), ((0, 1, -1, 1), 0), ((0, 2, -1, 0), 2), ((1, 1, -1, 0), 3), ((1, 1, 0, 0), 3), ((1, 2, -1, 0), 5)],
    [((0, 0, 0, 0), 0), ((0, 1, -1, 0), 1), ((0, 1, -1, 0), 2), ((1, 1, -1, 0), 5), ((1, 1, -1, 1), 3), ((1, 1, 0, 0), 5), ((1, 1, 0, 1), 3), ((1, 1, 1, 0), 4), ((1, 2, 0, 0), 5)],
    [((0, 0, 0, 0), 0), ((0, 1, -1, 0), 5), ((0, 1, -1, 1), 0), ((0, 1, -1, 1), 3), ((0, 1, 0, 0), 2), ((0, 1, 0, 1), 0), ((0, 2, -1, 1), 1), ((1, 1, 0, 0), 3), ((1, 1, 0, 0), 4)],
    [((0, 0, 0, 0), 0), ((0, 1, -1, 0), 5), ((0, 1, -1, 1), 1), ((0, 1, 0, 0), 2), ((1, 1, -1, 1), 3), ((1, 1, 0, 0), 5), ((1, 1, 0, 1), 3), ((1, 1, 1, 0), 4), ((1, 2, 0, 0), 5)],
    [((0, 0, 0, 0), 0), ((0, 1, -1, 0), 5), ((0, 1, -1, 1), 1), ((0, 1, 0, 0), 2), ((1, 1, -1, 0), 3), ((1, 1, -1, 0), 4), ((1, 1, -1, 0), 5), ((1, 1, 0, 0), 3), ((1, 2, -1, 0), 5)],
    [((0, 0, -1, 0), 0), ((0, 0, -1, 0), 1), ((0, 0, -1, 0), 3), ((0, 1, -1, 0), 2), ((1, 0, -1, 0), 3), ((1, 1, -1, 0), 3), ((1, 1, -1, 0), 4), ((1, 1, 0, 0), 3), ((1, 2, -1, 0), 5)],
    [((0, 0, -1, 0), 0), ((0, 0, -1, 0), 1), ((0, 0, -1, 0), 3), ((0, 1, -1, 0), 2), ((1, 0, -1, 0), 3), ((1, 1, -1, 0), 5), ((1, 1, -1, 1), 3), ((1, 1, 0, 0), 3), ((1, 1, 0, 0), 4)],
    [((0, 0, 0, 0), 2), ((0, 0, 0, 0), 4), ((0, 0, 0, 1), 0), ((0, 1, -1, 0), 5), ((0, 1, -1, 1), 1), ((1, 0, 0, 0), 4), ((1, 1, -1, 1), 3), ((1, 1, 0, 0), 3), ((1, 1, 0, 0), 4)]]
  | 3 => [
    [((-2, 0, 0, 0), 0), ((-2, 0, 0, 0), 1), ((-2, 0, 0, 0), 3), ((-2, 0, 1, 0), 2), ((-2, 0, 1, 0), 4), ((-2, 1, 0, -1), 2), ((-2, 1, 0, -1), 5)],
    [((-2, 0, 1, 0), 0), ((-2, 0, 1, 0), 2), ((-2, 0, 1, 0), 4), ((-2, 1, 0, -1), 2), ((-2, 1, 0, -1), 5), ((-2, 1, 0, 0), 1), ((-1, 0, 0, 0), 3)],
    [((-2, 0, 1, 1), 0), ((-2, 1, 0, -1), 2), ((-2, 1, 0, -1), 5), ((-2, 1, 0, 0), 1), ((-2, 1, 1, 0), 2), ((-1, 0, 0, 0), 3), ((-1, 0, 1, 0), 4)],
    [((-2, 0, 1, 0), 0), ((-2, 0, 1, 0), 2), ((-2, 0, 1, 0), 4), ((-2, 1, 0, -1), 1), ((-2, 1, 1, -1), 2), ((-1, 0, 0, 0), 3), ((-1, 1, 0, -1), 5)],
    [((-2, 0, 1, 1), 0), ((-2, 1, 0, -1), 1), ((-2, 1, 1, -1), 2), ((-2, 1, 1, 0), 2), ((-1, 0, 0, 0), 3), ((-1, 0, 1, 0), 4), ((-1, 1, 0, -1), 5)],
    [((-2, 0, 0, 0), 0), ((-2, 0, 0, 0), 1), ((-2, 0, 0, 0), 3), ((-2, 0, 1, 0), 0), ((-2, 0, 1, 1), 0), ((-2, 1, 0, -1), 2), ((-2, 1, 0, -1), 5), ((-2, 1, 1, 0), 2), ((-1, 0, 1, 0), 4)],
    [((-2, 0, 0, 0), 0), ((-2, 0, 0, 0), 1), ((-2, 0, 0, 0), 3), ((-2, 0, 1, 0), 2), ((-2, 0, 1, 0), 4), ((-2, 1, 0, -1), 1), ((-2, 1, 0, 0), 1), ((-2, 1, 1, -1), 2), ((-1, 1, 0, -1), 5)],
    [((-2, 0, 0, -1), 3), ((-2, 0, 0, -1), 4), ((-2, 0, 0, -1), 5), ((-2, 0, 0, 0), 0), ((-2, 0, 0, 0), 1), ((-2, 0, 1, -1), 4), ((-2, 0, 1, 0), 2), ((-2, 0, 1, 0), 4), ((-2, 1, 0, -1), 2)],
    [((-2, 0, 0, 0), 0), ((-2, 0, 0, 0), 1), ((-2, 0, 0, 0), 4), ((-2, 0, 0, 0), 5), ((-2, 0, 0, 1), 3), ((-2, 0, 1, 0), 2), ((-2, 1, 0, -1), 2), ((-2, 1, 0, -1), 5), ((-2, 1, 0, 0), 5)],
    [((-2, 0, 0, 0), 0), ((-2, 0, 0, 0), 2), ((-2, 0, 0, 0), 4), ((-2, 0, 0, 1), 1), ((-2, 0, 0, 1), 3), ((-2, 1, 0, -1), 2), ((-2, 1, 0, -1), 5), ((-2, 1, 0, 0), 5), ((-1, 0, 0, 0), 5)],
    [((-2, 0, 0, 0), 0), ((-2, 0, 0, 0), 2), ((-2, 0, 0, 0), 3), ((-2, 0, 0, 0), 5), ((-2, 0, 0, 1), 1), ((-2, 0, 1, 0), 4), ((-2, 1, 0, -1), 2), ((-2, 1, 0, -1), 5), ((-1, 0, 0, 0), 5)],
    [((-2, 0, 1, 1), 0), ((-2, 1, 0, -1), 2), ((-2, 1, 0, -1), 5), ((-2, 1, 0, 0), 2), ((-2, 1, 0, 0), 5), ((-2, 1, 0, 1), 1), ((-1, 0, 0, 0), 3), ((-1, 0, 1, 0), 4), ((-1, 1, 0, 0), 5)],
    [((-2, 0, 1, -1), 0), ((-2, 0, 1, -1), 2), ((-2, 0, 1, -1), 4), ((-2, 0, 1, 0), 2), ((-2, 0, 1, 0), 4), ((-2, 1, 0, -1), 1), ((-1, 0, 0, 0), 3), ((-1, 0, 1, -1), 4), ((-1, 1, 0, -1), 5)],
    [((-2, 0, 1, 1), 0), ((-2, 1, 0, -1), 2), ((-2, 1, 0, -1), 5), ((-2, 1, 0, 0), 2), ((-2, 1, 0, 0), 5), ((-2, 1, 0, 1), 1), ((-1, 0, 0, 0), 4), ((-1, 0, 0, 0), 5), ((-1, 0, 0, 1), 3)],
    [((-2, 0, 0, 1), 0), ((-2, 0, 0, 1), 1), ((-2, 0, 0, 1), 3), ((-2, 1, 0, -1), 2), ((-2, 1, 0, -1), 5), ((-2, 1, 0, 0), 2), ((-2, 1, 0, 0), 5), ((-1, 0, 0, 0), 4), ((-1, 0, 0, 0), 5)],
    [((-2, 0, 1, 1), 0), ((-2, 1, 0, -1), 2), ((-2, 1, 0, -1), 5), ((-2, 1, 0, 0), 1), ((-2, 1, 1, 0), 2), ((-1, 0, 0, 0), 4), ((-1, 0, 0, 0), 5), ((-1, 0, 0, 1), 3), ((-1, 1, 0, 0), 5)],
    [((-2, 0, 1, 1), 0), ((-2, 1, 0, -1), 1), ((-2, 1, 1, -1), 2), ((-2, 1, 1, 0), 2), ((-1, 0, 0, 0), 4), ((-1, 0, 0, 0), 5), ((-1, 0, 0, 1), 3), ((-1, 1, 0, -1), 5), ((-1, 1, 0, 0), 5)],
    [((-2, 0, 0, -1), 0), ((-2, 0, 0, -1), 1), ((-2, 0, 0, -1), 3), ((-2, 0, 1, -1), 2), ((-2, 0, 1, -1), 4), ((-2, 0, 1, 0), 2), ((-2, 0, 1, 0), 4), ((-1, 0, 0, -1), 4), ((-1, 0, 0, -1), 5)],
    [((-2, 0, 0, -1), 0), ((-2, 0, 0, -1), 2), ((-2, 0, 0, -1), 4), ((-2, 0, 0, 0), 1), ((-2, 0, 0, 0), 3), ((-2, 0, 1, 0), 2), ((-2, 0, 1, 0), 4), ((-2, 1, 0, -1), 5), ((-1, 0, 0, -1), 4)],
    [((-2, 0, 0, -1), 0), ((-2, 0, 0, -1), 2), ((-2, 0, 0, -1), 3), ((-2, 0, 0, -1), 5), ((-2, 0, 0, 0), 1), ((-2, 0, 1, -1), 4), ((-2, 0, 1, 0), 2), ((-2, 0, 1, 0), 4), ((-1, 0, 0, -1), 4)],
    [((-2, 0, 1, -1), 0), ((-2, 0, 1, -1), 2), ((-2, 0, 1, -1), 4), ((-2, 0, 1, 0), 2), ((-2, 0, 1, 0), 4), ((-2, 1, 0, -1), 1), ((-1, 0, 0, -1), 3), ((-1, 0, 0, -1), 4), ((-1, 0, 0, -1), 5)],
    [((-2, 0, 1, 0), 0), ((-2, 0, 1, 0), 2), ((-2, 0, 1, 0), 4), ((-2, 1, 0, -1), 1), ((-2, 1, 1, -1), 2), ((-1, 0, 0, -1), 3), ((-1, 0, 0, -1), 4), ((-1, 0, 0, -1), 5), ((-1, 0, 1, -1), 4)],
    [((-2, 0, 1, 1), 0), ((-2, 1, 0, -1), 1), ((-2, 1, 1, -1), 2), ((-2, 1, 1, 0), 2), ((-1, 0, 0, -1), 3), ((-1, 0, 0, -1), 4), ((-1, 0, 0, -1), 5), ((-1, 0, 1, -1), 4), ((-1, 0, 1, 0), 4)]]
  | 4 => [
    [((-1, 0, 0, 0), 0), ((-1, 1, -1, 0), 1), ((-1, 1, -1, 0), 2), ((-1, 1, -1, 0), 3), ((-1, 1, -1, 0), 4), ((-1, 1, 0, -1), 4), ((-1, 2, -1, -1), 5)],
    [((-1, 0, 0, 0), 0), ((-1, 1, -1, -1), 3), ((-1, 1, -1, -1), 4), ((-1, 1, -1, -1), 5), ((-1, 1, -1, 0), 1), ((-1, 1, -1, 0), 2), ((-1, 1, -1, 0), 4)],
    [((-1, 0, 0, 0), 0), ((-1, 1, -1, 0), 0), ((-1, 1, -1, 0), 2), ((-1, 1, -1, 0), 4), ((-1, 1, 0, -1), 4), ((-1, 1, 0, 0), 0), ((-1, 2, -1, -1), 5), ((-1, 2, -1, 0), 1), ((0, 1, -1, 0), 3)],
    [((-1, 0, 0, 0), 0), ((-1, 1, -1, 1), 0), ((-1, 1, 0, -1), 4), ((-1, 1, 0, 0), 0), ((-1, 2, -1, -1), 5), ((-1, 2, -1, 0), 1), ((-1, 2, -1, 0), 2), ((0, 1, -1, 0), 3), ((0, 1, -1, 0), 4)],
    [((-1, 0, 0, 0), 0), ((-1, 1, -1, 0), 0), ((-1, 1, -1, 0), 1), ((-1, 1, -1, 0), 3), ((-1, 1, -1, 1), 0), ((-1, 1, 0, -1), 4), ((-1, 2, -1, -1), 5), ((-1, 2, -1, 0), 2), ((0, 1, -1, 0), 4)],
    [((-1, 0, 0, 0), 0), ((-1, 1, -1, -1), 3), ((-1, 1, -1, -1), 4), ((-1, 1, -1, -1), 5), ((-1, 1, -1, 0), 0), ((-1, 1, -1, 0), 1), ((-1, 1, -1, 1), 0), ((-1, 2, -1, 0), 2), ((0, 1, -1, 0), 4)],
    [((-1, 0, 0, 0), 0), ((-1, 1, -1, 0), 1), ((-1, 1, -1, 0), 2), ((-1, 1, -1, 0), 5), ((-1, 1, -1, 1), 3), ((-1, 1, 0, -1), 4), ((-1, 1, 0, 0), 4), ((-1, 2, -1, -1), 5), ((-1, 2, -1, 0), 5)],
    [((-1, 0, 0, 0), 0), ((-1, 1, -1, 1), 1), ((-1, 1, -1, 1), 3), ((-1, 1, 0, -1), 4), ((-1, 1, 0, 0), 2), ((-1, 1, 0, 0), 4), ((-1, 2, -1, -1), 5), ((-1, 2, -1, 0), 5), ((0, 1, -1, 0), 5)],
    [((-1, 0, 0, 0), 0), ((-1, 1, -1, 0), 3), ((-1, 1, -1, 0), 4), ((-1, 1, -1, 0), 5), ((-1, 1, -1, 1), 1), ((-1, 1, 0, -1), 4), ((-1, 1, 0, 0), 2), ((-1, 2, -1, -1), 5), ((0, 1, -1, 0), 5)],
    [((-1, 0, 0, 0), 0), ((-1, 1, -1, -1), 3), ((-1, 1, -1, -1), 4), ((-1, 1, -1, -1), 5), ((-1, 1, -1, 0), 4), ((-1, 1, -1, 0), 5), ((-1, 1, -1, 1), 1), ((-1, 1, 0, 0), 2), ((0, 1, -1, 0), 5)],
    [((-1, 0, 0, 0), 0), ((-1, 1, -1, -1), 1), ((-1, 1, -1, -1), 2), ((-1, 1, -1, -1), 3), ((-1, 1, -1, -1), 4), ((-1, 1, -1, 0), 2), ((-1, 1, -1, 0), 4), ((-1, 1, 0, -1), 2), ((0, 1, -1, -1), 5)],
    [((-1, 0, -1, 0), 0), ((-1, 0, -1, 0), 1), ((-1, 0, -1, 0), 3), ((-1, 1, -1, 0), 2), ((-1, 1, -1, 0), 3), ((-1, 1, -1, 0), 4), ((-1, 1, 0, -1), 4), ((-1, 2, -1, -1), 5), ((0, 0, -1, 0), 3)],
    [((-1, 0, -1, 0), 0), ((-1, 0, -1, 0), 1), ((-1, 0, -1, 0), 3), ((-1, 1, -1, -1), 3), ((-1, 1, -1, -1), 4), ((-1, 1, -1, -1), 5), ((-1, 1, -1, 0), 2), ((-1, 1, -1, 0), 4), ((0, 0, -1, 0), 3)]]
  | 5 => [
    [((-1, 0, 0, 0), 0), ((-1, 0, 0, 0), 4), ((-1, 0, 0, 0), 5), ((-1, 0, 0, 1), 3), ((-1, 1, -1, 0), 1), ((-1, 1, -1, 0), 2), ((-1, 1, -1, 0), 5)],
    [((-1, 0, 0, 0), 0), ((-1, 0, 0, 0), 3), ((-1, 0, 1, 0), 4), ((-1, 1, -1, 0), 1), ((-1, 1, -1, 0), 2), ((-1, 1, -1, 0), 5), ((-1, 1, 0, 0), 5)],
    [((-1, 0, 0, 0), 0), ((-1, 0, 0, 0), 4), ((-1, 0, 0, 0), 5), ((-1, 0, 0, 1), 3), ((-1, 1, -1, 1), 1), ((-1, 1, 0, 0), 2), ((0, 1, -1, 0), 5)],
    [((-1, 0, 0, 0), 0), ((-1, 0, 0, 0), 3), ((-1, 0, 1, 0), 4), ((-1, 1, -1, 1), 1), ((-1, 1, 0, 0), 2), ((-1, 1, 0, 0), 5), ((0, 1, -1, 0), 5)],
    [((-1, 0, 0, 0), 2), ((-1, 0, 0, 0), 5), ((-1, 0, 0, 1), 0), ((-1, 0, 0, 1), 3), ((-1, 1, -1, 1), 1), ((0, 0, 0, 0), 4), ((0, 1, -1, 0), 5)],
    [((-1, 0, 0, 0), 0), ((-1, 0, 0, 0), 3), ((-1, 0, 1, 0), 4), ((-1, 1, -1, 1), 1), ((-1, 1, 0, 0), 1), ((-1, 1, 0, 1), 1), ((-1, 1, 1, 0), 2), ((0, 1, -1, 0), 5), ((0, 1, 0, 0), 5)],
    [((-1, 0, -1, 0), 3), ((-1, 0, -1, 0), 4), ((-1, 0, -1, 0), 5), ((-1, 0, -1, 1), 3), ((-1, 0, 0, 0), 0), ((-1, 0, 0, 0), 5), ((-1, 0, 0, 1), 3), ((-1, 1, -1, 0), 1), ((-1, 1, -1, 0), 2)],
    [((-1, 0, 0, 0), 1), ((-1, 0, 1, 0), 0), ((-1, 0, 1, 0), 4), ((-1, 1, -1, 0), 1), ((-1, 1, -1, 0), 2), ((-1, 1, -1, 0), 5), ((-1, 1, 0, 0), 1), ((-1, 1, 0, 0), 5), ((0, 0, 0, 0), 3)],
    [((-1, 0, 0, 0), 1), ((-1, 0, 1, 0), 0), ((-1, 0, 1, 0), 4), ((-1, 1, -1, 1), 1), ((-1, 1, 0, 0), 1), ((-1, 1, 0, 0), 2), ((-1, 1, 0, 0), 5), ((0, 0, 0, 0), 3), ((0, 1, -1, 0), 5)],
    [((-1, 0, 0, 0), 1), ((-1, 0, 1, 0), 0), ((-1, 0, 1, 0), 4), ((-1, 1, -1, 1), 1), ((-1, 1, 0, 1), 1), ((-1, 1, 1, 0), 2), ((0, 0, 0, 0), 3), ((0, 1, -1, 0), 5), ((0, 1, 0, 0), 5)],
    [((-1, 0, 0, 0), 1), ((-1, 0, 1, 0), 2), ((-1, 0, 1, 1), 0), ((-1, 1, -1, 1), 1), ((-1, 1, 0, 1), 1), ((0, 0, 0, 0), 3), ((0, 0, 1, 0), 4), ((0, 1, -1, 0), 5), ((0, 1, 0, 0), 5)],
    [((-1, 0, 0, 0), 1), ((-1, 0, 1, 0), 2), ((-1, 0, 1, 1), 0), ((-1, 1, -1, 1), 1), ((-1, 1, 0, 1), 1), ((0, 0, 0, 0), 4), ((0, 0, 0, 0), 5), ((0, 0, 0, 1), 3), ((0, 1, -1, 0), 5)],
    [((-1, 0, 0, 0), 1), ((-1, 0, 0, 1), 0), ((-1, 0, 0, 1), 1), ((-1, 0, 0, 1), 3), ((-1, 0, 1, 0), 2), ((-1, 1, -1, 1), 1), ((0, 0, 0, 0), 4), ((0, 0, 0, 0), 5), ((0, 1, -1, 0), 5)],
    [((-1, 0, -1, 0), 0), ((-1, 0, -1, 0), 1), ((-1, 0, -1, 0), 4), ((-1, 0, -1, 0), 5), ((-1, 0, -1, 1), 3), ((-1, 0, 0, 0), 5), ((-1, 0, 0, 1), 3), ((-1, 1, -1, 0), 2), ((0, 0, -1, 0), 3)],
    [((-1, 0, -1, 0), 0), ((-1, 0, -1, 0), 1), ((-1, 0, -1, 0), 3), ((-1, 0, 0, 0), 3), ((-1, 0, 1, 0), 4), ((-1, 1, -1, 0), 2), ((-1, 1, -1, 0), 5), ((-1, 1, 0, 0), 5), ((0, 0, -1, 0), 3)],
    [((-1, 0, -1, 0), 0), ((-1, 0, -1, 0), 1), ((-1, 0, -1, 0), 3), ((-1, 0, 0, 0), 4), ((-1, 0, 0, 0), 5), ((-1, 0, 0, 1), 3), ((-1, 1, -1, 0), 2), ((-1, 1, -1, 0), 5), ((0, 0, -1, 0), 3)],
    [((-1, 0, -1, 0), 1), ((-1, 0, -1, 0), 2), ((-1, 0, -1, 0), 5), ((-1, 0, -1, 1), 0), ((-1, 0, -1, 1), 3), ((-1, 0, 0, 0), 5), ((-1, 0, 0, 1), 3), ((0, 0, -1, 0), 3), ((0, 0, -1, 0), 4)],
    [((-1, 0, 0, 0), 2), ((-1, 0, 0, 0), 5), ((-1, 0, 0, 1), 0), ((-1, 0, 0, 1), 3), ((-1, 1, -1, 0), 1), ((-1, 1, -1, 0), 2), ((-1, 1, -1, 0), 5), ((-1, 1, 0, 0), 2), ((0, 0, 0, 0), 4)],
    [((-1, 0, 0, 0), 2), ((-1, 0, 0, 0), 3), ((-1, 0, 0, 0), 4), ((-1, 0, 0, 1), 0), ((-1, 0, 1, 0), 4), ((-1, 1, -1, 1), 1), ((-1, 1, 0, 0), 5), ((0, 0, 0, 0), 4), ((0, 1, -1, 0), 5)],
    [((-1, 0, 0, 0), 2), ((-1, 0, 0, 0), 5), ((-1, 0, 0, 1), 1), ((-1, 0, 1, 1), 0), ((-1, 1, -1, 1), 1), ((-1, 1, 0, 1), 1), ((0, 0, 0, 0), 4), ((0, 0, 0, 1), 3), ((0, 1, -1, 0), 5)],
    [((-1, 0, -1, 1), 0), ((-1, 0, -1, 1), 1), ((-1, 0, -1, 1), 3), ((-1, 0, 0, 0), 2), ((-1, 0, 0, 0), 5), ((-1, 0, 0, 1), 3), ((0, 0, -1, 1), 3), ((0, 0, 0, 0), 4), ((0, 1, -1, 0), 5)],
    [((-1, 0, -1, 1), 0), ((-1, 0, -1, 1), 1), ((-1, 0, -1, 1), 3), ((-1, 0, 0, 0), 2), ((-1, 0, 0, 0), 5), ((-1, 0, 0, 1), 3), ((0, 0, -1, 0), 3), ((0, 0, -1, 0), 4), ((0, 0, -1, 0), 5)],
    [((-1, 0, 0, 0), 2), ((-1, 0, 0, 0), 5), ((-1, 0, 0, 1), 0), ((-1, 0, 0, 1), 3), ((-1, 1, -1, 1), 1), ((0, 0, -1, 0), 3), ((0, 0, -1, 0), 4), ((0, 0, -1, 0), 5), ((0, 0, -1, 1), 3)]]

set_option maxRecDepth 100000 in
lemma rootsL_spec_0 : ∀ N ∈ rootsL 0, N.Nodup ∧ (N.length = 7 ∨ N.length = 9) := by decide +kernel
set_option maxRecDepth 100000 in
lemma rootsL_spec_1 : ∀ N ∈ rootsL 1, N.Nodup ∧ (N.length = 7 ∨ N.length = 9) := by decide +kernel
set_option maxRecDepth 100000 in
lemma rootsL_spec_2 : ∀ N ∈ rootsL 2, N.Nodup ∧ (N.length = 7 ∨ N.length = 9) := by decide +kernel
set_option maxRecDepth 100000 in
lemma rootsL_spec_3 : ∀ N ∈ rootsL 3, N.Nodup ∧ (N.length = 7 ∨ N.length = 9) := by decide +kernel
set_option maxRecDepth 100000 in
lemma rootsL_spec_4 : ∀ N ∈ rootsL 4, N.Nodup ∧ (N.length = 7 ∨ N.length = 9) := by decide +kernel
set_option maxRecDepth 100000 in
lemma rootsL_spec_5 : ∀ N ∈ rootsL 5, N.Nodup ∧ (N.length = 7 ∨ N.length = 9) := by decide +kernel

/-- Each root has distinct plaquettes, seven or nine of them. -/
theorem rootsL_spec : ∀ k : Fin 6, ∀ N ∈ rootsL k, N.Nodup ∧ (N.length = 7 ∨ N.length = 9) := by
  intro k
  fin_cases k
  · exact rootsL_spec_0
  · exact rootsL_spec_1
  · exact rootsL_spec_2
  · exact rootsL_spec_3
  · exact rootsL_spec_4
  · exact rootsL_spec_5

/-- Whether a list holds one of the roots of the plane. -/
def holdsRoot (k : Fin 6) (Q : List Face) : Bool := (rootsL k).any fun N => N.all fun g => inFaces g Q

/-- One step of the search. -/
lemma allClosed_step {A : List Link} {P : List Face} {u : Link} (hd : deficient A P = some u) (cap n : ℕ)
    (hcap : ¬ cap * (n + 1) < (uncov A P).length) :
    allClosed A cap (n + 1) P = (around u).flatMap fun f => if inFaces f P then [] else allClosed A cap n (f :: P) := by
  simp only [allClosed]
  rw [if_neg hcap, hd]

/-- **The certificate below `P`**: every list the search returns from `P`, to depth `n`, holds a root. -/
def Cert (k : Fin 6) (n : ℕ) (P : List Face) : Prop :=
  ∀ Q ∈ allClosed ((coarseLoop k).map Prod.fst) (capOf k) n P, holdsRoot k Q = true

instance (k : Fin 6) (n : ℕ) (P : List Face) : Decidable (Cert k n P) := by unfold Cert; infer_instance

/-- The certificate passes up one step of the search. -/
lemma cert_step (k : Fin 6) (n : ℕ) (P : List Face) (u : Link)
    (hd : deficient ((coarseLoop k).map Prod.fst) P = some u)
    (hcap : ¬ capOf k * (n + 1) < (uncov ((coarseLoop k).map Prod.fst) P).length)
    (h : ∀ f ∈ around u, inFaces f P = false → Cert k n (f :: P)) : Cert k (n + 1) P := by
  intro Q hQ
  rw [allClosed_step hd (capOf k) n hcap] at hQ
  obtain ⟨f, hf, hQf⟩ := List.mem_flatMap.mp hQ
  cases hin : inFaces f P
  · rw [hin] at hQf
    exact h f hf hin Q hQf
  · rw [hin] at hQf
    simp at hQf

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_0_0 : Cert 0 8 [((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_0_1 : Cert 0 8 [((0, -1, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_0_2 : Cert 0 8 [((0, 0, 0, 0), 1)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_0_3 : Cert 0 8 [((0, 0, -1, 0), 1)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_0_4 : Cert 0 8 [((0, 0, 0, 0), 2)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_0_5 : Cert 0 8 [((0, 0, 0, -1), 2)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_0 : Cert 0 9 [] := by
  refine cert_step 0 8 [] (((0, 0, 0, 0), 0) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((0, 0, 0, 0), 0) : Link) = [((0, 0, 0, 0), 0), ((0, -1, 0, 0), 0), ((0, 0, 0, 0), 1), ((0, 0, -1, 0), 1), ((0, 0, 0, 0), 2), ((0, 0, 0, -1), 2)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_0_0
  · exact cert_0_1
  · exact cert_0_2
  · exact cert_0_3
  · exact cert_0_4
  · exact cert_0_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_1_0_0 : Cert 1 7 [((0, 1, 0, 0), 0), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_1_0_2_1 : Cert 1 6 [((-1, 1, 0, 0), 1), ((0, 1, 0, 0), 1), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_1_0_2_2 : Cert 1 6 [((0, 1, 0, 0), 3), ((0, 1, 0, 0), 1), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_1_0_2_3 : Cert 1 6 [((0, 0, 0, 0), 3), ((0, 1, 0, 0), 1), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_1_0_2_4 : Cert 1 6 [((0, 1, 0, 0), 5), ((0, 1, 0, 0), 1), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_1_0_2_5 : Cert 1 6 [((0, 1, 0, -1), 5), ((0, 1, 0, 0), 1), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_1_0_2 : Cert 1 7 [((0, 1, 0, 0), 1), ((0, 0, 0, 0), 0)] := by
  refine cert_step 1 6 [((0, 1, 0, 0), 1), ((0, 0, 0, 0), 0)] (((0, 1, 0, 0), 2) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((0, 1, 0, 0), 2) : Link) = [((0, 1, 0, 0), 1), ((-1, 1, 0, 0), 1), ((0, 1, 0, 0), 3), ((0, 0, 0, 0), 3), ((0, 1, 0, 0), 5), ((0, 1, 0, -1), 5)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hin (by decide)
  · exact cert_1_0_2_1
  · exact cert_1_0_2_2
  · exact cert_1_0_2_3
  · exact cert_1_0_2_4
  · exact cert_1_0_2_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_1_0_3 : Cert 1 7 [((0, 1, -1, 0), 1), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_1_0_4 : Cert 1 7 [((0, 1, 0, 0), 2), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_1_0_5 : Cert 1 7 [((0, 1, 0, -1), 2), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_1_0 : Cert 1 8 [((0, 0, 0, 0), 0)] := by
  refine cert_step 1 7 [((0, 0, 0, 0), 0)] (((0, 1, 0, 0), 0) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((0, 1, 0, 0), 0) : Link) = [((0, 1, 0, 0), 0), ((0, 0, 0, 0), 0), ((0, 1, 0, 0), 1), ((0, 1, -1, 0), 1), ((0, 1, 0, 0), 2), ((0, 1, 0, -1), 2)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_1_0_0
  · exact absurd hin (by decide)
  · exact cert_1_0_2
  · exact cert_1_0_3
  · exact cert_1_0_4
  · exact cert_1_0_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_1_1_1 : Cert 1 7 [((0, -2, 0, 0), 0), ((0, -1, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_1_1_2 : Cert 1 7 [((0, -1, 0, 0), 1), ((0, -1, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_1_1_3 : Cert 1 7 [((0, -1, -1, 0), 1), ((0, -1, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_1_1_4 : Cert 1 7 [((0, -1, 0, 0), 2), ((0, -1, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_1_1_5 : Cert 1 7 [((0, -1, 0, -1), 2), ((0, -1, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_1_1 : Cert 1 8 [((0, -1, 0, 0), 0)] := by
  refine cert_step 1 7 [((0, -1, 0, 0), 0)] (((0, -1, 0, 0), 0) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((0, -1, 0, 0), 0) : Link) = [((0, -1, 0, 0), 0), ((0, -2, 0, 0), 0), ((0, -1, 0, 0), 1), ((0, -1, -1, 0), 1), ((0, -1, 0, 0), 2), ((0, -1, 0, -1), 2)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hin (by decide)
  · exact cert_1_1_1
  · exact cert_1_1_2
  · exact cert_1_1_3
  · exact cert_1_1_4
  · exact cert_1_1_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_1_2_0 : Cert 1 7 [((1, 0, 0, 0), 1), ((0, 0, 0, 0), 1)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_1_2_2_0 : Cert 1 6 [((1, 0, 1, 0), 0), ((1, 0, 0, 0), 3), ((0, 0, 0, 0), 1)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_1_2_2_1 : Cert 1 6 [((0, 0, 1, 0), 0), ((1, 0, 0, 0), 3), ((0, 0, 0, 0), 1)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_1_2_2_2 : Cert 1 6 [((1, 0, 1, 0), 3), ((1, 0, 0, 0), 3), ((0, 0, 0, 0), 1)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_1_2_2_4 : Cert 1 6 [((1, 0, 1, 0), 4), ((1, 0, 0, 0), 3), ((0, 0, 0, 0), 1)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_1_2_2_5 : Cert 1 6 [((1, 0, 1, -1), 4), ((1, 0, 0, 0), 3), ((0, 0, 0, 0), 1)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_1_2_2 : Cert 1 7 [((1, 0, 0, 0), 3), ((0, 0, 0, 0), 1)] := by
  refine cert_step 1 6 [((1, 0, 0, 0), 3), ((0, 0, 0, 0), 1)] (((1, 0, 1, 0), 1) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((1, 0, 1, 0), 1) : Link) = [((1, 0, 1, 0), 0), ((0, 0, 1, 0), 0), ((1, 0, 1, 0), 3), ((1, 0, 0, 0), 3), ((1, 0, 1, 0), 4), ((1, 0, 1, -1), 4)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_1_2_2_0
  · exact cert_1_2_2_1
  · exact cert_1_2_2_2
  · exact absurd hin (by decide)
  · exact cert_1_2_2_4
  · exact cert_1_2_2_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_1_2_3 : Cert 1 7 [((1, -1, 0, 0), 3), ((0, 0, 0, 0), 1)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_1_2_4 : Cert 1 7 [((1, 0, 0, 0), 5), ((0, 0, 0, 0), 1)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_1_2_5 : Cert 1 7 [((1, 0, 0, -1), 5), ((0, 0, 0, 0), 1)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_1_2 : Cert 1 8 [((0, 0, 0, 0), 1)] := by
  refine cert_step 1 7 [((0, 0, 0, 0), 1)] (((1, 0, 0, 0), 2) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((1, 0, 0, 0), 2) : Link) = [((1, 0, 0, 0), 1), ((0, 0, 0, 0), 1), ((1, 0, 0, 0), 3), ((1, -1, 0, 0), 3), ((1, 0, 0, 0), 5), ((1, 0, 0, -1), 5)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_1_2_0
  · exact absurd hin (by decide)
  · exact cert_1_2_2
  · exact cert_1_2_3
  · exact cert_1_2_4
  · exact cert_1_2_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_1_3_0 : Cert 1 7 [((0, 0, -1, 0), 0), ((0, 0, -1, 0), 1)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_1_3_1 : Cert 1 7 [((0, -1, -1, 0), 0), ((0, 0, -1, 0), 1)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_1_3_3 : Cert 1 7 [((0, 0, -2, 0), 1), ((0, 0, -1, 0), 1)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_1_3_4 : Cert 1 7 [((0, 0, -1, 0), 2), ((0, 0, -1, 0), 1)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_1_3_5 : Cert 1 7 [((0, 0, -1, -1), 2), ((0, 0, -1, 0), 1)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_1_3 : Cert 1 8 [((0, 0, -1, 0), 1)] := by
  refine cert_step 1 7 [((0, 0, -1, 0), 1)] (((0, 0, -1, 0), 0) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((0, 0, -1, 0), 0) : Link) = [((0, 0, -1, 0), 0), ((0, -1, -1, 0), 0), ((0, 0, -1, 0), 1), ((0, 0, -2, 0), 1), ((0, 0, -1, 0), 2), ((0, 0, -1, -1), 2)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_1_3_0
  · exact cert_1_3_1
  · exact absurd hin (by decide)
  · exact cert_1_3_3
  · exact cert_1_3_4
  · exact cert_1_3_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_1_4_0 : Cert 1 7 [((1, 0, 0, 0), 2), ((0, 0, 0, 0), 2)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_1_4_2 : Cert 1 7 [((1, 0, 0, 0), 4), ((0, 0, 0, 0), 2)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_1_4_3 : Cert 1 7 [((1, -1, 0, 0), 4), ((0, 0, 0, 0), 2)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_1_4_4 : Cert 1 7 [((1, 0, 0, 0), 5), ((0, 0, 0, 0), 2)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_1_4_5 : Cert 1 7 [((1, 0, -1, 0), 5), ((0, 0, 0, 0), 2)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_1_4 : Cert 1 8 [((0, 0, 0, 0), 2)] := by
  refine cert_step 1 7 [((0, 0, 0, 0), 2)] (((1, 0, 0, 0), 3) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((1, 0, 0, 0), 3) : Link) = [((1, 0, 0, 0), 2), ((0, 0, 0, 0), 2), ((1, 0, 0, 0), 4), ((1, -1, 0, 0), 4), ((1, 0, 0, 0), 5), ((1, 0, -1, 0), 5)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_1_4_0
  · exact absurd hin (by decide)
  · exact cert_1_4_2
  · exact cert_1_4_3
  · exact cert_1_4_4
  · exact cert_1_4_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_1_5_0 : Cert 1 7 [((0, 0, 0, -1), 0), ((0, 0, 0, -1), 2)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_1_5_1 : Cert 1 7 [((0, -1, 0, -1), 0), ((0, 0, 0, -1), 2)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_1_5_2 : Cert 1 7 [((0, 0, 0, -1), 1), ((0, 0, 0, -1), 2)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_1_5_3 : Cert 1 7 [((0, 0, -1, -1), 1), ((0, 0, 0, -1), 2)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_1_5_5 : Cert 1 7 [((0, 0, 0, -2), 2), ((0, 0, 0, -1), 2)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_1_5 : Cert 1 8 [((0, 0, 0, -1), 2)] := by
  refine cert_step 1 7 [((0, 0, 0, -1), 2)] (((0, 0, 0, -1), 0) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((0, 0, 0, -1), 0) : Link) = [((0, 0, 0, -1), 0), ((0, -1, 0, -1), 0), ((0, 0, 0, -1), 1), ((0, 0, -1, -1), 1), ((0, 0, 0, -1), 2), ((0, 0, 0, -2), 2)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_1_5_0
  · exact cert_1_5_1
  · exact cert_1_5_2
  · exact cert_1_5_3
  · exact absurd hin (by decide)
  · exact cert_1_5_5

set_option maxRecDepth 100000 in
lemma cert_1 : Cert 1 9 [] := by
  refine cert_step 1 8 [] (((0, 0, 0, 0), 0) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((0, 0, 0, 0), 0) : Link) = [((0, 0, 0, 0), 0), ((0, -1, 0, 0), 0), ((0, 0, 0, 0), 1), ((0, 0, -1, 0), 1), ((0, 0, 0, 0), 2), ((0, 0, 0, -1), 2)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_1_0
  · exact cert_1_1
  · exact cert_1_2
  · exact cert_1_3
  · exact cert_1_4
  · exact cert_1_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_0_0_0 : Cert 2 6 [((1, 1, 0, 0), 0), ((0, 1, 0, 0), 0), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_0_0_2_0 : Cert 2 5 [((0, 2, 0, 0), 0), ((1, 1, 0, 0), 3), ((0, 1, 0, 0), 0), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_0_0_2_2 : Cert 2 5 [((0, 2, 0, 0), 1), ((1, 1, 0, 0), 3), ((0, 1, 0, 0), 0), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_0_0_2_3 : Cert 2 5 [((0, 2, -1, 0), 1), ((1, 1, 0, 0), 3), ((0, 1, 0, 0), 0), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_0_0_2_4 : Cert 2 5 [((0, 2, 0, 0), 2), ((1, 1, 0, 0), 3), ((0, 1, 0, 0), 0), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_0_0_2_5 : Cert 2 5 [((0, 2, 0, -1), 2), ((1, 1, 0, 0), 3), ((0, 1, 0, 0), 0), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_2_0_0_2 : Cert 2 6 [((1, 1, 0, 0), 3), ((0, 1, 0, 0), 0), ((0, 0, 0, 0), 0)] := by
  refine cert_step 2 5 [((1, 1, 0, 0), 3), ((0, 1, 0, 0), 0), ((0, 0, 0, 0), 0)] (((0, 2, 0, 0), 0) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((0, 2, 0, 0), 0) : Link) = [((0, 2, 0, 0), 0), ((0, 1, 0, 0), 0), ((0, 2, 0, 0), 1), ((0, 2, -1, 0), 1), ((0, 2, 0, 0), 2), ((0, 2, 0, -1), 2)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_2_0_0_2_0
  · exact absurd hin (by decide)
  · exact cert_2_0_0_2_2
  · exact cert_2_0_0_2_3
  · exact cert_2_0_0_2_4
  · exact cert_2_0_0_2_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_0_0_3 : Cert 2 6 [((1, 1, -1, 0), 3), ((0, 1, 0, 0), 0), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_0_0_4 : Cert 2 6 [((1, 1, 0, 0), 4), ((0, 1, 0, 0), 0), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_0_0_5 : Cert 2 6 [((1, 1, 0, -1), 4), ((0, 1, 0, 0), 0), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_2_0_0 : Cert 2 7 [((0, 1, 0, 0), 0), ((0, 0, 0, 0), 0)] := by
  refine cert_step 2 6 [((0, 1, 0, 0), 0), ((0, 0, 0, 0), 0)] (((1, 1, 0, 0), 1) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((1, 1, 0, 0), 1) : Link) = [((1, 1, 0, 0), 0), ((0, 1, 0, 0), 0), ((1, 1, 0, 0), 3), ((1, 1, -1, 0), 3), ((1, 1, 0, 0), 4), ((1, 1, 0, -1), 4)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_2_0_0_0
  · exact absurd hin (by decide)
  · exact cert_2_0_0_2
  · exact cert_2_0_0_3
  · exact cert_2_0_0_4
  · exact cert_2_0_0_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_0_2_0 : Cert 2 6 [((0, 1, 1, 0), 0), ((0, 1, 0, 0), 1), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_0_2_1 : Cert 2 6 [((0, 0, 1, 0), 0), ((0, 1, 0, 0), 1), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_0_2_2 : Cert 2 6 [((0, 1, 1, 0), 1), ((0, 1, 0, 0), 1), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_0_2_4 : Cert 2 6 [((0, 1, 1, 0), 2), ((0, 1, 0, 0), 1), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_0_2_5 : Cert 2 6 [((0, 1, 1, -1), 2), ((0, 1, 0, 0), 1), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_2_0_2 : Cert 2 7 [((0, 1, 0, 0), 1), ((0, 0, 0, 0), 0)] := by
  refine cert_step 2 6 [((0, 1, 0, 0), 1), ((0, 0, 0, 0), 0)] (((0, 1, 1, 0), 0) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((0, 1, 1, 0), 0) : Link) = [((0, 1, 1, 0), 0), ((0, 0, 1, 0), 0), ((0, 1, 1, 0), 1), ((0, 1, 0, 0), 1), ((0, 1, 1, 0), 2), ((0, 1, 1, -1), 2)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_2_0_2_0
  · exact cert_2_0_2_1
  · exact cert_2_0_2_2
  · exact absurd hin (by decide)
  · exact cert_2_0_2_4
  · exact cert_2_0_2_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_0_3_0 : Cert 2 6 [((0, 1, -1, 0), 0), ((0, 1, -1, 0), 1), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_0_3_1 : Cert 2 6 [((0, 0, -1, 0), 0), ((0, 1, -1, 0), 1), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_0_3_3 : Cert 2 6 [((0, 1, -2, 0), 1), ((0, 1, -1, 0), 1), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_0_3_4_0 : Cert 2 5 [((1, 1, -1, 0), 2), ((0, 1, -1, 0), 2), ((0, 1, -1, 0), 1), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_0_3_4_2 : Cert 2 5 [((1, 1, -1, 0), 4), ((0, 1, -1, 0), 2), ((0, 1, -1, 0), 1), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_0_3_4_3 : Cert 2 5 [((1, 0, -1, 0), 4), ((0, 1, -1, 0), 2), ((0, 1, -1, 0), 1), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_0_3_4_4 : Cert 2 5 [((1, 1, -1, 0), 5), ((0, 1, -1, 0), 2), ((0, 1, -1, 0), 1), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_0_3_4_5 : Cert 2 5 [((1, 1, -2, 0), 5), ((0, 1, -1, 0), 2), ((0, 1, -1, 0), 1), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_2_0_3_4 : Cert 2 6 [((0, 1, -1, 0), 2), ((0, 1, -1, 0), 1), ((0, 0, 0, 0), 0)] := by
  refine cert_step 2 5 [((0, 1, -1, 0), 2), ((0, 1, -1, 0), 1), ((0, 0, 0, 0), 0)] (((1, 1, -1, 0), 3) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((1, 1, -1, 0), 3) : Link) = [((1, 1, -1, 0), 2), ((0, 1, -1, 0), 2), ((1, 1, -1, 0), 4), ((1, 0, -1, 0), 4), ((1, 1, -1, 0), 5), ((1, 1, -2, 0), 5)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_2_0_3_4_0
  · exact absurd hin (by decide)
  · exact cert_2_0_3_4_2
  · exact cert_2_0_3_4_3
  · exact cert_2_0_3_4_4
  · exact cert_2_0_3_4_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_0_3_5 : Cert 2 6 [((0, 1, -1, -1), 2), ((0, 1, -1, 0), 1), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_2_0_3 : Cert 2 7 [((0, 1, -1, 0), 1), ((0, 0, 0, 0), 0)] := by
  refine cert_step 2 6 [((0, 1, -1, 0), 1), ((0, 0, 0, 0), 0)] (((0, 1, -1, 0), 0) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((0, 1, -1, 0), 0) : Link) = [((0, 1, -1, 0), 0), ((0, 0, -1, 0), 0), ((0, 1, -1, 0), 1), ((0, 1, -2, 0), 1), ((0, 1, -1, 0), 2), ((0, 1, -1, -1), 2)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_2_0_3_0
  · exact cert_2_0_3_1
  · exact absurd hin (by decide)
  · exact cert_2_0_3_3
  · exact cert_2_0_3_4
  · exact cert_2_0_3_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_0_4_0 : Cert 2 6 [((1, 1, 0, 0), 2), ((0, 1, 0, 0), 2), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_0_4_2 : Cert 2 6 [((1, 1, 0, 0), 4), ((0, 1, 0, 0), 2), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_0_4_3 : Cert 2 6 [((1, 0, 0, 0), 4), ((0, 1, 0, 0), 2), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_0_4_4 : Cert 2 6 [((1, 1, 0, 0), 5), ((0, 1, 0, 0), 2), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_0_4_5 : Cert 2 6 [((1, 1, -1, 0), 5), ((0, 1, 0, 0), 2), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_2_0_4 : Cert 2 7 [((0, 1, 0, 0), 2), ((0, 0, 0, 0), 0)] := by
  refine cert_step 2 6 [((0, 1, 0, 0), 2), ((0, 0, 0, 0), 0)] (((1, 1, 0, 0), 3) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((1, 1, 0, 0), 3) : Link) = [((1, 1, 0, 0), 2), ((0, 1, 0, 0), 2), ((1, 1, 0, 0), 4), ((1, 0, 0, 0), 4), ((1, 1, 0, 0), 5), ((1, 1, -1, 0), 5)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_2_0_4_0
  · exact absurd hin (by decide)
  · exact cert_2_0_4_2
  · exact cert_2_0_4_3
  · exact cert_2_0_4_4
  · exact cert_2_0_4_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_0_5_0 : Cert 2 6 [((0, 1, 0, -1), 0), ((0, 1, 0, -1), 2), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_0_5_1 : Cert 2 6 [((0, 0, 0, -1), 0), ((0, 1, 0, -1), 2), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_0_5_2 : Cert 2 6 [((0, 1, 0, -1), 1), ((0, 1, 0, -1), 2), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_0_5_3 : Cert 2 6 [((0, 1, -1, -1), 1), ((0, 1, 0, -1), 2), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_0_5_5 : Cert 2 6 [((0, 1, 0, -2), 2), ((0, 1, 0, -1), 2), ((0, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_2_0_5 : Cert 2 7 [((0, 1, 0, -1), 2), ((0, 0, 0, 0), 0)] := by
  refine cert_step 2 6 [((0, 1, 0, -1), 2), ((0, 0, 0, 0), 0)] (((0, 1, 0, -1), 0) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((0, 1, 0, -1), 0) : Link) = [((0, 1, 0, -1), 0), ((0, 0, 0, -1), 0), ((0, 1, 0, -1), 1), ((0, 1, -1, -1), 1), ((0, 1, 0, -1), 2), ((0, 1, 0, -2), 2)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_2_0_5_0
  · exact cert_2_0_5_1
  · exact cert_2_0_5_2
  · exact cert_2_0_5_3
  · exact absurd hin (by decide)
  · exact cert_2_0_5_5

set_option maxRecDepth 100000 in
lemma cert_2_0 : Cert 2 8 [((0, 0, 0, 0), 0)] := by
  refine cert_step 2 7 [((0, 0, 0, 0), 0)] (((0, 1, 0, 0), 0) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((0, 1, 0, 0), 0) : Link) = [((0, 1, 0, 0), 0), ((0, 0, 0, 0), 0), ((0, 1, 0, 0), 1), ((0, 1, -1, 0), 1), ((0, 1, 0, 0), 2), ((0, 1, 0, -1), 2)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_2_0_0
  · exact absurd hin (by decide)
  · exact cert_2_0_2
  · exact cert_2_0_3
  · exact cert_2_0_4
  · exact cert_2_0_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_1_1 : Cert 2 7 [((0, -2, 0, 0), 0), ((0, -1, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_1_2 : Cert 2 7 [((0, -1, 0, 0), 1), ((0, -1, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_1_3 : Cert 2 7 [((0, -1, -1, 0), 1), ((0, -1, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_1_4 : Cert 2 7 [((0, -1, 0, 0), 2), ((0, -1, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_1_5 : Cert 2 7 [((0, -1, 0, -1), 2), ((0, -1, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_2_1 : Cert 2 8 [((0, -1, 0, 0), 0)] := by
  refine cert_step 2 7 [((0, -1, 0, 0), 0)] (((0, -1, 0, 0), 0) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((0, -1, 0, 0), 0) : Link) = [((0, -1, 0, 0), 0), ((0, -2, 0, 0), 0), ((0, -1, 0, 0), 1), ((0, -1, -1, 0), 1), ((0, -1, 0, 0), 2), ((0, -1, 0, -1), 2)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hin (by decide)
  · exact cert_2_1_1
  · exact cert_2_1_2
  · exact cert_2_1_3
  · exact cert_2_1_4
  · exact cert_2_1_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_2_0 : Cert 2 7 [((1, 0, 0, 0), 1), ((0, 0, 0, 0), 1)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_2_2_0 : Cert 2 6 [((1, 0, 1, 0), 0), ((1, 0, 0, 0), 3), ((0, 0, 0, 0), 1)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_2_2_1 : Cert 2 6 [((0, 0, 1, 0), 0), ((1, 0, 0, 0), 3), ((0, 0, 0, 0), 1)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_2_2_2 : Cert 2 6 [((1, 0, 1, 0), 3), ((1, 0, 0, 0), 3), ((0, 0, 0, 0), 1)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_2_2_4 : Cert 2 6 [((1, 0, 1, 0), 4), ((1, 0, 0, 0), 3), ((0, 0, 0, 0), 1)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_2_2_5 : Cert 2 6 [((1, 0, 1, -1), 4), ((1, 0, 0, 0), 3), ((0, 0, 0, 0), 1)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_2_2_2 : Cert 2 7 [((1, 0, 0, 0), 3), ((0, 0, 0, 0), 1)] := by
  refine cert_step 2 6 [((1, 0, 0, 0), 3), ((0, 0, 0, 0), 1)] (((1, 0, 1, 0), 1) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((1, 0, 1, 0), 1) : Link) = [((1, 0, 1, 0), 0), ((0, 0, 1, 0), 0), ((1, 0, 1, 0), 3), ((1, 0, 0, 0), 3), ((1, 0, 1, 0), 4), ((1, 0, 1, -1), 4)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_2_2_2_0
  · exact cert_2_2_2_1
  · exact cert_2_2_2_2
  · exact absurd hin (by decide)
  · exact cert_2_2_2_4
  · exact cert_2_2_2_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_2_3 : Cert 2 7 [((1, -1, 0, 0), 3), ((0, 0, 0, 0), 1)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_2_4 : Cert 2 7 [((1, 0, 0, 0), 5), ((0, 0, 0, 0), 1)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_2_5 : Cert 2 7 [((1, 0, 0, -1), 5), ((0, 0, 0, 0), 1)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_2_2 : Cert 2 8 [((0, 0, 0, 0), 1)] := by
  refine cert_step 2 7 [((0, 0, 0, 0), 1)] (((1, 0, 0, 0), 2) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((1, 0, 0, 0), 2) : Link) = [((1, 0, 0, 0), 1), ((0, 0, 0, 0), 1), ((1, 0, 0, 0), 3), ((1, -1, 0, 0), 3), ((1, 0, 0, 0), 5), ((1, 0, 0, -1), 5)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_2_2_0
  · exact absurd hin (by decide)
  · exact cert_2_2_2
  · exact cert_2_2_3
  · exact cert_2_2_4
  · exact cert_2_2_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_3_0 : Cert 2 7 [((0, 0, -1, 0), 0), ((0, 0, -1, 0), 1)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_3_1 : Cert 2 7 [((0, -1, -1, 0), 0), ((0, 0, -1, 0), 1)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_3_3 : Cert 2 7 [((0, 0, -2, 0), 1), ((0, 0, -1, 0), 1)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_3_4 : Cert 2 7 [((0, 0, -1, 0), 2), ((0, 0, -1, 0), 1)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_3_5 : Cert 2 7 [((0, 0, -1, -1), 2), ((0, 0, -1, 0), 1)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_2_3 : Cert 2 8 [((0, 0, -1, 0), 1)] := by
  refine cert_step 2 7 [((0, 0, -1, 0), 1)] (((0, 0, -1, 0), 0) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((0, 0, -1, 0), 0) : Link) = [((0, 0, -1, 0), 0), ((0, -1, -1, 0), 0), ((0, 0, -1, 0), 1), ((0, 0, -2, 0), 1), ((0, 0, -1, 0), 2), ((0, 0, -1, -1), 2)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_2_3_0
  · exact cert_2_3_1
  · exact absurd hin (by decide)
  · exact cert_2_3_3
  · exact cert_2_3_4
  · exact cert_2_3_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_4_0 : Cert 2 7 [((1, 0, 0, 0), 2), ((0, 0, 0, 0), 2)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_4_2_0 : Cert 2 6 [((1, 1, 0, 0), 2), ((1, 0, 0, 0), 4), ((0, 0, 0, 0), 2)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_4_2_1 : Cert 2 6 [((0, 1, 0, 0), 2), ((1, 0, 0, 0), 4), ((0, 0, 0, 0), 2)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_4_2_2 : Cert 2 6 [((1, 1, 0, 0), 4), ((1, 0, 0, 0), 4), ((0, 0, 0, 0), 2)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_4_2_4 : Cert 2 6 [((1, 1, 0, 0), 5), ((1, 0, 0, 0), 4), ((0, 0, 0, 0), 2)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_4_2_5 : Cert 2 6 [((1, 1, -1, 0), 5), ((1, 0, 0, 0), 4), ((0, 0, 0, 0), 2)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_2_4_2 : Cert 2 7 [((1, 0, 0, 0), 4), ((0, 0, 0, 0), 2)] := by
  refine cert_step 2 6 [((1, 0, 0, 0), 4), ((0, 0, 0, 0), 2)] (((1, 1, 0, 0), 3) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((1, 1, 0, 0), 3) : Link) = [((1, 1, 0, 0), 2), ((0, 1, 0, 0), 2), ((1, 1, 0, 0), 4), ((1, 0, 0, 0), 4), ((1, 1, 0, 0), 5), ((1, 1, -1, 0), 5)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_2_4_2_0
  · exact cert_2_4_2_1
  · exact cert_2_4_2_2
  · exact absurd hin (by decide)
  · exact cert_2_4_2_4
  · exact cert_2_4_2_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_4_3 : Cert 2 7 [((1, -1, 0, 0), 4), ((0, 0, 0, 0), 2)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_4_4 : Cert 2 7 [((1, 0, 0, 0), 5), ((0, 0, 0, 0), 2)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_4_5 : Cert 2 7 [((1, 0, -1, 0), 5), ((0, 0, 0, 0), 2)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_2_4 : Cert 2 8 [((0, 0, 0, 0), 2)] := by
  refine cert_step 2 7 [((0, 0, 0, 0), 2)] (((1, 0, 0, 0), 3) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((1, 0, 0, 0), 3) : Link) = [((1, 0, 0, 0), 2), ((0, 0, 0, 0), 2), ((1, 0, 0, 0), 4), ((1, -1, 0, 0), 4), ((1, 0, 0, 0), 5), ((1, 0, -1, 0), 5)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_2_4_0
  · exact absurd hin (by decide)
  · exact cert_2_4_2
  · exact cert_2_4_3
  · exact cert_2_4_4
  · exact cert_2_4_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_5_0 : Cert 2 7 [((0, 0, 0, -1), 0), ((0, 0, 0, -1), 2)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_5_1 : Cert 2 7 [((0, -1, 0, -1), 0), ((0, 0, 0, -1), 2)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_5_2 : Cert 2 7 [((0, 0, 0, -1), 1), ((0, 0, 0, -1), 2)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_5_3 : Cert 2 7 [((0, 0, -1, -1), 1), ((0, 0, 0, -1), 2)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_2_5_5 : Cert 2 7 [((0, 0, 0, -2), 2), ((0, 0, 0, -1), 2)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_2_5 : Cert 2 8 [((0, 0, 0, -1), 2)] := by
  refine cert_step 2 7 [((0, 0, 0, -1), 2)] (((0, 0, 0, -1), 0) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((0, 0, 0, -1), 0) : Link) = [((0, 0, 0, -1), 0), ((0, -1, 0, -1), 0), ((0, 0, 0, -1), 1), ((0, 0, -1, -1), 1), ((0, 0, 0, -1), 2), ((0, 0, 0, -2), 2)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_2_5_0
  · exact cert_2_5_1
  · exact cert_2_5_2
  · exact cert_2_5_3
  · exact absurd hin (by decide)
  · exact cert_2_5_5

set_option maxRecDepth 100000 in
lemma cert_2 : Cert 2 9 [] := by
  refine cert_step 2 8 [] (((0, 0, 0, 0), 0) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((0, 0, 0, 0), 0) : Link) = [((0, 0, 0, 0), 0), ((0, -1, 0, 0), 0), ((0, 0, 0, 0), 1), ((0, 0, -1, 0), 1), ((0, 0, 0, 0), 2), ((0, 0, 0, -1), 2)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_2_0
  · exact cert_2_1
  · exact cert_2_2
  · exact cert_2_3
  · exact cert_2_4
  · exact cert_2_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_3_0 : Cert 3 8 [((-1, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_3_1_1 : Cert 3 7 [((-2, -1, 0, 0), 0), ((-2, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_3_1_2 : Cert 3 7 [((-2, 0, 0, 0), 1), ((-2, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_3_1_3 : Cert 3 7 [((-2, 0, -1, 0), 1), ((-2, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_3_1_4 : Cert 3 7 [((-2, 0, 0, 0), 2), ((-2, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_3_1_5 : Cert 3 7 [((-2, 0, 0, -1), 2), ((-2, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_3_1 : Cert 3 8 [((-2, 0, 0, 0), 0)] := by
  refine cert_step 3 7 [((-2, 0, 0, 0), 0)] (((-2, 0, 0, 0), 0) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((-2, 0, 0, 0), 0) : Link) = [((-2, 0, 0, 0), 0), ((-2, -1, 0, 0), 0), ((-2, 0, 0, 0), 1), ((-2, 0, -1, 0), 1), ((-2, 0, 0, 0), 2), ((-2, 0, 0, -1), 2)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hin (by decide)
  · exact cert_3_1_1
  · exact cert_3_1_2
  · exact cert_3_1_3
  · exact cert_3_1_4
  · exact cert_3_1_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_3_2_0 : Cert 3 7 [((-1, 1, 0, 0), 1), ((-1, 0, 0, 0), 3)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_3_2_1 : Cert 3 7 [((-2, 1, 0, 0), 1), ((-1, 0, 0, 0), 3)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_3_2_2 : Cert 3 7 [((-1, 1, 0, 0), 3), ((-1, 0, 0, 0), 3)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_3_2_4 : Cert 3 7 [((-1, 1, 0, 0), 5), ((-1, 0, 0, 0), 3)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_3_2_5 : Cert 3 7 [((-1, 1, 0, -1), 5), ((-1, 0, 0, 0), 3)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_3_2 : Cert 3 8 [((-1, 0, 0, 0), 3)] := by
  refine cert_step 3 7 [((-1, 0, 0, 0), 3)] (((-1, 1, 0, 0), 2) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((-1, 1, 0, 0), 2) : Link) = [((-1, 1, 0, 0), 1), ((-2, 1, 0, 0), 1), ((-1, 1, 0, 0), 3), ((-1, 0, 0, 0), 3), ((-1, 1, 0, 0), 5), ((-1, 1, 0, -1), 5)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_3_2_0
  · exact cert_3_2_1
  · exact cert_3_2_2
  · exact absurd hin (by decide)
  · exact cert_3_2_4
  · exact cert_3_2_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_3_3 : Cert 3 8 [((-1, 0, -1, 0), 3)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_3_4 : Cert 3 8 [((-1, 0, 0, 0), 4)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_3_5_0 : Cert 3 7 [((-1, 0, 0, -1), 0), ((-1, 0, 0, -1), 4)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_3_5_1 : Cert 3 7 [((-2, 0, 0, -1), 0), ((-1, 0, 0, -1), 4)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_3_5_2 : Cert 3 7 [((-1, 0, 0, -1), 3), ((-1, 0, 0, -1), 4)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_3_5_3 : Cert 3 7 [((-1, 0, -1, -1), 3), ((-1, 0, 0, -1), 4)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_3_5_5 : Cert 3 7 [((-1, 0, 0, -2), 4), ((-1, 0, 0, -1), 4)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_3_5 : Cert 3 8 [((-1, 0, 0, -1), 4)] := by
  refine cert_step 3 7 [((-1, 0, 0, -1), 4)] (((-1, 0, 0, -1), 1) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((-1, 0, 0, -1), 1) : Link) = [((-1, 0, 0, -1), 0), ((-2, 0, 0, -1), 0), ((-1, 0, 0, -1), 3), ((-1, 0, -1, -1), 3), ((-1, 0, 0, -1), 4), ((-1, 0, 0, -2), 4)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_3_5_0
  · exact cert_3_5_1
  · exact cert_3_5_2
  · exact cert_3_5_3
  · exact absurd hin (by decide)
  · exact cert_3_5_5

set_option maxRecDepth 100000 in
lemma cert_3 : Cert 3 9 [] := by
  refine cert_step 3 8 [] (((-1, 0, 0, 0), 1) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((-1, 0, 0, 0), 1) : Link) = [((-1, 0, 0, 0), 0), ((-2, 0, 0, 0), 0), ((-1, 0, 0, 0), 3), ((-1, 0, -1, 0), 3), ((-1, 0, 0, 0), 4), ((-1, 0, 0, -1), 4)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_3_0
  · exact cert_3_1
  · exact cert_3_2
  · exact cert_3_3
  · exact cert_3_4
  · exact cert_3_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_0_0_0 : Cert 4 6 [((0, 1, 0, 0), 0), ((-1, 1, 0, 0), 0), ((-1, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_0_0_2 : Cert 4 6 [((0, 1, 0, 0), 3), ((-1, 1, 0, 0), 0), ((-1, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_0_0_3 : Cert 4 6 [((0, 1, -1, 0), 3), ((-1, 1, 0, 0), 0), ((-1, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_0_0_4 : Cert 4 6 [((0, 1, 0, 0), 4), ((-1, 1, 0, 0), 0), ((-1, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_0_0_5 : Cert 4 6 [((0, 1, 0, -1), 4), ((-1, 1, 0, 0), 0), ((-1, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_4_0_0 : Cert 4 7 [((-1, 1, 0, 0), 0), ((-1, 0, 0, 0), 0)] := by
  refine cert_step 4 6 [((-1, 1, 0, 0), 0), ((-1, 0, 0, 0), 0)] (((0, 1, 0, 0), 1) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((0, 1, 0, 0), 1) : Link) = [((0, 1, 0, 0), 0), ((-1, 1, 0, 0), 0), ((0, 1, 0, 0), 3), ((0, 1, -1, 0), 3), ((0, 1, 0, 0), 4), ((0, 1, 0, -1), 4)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_4_0_0_0
  · exact absurd hin (by decide)
  · exact cert_4_0_0_2
  · exact cert_4_0_0_3
  · exact cert_4_0_0_4
  · exact cert_4_0_0_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_0_2_0 : Cert 4 6 [((0, 1, 0, 0), 1), ((-1, 1, 0, 0), 1), ((-1, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_0_2_2 : Cert 4 6 [((0, 1, 0, 0), 3), ((-1, 1, 0, 0), 1), ((-1, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_0_2_3 : Cert 4 6 [((0, 0, 0, 0), 3), ((-1, 1, 0, 0), 1), ((-1, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_0_2_4 : Cert 4 6 [((0, 1, 0, 0), 5), ((-1, 1, 0, 0), 1), ((-1, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_0_2_5 : Cert 4 6 [((0, 1, 0, -1), 5), ((-1, 1, 0, 0), 1), ((-1, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_4_0_2 : Cert 4 7 [((-1, 1, 0, 0), 1), ((-1, 0, 0, 0), 0)] := by
  refine cert_step 4 6 [((-1, 1, 0, 0), 1), ((-1, 0, 0, 0), 0)] (((0, 1, 0, 0), 2) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((0, 1, 0, 0), 2) : Link) = [((0, 1, 0, 0), 1), ((-1, 1, 0, 0), 1), ((0, 1, 0, 0), 3), ((0, 0, 0, 0), 3), ((0, 1, 0, 0), 5), ((0, 1, 0, -1), 5)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_4_0_2_0
  · exact absurd hin (by decide)
  · exact cert_4_0_2_2
  · exact cert_4_0_2_3
  · exact cert_4_0_2_4
  · exact cert_4_0_2_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_0_3_0 : Cert 4 6 [((-1, 1, -1, 0), 0), ((-1, 1, -1, 0), 1), ((-1, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_0_3_1 : Cert 4 6 [((-1, 0, -1, 0), 0), ((-1, 1, -1, 0), 1), ((-1, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_0_3_3 : Cert 4 6 [((-1, 1, -2, 0), 1), ((-1, 1, -1, 0), 1), ((-1, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_0_3_4_1 : Cert 4 5 [((-2, 1, -1, 0), 2), ((-1, 1, -1, 0), 2), ((-1, 1, -1, 0), 1), ((-1, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_0_3_4_2 : Cert 4 5 [((-1, 1, -1, 0), 4), ((-1, 1, -1, 0), 2), ((-1, 1, -1, 0), 1), ((-1, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_0_3_4_3 : Cert 4 5 [((-1, 0, -1, 0), 4), ((-1, 1, -1, 0), 2), ((-1, 1, -1, 0), 1), ((-1, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_0_3_4_4 : Cert 4 5 [((-1, 1, -1, 0), 5), ((-1, 1, -1, 0), 2), ((-1, 1, -1, 0), 1), ((-1, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_0_3_4_5 : Cert 4 5 [((-1, 1, -2, 0), 5), ((-1, 1, -1, 0), 2), ((-1, 1, -1, 0), 1), ((-1, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_4_0_3_4 : Cert 4 6 [((-1, 1, -1, 0), 2), ((-1, 1, -1, 0), 1), ((-1, 0, 0, 0), 0)] := by
  refine cert_step 4 5 [((-1, 1, -1, 0), 2), ((-1, 1, -1, 0), 1), ((-1, 0, 0, 0), 0)] (((-1, 1, -1, 0), 3) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((-1, 1, -1, 0), 3) : Link) = [((-1, 1, -1, 0), 2), ((-2, 1, -1, 0), 2), ((-1, 1, -1, 0), 4), ((-1, 0, -1, 0), 4), ((-1, 1, -1, 0), 5), ((-1, 1, -2, 0), 5)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hin (by decide)
  · exact cert_4_0_3_4_1
  · exact cert_4_0_3_4_2
  · exact cert_4_0_3_4_3
  · exact cert_4_0_3_4_4
  · exact cert_4_0_3_4_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_0_3_5 : Cert 4 6 [((-1, 1, -1, -1), 2), ((-1, 1, -1, 0), 1), ((-1, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_4_0_3 : Cert 4 7 [((-1, 1, -1, 0), 1), ((-1, 0, 0, 0), 0)] := by
  refine cert_step 4 6 [((-1, 1, -1, 0), 1), ((-1, 0, 0, 0), 0)] (((-1, 1, -1, 0), 0) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((-1, 1, -1, 0), 0) : Link) = [((-1, 1, -1, 0), 0), ((-1, 0, -1, 0), 0), ((-1, 1, -1, 0), 1), ((-1, 1, -2, 0), 1), ((-1, 1, -1, 0), 2), ((-1, 1, -1, -1), 2)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_4_0_3_0
  · exact cert_4_0_3_1
  · exact absurd hin (by decide)
  · exact cert_4_0_3_3
  · exact cert_4_0_3_4
  · exact cert_4_0_3_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_0_4_0 : Cert 4 6 [((0, 1, 0, 0), 2), ((-1, 1, 0, 0), 2), ((-1, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_0_4_2 : Cert 4 6 [((0, 1, 0, 0), 4), ((-1, 1, 0, 0), 2), ((-1, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_0_4_3 : Cert 4 6 [((0, 0, 0, 0), 4), ((-1, 1, 0, 0), 2), ((-1, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_0_4_4 : Cert 4 6 [((0, 1, 0, 0), 5), ((-1, 1, 0, 0), 2), ((-1, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_0_4_5 : Cert 4 6 [((0, 1, -1, 0), 5), ((-1, 1, 0, 0), 2), ((-1, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_4_0_4 : Cert 4 7 [((-1, 1, 0, 0), 2), ((-1, 0, 0, 0), 0)] := by
  refine cert_step 4 6 [((-1, 1, 0, 0), 2), ((-1, 0, 0, 0), 0)] (((0, 1, 0, 0), 3) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((0, 1, 0, 0), 3) : Link) = [((0, 1, 0, 0), 2), ((-1, 1, 0, 0), 2), ((0, 1, 0, 0), 4), ((0, 0, 0, 0), 4), ((0, 1, 0, 0), 5), ((0, 1, -1, 0), 5)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_4_0_4_0
  · exact absurd hin (by decide)
  · exact cert_4_0_4_2
  · exact cert_4_0_4_3
  · exact cert_4_0_4_4
  · exact cert_4_0_4_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_0_5_0 : Cert 4 6 [((-1, 1, 0, -1), 0), ((-1, 1, 0, -1), 2), ((-1, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_0_5_1 : Cert 4 6 [((-1, 0, 0, -1), 0), ((-1, 1, 0, -1), 2), ((-1, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_0_5_2 : Cert 4 6 [((-1, 1, 0, -1), 1), ((-1, 1, 0, -1), 2), ((-1, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_0_5_3 : Cert 4 6 [((-1, 1, -1, -1), 1), ((-1, 1, 0, -1), 2), ((-1, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_0_5_5 : Cert 4 6 [((-1, 1, 0, -2), 2), ((-1, 1, 0, -1), 2), ((-1, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_4_0_5 : Cert 4 7 [((-1, 1, 0, -1), 2), ((-1, 0, 0, 0), 0)] := by
  refine cert_step 4 6 [((-1, 1, 0, -1), 2), ((-1, 0, 0, 0), 0)] (((-1, 1, 0, -1), 0) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((-1, 1, 0, -1), 0) : Link) = [((-1, 1, 0, -1), 0), ((-1, 0, 0, -1), 0), ((-1, 1, 0, -1), 1), ((-1, 1, -1, -1), 1), ((-1, 1, 0, -1), 2), ((-1, 1, 0, -2), 2)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_4_0_5_0
  · exact cert_4_0_5_1
  · exact cert_4_0_5_2
  · exact cert_4_0_5_3
  · exact absurd hin (by decide)
  · exact cert_4_0_5_5

set_option maxRecDepth 100000 in
lemma cert_4_0 : Cert 4 8 [((-1, 0, 0, 0), 0)] := by
  refine cert_step 4 7 [((-1, 0, 0, 0), 0)] (((-1, 1, 0, 0), 0) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((-1, 1, 0, 0), 0) : Link) = [((-1, 1, 0, 0), 0), ((-1, 0, 0, 0), 0), ((-1, 1, 0, 0), 1), ((-1, 1, -1, 0), 1), ((-1, 1, 0, 0), 2), ((-1, 1, 0, -1), 2)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_4_0_0
  · exact absurd hin (by decide)
  · exact cert_4_0_2
  · exact cert_4_0_3
  · exact cert_4_0_4
  · exact cert_4_0_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_1_1 : Cert 4 7 [((-1, -2, 0, 0), 0), ((-1, -1, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_1_2 : Cert 4 7 [((-1, -1, 0, 0), 1), ((-1, -1, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_1_3 : Cert 4 7 [((-1, -1, -1, 0), 1), ((-1, -1, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_1_4 : Cert 4 7 [((-1, -1, 0, 0), 2), ((-1, -1, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_1_5 : Cert 4 7 [((-1, -1, 0, -1), 2), ((-1, -1, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_4_1 : Cert 4 8 [((-1, -1, 0, 0), 0)] := by
  refine cert_step 4 7 [((-1, -1, 0, 0), 0)] (((-1, -1, 0, 0), 0) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((-1, -1, 0, 0), 0) : Link) = [((-1, -1, 0, 0), 0), ((-1, -2, 0, 0), 0), ((-1, -1, 0, 0), 1), ((-1, -1, -1, 0), 1), ((-1, -1, 0, 0), 2), ((-1, -1, 0, -1), 2)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hin (by decide)
  · exact cert_4_1_1
  · exact cert_4_1_2
  · exact cert_4_1_3
  · exact cert_4_1_4
  · exact cert_4_1_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_2_0 : Cert 4 7 [((0, 0, 0, 0), 1), ((-1, 0, 0, 0), 1)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_2_2 : Cert 4 7 [((0, 0, 0, 0), 3), ((-1, 0, 0, 0), 1)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_2_3 : Cert 4 7 [((0, -1, 0, 0), 3), ((-1, 0, 0, 0), 1)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_2_4 : Cert 4 7 [((0, 0, 0, 0), 5), ((-1, 0, 0, 0), 1)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_2_5 : Cert 4 7 [((0, 0, 0, -1), 5), ((-1, 0, 0, 0), 1)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_4_2 : Cert 4 8 [((-1, 0, 0, 0), 1)] := by
  refine cert_step 4 7 [((-1, 0, 0, 0), 1)] (((0, 0, 0, 0), 2) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((0, 0, 0, 0), 2) : Link) = [((0, 0, 0, 0), 1), ((-1, 0, 0, 0), 1), ((0, 0, 0, 0), 3), ((0, -1, 0, 0), 3), ((0, 0, 0, 0), 5), ((0, 0, 0, -1), 5)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_4_2_0
  · exact absurd hin (by decide)
  · exact cert_4_2_2
  · exact cert_4_2_3
  · exact cert_4_2_4
  · exact cert_4_2_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_3_0 : Cert 4 7 [((-1, 0, -1, 0), 0), ((-1, 0, -1, 0), 1)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_3_1 : Cert 4 7 [((-1, -1, -1, 0), 0), ((-1, 0, -1, 0), 1)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_3_3 : Cert 4 7 [((-1, 0, -2, 0), 1), ((-1, 0, -1, 0), 1)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_3_4 : Cert 4 7 [((-1, 0, -1, 0), 2), ((-1, 0, -1, 0), 1)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_3_5 : Cert 4 7 [((-1, 0, -1, -1), 2), ((-1, 0, -1, 0), 1)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_4_3 : Cert 4 8 [((-1, 0, -1, 0), 1)] := by
  refine cert_step 4 7 [((-1, 0, -1, 0), 1)] (((-1, 0, -1, 0), 0) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((-1, 0, -1, 0), 0) : Link) = [((-1, 0, -1, 0), 0), ((-1, -1, -1, 0), 0), ((-1, 0, -1, 0), 1), ((-1, 0, -2, 0), 1), ((-1, 0, -1, 0), 2), ((-1, 0, -1, -1), 2)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_4_3_0
  · exact cert_4_3_1
  · exact absurd hin (by decide)
  · exact cert_4_3_3
  · exact cert_4_3_4
  · exact cert_4_3_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_4_0 : Cert 4 7 [((0, 0, 0, 0), 2), ((-1, 0, 0, 0), 2)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_4_2 : Cert 4 7 [((0, 0, 0, 0), 4), ((-1, 0, 0, 0), 2)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_4_3 : Cert 4 7 [((0, -1, 0, 0), 4), ((-1, 0, 0, 0), 2)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_4_4 : Cert 4 7 [((0, 0, 0, 0), 5), ((-1, 0, 0, 0), 2)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_4_5 : Cert 4 7 [((0, 0, -1, 0), 5), ((-1, 0, 0, 0), 2)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_4_4 : Cert 4 8 [((-1, 0, 0, 0), 2)] := by
  refine cert_step 4 7 [((-1, 0, 0, 0), 2)] (((0, 0, 0, 0), 3) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((0, 0, 0, 0), 3) : Link) = [((0, 0, 0, 0), 2), ((-1, 0, 0, 0), 2), ((0, 0, 0, 0), 4), ((0, -1, 0, 0), 4), ((0, 0, 0, 0), 5), ((0, 0, -1, 0), 5)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_4_4_0
  · exact absurd hin (by decide)
  · exact cert_4_4_2
  · exact cert_4_4_3
  · exact cert_4_4_4
  · exact cert_4_4_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_5_0 : Cert 4 7 [((-1, 0, 0, -1), 0), ((-1, 0, 0, -1), 2)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_5_1 : Cert 4 7 [((-1, -1, 0, -1), 0), ((-1, 0, 0, -1), 2)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_5_2 : Cert 4 7 [((-1, 0, 0, -1), 1), ((-1, 0, 0, -1), 2)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_5_3 : Cert 4 7 [((-1, 0, -1, -1), 1), ((-1, 0, 0, -1), 2)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_4_5_5 : Cert 4 7 [((-1, 0, 0, -2), 2), ((-1, 0, 0, -1), 2)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_4_5 : Cert 4 8 [((-1, 0, 0, -1), 2)] := by
  refine cert_step 4 7 [((-1, 0, 0, -1), 2)] (((-1, 0, 0, -1), 0) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((-1, 0, 0, -1), 0) : Link) = [((-1, 0, 0, -1), 0), ((-1, -1, 0, -1), 0), ((-1, 0, 0, -1), 1), ((-1, 0, -1, -1), 1), ((-1, 0, 0, -1), 2), ((-1, 0, 0, -2), 2)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_4_5_0
  · exact cert_4_5_1
  · exact cert_4_5_2
  · exact cert_4_5_3
  · exact absurd hin (by decide)
  · exact cert_4_5_5

set_option maxRecDepth 100000 in
lemma cert_4 : Cert 4 9 [] := by
  refine cert_step 4 8 [] (((-1, 0, 0, 0), 0) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((-1, 0, 0, 0), 0) : Link) = [((-1, 0, 0, 0), 0), ((-1, -1, 0, 0), 0), ((-1, 0, 0, 0), 1), ((-1, 0, -1, 0), 1), ((-1, 0, 0, 0), 2), ((-1, 0, 0, -1), 2)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_4_0
  · exact cert_4_1
  · exact cert_4_2
  · exact cert_4_3
  · exact cert_4_4
  · exact cert_4_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_5_0_0 : Cert 5 7 [((-1, 1, 0, 0), 0), ((-1, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_5_0_2 : Cert 5 7 [((-1, 1, 0, 0), 1), ((-1, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_5_0_3 : Cert 5 7 [((-1, 1, -1, 0), 1), ((-1, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_5_0_4 : Cert 5 7 [((-1, 1, 0, 0), 2), ((-1, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_5_0_5 : Cert 5 7 [((-1, 1, 0, -1), 2), ((-1, 0, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_5_0 : Cert 5 8 [((-1, 0, 0, 0), 0)] := by
  refine cert_step 5 7 [((-1, 0, 0, 0), 0)] (((-1, 1, 0, 0), 0) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((-1, 1, 0, 0), 0) : Link) = [((-1, 1, 0, 0), 0), ((-1, 0, 0, 0), 0), ((-1, 1, 0, 0), 1), ((-1, 1, -1, 0), 1), ((-1, 1, 0, 0), 2), ((-1, 1, 0, -1), 2)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_5_0_0
  · exact absurd hin (by decide)
  · exact cert_5_0_2
  · exact cert_5_0_3
  · exact cert_5_0_4
  · exact cert_5_0_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_5_1 : Cert 5 8 [((-1, -1, 0, 0), 0)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_5_2_0 : Cert 5 7 [((0, 0, 0, 0), 1), ((-1, 0, 0, 0), 1)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_5_2_2 : Cert 5 7 [((0, 0, 0, 0), 3), ((-1, 0, 0, 0), 1)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_5_2_3 : Cert 5 7 [((0, -1, 0, 0), 3), ((-1, 0, 0, 0), 1)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_5_2_4 : Cert 5 7 [((0, 0, 0, 0), 5), ((-1, 0, 0, 0), 1)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_5_2_5 : Cert 5 7 [((0, 0, 0, -1), 5), ((-1, 0, 0, 0), 1)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_5_2 : Cert 5 8 [((-1, 0, 0, 0), 1)] := by
  refine cert_step 5 7 [((-1, 0, 0, 0), 1)] (((0, 0, 0, 0), 2) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((0, 0, 0, 0), 2) : Link) = [((0, 0, 0, 0), 1), ((-1, 0, 0, 0), 1), ((0, 0, 0, 0), 3), ((0, -1, 0, 0), 3), ((0, 0, 0, 0), 5), ((0, 0, 0, -1), 5)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_5_2_0
  · exact absurd hin (by decide)
  · exact cert_5_2_2
  · exact cert_5_2_3
  · exact cert_5_2_4
  · exact cert_5_2_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_5_3 : Cert 5 8 [((-1, 0, -1, 0), 1)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_5_4_0 : Cert 5 7 [((0, 0, 0, 0), 2), ((-1, 0, 0, 0), 2)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_5_4_2 : Cert 5 7 [((0, 0, 0, 0), 4), ((-1, 0, 0, 0), 2)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_5_4_3 : Cert 5 7 [((0, -1, 0, 0), 4), ((-1, 0, 0, 0), 2)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_5_4_4 : Cert 5 7 [((0, 0, 0, 0), 5), ((-1, 0, 0, 0), 2)] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_5_4_5 : Cert 5 7 [((0, 0, -1, 0), 5), ((-1, 0, 0, 0), 2)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_5_4 : Cert 5 8 [((-1, 0, 0, 0), 2)] := by
  refine cert_step 5 7 [((-1, 0, 0, 0), 2)] (((0, 0, 0, 0), 3) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((0, 0, 0, 0), 3) : Link) = [((0, 0, 0, 0), 2), ((-1, 0, 0, 0), 2), ((0, 0, 0, 0), 4), ((0, -1, 0, 0), 4), ((0, 0, 0, 0), 5), ((0, 0, -1, 0), 5)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_5_4_0
  · exact absurd hin (by decide)
  · exact cert_5_4_2
  · exact cert_5_4_3
  · exact cert_5_4_4
  · exact cert_5_4_5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma cert_5_5 : Cert 5 8 [((-1, 0, 0, -1), 2)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_5 : Cert 5 9 [] := by
  refine cert_step 5 8 [] (((-1, 0, 0, 0), 0) : Link) (by decide) (by decide) ?_
  intro f hf hin
  have e : around (((-1, 0, 0, 0), 0) : Link) = [((-1, 0, 0, 0), 0), ((-1, -1, 0, 0), 0), ((-1, 0, 0, 0), 1), ((-1, 0, -1, 0), 1), ((-1, 0, 0, 0), 2), ((-1, 0, 0, -1), 2)] := by decide
  rw [e] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_5_0
  · exact cert_5_1
  · exact cert_5_2
  · exact cert_5_3
  · exact cert_5_4
  · exact cert_5_5

theorem cert : ∀ k : Fin 6, Cert k 9 [] := by
  intro k
  fin_cases k
  · exact cert_0
  · exact cert_1
  · exact cert_2
  · exact cert_3
  · exact cert_4
  · exact cert_5

/-- **Every set of at most nine plaquettes closed on the coarse loop holds one of the roots.** -/
theorem closed_holds_root (k : Fin 6) (C : Finset Face) (h : ClosedOn faceWord (coarseLoop k) C) (h9 : C.card ≤ 9) :
    ∃ N ∈ rootsL k, N.toFinset ⊆ C := by
  have hs := searched7 k
  obtain ⟨Q, hQ, hQC⟩ := allClosed_complete (coarseLoop_nodup k) hs.1 9 [] List.nodup_nil C (by simp) h.1 h.2
    (by simpa using h9)
  have hh := cert k Q hQ
  unfold holdsRoot at hh
  obtain ⟨N, hN, hNQ⟩ := List.any_eq_true.mp hh
  refine ⟨N, hN, fun g hg => hQC g (inFaces_iff.mp (List.all_eq_true.mp hNQ g (List.mem_toFinset.mp hg)))⟩

end YangMills.ClosedNine
