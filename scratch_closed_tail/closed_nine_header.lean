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
