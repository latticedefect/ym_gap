# The kernel checks of `LatticePlaquettes` and `E8Squares` (2026-11-23)

What it cost, so that the next check is sized from it.
* `Time1.lean`: the inner products of every root of `E₈` with the 240 (57,600 dot products, five counts) and one
  root's 126 orthogonal partners. About 30 s.
* `Time2.lean`: completeness of the roots over the box `[−2, 2]⁸` (390,625 vectors, built as a list) and all
  common neighbours in one declaration. The box overflowed the kernel's recursion; the second hit the elaborator's
  heartbeats. 14 min, failed.
* `Time3.lean`: the box as a nested check (no list), the common neighbours with a helper. Stopped after 54 min at
  10 GB: it held the folder's Lean lock.
* `Time4.lean`: all 30,240 ordered pairs, closure inside the neighbour list, one declaration. Killed by Lean's
  memory limit (30 GB) at 79 s: the kernel's reduction cache.
* `Time5.lean`: one theorem per root. 3 roots: 15 s, 9.7 GB; 12 roots: 44 s, 10.3 GB.
* `E8Squares` with all 240 per-root theorems in one module: 812 s, 26 GB, passed; then split in three
  (`E8SquaresKernel1`–`3`, 80 roots each) so that no module comes near the limit (`chain.out`).
