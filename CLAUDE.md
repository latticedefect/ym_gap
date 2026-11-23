# CLAUDE.md — ym_gap

Facts only. Written 2026-11-21, when ym_gap became its own repository.

- **What this is.** Additions to the OpenAI Yang–Mills Lean (submission of 2026-10-28), aiming at their existence
  statement with a mass gap: `YangMills.JointExistenceWithGap` (`YMGap/MassGap.lean`). The `sorry`s are in four files
  that `YMGap.lean` does not import:
  - `YMGap/Challenge.lean`: `YangMills.wordLossContraction`.
  - `YMGap/CubeSkeleton.lean`, the two open steps of the cube route: `periodDefect_connected` (line A's thermal
    input) and `a1gRung_connected` (`A1gRungAt`, the gap as one inequality on the cube-twisted partition functions
    `ZA` of `YMGap/CubeTwistTrace.lean`; the ratio on the cube-fixed block is a theorem from it, `YMGap/CubeA1g.lean`).
  - `YMGap/ProofPath.lean`, the path through the stiffness door: `referenceCells_connected`, `oneDoubling_connected`,
    `decorrelation_connected`, `componentsSectorDefects` (P4a, central component groups), `componentsNonCentral`
    (P4b, the others); Part II `weakAboveCusp_connected`; Part III
    `cornerClassInput`. The assembly to the terminal is proved. ProofPath imports `CubeSkeleton`.
  - `YMGap/IcosianEveryLevel.lean`: `weil_every_level`, `mass_every_level`, `trace_two_every_level`,
    `ico_trace_every_level`, `shadow_every_level`, `iwasawa_zero`.
- **This repository.** Split from `latticedefect/new-physics` on 2026-11-21 with `git subtree split --prefix=ym_gap`:
  236 commits, the last `f9a6d53`. Commit messages before the split name paths as `ym_gap/…`. Remote since 2026-11-22: `origin`,
  `github.com/latticedefect/ym_gap` (private, like `new-physics`), branch `master`. The old
  copy `new-physics/ym_gap` is still on disk and is not kept in step with this one.
- **The thesis is not part of this repository.** ym_gap work does not read `new-physics/thesis_final` and writes
  nothing there (Tom, 2026-11-21).
- **Read first, in this order.** `PLAN.md`, its first four sections: their proof point by point (P1–P9), what the
  record says the gap is (Γ1–Γ12), each track on its point of the proof, and **"The attack"**. Then
  `docs/OPENAI_SUBMISSION.md` (what their Lean proves and what is open), `dag/ROUTES.md` (routes, doors, computed
  status), `dag/INVENTORY.md` (every module by area), `dag/THEIR_LIBRARY.md` (their library indexed),
  `dag/THEIR_WIRING.md` (their proof as a graph).
- **Outside this repository, read-only.** The two Anthropic papers and their Lean are in `~/Developer/rh-lean`
  (`literature/papers/`, `intake/raw/plans_2026-11-16/modular_bootstrap/`, `hawking_page/`, `thesis_holonomy/`);
  `PLAN.md` §2 H and §2 I say how they are used. The assessment of their proof:
  `~/Developer/rh-lean/intake/raw/yangmills_ym/docs/assessment-1.pdf`.
- **When work lands.** Correct the line of `PLAN.md` it changes ("The attack" tables first), in the same commit.
- **Pin.** Lean 4.32.0, Mathlib `81a5d25` (theirs). Not rh-lean's pin (4.33.1); a file from rh-lean is adapted and
  its changes recorded in a `.pin.diff`.
- **Not ours, never edited.** `YM/`, the eleven top-level files of the submission, `OAI/`, `Definitions/`: byte for
  byte, hashes in `SPEC.sha256` and `OAI.sha256`. `shasum -a 256 -c SPEC.sha256 | grep -v ': OK$'` prints nothing.
- **Checking Lean.** One module at a time: `scripts/lean_check.sh YMGap/<M>.lean`; to let later files import it,
  `scripts/lean_check.sh -o YMGap/<M>.lean`. The script runs one check at a time and waits until 30% of memory is
  free. Its lock is `.lake/lean_check.lock` in this folder, so it does not wait for checks run in `new-physics/ym_gap`
  or in rh-lean. The Lean MCP (`lean-lsp`) gives diagnostics and goals; it refuses a file whose imports were
  compiled by `lake env lean -o` ("imports are out of date"), so test such a file with a scratch file through
  `scripts/lean_check.sh`. A whole `lake build YMGap` compiles their 9,467 modules first (about two and a half hours,
  41 GB): only on Tom's ask.
- **The graph is generated.** `python3 scripts/graph.py` reads the compiled project and writes `dag/`; no status is
  typed by hand. `dag/THEIR_LIBRARY.md` comes from `python3 scripts/their_library.py`, `dag/THEIR_WIRING.md` from
  `python3 scripts/their_wiring.py`.
- **A new module** gets, in the commit that adds it: its `import` in `YMGap.lean`, its area in `scripts/graph.py`
  (`AREAS`), a regenerated `dag/`. `dag/INVENTORY.md` §Checks lists what is missing.
- **Shared files.** `YMGap.lean`, `scripts/graph.py`, `PLAN.md`, `README.md` and `dag/` can be edited by several
  sessions at once. Commit only your own lines: when another session has uncommitted lines in such a file, stage
  HEAD's version plus your edit (`git hash-object -w --stdin`, then `git update-index --cacheinfo 100644,<hash>,<path>`)
  and commit without a pathspec; `git commit -- <path>` takes their lines too.
- **Where prose goes.** Results in prose: the sections of `README.md`. The record of a step: its commit message and
  the docstring of its module. Experiments: `scratch_<name>/` in this folder, with the script and its receipts.
- **Not used anywhere.** `RHClose/` is in no library of `lakefile.toml` and nothing outside it imports it.
