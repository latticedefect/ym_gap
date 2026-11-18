# CLAUDE.md — ym_gap

Facts only, in the manner of the repository's own `CLAUDE.md`. Written 2026-11-17.

- **What this is.** Additions to the OpenAI Yang–Mills Lean (submission of 2026-10-28), aiming at their existence
  statement with a mass gap: `YangMills.JointExistenceWithGap` (`YMGap/MassGap.lean`). One `sorry`:
  `YangMills.wordLossContraction` in `YMGap/Challenge.lean`, outside the default target.
- **Read first, in this order.** `PLAN.md`, its first four sections: their proof point by point (P1–P9), what the
  record says the gap is (Γ1–Γ12), each track on its point of the proof, and **"The attack"** (the two arenas, the
  connections that are theorems, three lines of attack, the facts still to settle, the order). Then
  `docs/OPENAI_SUBMISSION.md` (what their Lean proves and what is open), `dag/ROUTES.md` (the routes, the doors,
  computed status), `dag/INVENTORY.md` (every module by area), `dag/THEIR_LIBRARY.md` (their library indexed),
  `dag/THEIR_WIRING.md` (their own proof as a graph: what it uses, where their slice kernel sits, what ours touches).
- **Where things are.** The two Anthropic papers and their Lean: `PLAN.md` §2 H (bootstrap, certificates) and §2 I
  (Hawking–Page, letters and words); the papers and the Lean are in `~/Developer/rh-lean` (`literature/papers/`,
  `intake/raw/plans_2026-11-16/modular_bootstrap/`, `hawking_page/`, `thesis_holonomy/`), read-only from here. The
  thesis-side account: `thesis_final/09_strong_yangmills_qed_precision/OPENAI_YM_THESIS_MECHANISMS_2026-11-14.md`
  and `thesis_final/14_number_theory/chapter.md` §14.4. The assessment of their proof:
  `~/Developer/rh-lean/intake/raw/yangmills_ym/docs/assessment-1.pdf`.
- **When work lands.** Correct the line of `PLAN.md` it changes ("The attack" tables first), in the same commit.
- **Pin.** Lean 4.32.0, Mathlib `81a5d25` (theirs). Not rh-lean's pin (4.33.1); a file from rh-lean is adapted and
  its changes recorded in a `.pin.diff`.
- **Not ours, never edited.** `YM/`, the eleven top-level files of the submission, `OAI/`, `Definitions/`: byte for
  byte, hashes in `SPEC.sha256` and `OAI.sha256`. `shasum -a 256 -c SPEC.sha256 | grep -v ': OK$'` prints nothing.
- **Checking Lean.** One module at a time: `lake env lean YMGap/<M>.lean`; to let later files import it,
  `lake env lean -o .lake/build/lib/lean/YMGap/<M>.olean YMGap/<M>.lean`. The Lean MCP (`lean-lsp`) gives
  diagnostics and goals. A whole `lake build YMGap` compiles their 9,467 modules first (about two and a half hours,
  41 GB): only on Tom's ask.
- **The graph is generated.** `python3 scripts/graph.py` reads the compiled project and writes `dag/`; no status is
  typed by hand. `dag/THEIR_LIBRARY.md` comes from `python3 scripts/their_library.py`,
  `dag/THEIR_WIRING.md` from `python3 scripts/their_wiring.py`.
- **A new module** gets, in the commit that adds it: its `import` in `YMGap.lean`, its area in `scripts/graph.py`
  (`AREAS`), a regenerated `dag/`. `dag/INVENTORY.md` §Checks lists what is missing.
- **Where prose goes.** In this folder. Results in prose: the sections of `README.md`. The record of a step: its
  commit message and the docstring of its module. Experiments: `scratch_<name>/` in this folder, with the script
  and its receipts. A step of this work writes nothing in `thesis_final/`: no chapter edit and no entry in
  `thesis_final/agents.md`. The thesis is updated only for a big, mechanistic finding, or when Tom asks (Tom,
  2026-11-17: "put it in the YMgap folder"; "big things okay, mechanistic"; the aim here is the proof in Lean).
- **Git.** This checkout is sparse; `git stash`, `git reset --hard` and `git checkout` of paths re-apply the sparse
  patterns and have removed `ym_gap/` from disk before. Compare with `git show` and `git diff`.
- **Not used anywhere.** `RHClose/` is in no library of `lakefile.toml` and no module imports it.
