# dag/ — the graph of ym_gap

Tom, 2026-11-15: "I don't think you really undrestnd the graph for YM you are lost"; "this repo needs its own graph
here". This folder is that graph. It is read from the compiled Lean, in the way `rh-lean/dag/` is.

## Files

| file | what it is | written by |
|---|---|---|
| `ROUTES.md` | the page to read first: every closed statement, its computed status and its route to the terminal; the doors (the theorems that conclude the terminal) with their axioms; the diagram; which statement gives which; the level statements; the modules that are proved and on no route | `scripts/graph.py` |
| `INVENTORY.md` | every module by area: what it is, its size, how many of its theorems a door uses, its end results, what it builds on; the checks (modules outside the root, without an area, not compiled, with a `sorry`); every predicate | `scripts/graph.py` |
| `THEOREMS.md` | every theorem of every module with its conclusion as Lean prints it, marked *route* (a door uses it) or *end* (nothing uses it) | `scripts/graph.py` |
| `THEIR_LIBRARY.md` | the submission's library indexed from its source text: the files of theirs that ours import, the folders with their sizes and imports, the named result folders, the docstring titles of the small folders | `scripts/their_library.py` |
| `graph.jsonl` | one line per theorem of `YMGap/`: `name`, `module`, `deps` (the theorems of `YMGap/` its type or proof reaches first), `sorry`, `reaches_sorry`, `hyps`, `concl`, `hyp_heads`, `hyp_stmts`, `concl_head`, `iff`, `iff_left`, `iff_right`, `concl_stmts`, `axioms` (for theorems that conclude a terminal statement) | `scripts/graph.py` |
| `statements.jsonl` | one line per statement: `name`, `module`, `arity`, `doc`, `value`; for a closed statement also `status`, `proved_by`, `implies`, `implied_by`, `route` | `scripts/graph.py` |
| `README.md` | this page | by hand |

## Words

- **Statement**: a definition or structure of `YMGap/` whose value is a proposition, and the public
  `YangMills.JointExistence`. **Closed**: it has no parameters (`YangMills.WordLossContraction`). **Predicate**: it
  has parameters (`ContractsAt V ℓ w`, `A.LevelClusters m Δ` for a history `A`).
- **Terminal**: `YangMills.JointExistenceWithGap`.
- **Route**: a chain of theorems of the project from a closed statement to the terminal. A step "with `B`" is a
  theorem that needs the closed statement `B` as a second hypothesis.
- **Door**: a theorem whose conclusion is the terminal. **On a route**: a theorem that some door's proof reaches
  through the theorems of `YMGap/`. **End result**: a theorem that no theorem of `YMGap/` uses and no door uses.
- **Area**: one of the ten headings a module is filed under. The table `AREAS` in `scripts/graph.py` is the only
  hand-written input of this folder; a module it misses is printed as *Unfiled* and listed under the checks.

## Rules

- **No status is ever typed in.** Proved, open, hypothesis are computed from the kernel environment: a statement is
  *proved* when some theorem proves it with no hypothesis and reaches no `sorry` through `YMGap/`; *open: the sorry*
  when its only proof is a `sorry`; *from the sorry* when it is proved from the open statement; *hypothesis* when
  nothing proves it and theorems assume it.
- `reaches_sorry` is followed through the constants of `YMGap/` only. The submission's library and Mathlib are taken
  as they are (the README records their axiom check). `axioms` is the kernel's own answer, computed for the
  theorems that conclude a terminal statement.
- A theorem is a theorem of a file. The lemmas Lean generates by itself are not counted: equation lemmas, the
  constructor lemmas `inj`, `injEq`, `sizeOf_spec`, and the `ext`, `ext_iff` of `@[ext]`.
- The pages are generated. Change the Lean and regenerate; do not edit them.
- A new module gets its line in `AREAS` in the commit that adds it. The module's title on the pages is the first
  heading of its module docstring, read from the source.

## Regenerate

    python3 scripts/graph.py            # reads the compiled project with Lean (one file, under a minute), writes dag/
    python3 scripts/graph.py --derive   # recompute the pages from the last reading
    python3 scripts/their_library.py    # dag/THEIR_LIBRARY.md, from the source text of YM/ (no Lean)

It runs `lake env lean` on one generated file (`.lake/ymgap_graph/G.lean`: an import of every module of `YMGap/`
followed by `scripts/graph_body.lean`). It does not run `lake build`. Every module of `YMGap/` needs a compiled
output in `.lake/build/lib/lean/YMGap/`; the script names any that is missing, and that one is compiled alone with

    lake env lean -o .lake/build/lib/lean/YMGap/<Module>.olean YMGap/<Module>.lean

A module whose source changed after its output was written is read as it was compiled. Recompile it before
regenerating.

## What it does not have

- A registry of nodes in prose with tiers and sources (`rh-lean/dag/nodes.yaml`). The docstrings are the prose.
- A viewer.
- The submission's own library (`YM/`) as a graph. Only `YMGap/` is read by Lean; a theorem's `deps` stop at the
  first theorems of `YMGap/` and do not list what it uses from `YM/`. `THEIR_LIBRARY.md` is an index of their
  source text, with the files of theirs that ours import; it is not a dependency graph.
- The axioms of every theorem. They are read for the doors only.
- The thesis side (`brandt_bridge/`, `thesis_final/lean/`). No statement of this project is about a Brandt object.
