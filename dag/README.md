# dag/ — the graph of ym_gap

Tom, 2026-11-15: "I don't think you really undrestnd the graph for YM you are lost"; "this repo needs its own graph
here". This folder is that graph. It is read from the compiled Lean, in the way `rh-lean/dag/` is.

## Files

| file | what it is | written by |
|---|---|---|
| `ROUTES.md` | the page to read first: every closed statement, its computed status, its route to the terminal, the diagram, which statement gives which, and the level statements | `scripts/graph.py` |
| `INVENTORY.md` | the modules (theorems, statements, `sorry`) and every predicate | `scripts/graph.py` |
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

## Regenerate

    python3 scripts/graph.py            # reads the compiled project with Lean (one file, under a minute), writes dag/
    python3 scripts/graph.py --derive   # recompute the pages from the last reading

It runs `lake env lean` on one generated file (`.lake/ymgap_graph/G.lean`: an import of every module of `YMGap/`
followed by `scripts/graph_body.lean`). It does not run `lake build`. Every module of `YMGap/` needs a compiled
output in `.lake/build/lib/lean/YMGap/`; the script names any that is missing, and that one is compiled alone with

    lake env lean -o .lake/build/lib/lean/YMGap/<Module>.olean YMGap/<Module>.lean

A module whose source changed after its output was written is read as it was compiled. Recompile it before
regenerating.

## What it does not have

- A registry of nodes in prose with tiers and sources (`rh-lean/dag/nodes.yaml`). The docstrings are the prose.
- A viewer.
- The submission's own library (`YM/`). Only `YMGap/` is read; a theorem's `deps` stop at the first theorems of
  `YMGap/` and do not list what it uses from `YM/`.
- The thesis side (`brandt_bridge/`, `thesis_final/lean/`). No statement of this project is about a Brandt object.
