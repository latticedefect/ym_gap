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
| `THEIR_WIRING.md` | the submission's own proof as a graph, read from the compiled Lean: how many of their theorems the proof of `YangMills.jointExistence` uses, section by section, and which sections feed which; where their time-slice kernel is used and which sections never reach it; which of their sections `YMGap/` uses; what the statements of `YMGap/` are about; every line of their source with the words of a gap | `scripts/their_wiring.py` (Lean reading in `scripts/their_wiring_body.lean`) |
| `graph.jsonl` | one line per theorem of `YMGap/`: `name`, `module`, `deps` (the theorems of `YMGap/` its type or proof reaches first), `sorry`, `reaches_sorry`, `hyps`, `concl`, `hyp_heads`, `hyp_stmts`, `concl_head`, `iff`, `iff_left`, `iff_right`, `concl_stmts`, `axioms` (for theorems that conclude a terminal statement) | `scripts/graph.py` |
| `statements.jsonl` | one line per statement: `name`, `module`, `arity`, `doc`, `value`; for a closed statement also `status`, `proved_by`, `implies`, `implied_by`, `route` | `scripts/graph.py` |
| `viewer/` | the pages to open in a browser: `index.html` (the statement graph) and one page per subject, each one self-contained file | `scripts/viewer.py` and `scripts/<name>view.py`, on `scripts/viewlib.py` |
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
    python3 scripts/their_wiring.py     # dag/THEIR_WIRING.md, from the compiled Lean (about a minute; --reuse skips the Lean pass)

It runs `lake env lean` on one generated file (`.lake/ymgap_graph/G.lean`: an import of every module of `YMGap/`
followed by `scripts/graph_body.lean`). It does not run `lake build`. Every module of `YMGap/` needs a compiled
output in `.lake/build/lib/lean/YMGap/`; the script names any that is missing, and that one is compiled alone with

    lake env lean -o .lake/build/lib/lean/YMGap/<Module>.olean YMGap/<Module>.lean

A module whose source changed after its output was written is read as it was compiled. Recompile it before
regenerating.

## The viewer

Tom, 2026-11-17: "build the same vissizuliation tool we have in RH lean". `dag/viewer/` is that tool: the pages of
rh-lean's `dag/viewer/`, made in the same way, on this folder's reading. Open `dag/viewer/index.html` in a browser;
every page has the others in its Pages menu.

| page | what it draws | written by |
|---|---|---|
| `index.html` | the statement graph: every theorem and statement, the doors, the routes to the terminal, the areas, the modules, search | `scripts/viewer.py` |
| `lab.html` | where the gap lives: the readings of the gap on one spectrum, computed in the browser for ℤ₂ gauge theory on a small torus (the model of `scratch_small_torus/`), with sliders, checked on the page against that run's table; the mechanism of `PLAN.md` (rapidity per link, live and from `scratch_rapidity/`) | `scripts/labview.py` |
| `lfun.html` | the primes by character, on LMFDB's Dirichlet L-functions (`scratch_lmfdb/dirichlet_zeros.json`): the characters mod `q` as sectors, the primes in a class rebuilt from the zeros, the zeros found from the primes, the pair of a zero and its mirror as the hole of two eigenvalues; one degree up, the `L`-functions of the class walk level by level (11, 13, 23, 167: `scratch_lmfdb/newform_levels.sage`); balance and mass (what each observable off the constants pays, against the floor `(√q − 1)²`); the square of the pair as an `L`-function (`scratch_lmfdb/golden_square.sage`); with sliders; checked on the page against the runs `scratch_lmfdb/dirichlet_model.py` and `newform_levels_model.py` | `scripts/lfunview.py` |
| `model.html` | the model in three dimensions, drawn as flat triangles on a canvas and turned by dragging: the hole of the fold rung with its horizons and ergosurfaces, the shells of the face-centred cubic lattice round it, the flip as motion; the twelve nearest neighbours carried by eight triangles | `scripts/modelview.py` |
| `statement.html` | the mass gap statement: the terminal, the gap in momentum space and in Euclidean time, the forms of the open statement, what is proved in finite volume | `scripts/statementview.py` |
| `gap.html` | what the record says the gap is, geometrically: the rows Γ1–Γ12 of `PLAN.md` | `scripts/gapview.py` |
| `kerr.html` | the Kerr reading: two eigenvalues as two horizons, the orbits, the gap inequality as the horizon function, the flip (`KerrOrbits`, `HorizonFlip`) | `scripts/kerrview.py` |
| `plaquette.html` | Wilson's plaquette action (the letter, the plaquette as `letter⁴`, the cluster recursion at strong coupling) and the quaternion, octonion and E₈ side | `scripts/plaquetteview.py` |
| `code.html` | the code of `E₈` from Moxness's appendices, on the generated tables of `E8Names`, `E8Paths` and `H4Fold`: the 256 words, Pascal's rows, the Hamming code `[8, 4, 4]` and its decoder, the thirty Fano planes, the paths of the roots, the fold onto `H₄`, `E₈` in the paper's projection, the paper claim by claim | `scripts/codeview.py` |
| `trace.html` | the trace route: the doubling defect, the even and the odd trace, the recursion, the two inputs, the runs | `scripts/traceview.py` |
| `holonomy.html` | the holonomy and the lattice classes: Gauss's law, letters, words, the walk on classes, the two clocks | `scripts/holonomyview.py` |
| `area.html` | the vortex sheet, the Wilson-loop area law and the start of line A along the family: the routes among `VortexArea`, `NoFluxDecay`, the centre halves, the split start, `FamilyOwnStart` and the terminal, drawn from the theorems of the reading; the flux sectors; the Tomboulis–Yaffe doubling chain with its bound; the Q8 closing runs (`scratch_wilson_doubling/`); area against linear decay along the family; the start split both ways; the two-dimensional exact start defect (`scratch_own_start/`); the no-flux half by letters | `scripts/areaview.py` |
| `sheet.html` | the area law in 3D, as models that turn under the mouse: the torus with the twisted plaquettes of `FluxSectors.sheetTwist`, the vortex they carry and a Wilson loop `R × T` with `n = 2^p R = 2^q′ T`; the doublings of `WilsonDoubling.chessboard` copy by copy until the loop fills the plane, and the bound of `KanazawaEndgame.tomboulis_yaffe` with the join `familyWilsonArea_of_vortexArea` on model numbers; the torus of side `2n₀` as sixteen of side `n₀` (`doublingDefect`, `FamilyOwnStart`, `defect_nonneg`, `vortexDeficit_le`); where the start fails at `SO(3) × ℤ/2` (`doublingDefect₂_ge`, `not_ownStart`, the count `card_flat`) | `scripts/sheetview.py` |
| `seven.html` | the coarse plaquette's loop and the term of order seven (route R3′, the lattice classes): the loop in 3D beside the Fano plane, the nineteen closed sets of seven as Fano spheres with their orientations, a run of fusions and splittings step by step, the tails rooted to depth eight and nine (the 79 closed sets of nine in 3D), the area letter (R7), the codes on the doubling cell (Hamming, Reed–Muller, Golay), `G₂` on the octonion Fano plane, line B's projected input, the classes at 23; the runs read from `scratch_closed_tail/` and `scratch_plaquette_angle/` | `scripts/sevenview.py` |
| `cube.html` | the cube route (R1ᵉ, R1ᵉ³, R1ᶜ, R1ᵐᶜ and `CubeSkeleton`): the mirrors and the 48 signed permutations acting on one slice in 3D, the chessboard of 48 chambers on the cube, the cube-fixed gap as a door, the skeleton's steps with its two open `sorry`s, the A₁g block and its rung, the FCC shells by cube orbit, the A₁g pair as a Kerr hole | `scripts/cubeview.py` |
| `path.html` | the proof path (`ProofPath`, routes R8, R8ʰ, R8ᶜ): the map of its open steps (P1–P4, G, S5, H′, Part V); the pair's doubling law and its two regimes; the Kerr hole compressed to the dot under doublings, in 3D; the flow, then the core; the squeeze and the light cone (the ergospheres touching, the stiffness rungs on `E₈`); the depth; the `(2,3,n)` triangles on the sphere, the plane and the Poincaré disc with the corners `i`, `ρ`, `∞`; the 240 roots in the planes of the Coxeter element and the braid ladder; two plaquettes sharing a link | `scripts/pathview.py` |
| `sectors.html` | line A's start at `SO(3) × ℤ/2` (route R2): the routes map with the refuted starts marked; the eight vacua in 3D; lattice animals; the 64 flux classes on the Fano plane, the twist kept; sheets and tori on the torus with four periods; the closed-field gas and its tails; the covering and the time cover; the sectors on their kernel; the door at `SO(3) × ℤ/2` and what `SO3Defect` leaves open | `scripts/sectorsview.py` |
| `routes.html` | the routes to the terminal, reassessed (2026-11-23): `PLAN.md`'s "Where they meet" and "Where each route stands" as written; the statements that carry the connected terminal, with Lean's arrows and the refuted forms; the three proved strong ranges against the SU(2) crossover; the Migdal–Kadanoff descent of `scratch_mkflow`; every route row in a fold | `scripts/routesview.py` |
| `compression.html` | the geometry of the compression door (route R10): the half-step rotation `1 + i` on a plane of the integer quaternions (two half-steps are the doubling and a quarter turn); the Wick rotation of `LadderGap` (the gap at the fold, the vacuum at `u = ½ log q`); the `E₈` ladder in `(par, perp)` (up a boost, down the squeeze); the flip's row sum `18 tanh β` against one; the coupling axis from the proved base to their reference coupling, and the Migdal–Kadanoff descent of `scratch_mkflow` | `scripts/compressionview.py` |
| `attack.html` | `PLAN.md`'s map joined to the reading: their proof point by point, the three lines, the connections, the doors | `scripts/attackview.py` |

- **Statuses.** A Lean name on a page is looked up in `graph.jsonl` and `statements.jsonl` when the page is written
  (`scripts/viewlib.py`: `stmt`, `lean_card`). A name that is not in the reading is shown as "not in the Lean
  reading". No page carries a status typed by hand.
- **Pictures.** What a page computes in the browser is a drawing of the formula of a named Lean statement, in
  float64: not a receipt and not a status. Numbers of a run are read from its `scratch_<name>/` files when the
  script runs.
- **Regenerate**, after `scripts/graph.py`, from this folder (standard library only, no Lean):

      for s in scripts/viewer.py scripts/*view.py; do /usr/bin/python3 $s; done

  A page links to the pages that are on disk when it is written, so run all of them.
- **Opening the pages.** In a browser, from the files (`open dag/viewer/lab.html`): every link works there. The
  preview pane of the Claude desktop app shows a file as a static snapshot, so links from one page to another do
  nothing in it (links to a section of the same page scroll by script and do work), and it does not open
  `index.html`, which is too large for it. Served over HTTP every link works, in the pane too, the statement
  graph included (checked 2026-11-22):

      python3 -m http.server 8765 --bind 127.0.0.1 --directory dag/viewer    # then http://localhost:8765/sheet.html
- **A new page**: `scripts/VIEWER_BRIEF.md` has the rules; add its line to `PAGES` in `scripts/viewlib.py` and its
  row to the table above.

## What it does not have

- A registry of nodes in prose with tiers and sources (`rh-lean/dag/nodes.yaml`). The docstrings are the prose.
- The submission's own library (`YM/`) theorem by theorem in `graph.jsonl`: a theorem's `deps` stop at the first
  theorems of `YMGap/` and do not list what it uses from `YM/`. Since 2026-11-17 their side is read from Lean too,
  by `scripts/their_wiring.py`: `THEIR_WIRING.md` gives it section by section (what their proof uses, which
  sections feed which, where their slice kernel is used, what ours touches). The constant-by-constant reading
  behind it (257,610 lines, 70 MB) is the work file `.lake/ymgap_graph/their_consts.jsonl`, not kept in the
  repository. `THEIR_LIBRARY.md` is an index of their source text; it is not a dependency graph.
- The axioms of every theorem. They are read for the doors only.
- The thesis side (`brandt_bridge/`, `thesis_final/lean/`). No statement of this project is about a Brandt object.
