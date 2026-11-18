# The viewer of ym_gap: brief for a page

Tom, 2026-11-17: "in the ymgap folder I want you to build the same vissizuliation tool we have in RH lean please and
start to use what we have proved .. I particularly want to undersatnd the kerr and the mass gap math and geometry".

The viewer is a family of generated pages in `dag/viewer/`, one script per page, in the way of rh-lean's
(`~/Developer/rh-lean/scripts/*view.py`, `receiptlib.py`, `viewer.py`; read-only from here, read one or two for the
manner). Here: `scripts/viewlib.py` is the shared library (read all of it first, its docstring is the contract),
`scripts/kerrview.py` is the worked example and `dag/viewer/kerr.html` is what it writes.

## What a page is

`scripts/<name>view.py` writes `dag/viewer/<name>.html`: one self-contained file, HTML, CSS and JS inline, no library,
no network, standard-library Python, run from the ym_gap folder with `/usr/bin/python3`. The shape is the Kerr
page's: sections with `id` anchors; in each a lede in plain words, controls (sliders, buttons), charts (`plot`, `bars`
of viewlib's JS, or inline SVG of your own), stat tiles, and a Lean card (`V.lean_card`) naming the statements the
section draws. Colours only through the CSS variables (`--c1` … `--c6`, `--ink`, `--muted`, `--line`, `--open`,
`--sealed`, …) so the dark theme works.

## Rules

1. **Two files, no others.** You write `scripts/<name>view.py` and the `dag/viewer/<name>.html` it generates. Do not
   edit `viewlib.py` (put a helper you need in your own script and name it in your report), `PLAN.md`, any Lean file,
   anything else in `dag/`, anything in `thesis_final/` or in rh-lean. Other sessions are working in this tree.
2. **Nothing that changes the repository or the build.** No git command that changes anything (no add, commit,
   stash, checkout, reset, restore). No `lake build`, no `lake env lean`, no Lean MCP build, no installs, no
   network, no browser tools. Do not run `scripts/graph.py`.
3. **No status is typed in.** A Lean name appears through `V.stmt` or `V.lean_card`, which read Lean's own output
   (`dag/graph.jsonl`, `dag/statements.jsonl`). Check every name with `V.resolve`; when a short name is ambiguous give
   more of it (`HorizonFlip.flip_four`). Six modules are on disk and not in the reading (CoarseLoopPairs,
   Level167Curves, Level23, SpatialClosedSet, SpectralTriple, TripleRatio): a name from one of them is still passed
   through `V.stmt`, and the page then says "not in the Lean reading", which is the truth. Never write "proved" by
   hand next to a name.
4. **Read before drawing.** Read in full the module docstring (the `/-! … -/` header) of every `YMGap/` module the
   page draws, and the hypotheses and conclusion of every theorem put in a card (in `dag/graph.jsonl`, or the
   source). Read `PLAN.md` lines 17–256: the OpenAI proof point by point (P1–P9), what the record says the gap is
   (Γ1–Γ12), each track, and "The attack". `dag/README.md` gives the words (door, route, closed statement,
   predicate, end result, terminal). Draw only what a named statement says.
5. **A picture is a picture.** What the page computes in the browser (float64) is a drawing of the formula of a named
   Lean statement, and the page says so. A number of a run is read from the run's files (`scratch_<name>/`) when the
   script runs; none is typed in. A model spectrum chosen with sliders is called that.
6. **The words.** Plain declarative sentences. The record's own words where it has them: a row of PLAN.md or a
   passage of a module docstring is shown as written (`V.table_of`, `V.section_of`, `V.module_doc`, `V.block`,
   `V.inline`). Say what each thing is, what is proved, what is open. Nothing may say or suggest that the mass gap is
   proved: the terminal `YangMills.JointExistenceWithGap` rests on the project's one `sorry`
   (`YangMills.wordLossContraction`). Where the record says "not obtained", "a reading, not a theorem", "a
   restatement, not a proof", the page says the same. Each page ends with what is not there, from the modules' own
   "What is not here" passages.
7. **Check it.** Run the script. Extract the page's `<script>` and run `/opt/homebrew/bin/node --check` on it. Then
   run the drawing code under node with a small stub of `document` (elements that record `innerHTML`, `value`,
   `addEventListener`) so that every draw function executes once without throwing, and spot-check three or four
   numbers against the formulas of the Lean statements. Count the "not in the Lean reading" badges in the output and
   list the names in your report.

## Report (your last message, short)

The two files; the sections of the page and the Lean names each draws; names that did not resolve; anything in the
record that looked contradictory or that you could not draw honestly; helpers you would want in `viewlib.py`.
