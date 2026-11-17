#!/usr/bin/env python3
"""scripts/graph.py — regenerate dag/ from the compiled project.

    python3 scripts/graph.py            # read the environment with Lean, then write dag/
    python3 scripts/graph.py --derive   # only recompute dag/ from the last Lean reading

The Lean reading is scripts/graph_body.lean, run on every module of YMGap/ with `lake env lean` (one file; no
`lake build`). Every module needs a compiled output in .lake/build/lib/lean/YMGap/; a module without one is
reported and the run stops (compile it alone with `lake env lean -o .lake/build/lib/lean/YMGap/<M>.olean
YMGap/<M>.lean`).

Nothing in dag/ is written by hand except dag/README.md. Status (proved, open, hypothesis) is computed from the
kernel environment: no status is ever typed in.
"""
import collections
import datetime
import json
import os
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
DAG = ROOT / "dag"
WORK = ROOT / ".lake" / "ymgap_graph"
TERMINAL = "YangMills.JointExistenceWithGap"
EXISTENCE = "YangMills.JointExistence"
LEVEL_MODULES = ["YMGap.ReferenceLevel", "YMGap.LevelLatticeTransfer", "YMGap.LevelEntropy"]
# the level of a quaternion order (11, 167) is not a level of the hierarchy: keep its theorems out of "The levels"
NOT_HIERARCHY_LEVELS = ["YMGap.LatticeClasses", "YMGap.ClassField", "YMGap.PolyakovClasses", "YMGap.TwoPlaces"]
LISTED_MODULES = ["YMGap.LevelEntropy", "YMGap.E8Block", "YMGap.LatticeClasses", "YMGap.ClassField", "YMGap.PolyakovClasses", "YMGap.HolonomyTrace", "YMGap.LinkHolonomy", "YMGap.TwoPlaces", "YMGap.WilsonSelection", "YMGap.RectangleSpans", "YMGap.ZeroMomentumGap", "YMGap.SliceGaussLaw", "YMGap.SliceGap", "YMGap.SliceDoubling", "YMGap.LatticeLetter", "YMGap.PlaquetteCell", "YMGap.NormTwo", "YMGap.PlaquetteLetter", "YMGap.UnitaryCommutant", "YMGap.SpecialUnitary", "YMGap.HorizonFlip", "YMGap.WindingCopies", "YMGap.PlaquetteDecay", "YMGap.ChargeConjugation", "YMGap.LetterFlip", "YMGap.TensorContraction", "YMGap.KineticDoeblin", "YMGap.SliceTensor", "YMGap.KineticSlice", "YMGap.FirstEigenvalue", "YMGap.EigenRatio"]   # every theorem is listed with its conclusion


def modules():
    return sorted(p.stem for p in (ROOT / "YMGap").glob("*.lean"))


def run_lean():
    WORK.mkdir(parents=True, exist_ok=True)
    mods = modules()
    missing = [m for m in mods if not (ROOT / ".lake/build/lib/lean/YMGap" / f"{m}.olean").exists()]
    if missing:
        sys.exit("no compiled output for: " + ", ".join(missing))
    body = (ROOT / "scripts/graph_body.lean").read_text()
    (WORK / "G.lean").write_text("".join(f"import YMGap.{m}\n" for m in mods) + "\n" + body)
    env = dict(os.environ,
               YMGAP_OUT_THEOREMS=str(WORK / "theorems.jsonl"),
               YMGAP_OUT_STATEMENTS=str(WORK / "statements.jsonl"))
    r = subprocess.run(["lake", "env", "lean", str(WORK / "G.lean")], cwd=ROOT, env=env,
                       capture_output=True, text=True)
    sys.stdout.write(r.stdout[-3000:])
    sys.stderr.write(r.stderr[-3000:])
    if r.returncode != 0:
        sys.exit("the Lean reading failed")


def load(path):
    return [json.loads(l) for l in path.read_text().splitlines() if l.strip()]


def short(name):
    return name[len("YangMills."):] if name.startswith("YangMills.") else name


def first_sentence(doc):
    d = re.sub(r"\s+", " ", doc.replace("**", "")).strip()
    m = re.search(r"(.+?[.:])(\s|$)", d)
    s = m.group(1) if m else d
    return s if len(s) <= 260 else s[:257] + "…"


def derive():
    thms = load(WORK / "theorems.jsonl")
    stmts = {s["name"]: s for s in load(WORK / "statements.jsonl")}
    closed = {n for n, s in stmts.items() if s["arity"] == 0}

    # edges between closed statements, each carried by a theorem
    edges = []        # (src, dst, theorem, with: other closed hypotheses, reaches_sorry)
    proofs = collections.defaultdict(list)   # statement -> theorems that prove it with no hypothesis
    equivs = []       # (a, b, theorem)
    for t in thms:
        srcs = sorted(set(t["hyp_heads"]) & closed | set(t["hyp_stmts"]) & closed)
        if t["iff"]:
            l, r = t["iff_left"], t["iff_right"]
            if l in closed and r in closed and not srcs:
                equivs.append((l, r, t["name"]))
                edges.append((l, r, t["name"], [], t["reaches_sorry"]))
                edges.append((r, l, t["name"], [], t["reaches_sorry"]))
            elif not srcs:
                # A ↔ B ∧ C and the like: the headed side implies each other statement, and they jointly imply it
                head = l if l in closed else (r if r in closed else None)
                others = sorted(set(t["concl_stmts"]) & closed - {head})
                if head and others:
                    for o in others:
                        edges.append((head, o, t["name"], [], t["reaches_sorry"]))
                        edges.append((o, head, t["name"], [x for x in others if x != o], t["reaches_sorry"]))
            continue
        dst = t["concl_head"]
        if dst not in closed:
            continue
        if srcs:
            for s in srcs:
                edges.append((s, dst, t["name"], [x for x in srcs if x != s], t["reaches_sorry"]))
        elif not t["hyps"]:
            proofs[dst].append(t)

    def status(n):
        ps = proofs.get(n, [])
        if any(not p["reaches_sorry"] for p in ps):
            return "proved"
        if any(p["sorry"] for p in ps):
            return "open: the sorry"
        if ps:
            return "from the sorry"
        if any(e[0] == n for e in edges) or any(n in t["hyp_stmts"] for t in thms):
            return "hypothesis"
        return "defined"

    # shortest route to the terminal (a joint edge needs its other hypotheses; they are listed, not resolved)
    route = {TERMINAL: []}
    frontier = [TERMINAL]
    while frontier:
        nxt = []
        for d in frontier:
            for (s, dd, th, w, rs) in edges:
                if dd == d and s not in route:
                    route[s] = [(th, d, w)] + route[d]
                    nxt.append(s)
        frontier = nxt

    # equivalence classes
    parent = {n: n for n in closed}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for a, b, _ in equivs:
        parent[find(a)] = find(b)
    classes = collections.defaultdict(list)
    for n in closed:
        classes[find(n)].append(n)
    classes = [sorted(v) for v in classes.values() if len(v) > 1]

    DAG.mkdir(exist_ok=True)
    (DAG / "graph.jsonl").write_text("".join(json.dumps(t, ensure_ascii=False) + "\n" for t in thms))
    out = []
    for n in sorted(stmts):
        s = dict(stmts[n])
        if n in closed:
            s["status"] = status(n)
            s["proved_by"] = [p["name"] for p in proofs.get(n, [])]
            s["implies"] = [{"to": d, "by": th, "with": w} for (a, d, th, w, _) in edges if a == n]
            s["implied_by"] = [{"from": a, "by": th, "with": w} for (a, d, th, w, _) in edges if d == n]
            s["route"] = [{"by": th, "to": d, "with": w} for (th, d, w) in route.get(n, [])] if n in route else None
        out.append(s)
    (DAG / "statements.jsonl").write_text("".join(json.dumps(s, ensure_ascii=False) + "\n" for s in out))

    # ---------------------------------------------------------------- ROUTES.md
    today = datetime.date.today().isoformat()
    L = []
    L.append("# ROUTES — the statements of ym_gap and how they reach the terminal")
    L.append("")
    L.append(f"Generated by `scripts/graph.py` on {today} from the compiled project. Do not edit; regenerate.")
    L.append("")
    nsorry = [t["name"] for t in thms if t["sorry"]]
    L.append(f"- {len(thms)} theorems in {len(set(t['module'] for t in thms))} modules of `YMGap/`; "
             f"{len(closed)} closed statements; {len(stmts) - len(closed)} predicates.")
    L.append(f"- Theorems whose own proof is `sorry`: {', '.join('`' + short(x) + '`' for x in nsorry) or 'none'}.")
    L.append(f"- Terminal: `{short(TERMINAL)}` ({status(TERMINAL)}).")
    L.append("")
    L.append("Status is computed: **proved** = some theorem proves the statement with no hypothesis and reaches no "
             "`sorry`; **open: the sorry** = its only proof is a `sorry`; **from the sorry** = proved from the open "
             "statement; **hypothesis** = never proved here, used as a hypothesis; **defined** = stated and not used.")
    L.append("")
    L.append("## Closed statements that reach the terminal")
    L.append("")
    L.append("| statement | module | status | route to the terminal |")
    L.append("|---|---|---|---|")
    reach = sorted((n for n in closed if n in route and n != TERMINAL), key=lambda n: (len(route[n]), n))
    for n in reach:
        steps = []
        for (th, d, w) in route[n]:
            extra = (" with " + ", ".join("`" + short(x) + "`" for x in w)) if w else ""
            steps.append(f"`{short(th)}`{extra} → `{short(d)}`")
        L.append(f"| `{short(n)}` | `{stmts[n]['module']}` | {status(n)} | {'; '.join(steps)} |")
    L.append("")
    L.append("## The graph")
    L.append("")
    L.append("Closed statements that reach the terminal. An arrow is a theorem of the project. Dashed: the theorem "
             "needs a second hypothesis as well.")
    L.append("")
    L.append("```mermaid")
    L.append("graph TD")
    ids = {}

    def nid(n):
        if n not in ids:
            ids[n] = "n" + str(len(ids))
        return ids[n]

    shown = set(reach) | {TERMINAL}

    def family(n):
        m = stmts[n]["module"]
        if n == TERMINAL:
            return None
        if m in LEVEL_MODULES:
            return "levels: the submission's hierarchy, level by level"
        if m in ("YMGap.Reduction", "YMGap.EuclideanGap", "YMGap.ConstructedVectors", "YMGap.ConstructedPhases"):
            return "inputs: the first reduction"
        return "limit: one statement about the limit, in its forms"

    fams = collections.defaultdict(list)
    for n in sorted(shown):
        fams[family(n)].append(n)
    for k, fam in enumerate(sorted(f for f in fams if f)):
        L.append(f'  subgraph g{k}["{fam}"]')
        for n in fams[fam]:
            st = status(n)
            cls = {"proved": "proved", "open: the sorry": "open", "from the sorry": "fromsorry",
                   "hypothesis": "hyp", "defined": "hyp"}[st]
            L.append(f'    {nid(n)}["{short(n)}"]:::{cls}')
        L.append("  end")
    L.append(f'  {nid(TERMINAL)}(["{short(TERMINAL)}"]):::fromsorry')
    seen_e = set()
    for (s, d, th, w, rs) in edges:
        if s in shown and d in shown and (s, d) not in seen_e:
            seen_e.add((s, d))
            arrow = "-.->" if w else "-->"
            L.append(f"  {nid(s)} {arrow} {nid(d)}")
    L.append("  classDef proved fill:#d9f2d9,stroke:#2e7d32,color:#111;")
    L.append("  classDef open fill:#ffd6d6,stroke:#c62828,color:#111;")
    L.append("  classDef fromsorry fill:#ffe9c7,stroke:#ef6c00,color:#111;")
    L.append("  classDef hyp fill:#eeeeee,stroke:#616161,color:#111;")
    L.append("```")
    L.append("")
    L.append("Green: proved. Red: the project's `sorry`. Orange: proved from the `sorry`. Grey: a hypothesis, never "
             "proved here.")
    L.append("")
    L.append("## Equivalences between closed statements")
    L.append("")
    if equivs:
        for a, b, th in sorted(equivs):
            L.append(f"- `{short(a)}` ↔ `{short(b)}` (`{short(th)}`)")
    else:
        L.append("None.")
    L.append("")
    L.append("## Which statement gives which (predicates included)")
    L.append("")
    L.append("Every pair `A ⟹ B` for which some theorem has a hypothesis headed by the statement `A` and a "
             "conclusion headed by the statement `B` (`A ⟺ B` when the theorem is an equivalence). Up to three "
             "theorems are named for each pair.")
    L.append("")
    L.append("| from | to | by |")
    L.append("|---|---|---|")
    pair = collections.defaultdict(list)
    for t in thms:
        if t["iff"]:
            l, r = t["iff_left"], t["iff_right"]
            if l and r:
                pair[(l, "⟺", r)].append(t["name"])
            continue
        d = t["concl_head"]
        if not d:
            continue
        for h in t["hyp_heads"]:
            if h != d:
                pair[(h, "⟹", d)].append(t["name"])
    for (a_, op, d) in sorted(pair, key=lambda k: (short(k[0]), short(k[2]))):
        names = pair[(a_, op, d)]
        more = f" (+{len(names) - 3})" if len(names) > 3 else ""
        L.append(f"| `{short(a_)}` | {op} `{short(d)}` | "
                 + ", ".join("`" + short(x) + "`" for x in names[:3]) + more + " |")
    L.append("")
    L.append("## Every closed statement")
    L.append("")
    L.append("| statement | module | status | proved by | what it says |")
    L.append("|---|---|---|---|---|")
    for n in sorted(closed, key=lambda n: (stmts[n]["module"], n)):
        pb = ", ".join("`" + short(p["name"]) + "`" for p in proofs.get(n, [])) or "—"
        L.append(f"| `{short(n)}` | `{stmts[n]['module']}` | {status(n)} | {pb} | "
                 f"{first_sentence(stmts[n]['doc']).replace('|', '¦')} |")
    L.append("")
    L.append("## The levels")
    L.append("")
    L.append("Statements and theorems of the modules that work level by level in the submission's hierarchy "
             f"({', '.join('`' + m + '`' for m in LEVEL_MODULES)}), and every theorem elsewhere whose name contains "
             "`level` or `Level`.")
    L.append("")
    L.append("| statement | arity | status | what it says |")
    L.append("|---|---|---|---|")
    for n in sorted(stmts):
        if stmts[n]["module"] in LEVEL_MODULES:
            st = status(n) if n in closed else "predicate"
            L.append(f"| `{short(n)}` | {stmts[n]['arity']} | {st} | "
                     f"{first_sentence(stmts[n]['doc']).replace('|', '¦')} |")
    L.append("")
    lv = [t for t in thms if t["module"] in LEVEL_MODULES
          or (t["module"] not in NOT_HIERARCHY_LEVELS and re.search(r"[lL]evel", t["name"].split(".")[-1]))]
    L.append(f"{len(lv)} theorems. Those that conclude a statement:")
    L.append("")
    for t in lv:
        tgt = t["concl_head"] or (t["iff_left"] if t["iff"] else None)
        if tgt:
            hy = ", ".join("`" + short(x) + "`" for x in sorted(set(t["hyp_heads"]))) or "no statement hypothesis"
            L.append(f"- `{short(t['name'])}` (`{t['module']}`): {hy} ⟹ `{short(tgt)}`"
                     + (" (iff)" if t["iff"] else ""))
    L.append("")
    L.append("## Modules listed in full")
    L.append("")
    L.append("Every theorem of these modules, with its conclusion as Lean prints it. They state identities and "
             "inequalities, not routes: none has a statement above as hypothesis or conclusion.")
    L.append("")
    for m in LISTED_MODULES:
        ts = [t for t in thms if t["module"] == m]
        if not ts:
            continue
        L.append(f"### Every theorem of `{m}`")
        L.append("")
        L.append("| theorem | hypotheses | conclusion |")
        L.append("|---|---|---|")
        for t in ts:
            c = re.sub(r"\s+", " ", t["concl"]).replace("|", "¦")
            c = c if len(c) <= 230 else c[:227] + "…"
            L.append(f"| `{short(t['name'])}` | {len(t['hyps'])} | `{c}` |")
        L.append("")
    (DAG / "ROUTES.md").write_text("\n".join(L) + "\n")

    # ---------------------------------------------------------------- INVENTORY.md
    by_mod = collections.defaultdict(lambda: {"thm": 0, "sorry": 0, "closed": 0, "pred": 0})
    for t in thms:
        by_mod[t["module"]]["thm"] += 1
        by_mod[t["module"]]["sorry"] += 1 if t["sorry"] else 0
    for n, s in stmts.items():
        by_mod[s["module"]]["closed" if s["arity"] == 0 else "pred"] += 1
    I = ["# INVENTORY — the modules of ym_gap", "",
         f"Generated by `scripts/graph.py` on {today}. Do not edit; regenerate.", "",
         "| module | theorems | closed statements | predicates | `sorry` |", "|---|---|---|---|---|"]
    for m in sorted(by_mod):
        b = by_mod[m]
        I.append(f"| `{m}` | {b['thm']} | {b['closed']} | {b['pred']} | {b['sorry']} |")
    I.append("")
    I.append("## Predicates (statements with parameters)")
    I.append("")
    I.append("| predicate | module | arity | what it says |")
    I.append("|---|---|---|---|")
    for n in sorted(stmts, key=lambda n: (stmts[n]["module"], n)):
        if n not in closed:
            I.append(f"| `{short(n)}` | `{stmts[n]['module']}` | {stmts[n]['arity']} | "
                     f"{first_sentence(stmts[n]['doc']).replace('|', '¦')} |")
    I.append("")
    (DAG / "INVENTORY.md").write_text("\n".join(I) + "\n")
    print(f"dag/: {len(thms)} theorems, {len(closed)} closed statements, {len(stmts) - len(closed)} predicates, "
          f"{len(edges)} edges, {len(reach)} statements reach the terminal")


if __name__ == "__main__":
    if "--derive" not in sys.argv:
        run_lean()
    derive()
