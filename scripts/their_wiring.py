#!/usr/bin/env python3
"""scripts/their_wiring.py — the submission's own proof as a graph: dag/THEIR_WIRING.md.

Tom, 2026-11-17: "is the exisitng yangmills openai proof in the dag as well?"; "do you think that is why you haven't
been able to wire this up to thier theory"; "we're not looking at their other seciotn and wiring".

`scripts/graph.py` reads the theorems of `YMGap/` and stops at the submission's. This script reads the submission's
side from the same compiled environment: every constant of `YM.*` and of its top-level files, and what each uses
(`scripts/their_wiring_body.lean`). From that it computes, with nothing typed in:

  * how many of their theorems the proof of `YangMills.jointExistence` uses, section by section;
  * which sections feed which on that proof;
  * where their time-slice kernel is used, and which sections never reach it;
  * which of their sections `YMGap/` uses, and what the statements of `YMGap/` are about.

A section is a top-level folder of `YM/`, or a named result folder under it (`YM/Next/MULTISOURCE`).

Run from ym_gap (about a minute; add --reuse to skip the Lean pass and read the last output again):
    python3 scripts/their_wiring.py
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
WORK = ROOT / ".lake/ymgap_graph"
OUT = ROOT / "dag/THEIR_WIRING.md"
TOP = ["ChallengeSpec", "Construction", "ContactBridge", "ContactSpec", "HierarchyBridge", "PublicTheory",
       "PublicView", "PublicWilson", "Solution", "TraceBridge", "WilsonBridge"]
THEIR_ROOT = "YangMills.jointExistence"

# The sides of their library used in the tables. Each is a set of sections.
SIDES = collections.OrderedDict([
    ("kernel", ("the time-slice kernel", {"Slice", "TimeKernel"})),
    ("law", ("the lattice law", {"Wilson"})),
    ("rg", ("the renormalisation group and the insertions", {"RG", "Source", "Vac"})),
    ("limit", ("the bounds and the limits", {"Cells", "Extraction", "FullVolume", "Euclid", "Dash"})),
    ("os", ("the Osterwalder–Schrader space, its semigroup and the phases",
            {"OS", "Heat", "Ground", "Hilbert", "Spectral", "Paley", "Phase", "EveryPhase"})),
])
SIDE_OF = {s: k for k, (_, secs) in SIDES.items() for s in secs}

# Words a statement about a gap would use, searched in the whole source text of YM/.
WORDS = ["mass gap", "spectral gap", "transfer operator", "transfer matrix", "exponential clustering",
         "correlation length", "unique vacuum", "uniform in the volume", "string tension", "area law"]

AUTO = re.compile(r"\.(eq_\d+|eq_def|eq_unfold|inj|injEq|sizeOf_spec|ext|ext_iff|congr_simp)$")


def run_lean():
    WORK.mkdir(parents=True, exist_ok=True)
    lib = ROOT / ".lake/build/lib/lean"
    mods = sorted(p.stem for p in (ROOT / "YMGap").glob("*.lean"))
    have = [m for m in mods if (lib / "YMGap" / (m + ".olean")).exists()]
    skipped = [m for m in mods if m not in have]
    top = [t for t in TOP if (lib / (t + ".olean")).exists()]
    body = (ROOT / "scripts/their_wiring_body.lean").read_text()
    (WORK / "W.lean").write_text("".join("import %s\n" % t for t in top)
                                 + "".join("import YMGap.%s\n" % m for m in have) + "\n" + body)
    env = dict(os.environ, YMGAP_OUT_THEIRS=str(WORK / "their_consts.jsonl"))
    r = subprocess.run(["lake", "env", "lean", str(WORK / "W.lean")], cwd=ROOT, env=env,
                       capture_output=True, text=True)
    sys.stdout.write(r.stdout[-2000:])
    sys.stderr.write(r.stderr[-2000:])
    if r.returncode != 0:
        sys.exit("the Lean reading failed")
    (WORK / "their_skipped.json").write_text(json.dumps(skipped))


def section(module):
    p = module.split(".")
    if p[0] != "YM":
        return p[0]
    if len(p) > 3 and len(p[2]) > 2 and re.fullmatch(r"[A-Z0-9_]+", p[2]):
        return p[1] + "/" + p[2]
    return p[1] if len(p) > 1 else "YM"


def load():
    cs = [json.loads(l) for l in (WORK / "their_consts.jsonl").read_text().splitlines() if l.strip()]
    for c in cs:
        c["sec"] = "YMGap" if c["s"] == 2 else section(c["m"])
        c["thm"] = c["k"] == "t" and not c["x"] and not AUTO.search(c["n"])
        c["u"] = set(c["t"]) | set(c["v"])
    return cs


def closure(cs, starts, theirs_only=True):
    seen, stack = set(), list(starts)
    while stack:
        i = stack.pop()
        if i in seen:
            continue
        seen.add(i)
        for j in cs[i]["u"]:
            if j not in seen and (cs[j]["s"] == 1 or not theirs_only):
                stack.append(j)
    return seen


def about(cs, i, with_value=False):
    """The sides a statement is about: the constants of its type, followed through definitions, not through
    proofs. With `with_value`, the body of a definition as well."""
    seen, out = set(), set()
    stack = list(cs[i]["t"]) + (list(cs[i]["v"]) if with_value else [])
    while stack:
        j = stack.pop()
        if j in seen:
            continue
        seen.add(j)
        c = cs[j]
        if c["s"] == 1 and c["sec"] in SIDE_OF:
            out.add(SIDE_OF[c["sec"]])
        if c["k"] == "t":
            continue
        stack.extend(c["t"])
        stack.extend(c["v"])
    return out


def key_of(sides):
    return " + ".join(k for k in SIDES if k in sides)


def word_hits():
    """Every line of the source text of YM/ that contains one of WORDS."""
    hits = collections.defaultdict(list)
    for p in sorted((ROOT / "YM").rglob("*.lean")):
        try:
            text = p.read_text(errors="replace")
        except OSError:
            continue
        low = text.lower()
        if not any(w in low for w in WORDS):
            continue
        for n, line in enumerate(text.splitlines(), 1):
            ll = line.lower()
            for w in WORDS:
                if w in ll:
                    hits[w].append((str(p.relative_to(ROOT)), n, " ".join(line.split())[:150]))
    return hits


def main():
    if "--reuse" not in sys.argv:
        run_lean()
    cs = load()
    name = {c["n"]: c["i"] for c in cs}
    theirs = [c for c in cs if c["s"] == 1]
    ours = [c for c in cs if c["s"] == 2]
    skipped = json.loads((WORK / "their_skipped.json").read_text()) if (WORK / "their_skipped.json").exists() else []
    used_by = collections.defaultdict(set)
    for c in cs:
        for j in c["u"]:
            used_by[j].add(c["i"])
    root = name[THEIR_ROOT]
    on = closure(cs, [root])
    n_thm = sum(c["thm"] for c in theirs)
    n_on = sum(cs[i]["thm"] for i in on)

    tot = collections.Counter(c["sec"] for c in theirs if c["thm"])
    onc = collections.Counter(cs[i]["sec"] for i in on if cs[i]["thm"])
    mods = collections.defaultdict(set)
    for c in theirs:
        mods[c["sec"]].add(c["m"])
    ours_use = collections.Counter()
    ours_mods = collections.defaultdict(set)
    for c in theirs:
        us = [j for j in used_by.get(c["i"], ()) if cs[j]["s"] == 2]
        if us:
            ours_use[c["sec"]] += 1
            for j in us:
                ours_mods[c["sec"]].add(cs[j]["m"].split(".")[-1])

    # section to section, on the proof
    edge = collections.Counter()
    for i in on:
        a = cs[i]["sec"]
        for j in cs[i]["u"]:
            if cs[j]["s"] == 1 and cs[j]["sec"] != a:
                edge[(a, cs[j]["sec"])] += 1
    consumers = collections.defaultdict(collections.Counter)
    suppliers = collections.defaultdict(collections.Counter)
    for (a, b), n in edge.items():
        consumers[b][a] += n
        suppliers[a][b] += n

    sec_idx = collections.defaultdict(list)
    for c in theirs:
        sec_idx[c["sec"]].append(c["i"])
    kernel = set(i for s in SIDES["kernel"][1] for i in sec_idx[s])

    L = []
    w = L.append
    w("# THEIR_WIRING — the submission's proof as a graph")
    w("")
    w("Generated by `scripts/their_wiring.py` on %s from the compiled Lean (`scripts/their_wiring_body.lean`). "
      "Do not edit; regenerate. Tom, 2026-11-17: \"we're not looking at their other seciotn and wiring\"."
      % datetime.date.today().isoformat())
    w("")
    w("`dag/graph.jsonl` and `ROUTES.md` have the theorems of `YMGap/` and stop at the submission's. This page is "
      "the other side, read the same way: every constant of `YM.*` and of the submission's top-level files, and "
      "what its type and its proof use. Mathlib is not followed. A **section** is a top-level folder of `YM/`, or "
      "a named result folder under one (`Next/MULTISOURCE`).")
    if skipped:
        w("")
        w("Not read on our side, because it had no compiled output when this ran: %s."
          % ", ".join("`%s`" % m for m in skipped))
    w("")
    w("## In numbers")
    w("")
    w("- Their library as copied here: **%d theorems** in %d modules, %d sections (Lean's own lemmas not counted)."
      % (n_thm, len(set(c["m"] for c in theirs)), len(tot)))
    w("- The proof of `%s` uses **%d** of them (%.0f%%). **%d are compiled in and not used by it.**"
      % (THEIR_ROOT, n_on, 100.0 * n_on / n_thm, n_thm - n_on))
    w("- `YMGap/`: %d theorems. They use %d constants of the submission directly, in %d of its %d sections."
      % (sum(c["thm"] for c in ours), sum(ours_use.values()), len(ours_use), len(tot)))
    w("")
    w("## The top of their proof")
    w("")
    w("The theorems each of these uses directly (theirs only). `jointExistence` keeps the first clause of "
      "`constructed` and drops the rest; `constructed` restates `YM.Nonperturbative.existence` "
      "(`YM/Nonperturbative/Headlines.lean`), whose statement is `Headline.WilsonExistence` "
      "(`HeadlineSpec.lean`).")
    w("")
    for nm in [THEIR_ROOT, "YangMills.constructed", "YM.Nonperturbative.existence",
               "YM.Nonperturbative.continuum_with_position_tests", "YM.Independent.constructionRun"]:
        if nm not in name:
            continue
        deps = sorted(cs[j]["n"] for j in cs[name[nm]]["u"] if cs[j]["s"] == 1 and cs[j]["thm"])
        w("- `%s` (`%s`): %s" % (nm, cs[name[nm]]["m"], ", ".join("`%s`" % d for d in deps) or "none"))
    w("")
    w("## Their time-slice kernel in their own proof")
    w("")
    w("The kernel of one step in time is in `YM/Slice/` and `YM/TimeKernel/` (%d theorems). "
      "**Does the proof of each section reach it?** The number of constants of the kernel reached from the "
      "section, through everything of theirs:" % sum(tot[s] for s in SIDES["kernel"][1]))
    w("")
    w("| section | constants of the kernel reached |")
    w("|---|---|")
    order = ["OS", "Heat", "Ground", "Hilbert", "Spectral", "Phase", "EveryPhase", "Euclid", "Paley", "Mink",
             "RG", "Source", "Vac", "Wilson", "Dash", "Cells", "Extraction", "FullVolume", "OPE",
             "TraceExtension", "Work"]
    for s in order:
        if s in sec_idx:
            w("| `%s` | %d |" % (s, len(closure(cs, sec_idx[s]) & kernel)))
    w("")
    iface = []
    for i in kernel:
        us = [j for j in used_by.get(i, ()) if cs[j]["s"] == 1 and cs[j]["sec"] not in SIDES["kernel"][1]]
        if us and not cs[i]["x"]:
            iface.append((len(us), cs[i]["n"], cs[i]["k"], collections.Counter(cs[j]["sec"] for j in us)))
    w("**What the rest of their library takes from the kernel:** %d constants (t a theorem, d a definition, "
      "i a structure), with the sections that use each." % len(iface))
    w("")
    w("| uses | | constant | used by |")
    w("|---|---|---|---|")
    for n, nm, k, secs in sorted(iface, reverse=True):
        w("| %d | %s | `%s` | %s |" % (n, k, nm, ", ".join("`%s` %d" % (a, b) for a, b in secs.most_common(6))))
    w("")
    w("## Their sections: size, how much the proof uses, what `YMGap/` uses")
    w("")
    w("`on` = theorems the proof of `%s` uses; `ours` = constants of the section that `YMGap/` uses directly."
      % THEIR_ROOT)
    w("")
    w("| section | modules | theorems | on | off | ours | fed by (on the proof) | feeds |")
    w("|---|---|---|---|---|---|---|---|")
    for s in sorted(tot, key=lambda s: -tot[s]):
        fed = ", ".join("`%s`" % a for a, _ in suppliers[s].most_common(4))
        feeds = ", ".join("`%s`" % a for a, _ in consumers[s].most_common(4))
        w("| `%s` | %d | %d | %d | %d | %s | %s | %s |" % (
            s, len(mods[s]), tot[s], onc.get(s, 0), tot[s] - onc.get(s, 0), ours_use.get(s, 0) or "", fed, feeds))
    w("")
    w("## What `YMGap/` uses of theirs")
    w("")
    w("| their section | constants used | of our modules | |")
    w("|---|---|---|---|")
    for s, n in ours_use.most_common():
        ms = sorted(ours_mods[s])
        w("| `%s` | %d | %d | %s |" % (s, n, len(ms), ", ".join(ms[:8]) + (" …" if len(ms) > 8 else "")))
    w("")
    w("## What the statements of `YMGap/` are about")
    w("")
    w("A statement is *about* a side when its type reaches a constant of that side through definitions (proofs "
      "are not followed). The sides:")
    w("")
    for k, (what, secs) in SIDES.items():
        w("- **%s**: %s (%s)." % (k, what, ", ".join("`%s`" % s for s in sorted(secs))))
    w("")
    sig = collections.Counter()
    ex = collections.defaultdict(list)
    for c in ours:
        if c["thm"]:
            k = key_of(about(cs, c["i"]))
            sig[k] += 1
            ex[k].append(c["n"])
    w("| the statement is about | theorems of `YMGap/` |")
    w("|---|---|")
    for k, n in sig.most_common():
        w("| %s | %d |" % (k or "none of these: abstract, or our own objects", n))
    w("")
    w("**The statements that join the kernel to the limit or to the Osterwalder–Schrader side.** Theorems:")
    w("")
    for k in sig:
        if "kernel" in k and ("limit" in k or "os" in k):
            w("- *%s* (%d): %s" % (k, sig[k], ", ".join("`%s`" % n for n in sorted(ex[k]))))
    w("")
    w("Definitions of ours whose body joins them (the statements through which those theorems pass):")
    w("")
    for c in sorted(ours, key=lambda c: c["n"]):
        if c["k"] == "d" and not c["x"] and "match_" not in c["n"]:
            a = about(cs, c["i"], with_value=True)
            if "kernel" in a and ("limit" in a or "os" in a):
                w("- `%s` (%s)" % (c["n"], key_of(a)))
    w("")
    w("## The words of a gap, in their source")
    w("")
    w("Every line of the %d files of `YM/` that contains one of: %s." % (
        sum(1 for _ in (ROOT / "YM").rglob("*.lean")), ", ".join("\"%s\"" % x for x in WORDS)))
    w("")
    hits = word_hits()
    for x in WORDS:
        w("- \"%s\": %d line%s" % (x, len(hits[x]), "" if len(hits[x]) == 1 else "s"))
        for p, n, line in hits[x]:
            w("    - `%s:%d` — %s" % (p, n, line))
    w("")
    OUT.write_text("\n".join(L) + "\n")
    print("their wiring: %d theorems of theirs, %d on the proof of %s, %d off; wrote %s"
          % (n_thm, n_on, THEIR_ROOT, n_thm - n_on, OUT.relative_to(ROOT)))


if __name__ == "__main__":
    main()
