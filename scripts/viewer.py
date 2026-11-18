#!/usr/bin/env python3
"""scripts/viewer.py — write dag/viewer/index.html, the statement graph of ym_gap: a self-contained clickable view
of the theorems of YMGap/, the statements they assume and conclude, and the doors to the terminal.

A port of rh-lean's `scripts/viewer.py` (its look, its routing, its side panel, its layered graph drawing, its
search and area filter). What changes is the data and the words (the words of dag/README.md):

- A node is a theorem of YMGap/ (a row of dag/graph.jsonl). *the sorry*: its own proof is the `sorry`. *from the
  sorry*: its proof reaches it. *door*: its conclusion is the terminal `YangMills.JointExistenceWithGap`.
  *equivalence*: an `↔` between two statements. *on the root's path*: reached through deps from
  `YangMills.jointExistenceWithGap` (the terminal proved from the sorry). *on a route*: some door's proof reaches it.
  *end result*: no theorem of YMGap/ uses it and no door uses it.
- A statement (a row of dag/statements.jsonl) has its own view `#/stmt/<full name>`: the docstring as written, the
  value as Lean prints it, the computed status, what proves it, what it implies and is implied by, its route to the
  terminal, and the theorems that assume or conclude it.
- The area of a theorem is the area of its module, from `AREAS` in scripts/graph.py (imported, not copied).
- Module titles are the first headings of the module docstrings, read from the source text (graph.source_info).

No status is typed in: every flag is read from dag/graph.jsonl and dag/statements.jsonl through viewlib.lean().
No library: the page is HTML, CSS and JS inline. Run from the ym_gap folder with /usr/bin/python3 (standard
library only). It does not run scripts/graph.py; regenerate dag/ first when the Lean changed."""
import html
import json
import os
import sys

import graph
import viewlib as V


def main():
    L = V.lean()
    T, S = L['T'], L['S']
    info, root_imports = graph.source_info()

    # areas: the table of scripts/graph.py; a module it misses goes to "Unfiled"
    areas = [{'k': k, 't': t, 's': t.split(':')[0].strip()} for k, t, _ in graph.AREAS]
    area_of = {}
    for a, (_, _, names) in enumerate(graph.AREAS):
        for n in names.split():
            area_of['YMGap.' + n] = a
    mods_all = sorted(set(info) | {t['module'] for t in T.values()})
    if any(m not in area_of for m in mods_all):
        areas.append({'k': 'unfiled', 't': 'Unfiled: modules with no area in scripts/graph.py', 's': 'Unfiled'})
        for m in mods_all:
            area_of.setdefault(m, len(areas) - 1)

    mods = [{'m': m[len('YMGap.'):], 't': info.get(m, {}).get('title', ''), 'ar': area_of[m],
             'a': m in L['absent'], 'r': m in root_imports, 'ln': info.get(m, {}).get('lines', 0)} for m in mods_all]
    midx = {m: k for k, m in enumerate(mods_all)}

    names = sorted(T)
    idx = {n: i for i, n in enumerate(names)}
    snames = sorted(S)
    sidx = {n: k for k, n in enumerate(snames)}
    closed = {n for n in S if S[n]['arity'] == 0}
    unresolved = []

    def ti(n):
        if n in idx:
            return idx[n]
        unresolved.append(n)
        return None

    def si(n):
        if n in sidx:
            return sidx[n]
        unresolved.append(n)
        return None

    # the root's path: everything reached through deps from the terminal proved from the sorry
    live, st = set(), [V.ROOT_THEOREM]
    while st:
        x = st.pop()
        if x in live or x not in T:
            continue
        live.add(x)
        st += T[x]['deps']

    # the sorry theorems each theorem reaches through deps (memoised, iteratively)
    sorry_set = {n for n, t in T.items() if t['sorry']}
    reach = {}
    for n0 in names:
        if n0 in reach:
            continue
        stack = [(n0, iter(T[n0]['deps']))]
        acc = {n0: set()}
        while stack:
            v, it = stack[-1]
            w = next(it, None)
            if w is None:
                stack.pop()
                r = acc.pop(v)
                reach[v] = r
                if stack:
                    acc[stack[-1][0]] |= r | ({v} & sorry_set)
                continue
            if w not in T:
                continue
            if w in reach:
                acc[v] |= reach[w] | ({w} & sorry_set)
            elif w not in acc:
                acc[w] = set()
                stack.append((w, iter(T[w]['deps'])))
    mismatch = [n for n in names if bool(reach[n]) != (T[n]['reaches_sorry'] and not T[n]['sorry'])]

    # the doors whose proofs reach each theorem
    ub = {n: [] for n in names}
    for d in L['doors']:
        seen, st = set(), list(T[d]['deps'])
        while st:
            v = st.pop()
            if v in seen or v not in T:
                continue
            seen.add(v)
            st += T[v]['deps']
        for v in seen:
            if v != d:
                ub[v].append(d)

    nodes, assumers, concluders, eq_of = [], {}, {}, {}
    for n in names:
        t = T[n]
        ass = sorted({sidx[s] for s in set(t['hyp_heads']) | set(t['hyp_stmts']) if s in sidx})
        cs = sidx.get(t['concl_head'], -1) if t['concl_head'] else -1
        eq = bool(t['iff'] and t['iff_left'] in S and t['iff_right'] in S)
        x = {'n': n, 'ns': n.rsplit('.', 1)[0] if '.' in n else '', 'm': midx[t['module']],
             'o': t['sorry'], 'rs': t['reaches_sorry'], 'd': t['concl_head'] == V.TERMINAL, 'e': eq,
             'l': n in live, 'h': t['hyps'], 'c': t['concl'],
             'ro': sorted(idx[s] for s in reach[n] if s != n) or ([idx[s] for s in sorted(sorry_set) if s != n]
                                                                 if t['reaches_sorry'] and not t['sorry'] else []),
             'ub': sorted(idx[d] for d in ub[n]), 'dp': sorted(idx[d] for d in t['deps'] if d in idx),
             'ar': area_of[t['module']], 'as': ass, 'cs': cs,
             'en': L['users'].get(n, 0) == 0 and n not in L['on_route']}
        if eq:
            x['eq'] = [sidx[t['iff_left']], sidx[t['iff_right']]]
            for s in (t['iff_left'], t['iff_right']):
                eq_of.setdefault(s, []).append(idx[n])
        if t['concl_head'] == V.TERMINAL:
            x['ax'] = t['axioms'] or []
        for s in ass:
            assumers.setdefault(s, []).append(idx[n])
        if cs >= 0:
            concluders.setdefault(cs, []).append(idx[n])
        nodes.append(x)

    def steps(lst, key):
        out = []
        for e in lst or []:
            a, b = si(e[key]), ti(e['by'])
            if a is None or b is None:
                continue
            out.append({'s': a, 'by': b, 'w': [k for k in (si(w) for w in e['with']) if k is not None]})
        return out

    stmts = []
    for k, n in enumerate(snames):
        s = S[n]
        status = ('predicate' if s['arity'] else s.get('status', 'defined'))
        stmts.append({
            'n': n, 'm': midx.get(s['module'], -1), 'ar': s['arity'], 'dh': V.block(s['doc']) if s['doc'] else '',
            'fs': V.inline(graph.first_sentence(s['doc'])) if s['doc'] else '', 'v': s['value'], 'st': status,
            'pb': [i for i in (ti(p) for p in s.get('proved_by', [])) if i is not None],
            'im': steps(s.get('implies'), 'to'), 'ib': steps(s.get('implied_by'), 'from'),
            'rt': steps(s['route'], 'to') if s.get('route') is not None else None,
            'ua': assumers.get(k, []), 'uc': concluders.get(k, []), 'eq': eq_of.get(n, [])})

    counts = {'theorems': len(T), 'statements': len(S), 'closed': len(closed), 'predicates': len(S) - len(closed),
              'doors': len(L['doors']), 'sorry': len(sorry_set), 'edges': sum(len(x['dp']) for x in nodes),
              'live': len(live), 'on_route': len(L['on_route']), 'ends': sum(1 for x in nodes if x['en']),
              'modules': sum(1 for m in mods if not m['a']), 'equivs': sum(1 for x in nodes if x['e'])}
    data = {'areas': areas, 'mods': mods, 'nodes': nodes, 'stmts': stmts, 'root': V.ROOT_THEOREM,
            'open': V.OPEN_THEOREM, 'terminal': V.TERMINAL, 'read_on': L['read_on'],
            'absent': [m[len('YMGap.'):] for m in L['absent']], 'counts': counts}
    blob = json.dumps(data, ensure_ascii=False, separators=(',', ':')).replace('</', '<\\/')
    pages = ''.join(f'<a href="{html.escape(h)}">{html.escape(t)}</a>' for h, t in V.PAGES
                    if h.split('#')[0] != 'index.html')
    page = (TEMPLATE.replace('__TITLE__', 'ym_gap · statement graph').replace('__PAGES__', pages)
            .replace('__FOOT__', V.footer('The graph, the routes and every flag below are read from Lean\'s output; '
                                          'the area of a module is the table <code>AREAS</code> of '
                                          '<code>scripts/graph.py</code>, a reading aid that carries no status.'))
            .replace('/*__DATA__*/', blob))
    V.write('index.html', page)
    print(f'statement graph: {counts["theorems"]} theorems in {counts["modules"]} modules, {counts["statements"]} '
          f'statements ({counts["closed"]} closed, {counts["predicates"]} predicates), {counts["edges"]} direct edges, '
          f'{counts["doors"]} doors, {counts["sorry"]} sorry, {counts["live"]} on the root\'s path, '
          f'{counts["on_route"]} on a route, {counts["ends"]} end results, {counts["equivs"]} equivalences; '
          f'absent from the reading: {", ".join(data["absent"]) or "none"}; read on {L["read_on"]}')
    if unresolved:
        print(f'names in statements.jsonl not in the reading: {len(unresolved)}: {", ".join(sorted(set(unresolved)))}')
    if mismatch:
        print(f'theorems whose reaches_sorry differs from the deps walk: {len(mismatch)} '
              f'(reaches_sorry follows every constant of YMGap/, deps only theorems)')


TEMPLATE = r'''<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>__TITLE__</title>
<style>
:root{
  --bg:#f7f7f5; --panel:#ffffff; --ink:#1d1f23; --muted:#62666e; --line:#d9dad6; --soft:#eeeeea;
  --accent:#2a5bd7; --open:#c2410c; --open-bg:#fff1e8; --sealed:#2f7d4f; --sealed-bg:#ecf6ef;
  --door:#2a5bd7; --door-bg:#eaf0ff; --equiv:#7c3aed; --equiv-bg:#f3edff; --live:#b7791f; --live-bg:#fff7e3; --loose:#8a8f98;
  --edge:#b9bbc0; --edge-hi:#2a5bd7; --shadow:0 1px 2px rgba(0,0,0,.06);
  --mono:ui-monospace,SFMono-Regular,Menlo,Consolas,"DejaVu Sans Mono",monospace;
  --sans:-apple-system,BlinkMacSystemFont,"Segoe UI",Inter,Roboto,Helvetica,Arial,sans-serif;
}
@media (prefers-color-scheme: dark){
  :root:not([data-theme="light"]){
    --bg:#15171a; --panel:#1d2024; --ink:#e6e7e9; --muted:#9aa0a8; --line:#33373d; --soft:#25282d;
    --accent:#7aa2ff; --open:#ff9b6a; --open-bg:#3a2419; --sealed:#6fcf97; --sealed-bg:#1b2d22;
    --door:#7aa2ff; --door-bg:#1c2540; --equiv:#b794f6; --equiv-bg:#2a2140; --live:#f2c35b; --live-bg:#33290f; --loose:#80868f;
    --edge:#4a4f57; --edge-hi:#7aa2ff; --shadow:none;
  }
}
:root[data-theme="dark"]{
  --bg:#15171a; --panel:#1d2024; --ink:#e6e7e9; --muted:#9aa0a8; --line:#33373d; --soft:#25282d;
  --accent:#7aa2ff; --open:#ff9b6a; --open-bg:#3a2419; --sealed:#6fcf97; --sealed-bg:#1b2d22;
  --door:#7aa2ff; --door-bg:#1c2540; --equiv:#b794f6; --equiv-bg:#2a2140; --live:#f2c35b; --live-bg:#33290f; --loose:#80868f;
  --edge:#4a4f57; --edge-hi:#7aa2ff; --shadow:none;
}
*{box-sizing:border-box}
html,body{margin:0;background:var(--bg);color:var(--ink);font:15px/1.5 var(--sans)}
a{color:var(--accent);text-decoration:none} a:hover{text-decoration:underline}
header{position:sticky;top:0;z-index:5;background:var(--panel);border-bottom:1px solid var(--line);padding:5px 12px;
  display:flex;flex-wrap:nowrap;gap:10px;align-items:center}
header h1{font-size:14px;margin:0;font-weight:650;white-space:nowrap}
nav{display:flex;gap:2px}
#nav{flex:1;min-width:0;overflow-x:auto;white-space:nowrap;scrollbar-width:thin;
  -webkit-mask-image:linear-gradient(90deg,#000 94%,transparent);mask-image:linear-gradient(90deg,#000 94%,transparent)}
nav a{padding:3px 8px;border-radius:6px;color:var(--ink);font-size:13px;white-space:nowrap}
header details{position:relative;flex:none}
header summary{list-style:none;cursor:pointer;font-size:13px;padding:3px 10px;border:1px solid var(--line);border-radius:6px;white-space:nowrap}
header summary::-webkit-details-marker{display:none}
header details nav{position:absolute;right:0;top:calc(100% + 6px);flex-direction:column;background:var(--panel);border:1px solid var(--line);
  border-radius:10px;padding:6px;box-shadow:0 6px 24px rgba(0,0,0,.16);min-width:200px;z-index:6}
@media (max-width:700px){header h1{display:none}}
nav a.on{background:var(--soft);font-weight:600}
nav a:hover{text-decoration:none;background:var(--soft)}
.hist{display:flex;gap:4px}
.hist button,.btn{font:inherit;font-size:13px;padding:4px 10px;border:1px solid var(--line);background:var(--panel);
  color:var(--ink);border-radius:6px;cursor:pointer}
.hist button:hover,.btn:hover{background:var(--soft)}
.btn.on{background:var(--soft);font-weight:600}
#q{font:inherit;font-size:13px;padding:3px 10px;border:1px solid var(--line);border-radius:6px;background:var(--bg);
  color:var(--ink);flex:0 1 190px;min-width:100px}
#wrap{display:grid;grid-template-columns:minmax(0,1fr) 440px;gap:0;min-height:calc(100vh - var(--hdr,40px))}
#main{padding:18px 20px 30px;min-width:0}
#side{border-left:1px solid var(--line);background:var(--panel);padding:16px 18px 60px;position:sticky;top:var(--hdr,40px);
  height:calc(100vh - var(--hdr,40px));overflow:auto}
@media (max-width:1000px){#wrap{grid-template-columns:1fr}#side{position:static;height:auto;border-left:0;border-top:1px solid var(--line)}}
h2{font-size:20px;margin:4px 0 6px;font-weight:650}
h3{font-size:15px;margin:22px 0 8px;font-weight:650}
.sub{color:var(--muted);font-size:14px;margin:0 0 14px;max-width:920px}
.mono,code,pre{font-family:var(--mono);font-size:12.5px}
code{overflow-wrap:anywhere}
pre{white-space:pre-wrap;word-break:break-word;margin:0;line-height:1.45}
.badge{display:inline-block;font-size:11.5px;font-weight:600;padding:1px 7px;border-radius:999px;margin-right:4px;
  border:1px solid transparent;vertical-align:1px;white-space:nowrap;font-family:var(--sans)}
.b-open{color:var(--open);background:var(--open-bg);border-color:var(--open)}
.b-sealed{color:var(--sealed);background:var(--sealed-bg)}
.b-door{color:var(--door);border-color:var(--door)}
.b-route{color:var(--door);background:var(--door-bg)}
.b-equiv{color:var(--equiv);background:var(--equiv-bg)}
.b-hyp{color:var(--equiv);background:var(--equiv-bg)}
.b-live{color:var(--live);background:var(--live-bg);border-color:var(--live)}
.b-root{color:var(--live);border-color:var(--live)}
.b-loose{color:var(--loose);border-color:var(--loose)}
.b-stmt{color:var(--muted);border-color:var(--line)}
.v-inc{color:var(--muted);border-color:var(--line)}
.b-absent{color:var(--muted);border-color:var(--line);border-style:dashed}
.card{background:var(--panel);border:1px solid var(--line);border-radius:10px;padding:12px 14px;margin:0 0 10px;box-shadow:var(--shadow)}
.card .title{font-family:var(--mono);font-size:13.5px;font-weight:600;word-break:break-all}
.card .meta{color:var(--muted);font-size:13px;margin:2px 0 6px}
.hyp{border-left:3px solid var(--line);padding:2px 0 2px 10px;margin:4px 0}
.goal{border-left:3px solid var(--door);padding:2px 0 2px 10px;margin:6px 0 0}
.inputs{display:grid;grid-template-columns:repeat(auto-fill,minmax(260px,1fr));gap:8px}
.input{border:1.5px dashed var(--open);background:var(--open-bg);border-radius:8px;padding:8px 10px}
.input.inst{border-color:var(--line);background:var(--soft)}
.input .k{font-size:11.5px;color:var(--muted);font-family:var(--sans);margin-bottom:3px}
.chip{display:inline-block;font-family:var(--mono);font-size:12px;padding:2px 8px;margin:2px 4px 2px 0;border-radius:6px;
  background:var(--soft);border:1px solid var(--line);color:var(--ink);cursor:pointer;word-break:break-all;text-align:left}
.chip:hover{border-color:var(--accent);text-decoration:none}
.chip.open{border-color:var(--open);color:var(--open)}
.chip.door{border-color:var(--door)}
.chip.st{background:var(--panel);border-style:dashed;border-color:var(--equiv)}
.chip.sel{outline:2px solid var(--accent)}
.grid2{display:grid;grid-template-columns:1fr 1fr;gap:12px}
@media (max-width:700px){.grid2{grid-template-columns:1fr}}
table{border-collapse:collapse;width:100%;font-size:14px}
th,td{text-align:left;padding:6px 8px;border-bottom:1px solid var(--line);vertical-align:top}
th{font-size:12.5px;color:var(--muted);font-weight:600}
td.num,th.num{text-align:right;font-variant-numeric:tabular-nums}
tr.ns-top{cursor:pointer} tr.ns-top:hover td{background:var(--soft)}
details{margin:4px 0} summary{cursor:pointer;color:var(--ink)} summary::marker{color:var(--muted)}
.tree ul{list-style:none;margin:0;padding-left:18px;border-left:1px solid var(--line)}
.tree>ul{padding-left:0;border-left:0}
.tree li{margin:2px 0}
.tree .chip{word-break:normal;overflow-wrap:anywhere}
.tree .tog{display:inline-block;width:16px;color:var(--muted);cursor:pointer;user-select:none;font-family:var(--mono)}
.tree .seen{color:var(--muted);font-size:12px}
.gbox{background:var(--panel);border:1px solid var(--line);border-radius:10px;overflow:auto;max-height:72vh;position:relative}
.gbox svg{display:block}
.gtools{display:flex;gap:6px;align-items:center;flex-wrap:wrap;margin:0 0 8px;font-size:13px;color:var(--muted)}
svg .nd rect{fill:var(--panel);stroke:var(--line);stroke-width:1.2}
svg .nd.sealed rect{fill:var(--sealed-bg);stroke:var(--sealed)}
svg .nd.fromsorry rect{fill:var(--live-bg);stroke:var(--live)}
svg .nd.open rect{fill:var(--open-bg);stroke:var(--open);stroke-width:2}
svg .nd.door rect{stroke:var(--door);stroke-width:2}
svg .nd.equiv rect{fill:var(--equiv-bg);stroke:var(--equiv)}
svg .nd.focus rect{stroke:var(--accent);stroke-width:3}
svg .nd.sel rect{stroke:var(--accent);stroke-width:3}
svg .nd text{fill:var(--ink);font-family:var(--mono);font-size:11.5px}
svg .nd text.ns{fill:var(--muted);font-size:10px}
svg .nd{cursor:pointer}
svg .nd .livebar{fill:var(--live)}
svg path.e{fill:none;stroke:var(--edge);stroke-width:1.2}
svg path.e.hi{stroke:var(--edge-hi);stroke-width:2}
svg .more text{fill:var(--muted);font-size:11px;font-family:var(--sans)}
.legend{display:flex;flex-wrap:wrap;gap:8px 16px;font-size:13px;color:var(--muted);align-items:center}
.sw{display:inline-block;width:22px;height:13px;border-radius:3px;vertical-align:-2px;margin-right:5px;border:1.5px solid var(--line);background:var(--panel)}
.sw.open{background:var(--open-bg);border-color:var(--open)} .sw.sealed{background:var(--sealed-bg);border-color:var(--sealed)}
.sw.fromsorry{background:var(--live-bg);border-color:var(--live)}
.sw.door{border-color:var(--door);border-width:2px} .sw.equiv{background:var(--equiv-bg);border-color:var(--equiv)}
.sw.live{border-left:5px solid var(--live)}
.sw.st{border-style:dashed;border-color:var(--equiv)}
#side h2{font-size:15px;font-family:var(--mono);word-break:break-all;margin-top:0}
#side .sec{margin:14px 0 4px;font-size:12px;font-weight:650;color:var(--muted);text-transform:uppercase;letter-spacing:.04em}
#side .empty{color:var(--muted);font-size:13.5px}
.prose{font-size:14px;line-height:1.55;max-width:920px}
.prose p{margin:0 0 8px}
.doc p{margin:0 0 8px} .doc p.li{padding-left:26px;text-indent:-26px} .doc p.li2{margin-left:26px}
.doc .mk{display:inline-block;min-width:22px;text-indent:0;color:var(--muted);font-family:var(--mono);font-size:12.5px}
.doc p.quote{border-left:3px solid var(--line);padding-left:12px;color:var(--muted)}
.doc pre.cc,pre.val{white-space:pre-wrap;font-size:11.5px;line-height:1.4;color:var(--muted);overflow-wrap:anywhere}
.note{font-size:12.5px;color:var(--muted)}
.kpi{display:flex;gap:10px;flex-wrap:wrap;margin:6px 0 16px}
.kpi div{background:var(--panel);border:1px solid var(--line);border-radius:8px;padding:6px 12px;font-size:13px;color:var(--muted)}
.kpi b{display:block;font-size:18px;color:var(--ink);font-variant-numeric:tabular-nums}
.chip.ar{border-left:4px solid var(--ac,var(--line))}
.dim{opacity:.22}
svg .nd.dim{opacity:.18}
svg .nd .arbar{stroke:none}
#af{font:inherit;font-size:13px;padding:3px 6px;flex:0 1 auto;min-width:0;max-width:170px;border:1px solid var(--line);border-radius:6px;background:var(--bg);color:var(--ink)}
.aleg{display:flex;flex-wrap:wrap;gap:6px 8px;margin:0 0 12px}
.aleg a{display:inline-flex;gap:6px;align-items:center;font-size:13px;padding:3px 10px;border:1px solid var(--line);border-radius:999px;color:var(--ink);background:var(--panel)}
.aleg a.on{border-color:var(--accent);font-weight:600;background:var(--soft)}
.aleg a:hover{text-decoration:none;background:var(--soft)}
.dot{display:inline-block;width:10px;height:10px;border-radius:50%;background:var(--ac,var(--loose))}
.abadge{display:inline-flex;gap:5px;align-items:center;font-size:12px;color:var(--muted);margin-right:6px}
.livebanner{border:1.5px solid var(--live);background:var(--live-bg);border-radius:10px;padding:10px 14px;margin:8px 0 12px;max-width:920px}
.opennote{border-left:3px solid var(--open);padding:2px 0 2px 12px;margin:0 0 12px;max-width:920px}
.abar{display:flex;height:12px;border-radius:6px;overflow:hidden;border:1px solid var(--line);margin:4px 0 8px}
.abar span{display:block;height:100%}
.steps{margin:4px 0;padding:0;list-style:none}
.steps li{margin:3px 0;font-size:13.5px}
#foot{color:var(--muted);font-size:12.5px;border-top:1px solid var(--line);padding:12px 20px 40px}
</style>
</head>
<body>
<header>
  <h1>__TITLE__</h1>
  <nav id="nav">
    <a href="#/live" data-v="live">0 · The terminal</a>
    <a href="#/routes" data-v="routes">1 · Doors</a>
    <a href="#route=" data-v="route">Route pages</a>
    <a href="#/stmts" data-v="stmts">Statements</a>
    <a href="#/areas" data-v="areas">Areas</a>
    <a href="#/modules" data-v="modules">Modules</a>
    <a href="#/ends" data-v="ends">End results</a>
    <a href="#/legend" data-v="legend">Legend</a>
  </nav>
  <div class="hist"><button onclick="history.back()" title="Back">&larr;</button><button onclick="history.forward()" title="Forward">&rarr;</button></div>
  <details><summary>Pages ▾</summary><nav id="pages">__PAGES__</nav></details>
  <select id="af" title="Filter by area"></select>
  <input id="q" type="search" placeholder="Search names, module titles…" autocomplete="off">
</header>
<div id="wrap"><main id="main"></main><aside id="side"></aside></div>
<div id="foot">__FOOT__</div>
<script id="data" type="application/json">/*__DATA__*/</script>
<script>
'use strict';
const D = JSON.parse(document.getElementById('data').textContent);
const N = D.nodes, BY = new Map(N.map((x, i) => [x.n, i]));
const SS = D.stmts, SBY = new Map(SS.map((s, k) => [s.n, k]));
const MODS = D.mods, MBY = new Map(MODS.map((m, k) => [m.m, k]));
const RD = N.map(() => []);                       // direct dependents
N.forEach((x, i) => x.dp.forEach(j => RD[j].push(i)));
const USES = N.map(() => []);                     // door -> everything its proof reaches
N.forEach((x, i) => x.ub.forEach(d => USES[d].push(i)));
const ROOT = BY.get(D.root), OPEN = BY.get(D.open), TERM = SBY.get(D.terminal);
const AREAS = D.areas;
const acol = k => AREAS[k] && AREAS[k].k === 'unfiled' ? 'hsl(0 0% 55%)' : `hsl(${Math.round(k * 360 / AREAS.length)} 62% 48%)`;
let AF = -1;                                       // area filter: index into AREAS, -1 = all
try { const v = sessionStorage.getItem('ymgap-area'); if (v !== null && +v >= -1 && +v < AREAS.length) AF = +v; } catch (e) {}
const inArea = i => AF < 0 || N[i].ar === AF;
const AIDX = AREAS.map(() => []);
N.forEach((x, i) => AIDX[x.ar].push(i));
const MIDX = MODS.map(() => []);
N.forEach((x, i) => MIDX[x.m].push(i));
const SMOD = MODS.map(() => []);
SS.forEach((s, k) => { if (s.m >= 0) SMOD[s.m].push(k); });
const areaDot = k => `<span class="dot" style="--ac:${acol(k)}"></span>`;
const areaTag = i => `<a class="abadge" href="#/areas/${enc(AREAS[N[i].ar].k)}">${areaDot(N[i].ar)}${esc(AREAS[N[i].ar].s)}</a>`;
const isClosed = k => SS[k].ar === 0;
const esc = s => String(s).replace(/[&<>"]/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
const short = n => n.startsWith('YangMills.') ? n.slice(10) : n;
const last = n => { const p = n.split('.'); return p[p.length - 1]; };
const tail = (s, k) => s.length > k ? '…' + s.slice(s.length - k + 1) : s;
const cut = (s, k) => s.length > k ? s.slice(0, k - 1) + '…' : s;
const enc = encodeURIComponent;
const byN = (a, b) => (N[a].n < N[b].n ? -1 : 1);
const byS = (a, b) => (SS[a].n < SS[b].n ? -1 : 1);
const modOf = i => MODS[N[i].m];
const modLink = k => `<a href="#/modules/${enc(MODS[k].m)}"><code>${esc(MODS[k].m)}</code></a>`;
const srcHref = k => `../../YMGap/${MODS[k].m}.lean`;
const plural = (n, w, ws) => `${n} ${n === 1 ? w : (ws || w + 's')}`;

// ---------- routing ----------
let SEL = null;
function parseHash(){
  const raw = location.hash;
  if (raw.startsWith('#route=')){                  // #route=<door name>  (empty = the route index)
    const [rp, rq] = raw.slice(7).split('&sel=');
    return {view: 'route', arg: decodeURIComponent(rp), sel: rq ? decodeURIComponent(rq) : null};
  }
  const h = raw.replace(/^#\/?/, '');
  const [path, qs] = h.split('&sel=');
  const k = path.indexOf('/');
  const view = (k < 0 ? path : path.slice(0, k)) || 'live';
  let arg = '';
  try { arg = k < 0 ? '' : decodeURIComponent(path.slice(k + 1)); } catch (e) { arg = path.slice(k + 1); }
  return {view, arg, sel: qs ? decodeURIComponent(qs) : null};
}
function viewHash(view, arg){ if (view === 'route') return '#route=' + enc(arg || ''); return '#/' + view + (arg ? '/' + enc(arg) : ''); }
function go(view, arg){ location.hash = viewHash(view, arg); }
function select(i){ // select keeps the current view, adds &sel= to the hash (so back/forward work)
  const {view, arg} = parseHash();
  location.hash = viewHash(view, arg) + '&sel=' + enc(N[i].n);
}
function openNode(i){ go(N[i].d || N[i].e ? 'door' : 'node', N[i].n); }
window.addEventListener('hashchange', render);
let clickT = null;
document.addEventListener('click', ev => {
  const r = ev.target.closest && ev.target.closest('tr[data-href]');
  if (r && !ev.target.closest('a')){ location.hash = r.dataset.href; return; }
  const a = ev.target.closest && ev.target.closest('[data-i]');
  if (!a) return;
  ev.preventDefault();
  const i = +a.dataset.i;
  if (a.dataset.go || ev.metaKey || ev.ctrlKey) return openNode(i);
  clearTimeout(clickT); clickT = setTimeout(() => select(i), ev.detail > 1 ? 1e9 : 220);
});
document.addEventListener('dblclick', ev => { const a = ev.target.closest && ev.target.closest('[data-i]'); if (a){ ev.preventDefault(); clearTimeout(clickT); openNode(+a.dataset.i); } });
const qEl = document.getElementById('q');
let qT = null;
qEl.addEventListener('input', () => { clearTimeout(qT); qT = setTimeout(() => { if (qEl.value.trim()) go('search', qEl.value.trim()); }, 250); });
qEl.addEventListener('keydown', e => { if (e.key === 'Enter' && qEl.value.trim()) go('search', qEl.value.trim()); });

function chip(i, opts){
  const x = N[i]; const cls = ['chip']; if (x.o) cls.push('open'); if (x.d || x.e) cls.push('door'); if (SEL === i) cls.push('sel');
  const label = opts && opts.full ? x.n : (opts && opts.label) || short(x.n);
  cls.push('ar'); if (!inArea(i)) cls.push('dim');
  return `<a href="${viewHash(x.d || x.e ? 'door' : 'node', x.n)}" class="${cls.join(' ')}" style="--ac:${acol(x.ar)}" data-i="${i}" title="${esc(x.n)} — ${esc(modOf(i).m)} — ${esc(AREAS[x.ar].s)}">${esc(label)}</a>`;
}
const SCLS = {'proved': 'b-sealed', 'open: the sorry': 'b-open', 'from the sorry': 'b-live', 'hypothesis': 'b-hyp', 'defined': 'v-inc', 'predicate': 'v-inc'};
const sbadge = k => `<span class="badge ${SCLS[SS[k].st] || 'v-inc'}">${esc(SS[k].st)}</span>`;
function schip(k, opts){
  const s = SS[k], label = opts && opts.label || short(s.n);
  return `<a href="#/stmt/${enc(s.n)}" class="chip st" title="statement ${esc(s.n)} — ${esc(s.st)}">${esc(label)}</a>` + (opts && opts.nb ? '' : sbadge(k));
}
function badges(x){
  let b = x.o ? '<span class="badge b-open">the sorry</span>' : x.rs ? '<span class="badge b-live">from the sorry</span>' : '<span class="badge b-sealed">proved</span>';
  if (x.d){ b += '<span class="badge b-door">door</span>'; const c = x.as.filter(isClosed).length; if (c) b += `<span class="badge b-hyp">assumes ${plural(c, 'closed statement')}</span>`; }
  if (x.e) b += '<span class="badge b-equiv">≡ two statements</span>';
  if (x.l) b += '<span class="badge b-root">on the root\'s path</span>';
  if (!x.d && x.ub.length) b += '<span class="badge b-route">on a route</span>';
  if (x.en) b += '<span class="badge b-loose">end result</span>';
  return b;
}
function stmtPre(x, maxHyp){
  let hs = x.h;
  let more = '';
  if (maxHyp && hs.length > maxHyp){ more = `<div class="note">… ${hs.length - maxHyp} more hypotheses</div>`; hs = hs.slice(0, maxHyp); }
  return (hs.length ? hs.map(h => `<div class="hyp"><pre>${esc(h)}</pre></div>`).join('') : '<div class="note">(no explicit hypotheses)</div>') + more +
    `<div class="goal"><pre>⊢ ${esc(x.c)}</pre></div>`;
}
const axLine = x => x.ax ? `<div class="note">axioms (<code>#print axioms</code>): ${x.ax.length ? x.ax.map(a => a === 'sorryAx' ? `<code style="color:var(--open)">${esc(a)}</code>` : `<code>${esc(a)}</code>`).join(', ') : 'none'}</div>` : '';
const assumedHTML = x => x.as.length ? x.as.slice().sort((a, b) => (isClosed(b) - isClosed(a)) || byS(a, b)).map(k => schip(k) + (isClosed(k) ? '' : '<span class="note">(predicate)</span> ')).join(' ') : '<span class="note">no statement</span>';

// ---------- side panel ----------
function readingHTML(){
  const c = D.counts;
  return `<div class="sec">This reading</div><p class="note">Read from Lean on ${esc(D.read_on)}: ${c.theorems} theorems in ${c.modules} modules of <code>YMGap/</code>,
    ${c.statements} statements (${c.closed} closed, ${c.predicates} predicates), ${c.edges} direct edges, ${c.doors} doors, ${c.sorry} <code>sorry</code>
    (${chip(OPEN)}), ${c.live} theorems on the root's path, ${c.on_route} on a route, ${c.ends} end results.
    The terminal ${schip(TERM)} is concluded by ${chip(ROOT)}, whose proof reaches the <code>sorry</code>.</p>
    <p class="note">Modules of <code>YMGap/</code> on disk with no theorem in this reading (not compiled when it was made): ${D.absent.length ? D.absent.map(m => modLink(MBY.get(m))).join(', ') : 'none'}.</p>
    <p class="note">Status is read from <code>dag/graph.jsonl</code> and <code>dag/statements.jsonl</code> (written by <code>scripts/graph.py</code>); nothing is typed by hand.</p>`;
}
function renderSide(){
  const S = document.getElementById('side');
  if (SEL === null){
    S.innerHTML = `<div class="sec">Details</div><p class="empty">Click any theorem to see it here. Double-click (or ⌘/Ctrl-click) opens its own view. A dashed chip is a statement: it opens the statement's view.</p>` + readingHTML() + legendHTML();
    return;
  }
  const i = SEL, x = N[i], mk = x.m;
  const deps = x.dp.slice().sort(byN);
  const rd = RD[i].slice().sort(byN);
  let h = `<h2>${esc(x.n)}</h2><div>${badges(x)}</div>
    <div style="margin-top:8px;display:flex;gap:6px;flex-wrap:wrap">
      <a class="btn" href="${viewHash('node', x.n)}">Neighbourhood graph</a>
      ${x.d || x.e ? `<a class="btn" href="${viewHash('door', x.n)}">Tree and graph</a>` : ''}
      ${x.d ? `<a class="btn" href="${viewHash('route', x.n)}">Route page</a>` : ''}
    </div>
    <div class="sec">Module</div><div>${modLink(mk)} <span class="note">${esc(MODS[mk].t)}</span></div>
    <div style="margin-top:4px"><a class="abadge" href="#/areas/${enc(AREAS[x.ar].k)}">${areaDot(x.ar)}${esc(AREAS[x.ar].t)}</a></div>
    <div class="sec">Lean statement</div>${stmtPre(x)}`;
  h += `<div class="sec">Statements it assumes (${x.as.length})</div><div>${assumedHTML(x)}</div>`;
  h += `<div class="sec">Statement it concludes</div><div>${x.cs >= 0 ? schip(x.cs) : x.e ? schip(x.eq[0]) + ' ↔ ' + schip(x.eq[1]) : '<span class="note">none: its conclusion is not headed by a statement</span>'}</div>`;
  h += `<div class="sec">Status (from Lean)</div><div class="prose">${x.o ? 'Its own proof is the <code>sorry</code>: the project\'s one open statement.' : x.rs ? 'Its proof reaches the <code>sorry</code>: proved from it, not proved.' : 'Its proof reaches no <code>sorry</code> through <code>YMGap/</code>.'}
    ${x.l ? ' The root <code>jointExistenceWithGap</code> reaches it.' : ''}
    ${x.ro.length ? `<br>The <code>sorry</code> it reaches: ` + x.ro.map(j => chip(j)).join('') : ''}</div>${axLine(x)}`;
  h += `<div class="sec">Doors whose proofs use it (${x.ub.length})</div>` + (x.ub.length ? x.ub.map(j => chip(j)).join('') : `<div class="empty">${x.d ? '—' : x.en ? 'None, and no theorem uses it: an end result.' : 'None: used inside YMGap/ by no door.'}</div>`);
  h += `<div class="sec">Direct dependencies (${deps.length})</div>` + (deps.length ? deps.map(j => chip(j)).join(' ') : '<div class="empty">None: uses no other theorem of YMGap/.</div>');
  h += `<div class="sec">Direct dependents (${rd.length})</div>` + (rd.length ? rd.map(j => chip(j)).join('') : '<div class="empty">No theorem of YMGap/ uses it directly.</div>');
  h += `<div class="sec">File</div><div class="mono"><a href="${srcHref(mk)}">YMGap/${esc(MODS[mk].m)}.lean</a></div>`;
  h += `<div class="note" style="margin-top:4px">namespace <code>${esc(x.ns)}</code> · module <code>YMGap.${esc(MODS[mk].m)}</code></div>`;
  S.innerHTML = h;
  S.scrollTop = 0;
}

// ---------- graph drawing (layered, on demand) ----------
const BW = 236, BH = 42, GX = 18, GY = 64, PAD = 16;
function drawGraph(el, ids, opts){
  opts = opts || {};
  const set = new Set(ids);
  const E = [];
  for (const u of ids) for (const v of N[u].dp) if (set.has(v)) E.push([u, v]);
  const inn = new Map(ids.map(i => [i, []])), out = new Map(ids.map(i => [i, []]));
  for (const [u, v] of E){ out.get(u).push(v); inn.get(v).push(u); }
  const L = new Map();
  if (opts.layer) ids.forEach(i => L.set(i, opts.layer.get(i)));
  else {
    const indeg = new Map(ids.map(i => [i, inn.get(i).length])); const q = ids.filter(i => indeg.get(i) === 0);
    ids.forEach(i => L.set(i, 0));
    while (q.length){ const u = q.shift(); for (const v of out.get(u)){ L.set(v, Math.max(L.get(v), L.get(u) + 1)); indeg.set(v, indeg.get(v) - 1); if (indeg.get(v) === 0) q.push(v); } }
  }
  const nl = Math.max(0, ...ids.map(i => L.get(i))) + 1;
  let layers = Array.from({length: nl}, () => []);
  ids.forEach(i => layers[L.get(i)].push(i));
  layers.forEach(l => l.sort(byN));
  const pos = new Map();
  layers.forEach(l => l.forEach((v, k) => pos.set(v, k / Math.max(1, l.length - 1))));
  for (let it = 0; it < 6; it++){
    const down = it % 2 === 0;
    const seq = down ? layers.slice(1) : layers.slice(0, -1).reverse();
    for (const l of seq){
      const bc = new Map(l.map(v => { const nb = down ? inn.get(v) : out.get(v); return [v, nb.length ? nb.reduce((s, w) => s + pos.get(w), 0) / nb.length : pos.get(v)]; }));
      l.sort((a, b) => bc.get(a) - bc.get(b)); l.forEach((v, k) => pos.set(v, k / Math.max(1, l.length - 1)));
    }
  }
  const avail = Math.max(480, (el.clientWidth || 900) - 2 * PAD);
  const perRow = Math.max(4, Math.floor((avail + GX) / (BW + GX)));
  const rows = [];
  layers.forEach(l => { for (let k = 0; k < l.length; k += perRow) rows.push(l.slice(k, k + perRow)); });
  const xy = new Map();
  const W = Math.max(...rows.map(r => r.length), 1) * (BW + GX) - GX + 2 * PAD;
  rows.forEach((r, ri) => { const rw = r.length * (BW + GX) - GX; const x0 = PAD + (W - 2 * PAD - rw) / 2; r.forEach((v, k) => xy.set(v, [x0 + k * (BW + GX), PAD + ri * (BH + GY)])); });
  const H = rows.length * (BH + GY) - GY + 2 * PAD + (opts.more ? 24 : 0);
  let s = `<svg width="${W}" height="${H}" viewBox="0 0 ${W} ${H}" xmlns="http://www.w3.org/2000/svg">`;
  for (const [u, v] of E){
    const [x1, y1] = xy.get(u), [x2, y2] = xy.get(v);
    const ax = x1 + BW / 2, ay = y1 + BH, bx = x2 + BW / 2, by = y2;
    let d;
    if (by > ay) { const m = (by - ay) / 2; d = `M${ax},${ay} C${ax},${ay + m} ${bx},${by - m} ${bx},${by}`; }
    else { d = `M${ax},${ay} C${ax},${ay + 40} ${bx},${by - 40} ${bx},${by}`; }
    s += `<path class="e" data-u="${u}" data-v="${v}" d="${d}"/>`;
  }
  for (const v of ids){
    const x = N[v], [px, py] = xy.get(v);
    const cls = ['nd', x.o ? 'open' : x.rs ? 'fromsorry' : 'sealed']; if (x.d) cls.push('door'); if (x.e && !x.d) cls.push('equiv'); if (opts.focus === v) cls.push('focus'); if (SEL === v) cls.push('sel'); if (!inArea(v)) cls.push('dim');
    s += `<g class="${cls.join(' ')}" data-i="${v}" transform="translate(${px},${py})"><title>${esc(x.n)}${x.o ? ' (the sorry)' : x.rs ? ' (from the sorry)' : ''} — ${esc(modOf(v).m)} — ${esc(AREAS[x.ar].s)}</title>
      <rect width="${BW}" height="${BH}" rx="7"/>${x.l ? `<rect class="livebar" x="0" y="0" width="5" height="${BH}" rx="2" style="stroke:none"/>` : ''}<rect class="arbar" x="${BW - 6}" y="0" width="6" height="${BH}" rx="2" fill="${acol(x.ar)}"/>
      <text x="10" y="17">${esc(cut(last(x.n), 31))}</text><text class="ns" x="10" y="32">${esc(tail(modOf(v).m + (x.ns ? ' · ' + short(x.ns) : ''), 36))}</text></g>`;
  }
  if (opts.more) s += `<g class="more"><text x="${PAD}" y="${H - 8}">${esc(opts.more)}</text></g>`;
  s += '</svg>';
  el.innerHTML = s;
  const svg = el.querySelector('svg');
  if (!svg) return;
  svg.addEventListener('mouseover', ev => { const g = ev.target.closest('.nd'); if (!g) return; const i = g.dataset.i; svg.querySelectorAll('path.e').forEach(p => p.classList.toggle('hi', p.dataset.u === i || p.dataset.v === i)); });
  svg.addEventListener('mouseleave', () => svg.querySelectorAll('path.e.hi').forEach(p => p.classList.remove('hi')));
}

// ---------- views ----------
const M = () => document.getElementById('main');
function legendHTML(){
  return `<div class="sec">Legend</div><div class="legend">
    <span><span class="sw open"></span>the <code>sorry</code> (its own proof)</span><span><span class="sw fromsorry"></span>from the sorry (its proof reaches it)</span>
    <span><span class="sw sealed"></span>proved (reaches no <code>sorry</code>)</span>
    <span><span class="sw door"></span>door (concludes the terminal)</span><span><span class="sw equiv"></span>≡ an equivalence of two statements</span>
    <span><span class="sw live"></span>on the root's path (<code>jointExistenceWithGap</code> reaches it)</span>
    <span><span class="sw st"></span>a statement (opens its view)</span>
    <span><span class="badge b-route">on a route</span> a door's proof uses it</span><span><span class="badge b-loose">end result</span> no theorem and no door uses it</span>
    <span>— edge: “uses”, top uses bottom; the bar on the right of a box is its area</span></div>`;
}
function vLegend(){
  M().innerHTML = `<h2>Legend and how to read this</h2>
  <p class="sub">Every box is a theorem of <code>YMGap/</code> (one row of <code>dag/graph.jsonl</code>). An edge A → B means that A's type or proof
  reaches B first among the theorems of <code>YMGap/</code>. The submission's library and Mathlib are not drawn. A statement (a dashed chip) is a
  definition of <code>YMGap/</code> whose value is a proposition; <em>closed</em> when it has no parameters, a <em>predicate</em> when it has some.</p>${legendHTML()}
  <h3>Words (dag/README.md)</h3><div class="prose">
  <p><b>Terminal</b>: <code>YangMills.JointExistenceWithGap</code>. <b>Door</b>: a theorem whose conclusion is the terminal. <b>Route</b>: a chain of
  theorems from a closed statement to the terminal. <b>On a route</b>: a theorem some door's proof reaches. <b>End result</b>: a theorem that no
  theorem of <code>YMGap/</code> uses and no door uses. <b>Area</b>: one of the ten headings a module is filed under (<code>AREAS</code> in <code>scripts/graph.py</code>).</p>
  <p>A statement is <b>proved</b> when some theorem proves it with no hypothesis and reaches no <code>sorry</code>; <b>open: the sorry</b> when its only
  proof is a <code>sorry</code>; <b>from the sorry</b> when it is proved from the open statement; <b>hypothesis</b> when nothing proves it and theorems
  assume it; <b>defined</b> when it is stated and not used.</p></div>
  <h3>Views</h3><div class="prose"><p><b>0 · The terminal</b>: the root theorem, the one <code>sorry</code>, the chain between them, and what the terminal says.</p>
  <p><b>1 · Doors</b>: every door, grouped by the closed statements it assumes, with their statuses and the axioms Lean prints.</p>
  <p><b>Route pages</b>: one page per door. <b>Statements</b>: every closed statement by status, and every predicate. <b>Modules</b>: every file of <code>YMGap/</code>.
  <b>End results</b>: the theorems nothing uses.</p>
  <p><b>Any theorem</b>: click it for the side panel; double-click or “Neighbourhood graph” for its own view. Back and forward work.</p></div>
  <h3>Where the data comes from</h3><p class="note">Regenerate with <code>python3 scripts/graph.py</code>, then <code>/usr/bin/python3 scripts/viewer.py</code>.
  Every flag is read off the kernel environment; nothing here is typed by hand.</p>`;
}

function liveSpine(){
  const live = N.map((x, i) => i).filter(i => N[i].l);
  const liveSet = new Set(live);
  const memo = new Map();
  const reachesOpen = v => { if (memo.has(v)) return memo.get(v); memo.set(v, false); let r = N[v].o; for (const w of N[v].dp) if (liveSet.has(w) && reachesOpen(w)) r = true; memo.set(v, r); return r; };
  const toOpen = new Set(live.filter(reachesOpen));
  const spine = new Set(toOpen);
  toOpen.forEach(v => N[v].dp.forEach(w => { if (N[w].d || N[w].e) spine.add(w); }));
  return {live, spine: [...spine]};
}
function vLive(){
  const {live, spine} = liveSpine();
  const showAll = parseHash().arg === 'all';
  const ids = showAll ? live : (spine.length ? spine : [ROOT]);
  const liveDoors = live.filter(i => N[i].d || N[i].e).sort(byN);
  const r = N[ROOT], o = N[OPEN], t = SS[TERM];
  const oc = o && o.cs >= 0 ? o.cs : -1;
  M().innerHTML = `<h2>Level 0 · The terminal and the sorry</h2>
    <p class="sub">The terminal is the statement ${schip(TERM)}. The theorem ${chip(ROOT)} concludes it with no hypothesis; its proof
    ${r.rs ? `reaches ${r.ro.length ? r.ro.map(j => chip(j)).join('') : 'the <code>sorry</code>'}, the project's one <code>sorry</code>. So the terminal is proved <b>from the sorry</b>: it is not proved.` : 'reaches no <code>sorry</code>.'}
    The kernel's axioms for it: ${(r.ax || []).map(a => `<code>${esc(a)}</code>`).join(', ')}.</p>
    <div class="kpi"><div><b>${live.length}</b>theorems on the root's path</div><div><b>${D.counts.sorry}</b><code>sorry</code></div><div><b>${D.counts.doors}</b>doors</div><div><b>${D.counts.theorems}</b>theorems</div><div><b>${D.counts.statements}</b>statements</div></div>
    <h3>What the terminal says (its docstring, as written)</h3>
    <div class="card"><div class="title">${schip(TERM)}</div><div class="doc prose" style="margin-top:6px">${t.dh || '<span class="note">no docstring</span>'}</div>
      <details><summary class="note">Its value, as Lean prints it</summary><pre class="val">${esc(t.v)}</pre></details></div>
    <h3>The sorry</h3>
    ${o ? `<div class="card"><div class="title">${chip(OPEN, {full: true})}</div><div class="meta">${badges(o)} ${modLink(o.m)} <span class="note">${esc(MODS[o.m].t)}</span></div>${stmtPre(o)}
      ${oc >= 0 ? `<div class="sec note" style="margin-top:10px">It concludes ${schip(oc)}. Its docstring, as written:</div><div class="doc prose">${SS[oc].dh}</div>` : ''}</div>` : '<p class="note">No theorem with a <code>sorry</code> in this reading.</p>'}
    <h3>The chain</h3>
    <div class="gtools"><a class="btn ${showAll ? '' : 'on'}" href="#/live">Root → the sorry (${spine.length})</a><a class="btn ${showAll ? 'on' : ''}" href="#/live/all">Everything the root reaches (${live.length})</a><span>Click a box for details; double-click to open it.</span></div>
    <div class="gbox" id="g"></div>
    <h3>Doors on the root's path</h3><div>${liveDoors.map(i => chip(i)).join('')}</div>
    <p class="note" style="margin-top:12px">Every other door assumes closed statements of its own (<a href="#/routes">Doors</a>); none of those is proved in this reading (their statuses are on each card).</p>`;
  drawGraph(document.getElementById('g'), ids, {focus: ROOT});
}

// the doors, grouped: the sorry's own door, then by how many closed statements they assume
function doorGroups(){
  const doors = N.map((x, i) => i).filter(i => N[i].d).sort(byN);
  const sorryDoors = doors.filter(i => N[i].o || N[i].rs);
  const rest = doors.filter(i => !(N[i].o || N[i].rs));
  const nc = i => N[i].as.filter(isClosed).length;
  const ks = [...new Set(rest.map(nc))].sort((a, b) => a - b);
  const key = i => N[i].as.filter(isClosed).map(k => SS[k].n).sort().join(' ');
  return {sorryDoors, groups: ks.map(k => ({k, ids: rest.filter(i => nc(i) === k).sort((a, b) => key(a) < key(b) ? -1 : key(a) > key(b) ? 1 : byN(a, b))}))};
}
const groupTitle = k => k === 0 ? 'Doors that assume no closed statement' : `Doors that assume ${['', 'one', 'two', 'three', 'four', 'five', 'six'][k] || k} closed statement${k > 1 ? 's' : ''}`;
function routeCard(i){
  const x = N[i];
  return `<div class="card"><div class="title"><a href="${viewHash('door', x.n)}">${esc(short(x.n))}</a></div>
    <div class="meta">${areaTag(i)}${badges(x)} ${modLink(x.m)} · <a href="${viewHash('route', x.n)}">route page</a> · its proof uses ${plural(USES[i].length, 'theorem')} of <code>YMGap/</code>${x.ro.length ? ' · reaches ' + x.ro.map(j => chip(j)).join('') : ''}</div>
    <div style="margin:4px 0">Assumes: ${assumedHTML(x)}</div>${axLine(x)}
    <details><summary class="note">Its hypotheses and conclusion, as Lean prints them (${x.h.length} hypotheses)</summary>${stmtPre(x, 12)}</details></div>`;
}
function vRoutes(){
  const g = doorGroups();
  const sd = g.sorryDoors.filter(inArea), grs = g.groups.map(G => ({k: G.k, ids: G.ids.filter(inArea)}));
  M().innerHTML = `<h2>Level 1 · Every door to the terminal</h2>
    <p class="sub">A door is a theorem whose conclusion is ${schip(TERM)}. A door whose proof reaches no <code>sorry</code> is proved from its hypotheses:
    the closed statements among them are what that route still needs, and each carries its computed status. ${AF >= 0 ? `Filtered to <b>${esc(AREAS[AF].s)}</b> (by the door's own area).` : ''}</p>
    <div class="kpi"><div><b>${D.counts.doors}</b>doors</div><div><b>${g.sorryDoors.length}</b>the sorry's own door</div>${g.groups.map(G => `<div><b>${G.ids.length}</b>assume ${G.k} closed</div>`).join('')}</div>
    <h3>The sorry's own door (${sd.length})</h3><p class="note">Its proof reaches the <code>sorry</code>; the kernel lists <code>sorryAx</code> among its axioms.</p>${sd.map(routeCard).join('') || '<p class="note">None in this area.</p>'}
    ${grs.map(G => `<h3>${groupTitle(G.k)} (${G.ids.length})</h3>${G.ids.map(routeCard).join('') || '<p class="note">None in this area.</p>'}`).join('')}`;
}

function treeHTML(i, depth, seen, budget){
  const x = N[i];
  const kids = x.dp.slice().sort(byN);
  const again = seen.has(i);
  seen.add(i);
  let h = `<li><span class="tog" data-t="${i}">${kids.length && !again ? (depth > 0 ? '▾' : '▸') : '·'}</span>${chip(i)}`;
  if (again && kids.length) h += ` <span class="seen">(shown above)</span>`;
  if (kids.length && !again){
    if (depth > 0 && budget.n > 0){ budget.n -= kids.length; h += '<ul>' + kids.map(k => treeHTML(k, depth - 1, seen, budget)).join('') + '</ul>'; }
    else h += `<ul data-lazy="${i}" hidden></ul>`;
  }
  return h + '</li>';
}
function wireTree(el){
  el.addEventListener('click', ev => {
    const t = ev.target.closest('.tog'); if (!t) return;
    ev.stopPropagation();
    const li = t.parentElement; const ul = li.querySelector(':scope > ul'); if (!ul) return;
    if (ul.dataset.lazy){ const i = +ul.dataset.lazy; delete ul.dataset.lazy; const kids = N[i].dp.slice().sort(byN); ul.innerHTML = kids.map(k => treeHTML(k, 0, new Set(), {n: 0})).join(''); }
    ul.hidden = !ul.hidden; t.textContent = ul.hidden ? '▸' : '▾';
  }, true);
}
function neighbourhood(i, depth, cap, dir){
  const seen = new Map([[i, 0]]); const q = [i];
  while (q.length){
    const v = q.shift(); const d = seen.get(v); if (d >= depth) continue;
    const nb = dir === 'up' ? RD[v] : N[v].dp;
    for (const w of nb) if (!seen.has(w)){ if (seen.size >= cap) return {ids: [...seen.keys()], capped: true}; seen.set(w, d + 1); q.push(w); }
  }
  return {ids: [...seen.keys()], capped: false};
}
function doorSentence(i){
  const x = N[i];
  if (x.o) return 'Its own proof is the <code>sorry</code>.';
  if (x.rs) return 'Its proof reaches the <code>sorry</code>: ' + x.ro.map(j => chip(j)).join('') + ' So what it concludes is proved from the <code>sorry</code>, not proved.';
  const c = x.as.filter(isClosed);
  if (c.length) return `Its proof reaches no <code>sorry</code>. It concludes from its hypotheses; the closed statement${c.length > 1 ? 's' : ''} it assumes: ${c.map(k => schip(k)).join(' ')}. This route is no further than ${c.length > 1 ? 'they are' : 'it is'}.`;
  return x.h.length ? 'Its proof reaches no <code>sorry</code>, and it assumes no closed statement; its hypotheses are listed below.' : 'Its proof reaches no <code>sorry</code> and it has no hypotheses.';
}
function vDoor(name){
  const i = BY.get(name);
  if (i === undefined) return vMissing(name);
  const x = N[i];
  let depth = 2;
  try { depth = +(sessionStorage.getItem('ymgap-depth') || 2); } catch (e) {}
  const inst = h => /^\(inst|^\[/.test(h);
  const uses = (x.d ? USES[i] : []).slice().sort(byN);
  const usesM = {};
  uses.forEach(j => (usesM[N[j].m] = usesM[N[j].m] || []).push(j));
  M().innerHTML = `<div class="note"><a href="#/routes">Doors</a> › ${modLink(x.m)}</div><h2 class="mono" style="font-size:17px;word-break:break-all">${esc(x.n)}</h2>
    <div>${areaTag(i)}${badges(x)}${x.d ? ` · <a href="${viewHash('route', x.n)}">route page</a>` : ''}</div>
    <p class="sub" style="margin-top:8px">${x.d ? doorSentence(i) : x.e ? `An equivalence: ${schip(x.eq[0])} ↔ ${schip(x.eq[1])}.` : ''}</p>${axLine(x)}
    <h3>Hypotheses (${x.h.length})</h3>
    <div class="inputs">${x.h.map(h => `<div class="input${inst(h) ? ' inst' : ''}"><div class="k">${inst(h) ? 'instance' : 'hypothesis'}</div><pre>${esc(h)}</pre></div>`).join('') || '<p class="note">None.</p>'}</div>
    <div class="goal" style="margin-top:10px"><pre>⊢ ${esc(x.c)}</pre></div>
    <div style="margin-top:8px">Statements it assumes: ${assumedHTML(x)}</div>
    <h3>What its proof uses</h3>
    <div><div><div class="note" style="margin-bottom:4px">Direct-use tree (click ▸ to expand)</div><div class="tree card" id="tree"><ul>${treeHTML(i, 2, new Set(), {n: 200})}</ul></div></div>
    ${x.d ? `<div><div class="note" style="margin-bottom:4px">Everything it reaches (${uses.length}), by module</div><div class="card">${Object.keys(usesM).sort((a, b) => MODS[a].m < MODS[b].m ? -1 : 1).map(k => `<details><summary><code>${esc(MODS[k].m)}</code> <span class="note">${usesM[k].length} · ${esc(MODS[k].t)}</span></summary>${usesM[k].map(j => chip(j, {label: last(N[j].n)})).join('')}</details>`).join('') || '<span class="note">No theorem of YMGap/.</span>'}</div></div>` : ''}</div>
    <h3>Focused graph</h3>
    <div class="gtools">Depth: ${[1, 2, 3, 99].map(d => `<button class="btn ${d === depth ? 'on' : ''}" data-depth="${d}">${d === 99 ? 'all' : d}</button>`).join('')}<span id="gnote"></span></div>
    <div class="gbox" id="g"></div>`;
  wireTree(document.getElementById('tree'));
  const draw = () => {
    const {ids, capped} = neighbourhood(i, depth, 150, 'down');
    drawGraph(document.getElementById('g'), ids, {focus: i, more: capped ? 'Capped at 150 theorems: lower the depth or open a box.' : ''});
    document.getElementById('gnote').textContent = `${ids.length} theorems`;
  };
  M().querySelectorAll('[data-depth]').forEach(b => b.onclick = () => { depth = +b.dataset.depth; try { sessionStorage.setItem('ymgap-depth', depth); } catch (e) {} M().querySelectorAll('[data-depth]').forEach(c => c.classList.toggle('on', +c.dataset.depth === depth)); draw(); });
  draw();
  if (SEL === null){ SEL = i; renderSide(); }
}
function vNode(name){
  const i = BY.get(name);
  if (i === undefined) return vMissing(name);
  const x = N[i];
  const up = RD[i].slice(0, 40), down = x.dp;
  const ids = [...new Set([i, ...up, ...down])];
  const layer = new Map(); ids.forEach(v => layer.set(v, 1)); up.forEach(v => layer.set(v, 0)); down.forEach(v => layer.set(v, 2)); layer.set(i, 1);
  M().innerHTML = `<div class="note">${modLink(x.m)} <span class="note">${esc(MODS[x.m].t)}</span> ›</div><h2 class="mono" style="font-size:17px;word-break:break-all">${esc(x.n)}</h2>
    <div>${areaTag(i)}${badges(x)}</div>
    <h3>Neighbourhood</h3><div class="gtools">Top: theorems that use it (${RD[i].length}${RD[i].length > 40 ? ', first 40 shown' : ''}). Middle: this theorem. Bottom: what it uses (${down.length}).</div>
    <div class="gbox" id="g"></div>
    <h3>Theorem</h3><div class="card">${stmtPre(x)}</div>
    <div>Statements it assumes: ${assumedHTML(x)}</div>
    <div style="margin-top:4px">Statement it concludes: ${x.cs >= 0 ? schip(x.cs) : x.e ? schip(x.eq[0]) + ' ↔ ' + schip(x.eq[1]) : '<span class="note">none</span>'}</div>
    ${x.ub.length ? `<h3>Doors whose proofs use it (${x.ub.length})</h3><div>${x.ub.map(j => chip(j)).join('')}</div>` : `<p class="note">${x.d ? '' : x.en ? 'No door uses it and no theorem of YMGap/ uses it: an end result.' : 'No door uses it.'}</p>`}`;
  drawGraph(document.getElementById('g'), ids, {layer, focus: i});
  if (SEL === null){ SEL = i; renderSide(); }
}
function vMissing(name){ M().innerHTML = `<h2>Not found</h2><p class="sub">No theorem or statement named <code>${esc(name)}</code> in the Lean reading of ${esc(D.read_on)}.
  ${D.absent.length ? `Modules on disk that are not in that reading: ${D.absent.map(m => modLink(MBY.get(m))).join(', ')}.` : ''}</p>`; }

// ---------- statements ----------
const STATUS_ORDER = ['open: the sorry', 'from the sorry', 'proved', 'hypothesis', 'defined'];
const STATUS_SAYS = {
  'proved': 'Some theorem proves it with no hypothesis and reaches no <code>sorry</code> through <code>YMGap/</code>.',
  'open: the sorry': 'Its only proof is the <code>sorry</code>: the project\'s one open statement.',
  'from the sorry': 'It is proved from the open statement: a theorem concludes it with no hypothesis and reaches the <code>sorry</code>. It is not proved.',
  'hypothesis': 'Nothing in <code>YMGap/</code> proves it; theorems assume it.',
  'defined': 'It is stated and not used.',
  'predicate': 'It has parameters, so it has no status of its own; theorems assume or conclude it at given arguments.'};
function stepsHTML(lst, dir){
  if (!lst || !lst.length) return '<p class="note">None.</p>';
  return '<ul class="steps">' + lst.map(e => `<li>${dir === 'to' ? '→' : '←'} ${schip(e.s)} <span class="note">by</span> ${chip(e.by)}${e.w.length ? ` <span class="note">with</span> ${e.w.map(k => schip(k)).join(' ')}` : ''}</li>`).join('') + '</ul>';
}
function capList(ids, n){ ids = ids.slice().sort(byN); return ids.slice(0, n).map(j => chip(j)).join('') + (ids.length > n ? `<div class="note">… and ${ids.length - n} more</div>` : ''); }
function vStmt(name){
  const k = SBY.get(name);
  if (k === undefined) return vMissing(name);
  const s = SS[k];
  M().innerHTML = `<div class="note"><a href="#/stmts">Statements</a> › ${s.m >= 0 ? modLink(s.m) : ''}</div>
    <h2 class="mono" style="font-size:17px;word-break:break-all">${esc(s.n)}</h2>
    <div><span class="badge b-stmt">statement</span>${sbadge(k)}${k === TERM ? '<span class="badge b-door">the terminal</span>' : ''}<span class="note">${s.ar ? plural(s.ar, 'parameter') : 'closed (no parameters)'}${s.m >= 0 ? ` · <a href="${srcHref(s.m)}">YMGap/${esc(MODS[s.m].m)}.lean</a>` : ''}</span></div>
    <p class="sub" style="margin-top:8px">${STATUS_SAYS[s.st] || ''}</p>
    <h3>Its docstring, as written</h3><div class="card doc prose">${s.dh || '<span class="note">No docstring.</span>'}</div>
    <h3>Its value, as Lean prints it</h3><div class="card"><pre class="val">${esc(s.v)}</pre></div>
    ${s.ar === 0 ? `<h3>Proved by (${s.pb.length})</h3><div>${s.pb.length ? s.pb.map(j => chip(j) + badges(N[j])).join('<br>') : '<span class="note">No theorem proves it with no hypothesis.</span>'}</div>
    <h3>Route to the terminal</h3>${k === TERM ? '<p class="note">It is the terminal.</p>' : s.rt ? `<ol class="steps">${s.rt.map(e => `<li>${chip(e.by)} ${e.w.length ? `<span class="note">with</span> ${e.w.map(j => schip(j)).join(' ')} ` : ''}→ ${schip(e.s)}</li>`).join('')}</ol>` : '<p class="note">No route: no chain of theorems carries it to the terminal.</p>'}
    <h3>What it implies (${s.im.length})</h3>${stepsHTML(s.im, 'to')}
    <h3>What implies it (${s.ib.length})</h3>${stepsHTML(s.ib, 'from')}` : ''}
    ${s.eq.length ? `<h3>Equivalences it is a side of (${s.eq.length})</h3><div>${s.eq.map(j => chip(j) + ' ' + schip(N[j].eq[0]) + ' ↔ ' + schip(N[j].eq[1])).join('<br>')}</div>` : ''}
    <h3>Theorems that conclude it (${s.uc.length})</h3><div>${s.uc.length ? capList(s.uc, 200) : '<span class="note">None.</span>'}</div>
    <h3>Theorems that assume it (${s.ua.length})</h3><div>${s.ua.length ? capList(s.ua, 200) : '<span class="note">None.</span>'}</div>`;
}
function vStmts(){
  const closedS = SS.map((s, k) => k).filter(k => SS[k].ar === 0);
  const preds = SS.map((s, k) => k).filter(k => SS[k].ar > 0);
  const row = k => { const s = SS[k]; return `<tr><td>${schip(k, {nb: true})}</td><td>${s.m >= 0 ? modLink(s.m) : ''}</td>${s.ar === 0 ? `<td class="num">${s.rt ? (k === TERM ? '—' : s.rt.length) : ''}</td>` : `<td class="num">${s.ar}</td>`}<td class="num">${s.ua.length || ''}</td><td class="num">${s.uc.length || ''}</td><td class="prose" style="font-size:13px">${s.fs}</td></tr>`; };
  const tbl = (ids, third) => `<div class="card" style="padding:4px 6px;overflow-x:auto"><table><thead><tr><th>statement</th><th>module</th><th class="num">${third}</th><th class="num">assumed by</th><th class="num">concluded by</th><th>its docstring's first sentence</th></tr></thead><tbody>${ids.map(row).join('')}</tbody></table></div>`;
  const groups = STATUS_ORDER.map(st => [st, closedS.filter(k => SS[k].st === st).sort(byS)]).concat([['other', closedS.filter(k => !STATUS_ORDER.includes(SS[k].st))]]).filter(g => g[1].length);
  const byMod = {};
  preds.forEach(k => (byMod[SS[k].m] = byMod[SS[k].m] || []).push(k));
  M().innerHTML = `<h2>Statements</h2><p class="sub">${SS.length} statements: ${closedS.length} closed (no parameters), each with its computed status, and ${preds.length} predicates.
    “Steps” is the length of the shortest route of theorems to the terminal (blank: none).</p>
    <div class="kpi">${groups.map(([st, ids]) => `<div><b>${ids.length}</b>${esc(st)}</div>`).join('')}<div><b>${preds.length}</b>predicates</div></div>
    ${groups.map(([st, ids]) => `<h3><span class="badge ${SCLS[st] || 'v-inc'}">${esc(st)}</span> ${ids.length}</h3><p class="note">${STATUS_SAYS[st] || ''}</p>${tbl(ids, 'steps')}`).join('')}
    <h3>Predicates (${preds.length}), by module</h3><p class="note">${STATUS_SAYS.predicate}</p>
    ${Object.keys(byMod).sort((a, b) => (MODS[a] ? MODS[a].m : '') < (MODS[b] ? MODS[b].m : '') ? -1 : 1).map(m => `<details class="card"><summary>${MODS[m] ? `<code>${esc(MODS[m].m)}</code> <span class="note">${esc(MODS[m].t)}</span>` : '?'} <span class="note">· ${byMod[m].length}</span></summary>${tbl(byMod[m].sort(byS), 'arity')}</details>`).join('')}`;
}

// ---------- modules ----------
function modStats(ids){
  let st = 0, dr = 0, used = 0, ends = 0, op = 0, fs = 0;
  ids.forEach(i => { const x = N[i]; st++; if (x.d) dr++; else if (x.ub.length) used++; if (x.en) ends++; if (x.o) op++; else if (x.rs) fs++; });
  return {st, dr, used, ends, op, fs};
}
function vModules(arg){
  if (arg){
    const k = MBY.get(arg);
    if (k === undefined) return vMissing('YMGap.' + arg);
    const m = MODS[k], ids = MIDX[k].slice().sort(byN), s = modStats(ids);
    M().innerHTML = `<div class="note"><a href="#/modules">Modules</a> ›</div><h2 class="mono" style="font-size:17px">YMGap.${esc(m.m)}</h2>
      <p class="sub">${esc(m.t) || '<span class="note">no title</span>'}</p>
      <div><a class="abadge" href="#/areas/${enc(AREAS[m.ar].k)}">${areaDot(m.ar)}${esc(AREAS[m.ar].t)}</a> · <a href="${srcHref(k)}">YMGap/${esc(m.m)}.lean</a> · ${m.ln} lines${m.r ? '' : ' · <span class="badge b-stmt">not imported by YMGap.lean</span>'}</div>
      ${m.a ? `<div class="opennote" style="margin-top:10px">This module is on disk and has no theorem in the Lean reading of ${esc(D.read_on)}: it was not compiled when the reading was made. Its theorems are not on this page.</div>` : ''}
      <div class="kpi"><div><b>${s.st}</b>theorems</div><div><b>${s.dr}</b>doors</div><div><b>${s.used}</b>on a route</div><div><b>${s.ends}</b>end results</div><div><b>${SMOD[k].length}</b>statements</div>${s.op ? `<div><b>${s.op}</b>the sorry</div>` : ''}${s.fs ? `<div><b>${s.fs}</b>from the sorry</div>` : ''}</div>
      ${SMOD[k].length ? `<h3>Statements defined here (${SMOD[k].length})</h3><div>${SMOD[k].slice().sort(byS).map(j => schip(j)).join(' ')}</div>` : ''}
      ${ids.length ? `<h3>Theorems (${ids.length})</h3><div>${ids.map(j => chip(j, {label: last(N[j].n)}) + (N[j].en ? '<span class="badge b-loose">end</span>' : '')).join('')}</div>` : ''}
      ${ids.length && ids.length <= 60 ? '<h3>Graph</h3><div class="gbox" id="g"></div>' : ids.length ? `<p class="note">${ids.length} theorems: graph not drawn; open a theorem for its neighbourhood.</p>` : ''}`;
    if (ids.length && ids.length <= 60) drawGraph(document.getElementById('g'), ids, {});
    return;
  }
  const ks = MODS.map((m, k) => k).filter(k => AF < 0 || MODS[k].ar === AF);
  const rows = ks.map(k => [k, modStats(MIDX[k])]).sort((a, b) => MODS[a[0]].ar - MODS[b[0]].ar || (MODS[a[0]].m < MODS[b[0]].m ? -1 : 1));
  const onRoute = rows.filter(([k, s]) => s.dr + s.used > 0).length;
  M().innerHTML = `<h2>Modules</h2><p class="sub">Every file of <code>YMGap/</code> on disk, by area: its title (the first heading of its module docstring, read from the source), its theorems,
    how many a door's proof uses, its end results. ${onRoute} of the ${rows.length} modules listed have a theorem on a route. Click a row.
    ${D.absent.length ? `Not in the Lean reading of ${esc(D.read_on)}: ${D.absent.map(m => modLink(MBY.get(m))).join(', ')}.` : ''}</p>
    <div class="card" style="padding:4px 6px;overflow-x:auto"><table><thead><tr><th>module</th><th>title</th><th class="num">theorems</th><th class="num">doors</th><th class="num">on a route</th><th class="num">end results</th><th class="num">statements</th><th>route</th></tr></thead><tbody>
    ${rows.map(([k, s]) => { const m = MODS[k]; return `<tr class="ns-top" data-href="#/modules/${enc(m.m)}"><td>${areaDot(m.ar)} <code>${esc(m.m)}</code></td><td style="font-size:13px">${esc(m.t)}</td>${m.a ? '<td colspan="5"><span class="badge b-absent">not in the Lean reading</span></td>' : `<td class="num">${s.st}</td><td class="num">${s.dr || ''}</td><td class="num">${s.used || ''}</td><td class="num">${s.ends || ''}</td><td class="num">${SMOD[k].length || ''}</td>`}<td>${m.a ? '' : s.dr + s.used ? '<span class="badge b-route">on a route</span>' : '<span class="note">none</span>'}${s.op ? '<span class="badge b-open">the sorry</span>' : ''}</td></tr>`; }).join('')}
    </tbody></table></div>`;
}
function vEnds(){
  const ids = N.map((x, i) => i).filter(i => N[i].en && inArea(i));
  const g = {};
  ids.forEach(i => (g[N[i].m] = g[N[i].m] || []).push(i));
  const keys = Object.keys(g).sort((a, b) => g[b].length - g[a].length || (MODS[a].m < MODS[b].m ? -1 : 1));
  M().innerHTML = `<h2>End results</h2><p class="sub">${ids.length} theorems that no theorem of <code>YMGap/</code> uses and no door uses${AF >= 0 ? ` (area <b>${esc(AREAS[AF].s)}</b>)` : ''}, by module:
    proved results that stand by themselves, or that nothing here yet carries to the terminal.</p>
    ${keys.map(k => `<details class="card"><summary><code>${esc(MODS[k].m)}</code> <span class="note">${g[k].length} · ${esc(MODS[k].t)}</span></summary><div style="margin-top:6px">${g[k].sort(byN).map(j => chip(j, {label: last(N[j].n)})).join('')}</div></details>`).join('')}`;
}
function vSearch(q){
  qEl.value = q;
  const ql = q.toLowerCase();
  const modHit = MODS.map((m, k) => k).filter(k => MODS[k].m.toLowerCase().includes(ql) || MODS[k].t.toLowerCase().includes(ql));
  const mh = new Set(modHit);
  const sh = SS.map((s, k) => k).filter(k => SS[k].n.toLowerCase().includes(ql)).sort(byS);
  const hits = N.map((x, i) => i).filter(i => inArea(i) && (N[i].n.toLowerCase().includes(ql) || mh.has(N[i].m)));
  const nameHit = i => N[i].n.toLowerCase().includes(ql) ? 0 : 1;
  hits.sort((a, b) => nameHit(a) - nameHit(b) || (last(N[a].n).toLowerCase().startsWith(ql) ? 0 : 1) - (last(N[b].n).toLowerCase().startsWith(ql) ? 0 : 1) || byN(a, b));
  M().innerHTML = `<h2>Search: <code>${esc(q)}</code></h2>
    <p class="sub">${plural(modHit.length, 'module')} whose name or title contains it, ${plural(sh.length, 'statement')} and ${plural(hits.length, 'theorem')} (by name, or in such a module)${hits.length > 300 ? ', first 300 shown' : ''}.</p>
    ${modHit.length ? `<h3>Modules</h3><div class="card">${modHit.map(k => `<div>${modLink(k)} <span class="note">${esc(MODS[k].t)}</span>${MODS[k].a ? ' <span class="badge b-absent">not in the Lean reading</span>' : ''}</div>`).join('')}</div>` : ''}
    ${sh.length ? `<h3>Statements</h3><div>${sh.map(k => schip(k)).join(' ')}</div>` : ''}
    ${hits.length ? '<h3>Theorems</h3>' : ''}${hits.slice(0, 300).map(i => `<div class="card" style="padding:8px 12px"><div>${chip(i, {full: true})} ${badges(N[i])} <span class="note">${esc(modOf(i).m)}</span></div><div class="note mono" style="margin-top:2px">⊢ ${esc(cut(N[i].c, 200))}</div></div>`).join('')}`;
}

// ---------- areas ----------
function areaLegend(cur){
  return `<div class="aleg"><a href="#/areas" class="${cur === -1 ? 'on' : ''}">All areas <span class="note">${N.length}</span></a>` +
    AREAS.map((a, k) => `<a href="#/areas/${enc(a.k)}" class="${cur === k ? 'on' : ''}">${areaDot(k)}${esc(a.s)} <span class="note">${AIDX[k].length}</span></a>`).join('') + '</div>';
}
function vAreas(arg){
  const k = AREAS.findIndex(a => a.k === arg || a.s === arg || a.t === arg);
  if (k < 0){
    const tot = N.length;
    M().innerHTML = `<h2>Areas</h2><p class="sub">Each module of <code>YMGap/</code> is filed under one area by the table <code>AREAS</code> in <code>scripts/graph.py</code>, the one hand-written input of <code>dag/</code>; a theorem has the area of its module.
      The area is a reading aid; it says nothing about status. The selector in the header filters every list and dims the graphs.</p>
      <div class="abar">${AREAS.map((a, j) => `<span style="width:${100 * AIDX[j].length / tot}%;background:${acol(j)}" title="${esc(a.s)}: ${AIDX[j].length}"></span>`).join('')}</div>
      ${areaLegend(-1)}
      <div class="card" style="padding:4px 6px;overflow-x:auto"><table><thead><tr><th>area</th><th class="num">modules</th><th class="num">theorems</th><th class="num">doors</th><th class="num">on a route</th><th class="num">on the root's path</th><th class="num">end results</th></tr></thead><tbody>
      ${AREAS.map((a, j) => { const ids = AIDX[j]; return `<tr class="ns-top" data-href="#/areas/${enc(a.k)}"><td>${areaDot(j)} ${esc(a.t)}</td><td class="num">${MODS.filter(m => m.ar === j).length}</td><td class="num">${ids.length}</td><td class="num">${ids.filter(i => N[i].d).length || ''}</td><td class="num">${ids.filter(i => !N[i].d && N[i].ub.length).length || ''}</td><td class="num">${ids.filter(i => N[i].l).length || ''}</td><td class="num">${ids.filter(i => N[i].en).length || ''}</td></tr>`; }).join('')}
      </tbody></table></div>`;
    return;
  }
  const ids = AIDX[k];
  const ms = MODS.map((m, j) => j).filter(j => MODS[j].ar === k);
  const doors = ids.filter(i => N[i].d);
  M().innerHTML = `<div class="note"><a href="#/areas">Areas</a> ›</div><h2>${areaDot(k)} ${esc(AREAS[k].t)}</h2>${areaLegend(k)}
    <div class="kpi"><div><b>${ms.length}</b>modules</div><div><b>${ids.length}</b>theorems</div><div><b>${doors.length}</b>doors</div><div><b>${ids.filter(i => N[i].o).length}</b>the sorry</div><div><b>${ids.filter(i => N[i].l).length}</b>on the root's path</div><div><b>${ids.filter(i => N[i].en).length}</b>end results</div></div>
    ${doors.length ? `<h3>Doors in this area</h3><div>${doors.sort(byN).map(i => chip(i)).join('')}</div>` : ''}
    <h3>Modules</h3>${ms.sort((a, b) => MIDX[b].length - MIDX[a].length).map(j => `<details class="card"><summary><code>${esc(MODS[j].m)}</code> <span class="note">${MIDX[j].length} · ${esc(MODS[j].t)}</span>${MODS[j].a ? ' <span class="badge b-absent">not in the Lean reading</span>' : ''}</summary><div style="margin-top:6px"><div class="note">${modLink(j)}</div>${MIDX[j].slice().sort(byN).map(i => chip(i, {label: last(N[i].n)})).join('')}</div></details>`).join('')}`;
}

// ---------- route pages ----------
function routeRow(i){
  const x = N[i], u = USES[i];
  const c = x.as.filter(isClosed);
  return `<tr class="ns-top" data-href="${viewHash('route', x.n)}"><td>${areaDot(x.ar)} <a href="${viewHash('route', x.n)}">${esc(short(x.n))}</a></td>
    <td>${x.o ? '<span class="badge b-open">the sorry</span>' : x.rs ? '<span class="badge b-live">from the sorry</span>' : '<span class="badge b-sealed">proved</span>'}${x.l ? '<span class="badge b-root">root\'s path</span>' : ''}</td>
    <td>${c.map(k => schip(k)).join(' ') || '<span class="note">—</span>'}</td><td class="num">${x.h.length}</td><td class="num">${u.length}</td><td>${(x.ax || []).includes('sorryAx') ? '<code style="color:var(--open)">sorryAx</code>' : ''}</td></tr>`;
}
function vRouteIndex(){
  const g = doorGroups();
  const head = '<thead><tr><th>route (door)</th><th>its proof</th><th>closed statements it assumes</th><th class="num">hyps</th><th class="num">uses</th><th>axioms</th></tr></thead>';
  const tbl = ids => { ids = ids.filter(inArea); return ids.length ? `<div class="card" style="padding:4px 6px;overflow-x:auto"><table>${head}<tbody>${ids.map(routeRow).join('')}</tbody></table></div>` : '<p class="note">None in this area.</p>'; };
  M().innerHTML = `<h2>Route pages</h2><p class="sub">One page per door: its statement, the closed statements it assumes and their statuses, the <code>sorry</code> it reaches if any, and every theorem its proof uses. Reach a page by <code>#route=&lt;door name&gt;</code>. ${AF >= 0 ? `Filtered to <b>${esc(AREAS[AF].s)}</b> (by the door's own area).` : ''}</p>
    <div class="kpi"><div><b>${D.counts.doors}</b>doors</div><div><b>${g.sorryDoors.length}</b>the sorry's own</div>${g.groups.map(G => `<div><b>${G.ids.length}</b>assume ${G.k} closed</div>`).join('')}</div>
    <h3>The sorry's own door (${g.sorryDoors.length})</h3>${tbl(g.sorryDoors)}
    ${g.groups.map(G => `<h3>${groupTitle(G.k)} (${G.ids.length})</h3>${tbl(G.ids)}`).join('')}`;
}
function vRoute(name){
  if (!name) return vRouteIndex();
  const i = BY.get(name);
  if (i === undefined || !N[i].d) return vMissing(name);
  const x = N[i];
  const uses = USES[i].slice().sort(byN);
  const uOpen = uses.filter(j => N[j].o), uFrom = uses.filter(j => !N[j].o && N[j].rs), uProved = uses.filter(j => !N[j].o && !N[j].rs);
  const inst = h => /^\(inst|^\[/.test(h);
  const perArea = AREAS.map((a, k) => [k, uses.filter(j => N[j].ar === k).length]).filter(t => t[1]).sort((a, b) => b[1] - a[1]);
  const doors = N.map((y, j) => j).filter(j => N[j].d).sort(byN);
  const pos = doors.indexOf(i);
  const c = x.as.filter(isClosed);
  const sec = t => `<div style="font-size:12px;font-weight:650;color:var(--muted);text-transform:uppercase;margin-top:8px">${t}</div>`;
  M().innerHTML = `<div class="note"><a href="#route=">Route pages</a> ›</div>
    <h2 class="mono" style="font-size:17px;word-break:break-all">${esc(x.n)}</h2>
    <div>${areaTag(i)}${badges(x)} ${modLink(x.m)} <span class="note">${esc(MODS[x.m].t)}</span></div>
    ${x.l ? `<div class="livebanner"><b>On the root's path.</b> <code>jointExistenceWithGap</code> reaches this door. The <code>sorry</code> on that path: ${chip(OPEN)}</div>` : ''}
    <p class="sub" style="margin-top:8px">${doorSentence(i)}</p>${axLine(x)}
    <h3>Door statement</h3><div class="card">${stmtPre(x)}</div>
    <h3>The closed statements it assumes (${c.length})</h3>
    ${c.length ? c.map(k => `<div class="card"><div>${schip(k)}</div><div class="doc prose" style="margin-top:6px;font-size:13.5px">${SS[k].fs}</div>
      <div class="note">${STATUS_SAYS[SS[k].st] || ''} ${SS[k].pb.length ? 'Proved by ' + SS[k].pb.map(j => chip(j)).join('') : ''} ${SS[k].ib.length ? `Implied by ${plural(SS[k].ib.length, 'statement')} (see its view).` : ''}</div></div>`).join('') : '<p class="note">None.</p>'}
    ${x.as.filter(k => !isClosed(k)).length ? `<div class="note">Predicates among its hypotheses: ${x.as.filter(k => !isClosed(k)).map(k => schip(k)).join(' ')}</div>` : ''}
    <h3>Hypotheses (${x.h.length})</h3>
    <p class="note">The door's explicit Lean binders: what a caller must supply. A binder has no status of its own; the statements it names carry theirs (above).</p>
    <div class="inputs">${x.h.map(h => `<div class="input${inst(h) ? ' inst' : ''}"><div class="k">${inst(h) ? 'instance' : 'hypothesis'}</div><pre>${esc(h)}</pre></div>`).join('') || '<p class="note">None.</p>'}</div>
    <h3>The sorry this route reaches (${x.ro.length + (x.o ? 1 : 0)})</h3>
    <div>${(x.o ? [i] : []).concat(x.ro).map(j => chip(j)).join('') || '<span class="note">None: its proof reaches no <code>sorry</code>.</span>'}</div>
    <h3>Theorems its proof uses (${uses.length}): ${uProved.length} proved, ${uFrom.length} from the sorry, ${uOpen.length} the sorry</h3>
    ${perArea.length ? `<div class="abar">${perArea.map(([k, n]) => `<span style="width:${100 * n / uses.length}%;background:${acol(k)}" title="${esc(AREAS[k].s)}: ${n}"></span>`).join('')}</div>
      <div class="aleg">${perArea.map(([k, n]) => `<a href="#/areas/${enc(AREAS[k].k)}">${areaDot(k)}${esc(AREAS[k].s)} <span class="note">${n}</span></a>`).join('')}</div>` : ''}
    ${uOpen.length ? sec(`The sorry (${uOpen.length})`) + `<div>${uOpen.map(j => chip(j)).join('')}</div>` : ''}
    ${uFrom.length ? sec(`From the sorry (${uFrom.length})`) + `<div>${uFrom.map(j => chip(j)).join('')}</div>` : ''}
    ${sec(`Proved (${uProved.length})`)}<div>${uProved.map(j => chip(j)).join('') || '<span class="note">None: the door uses no other theorem of YMGap/.</span>'}</div>
    <div class="gtools" style="margin-top:14px"><a class="btn" href="${viewHash('door', x.n)}">Tree and graph view</a>
      ${pos > 0 ? `<a class="btn" href="${viewHash('route', N[doors[pos - 1]].n)}">&larr; previous door</a>` : ''}${pos >= 0 && pos < doors.length - 1 ? `<a class="btn" href="${viewHash('route', N[doors[pos + 1]].n)}">next door &rarr;</a>` : ''}</div>`;
  if (SEL === null){ SEL = i; renderSide(); }
}

const VIEWS = {live: vLive, routes: vRoutes, door: a => (BY.has(a) && !(N[BY.get(a)].d || N[BY.get(a)].e) ? vNode(a) : vDoor(a)), node: vNode, stmt: vStmt, stmts: vStmts,
  modules: vModules, ends: vEnds, search: vSearch, legend: vLegend, areas: vAreas, route: vRoute};
function render(){
  const {view, arg, sel} = parseHash();
  const ns = sel !== null ? BY.get(sel) : undefined;
  SEL = ns === undefined ? null : ns;
  document.querySelectorAll('#nav a').forEach(a => a.classList.toggle('on', a.dataset.v === view || (view === 'door' && a.dataset.v === 'routes') || (view === 'stmt' && a.dataset.v === 'stmts')));
  if (view !== 'search') qEl.value = '';
  const sy = window.scrollY, same = render.last === view + '/' + arg + '/' + AF;
  render.last = view + '/' + arg + '/' + AF;
  if (!same || !sel){
    (VIEWS[view] || vLive)(arg);
    if (!same) window.scrollTo(0, 0);
  } else {
    document.querySelectorAll('#main .nd').forEach(g => g.classList.toggle('sel', +g.dataset.i === SEL));
    document.querySelectorAll('#main .chip[data-i]').forEach(c => c.classList.toggle('sel', +c.dataset.i === SEL));
    window.scrollTo(0, sy);
  }
  renderSide();
  if (SEL !== null && window.innerWidth <= 1000 && same) document.getElementById('side').scrollIntoView({behavior: 'smooth'});
}
const afEl = document.getElementById('af');
afEl.innerHTML = '<option value="-1">All areas</option>' + AREAS.map((a, k) => `<option value="${k}">${esc(a.s)} (${AIDX[k].length})</option>`).join('');
afEl.value = String(AF);
afEl.addEventListener('change', () => {
  AF = +afEl.value;
  try { sessionStorage.setItem('ymgap-area', AF); } catch (e) {}
  render();
});
render();

// the header: its height for anchors and sticky parts (--hdr); the Pages menu closes on a click elsewhere or on a link
{ const hd = document.querySelector('header'), setHdr = () => document.documentElement.style.setProperty('--hdr', hd.offsetHeight + 'px'); setHdr(); addEventListener('resize', setHdr);
  const dt = hd.querySelector('details'); if (dt){ document.addEventListener('click', e => { if (dt.open && !dt.contains(e.target)) dt.open = false; }); dt.querySelectorAll('nav a').forEach(a => a.addEventListener('click', () => { dt.open = false; })); } }
</script>
</body>
</html>
'''

if __name__ == '__main__':
    main()
