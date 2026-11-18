#!/usr/bin/env python3
"""scripts/attackview.py — write dag/viewer/attack.html: the map of the work, PLAN.md joined to Lean's own output.

The page shows PLAN.md as written: the OpenAI proof point by point (P1–P9), the two arenas, the connections that
are theorems, the three lines of attack, the facts settled by reading their Lean (F1–F4), the order, each track on
its point of the proof, and what the plan says of itself. Every code span of a PLAN cell is looked up in the Lean
reading (`dag/graph.jsonl`, `dag/statements.jsonl`, through scripts/viewlib.py): a span that resolves to a theorem
or a statement becomes `V.stmt(...)`, linked, with its computed status; every other span stays a code span.

The lookup, in the manner of rh-lean's `scripts/routesview.py`: by full name or unique dotted suffix (`V.resolve`);
when a short name is ambiguous it is tried under the module of `YMGap/` named just before it in the same cell
(`BlockRoute` (`p_mul_le`, `defect_wind_le`)) or before its first dot (`HolonomyTrace.ratio_le_max_letter`). A
name declared in one of the modules on disk that are not in the reading is passed through `V.stmt`, which says
"not in the Lean reading" (the truth). Spans that name the submission's files, or that stand after "rh-lean" in a
clause, are theirs or rh-lean's and are not looked up. A span that does not resolve stays plain code, never marked.

Computed here, nothing typed: the pipeline of P1–P9 (the points where the rate is missing are read from the plan's
sentence "The gap is a rate at P5/P6"); the graph of the connections (an edge is solid when every Lean name of the
row's "Where" cell resolves to a theorem with status proved); the state chips of the lines of attack (only where the
State cell's words are unambiguous); the doors, grouped by what they assume, with their axioms; the layered diagram
of the closed statements that reach the terminal, from `route` and `implies` of `dag/statements.jsonl`.

The one hand-written table is NODES below: the words of a row's "Between" cell that name each node of the graph
of connections. It is shown on the page.
Run from the ym_gap folder with /usr/bin/python3 (standard library only)."""
import collections
import fnmatch
import html
import os
import re

import viewlib as V

PLAN = ('PLAN.md',)
MODS = sorted(f[:-5] for f in os.listdir(V.P('YMGap')) if f.endswith('.lean'))
MODSET = set(MODS)
ABSENT = [m[len('YMGap.'):] for m in V.lean()['absent']]
NAME_RE = re.compile(r"^[A-Za-z_][^\s(){}\[\],;:=<>≤≥≠+*/^|∀∃→↔⟹∧∨¬·−]*$")


def _declared(module):
    """Names declared in YMGap/<module>.lean, read from the source text (for the modules not in the reading)."""
    try:
        with open(V.P('YMGap', module + '.lean'), encoding='utf-8') as f:
            txt = f.read()
    except OSError:
        return set()
    out = set()
    for m in re.finditer(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*"
                         r"(?:theorem|lemma|def|structure|abbrev|class|inductive)\s+([^\s:({\[]+)", txt, re.M):
        out.add(m.group(1))
        out.add(m.group(1).split('.')[-1])
    return out


DECL = {m: _declared(m) for m in ABSENT}


# ------------------------------------------------------------------------------------- the lookup of a code span
def module_span(tok):
    """The module of YMGap/ a code span names (`BlockRoute`, `HorizonFlip.lean`, `YMGap/KerrOrbits.lean`), else None."""
    t = tok[len('YMGap/'):] if tok.startswith('YMGap/') else tok
    t = t[:-5] if t.endswith('.lean') else t
    return t if t in MODSET else None


def lookup(tok, ctx_mod):
    """('res', full) | ('absent', module) | None for one code span, with the module named before it in the cell."""
    L = V.lean()
    if '*' in tok and re.fullmatch(r"[\w.*']+", tok):
        hits = sorted(n for n in list(L['T']) + list(L['S'])
                      if fnmatch.fnmatchcase(n, tok) or fnmatch.fnmatchcase(n, '*.' + tok))
        return ('multi', hits) if 0 < len(hits) <= 12 else None
    if not NAME_RE.match(tok) or re.fullmatch(r'[a-z]{1,5}', tok):
        return None       # a formula, or a bare short word (`fare`, `d`): not looked up
    mod_of = lambda n: (L['T'].get(n) or L['S'].get(n))['module']
    full = V.resolve(tok)
    cands = L['suffix'].get(tok, []) + ([tok] if tok in L['T'] or tok in L['S'] else [])
    if ctx_mod:
        c = sorted(set(n for n in cands if mod_of(n) == 'YMGap.' + ctx_mod))
        if len(c) == 1:
            return 'res', c[0]
        if ctx_mod in DECL and tok.split('.')[-1] in DECL[ctx_mod]:
            return 'absent', ctx_mod        # named under a module not in the reading: not another module's name
    if full:
        return 'res', full
    head, _, rest = tok.partition('.')
    if rest and head in MODSET:
        c = [n for n in L['suffix'].get(rest, []) + ([rest] if rest in L['T'] or rest in L['S'] else [])
             if (L['T'].get(n) or L['S'].get(n))['module'] == 'YMGap.' + head]
        if len(set(c)) == 1:
            return 'res', c[0]
    last = tok.split('.')[-1]
    hits = [m for m in ABSENT if last in DECL[m]]
    for pref in (ctx_mod, head if rest else None):
        if pref in hits:
            return 'absent', pref
    if len(hits) == 1:
        return 'absent', hits[0]
    return None


def scan(text, foreign=False):
    """The code spans of one cell or paragraph, in order: [(start, end, token, kind, value)].
    kind: 'res' (value: full name), 'absent' (value: module), 'module' (value: module), 'theirs', 'plain'.
    The module context and the rh-lean clause reset at a cell boundary or a blank line."""
    out, ctx, far, pos = [], None, foreign, 0
    for m in re.finditer(r'`([^`]+)`', text):
        gap = text[pos:m.start()]
        if '|' in gap or '\n\n' in gap:
            ctx, far = None, foreign
        i_rh = max(gap.rfind('rh-lean'), gap.rfind('thesis `lean/'), gap.rfind('thesis lean/'))
        i_end = max(gap.rfind(';'), gap.rfind(' here'), gap.rfind('. '), gap.rfind('|'))
        if i_rh > i_end:
            far = True
        elif i_end >= 0 and not foreign:
            far = False
            if ctx == '<theirs>':
                ctx = None
        tok = m.group(1).replace('\\|', '|')
        pos = m.end()
        mod = module_span(tok)
        if mod and not foreign:
            ctx, far = mod, False
            out.append((m.start(), m.end(), tok, 'module', mod))
            continue
        if tok.endswith('.lean') or tok.endswith('/') or tok.startswith('YM/'):
            if not far:
                ctx = '<theirs>'
            out.append((m.start(), m.end(), tok, 'theirs', None))
            continue
        if far or ctx == '<theirs>':
            out.append((m.start(), m.end(), tok, 'theirs', None))
            continue
        r = lookup(tok, ctx)
        out.append((m.start(), m.end(), tok, r[0], r[1]) if r else (m.start(), m.end(), tok, 'plain', None))
    return out


def span_html(tok, kind, val):
    if kind == 'multi':
        return '<code>' + html.escape(tok, quote=False) + '</code> (' + ', '.join(V.stmt(n) for n in val) + ')'
    if kind == 'res':
        return V.stmt(val, label=tok)
    if kind == 'absent':
        # V.stmt(tok) when tok resolves to nothing; written out because a short name of a module not in the reading
        # can be the suffix of another module's theorem (`energy_eq`), which V.stmt would show instead
        return (V.stmt(tok) if V.resolve(tok) is None else
                f'<span class="mono">{html.escape(tok)}</span> '
                f'<span class="badge v-inc">not in the Lean reading of {V.lean()["read_on"]}</span>')
    return '<code>' + html.escape(tok, quote=False) + '</code>'


def _place(text, spans):
    """Text with each code span replaced by a placeholder; the placeholders' HTML."""
    out, pos, sub = [], 0, {}
    for k, (a, b, tok, kind, val) in enumerate(spans):
        out.append(text[pos:a])
        key = f'@@S{k}@@'
        sub[key] = span_html(tok, kind, val)
        out.append(key)
        pos = b
    out.append(text[pos:])
    return ''.join(out), sub


def _fill(h, sub):
    return re.sub(r'@@S\d+@@', lambda m: sub[m.group(0)], h)


def md(cell, foreign=False):
    """One PLAN cell (inline markdown) to HTML, every code span looked up."""
    t, sub = _place(cell, scan(cell, foreign))
    return _fill(V.inline(t), sub)


def md_block(text):
    """A stretch of PLAN markdown (paragraphs, lists) to HTML as written, every code span looked up."""
    t, sub = _place(text, scan(text))
    return _fill(V.block(t), sub)


def names_of(cell, foreign=False):
    """The Lean names of a cell, in order, without repeats: [(kind, value, token)] for kinds res and absent."""
    seen, out = set(), []
    for _a, _b, tok, kind, val in scan(cell, foreign):
        for k, v, t in ([('res', n, V.short(n)) for n in val] if kind == 'multi' else [(kind, val, tok)]):
            key = v if k == 'res' else t
            if k in ('res', 'absent') and key not in seen:
                seen.add(key)
                out.append((k, v, t))
    return out


def table_html(rows, foreign_cols=(), row_ids=None, extra=None):
    """A PLAN table as written (rows of raw cells, header first), every cell looked up."""
    head, body = rows[0], rows[1:]
    h = ''.join(f'<th>{V.inline(c) or "&nbsp;"}</th>' for c in head)
    if extra:
        h += f'<th>{html.escape(extra[0])}</th>'
    trs = []
    for i, r in enumerate(body):
        rid = f' id="{row_ids[i]}"' if row_ids else ''
        tds = ''.join(f'<td>{md(c, j in foreign_cols)}</td>' for j, c in enumerate(r))
        if extra:
            tds += f'<td>{extra[1](r)}</td>'
        trs.append(f'<tr{rid}>{tds}</tr>')
    return f'<div class="tbl"><table><thead><tr>{h}</tr></thead><tbody>{"".join(trs)}</tbody></table></div>'


# ------------------------------------------------------------------------------------------ PLAN.md, as written
def plan_text():
    with open(V.P(*PLAN), encoding='utf-8') as f:
        return f.read()


def sub3(title):
    """A `### ` subsection of PLAN.md, cut at the next `### ` or `## ` heading."""
    s = V.section_of(PLAN, title, level=3)
    if s is None:
        return None
    return dict(s, text=re.split(r'^## ', s['text'], flags=re.M)[0])


def para(text, starts):
    """The paragraph of `text` that starts with `starts`, as written ('' when there is none)."""
    for p in re.split(r'\n\s*\n', text):
        if p.strip().startswith(starts):
            return p.strip()
    return ''


def count_spans():
    """Every code span of PLAN.md lines 17–256, looked up as the page looks it up: cells one by one (the column
    'Where, in their Lean' of P1–P9 is theirs), paragraphs one by one."""
    lines = plan_text().split('\n')[16:256]
    res, absent, plain, theirs, modules = collections.Counter(), collections.Counter(), collections.Counter(), 0, 0
    foreign_col, chunks, cur = None, [], []
    for ln in lines:
        if ln.strip().startswith('|'):
            if cur:
                chunks.append(('\n'.join(cur), False))
                cur = []
            cs = V.cells(ln)
            if cs and all(re.fullmatch(r':?-+:?', c) for c in cs):
                continue
            if 'Where, in their Lean' in cs:
                foreign_col = cs.index('Where, in their Lean')
                for c in cs:
                    chunks.append((c, False))
                continue
            if not (cs and re.fullmatch(r'P\d', cs[0])):
                foreign_col = None if not (cs and cs[0].startswith('P')) else foreign_col
            for j, c in enumerate(cs):
                chunks.append((c, foreign_col is not None and j == foreign_col and bool(re.fullmatch(r'P\d', cs[0]))))
        elif not ln.strip():
            if cur:
                chunks.append(('\n'.join(cur), False))
                cur = []
        else:
            cur.append(ln)
    if cur:
        chunks.append(('\n'.join(cur), False))
    for text, far in chunks:
        for _a, _b, tok, kind, val in scan(text, far):
            if kind in ('res', 'multi'):
                res[tok] += 1
            elif kind == 'absent':
                absent[tok] += 1
            elif kind == 'plain':
                plain[tok] += 1
            elif kind == 'theirs':
                theirs += 1
            else:
                modules += 1
    return res, absent, plain, theirs, modules


# ------------------------------------------------------------------------------------------ 2 · the pipeline
def pipeline_svg(prows, rate_at):
    W, bw, gap, top = 1100, 106, 12, 34
    x0 = (W - 9 * bw - 8 * gap) / 2
    s = []
    for i, r in enumerate(prows):
        pid = r[0]
        m = re.match(r'\*\*(.+?)\*\*', r[1])
        title = (m.group(1) if m else r[1]).rstrip('.')
        x = x0 + i * (bw + gap)
        hot = pid in rate_at
        words, lines, cur = title.split(), [], ''
        for w in words:
            if len(cur) + len(w) + 1 > 15 and cur:
                lines.append(cur)
                cur = w
            else:
                cur = (cur + ' ' + w).strip()
        lines.append(cur)
        tl = ''.join(f'<text x="{x + bw / 2:.1f}" y="{top + 42 + 14 * k}" text-anchor="middle">{html.escape(t)}</text>'
                     for k, t in enumerate(lines[:6]))
        s.append(f'<g class="pbox{" hot" if hot else ""}" data-p="{pid}" tabindex="0" role="button" '
                 f'data-tip="{html.escape(V.inline(title))}: open the row">'
                 f'<rect x="{x:.1f}" y="{top}" width="{bw}" height="128" rx="9"/>'
                 f'<text class="pid" x="{x + bw / 2:.1f}" y="{top + 22}" text-anchor="middle">{pid}</text>{tl}</g>')
        if i < 8:
            ax = x + bw
            s.append(f'<path class="parr" d="M{ax + 1:.1f},{top + 64} L{ax + gap - 2:.1f},{top + 64}" marker-end="url(#pa)"/>')
    hot = [i for i, r in enumerate(prows) if r[0] in rate_at]
    if hot:
        xa = x0 + min(hot) * (bw + gap) - 4
        xb = x0 + max(hot) * (bw + gap) + bw + 4
        s.append(f'<path class="rateb" d="M{xa:.1f},{top + 140} L{xa:.1f},{top + 150} L{xb:.1f},{top + 150} L{xb:.1f},{top + 140}"/>'
                 f'<text class="ratet" x="{(xa + xb) / 2:.1f}" y="{top + 168}" text-anchor="middle">'
                 f'the gap is a rate at {"/".join(prows[i][0] for i in hot)} (PLAN.md, "In one line")</text>')
    s.append(f'<text x="{x0:.1f}" y="18">their proof, in order: click a point to open its row</text>')
    return (f'<svg class="pic pipe" viewBox="0 0 {W} {top + 180}" role="img" aria-label="Their proof, P1 to P9">'
            f'<defs><marker id="pa" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto">'
            f'<path d="M0,0 L10,5 L0,10 z" fill="var(--muted)"/></marker></defs>{"".join(s)}</svg>')


# ------------------------------------------------------------------------------------------ 4 · the connections
# The words of a row's "Between" cell that name each node. The only hand-written table of this page; it is shown.
NODES = [
    ('forms', 'the forms of the limit statement', [r'forms of the limit statement', r'^a gap\b']),
    ('trace', 'the trace route', [r'trace route', r'\bthe doubling\b', r'time doubling', r'time transfer spectra']),
    ('swap', 'the swap', [r'\bswap\b']),
    ('kerr', 'the horizons and the orbits', [r'horizons and the orbits']),
    ('blocks', 'their blocks', [r'their blocks']),
    ('triple', 'the spectral triple', [r'spectral triple']),
    ('holonomy', 'the holonomy', [r'\bholonomy\b']),
    ('kernel', 'their kernel (the transfer step)', [r'their kernel', r'the transfer step as']),
    ('letters', 'the letters', [r'\bletters?\b']),
    ('flip', 'the flip', [r'\bflip\b']),
    ('hecke', 'a Hecke step', [r'Hecke step']),
    ('levels', 'the levels', [r'\blevels\b', r'level lattices', r'level route', r'two clocks']),
    ('classes', 'the lattice classes', [r'lattice classes', r'\bthe classes\b', r'half-step']),
    ('curves', 'the supersingular curves', [r'supersingular curves']),
    ('refc', 'the reference coupling', [r'reference coupling']),
    ('winding', 'the winding', [r'\bwinding\b']),
    ('terminal', 'the terminal', [r'\bthe terminal\b']),
]


def nodes_of(between):
    """The nodes a "Between" cell names, in the order its words name them (at most two)."""
    hits = []
    for nid, _lab, pats in NODES:
        for p in pats:
            m = re.search(p, between)
            if m:
                hits.append((m.start(), nid))
                break
    hits.sort()
    out = []
    for _pos, nid in hits:
        if nid not in out:
            out.append(nid)
    return out[:2]


def connection_rows():
    sec = sub3('The connections that are theorems')
    rows = V.table_of(sec['text'], 'Between')
    out = []
    for k, r in enumerate(rows[1:]):
        names = names_of(r[2])
        thm = [v for kind, v, _t in names if kind == 'res' and v in V.lean()['T']]
        proved = [v for v in thm if V.status_of(v)[1] == 'proved']
        nres = len(names)
        solid = bool(names) and len(proved) == nres
        foreign = sum(1 for (_a, _b, _t, kind, _v) in scan(r[2]) if kind == 'theirs')
        plain = [t for (_a, _b, t, kind, _v) in scan(r[2]) if kind == 'plain']
        out.append(dict(i=k, row=r, nodes=nodes_of(V.inline(r[0]).replace('<code>', '').replace('</code>', '')),
                        n=nres, proved=len(proved), thm=len(thm), solid=solid,
                        absent=sum(1 for kind, _v, _t in names if kind == 'absent'), foreign=foreign, plain=plain))
    return rows, out


def connections_svg(conns):
    import math
    used = [n for n, _l, _p in NODES if any(n in c['nodes'] for c in conns)]
    lab = {n: l for n, l, _p in NODES}
    W, H, cx, cy, R = 1100, 640, 550, 318, 250
    pos = {}
    for k, n in enumerate(used):
        a = -math.pi / 2 + 2 * math.pi * k / len(used)
        pos[n] = (cx + R * 1.55 * math.cos(a), cy + R * math.sin(a))
    s = []
    for c in conns:
        tip = (f'{V.inline(c["row"][0])}<br>{c["proved"]} of {c["n"]} Lean names in the "Where" cell resolve to '
               f'theorems with status proved' + (f'; {c["absent"]} not in the Lean reading' if c['absent'] else '')
               + (f'; {c["n"] - c["proved"] - c["absent"]} resolve to statements or theorems not proved'
                  if c['n'] - c['proved'] - c['absent'] > 0 else '')
               + (f'; {len(c["plain"])} spans that resolve to nothing' if c['plain'] else '')
               + (f'; {c["foreign"]} of theirs or of rh-lean, not looked up' if c['foreign'] else '')
               + ('<br><b>solid</b>' if c['solid'] else '<br><b>dashed</b>') + ' · click: the row')
        cls = 'ce' + ('' if c['solid'] else ' dash')
        if len(c['nodes']) == 2:
            (x1, y1), (x2, y2) = pos[c['nodes'][0]], pos[c['nodes'][1]]
            mx, my = (x1 + x2) / 2, (y1 + y2) / 2
            qx, qy = mx + (cx - mx) * 0.25, my + (cy - my) * 0.25
            d = f'M{x1:.1f},{y1:.1f} Q{qx:.1f},{qy:.1f} {x2:.1f},{y2:.1f}'
        elif c['nodes']:
            x1, y1 = pos[c['nodes'][0]]
            ox, oy = (x1 - cx), (y1 - cy)
            nrm = math.hypot(ox, oy) or 1
            ox, oy = ox / nrm * 70, oy / nrm * 70
            d = (f'M{x1 - 14:.1f},{y1:.1f} C{x1 + ox - 40:.1f},{y1 + oy - 30:.1f} '
                 f'{x1 + ox + 40:.1f},{y1 + oy + 30:.1f} {x1 + 14:.1f},{y1:.1f}')
        else:
            continue
        s.append(f'<a href="#conn-{c["i"]}"><path class="{cls}" d="{d}"/><path class="ce-hit" d="{d}" '
                 f'data-tip="{html.escape(tip)}"/></a>')
    for n in used:
        x, y = pos[n]
        w = 7.2 * len(lab[n]) + 22
        s.append(f'<g class="cn{" term" if n == "terminal" else ""}"><rect x="{x - w / 2:.1f}" y="{y - 14:.1f}" width="{w:.1f}" '
                 f'height="28" rx="14"/><text x="{x:.1f}" y="{y + 4.5:.1f}" text-anchor="middle">{html.escape(lab[n])}</text></g>')
    return f'<svg class="pic conn" viewBox="0 0 {W} {H}" role="img" aria-label="The connections that are theorems">{"".join(s)}</svg>'


# ------------------------------------------------------------------------------------------ 5 · the lines
def chip(state):
    """A chip from the State cell, only when its words are unambiguous: it starts with one of the words, or exactly
    one kind of them occurs and none is qualified (\"partly run\")."""
    plain = re.sub(r'[*`]', '', state).strip()
    kinds = [('not started', r'\bnot started\b'), ('follows', r'\bfollows\b'), ('done', r'\bdone\b'),
             ('open', r'\bopen\b'), ('run', r'\brun\b')]
    for k, _p in kinds:
        if plain.lower().startswith(k):
            return k, plain[:len(k)]
    found = {k for k, p in kinds if re.search(p, plain)}
    if 'not started' in found and not re.search(r'\bnot started\b.*\bopen\b|\bopen\b.*\bnot started\b', plain):
        found.discard('open')
    if re.search(r'\b(partly|not|being)\s+(run|done)\b', plain):
        return None
    if len(found) == 1:
        k = found.pop()
        m = re.search(dict(kinds)[k], plain)
        a = max(0, m.start() - 40)
        return k, ('…' if a else '') + plain[a:m.end() + 40] + '…'
    return None


CHIP = {'done': 'b-sealed', 'open': 'b-open', 'not started': 'v-inc', 'run': 'b-route', 'follows': 'b-hyp'}


def line_parts():
    sec = sub3('Three lines of attack')
    text = sec['text']
    parts = re.split(r'^(?=\*\*Line [ABC]:)', text, flags=re.M)
    lines = []
    for p in parts[1:]:
        head = p.strip().split('\n\n')[0]
        m = re.match(r'\*\*Line ([ABC]):', head)
        rows = V.table_of(p, '')
        rest = p.split('\n\n')
        tail = ''
        for q in rest:
            if q.strip().startswith('**Not steps'):
                tail = q.strip()
        lines.append(dict(key=m.group(1), head=head, rows=rows, tail=tail))
    return sec, lines


def lines_html(lines, inputs, order_item):
    out = []
    for ln in lines:
        key = ln['key']
        strip, cards = [], []
        for r in ln['rows'][1:]:
            sid, step, state = (r + ['', '', ''])[:3]
            cid = f'step-{key}-{len(cards)}'
            c = chip(state)
            ch = (f'<span class="badge {CHIP[c[0]]}" data-tip="{html.escape("from the State cell: " + c[1])}">{html.escape(c[0])}</span>'
                  if c else '<span class="badge v-inc nochip" data-tip="the State cell is not one word: read it">—</span>')
            is_in = sid in inputs
            strip.append(f'<a class="sstep{" inp" if is_in else ""}" href="#{cid}">{html.escape(sid)}{ch}</a>')
            nm = names_of(step) + [x for x in names_of(state) if x not in names_of(step)]
            names = ''.join(f'<li>{span_html(t, k, v)}</li>' for k, v, t in nm)
            mark = (f'<div class="open-note inputnote">{md(order_item)}</div>' if is_in else '')
            cards.append(f'<div class="card step{" inp" if is_in else ""}" id="{cid}"><div class="sh"><b>{html.escape(sid)}</b>{ch}</div>'
                         f'{mark}<div class="sk">Step</div><div class="sv">{md(step)}</div>'
                         f'<div class="sk">State</div><div class="sv">{md(state)}</div>'
                         + (f'<details class="nm"><summary>Lean names in this row ({len(nm)})</summary><ul>{names}</ul></details>'
                            if nm else '<div class="sk">No Lean name in this row.</div>') + '</div>')
        out.append(f'<h3 id="line-{key}">{md(ln["head"])}</h3><div class="strip">{"<span class=arrow>→</span>".join(strip)}</div>'
                   f'<div class="cards">{"".join(cards)}</div>')
        if ln['tail']:
            out.append(f'<p>{md(ln["tail"])}</p>')
    return ''.join(out)


# ------------------------------------------------------------------------------------------ 6 · the doors
def doors_html():
    """The doors, grouped by the set of statements each assumes; when no two doors share a set, by its size."""
    L = V.lean()
    assumed = {d: tuple(sorted((set(L['T'][d]['hyp_heads']) | set(L['T'][d]['hyp_stmts'])) & set(L['S'])))
               for d in L['doors']}
    shared = len(set(assumed.values())) < len(assumed)
    groups = collections.defaultdict(list)
    for d, a in assumed.items():
        groups[a if shared else len(a)].append(d)
    out = []
    for k in sorted(groups, key=lambda k: (len(k), [V.short(x) for x in k]) if shared else k):
        ds = sorted(groups[k], key=lambda d: ([V.short(x) for x in assumed[d]], d))
        rows = []
        for d in ds:
            t = L['T'][d]
            ax = t['axioms'] or []
            axs = ', '.join((f'<b class="sorryax">{html.escape(a)}</b>' if a == 'sorryAx' else html.escape(a))
                            for a in ax) or 'not read'
            hy = '<br>'.join(V.stmt(x) for x in assumed[d]) or '<span class="note">no statement of the project</span>'
            rows.append(f'<tr><td>{V.stmt(d)}<div class="note mono">{html.escape(t["module"])}</div></td>'
                        f'<td>{hy}</td><td class="mono">{axs}</td></tr>')
        n = len(k) if shared else k
        head = (f'{n} statement{"" if n == 1 else "s"} assumed' if n else 'no statement of the project assumed')
        out.append(f'<div class="card dgroup"><h4>{head}: {len(ds)} door{"" if len(ds) == 1 else "s"}</h4>'
                   f'<div class="tbl"><table><thead><tr><th>door</th><th>assumes (computed status)</th>'
                   f'<th>axioms Lean printed</th></tr></thead><tbody>{"".join(rows)}</tbody></table></div></div>')
    return shared, len(set(assumed.values())), len(groups), ''.join(out)


def routes_svg():
    """The closed statements that reach the terminal, layered by the longest chain of `implies` to the terminal
    (statements that imply each other are drawn together), coloured by computed status."""
    L = V.lean()
    S = L['S']
    shown = [n for n, s in S.items() if s.get('route') is not None]
    sset = set(shown)
    edges = {}
    for n in shown:
        for e in S[n].get('implies') or []:
            if e['to'] in sset and e['to'] != n:
                key = (n, e['to'])
                old = edges.get(key)
                dash = bool(e['with'])
                edges[key] = dict(dash=(old['dash'] and dash) if old else dash,
                                  by=(old['by'] if old else []) + [V.short(e['by']) + (' with ' + ', '.join(V.short(w) for w in e['with']) if e['with'] else '')])
    succ = collections.defaultdict(set)
    for (a, b) in edges:
        succ[a].add(b)
    reach = {}
    for n in shown:
        seen, st = set(), [n]
        while st:
            x = st.pop()
            for y in succ[x]:
                if y not in seen:
                    seen.add(y)
                    st.append(y)
        reach[n] = seen
    comp = {}
    for n in sorted(shown):
        if n in comp:
            continue
        cl = sorted([n] + [m for m in reach[n] if n in reach[m]])
        for m in cl:
            comp[m] = cl[0]
    members = collections.defaultdict(list)
    for n in shown:
        members[comp[n]].append(n)
    csucc = collections.defaultdict(set)
    for (a, b) in edges:
        if comp[a] != comp[b]:
            csucc[comp[a]].add(comp[b])
    layer = {}

    def lay(c, stack=()):
        if c in layer:
            return layer[c]
        if c == comp[V.TERMINAL]:
            layer[c] = 0
            return 0
        layer[c] = 1 + max([lay(d, stack + (c,)) for d in csucc[c]] or [0])
        return layer[c]

    for c in members:
        lay(c)
    maxL = max(layer.values())
    cols = collections.defaultdict(list)
    for c in members:
        cols[layer[c]].append(c)
    # order: by barycentre of successors, from the terminal leftwards
    rowh, boxh, colw, boxw, padx, pady = 26, 20, 300, 262, 16, 34
    ypos = {}
    for l in range(0, maxL + 1):
        cs = cols[l]

        def bary(c):
            ys = [ypos[d] for d in csucc[c] if d in ypos and layer[d] < l]
            return (sum(ys) / len(ys) if ys else 0, V.short(c))
        cs.sort(key=bary)
        y = 0
        for c in cs:
            ypos[c] = y + (len(members[c]) - 1) * rowh / 2
            y += len(members[c]) * rowh + 12
        cols[l] = cs
    heights = {l: sum(len(members[c]) * rowh + 12 for c in cols[l]) for l in cols}
    Hmax = max(heights.values())
    W = padx * 2 + (maxL + 1) * colw
    npos = {}
    for l in range(maxL + 1):
        off = (Hmax - heights[l]) / 2
        x = padx + (maxL - l) * colw
        y = off
        for c in cols[l]:
            for k, n in enumerate(sorted(members[c], key=V.short)):
                npos[n] = (x, pady + y + k * rowh)
            y += len(members[c]) * rowh + 12
    cls = {'proved': 'st-proved', 'the sorry': 'st-sorry', 'from the sorry': 'st-from', 'hypothesis': 'st-hyp'}
    s = []
    for (a, b), e in sorted(edges.items()):
        if comp[a] == comp[b]:
            continue
        (x1, y1), (x2, y2) = npos[a], npos[b]
        x1 += boxw
        y1 += boxh / 2
        y2 += boxh / 2
        mx = (x1 + x2) / 2
        d = f'M{x1:.1f},{y1:.1f} C{mx:.1f},{y1:.1f} {mx:.1f},{y2:.1f} {x2:.1f},{y2:.1f}'
        tip = html.escape(f'{V.short(a)} → {V.short(b)}<br>by ' + '<br>by '.join(html.escape(x) for x in e['by']))
        s.append(f'<path class="re{" dash" if e["dash"] else ""}" data-a="{html.escape(a)}" data-b="{html.escape(b)}" d="{d}" data-tip="{tip}"/>')
    for c, ms in members.items():
        if len(ms) > 1:
            xs = [npos[m] for m in ms]
            x, y0 = xs[0][0], min(p[1] for p in xs)
            y1 = max(p[1] for p in xs) + boxh
            s.append(f'<rect class="eqbox" x="{x - 6:.1f}" y="{y0 - 5:.1f}" width="{boxw + 12}" height="{y1 - y0 + 10:.1f}" rx="8" '
                     f'data-tip="{len(ms)} statements that imply each other through theorems of the project"/>')
    for n in shown:
        x, y = npos[n]
        kind, lab, _c = V.status_of(n)
        txt = V.short(n)
        if len(txt) > 36:
            txt = txt[:35] + '…'
        s.append(f'<a href="index.html#/stmt/{html.escape(n)}"><g class="rn {cls.get(lab, "st-hyp")}" data-n="{html.escape(n)}" '
                 f'data-tip="{html.escape(V.short(n))}: {html.escape(lab)} · {html.escape(S[n]["module"])}">'
                 f'<rect x="{x:.1f}" y="{y:.1f}" width="{boxw}" height="{boxh}" rx="5"/>'
                 f'<text x="{x + 8:.1f}" y="{y + 14:.1f}">{html.escape(txt)}</text></g></a>')
    for l in range(maxL + 1):
        x = padx + (maxL - l) * colw
        t = 'the terminal' if l == 0 else f'{l} step{"s" if l > 1 else ""} of the longest chain to the terminal'
        s.append(f'<text class="colh" x="{x:.1f}" y="16">{t}</text>')
    H = pady + Hmax + 10
    return (f'<svg class="pic routes" width="{W}" height="{H:.0f}" viewBox="0 0 {W} {H:.0f}" role="img" aria-label="Closed statements that reach the terminal">'
            f'{"".join(s)}</svg>'), len(shown), len(edges), maxL


# ------------------------------------------------------------------------------------------ 8 · the tracks
TRACK_PAGES = [  # which page of dag/viewer/ draws a track, by the words of the Track cell
    (r'^Trace route', ['trace.html', 'kerr.html']), (r'^Holonomy', ['holonomy.html']),
    (r'^The limit forms', ['statement.html', 'kerr.html']), (r'^The levels', ['statement.html']),
    (r'^The transfer kernel', ['gap.html']), (r'^Blocks and lattice classes', ['holonomy.html']),
    (r'^Twists and loops', ['holonomy.html']), (r'^Entropy and curvature', ['gap.html']),
]


def track_links(r):
    titles = dict(V.PAGES)
    for p, pages in TRACK_PAGES:
        if re.search(p, r[0]):
            out = []
            for pg in pages:
                on = os.path.exists(V.P('dag', 'viewer', pg))
                out.append(f'<a href="{pg}">{html.escape(titles.get(pg, pg))}</a>'
                           + ('' if on else ' <span class="badge v-inc">page not yet written</span>'))
            return '<br>'.join(out)
    return '<span class="note">no page</span>'


# ------------------------------------------------------------------------------------------ the page
def not_here(module, starts):
    for d in V.module_doc(module):
        if d['plain'].startswith(starts):
            return f'<details class="wr"><summary><code>YMGap/{module}.lean</code>: {d["h"]}</summary>{d["html"]}</details>'
    return f'<p class="note">No section "{starts}" in the docstring of YMGap/{module}.lean.</p>'


EXTRA_CSS = '''
<style>
.pic.pipe .pbox rect{fill:var(--panel);stroke:var(--line);stroke-width:1.2}
.pic.pipe .pbox{cursor:pointer} .pic.pipe .pbox:hover rect,.pic.pipe .pbox.on rect{stroke:var(--accent);stroke-width:2}
.pic.pipe .pbox.hot rect{fill:var(--open-bg);stroke:var(--open);stroke-width:2}
.pic.pipe .pbox text{fill:var(--ink);font-size:11.5px} .pic.pipe .pbox .pid{font-family:var(--mono);font-size:14px;font-weight:650}
.pic.pipe .parr{stroke:var(--muted);stroke-width:1.3;fill:none}
.pic.pipe .rateb{stroke:var(--open);stroke-width:1.6;fill:none} .pic.pipe .ratet{fill:var(--open);font-size:12px}
#prow .tbl th{width:200px}
tr.hl td{background:var(--door-bg)}
.pic.conn .ce{fill:none;stroke:var(--sealed);stroke-width:2.2;opacity:.85} .pic.conn .ce.dash{stroke:var(--live);stroke-dasharray:6 5}
.pic.conn .ce-hit{fill:none;stroke:transparent;stroke-width:12;cursor:pointer}
.pic.conn .cn rect{fill:var(--panel);stroke:var(--ink);stroke-width:1.1} .pic.conn .cn text{fill:var(--ink);font-size:12.5px}
.pic.conn .cn.term rect{fill:var(--live-bg);stroke:var(--live)}
.strip{display:flex;flex-wrap:wrap;gap:6px 4px;align-items:center;margin:0 0 12px}
.strip .arrow{color:var(--muted)}
.sstep{display:inline-flex;gap:5px;align-items:center;border:1px solid var(--line);border-radius:8px;padding:2px 8px;
  background:var(--panel);color:var(--ink);font-family:var(--mono);font-size:12.5px}
.sstep.inp{border-color:var(--open);border-width:2px}
.cards{display:grid;grid-template-columns:repeat(auto-fill,minmax(340px,1fr));gap:12px;margin:0 0 16px}
.card.step{margin:0;font-size:13.5px} .card.step.inp{border-color:var(--open);border-width:2px}
.card.step .sh{display:flex;gap:8px;align-items:center;margin:0 0 4px;font-family:var(--mono)}
.card.step .sv{margin:0 0 6px;overflow-wrap:anywhere;max-height:360px;overflow-y:auto}
.sk{font-size:11.5px;color:var(--muted);text-transform:uppercase;letter-spacing:.03em}
details.nm summary{cursor:pointer;font-size:12.5px;color:var(--muted)} details.nm ul{margin:4px 0;padding-left:18px;font-size:12.5px}
.inputnote{font-size:13px}
.card.dgroup .dh{margin:0 0 4px;font-size:13px;overflow-wrap:anywhere}
.sorryax{color:var(--open)}
.pic.routes .rn rect{stroke-width:1.3} .pic.routes .rn text{font-family:var(--mono);font-size:11px;fill:var(--ink)}
.pic.routes .st-proved rect{fill:var(--sealed-bg);stroke:var(--sealed)} .pic.routes .st-sorry rect{fill:var(--open-bg);stroke:var(--open)}
.pic.routes .st-from rect{fill:var(--live-bg);stroke:var(--live)} .pic.routes .st-hyp rect{fill:var(--equiv-bg);stroke:var(--equiv)}
.pic.routes .re{fill:none;stroke:var(--muted);stroke-width:1;opacity:.45} .pic.routes .re.dash{stroke-dasharray:4 3}
.pic.routes .re.on{stroke:var(--accent);opacity:1;stroke-width:1.8}
.pic.routes .eqbox{fill:none;stroke:var(--line);stroke-dasharray:3 3}
.pic.routes .colh{font-size:12px;fill:var(--muted)}
.routes-wrap{overflow-x:auto}
.chart.routes-wrap svg{width:auto;max-width:none}
</style>'''


def main():
    L = V.lean()
    text = plan_text()

    # 1 · the object
    obj = sub3('The object')
    psec = V.section_of(PLAN, 'The OpenAI proof')
    one_line = para(psec['text'], '**In one line.**')
    ref_coupling = para(psec['text'], '**On the reference coupling.**')
    m = re.search(r'rate at ((?:P\d/?)+)', one_line)
    rate_at = m.group(1).split('/') if m else []
    nsorry = [n for n, t in L['T'].items() if t['sorry']]
    closed = [n for n, s in L['S'].items() if not s['arity']]
    stat = lambda b, s: f'<div class="stat"><b>{b}</b><span>{s}</span></div>'
    tiles = (stat(len(L['T']), 'theorems of YMGap/ in the reading') + stat(len(L['by_module']), 'modules in the reading')
             + stat(len(closed), 'closed statements') + stat(len(L['S']) - len(closed), 'predicates')
             + stat(len(L['doors']), 'doors: theorems that conclude the terminal')
             + stat(len(L['on_route']), 'theorems a door\'s proof reaches') + stat(len(nsorry), 'theorems whose proof is sorry')
             + stat(len(L['absent']), 'modules on disk not in the reading'))

    # 2 · P1–P9
    prows = V.table_of(psec['text'], '#')
    prow_html = {}
    for r in prows[1:]:
        prow_html[r[0]] = ('<div class="tbl"><table><tbody>' + ''.join(
            f'<tr><th>{V.inline(h)}</th><td>{md(c, h.startswith("Where"))}</td></tr>' for h, c in zip(prows[0], r))
            + '</tbody></table></div>')
    where_col = [j for j, h in enumerate(prows[0]) if h.startswith('Where')]

    # 3 · arenas
    arenas = sub3('Two arenas')
    arena_rows = V.table_of(arenas['text'], 'Arena')
    arena_after = para(arenas['text'], '`partition_eq` was read')

    # 4 · connections
    conn_sec = sub3('The connections that are theorems')
    conn_rows, conns = connection_rows()
    conn_lede = para(conn_sec['text'], 'Progress on any one form')

    # 5 · lines
    lines_sec, lines = line_parts()
    lines_lede = para(lines_sec['text'], 'Each line has')
    order = sub3('The order')
    order_items = re.findall(r'^\d+\.\s+(.*(?:\n(?!\d+\.).*)*)', order['text'], re.M)
    inputs_item = next((it.strip() for it in order_items if 'open mathematics' in it), '')
    m = re.search(r'The inputs (.+?) are the open mathematics', inputs_item)
    inputs = re.findall(r'[A-C]\d', m.group(1)) if m else []

    # 6 · doors
    door_shared, door_sets, door_groups, doors = doors_html()
    rsvg, n_shown, n_edges, maxL = routes_svg()
    door_note = ('' if door_shared else
                 f'The {len(L["doors"])} doors assume {door_sets} different sets of statements: no two share a set, so '
                 f'they are grouped here by how many statements they assume.')

    # 7 · facts, order
    facts = sub3('Facts still to settle')
    fact_rows = V.table_of(facts['text'], '')

    # 8 · tracks
    tsec = V.section_of(PLAN, 'Each track, on its point')
    track_rows = V.table_of(tsec['text'], 'Track')

    # 9 · what it says of itself
    m = re.search(r'[^.\n]*Nothing in it is a claim that the gap is proved\.', text)
    self_claim = m.group(0).strip() if m else ''
    read_para = para(text, '**Read for these three sections.**')

    # the count
    res, absent, plain, theirs, nmod = count_spans()

    m = re.search(r'The gap is a rate[^.]*\.', one_line)
    rate_sentence = V.inline(m.group(0)) if m else ''
    node_rows = ''.join(f"<tr><td>{html.escape(l)}</td><td class='mono'>{html.escape(' · '.join(p))}</td></tr>"
                        for _n, l, p in NODES)
    labs = {n: l for n, l, _p in NODES}
    conn_node_rows = ''.join(f"<tr><td>{V.inline(c['row'][0])}</td><td>{html.escape(' — '.join(labs[x] for x in c['nodes']) or 'none')}</td>"
                             f"<td class='n'>{c['proved']} / {c['n']}</td></tr>" for c in conns)
    conn_table = table_html(conn_rows, row_ids=['conn-%d' % c['i'] for c in conns])

    body = f'''{EXTRA_CSS}
<section id="object">
<h2>The attack: the map of the work</h2>
<p class="lede">This page is PLAN.md, shown as written, joined to Lean's own output. Every code span in a cell of the
plan that names a theorem or a statement of the Lean reading is linked and carries the status Lean's output gives it;
every other code span stays as the plan wrote it. Nothing on this page says or suggests that the mass gap is proved:
the terminal {V.stmt(V.TERMINAL)} is proved from the project's one <code>sorry</code>, {V.stmt(V.OPEN_THEOREM)}.</p>
<h3>1 · The object (PLAN.md, "The attack", as written)</h3>
<div class="card">{md_block(obj['text'])}</div>
<div class="card">{md_block(one_line)}</div>
<h4>The terminal, the sorry and the counts, from the Lean reading of {L['read_on']}</h4>
<div class="stats">{tiles}</div>
{V.lean_card([V.OPEN_THEOREM, V.ROOT_THEOREM], 'Lean: the sorry and the terminal proved from it')}
</section>

<section id="proof">
<h2>2 · Their proof, point by point (P1–P9)</h2>
<p class="lede">The nine points of the OpenAI proof, in the plan's order. The two boxes in colour are the points the
plan names in its sentence "{rate_sentence}"
Click a point to open its row; the full table follows, as written, with the Lean names of this project looked up.
The column "Where, in their Lean" names the submission's files and constants: those are not in the reading of
<code>YMGap/</code> and are shown as code.</p>
<div class="chart">{pipeline_svg(prows[1:], rate_at)}</div>
<div id="prow"></div>
<details class="wr" open><summary>The table, as written (PLAN.md, "The OpenAI proof, point by point")</summary>
{table_html(prows, foreign_cols=where_col, row_ids=['P-' + r[0] for r in prows[1:]])}</details>
<div class="card">{md_block(ref_coupling)}</div>
</section>

<section id="arenas">
<h2>3 · Two arenas</h2>
<p class="lede">Partition functions cross their renormalisation group for free, by <code>partition_eq</code>;
correlations have to be carried. The plan's table and the sentence after it, as written.</p>
{table_html(arena_rows)}
<div class="card">{md_block(arena_after)}</div>
</section>

<section id="connections">
<h2>4 · The connections that are theorems</h2>
<p class="lede">{md(conn_lede)} Each row of the plan's table is an edge between the things its "Between" cell names.
An edge is <b>solid</b> when every Lean name of the row's "Where" cell resolves to a theorem whose status is proved;
<b>dashed</b> otherwise (a name not in the reading, a statement rather than a theorem, a theorem from the sorry, or no
Lean name at all). Hover an edge for the count; click it for the row. A loop is a row that names one node.</p>
<div class="chart">{connections_svg(conns)}
<div class="legend"><span style="color:var(--sealed)"><i class="ln"></i>every name of "Where" a proved theorem</span><span style="color:var(--live)"><i class="ln" style="border-top-style:dashed"></i>otherwise</span></div></div>
<details class="wr"><summary>How the nodes are read from the "Between" cell (the one hand-written table of this page)</summary>
<div class="tbl"><table><thead><tr><th>node</th><th>words of the "Between" cell</th></tr></thead><tbody>
{node_rows}
</tbody></table></div>
<p>The first two nodes named, in the order the cell names them. Rows and their nodes:</p>
<div class="tbl"><table><thead><tr><th>Between</th><th>nodes</th><th>"Where": proved theorems / Lean names</th></tr></thead><tbody>
{conn_node_rows}
</tbody></table></div></details>
{conn_table}
</section>

<section id="lines">
<h2>5 · Three lines of attack</h2>
<p class="lede">{md(lines_lede)} Each step is a card with its step and its state as written and its Lean names looked
up. The chip is read from the State cell only where its words are unambiguous (it starts with "done", "open", "not
started", "run" or "follows", or exactly one of these occurs); a dash means: read the cell. A card with a red border
is one of the inputs the plan calls the open mathematics.</p>
{lines_html(lines, inputs, inputs_item)}
</section>

<section id="doors">
<h2>6 · The doors</h2>
<p class="lede">Every theorem whose conclusion is the terminal ({len(L['doors'])} in the reading), grouped by the set of
statements it assumes; each with those statements and their computed statuses, and the axioms Lean printed for it.
{door_note}
A door is a theorem: it says that its hypotheses give the terminal. The one door with no hypothesis is the open
statement's own file, and Lean prints <code>sorryAx</code> for it.</p>
{doors}
<h3>The closed statements that reach the terminal</h3>
<p class="lede">{n_shown} closed statements with a route to the terminal, from <code>route</code> and
<code>implies</code> of <code>dag/statements.jsonl</code>; {n_edges} pairs joined by a theorem. Columns: the length of
the longest chain of such theorems to the terminal; statements that imply each other are drawn in one dotted frame.
A dashed line is a theorem that needs another hypothesis as well. Hover a statement to light its lines; click it for
the statement graph.</p>
<div class="chart routes-wrap">{rsvg}
<div class="legend"><span style="color:var(--sealed)"><i></i>proved</span><span style="color:var(--open)"><i></i>the sorry</span><span style="color:var(--live)"><i></i>from the sorry</span><span style="color:var(--equiv)"><i></i>hypothesis</span></div></div>
</section>

<section id="facts">
<h2>7 · Facts settled by reading their Lean (F1–F4), and the order</h2>
<p class="lede">The plan's table "Facts still to settle, each a reading of their Lean" and its section "The order", as
written.</p>
{table_html(fact_rows)}
<h3>The order</h3>
<div class="card">{md_block(order['text'])}</div>
</section>

<section id="tracks">
<h2>8 · Each track on its point of the proof</h2>
<p class="lede">The plan's table, as written; the last column links the page of this viewer that draws the track.</p>
{table_html(track_rows, extra=('drawn on', track_links))}
</section>

<section id="self">
<h2>9 · What the plan says of itself</h2>
<div class="open-note">{md(self_claim)}</div>
<div class="card">{md_block(read_para)}</div>
<h3>What is not here</h3>
<p class="lede">The modules of the terminal and of the open statement say what they do not prove. Their words, as
written.</p>
{not_here('MassGap', 'What is not here')}
{not_here('LossContraction', 'What is not here')}
</section>
'''
    script = r'''
const PROWS = D.prows;
function openRow(p){
  document.querySelectorAll('.pbox').forEach(b => b.classList.toggle('on', b.getAttribute('data-p') === p));
  document.querySelectorAll('tr.hl').forEach(r => r.classList.remove('hl'));
  const tr = $('P-' + p); if (tr) tr.classList.add('hl');
  $('prow').innerHTML = PROWS[p] ? '<h4>' + esc(p) + ', as written</h4>' + PROWS[p] : '';
}
function wirePipeline(){
  document.querySelectorAll('.pbox').forEach(b => { const p = b.getAttribute('data-p');
    b.addEventListener('click', () => openRow(p));
    b.addEventListener('keydown', e => { if (e.key === 'Enter' || e.key === ' ') openRow(p); }); });
  openRow(D.first);
}
function wireRoutes(){
  const lines = Array.from(document.querySelectorAll('.pic.routes .re'));
  document.querySelectorAll('.pic.routes .rn').forEach(g => { const n = g.getAttribute('data-n');
    g.addEventListener('pointerenter', () => lines.forEach(l => l.classList.toggle('on', l.getAttribute('data-a') === n || l.getAttribute('data-b') === n)));
    g.addEventListener('pointerleave', () => lines.forEach(l => l.classList.remove('on'))); });
}
wirePipeline(); wireRoutes();
'''
    anchors = [('object', '1 · The object'), ('proof', '2 · P1–P9'), ('arenas', '3 · Two arenas'),
               ('connections', '4 · Connections'), ('lines', '5 · Lines A, B, C'), ('doors', '6 · The doors'),
               ('facts', '7 · F1–F4, the order'), ('tracks', '8 · Tracks'), ('self', '9 · What it says of itself')]
    foot = V.footer('PLAN.md is shown as written; the statuses beside its names are Lean\'s. The chips of section 5 '
                    'are read from the plan\'s words, not from Lean.')
    blob = {'prows': prow_html, 'first': prows[1][0] if len(prows) > 1 else ''}
    V.write('attack.html', V.page('attack.html', 'ym_gap · the attack', anchors, body, foot, blob, script))

    # the report of the lookup
    print(f'code spans of PLAN.md lines 17–256: {sum(res.values())} resolved to the reading '
          f'({len(res)} distinct), {sum(absent.values())} in modules not in the reading ({len(absent)} distinct), '
          f'{sum(plain.values())} resolved to nothing ({len(plain)} distinct), {theirs} theirs or rh-lean\'s (not looked '
          f'up), {nmod} module names')
    print('most frequent unresolved:', ', '.join(f'{t} ×{n}' for t, n in plain.most_common(10)))
    print('not in the reading:', ', '.join(sorted(absent)))
    print(f'doors: {len(L["doors"])}, {door_sets} distinct sets, {door_groups} groups; routes diagram: {n_shown} statements, {n_edges} edges, '
          f'{maxL + 1} columns; connections: {len(conns)} rows, {sum(c["solid"] for c in conns)} solid; '
          f'inputs marked: {inputs}; rate at: {rate_at}')
    for c in conns:
        print('  conn', c['i'], c['nodes'], f'{c["proved"]}/{c["n"]}', 'solid' if c['solid'] else 'dashed', c['plain'][:4])
    for ln in lines:
        print('  line', ln['key'], [(r[0], (chip(r[2]) or ('—',))[0]) for r in ln['rows'][1:]])


if __name__ == '__main__':
    main()
