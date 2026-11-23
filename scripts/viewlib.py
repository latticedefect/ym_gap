#!/usr/bin/env python3
"""scripts/viewlib.py — what the pages of dag/viewer/ share.

The viewer of ym_gap, built in the way of rh-lean's (`rh-lean/scripts/viewer.py`, `receiptlib.py`, the `*view.py`
family; Tom, 2026-11-17: "build the same vissizuliation tool we have in RH lean"). One script per page:
`scripts/<name>view.py` writes `dag/viewer/<name>.html`; `scripts/viewer.py` writes `dag/viewer/index.html`, the
statement graph. Every page is one self-contained file: HTML, CSS and JS inline, no library, standard-library Python.

Rules every page keeps (they are the rules of dag/README.md):

- **No status is typed in.** A Lean name on a page is shown through `stmt` or `lean_card`, which read
  `dag/graph.jsonl` and `dag/statements.jsonl` (written by `scripts/graph.py` from the compiled project). A name that
  is not in that reading is shown as "not in the Lean reading", never as proved. A short name that is the suffix of
  several declarations of the reading is shown as "ambiguous: n names", the candidates in its tip.
- **A picture is a picture.** What a page computes in the browser (float64) is a drawing of the formula of a named
  Lean statement. It is not a receipt and not a status, and the page says so.
- **Numbers of a run are read from its files** (`scratch_<name>/`) when the script runs. None is typed in.
- **Prose is the record's.** What a statement says comes from its docstring or from PLAN.md, as written there.
  Nothing on a page says the gap is proved: the terminal rests on the project's one `sorry`.

This module gives: the Lean reading (`lean`, `resolve`, `stmt`, `lean_card`, `doc_of`), markdown shown as written
(`inline`, `block`, `sections`, `section_of`, `table_of`), the page (`page`, `write`, `CSS`, `JS` with two SVG
charts `plot` and `bars` and a few drawing helpers), and the list of pages (`PAGES`).
Run the page scripts from the ym_gap folder with /usr/bin/python3."""
import datetime
import html
import json
import os
import re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P = lambda *a: os.path.join(ROOT, *a)

TERMINAL = 'YangMills.JointExistenceWithGap'
ROOT_THEOREM = 'YangMills.jointExistenceWithGap'      # the terminal proved from the project's one sorry
OPEN_THEOREM = 'YangMills.wordLossContraction'        # the sorry

# the pages of dag/viewer/, in the order of every header. A page is listed here before its script exists; the header
# of a page links only to the pages whose file is on disk when it is written (see `page`).
PAGES = [('lab.html', 'Where the gap lives: a lab'), ('lfun.html', 'Characters and L-functions: a lab'),
         ('model.html', 'The model in 3D'),
         ('statement.html', 'The mass gap statement'),
         ('gap.html', 'The gap, geometrically'), ('kerr.html', 'Kerr'), ('plaquette.html', 'Plaquette action and E₈'),
         ('code.html', 'The code of E₈ (Moxness)'),
         ('trace.html', 'Trace route'), ('holonomy.html', 'Holonomy and classes'),
         ('area.html', 'Area law, vortices and the start'), ('sheet.html', 'The area law in 3D'),
         ('seven.html', 'The coarse loop and order seven'), ('sectors.html', 'Line A’s start: ℤ/2 sectors'),
         ('cube.html', 'The cube route'), ('path.html', 'The proof path'),
         ('routes.html', 'Routes, reassessed'), ('compression.html', 'Compression: the geometry'), ('attack.html', 'The attack'),
         ('index.html#/live', 'Statement graph →')]


# ---------------------------------------------------------------------------------------------- the Lean reading
_LEAN = {}


def _jsonl(path):
    with open(path, encoding='utf-8') as f:
        return [json.loads(l) for l in f if l.strip()]


def lean():
    """Lean's own output, as scripts/graph.py wrote it.

    T: theorem name -> row of dag/graph.jsonl. S: statement name -> row of dag/statements.jsonl.
    doors: theorems whose conclusion is the terminal. on_route: every theorem a door's proof reaches.
    users: theorem -> number of theorems of YMGap/ that use it. by_module: module -> its theorems.
    absent: modules of YMGap/ on disk with no theorem in the reading (not compiled when it was made).
    read_on: the date of the reading (the modification time of dag/graph.jsonl)."""
    if _LEAN:
        return _LEAN
    T = {t['name']: t for t in _jsonl(P('dag', 'graph.jsonl'))}
    S = {s['name']: s for s in _jsonl(P('dag', 'statements.jsonl'))}
    doors = sorted(n for n, t in T.items() if t['concl_head'] == TERMINAL)
    on_route, stack = set(), list(doors)
    while stack:
        x = stack.pop()
        if x not in on_route:
            on_route.add(x)
            stack += [d for d in T[x]['deps'] if d in T] if x in T else []
    users, by_module = {}, {}
    for t in T.values():
        by_module.setdefault(t['module'], []).append(t['name'])
        for d in t['deps']:
            users[d] = users.get(d, 0) + 1
    on_disk = sorted('YMGap.' + f[:-5] for f in os.listdir(P('YMGap')) if f.endswith('.lean'))
    suffix = {}
    for n in list(T) + list(S):
        parts = n.split('.')
        for k in range(1, len(parts)):
            suffix.setdefault('.'.join(parts[k:]), []).append(n)
    _LEAN.update(T=T, S=S, doors=doors, on_route=on_route, users=users, by_module=by_module,
                 absent=[m for m in on_disk if m not in by_module], suffix=suffix,
                 read_on=datetime.date.fromtimestamp(os.path.getmtime(P('dag', 'graph.jsonl'))).isoformat())
    return _LEAN


def resolve(name):
    """The full Lean name for `name`: itself when it is in the reading, else the one name it is a dotted suffix of
    (`KerrOrbits.cubic_form` for `YangMills.KerrOrbits.cubic_form`). None when there is none or more than one."""
    L = lean()
    if name in L['T'] or name in L['S']:
        return name
    c = L['suffix'].get(name, [])
    return c[0] if len(c) == 1 else None


def status_of(name):
    """(kind, label, css class) for a full name of the reading. kind is 'theorem' or 'statement'."""
    L = lean()
    if name in L['T']:
        t = L['T'][name]
        if t['sorry']:
            return 'theorem', 'the sorry', 'b-open'
        if t['reaches_sorry']:
            return 'theorem', 'from the sorry', 'b-live'
        return 'theorem', 'proved', 'b-sealed'
    s = L['S'][name]
    if s['arity']:
        return 'statement', 'predicate', 'v-inc'
    st = s.get('status', 'defined')
    return 'statement', st, {'proved': 'b-sealed', 'open: the sorry': 'b-open', 'from the sorry': 'b-live',
                             'hypothesis': 'b-hyp', 'defined': 'v-inc'}.get(st, 'v-inc')


def short(name):
    return name[len('YangMills.'):] if name.startswith('YangMills.') else name


def stmt(name, label=None):
    """One Lean name with its status, read from Lean's output; the link goes to the statement graph."""
    L = lean()
    full = resolve(name)
    if full is None:
        cand = [] if name in L['T'] or name in L['S'] else L['suffix'].get(name, [])
        if len(cand) > 1:
            tipx = ('<b>' + html.escape(name) + '</b> names ' + str(len(cand)) + ' declarations of the Lean reading; '
                    'give more of the name:<br>' + '<br>'.join(html.escape(c) for c in cand))
            return (f'<span class="mono">{html.escape(name)}</span> '
                    f'<span class="badge v-inc b-amb" data-tip="{html.escape(tipx, quote=True)}">'
                    f'ambiguous: {len(cand)} names</span>')
        return (f'<span class="mono">{html.escape(name)}</span> '
                f'<span class="badge v-inc">not in the Lean reading of {L["read_on"]}</span>')
    kind, lab, cls = status_of(full)
    b = f'<span class="badge {cls}">{html.escape(lab)}</span>'
    if kind == 'theorem':
        t = L['T'][full]
        if t['concl_head'] == TERMINAL:
            b += '<span class="badge b-door">door</span>'
        elif full in L['on_route']:
            b += '<span class="badge b-route">on a route</span>'
        href = 'index.html#/' + ('door/' if t['concl_head'] == TERMINAL else 'node/') + full
    else:
        b = '<span class="badge b-stmt">statement</span>' + b
        href = 'index.html#/stmt/' + full
    return f'<a class="mono" href="{html.escape(href)}">{html.escape(label or short(full))}</a> {b}'


def lean_card(names, title=None, say=None):
    """Named Lean statements, each with its status and its hypotheses and conclusion as Lean prints them (a statement:
    its value). `say` maps a name to one line of plain words shown under it (from its docstring; the caller's)."""
    L, out = lean(), []
    for n in names:
        full = resolve(n)
        line = f'<div class="ctx">{stmt(n)}'
        if say and n in say:
            line += f'<div class="say">{inline(say[n])}</div>'
        if full in L['T']:
            t = L['T'][full]
            hyps = ''.join(h + '\n' for h in t['hyps'])
            line += f'<pre class="cc">{html.escape(hyps + "⊢ " + t["concl"])}</pre>'
        elif full in L['S']:
            line += f'<pre class="cc">{html.escape(L["S"][full]["value"])}</pre>'
        out.append(line + '</div>')
    head = f'<h4>{html.escape(title)}</h4>' if title else ''
    return f'<div class="card lean">{head}' + ''.join(out) + '</div>'


def doc_of(name):
    """The docstring of a statement of the reading ('' for a theorem: graph.jsonl does not carry theorem docstrings)."""
    full = resolve(name)
    return lean()['S'].get(full, {}).get('doc', '') if full else ''


def module_title(module):
    """The first heading of the module docstring of YMGap/<module>.lean, read from the source text."""
    try:
        with open(P('YMGap', module + '.lean'), encoding='utf-8') as f:
            m = re.search(r'/-!\s*\n?#\s+(.+)', f.read())
        return m.group(1).strip() if m else ''
    except OSError:
        return ''


def module_doc(module):
    """The module docstring of YMGap/<module>.lean cut at its `## ` headings, as written:
    [{h, plain, text, html}]; what stands before the first heading has plain ''. [] when there is no docstring."""
    try:
        with open(P('YMGap', module + '.lean'), encoding='utf-8') as f:
            m = re.search(r'/-!\s*\n(.*?)\n-/', f.read(), re.S)
    except OSError:
        return []
    if not m:
        return []
    head, *secs = re.split(r'^## ', m.group(1), flags=re.M)
    head = re.sub(r'^# .*\n', '', head, count=1)
    out = [{'h': '', 'plain': '', 'text': head, 'html': block(head)}] if head.strip() else []
    for s in secs:
        h, _, body = s.partition('\n')
        out.append({'h': inline(h.strip()), 'plain': h.strip(), 'text': body, 'html': block(body)})
    return out


# ------------------------------------------------------------------------------------- markdown, shown as written
def inline(s):
    """Inline markdown to HTML: code spans, **bold**, *italic*; everything else escaped."""
    out, pos, on = [], 0, [False]

    def text(t):
        parts = t.split('**')
        for k, part in enumerate(parts):
            if k:
                on[0] = not on[0]
                out.append('<b>' if on[0] else '</b>')
            out.append(re.sub(r'(?<![\w*])\*([^*\s][^*]*?)\*(?![\w*])', r'<i>\1</i>', html.escape(part, quote=False)))

    for m in re.finditer(r'`([^`]+)`', s):
        text(s[pos:m.start()])
        out.append('<code>' + html.escape(m.group(1), quote=False) + '</code>')
        pos = m.end()
    text(s[pos:])
    if on[0]:
        out.append('</b>')
    return ''.join(out)


def cells(line):
    """The cells of one markdown table row; a `|` inside a code span does not split."""
    out, cur, code = [], [], False
    for ch in line.strip():
        if ch == '`':
            code = not code
        if ch == '|' and not code:
            out.append(''.join(cur).strip())
            cur = []
        else:
            cur.append(ch)
    out.append(''.join(cur).strip())
    return out[1:-1]


def block(text):
    """A stretch of markdown to HTML, as written: paragraphs, list items, tables, `###` headings, quotes."""
    out, para, lines, i = [], [], text.strip('\n').split('\n'), 0

    def flush():
        if para:
            cls, mark, body = para[0]
            out.append(f'<p class="{cls}">{mark}{inline(" ".join(body))}</p>')
            para.clear()

    while i < len(lines):
        raw, s = lines[i], lines[i].strip()
        if s.startswith('|'):
            flush()
            rows = []
            while i < len(lines) and lines[i].strip().startswith('|'):
                rows.append(cells(lines[i]))
                i += 1
            body = [r for r in rows[1:] if not all(re.fullmatch(r':?-+:?', c) for c in r)]
            out.append('<div class="tbl"><table><thead><tr>' + ''.join(f'<th>{inline(c)}</th>' for c in rows[0])
                       + '</tr></thead><tbody>'
                       + ''.join('<tr>' + ''.join(f'<td>{inline(c)}</td>' for c in r) + '</tr>' for r in body)
                       + '</tbody></table></div>')
            continue
        m = re.match(r'^(\d+\.|\*|-)\s+(.*)$', s)
        h = re.match(r'^#{3,5}\s+(.*)$', s)
        if not s:
            flush()
        elif h:
            flush()
            out.append(f'<h4>{inline(h.group(1))}</h4>')
        elif s.startswith('```'):
            flush()
            j = i + 1
            while j < len(lines) and not lines[j].strip().startswith('```'):
                j += 1
            out.append('<pre class="cc">' + html.escape('\n'.join(lines[i + 1:j])) + '</pre>')
            i = j
        elif m:
            flush()
            deep = len(raw) - len(raw.lstrip()) >= 2
            mark = f'<span class="mk">{m.group(1) if m.group(1)[0].isdigit() else "•"}</span> '
            para.append(('li li2' if deep else 'li', mark, [m.group(2)]))
        elif para:
            para[0][2].append(s.lstrip('> '))
        else:
            para.append(('quote' if s.startswith('>') else '', '', [s.lstrip('> ')]))
        i += 1
    flush()
    return ''.join(out)


def sections(*path, level=2):
    """A markdown file of ym_gap cut at its headings of `level`: [{h: heading as HTML, plain, text, html}]."""
    with open(P(*path), encoding='utf-8') as f:
        _head, *secs = re.split(r'^' + '#' * level + ' ', f.read(), flags=re.M)
    out = []
    for s in secs:
        head, _, body = s.partition('\n')
        out.append({'h': inline(head.strip()), 'plain': head.strip(), 'text': body, 'html': block(body)})
    return out


def section_of(path, starts, level=2):
    """The one section of the file `path` (a tuple) whose heading starts with `starts`; None when there is none."""
    for s in sections(*path, level=level):
        if s['plain'].startswith(starts):
            return s
    return None


def table_of(text, first_header):
    """The rows (lists of raw cells, header first) of the first markdown table in `text` whose first header cell is
    `first_header`. For reading a table of PLAN.md or a RESULTS.md into data."""
    lines, i = text.split('\n'), 0
    while i < len(lines):
        if lines[i].strip().startswith('|') and cells(lines[i])[:1] == [first_header]:
            rows = []
            while i < len(lines) and lines[i].strip().startswith('|'):
                rows.append(cells(lines[i]))
                i += 1
            return [r for r in rows if not all(re.fullmatch(r':?-+:?', c) for c in r)]
        i += 1
    return []


def written(secs, keep=None):
    """Sections as written, each in a fold; `keep` names the ones open at first."""
    out = []
    for s in secs:
        op = ' open' if keep and any(s['plain'].startswith(k) for k in keep) else ''
        out.append(f'<details class="wr"{op}><summary>{s["h"]}</summary>{s["html"]}</details>')
    return '<div class="written">' + ''.join(out) + '</div>'


# ------------------------------------------------------------------------------------------------------ the page
def footer(extra=''):
    """The standard footer: where every status comes from, and what the reading does not have."""
    L = lean()
    absent = ', '.join(m[len('YMGap.'):] for m in L['absent']) or 'none'
    sor = sorted(short(n) for n, t in L['T'].items() if t['sorry'])   # counted from the reading, never typed in
    sors = ', '.join(f'<code>{s}</code>' for s in sor)
    return (f'{extra} Every status on this page is read from <code>dag/graph.jsonl</code> and '
            f'<code>dag/statements.jsonl</code>, written by <code>scripts/graph.py</code> from the compiled project on '
            f'{L["read_on"]}: {len(L["T"])} theorems, {len(L["S"])} statements, {len(L["doors"])} doors, '
            f'{len(sor)} theorems proved by <code>sorry</code> ({sors}), all in files the default target does not '
            f'import. Modules of <code>YMGap/</code> on disk with no theorem in that reading: {absent}. The terminal '
            f'<code>{short(TERMINAL)}</code> is proved only from a <code>sorry</code>; nothing here says the gap is '
            f'proved. Regenerate: <code>python3 scripts/graph.py</code>, then this page\'s script.')


def page(self_href, title, anchors, body, foot, blob, script):
    """The whole page: header (the page's own anchors, then every other page on disk), body, footer, data and script."""
    here = self_href.split('#')[0]
    nav = ''.join(f'<a href="{h}">{html.escape(t)}</a>' for h, t in PAGES
                  if h.split('#')[0] != here and os.path.exists(P('dag', 'viewer', h.split('#')[0])))
    own = ''.join(f'<a href="#{a}">{html.escape(t)}</a>' for a, t in anchors)
    js = json.dumps(blob, ensure_ascii=False, separators=(',', ':')).replace('</', '<\\/')
    return (f'<!doctype html>\n<html lang="en">\n<head>\n<meta charset="utf-8">\n'
            f'<meta name="viewport" content="width=device-width, initial-scale=1">\n'
            f'<title>{html.escape(title)}</title>\n<style>{CSS}</style>\n</head>\n<body>\n<header>\n'
            f'  <h1>{html.escape(title)}</h1>\n  <nav class="sec">{own}</nav>\n'
            f'  <details><summary>Pages ▾</summary><nav>{nav}</nav></details>\n</header>\n<main>\n{body}\n'
            f'<footer>{foot}</footer>\n</main>\n<div id="tip"></div>\n'
            f'<script>\n\'use strict\';\nconst D = {js};\n{JS}\n{script}\n</script>\n</body>\n</html>\n')


def write(name, text):
    """Write dag/viewer/<name> and say so."""
    os.makedirs(P('dag', 'viewer'), exist_ok=True)
    out = P('dag', 'viewer', name)
    with open(out, 'w', encoding='utf-8') as f:
        f.write(text)
    print(f'wrote dag/viewer/{name} ({os.path.getsize(out) // 1024} KB)')


CSS = r'''
:root{
  --bg:#f7f7f5; --panel:#ffffff; --ink:#1d1f23; --muted:#62666e; --line:#d9dad6; --soft:#eeeeea; --grid:#e6e6e2;
  --accent:#2a5bd7; --open:#c2410c; --open-bg:#fff1e8; --sealed:#2f7d4f; --sealed-bg:#ecf6ef;
  --door:#2a5bd7; --door-bg:#eaf0ff; --equiv:#7c3aed; --equiv-bg:#f3edff; --live:#b7791f; --live-bg:#fff7e3;
  --band:rgba(194,65,12,.07); --c1:#2a5bd7; --c2:#c2410c; --c3:#2f7d4f; --c4:#7c3aed; --c5:#b7791f; --c6:#0f766e;
  --mono:ui-monospace,SFMono-Regular,Menlo,Consolas,"DejaVu Sans Mono",monospace;
  --sans:-apple-system,BlinkMacSystemFont,"Segoe UI",Inter,Roboto,Helvetica,Arial,sans-serif;
}
@media (prefers-color-scheme: dark){
  :root:not([data-theme="light"]){
    --bg:#15171a; --panel:#1d2024; --ink:#e6e7e9; --muted:#9aa0a8; --line:#33373d; --soft:#25282d; --grid:#2a2d32;
    --accent:#7aa2ff; --open:#ff9b6a; --open-bg:#3a2419; --sealed:#6fcf97; --sealed-bg:#1b2d22;
    --door:#7aa2ff; --door-bg:#1c2540; --equiv:#b794f6; --equiv-bg:#2a2140; --live:#f2c35b; --live-bg:#33290f;
    --band:rgba(255,155,106,.09); --c1:#7aa2ff; --c2:#ff9b6a; --c3:#6fcf97; --c4:#b794f6; --c5:#f2c35b; --c6:#5eead4;
  }
}
:root[data-theme="dark"]{
  --bg:#15171a; --panel:#1d2024; --ink:#e6e7e9; --muted:#9aa0a8; --line:#33373d; --soft:#25282d; --grid:#2a2d32;
  --accent:#7aa2ff; --open:#ff9b6a; --open-bg:#3a2419; --sealed:#6fcf97; --sealed-bg:#1b2d22;
  --door:#7aa2ff; --door-bg:#1c2540; --equiv:#b794f6; --equiv-bg:#2a2140; --live:#f2c35b; --live-bg:#33290f;
  --band:rgba(255,155,106,.09); --c1:#7aa2ff; --c2:#ff9b6a; --c3:#6fcf97; --c4:#b794f6; --c5:#f2c35b; --c6:#5eead4;
}
*{box-sizing:border-box}
html,body{margin:0;background:var(--bg);color:var(--ink);font:15px/1.55 var(--sans)}
a{color:var(--accent);text-decoration:none} a:hover{text-decoration:underline}
header{position:sticky;top:0;z-index:5;background:var(--panel);border-bottom:1px solid var(--line);padding:5px 12px;
  display:flex;flex-wrap:nowrap;gap:10px;align-items:center}
header h1{font-size:14px;margin:0;font-weight:650;white-space:nowrap}
header nav{display:flex;gap:2px}
header nav.sec{flex:1;min-width:0;overflow-x:auto;white-space:nowrap;scrollbar-width:thin;
  -webkit-mask-image:linear-gradient(90deg,#000 94%,transparent);mask-image:linear-gradient(90deg,#000 94%,transparent)}
header nav a{padding:3px 8px;border-radius:6px;color:var(--ink);font-size:13px;white-space:nowrap}
header nav a:hover{background:var(--soft);text-decoration:none}
header details{position:relative;flex:none}
header summary{list-style:none;cursor:pointer;font-size:13px;padding:3px 10px;border:1px solid var(--line);border-radius:6px;white-space:nowrap}
header summary::-webkit-details-marker{display:none}
header details nav{position:absolute;right:0;top:calc(100% + 6px);flex-direction:column;background:var(--panel);border:1px solid var(--line);
  border-radius:10px;padding:6px;box-shadow:0 6px 24px rgba(0,0,0,.16);min-width:200px}
@media (max-width:600px){header h1{display:none}}
html{scroll-padding-top:calc(var(--hdr,38px) + 10px)}

main{max-width:1180px;margin:0 auto;padding:22px 16px 80px}
section{margin:0 0 52px}
h2{font-size:21px;margin:0 0 4px;font-weight:650;letter-spacing:-.01em}
h3{font-size:16px;margin:22px 0 6px;font-weight:650}
h4{font-size:14px;margin:14px 0 4px;font-weight:650}
p{margin:0 0 10px;max-width:920px}
.lede{color:var(--muted);margin:0 0 12px;max-width:920px}
.eq{font-family:var(--mono);font-size:13.5px;background:var(--panel);border:1px solid var(--line);border-radius:10px;
  padding:8px 14px;margin:0 0 12px;max-width:920px;overflow-x:auto;white-space:pre-wrap}
.open-note{border-left:3px solid var(--open);padding:2px 0 2px 12px;margin:0 0 12px;max-width:920px}
.pic-note{font-size:12.5px;color:var(--muted);margin:6px 0 0}
.mono,code,pre{font-family:var(--mono);font-size:12.5px}
code{overflow-wrap:anywhere}
.badge{display:inline-block;font-size:11.5px;font-weight:600;padding:1px 7px;border-radius:999px;margin:0 4px 0 0;
  border:1px solid transparent;vertical-align:1px;white-space:nowrap;font-family:var(--sans)}
.b-open{color:var(--open);background:var(--open-bg);border-color:var(--open)} .b-sealed{color:var(--sealed);background:var(--sealed-bg)}
.b-live{color:var(--live);background:var(--live-bg);border-color:var(--live)}
.b-door{color:var(--door);border-color:var(--door)} .b-route{color:var(--door);background:var(--door-bg)}
.b-hyp{color:var(--equiv);background:var(--equiv-bg)} .b-stmt{color:var(--muted);border-color:var(--line)}
.v-pos{color:var(--sealed);background:var(--sealed-bg)} .v-neg{color:var(--open);background:var(--open-bg)}
.v-mixed{color:var(--live);background:var(--live-bg)} .v-inc{color:var(--muted);border-color:var(--line)}
.b-amb{border-style:dashed;cursor:help}
.chart{background:var(--panel);border:1px solid var(--line);border-radius:12px;padding:12px 14px 10px;min-width:0;margin:0 0 14px}
.chart h4{margin:0;font-size:14px;font-weight:650}
.chart .cap{color:var(--muted);font-size:12.5px;margin:2px 0 6px}
.chart svg{display:block;width:100%;height:auto;overflow:visible}
.grid2{display:grid;grid-template-columns:1fr 1fr;gap:14px;margin:0 0 14px}
.grid2 .chart{margin:0}
@media (max-width:820px){.grid2{grid-template-columns:1fr}}
.stats{display:flex;flex-wrap:wrap;gap:10px;margin:0 0 14px}
.stat{background:var(--panel);border:1px solid var(--line);border-radius:10px;padding:8px 14px;min-width:132px}
.stat b{display:block;font-size:19px;font-weight:650;font-variant-numeric:tabular-nums;font-family:var(--mono)}
.stat span{color:var(--muted);font-size:12.5px}
.note{font-size:12.5px;color:var(--muted);margin:8px 0 0}
.legend{display:flex;flex-wrap:wrap;gap:4px 16px;color:var(--muted);font-size:12.5px;margin:6px 0 0;align-items:center}
.legend i{display:inline-block;width:10px;height:10px;border-radius:50%;margin-right:5px;vertical-align:-1px;background:currentColor}
.legend i.ln{width:18px;height:0;border-radius:0;border-top:2px solid currentColor;vertical-align:3px;background:none}
.ax text{fill:var(--muted);font-size:11px;font-family:var(--sans)}
.ax .lab{font-size:11.5px}
.ax line{stroke:var(--grid);stroke-width:1}
.ax .frame{stroke:var(--line)}
.hl{stroke-width:1.3;stroke-dasharray:5 4}
.hl-t{font-size:11px;font-family:var(--sans)}
.bandr{fill:var(--band)}
.ctx{margin:3px 0;font-size:13px;overflow-wrap:anywhere}
.say{color:var(--ink);font-size:13.5px;margin:1px 0 2px}
.card{background:var(--panel);border:1px solid var(--line);border-radius:12px;padding:10px 14px;margin:0 0 14px}
.card.lean h4{margin:0 0 6px;font-size:12px;color:var(--muted);letter-spacing:.03em;text-transform:uppercase}
.cc{margin:1px 0 7px;white-space:pre-wrap;font-size:11.5px;line-height:1.4;color:var(--muted);overflow-wrap:anywhere}
.controls{display:flex;flex-wrap:wrap;gap:10px 26px;align-items:center;margin:0 0 12px}
.ctl{display:flex;flex-direction:column;gap:2px;min-width:220px;flex:1}
.ctl label{font-size:13px;color:var(--muted)} .ctl label b{color:var(--ink);font-family:var(--mono);font-size:13px}
.ctl input[type=range]{width:100%;accent-color:var(--ink)}
.btn{font:inherit;font-size:13px;padding:5px 12px;border:1px solid var(--line);background:var(--panel);color:var(--ink);border-radius:8px;cursor:pointer}
.btn.on{background:var(--ink);color:var(--bg)}
.pic text{font-family:var(--sans);font-size:11.5px;fill:var(--muted)} .pic .ink{fill:var(--ink)}
.pic .axis{stroke:var(--line);stroke-width:1} .pic .gridl{stroke:var(--grid);stroke-width:1}
.written{margin:14px 0 0}
details.wr{background:var(--panel);border:1px solid var(--line);border-radius:10px;padding:8px 14px;margin:0 0 8px}
details.wr summary{cursor:pointer;font-weight:650;font-size:14px}
details.wr p{margin:8px 0;font-size:14px;max-width:none}
p.li{padding-left:26px;text-indent:-26px}
p.li2{margin-left:26px}
p.quote{border-left:3px solid var(--line);padding-left:12px;color:var(--muted)}
.mk{display:inline-block;min-width:22px;text-indent:0;color:var(--muted);font-family:var(--mono);font-size:12.5px}
.tbl{overflow-x:auto;border:1px solid var(--line);border-radius:10px;margin:8px 0 14px;background:var(--panel)}
table{border-collapse:collapse;width:100%;font-size:13.5px}
th,td{text-align:left;vertical-align:top;padding:6px 12px;border-bottom:1px solid var(--line)}
th{font-size:12px;font-weight:650;color:var(--muted)}
tr:last-child td{border-bottom:0}
td.n{font-family:var(--mono);font-variant-numeric:tabular-nums;white-space:nowrap}
#tip{position:fixed;z-index:20;pointer-events:none;background:var(--panel);color:var(--ink);border:1px solid var(--line);
  border-radius:8px;padding:8px 10px;font-size:13px;max-width:360px;box-shadow:0 4px 18px rgba(0,0,0,.14);display:none}
footer{color:var(--muted);font-size:12.5px;border-top:1px solid var(--line);padding-top:12px}
'''

JS = r'''
const $ = id => document.getElementById(id);
const esc = s => String(s).replace(/[&<>"]/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
const fmt = (v, n = 4) => v === 0 ? '0' : !isFinite(v) ? String(v) : (Math.abs(v) >= 1e5 || Math.abs(v) < 1e-3) ? v.toExponential(2) : String(+v.toPrecision(n));
function ticks(min, max, n = 5){ const span = max - min, s0 = Math.pow(10, Math.floor(Math.log10(span / n))), e = span / n / s0;
  const st = s0 * (e >= 7.5 ? 10 : e >= 3.5 ? 5 : e >= 1.5 ? 2 : 1), t = [];
  for (let v = Math.ceil(min / st - 1e-9) * st; v <= max + st * 1e-9; v += st) t.push(+v.toFixed(12)); return t; }
function logTicks(min, max){ const t = []; for (let k = Math.floor(Math.log10(min)); k <= Math.ceil(Math.log10(max)); k++){ const v = Math.pow(10, k); if (v >= min * 0.999 && v <= max * 1.001) t.push(v); } return t; }
// points and lines on two axes. o = {w, h, x: {min, max, log, label, ticks, fmt}, y: {...}, series: [{pts: [[x, y, tip]], color, line, r, dash, open, w}],
//   hlines: [{y, label, color}], vlines: [{x, label, color}], bands: [{y0, y1, label}], xbands: [{x0, x1, label}], marks: [{x, y, label, color}]}
function plot(el, o){
  const W = o.w || 560, H = o.h || 310, m = {l: 58, r: 16, t: 14, b: 42};
  const sc = (a, lo, hi) => { const f = a.log ? Math.log10 : (v => v), a0 = f(a.min), a1 = f(a.max); return v => lo + (f(v) - a0) / (a1 - a0) * (hi - lo); };
  const fx = sc(o.x, m.l, W - m.r), fy = sc(o.y, H - m.b, m.t);
  const xt = o.x.ticks || (o.x.log ? logTicks(o.x.min, o.x.max) : ticks(o.x.min, o.x.max)), yt = o.y.ticks || (o.y.log ? logTicks(o.y.min, o.y.max) : ticks(o.y.min, o.y.max));
  const fxl = o.x.fmt || (v => fmt(v)), fyl = o.y.fmt || (v => fmt(v));
  let s = '<g class="ax">';
  (o.bands || []).forEach(b => { const y0 = fy(Math.min(b.y1, o.y.max)), y1 = fy(Math.max(b.y0, o.y.min));
    s += `<rect class="bandr" x="${m.l}" y="${y0}" width="${W - m.l - m.r}" height="${y1 - y0}"/><text x="${W - m.r - 6}" y="${y0 + 13}" text-anchor="end">${esc(b.label || '')}</text>`; });
  (o.xbands || []).forEach(b => { const x0 = fx(Math.max(b.x0, o.x.min)), x1 = fx(Math.min(b.x1, o.x.max));
    s += `<rect class="bandr" x="${x0}" y="${m.t}" width="${x1 - x0}" height="${H - m.t - m.b}"/><text x="${(x0 + x1) / 2}" y="${m.t + 13}" text-anchor="middle">${esc(b.label || '')}</text>`; });
  xt.forEach(v => { const x = fx(v); s += `<line x1="${x}" y1="${m.t}" x2="${x}" y2="${H - m.b}"/><text x="${x}" y="${H - m.b + 15}" text-anchor="middle">${esc(fxl(v))}</text>`; });
  yt.forEach(v => { const y = fy(v); s += `<line x1="${m.l}" y1="${y}" x2="${W - m.r}" y2="${y}"/><text x="${m.l - 7}" y="${y + 4}" text-anchor="end">${esc(fyl(v))}</text>`; });
  s += `<rect class="frame" x="${m.l}" y="${m.t}" width="${W - m.l - m.r}" height="${H - m.t - m.b}" fill="none"/>`;
  s += `<text class="lab" x="${(m.l + W - m.r) / 2}" y="${H - 6}" text-anchor="middle">${esc(o.x.label)}</text>`;
  s += `<text class="lab" transform="translate(13,${(m.t + H - m.b) / 2}) rotate(-90)" text-anchor="middle">${esc(o.y.label)}</text></g>`;
  (o.hlines || []).forEach(h => { if (h.y < o.y.min || h.y > o.y.max) return; const y = fy(h.y); s += `<line class="hl" x1="${m.l}" y1="${y}" x2="${W - m.r}" y2="${y}" stroke="${h.color || 'var(--open)'}"/><text class="hl-t" x="${m.l + 6}" y="${y - 5}" fill="${h.color || 'var(--open)'}">${esc(h.label || '')}</text>`; });
  (o.vlines || []).forEach(h => { if (h.x < o.x.min || h.x > o.x.max) return; const x = fx(h.x); s += `<line class="hl" x1="${x}" y1="${m.t}" x2="${x}" y2="${H - m.b}" stroke="${h.color || 'var(--open)'}"/><text class="hl-t" x="${x + 5}" y="${m.t + 12}" fill="${h.color || 'var(--open)'}">${esc(h.label || '')}</text>`; });
  (o.series || []).forEach(q => { const c = q.color || 'var(--accent)', inb = p => p[0] >= o.x.min && p[0] <= o.x.max && p[1] >= o.y.min && p[1] <= o.y.max && isFinite(p[1]);
    if (q.line && q.pts.length > 1){ let d = '', pen = false; q.pts.forEach(p => { if (inb(p)){ d += (pen ? 'L' : 'M') + fx(p[0]).toFixed(1) + ',' + fy(p[1]).toFixed(1); pen = true; } else pen = false; });
      s += `<path d="${d}" fill="none" stroke="${c}" stroke-width="${q.w || 1.8}"${q.dash ? ' stroke-dasharray="5 4"' : ''}/>`; }
    if (q.r !== 0 && !(q.line && q.r === undefined)) q.pts.filter(inb).forEach(p => { s += `<circle cx="${fx(p[0]).toFixed(1)}" cy="${fy(p[1]).toFixed(1)}" r="${q.r || 3.2}" fill="${q.open ? 'var(--panel)' : c}" stroke="${c}" stroke-width="1.2"${p[2] ? ` data-tip="${esc(p[2])}"` : ''}/>`; }); });
  (o.marks || []).forEach(k => { if (k.x < o.x.min || k.x > o.x.max || k.y < o.y.min || k.y > o.y.max) return; const c = k.color || 'var(--ink)';
    s += `<circle cx="${fx(k.x).toFixed(1)}" cy="${fy(k.y).toFixed(1)}" r="4.5" fill="${c}" stroke="var(--panel)" stroke-width="1.5"/><text class="hl-t" x="${(fx(k.x) + 8).toFixed(1)}" y="${(fy(k.y) - 7).toFixed(1)}" fill="${c}">${esc(k.label || '')}</text>`; });
  el.innerHTML = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="${esc(o.aria || '')}">${s}</svg>`;
}
// bars. o = {w, h, y: {max, label, log, min}, cats: [{label, bars: [{v, color, tip, text}]}]}
function bars(el, o){
  const W = o.w || 560, H = o.h || 300, m = {l: 58, r: 14, t: 16, b: o.b || 46}, lo = o.y.log ? Math.log10(o.y.min) : 0, hi = o.y.log ? Math.log10(o.y.max) : o.y.max;
  const fy = v => H - m.b - ((o.y.log ? Math.log10(Math.max(v, o.y.min)) : v) - lo) / (hi - lo) * (H - m.t - m.b);
  const yt = o.y.ticks || (o.y.log ? logTicks(o.y.min, o.y.max) : ticks(0, o.y.max)), cw = (W - m.l - m.r) / o.cats.length;
  let s = '<g class="ax">';
  yt.forEach(v => { const y = fy(v); s += `<line x1="${m.l}" y1="${y}" x2="${W - m.r}" y2="${y}"/><text x="${m.l - 7}" y="${y + 4}" text-anchor="end">${esc(fmt(v))}</text>`; });
  s += `<text class="lab" transform="translate(13,${(m.t + H - m.b) / 2}) rotate(-90)" text-anchor="middle">${esc(o.y.label)}</text>`;
  o.cats.forEach((c, i) => { const x0 = m.l + i * cw, n = c.bars.length, bw = Math.min(46, cw * 0.78 / n), g = (cw - bw * n) / 2;
    String(c.label).split('\n').forEach((t, k) => { s += `<text x="${x0 + cw / 2}" y="${H - m.b + 15 + 13 * k}" text-anchor="middle">${esc(t)}</text>`; });
    c.bars.forEach((b, j) => { if (b.v === null || b.v === undefined){ s += `<text x="${x0 + g + bw * (j + .5)}" y="${H - m.b - 6}" text-anchor="middle">${esc(b.text || 'none')}</text>`; return; }
      const y = fy(b.v); s += `<rect x="${x0 + g + bw * j}" y="${y}" width="${bw - 2}" height="${Math.max(1, H - m.b - y)}" rx="2" fill="${b.color || 'var(--accent)'}"${b.tip ? ` data-tip="${esc(b.tip)}"` : ''}/>`;
      if (b.text !== '') s += `<text x="${x0 + g + bw * (j + .5) - 1}" y="${y - 5}" text-anchor="middle">${esc(b.text || (Number.isInteger(b.v) ? String(b.v) : fmt(b.v, 3)))}</text>`; }); });
  el.innerHTML = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="${esc(o.aria || '')}">${s}</g></svg>`;
}
// a free drawing: frame(W, H, x0, x1, y0, y1) gives {X, Y, s} maps from data to pixels with equal or free scales
function frame(W, H, x0, x1, y0, y1, pad = 14){ const X = v => pad + (v - x0) / (x1 - x0) * (W - 2 * pad), Y = v => H - pad - (v - y0) / (y1 - y0) * (H - 2 * pad); return {X, Y, W, H}; }
const pathOf = (pts, F) => pts.map((p, i) => (i ? 'L' : 'M') + F.X(p[0]).toFixed(1) + ',' + F.Y(p[1]).toFixed(1)).join('');
// a slider bound to a readout: slider(id, v => {...}) calls back with the number now and on every input
function slider(id, cb){ const el = $(id), run = () => cb(+el.value); el.addEventListener('input', run); run(); }
const tip = $('tip');
document.addEventListener('pointermove', ev => { const el = ev.target.closest && ev.target.closest('[data-tip]');
  if (!el){ tip.style.display = 'none'; return; }
  tip.innerHTML = el.getAttribute('data-tip'); tip.style.display = 'block'; const pad = 14, r = tip.getBoundingClientRect();
  let L = ev.clientX + pad, T = ev.clientY + pad; if (L + r.width > innerWidth - 8) L = ev.clientX - r.width - pad; if (T + r.height > innerHeight - 8) T = ev.clientY - r.height - pad;
  tip.style.left = Math.max(8, L) + 'px'; tip.style.top = Math.max(8, T) + 'px'; });
// a link to a place on this page scrolls by script, so it also works where the page is shown as a snapshot (a data: URL has no fragment navigation)
document.addEventListener('click', ev => { const a = ev.target.closest && ev.target.closest('a[href^="#"]'); if (!a) return;
  let id = a.getAttribute('href').slice(1); try { id = decodeURIComponent(id); } catch (e) {} const el = id && document.getElementById(id); if (!el) return;
  ev.preventDefault(); el.scrollIntoView({block: 'start'}); if (location.protocol !== 'data:'){ try { history.pushState(null, '', '#' + encodeURIComponent(id)); } catch (e) {} } });
addEventListener('popstate', () => { let id = location.hash.slice(1); try { id = decodeURIComponent(id); } catch (e) {} const el = id && document.getElementById(id); if (el) el.scrollIntoView({block: 'start'}); else if (!id) scrollTo(0, 0); });
// the header: its height for anchors and sticky parts (--hdr); the Pages menu closes on a click elsewhere or on a link
{ const hd = document.querySelector('header'), setHdr = () => document.documentElement.style.setProperty('--hdr', hd.offsetHeight + 'px'); setHdr(); addEventListener('resize', setHdr);
  const dt = hd.querySelector('details'); if (dt){ document.addEventListener('click', e => { if (dt.open && !dt.contains(e.target)) dt.open = false; }); dt.querySelectorAll('nav a').forEach(a => a.addEventListener('click', () => { dt.open = false; })); } }
'''
