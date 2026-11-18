#!/usr/bin/env python3
"""scripts/holonomyview.py — write dag/viewer/holonomy.html: the holonomy and the lattice classes, as the Lean states them.

Two readings of the gap are drawn (PLAN.md, rows Γ11 and Γ12). Γ12, the gap as confinement of the holonomy: Gauss's
law on their slice kernel (`SliceGaussLaw`), the letters and the confined trace (`HolonomyTrace`, `EvenOddTrace`),
centre symmetry and Wilson loops (`CenterSymmetry`, `TwistedTrace`, `WilsonSelection`, `RectangleSpans`), a word
carried by its holonomy across the half-step and the spatial coupling (`WordHolonomy`, `WordHalfStep`,
`SpatialFirstOrder`, `SpatialCluster`, `SpatialClosedSet`, `CoarseLoopPairs`). Γ11, the prime as a blocking scale:
the half-step and the walk on lattice classes (`HalfBlock`, `HalfStep`, `LatticeClasses`, `ClassField`, `ClassSplit`,
`ClassHolonomy`, `PolyakovClasses`, `TwoPlaces`, `Level23`, `Level167Curves`) and the one contraction on two clocks
(`ClassClock`).

What is read, not typed: every status (through viewlib); the rows and the table of PLAN.md and the passages of the
module docstrings, shown as written; the Brandt tables and masses at levels 11, 23 and 167, parsed from the Lean
source; the staircase loop of the coarse plaquette of `1 + i + j` and its seven plaquettes, computed here from the
definitions of `HalfBlock`, `HalfBlockKernel`, `HalfStep`, `WordHalfStep`, `SpatialClosedSet` and `CoarseLoopPairs`
ported line by line (`quat_loop`), and checked against what the Lean decides (twelve steps, seven pairs, closed, the
doubled links of `plaquette_α₃_12` and `plaquette_α₃_23`); the Sage receipt of `scratch_level23/` and the counts of
`scratch_closed_set/receipt.txt`. Every chart is computed in the browser (float64) from the formula of a named
statement: a picture of the definition, not a receipt and not a status.

Helpers that are this page's own (not in viewlib): `plan_row`, `plan_rows_keyed`, `table_with`, `table_html`,
`paragraph_of`, `src_statement`, `src_card` (a statement of a module that is not in the Lean reading, shown with its
source text and the badge "not in the Lean reading"), `lean_matrix`, `quat_loop`, `not_here_all`.
Run from the ym_gap folder with /usr/bin/python3 (standard library only)."""
import json
import os
import re

import viewlib as V

# --------------------------------------------------------------------------------------------- the record, as written


def plan_row(section, first_header, key):
    """One row of a table of PLAN.md, as written: the first row whose first cell is `key` (or starts with it)."""
    s = V.section_of(('PLAN.md',), section)
    if s is None:
        return None, None
    rows = V.table_of(s['text'], first_header)
    for r in rows[1:]:
        if r and (r[0] == key or r[0].startswith(key)):
            return rows[0], r
    return (rows[0] if rows else None), None


def tables_in(text):
    """Every markdown table of `text`: lists of raw cell rows, header first, separator rows dropped."""
    out, cur = [], []
    for line in text.split('\n') + ['']:
        if line.strip().startswith('|'):
            cur.append(V.cells(line))
        elif cur:
            out.append([r for r in cur if not all(re.fullmatch(r':?-+:?', c) for c in r)])
            cur = []
    return out


def plan_rows_keyed(text, keys):
    """The rows of any table of `text` whose first cell is exactly one of `keys`, with their headers, in key order."""
    found = {}
    for t in tables_in(text):
        for r in t[1:]:
            if r and r[0] in keys and r[0] not in found:
                found[r[0]] = (t[0], r)
    return [(k,) + found[k] for k in keys if k in found]


def table_with(text, header_cell):
    """The first table of `text` with `header_cell` among its header cells."""
    for t in tables_in(text):
        if header_cell in t[0]:
            return t
    return []


def table_html(rows, keep=None):
    """A table as written (rows of raw cells, header first); `keep` filters the body rows by their first cell."""
    if not rows:
        return '<p class="note">The table was not found in PLAN.md.</p>'
    body = [r for r in rows[1:] if keep is None or (r and r[0] in keep)]
    return ('<div class="tbl"><table><thead><tr>' + ''.join(f'<th>{V.inline(c)}</th>' for c in rows[0])
            + '</tr></thead><tbody>'
            + ''.join('<tr>' + ''.join(f'<td>{V.inline(c)}</td>' for c in r) + '</tr>' for r in body)
            + '</tbody></table></div>')


def row_html(head, row):
    if not row:
        return '<p class="note">The row was not found in PLAN.md.</p>'
    return ('<div class="tbl"><table><tbody>'
            + ''.join(f'<tr><th style="width:170px">{V.inline(h) or "&nbsp;"}</th><td>{V.inline(c)}</td></tr>'
                      for h, c in zip(head, row))
            + '</tbody></table></div>')


def keyed_html(items):
    """Rows found by `plan_rows_keyed`, each as a two-column table of header and cell."""
    return ''.join(row_html(h, r) for _k, h, r in items) or '<p class="note">The rows were not found in PLAN.md.</p>'


def paragraph_of(text, starts):
    """The paragraph of `text` that starts with `starts`, as written (to the next blank line)."""
    for para in re.split(r'\n\s*\n', text):
        if para.strip().startswith(starts):
            return V.block(para)
    return f'<p class="note">The paragraph "{starts}" was not found in PLAN.md.</p>'


def doc_part(module, starts):
    """One `## ` section of a module docstring, as written, in a fold."""
    for d in V.module_doc(module):
        if d['plain'].startswith(starts):
            return f'<details class="wr"><summary><code>YMGap/{module}.lean</code>: {d["h"]}</summary>{d["html"]}</details>'
    return f'<p class="note">No section "{starts}" in the docstring of YMGap/{module}.lean.</p>'


NOT_HERE = ('What is not here', 'What it is and is not', 'What it does not state', 'What does not carry',
            'What the bound does not reach', 'What this gives and what it does not', 'What is open')


def not_here_all(modules):
    out = []
    for m in modules:
        parts = [d for d in V.module_doc(m) if d['plain'].startswith(NOT_HERE)]
        for d in parts:
            out.append(f'<details class="wr"><summary><code>YMGap/{m}.lean</code>: {d["h"]}</summary>{d["html"]}</details>')
        if not parts:
            out.append(f'<p class="note"><code>YMGap/{m}.lean</code> has no section of this kind in its docstring.</p>')
    return ''.join(out)


# --------------------------------------------------------------------------- statements of modules not in the reading
def src_text(module):
    with open(V.P('YMGap', module + '.lean'), encoding='utf-8') as f:
        return f.read()


def src_statement(module, name):
    """The source text of `theorem/lemma/def name` in YMGap/<module>.lean: binders and conclusion up to `:=`
    (for a `def` of a `Prop`, its value up to the next blank line). None when it is not found."""
    t = src_text(module)
    m = re.search(r'^(?:theorem|lemma|def)\s+' + re.escape(name) + r'(?=[\s:({\[])(.*?)(?=:=)', t, re.S | re.M)
    if not m:
        return None
    head = m.group(1)
    if t[m.start():m.start() + 3] == 'def':
        rest = t[m.end() + 2:]
        val = re.split(r'\n\s*\n', rest, maxsplit=1)[0]
        return (head.strip() + ' :=' + val).strip()
    return head.strip()


def src_card(module, names, title, say=None):
    """Statements of a module with their source text. The name is looked up as `module.name`, else as `name` alone (the
    module's namespace need not be its file name: `Level167Curves` is `Level167`, the doors of `Level23` are at the root);
    when the module is not in the Lean reading the badge says so."""
    absent = ('YMGap.' + module) in V.lean()['absent']
    out = []
    for n in names:
        q = module + '.' + n
        line = f'<div class="ctx">{V.stmt(q if V.resolve(q) else n)}'
        if say and n in say:
            line += f'<div class="say">{V.inline(say[n])}</div>'
        s = src_statement(module, n)
        line += (f'<pre class="cc">{V.html.escape(s)}</pre>' if s else
                 f'<p class="note">Not found in the source of YMGap/{module}.lean.</p>')
        out.append(line + '</div>')
    note = ('the module is on disk and not in the Lean reading, so no status is shown' if absent else
            'the statuses are the Lean reading\'s')
    return (f'<div class="card lean"><h4>{V.html.escape(title)}</h4>'
            f'<p class="note" style="margin:0 0 6px">Source text of <code>YMGap/{module}.lean</code>; {note}.</p>'
            + ''.join(out) + '</div>')


# ---------------------------------------------------------------------------------------- tables parsed from the Lean
def lean_matrix(module, name, within=None):
    """A literal `![![…], …]` (or `![…]`) of naturals in YMGap/<module>.lean: the value of `def name`, or, with
    `within`, of the field `name :=` inside `def within`. Returned as nested lists of ints."""
    t = src_text(module)
    if within:
        m = re.search(r'^def\s+' + re.escape(within) + r'\b', t, re.M)
        if not m:
            return None
        t = t[m.end():]
        m = re.search(r'\b' + re.escape(name) + r'\s*:=\s*', t)
    else:
        m = re.search(r'^def\s+' + re.escape(name) + r'\b[^:]*:[^=]*:=\s*', t, re.M)
    if not m:
        return None
    i, depth, out = m.end(), 0, []
    while i < len(t):
        c = t[i]
        out.append(c)
        if c == '[':
            depth += 1
        elif c == ']':
            depth -= 1
            if depth == 0:
                break
        i += 1
    s = ''.join(out).replace('!', '')
    try:
        return json.loads(s)
    except ValueError:
        return None


def families():
    """The half-step families whose tables are in the Lean source: (key, label, module, q, table, masses)."""
    fam = []
    for key, label, mod, q, tab, mas, within in [
            ('11', 'level 11, norm 2', 'LatticeClasses', 2, 'count', 'mass', 'level11_two'),
            ('11b', 'level 11, norm 3', 'LatticeClasses', 3, 'count', 'mass', 'level11_three'),
            ('23', 'level 23, norm 2', 'Level23', 2, 'brandt23', 'mass23', None),
            ('167', 'level 167, norm 2', 'LatticeClasses', 2, 'brandt167', 'mass167', None),
            ('167b', 'level 167, norm 3', 'LatticeClasses', 3, 'brandt167_three', 'mass167', None)]:
        B = lean_matrix(mod, tab, within)
        m = lean_matrix(mod, mas, within)
        ok = (B is not None and m is not None and all(sum(r) == q + 1 for r in B)
              and all(m[i] * B[i][j] == m[j] * B[j][i] for i in range(len(B)) for j in range(len(B))))
        fam.append({'key': key, 'label': label, 'module': mod, 'q': q, 'B': B, 'm': m, 'ok': ok,
                    'src': (f'{within}.count, {within}.mass' if within else f'{tab}, {mas}')})
    return fam


# ------------------------------------------------------------------ the coarse loop of 1 + i + j, from the definitions
def quat_loop():
    """The staircase loop of the coarse plaquette of `1 + i + j` at the origin in each of the six planes, its pairs
    and its two smallest closed sets, computed from the Lean definitions ported line by line:
    `HalfBlock.mul`, `HalfBlock.e`, `HalfBlock.axisPath`, `HalfBlock.stair`, `HalfBlock.stepEnd`, `HalfStep.stepLink`,
    `WordHalfStep.pathWord`, `quatWord`, `plaquette`, `rev`, `fineWord`, `SpatialClosedSet.plane`, `faceLinks`,
    `coarseLoop`, `CoarseLoopPairs.steps`, `planeOf`, `sideEnd`, `pairFace`, `surface`. `SpatialClosedSet.seven` is
    parsed from the source. Each plane is checked against what the Lean decides; a failed check is reported and the
    plane is not drawn."""
    add = lambda a, b: tuple(x + y for x, y in zip(a, b))
    sub = lambda a, b: tuple(x - y for x, y in zip(a, b))

    def mul(a, x):                                           # HalfBlock.mul, the quaternion product
        return (a[0] * x[0] - a[1] * x[1] - a[2] * x[2] - a[3] * x[3],
                a[0] * x[1] + a[1] * x[0] + a[2] * x[3] - a[3] * x[2],
                a[0] * x[2] - a[1] * x[3] + a[2] * x[0] + a[3] * x[1],
                a[0] * x[3] + a[1] * x[2] - a[2] * x[1] + a[3] * x[0])
    E = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]       # HalfBlock.e
    PLANE = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]           # SpatialClosedSet.plane
    A3 = (1, 1, 1, 0)                                                  # HalfStep.α₃
    axisPath = lambda mu, k: [(mu, k >= 0)] * abs(k)
    stair = lambda v: axisPath(0, v[0]) + axisPath(1, v[1]) + axisPath(2, v[2]) + axisPath(3, v[3])
    stepEnd = lambda x, s: add(x, E[s[0]]) if s[1] else sub(x, E[s[0]])
    stepLink = lambda x, s: (x, s[0]) if s[1] else (sub(x, E[s[0]]), s[0])

    def pathWord(x, p):
        out = []
        for s in p:
            out.append((stepLink(x, s), s[1]))
            x = stepEnd(x, s)
        return out
    quatWord = lambda a, c: pathWord(mul(a, c[0]), stair(mul(a, E[c[1]])))
    plaquette = lambda y, mu, nu: [((y, mu), True), ((add(y, E[mu]), nu), True), ((add(y, E[nu]), mu), False),
                                   ((y, nu), False)]
    rev = lambda g: [(p[0], not p[1]) for p in g][::-1]

    def fineWord(paths, g):
        out = []
        for c in g:
            out += paths(c[0]) if c[1] else rev(paths(c[0]))
        return out
    O = (0, 0, 0, 0)
    steps = lambda k: fineWord(lambda c: quatWord(A3, c), plaquette(O, *PLANE[k]))

    def coarseLoop(k):
        w = steps(k)
        return w[1:][:10] if k == 3 else (w[:5] + w[7:] if k == 5 else w)

    def planeOf(a, b):
        return None if a == b else PLANE.index((min(a, b), max(a, b)))

    def pairFace(k, st, i, j):
        if i < 3 and 3 <= j < 6:
            c = planeOf(st[i][0][1], st[j][0][1])
            return None if c is None else (sub(add(st[i][0][0], st[j][0][0]), mul(A3, E[PLANE[k][0]])), c)
        return None

    def faceLinks(f):
        x, c = f
        m, n = PLANE[c]
        return [(x, m), (add(x, E[m]), n), (add(x, E[n]), m), (x, n)]

    def closedOn(loop, C):                                   # SpatialClosedSet.ClosedOn, for faceWord
        L = [l for l, _ in loop]
        if not all(any(l in faceLinks(f) for f in C) for l in L):
            return False
        return all(l in L or any(l in faceLinks(g) for g in C if g != f) for f in C for l in faceLinks(f))

    def wedge(u, v):
        return [u[a] * v[b] - u[b] * v[a] for a, b in PLANE]

    sev = []
    t = src_text('SpatialClosedSet')
    m = re.search(r'^def seven : Fin 6 → List Face\n(.*?)\n\n', t, re.S | re.M)
    if m:
        for k in range(6):
            mk = re.search(r'\|\s*' + str(k) + r'\s*=>\s*\[(.*?)\](?=\s*(\||$))', m.group(1), re.S)
            faces = re.findall(r'\(\((-?\d+),\s*(-?\d+),\s*(-?\d+),\s*(-?\d+)\),\s*(\d)\)', mk.group(1)) if mk else []
            sev.append([((int(a), int(b), int(c), int(d)), int(e)) for a, b, c, d, e in faces])
    counts = []
    try:
        with open(V.P('scratch_closed_set', 'receipt.txt'), encoding='utf-8') as f:
            counts = [int(x) for x in re.findall(r'smallest closed set: 7 plaquettes; (\d+) of that size', f.read())]
    except OSError:
        pass

    planes, problems = [], []
    for k in range(6):
        st = steps(k)
        loop = coarseLoop(k)
        pairs = [(i, j, pairFace(k, st, i, j)) for i in range(12) for j in range(12)]
        blocked = [(i, j, f) for i, j, f in pairs if f]
        surface = [f for _i, _j, f in blocked]
        parallel = sum(1 for i in range(3) for j in range(3, 6) if st[i][0][1] == st[j][0][1])
        a, b = mul(A3, E[PLANE[k][0]]), mul(A3, E[PLANE[k][1]])
        area = wedge(a, b)
        links = [l for l, _ in st]
        doubled = sorted({l for l in links if links.count(l) > 1})
        checks = {
            'twelve steps (steps_length)': len(st) == 12,
            'two parallel pairs (parallel_card)': parallel == 2,
            'seven blocked pairs (blocked_card)': len(blocked) == 7,
            'seven different plaquettes (surface_spec)': len(set(surface)) == 7,
            'the surface is closed on coarseLoop (closedOn_surface)': closedOn(loop, surface),
            'coarseLoop uses every link once (coarseLoop_nodup)': len({l for l, _ in loop}) == len(loop),
            'coarseLoop has 12 links, 10 in planes (1,2), (2,3) (coarseLoop_length)':
                len(loop) == (10 if k in (3, 5) else 12),
            'the areas add to seven (area_seven)': sum(abs(x) for x in area) == 7,
            'no area is zero (area_all_planes)': all(x != 0 for x in area),
            'a plaquette in every plane (surface_all_planes)': {f[1] for f in surface} == set(range(6)),
        }
        if k == 3:
            checks['the doubled link of plaquette_α₃_12'] = st[0] == (((-1, 0, 0, 0), 0), False) and \
                st[-1] == (((-1, 0, 0, 0), 0), True)
        if k == 5:
            checks['the doubled link of plaquette_α₃_23'] = st[5:7] == [(((-1, 1, 0, 1), 3), True),
                                                                      (((-1, 1, 0, 1), 3), False)]
        if sev:
            checks['SpatialClosedSet.seven is closed and has seven'] = len(set(sev[k])) == 7 and closedOn(loop, sev[k])
        bad = [n for n, v in checks.items() if not v]
        if bad:
            problems.append((k, bad))
            continue
        verts = []
        for (l, fwd) in st:
            start = l[0] if fwd else add(l[0], E[l[1]])
            verts.append(start)
        verts.append(verts[0])
        planes.append({
            'k': k, 'plane': PLANE[k], 'a': a, 'b': b, 'area': area,
            'steps': [[list(l[0]), l[1], fwd] for (l, fwd) in st],
            'verts': [list(v) for v in verts],
            'loop_links': len(loop), 'doubled': [[list(l[0]), l[1]] for l in doubled],
            'blocked': [[i, j, list(f[0]), f[1]] for i, j, f in blocked],
            'seven': [[list(f[0]), f[1]] for f in sev[k]] if sev else [],
            'planes_of': [PLANE[c] for c in range(6)],
            'nsmallest': counts[k] if len(counts) == 6 else None,
            'checks': list(checks)})
    return planes, problems


# ------------------------------------------------------------------------------------------------ receipts of runs
def level23_receipt():
    try:
        with open(V.P('scratch_level23', 'level23.out'), encoding='utf-8') as f:
            t = f.read()
    except OSError:
        return {}
    out = {}
    m = re.search(r'charpoly B2: (.*)', t)
    out['charpoly'] = m.group(1).strip() if m else ''
    m = re.search(r'supersingular_j_polynomial\(23\) = (.*?)\s+roots: (.*)', t)
    out['sspoly'] = (m.group(1).strip() + '; roots ' + m.group(2).strip()) if m else ''
    out['phi2'] = re.findall(r'j = (\d+)\s+Phi2\(j, Y\) factors: (.*)', t)
    m = re.search(r'monodromy weights: (.*)', t)
    out['weights'] = m.group(1).strip() if m else ''
    return out


# ------------------------------------------------------------------------------------------------------- the page
def main():
    HT, SG, EO = 'HolonomyTrace.', 'SliceGaussLaw.', 'EvenOddTrace.'
    WH, WS, SF, SC = 'WordHolonomy.', 'WordHalfStep.', 'SpatialFirstOrder.', 'SpatialCluster.'
    CH, CC = 'ClassHolonomy.', 'ClassClock.'

    g11h, g11 = plan_row('What the record says the gap is', '', 'Γ11')
    g12h, g12 = plan_row('What the record says the gap is', '', 'Γ12')
    each = V.section_of(('PLAN.md',), 'Each track')
    attack = V.section_of(('PLAN.md',), 'The attack')
    letters_sec = V.section_of(('PLAN.md',), 'I. Letters', level=3)
    thread = V.table_of(each['text'], 'File') if each else []
    tracks = V.table_of(each['text'], 'Track') if each else []
    two_uses = paragraph_of(each['text'], 'Two uses of the holonomy') if each else ''
    conn = lambda keys: keyed_html(plan_rows_keyed(attack['text'], keys)) if attack else ''
    lineB = keyed_html(plan_rows_keyed(attack['text'], ['B4', 'B4′', 'B4″'])) if attack else ''
    evenodd = table_with(attack['text'], 'The swap of two copies') if attack else []
    carry = table_with(letters_sec['text'], 'Gives') if letters_sec else []

    fam = families()
    planes, problems = quat_loop()
    r23 = level23_receipt()
    bad_fam = [f['label'] for f in fam if not f['ok']]

    fam_note = ('' if not bad_fam else
                f'<p class="note">Not drawn: {", ".join(bad_fam)} (the table did not parse, or failed Ward or Eichler).</p>')
    loop_note = ('' if not problems else '<div class="open-note">Planes not drawn, because the ported definitions '
                 'disagree with what the Lean decides there: ' + '; '.join(
                     f'plane {k}: {", ".join(b)}' for k, b in problems) + '.</div>')
    r23_html = ''
    if r23:
        r23_html = ('<p class="note">Sage receipt <code>scratch_level23/level23.out</code>, read when this page was '
                    f'written: supersingular polynomial {V.html.escape(r23.get("sspoly", ""))}; '
                    + '; '.join(f'Φ₂({V.html.escape(j)}, Y) = {V.html.escape(fct)}' for j, fct in r23.get('phi2', []))
                    + f'; characteristic polynomial of B₂ {V.html.escape(r23.get("charpoly", ""))}; '
                    f'monodromy weights {V.html.escape(r23.get("weights", ""))}.</p>')

    body = f'''
<section id="top">
<h2>Holonomy and lattice classes</h2>
<p class="lede">Two readings of the mass gap are collected here, each with the Lean that states it. In the first
(row Γ12 of the plan) the gap is confinement of the holonomy. On a compact space Gauss's law keeps only gauge singlets,
the projection onto them is an integral over the holonomy of the gauge field round the time circle, and below the
Hagedorn point the trace sits on the vacuum, with a gap at least the lowest letter energy. In the second (row Γ11) the
prime is a blocking scale. A half-step sends a four-dimensional lattice to its <span class="mono">q + 1</span> coarser
sublattices, and the bound of Ramanujan and Deligne contracts that step by <span class="mono">2√q/(q + 1)</span> off
the constants, on the classes of lattices. This page draws what each module proves, and says what each one leaves
open.</p>
<div class="open-note"><b>What is and is not proved.</b> The statements on this page are theorems, statements and
hypotheses, each with its status read from Lean. None of them proves the gap for the Wilson theory. The holonomy
route needs <code>Dominated</code>, a hypothesis; the class route needs a model of their theory on several classes,
which is open. The project's one <code>sorry</code> is {V.stmt('wordLossContraction')}; the terminal
{V.stmt('JointExistenceWithGap')} is proved from it.</div>
</section>

<section id="rows">
<h2>1 · The two rows, and the holonomy thread</h2>
<p class="lede">The plan's two rows, its table of the holonomy thread and the paragraph after it, all as written in
PLAN.md.</p>
<h3>Γ12: the gap as confinement of the holonomy</h3>
{row_html(g12h, g12)}
<h3>Γ11: the prime as a blocking scale</h3>
{row_html(g11h, g11)}
<h3>The two tracks (PLAN.md, "Each track, on its point of the proof")</h3>
{table_html(tracks, keep={'Holonomy', 'Blocks and lattice classes'})}
<h3>The holonomy thread, in one place</h3>
{table_html(thread)}
{two_uses}
</section>

<section id="gauss">
<h2>2 · Gauss's law on the slice</h2>
<p class="lede">In the submission's kernel the temporal links of a time slice are integrated out. That integral is a
gauge transformation <span class="mono">u</span> of the next slice, averaged over the group: the transfer kernel is
the bare weight averaged over the gauge orbit (<code>heat_eq_gauge_average</code>). So the kernel does not change when
either slice is gauge transformed, and the transfer operator does not see a gauge transformation of its argument. A
function whose gauge average vanishes is annihilated. Only the singlet part of a function propagates: this is Gauss's
law, stated on their Lean.</p>
<div class="chart"><h4>A time slice and its temporal links</h4><div class="cap">A schematic of the definitions: the
spatial links of the slices <span class="mono">X</span> and <span class="mono">Y</span>, and the temporal links between
them, which are the gauge transformation <span class="mono">u</span> integrated in <code>heat X Y = ∫ u, weight X
(repaint Y u) 1</code>. Two spatial directions are drawn of three. Move the slider to apply a gauge transformation to
<span class="mono">Y</span>: the kernel is unchanged.</div>
<div class="controls"><div class="ctl"><label>gauge transformation applied to <span class="mono">Y</span>, angle =
<b id="gav"></b></label><input type="range" id="ga" min="0" max="6.283" step="0.01" value="0"></div></div>
<div id="c2"></div></div>
{V.lean_card([SG + 'heat_eq_gauge_average', SG + 'heat_repaint_left', SG + 'heat_repaint_right', SG + 'transfer_repaint',
              SG + 'transfer_comp_repaint', SG + 'transfer_gaugeAverage', SG + 'transfer_eq_zero_of_gaugeAverage_eq_zero',
              SG + 'slice_spectrum', SG + 'periodZ_nonneg', SG + 'periodZ_double_le'],
             'Lean: YMGap/SliceGaussLaw.lean')}
<h3>The connections (PLAN.md, "The connections that are theorems", as written)</h3>
{conn(['the holonomy and their kernel', 'the holonomy and the trace route'])}
</section>

<section id="letters">
<h2>3 · Letters, confinement and the Hagedorn point</h2>
<p class="lede">A letter is one mode with weight <span class="mono">x_a ≥ 0</span>; the letter function at time period
<span class="mono">n</span> is <span class="mono">z(n) = Σ_a x_aⁿ</span>. The confined partition function with
<span class="mono">K</span> windings is <span class="mono">∏_{{k=1}}^{{K}} (1 − z(kn))⁻¹</span>, at most
<span class="mono">exp(B)</span> with <span class="mono">B = z(n)/(1 − z(n))²</span> for every
<span class="mono">K</span>. A trace is <i>dominated</i> when it is at most its largest term to the power
<span class="mono">n</span> times that product. A dominated trace has doubling defect at most
<span class="mono">2B</span>, and if the letter function falls like <span class="mono">C rⁿ</span> then every other
eigenvalue is at most <span class="mono">r</span> times the largest: the gap is at least the lowest letter
energy.</p>
<div class="open-note"><b><code>Dominated</code> is a hypothesis.</b> It is not proved for any transfer operator of the
Wilson theory; the paper's own statement is at zero coupling on a small sphere (the module's words). On the route it
enters as {V.stmt('TimeDefectRoute.FamilyDominated')}, with the door {V.stmt('jointExistenceWithGap_of_dominated')}.</div>
<p>The charts use <b>a single-letter model</b>: one letter of weight <span class="mono">z₁</span>, so
<span class="mono">z(n) = z₁ⁿ</span> and the lowest letter energy is <span class="mono">−log z₁</span>. That is a
choice of this page, not the Wilson theory.</p>
<div class="controls">
<div class="ctl"><label>letter weight <span class="mono">z₁</span> = <b id="z1v"></b></label><input type="range" id="z1" min="0.01" max="0.995" step="0.001" value="0.3"></div>
<div class="ctl"><label>time period <span class="mono">n</span> = <b id="lnv"></b></label><input type="range" id="ln" min="1" max="12" step="1" value="1"></div>
<div class="ctl"><label>windings kept <span class="mono">K</span> = <b id="lkv"></b></label><input type="range" id="lk" min="1" max="30" step="1" value="10"></div></div>
<div class="stats" id="st3"></div>
<div class="grid2">
<div class="chart"><h4>The factors of the windings</h4><div class="cap">1/(1 − z(kn)) for k = 1 … K; each is the
Gaussian integral of one winding mode (<code>mode_factor</code>). The first factor is the largest; it diverges at
z₁ = 1, the Hagedorn point.</div><div id="c3a"></div></div>
<div class="chart"><h4>The confined product against z₁</h4><div class="cap">The product over K windings and its bound
exp(z(n)/(1 − z(n))²) (<code>confined_le_exp</code>), at the period chosen. Both diverge as z₁ → 1.</div><div id="c3b"></div>
<div class="legend"><span style="color:var(--c1)"><i class="ln"></i>∏ (1 − z(kn))⁻¹</span><span style="color:var(--c2)"><i class="ln"></i>exp(B)</span></div></div>
</div>
<div class="chart"><h4>The defect bound of a dominated trace</h4><div class="cap">2z/(1 − z)², the bound of
<code>p_le_of_dominated</code>, against the letter function z = z(n). Marked: z = 1/32, below which the defect is at
most 1/4 (<code>p_le_quarter_of_dominated</code>), the hypothesis of <code>Spectrum.p_double_le</code> and
<code>Spectrum.ratio_pow_le</code>; and z = 1/16, below which every other eigenvalue has (λⱼ/λ₁)ⁿ ≤ 8z
(<code>ratio_pow_le_of_dominated</code>). The box thresholds of the four-direction recursion
(<code>TraceDoublingFour</code>, 2⁻¹⁴ in four directions) are for a different quantity, the box defect, and are not
marked here.</div><div id="c3c"></div></div>
{V.lean_card([HT + 'mode_factor', HT + 'Letters.z_mul_le', HT + 'Letters.confined_le_exp', HT + 'Dominated',
              HT + 's_le_of_dominated', HT + 'p_le_of_dominated', HT + 'p_le_quarter_of_dominated',
              HT + 'ratio_pow_le_of_dominated', HT + 'ratio_le_of_dominated', HT + 'ratio_le_z_one',
              HT + 'ratio_le_max_letter'], 'Lean: YMGap/HolonomyTrace.lean')}
{doc_part('HolonomyTrace', 'What is here')}
<h3>With the signs of both statistics</h3>
<p class="lede">With fermionic letters the letter function of a winding is <span class="mono">z_B(n) − (−1)ⁿ
z_F(n)</span>. Below the Hagedorn point of the bosonic count every factor <span class="mono">1 − z_n</span> is
positive whatever the statistics, the confined product with the signs is positive and at most the one with every
letter counted as bosonic, so a trace dominated with the signs is dominated, and the theorems above apply. Pure
Yang–Mills has no fermionic letters.</p>
{V.lean_card([EO + 'one_sub_zs_pos', EO + 'confinedS_pos', EO + 'confinedS_le', EO + 'abs_zs_le',
              EO + 'dominated_of_dominatedS'], 'Lean: YMGap/EvenOddTrace.lean, part 2')}
<h3>The even and the odd trace (PLAN.md, as written)</h3>
{table_html(evenodd)}
</section>

<section id="centre">
<h2>4 · Centre symmetry and Wilson loops</h2>
<p class="lede">Multiply by a scalar <span class="mono">z = ω·1</span> of the gauge group every link in one direction
that starts on one hyperplane: one sheet of links. Every plaquette meets the sheet in two links of opposite
orientation or in none, so the Wilson law is unchanged, at every coupling and on every lattice. A loop that crosses the
sheet <span class="mono">n</span> times is multiplied by <span class="mono">ωⁿ</span>, so the Polyakov loop has
expectation zero at every <span class="mono">β</span>. The phase is integrated over; the expectation vanishes in both
phases, so it "cannot be used as a test of which phase one is in" (the record's words). The same twist on a function
<span class="mono">k</span> of the links gives a selection rule: a term of the strong-coupling expansion survives only
if its plaquettes meet the coboundary of every such <span class="mono">k</span>. For a planar rectangle the strips of
one column show that fewer than <span class="mono">A = R·min(T, l − T)</span> plaquettes are always missed by one, so
the unnormalised loop is of order <span class="mono">|β|^A</span>. The constant contains the number of plaquettes
<span class="mono">P</span>: the order of vanishing in <span class="mono">β</span>, not the area law.</p>
<div class="controls">
<div class="ctl"><label>torus side <span class="mono">l</span> = <b id="lv"></b></label><input type="range" id="l" min="3" max="12" step="1" value="8"></div>
<div class="ctl"><label>width <span class="mono">R</span> = <b id="rv"></b></label><input type="range" id="r" min="1" max="12" step="1" value="4"></div>
<div class="ctl"><label>height <span class="mono">T</span> = <b id="tv"></b></label><input type="range" id="t" min="1" max="11" step="1" value="3"></div></div>
<div class="controls">
<div class="ctl"><label>strip column <span class="mono">a₀</span> = <b id="a0v"></b></label><input type="range" id="a0" min="0" max="11" step="1" value="1"></div>
<div class="ctl"><label>strip bottom <span class="mono">c</span> (below <span class="mono">T</span>) = <b id="scv"></b></label><input type="range" id="sc" min="0" max="10" step="1" value="1"></div>
<div class="ctl"><label>strip top <span class="mono">d</span> (at least <span class="mono">T</span>) = <b id="sdv"></b></label><input type="range" id="sd" min="1" max="11" step="1" value="5"></div></div>
<div class="stats" id="st4"></div>
<div class="grid2">
<div class="chart"><h4>The rectangle in the plane (0, 1) of the torus</h4><div class="cap">The loop
<code>rect l R T</code> from the origin, its plaquettes, and one strip: the links in the direction 0 at
x₀ = a₀ with c &lt; x₁ ≤ d (<code>strip</code>). The loop crosses the strip once, on its top side
(<code>linkPairing_strip_rect</code>); the coboundary of the strip is on the two marked plaquettes only
(<code>plaqCoboundary_strip_eq_zero</code>).</div><div id="c4a"></div></div>
<div class="chart"><h4>The bound against the coupling</h4><div class="cap">(2|β|P)^A e^{{2|β|P}} with
P = 6 l⁴ plaquettes (<code>norm_integral_wilsonLoop_rect_le</code>). The slope on this log–log chart is the area A; the
constant grows with the volume.</div><div id="c4b"></div></div>
</div>
{V.lean_card(['integral_wilsonLaw_centerTwist', 'wilsonEnergy_centerTwist', 'wilsonLoop_centerTwist',
              'integral_wilsonLoop_eq_zero_of_crossing', 'integral_polyakovLine_eq_zero',
              'twistedPartition_add_coboundary', 'twistedPartition_ratio_bounds', 'integral_wilsonLoop_mul_eq_zero',
              'integral_wilsonLoop_mul_energy_pow_eq_zero', 'norm_integral_wilsonLoop_mul_exp_le', 'spans_rect',
              'norm_integral_wilsonLoop_rect_le'],
             'Lean: CenterSymmetry, TwistedTrace, WilsonSelection, RectangleSpans')}
<h3>Link phases on a walk</h3>
<p class="lede">With abelian link phases on a finite graph, every closed-walk sum is largest at flat links, and the
hopping energy of a charged field is at most its value at flat links and aligned phases (the diamagnetic inequality).
These are statements for any nonnegative matrix; no measure on the links and no plaquette term.</p>
{V.lean_card(['re_trace_phased_pow_le', 'index_pair_term_nonneg', 'Walk.linkEnergy_le_norm', 'Walk.boson_form_ge'],
             'Lean: YMGap/LinkHolonomy.lean')}
</section>

<section id="words">
<h2>5 · A word carried by its holonomy</h2>
<p class="lede">A word is a closed curve of links; an observable of it is a function <span class="mono">φ</span> of its
holonomy. In one kinetic step of the slice the holonomy of a word of <span class="mono">|γ|</span> different links
takes <span class="mono">|γ|</span> steps of the one-link walk on the group, its holonomy is Haar distributed, and a
word of mean zero contracts once for each of its links. Across the half-step a coarse word has the holonomy of the fine
word made of the paths of its links. For the half-step by <span class="mono">1 + i + j</span> a coarse plaquette is a
fine loop of twelve links in four planes; in the planes <span class="mono">(1, 2)</span> and
<span class="mono">(2, 3)</span> the staircase uses one link twice. In the Haar law no fine plaquette lies inside that
loop, so it is not moved at first order; only sets of fine plaquettes in which every link is read twice can move it,
and the smallest such set has seven plaquettes, in each of the six planes. So the coarse plaquette moves at the seventh
order of the fine coupling or later.</p>
{V.lean_card([WH + 'prodStep_word', WH + 'integral_word', WH + 'word_sq_le', WH + 'kinR_plaquette_word'],
             'Lean: YMGap/WordHolonomy.lean')}
{V.lean_card([WS + 'hol_block', WS + 'hol_halfStepF', WS + 'plaquette_α₃', WS + 'plaquette_α₃_12', WS + 'plaquette_α₃_23',
              WS + 'WordFamily.fieldStep_word', WS + 'WordFamily.integral_fieldStep_word',
              WS + 'WordFamily.fieldStep_word_sq_le', WS + 'oneLink_fieldStep'], 'Lean: YMGap/WordHalfStep.lean')}
<h3>The coarse plaquette of 1 + i + j and its seven plaquettes</h3>
<p class="lede">Read from the definitions: the twelve steps are <code>CoarseLoopPairs.steps</code>, the fine word of
the coarse plaquette at the origin under the staircases of <code>quatWord α₃</code>; the seven plaquettes are
<code>CoarseLoopPairs.surface</code>, one for each pair (step of the first side, step of the second side) along
different axes, or the set <code>SpatialClosedSet.seven</code> found by the search script. The script of this page
ports those definitions and checks them against what the Lean decides before drawing: {", ".join(planes[0]["checks"]) if planes else "no plane passed"}.</p>
{loop_note}
<div class="controls"><span class="mono" style="font-size:13px;color:var(--muted)">plane</span><span id="pbtn"></span>
<button class="btn" id="srf">surface (pairs)</button><button class="btn" id="svn">seven (search)</button></div>
<div class="controls">
<div class="ctl"><label>turn of the projection = <b id="pav"></b></label><input type="range" id="pa" min="0" max="6.283" step="0.01" value="0.35"></div>
<div class="ctl"><label>tilt of the projection = <b id="ptv"></b></label><input type="range" id="pt" min="0" max="1.57" step="0.01" value="0.55"></div></div>
<div class="grid2">
<div class="chart"><h4>The loop and a smallest closed set, projected from ℤ⁴</h4><div class="cap">A linear projection
of ℤ⁴ to the page (the four unit vectors drawn as the four short arrows at the corner); points far apart in ℤ⁴ can land
close together. Arrows: the twelve steps in order, numbered; a doubled link is dashed. Filled: the seven plaquettes,
coloured by their coordinate plane. Hover a plaquette for its corner and plane.</div><div id="c5a"></div>
<div class="legend" id="lg5"></div></div>
<div class="chart"><h4>The 144 ordered pairs of steps</h4><div class="cap">Row i, column j: the pair (step i, step j).
Marked: the seven pairs of a step of the first side (0–2) with a step of the second side (3–5) along different axes,
each spanning one plaquette of the surface (<code>pairFace</code>); the two parallel pairs of those nine are outlined.
The other 137 span no plaquette (<code>not_blocked_card</code>).</div><div id="c5b"></div></div>
</div>
<div class="stats" id="st5"></div>
{src_card('SpatialClosedSet', ['ClosedOn', 'integral_prod_mul_sub', 'tilt_haar_of_no_closed', 'abs_tilt_haar_sub_le',
                               'seven_le_card', 'exists_closed_seven', 'tilt_coarseLoop_of_card_lt',
                               'abs_tilt_coarseLoop_sub_le'], 'YMGap/SpatialClosedSet.lean')}
{src_card('CoarseLoopPairs', ['steps_length', 'parallel_card', 'blocked_card', 'not_blocked_card', 'closedOn_surface',
                              'surface_smallest', 'pairFace_injOn', 'pairs_area', 'area_seven', 'area_all_planes',
                              'surface_all_planes'], 'YMGap/CoarseLoopPairs.lean')}
<div class="open-note"><b>144 − 7 = 137 is a reading, not a theorem.</b> What is proved is the count on this loop:
twelve steps, 144 ordered pairs, seven of them plaquettes of a smallest closed set, 137 not. That the seven pairs are
the blocked modes of the thesis's <span class="mono">144 − 7 = 137</span> is "Tom's reading, not a theorem" (PLAN.md):
nothing relates the kissing number <span class="mono">Z_A = 12</span> or the walk count
<span class="mono">N_{{B_6}}</span> to this loop, and the pairs are taken between the first two sides, a choice.</div>
<h3>The bound at the seventh order</h3>
<p class="lede">With one coupling <span class="mono">s</span> on all <span class="mono">|F|</span> plaquettes of a
finite region, <span class="mono">|v_p| ≤ M</span>, <span class="mono">|φ| ≤ Mφ</span>, <span class="mono">|s| ≤ 1</span>,
the mean of the coarse plaquette is within <span class="mono">2Mφ (1 + (M/2)e^{{M/2}})^{{|F|}} e^{{|F|M/2}} |s|⁷</span>
of its Haar mean (<code>abs_tilt_coarseLoop_sub_le</code>). The exponent is seven; the constant grows exponentially
with the region; that the seventh order is not zero is not proved.</p>
<div class="controls">
<div class="ctl"><label><span class="mono">M</span> = <b id="bmv"></b></label><input type="range" id="bm" min="0.1" max="4" step="0.1" value="2"></div></div>
<div class="chart"><h4>log₁₀ of the bound against |s|, for three sizes of region</h4><div class="cap">Mφ = 1. The
lines are parallel (slope 7 in log₁₀ |s|) and move up by the logarithm of the constant as the region grows.</div><div id="c5c"></div>
<div class="legend"><span style="color:var(--c1)"><i class="ln"></i>|F| = 10</span><span style="color:var(--c2)"><i class="ln"></i>|F| = 100</span><span style="color:var(--c3)"><i class="ln"></i>|F| = 1000</span></div></div>
<h3>The spatial coupling: first order, and all orders through the cluster</h3>
{V.lean_card([SF + 'prodStep_mul', SF + 'kinCov_potential', SF + 'abs_kinCov_potential_le', SF + 'hasDerivAt_tilt',
              SF + 'weight2_ratio', SF + 'hasDerivAt_tilt_slice', SF + 'kinR_two_plaquettes', SC + 'kinCov_zero_word',
              SC + 'hasDerivAt_tilt_haar_block', SC + 'hasDerivAt_tilt_haar_block_word_zero',
              SC + 'no_inner_plaquette_α₃', SC + 'tilt_add_far', SC + 'tilt_cluster_couplings',
              SC + 'tilt_haar_free_link', SC + 'tilt_haar_drop'], 'Lean: SpatialFirstOrder, SpatialCluster')}
<h3>The order of carrying (PLAN.md §2 I, as written)</h3>
{table_html(carry, keep={'I0c', 'I0d', 'I0e', 'I0f', 'I0g', 'I0h', 'I0i', 'I1'})}
</section>

<section id="classes">
<h2>6 · The classes and the walk</h2>
<p class="lede">A family of lattice classes has a table <span class="mono">count i j</span>: how many of the
<span class="mono">q + 1</span> half-step sublattices of a lattice of class <span class="mono">i</span> have class
<span class="mono">j</span>. Every row sums to <span class="mono">q + 1</span> (Ward) and the table is symmetric for the
masses (Eichler). One step of the walk averages an observable of the class over the half-steps. With the bound of
Ramanujan and Deligne it contracts the square norm off the constants by <span class="mono">4q/(q + 1)²</span>. For a
field over the classes the square norm splits into a part within the classes and a part between them; the bound
contracts the part between, and the part within does not increase and is kept exactly by an observable on which the
half-steps agree. With a holonomy on each class (the field of a gauge field whose links are the half-steps, with no
spatial plaquette) the part within contracts too, by <span class="mono">(1 − e^{{−2β}}/linkZ β)²</span>, and the
loss of every observable contracts at every half-step.</p>
<div class="controls"><span class="mono" style="font-size:13px;color:var(--muted)">family</span><span id="fbtn"></span></div>
{fam_note}
<div class="grid2">
<div class="chart"><h4>The class graph</h4><div class="cap">Classes as nodes, sized by their mass; an edge carries
count i j / count j i (equal only where the masses are). A loop is a half-step back to the same class. The table is
parsed from the Lean source when this page is written.</div><div id="c6a"></div></div>
<div class="chart"><h4>The spectrum of the table</h4><div class="cap">Eigenvalues of the table, computed in the browser
(Jacobi, on the table made symmetric by the masses). The Perron value q + 1 belongs to the constants. Shaded: the
Ramanujan interval [−2√q, 2√q]. At 23 the two eigenvalues off the constants are the golden pair (−1 ± √5)/2.</div><div id="c6b"></div></div>
</div>
<div class="stats" id="st6"></div>
<div id="gold"></div>
<div class="grid2">
<div class="chart"><h4>The two contraction constants against q</h4><div class="cap">The rate 4q/(q + 1)² of the square
norm off the constants (κ, from the bound), its root r = 2√q/(q + 1), and 1 − r = (√q − 1)²/(q + 1) (<code>one_sub_r</code>),
the phase stiffness of <code>phase_stiffness</code>. Dots: the rate (λ/(q + 1))² of the walk with λ the largest
|eigenvalue| off the constants, computed here from each table; at 23 it is (φ/3)².</div><div id="c6c"></div>
<div class="legend"><span style="color:var(--c1)"><i class="ln"></i>κ = 4q/(q + 1)²</span><span style="color:var(--c3)"><i class="ln"></i>r = 2√q/(q + 1)</span><span style="color:var(--c4)"><i class="ln"></i>1 − r</span><span style="color:var(--c2)"><i></i>(λ/(q + 1))² of a table</span></div></div>
<div class="chart"><h4>Letters at two places, at level 167</h4><div class="cap">The form 1 − z(B₂ + B₃) on each common
eigenvector of the two tables at 167 (computed here). On the constants it is 1 − 7z and vanishes at z = 1/7, first; off
them it stays above 1 − z(2√2 + 2√3) (<code>two_place_form_ge</code>) and, at 1/7, above
((√2 − 1)² + (√3 − 1)²)/7 (<code>two_place_hagedorn</code>).</div><div id="c6d"></div>
<div class="legend"><span style="color:var(--c2)"><i class="ln"></i>the constants</span><span style="color:var(--c1)"><i class="ln"></i>the other modes</span><span style="color:var(--muted)"><i class="ln"></i>the bound</span></div></div>
</div>
<div class="chart"><h4>Between and within, over half-steps</h4><div class="cap">The bound of <code>totalVar_step_le</code>
iterated for an observable on which the half-steps agree (so the part within is kept, <code>within_of_agree</code>):
κᵏ · between + within. A picture of the two bounds with a split chosen on the slider, not of a theory.</div>
<div class="controls"><div class="ctl"><label>share of the part within at the start = <b id="wiv"></b></label><input type="range" id="wi" min="0" max="1" step="0.01" value="0.3"></div></div>
<div id="c6e"></div>
<div class="legend"><span style="color:var(--c1)"><i class="ln"></i>between, κᵏ</span><span style="color:var(--c5)"><i class="ln"></i>within, kept</span><span style="color:var(--ink)"><i class="ln"></i>total</span></div></div>
{V.lean_card(['HalfStepFamily.Ramanujan', 'HalfStepFamily.contracts', 'HalfStepFamily.one_sub_r', 'Walk.sqLoss_step_le',
              'oneClass_ramanujan', 'level11_two_ramanujan', 'level167_two_ramanujan', 'level167_three_ramanujan',
              'level167_two_sqLoss'], 'Lean: YMGap/LatticeClasses.lean')}
{V.lean_card(['FieldFamily.classMean_step', 'FieldFamily.classProfile_contracts', 'FieldFamily.sqNorm_of_agree',
              'FieldFamily.totalVar_eq', 'FieldFamily.between_step_le', 'FieldFamily.within_step_le',
              'FieldFamily.within_of_agree', 'FieldFamily.totalVar_step_le'], 'Lean: ClassField, ClassSplit')}
{V.lean_card([CH + 'graph_partition', CH + 'integral_edgeKernel', CH + 'integral_edgeKernel_mul', CH + 'linkStep_character',
              CH + 'holonomyStep_polyakov', CH + 'holonomyStep_sq_le', CH + 'holonomyStep_contracts',
              CH + 'pair_holonomyStep', CH + 'holonomyStep_loss_le', CH + 'level167_two_holonomy',
              CH + 'level167_three_holonomy'], 'Lean: YMGap/ClassHolonomy.lean')}
{V.lean_card(['Walk.phaseEnergy_shift', 'HalfStepFamily.loss_mul', 'HalfStepFamily.phase_stiffness',
              'level167_two_phase_stiffness', 'two_place_form_ge', 'two_place_hagedorn', 'level167_two_three_hagedorn'],
             'Lean: PolyakovClasses, TwoPlaces')}
<h3>The Leech prime: three supersingular curves mod 23</h3>
<p class="lede">At 23 the three classes are the supersingular curves <span class="mono">j = 0, 1728, 19</span> mod 23,
with masses <span class="mono">2, 3, 6</span>; the table is the 2-isogeny correspondence <span class="mono">Φ₂</span> on
them. Off the constants it is the golden pair, so one half-step contracts by <span class="mono">(φ/3)² ≈ 0.291</span>
against Ramanujan's <span class="mono">8/9</span>. That the three <span class="mono">j</span>'s are supersingular is
classical and Sage's, not Lean's; the map from their <span class="mono">ℤ⁴</span> to the three curves is open.</p>
{r23_html}
{src_card('Level23', ['fibrePoly_phiTwo_ssJ23', 'brandt23_ward', 'brandt23_balance', 'brandt23_golden', 'rate23_eq',
                      'level23_two_contracts', 'level23_two_ramanujan', 'level23_two_sqLoss', 'level23_two_poincare',
                      'level23_two_holonomy'], 'YMGap/Level23.lean')}
{src_card('Level167Curves', ['fibrePoly_phiTwo_ssJ167', 'flip167_is_frobenius', 'level167_two_flipOdd_iterate'],
          'YMGap/Level167Curves.lean')}
<h3>The half-step itself</h3>
<p class="lede">On <span class="mono">ℤ⁴</span> read as the integer quaternions, multiplying by <span class="mono">α</span>
of norm <span class="mono">q</span> is a similarity of scale <span class="mono">√q</span>, and <span class="mono">α</span>
followed by its conjugate is the scalar block <span class="mono">q·ℤ⁴</span>. The half-step block map transports the
fine field along staircases and commutes with gauge transformations; it does not land on a cubic torus, it forgets the
straight coarse link the submission's step is built from, and at zero coupling it carries the Haar product to itself.</p>
{V.lean_card(['HalfBlock.conj_mul_mul', 'HalfBlock.count_three', 'NormTwo.count_two', 'NormTwo.three_classes',
              'HalfBlock.halfBlock_gauge', 'HalfBlock.halfStep_gauge', 'HalfBlock.coarsePeriod_not_cubic',
              'HalfBlock.straight_not_determined_two', 'HalfBlock.map_halfStep_three', 'HalfBlock.halfStepDensity_total',
              'E8Block.Oct.conj_mul_mul', 'E8Block.Ico.three_term', 'Walk.loss_eq', 'Walk.hasDerivAt_R',
              'Walk.loss_log_le_dissipation'], 'Lean: HalfBlock, HalfBlockKernel, HalfStep, HalfStepHaar, HalfStepNoise, NormTwo, E8Block, WalkEntropy')}
<h3>The connections (PLAN.md, as written)</h3>
{conn(['the levels and the lattice classes', 'the supersingular curves and the classes'])}
</section>

<section id="clocks">
<h2>7 · One contraction on two clocks</h2>
<p class="lede"><span class="mono">t</span> half-steps with a holonomy contract a mean-zero observable by
<span class="mono">ρᵗ</span>, <span class="mono">ρ = max(4q/(q + 1)², ℓ²)</span>, <span class="mono">ℓ = 1 −
e^{{−2β}}/linkZ β</span>; so a pair decays like <span class="mono">e^{{−Δ₀ t}}</span> with
<span class="mono">Δ₀ = −½ log max(ρ, ½)</span>. Reading A takes the half-step as the time step: one half-step per unit
of Euclidean time, and the decay is exponential. Reading B takes it as the blocking step. A blocking step changes the
scale by a fixed factor <span class="mono">b</span>, so the number of half-steps between insertions at distance
<span class="mono">r</span> is logarithmic, <span class="mono">J(r) ≥ log r / log b − 1</span>, and the same
contraction gives only <span class="mono">e^{{Δ₀}} r^{{−Δ₀/log b}}</span> (<code>power_of_log_clock</code>): a scaling
dimension, not a mass gap. B reaches the terminal only with a clock linear in the distance, which is A.</p>
<div class="controls"><span class="mono" style="font-size:13px;color:var(--muted)">norm</span>
<button class="btn" data-q="2">q = 2: κ = 8/9</button><button class="btn" data-q="3">q = 3: κ = 3/4</button></div>
<div class="controls">
<div class="ctl"><label><span class="mono">ℓ</span>, the rate within a class (a model value: it depends on the group through <span class="mono">linkZ</span>) = <b id="elv"></b></label><input type="range" id="el" min="0" max="0.999" step="0.001" value="0.5"></div>
<div class="ctl"><label>slope of the linear clock, <span class="mono">c</span> = <b id="ccv"></b></label><input type="range" id="cc" min="0.1" max="3" step="0.05" value="1"></div>
<div class="ctl"><label>blocking factor <span class="mono">b</span> = <b id="bbv"></b></label><input type="range" id="bb" min="2" max="9" step="1" value="3"></div></div>
<div class="stats" id="st7"></div>
<div class="grid2">
<div class="chart"><h4>Log–log</h4><div class="cap">The linear clock e^{{−Δ₀ c r}} (<code>decay_of_clock</code>, c₀ = 0)
bends down; the logarithmic clock e^{{Δ₀}} r^{{−Δ₀/log b}} is a straight line of slope −Δ₀/log b.</div><div id="c7a"></div>
<div class="legend"><span style="color:var(--c1)"><i class="ln"></i>A: linear clock</span><span style="color:var(--c2)"><i class="ln"></i>B: logarithmic clock</span></div></div>
<div class="chart"><h4>Semi-log</h4><div class="cap">The same two bounds: the linear clock is a straight line of
slope −Δ₀c; the logarithmic clock flattens.</div><div id="c7b"></div></div>
</div>
<p class="pic-note">At their coupling, above 6.5·10⁵, the record gives ℓ about 1 − 10^−564000; the slider cannot show
that, and with ℓ that close to one the rate ρ is ℓ² and Δ₀ is ½ log 2 only because of the floor ½ in the definition of
the decay rate. A picture of the formulas, not of their theory.</p>
{V.lean_card([CC + 'sqNorm_iterate_le', CC + 'abs_pair_iterate_le', CC + 'rate_pow_le_exp', CC + 'decayRate_pos',
              CC + 'decay_of_clock', CC + 'power_of_log_clock', CC + 'referenceClusters_of_classTime',
              CC + 'projectedDecay_of_classBlock', CC + 'conditionalDecay_of_classBlock'], 'Lean: YMGap/ClassClock.lean, the core and the two readings')}
<h3>The doors and the open models</h3>
<p class="lede">The models <code>ClassTimeModel A F</code> and <code>ClassBlockModel C F</code> are structures: a
coupling and an encoding of their observables on the classes such that the reference-level two-point function (A), or
the projected and conditional terms of the descent (B), are pairings under the half-step. The inputs ask for a model
on some family with the bound and <span class="mono">κ &lt; 1</span>; at 23 and 167 the bound is supplied and the model
alone is asked.</p>
{V.lean_card(['ClassTimeInput', 'ClassBlockInput', 'referenceGapAbove_of_classTime', 'jointExistenceWithGap_of_classTime',
              'jointExistenceWithGap_of_classBlock', 'ReferenceGapAbove', 'ProjectedInputRef', 'ConditionalInput'],
             'Lean: the inputs and the doors of ClassClock')}
{src_card('Level23', ['ClassTimeInput23', 'jointExistenceWithGap_of_classTime23', 'ClassBlockInput23',
                      'jointExistenceWithGap_of_classBlock23'], 'YMGap/Level23.lean, the doors at 23')}
{doc_part('ClassClock', 'How the two readings compare')}
{doc_part('ClassClock', 'What is open, and why each model may be empty')}
<h3>Line B (PLAN.md "The attack", as written)</h3>
{lineB}
<h3>The connection (PLAN.md, as written)</h3>
{conn(['the half-step on two clocks'])}
</section>

<section id="not">
<h2>8 · What is not here</h2>
<p class="lede">Each module says what it does not prove. Their words, as written.</p>
{not_here_all(['SliceGaussLaw', 'HolonomyTrace', 'CenterSymmetry', 'TwistedTrace', 'WilsonSelection', 'RectangleSpans',
               'LinkHolonomy', 'WordHolonomy', 'WordHalfStep', 'SpatialFirstOrder', 'SpatialCluster', 'SpatialClosedSet',
               'CoarseLoopPairs', 'ClassHolonomy', 'PolyakovClasses', 'TwoPlaces', 'LatticeClasses', 'ClassField',
               'ClassSplit', 'HalfBlockKernel', 'HalfStep', 'HalfStepHaar', 'HalfStepNoise', 'E8Block', 'NormTwo',
               'WalkEntropy', 'Level23', 'Level167Curves'])}
</section>
'''

    blob = {'fam': [f for f in fam if f['ok']], 'planes': planes}

    script = r'''
const C = k => 'var(--c' + k + ')';
const stat = (b, s) => `<div class="stat"><b>${b}</b><span>${s}</span></div>`;
const svgWrap = (W, H, s, aria) => `<svg class="pic" viewBox="0 0 ${W} ${H}" role="img" aria-label="${esc(aria)}">${s}</svg>`;

// ---------------------------------------------------------------------------------------- 2 · Gauss's law, a schematic
function drawGauss(){
  const ang = +$('ga').value; $('gav').textContent = fmt(ang, 3) + ' rad';
  const W = 560, H = 300, n = 3, sx = 52, ox = [70, 330], oy = 230, sk = 0.45;
  const P = (o, i, j) => [ox[o] + i * sx + j * sx * sk, oy - j * sx * 0.62 - o * 0];
  let s = '';
  const lab = ['slice X (time t)', 'slice Y (time t + 1)'];
  [0, 1].forEach(o => {
    for (let i = 0; i <= n; i++) for (let j = 0; j <= n; j++){
      const p = P(o, i, j);
      if (i < n){ const q = P(o, i + 1, j); s += `<line x1="${p[0]}" y1="${p[1]}" x2="${q[0]}" y2="${q[1]}" stroke="${C(1)}" stroke-width="2"/>`; }
      if (j < n){ const q = P(o, i, j + 1); s += `<line x1="${p[0]}" y1="${p[1]}" x2="${q[0]}" y2="${q[1]}" stroke="${C(1)}" stroke-width="2"/>`; }
    }
    s += `<text x="${ox[o] + 40}" y="${oy + 26}">${lab[o]}</text>`;
  });
  // temporal links: from each site of X to the same site of Y; the arrows carry the gauge element u(x)
  for (let i = 0; i <= n; i++) for (let j = 0; j <= n; j++){
    const p = P(0, i, j), q = P(1, i, j);
    s += `<path d="M${p[0]},${p[1]} C${p[0] + 80},${p[1] - 40} ${q[0] - 80},${q[1] - 40} ${q[0]},${q[1]}" fill="none" stroke="${C(5)}" stroke-width="1" stroke-dasharray="3 3" opacity="0.7"/>`;
  }
  // the gauge transformation of Y: a phase at each site, drawn as a needle that turns with the slider
  for (let i = 0; i <= n; i++) for (let j = 0; j <= n; j++){
    const q = P(1, i, j), a = ang * (1 + 0.37 * i - 0.21 * j);
    s += `<circle cx="${q[0]}" cy="${q[1]}" r="6" fill="var(--panel)" stroke="${C(4)}" stroke-width="1.2"/><line x1="${q[0]}" y1="${q[1]}" x2="${q[0] + 6 * Math.cos(a)}" y2="${q[1] - 6 * Math.sin(a)}" stroke="${C(4)}" stroke-width="1.6"/>`;
  }
  s += `<text x="${W / 2}" y="22" text-anchor="middle" class="ink">heat X Y = ∫ u, weight X (repaint Y u) 1</text>`;
  s += `<text x="${W / 2}" y="40" text-anchor="middle">dashed: the temporal links, integrated: a gauge transformation u of Y, averaged</text>`;
  s += `<text x="${W - 10}" y="${H - 6}" text-anchor="end">needles: the gauge transformation applied to Y (angle ${fmt(ang, 3)}); heat is unchanged</text>`;
  $('c2').innerHTML = svgWrap(W, H, s, 'Two time slices and the temporal links between them');
}

// ------------------------------------------------------------------------------------------------- 3 · the letters
function drawLetters(){
  const z1 = Math.min(0.995, Math.max(0.001, +$('z1').value)), n = Math.max(1, +$('ln').value), K = Math.max(1, +$('lk').value);
  $('z1v').textContent = fmt(z1, 4); $('lnv').textContent = n; $('lkv').textContent = K;
  const z = m => Math.pow(z1, m), zn = z(n), B = zn / (1 - zn) ** 2;
  let conf = 1; const cats = [];
  for (let k = 1; k <= K; k++){ const f = 1 / (1 - z(k * n)); conf *= f; cats.push({label: String(k), bars: [{v: f, color: C(1), tip: `winding ${k}: 1/(1 − z(${k}·${n})) = ${fmt(f)}`, text: K <= 12 ? fmt(f, 3) : ''}]}); }
  bars($('c3a'), {y: {min: 1, max: Math.max(10, 1 / (1 - zn) * 1.5), log: true, label: '1/(1 − z(kn))'}, cats, aria: 'factors of the windings'});
  const A = [], Bb = [];
  for (let v = 0.005; v <= 0.9951; v += 0.005){ const w = Math.pow(v, n); let c = 1; for (let k = 1; k <= K; k++) c *= 1 / (1 - Math.pow(v, k * n)); A.push([v, c]); Bb.push([v, Math.exp(Math.min(700, w / (1 - w) ** 2))]); }
  plot($('c3b'), {x: {min: 0, max: 1, label: 'letter weight z₁'}, y: {min: 1, max: 1e8, log: true, label: 'confined partition function'},
    vlines: [{x: 1, label: 'Hagedorn z₁ = 1', color: 'var(--open)'}, {x: z1, label: '', color: 'var(--muted)'}],
    series: [{pts: Bb, line: true, color: C(2), dash: true}, {pts: A, line: true, color: C(1)}], marks: [{x: z1, y: conf, label: fmt(conf, 4), color: C(1)}]});
  const D = []; for (let e = -4; e <= -0.02; e += 0.02){ const v = Math.pow(10, e); D.push([v, 2 * v / (1 - v) ** 2]); }
  plot($('c3c'), {w: 1100, h: 320, x: {min: 1e-4, max: 0.95, log: true, label: 'letter function z = z(n)'}, y: {min: 1e-4, max: 1e3, log: true, label: 'defect bound 2z/(1 − z)²'},
    hlines: [{y: 0.25, label: 'defect 1/4: the hypothesis of p_double_le, ratio_pow_le', color: C(3)}],
    vlines: [{x: 1 / 32, label: 'z = 1/32', color: C(3)}, {x: 1 / 16, label: 'z = 1/16', color: C(4)}],
    series: [{pts: D, line: true, color: C(1)}], marks: [{x: zn, y: 2 * B, label: 'this model: z(n) = ' + fmt(zn, 3), color: C(2)}]});
  $('st3').innerHTML = stat(fmt(zn), 'z(n) = z₁ⁿ') + stat(fmt(conf), '∏ over K windings') + stat(fmt(Math.exp(B)), 'bound exp(B)')
    + stat(fmt(2 * B), 'defect bound 2B') + stat(zn <= 1 / 16 ? fmt(8 * zn) : 'z(n) > 1/16', '(λⱼ/λ₁)ⁿ ≤ 8 z(n)')
    + stat(fmt(z1, 4), 'ratio_le_z_one: λⱼ/λ₁ ≤ z(1)') + stat(fmt(-Math.log(z1), 4), 'gap ≥ −log z₁, the letter energy');
}

// -------------------------------------------------------------------------------- 4 · the rectangle and its strip
function drawRect(){
  const l = +$('l').value; $('r').max = l; $('t').max = l - 1; $('a0').max = l - 1; $('sd').max = l - 1; $('sc').max = l - 2;
  const R = Math.min(+$('r').value, l), T = Math.min(+$('t').value, l - 1);
  let a0 = Math.min(+$('a0').value, l - 1), c = Math.min(+$('sc').value, T - 1), d = Math.max(Math.min(+$('sd').value, l - 1), T);
  if (c < 0) c = 0;
  $('lv').textContent = l; $('rv').textContent = R; $('tv').textContent = T; $('a0v').textContent = a0; $('scv').textContent = c; $('sdv').textContent = d;
  const A = R * Math.min(T, l - T), P = 6 * Math.pow(l, 4);
  const W = 560, cell = Math.min(40, (W - 60) / l), H = cell * l + 50, X = i => 30 + i * cell, Y = j => H - 30 - j * cell;
  let s = '';
  for (let i = 0; i <= l; i++){ s += `<line class="gridl" x1="${X(i)}" y1="${Y(0)}" x2="${X(i)}" y2="${Y(l)}"/><line class="gridl" x1="${X(0)}" y1="${Y(i)}" x2="${X(l)}" y2="${Y(i)}"/>`; }
  for (let i = 0; i < R; i++) for (let j = 0; j < T; j++) s += `<rect x="${X(i) + 1}" y="${Y(j + 1) + 1}" width="${cell - 2}" height="${cell - 2}" fill="${C(1)}" opacity="0.13"/>`;
  [c, d].forEach(h => { if (h < l) s += `<rect x="${X(a0) + 1}" y="${Y(h + 1) + 1}" width="${cell - 2}" height="${cell - 2}" fill="${C(2)}" opacity="0.45" data-tip="coboundary of the strip ≠ 0: plaquette (${a0}, ${h})"/>`; });
  for (let h = c + 1; h <= d; h++) s += `<line x1="${X(a0)}" y1="${Y(h)}" x2="${X(a0 + 1)}" y2="${Y(h)}" stroke="${C(2)}" stroke-width="3"/>`;
  s += `<path d="M${X(0)},${Y(0)} L${X(R)},${Y(0)} L${X(R)},${Y(T)} L${X(0)},${Y(T)} Z" fill="none" stroke="${C(1)}" stroke-width="2.4"/>`;
  s += `<text x="${X(0)}" y="${Y(0) + 16}">origin</text><text x="${X(l)}" y="${Y(0) + 16}" text-anchor="end">x₀ (period ${l})</text><text x="${X(0) - 4}" y="${Y(l) - 6}">x₁</text>`;
  const crosses = a0 < R ? 1 : 0;
  s += `<text x="${X(l)}" y="${Y(l) - 6}" text-anchor="end" fill="${C(2)}">strip: ${crosses ? 'the top side crosses it once' : 'a₀ ≥ R: the loop does not cross it'}</text>`;
  $('c4a').innerHTML = svgWrap(W, H, s, 'A rectangle tiled by plaquettes');
  const pts = []; for (let e = -8; e <= -1; e += 0.05){ const b = Math.pow(10, e), lg = A * Math.log10(2 * b * P) + 2 * b * P / Math.LN10; pts.push([b, Math.pow(10, Math.max(-300, Math.min(300, lg)))]); }
  plot($('c4b'), {x: {min: 1e-8, max: 0.1, log: true, label: '|β|'}, y: {min: 1e-60, max: 1e6, log: true, label: 'bound on |∫ W e^(−βE)|'},
    series: [{pts, line: true, color: C(1)}], hlines: [{y: 1, label: '1', color: 'var(--muted)'}]});
  $('st4').innerHTML = stat(A, 'A = R · min(T, l − T)') + stat(P, 'P = 6 l⁴ plaquettes') + stat(fmt(1 / (2 * P)), '|β| where 2|β|P = 1')
    + stat(crosses ? '−1' : '0', 'pairing of the strip with the loop');
}

// --------------------------------------------------------------------------------- 5 · the coarse loop of 1 + i + j
let PK = 0, SURF = 'surface';
function proj(){ const a = +$('pa').value, t = +$('pt').value;
  // four screen vectors for e₀ … e₃: e₀, e₁ in the page plane, e₂, e₃ turned by the tilt
  const v = [[Math.cos(a), Math.sin(a)], [Math.cos(a + Math.PI / 2), Math.sin(a + Math.PI / 2)],
             [Math.cos(a + Math.PI / 4) * Math.cos(t), Math.sin(a + Math.PI / 4) * Math.cos(t) + Math.sin(t) * 0.8],
             [Math.cos(a - Math.PI / 4) * Math.sin(t) * 0.9, Math.sin(a - Math.PI / 4) * Math.sin(t) * 0.9 - Math.cos(t) * 0.5]];
  return p => [p[0] * v[0][0] + p[1] * v[1][0] + p[2] * v[2][0] + p[3] * v[3][0], p[0] * v[0][1] + p[1] * v[1][1] + p[2] * v[2][1] + p[3] * v[3][1]]; }
const E4 = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]];
const add4 = (a, b) => a.map((x, i) => x + b[i]);
function drawLoop(){
  const pl = D.planes.find(p => p.k === PK) || D.planes[0]; if (!pl) { $('c5a').innerHTML = '<p class="note">No plane passed its checks.</p>'; return; }
  $('pav').textContent = fmt(+$('pa').value, 3); $('ptv').textContent = fmt(+$('pt').value, 3);
  const f = proj(), faces = SURF === 'surface' ? pl.blocked.map(b => [b[2], b[3], b[0], b[1]]) : pl.seven.map(s => [s[0], s[1]]);
  const pts = []; pl.verts.forEach(v => pts.push(f(v))); faces.forEach(q => { const [m, n] = pl.planes_of[q[1]]; [q[0], add4(q[0], E4[m]), add4(add4(q[0], E4[m]), E4[n]), add4(q[0], E4[n])].forEach(v => pts.push(f(v))); });
  let x0 = Math.min(...pts.map(p => p[0])), x1 = Math.max(...pts.map(p => p[0])), y0 = Math.min(...pts.map(p => p[1])), y1 = Math.max(...pts.map(p => p[1]));
  const W = 560, pad = 34, sc = Math.min((W - 2 * pad) / (x1 - x0 || 1), 340 / (y1 - y0 || 1)), H = (y1 - y0) * sc + 2 * pad;
  const X = p => pad + (p[0] - x0) * sc, Y = p => H - pad - (p[1] - y0) * sc;
  let s = '<defs><marker id="ar5" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M0,0 L10,5 L0,10 z" fill="var(--ink)"/></marker></defs>';
  const pc = [1, 2, 3, 4, 5, 6];
  faces.forEach(q => { const [m, n] = pl.planes_of[q[1]], vs = [q[0], add4(q[0], E4[m]), add4(add4(q[0], E4[m]), E4[n]), add4(q[0], E4[n])].map(f);
    const tipx = `plaquette at (${q[0].join(', ')}) in the plane (${m}, ${n})` + (q.length > 2 ? `: the pair of steps ${q[2]} and ${q[3]}` : '');
    s += `<path d="M${vs.map(p => X(p).toFixed(1) + ',' + Y(p).toFixed(1)).join(' L')} Z" fill="${C(pc[q[1]])}" fill-opacity="0.28" stroke="${C(pc[q[1]])}" stroke-width="1" data-tip="${esc(tipx)}"/>`; });
  const dbl = new Set(pl.doubled.map(d => d[0].join(',') + '|' + d[1]));
  pl.steps.forEach((st, i) => { const a = f(pl.verts[i]), b = f(pl.verts[i + 1]), isd = dbl.has(st[0].join(',') + '|' + st[1]);
    const side = Math.floor(i / 3), col = [C(1), C(2), C(1), C(2)][side];
    s += `<line x1="${X(a).toFixed(1)}" y1="${Y(a).toFixed(1)}" x2="${X(b).toFixed(1)}" y2="${Y(b).toFixed(1)}" stroke="${col}" stroke-width="2.6"${isd ? ' stroke-dasharray="5 3"' : ''} marker-end="url(#ar5)" data-tip="step ${i}: link (${st[0].join(', ')}) in direction ${st[1]}, ${st[2] ? 'forwards' : 'backwards'}${isd ? '; this link is walked twice' : ''}"/>`;
    const mx = (X(a) + X(b)) / 2, my = (Y(a) + Y(b)) / 2; s += `<text x="${mx.toFixed(1) + 0}" y="${(my - 5).toFixed(1)}" class="ink" style="font-size:10.5px">${i}</text>`; });
  const o = f([0, 0, 0, 0]); s += `<circle cx="${X(o)}" cy="${Y(o)}" r="4" fill="var(--ink)"/><text x="${X(o) + 6}" y="${Y(o) + 14}">origin</text>`;
  const ax = [W - 70, H - 26]; [0, 1, 2, 3].forEach(i => { const p = f(E4[i]); s += `<line x1="${ax[0]}" y1="${ax[1]}" x2="${ax[0] + p[0] * 22}" y2="${ax[1] - p[1] * 22}" stroke="var(--muted)" stroke-width="1.3" marker-end="url(#ar5)"/><text x="${ax[0] + p[0] * 30}" y="${ax[1] - p[1] * 30 + 4}" text-anchor="middle">e${i}</text>`; });
  $('c5a').innerHTML = svgWrap(W, H.toFixed(0), s, 'The staircase loop of the coarse plaquette and seven plaquettes');
  $('lg5').innerHTML = '<span style="color:var(--c1)"><i class="ln"></i>sides a, −a (steps 0–2, 6–8)</span><span style="color:var(--c2)"><i class="ln"></i>sides b, −b (steps 3–5, 9–11)</span>'
    + [0, 1, 2, 3, 4, 5].map(c => `<span style="color:${C(pc[c])}"><i></i>plane (${pl.planes_of[c].join(', ')})</span>`).join('');
  // the 144 pairs
  const G = 22, W2 = 12 * G + 60, H2 = 12 * G + 50; let g = '';
  const bl = new Map(pl.blocked.map(b => [b[0] * 12 + b[1], b]));
  for (let i = 0; i < 12; i++) for (let j = 0; j < 12; j++){ const x = 40 + j * G, y = 20 + i * G, b = bl.get(i * 12 + j);
    const par = i < 3 && j >= 3 && j < 6 && pl.steps[i][1] === pl.steps[j][1];
    g += `<rect x="${x}" y="${y}" width="${G - 2}" height="${G - 2}" rx="3" fill="${b ? C(pc[b[3]]) : 'var(--soft)'}" fill-opacity="${b ? 0.75 : 1}" stroke="${par ? 'var(--ink)' : 'none'}" stroke-width="1.6" data-tip="${esc(b ? `pair (${i}, ${j}): plaquette at (${b[2].join(', ')}) in the plane (${pl.planes_of[b[3]].join(', ')})` : par ? `pair (${i}, ${j}): along a common axis, spans nothing` : `pair (${i}, ${j}): not a plaquette`)}"/>`; }
  for (let i = 0; i < 12; i++){ g += `<text x="${32}" y="${20 + i * G + 15}" text-anchor="end">${i}</text><text x="${40 + i * G + 10}" y="${14}" text-anchor="middle">${i}</text>`; }
  g += `<text x="${40 + 6 * G}" y="${H2 - 8}" text-anchor="middle">column: step j; row: step i</text>`;
  $('c5b').innerHTML = svgWrap(W2, H2, g, 'The 144 ordered pairs of steps');
  const sum = pl.area.reduce((s, v) => s + Math.abs(v), 0);
  $('st5').innerHTML = stat(pl.steps.length, 'steps of the staircase loop') + stat(pl.loop_links, 'links of coarseLoop') + stat(pl.doubled.length ? pl.doubled.length : 'none', 'links walked twice')
    + stat(pl.blocked.length, 'pairs that span a plaquette') + stat(144 - pl.blocked.length, 'pairs that do not') + stat('(' + pl.a.join(', ') + ')', 'side a = (1 + i + j) e_μ')
    + stat('(' + pl.b.join(', ') + ')', 'side b = (1 + i + j) e_ν') + stat('[' + pl.area.join(', ') + ']', 'a ∧ b in the six planes') + stat(sum, 'Σ |a ∧ b|')
    + stat(pl.nsmallest === null ? '—' : pl.nsmallest, 'smallest closed sets (script, not Lean)');
  document.querySelectorAll('#pbtn .btn').forEach(b => b.classList.toggle('on', +b.dataset.k === PK));
  $('srf').classList.toggle('on', SURF === 'surface'); $('svn').classList.toggle('on', SURF === 'seven');
}
function drawSeventh(){
  const M = +$('bm').value; $('bmv').textContent = fmt(M, 3);
  const lc = F => Math.log10(2) + F * Math.log10(1 + M / 2 * Math.exp(M / 2)) + F * M / 2 / Math.LN10;
  const ser = [10, 100, 1000].map((F, i) => { const p = []; for (let e = -12; e <= 0; e += 0.1) p.push([Math.pow(10, e), lc(F) + 7 * e]); return {pts: p, line: true, color: C(i + 1)}; });
  const ymax = lc(1000) + 5, ymin = lc(10) - 84 - 5;
  plot($('c5c'), {w: 1100, h: 300, x: {min: 1e-12, max: 1, log: true, label: '|s|'}, y: {min: ymin, max: ymax, label: 'log₁₀ of the bound'}, series: ser,
    hlines: [{y: 0, label: 'bound = 1', color: 'var(--muted)'}]});
}

// ------------------------------------------------------------------------------------------- 6 · classes and walks
// eigenvalues of a symmetric matrix (cyclic Jacobi)
function jacobi(A0){ const n = A0.length, A = A0.map(r => r.slice());
  for (let sweep = 0; sweep < 100; sweep++){ let off = 0; for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) off += A[i][j] * A[i][j]; if (off < 1e-22) break;
    for (let p = 0; p < n; p++) for (let q = p + 1; q < n; q++){ if (Math.abs(A[p][q]) < 1e-300) continue;
      const th = (A[q][q] - A[p][p]) / (2 * A[p][q]), t = Math.sign(th || 1) / (Math.abs(th) + Math.sqrt(th * th + 1)), c = 1 / Math.sqrt(t * t + 1), s = t * c;
      for (let k = 0; k < n; k++){ const akp = A[k][p], akq = A[k][q]; A[k][p] = c * akp - s * akq; A[k][q] = s * akp + c * akq; }
      for (let k = 0; k < n; k++){ const apk = A[p][k], aqk = A[q][k]; A[p][k] = c * apk - s * aqk; A[q][k] = s * apk + c * aqk; } } }
  return A.map((r, i) => r[i]).sort((a, b) => b - a); }
const symOf = (B, m) => B.map((r, i) => r.map((v, j) => v * Math.sqrt(m[i] / m[j])));
let FK = (D.fam.find(f => f.key === '23') || D.fam[0] || {}).key;
function famSpec(f){ const ev = jacobi(symOf(f.B, f.m)), off = ev.slice(1), lam = Math.max(...off.map(Math.abs)); return {ev, off, lam}; }
function drawClasses(){
  const f = D.fam.find(x => x.key === FK); if (!f) return;
  const n = f.B.length, q = f.q, sp = famSpec(f), W = 560, H = 380, cx = W / 2, cy = H / 2 + 6, R = n <= 3 ? 110 : 150;
  const pos = i => [cx + R * Math.cos(2 * Math.PI * i / n - Math.PI / 2), cy + R * Math.sin(2 * Math.PI * i / n - Math.PI / 2)];
  const mt = f.m.reduce((a, b) => a + b, 0); let s = '';
  for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) if (f.B[i][j] || f.B[j][i]){ const a = pos(i), b = pos(j);
    s += `<line x1="${a[0]}" y1="${a[1]}" x2="${b[0]}" y2="${b[1]}" stroke="${C(1)}" stroke-width="${1 + f.B[i][j]}" opacity="0.6" data-tip="count ${i}→${j} = ${f.B[i][j]}, count ${j}→${i} = ${f.B[j][i]}"/>`;
    if (n <= 3) s += `<text x="${(a[0] + b[0]) / 2 + 6}" y="${(a[1] + b[1]) / 2 - 4}" class="ink">${f.B[i][j]} / ${f.B[j][i]}</text>`; }
  for (let i = 0; i < n; i++){ const a = pos(i), rr = 7 + 16 * Math.sqrt(f.m[i] / Math.max(...f.m)), ox = (a[0] - cx) / R, oy = (a[1] - cy) / R;
    if (f.B[i][i]) s += `<circle cx="${a[0] + ox * (rr + 9)}" cy="${a[1] + oy * (rr + 9)}" r="9" fill="none" stroke="${C(3)}" stroke-width="${1 + f.B[i][i]}" data-tip="count ${i}→${i} = ${f.B[i][i]}"/>`;
    s += `<circle cx="${a[0]}" cy="${a[1]}" r="${rr}" fill="var(--panel)" stroke="var(--ink)" stroke-width="1.4" data-tip="class ${i}: mass ${f.m[i]}"/><text x="${a[0]}" y="${a[1] + 4}" text-anchor="middle" class="ink">${i}</text>`;
    if (n <= 3) s += `<text x="${a[0] + ox * (rr + 30)}" y="${a[1] + oy * (rr + 30) + 4}" text-anchor="middle">mass ${f.m[i]}${f.B[i][i] ? ', loop ' + f.B[i][i] : ''}</text>`; }
  s += `<text x="10" y="18">${esc(f.label)}: ${n} classes, total mass ${mt}, ${q + 1} half-steps from each</text>`;
  $('c6a').innerHTML = svgWrap(W, H, s, 'The class graph');
  const t2 = 2 * Math.sqrt(q), marks = sp.ev.map((v, i) => ({x: v, y: i === 0 ? 1 : 0.5, label: i === 0 ? 'q + 1 = ' + fmt(v, 4) : '', color: i === 0 ? C(3) : C(1)}));
  const extra = f.key === '23' ? [{x: (-1 + Math.sqrt(5)) / 2, y: 0.8, label: '(−1 + √5)/2', color: C(5)}, {x: (-1 - Math.sqrt(5)) / 2, y: 0.8, label: '(−1 − √5)/2', color: C(5)}] : [];
  plot($('c6b'), {h: 260, x: {min: -(q + 1.5), max: q + 1.5, label: 'eigenvalue of the table'}, y: {min: 0, max: 1.3, label: '', ticks: []},
    xbands: [{x0: -t2, x1: t2, label: '[−2√q, 2√q]'}], marks: marks.concat(extra), series: sp.ev.map(v => ({pts: [[v, 0], [v, 0.45]], line: true, color: C(1), w: 2}))});
  const rate = (sp.lam / (q + 1)) ** 2, kap = 4 * q / (q + 1) ** 2;
  $('st6').innerHTML = stat(q, 'norm q') + stat(n, 'classes') + stat(fmt(sp.lam, 5), 'largest |λ| off the constants') + stat(fmt(t2, 5), '2√q')
    + stat(fmt(rate, 4), 'walk rate (λ/(q + 1))²') + stat(fmt(kap, 4), 'κ = 4q/(q + 1)², from the bound') + stat(fmt((Math.sqrt(q) - 1) ** 2 / (q + 1), 4), 'stiffness (√q − 1)²/(q + 1)')
    + stat(esc(f.src), 'parsed from YMGap/' + f.module + '.lean');
  if (f.key === '23'){ const B = f.B, G2 = B.map((r, i) => r.map((_, j) => B[i].reduce((s, v, k) => s + v * B[k][j], 0) + B[i][j]));
    const ok = G2.every((r, i) => r.every((v, j) => v === (i === j ? 1 : 0) + f.m[j]));
    $('gold').innerHTML = `<div class="eq">B₂(23)² + B₂(23), computed here from the parsed table:  ${G2.map(r => '[' + r.join(' ') + ']').join(' ')}
1 + 𝟙mᵀ with m = (${f.m.join(', ')}):                     ${f.m.map((_, i) => '[' + f.m.map((v, j) => v + (i === j ? 1 : 0)).join(' ') + ']').join(' ')}   ${ok ? 'equal (brandt23_golden)' : 'NOT equal'}
off the constants: λ² + λ = 1, λ = (−1 ± √5)/2, walk rate ((1 + √5)/6)² = (3 + √5)/18 = ${fmt((3 + Math.sqrt(5)) / 18, 6)} against 8/9 = ${fmt(8 / 9, 6)}</div>`; } else $('gold').innerHTML = '';
  document.querySelectorAll('#fbtn .btn').forEach(b => b.classList.toggle('on', b.dataset.f === FK));
}
function drawConstants(){
  const A = [], B = [], Cc = []; for (let q = 1; q <= 13.001; q += 0.05){ A.push([q, 4 * q / (q + 1) ** 2]); B.push([q, 2 * Math.sqrt(q) / (q + 1)]); Cc.push([q, (Math.sqrt(q) - 1) ** 2 / (q + 1)]); }
  const marks = D.fam.map(f => { const sp = famSpec(f); return {x: f.q + (f.key.startsWith('167') ? 0.12 : f.key === '23' ? -0.12 : 0), y: (sp.lam / (f.q + 1)) ** 2, label: f.key.replace('b', '') , color: C(2)}; });
  plot($('c6c'), {x: {min: 1, max: 13, label: 'norm q'}, y: {min: 0, max: 1.05, label: ''}, series: [{pts: A, line: true, color: C(1)}, {pts: B, line: true, color: C(3)}, {pts: Cc, line: true, color: C(4)}], marks});
  const f2 = D.fam.find(f => f.key === '167'), f3 = D.fam.find(f => f.key === '167b');
  if (!f2 || !f3){ $('c6d').innerHTML = '<p class="note">The two tables at 167 did not parse.</p>'; return; }
  const S = symOf(f2.B, f2.m).map((r, i) => r.map((v, j) => v + symOf(f3.B, f3.m)[i][j])), ev = jacobi(S), cons = ev[0];
  const ser = ev.map((l, i) => ({pts: [[0, 1], [0.3, 1 - 0.3 * l]], line: true, color: i === 0 ? C(2) : C(1), w: i === 0 ? 2.4 : 1.2}));
  const lb = 2 * Math.sqrt(2) + 2 * Math.sqrt(3); ser.push({pts: [[0, 1], [0.3, 1 - 0.3 * lb]], line: true, color: 'var(--muted)', dash: true});
  plot($('c6d'), {x: {min: 0, max: 0.3, label: 'hopping z'}, y: {min: -1.2, max: 1.05, label: '1 − z λ'}, series: ser,
    vlines: [{x: 1 / 7, label: 'z = 1/7', color: C(2)}], hlines: [{y: 0, label: '', color: 'var(--muted)'}, {y: ((Math.SQRT2 - 1) ** 2 + (Math.sqrt(3) - 1) ** 2) / 7, label: '((√2 − 1)² + (√3 − 1)²)/7', color: C(3)}],
    marks: [{x: 1 / cons, y: 0, label: 'constants: λ = ' + fmt(cons, 4), color: C(2)}]});
}
function drawSplit(){
  const w = +$('wi').value; $('wiv').textContent = fmt(w, 3);
  const f = D.fam.find(x => x.key === FK) || D.fam[0], kap = 4 * f.q / (f.q + 1) ** 2, A = [], B = [], T = [];
  for (let k = 0; k <= 30; k++){ A.push([k, (1 - w) * Math.pow(kap, k)]); B.push([k, w]); T.push([k, (1 - w) * Math.pow(kap, k) + w]); }
  plot($('c6e'), {w: 1100, h: 260, x: {min: 0, max: 30, label: 'half-steps k (κ of the family chosen above: ' + fmt(kap, 4) + ')'}, y: {min: 0, max: 1.05, label: 'share of the total variance'},
    series: [{pts: A, line: true, color: C(1)}, {pts: B, line: true, color: C(5)}, {pts: T, line: true, color: 'var(--ink)'}]});
}

// --------------------------------------------------------------------------------------------------- 7 · two clocks
let QC = 2;
function drawClocks(){
  const el = +$('el').value, c = +$('cc').value, b = +$('bb').value; $('elv').textContent = fmt(el, 4); $('ccv').textContent = fmt(c, 3); $('bbv').textContent = b;
  const kap = 4 * QC / (QC + 1) ** 2, rho = Math.max(kap, el * el), D0 = -Math.log(Math.max(rho, 0.5)) / 2, ex = D0 / Math.log(b);
  const A = [], B = [], A2 = [], B2 = [];
  for (let e = 0; e <= 4.0001; e += 0.02){ const r = Math.pow(10, e); A.push([r, Math.exp(-D0 * c * r)]); B.push([r, Math.exp(D0) * Math.pow(r, -ex)]); }
  for (let r = 1; r <= 60.0001; r += 0.25){ A2.push([r, Math.exp(-D0 * c * r)]); B2.push([r, Math.exp(D0) * Math.pow(r, -ex)]); }
  plot($('c7a'), {x: {min: 1, max: 1e4, log: true, label: 'distance r'}, y: {min: 1e-12, max: 3, log: true, label: 'bound on the pair'}, series: [{pts: A, line: true, color: C(1)}, {pts: B, line: true, color: C(2)}]});
  plot($('c7b'), {x: {min: 1, max: 60, label: 'distance r'}, y: {min: 1e-12, max: 3, log: true, label: 'bound on the pair'}, series: [{pts: A2, line: true, color: C(1)}, {pts: B2, line: true, color: C(2)}]});
  $('st7').innerHTML = stat(fmt(kap, 4), 'κ = 4q/(q + 1)²') + stat(fmt(el * el, 4), 'ℓ²') + stat(fmt(rho, 4), 'ρ = max(κ, ℓ²)') + stat(fmt(D0, 4), 'Δ₀ = −½ log max(ρ, ½)')
    + stat(fmt(ex, 4), 'power on the log clock, Δ₀/log b') + stat(fmt(D0 * c, 4), 'rate on the linear clock, Δ₀c');
  document.querySelectorAll('[data-q]').forEach(x => x.classList.toggle('on', +x.dataset.q === QC));
}

// ------------------------------------------------------------------------------------------------------- wiring
$('ga').addEventListener('input', drawGauss);
['z1', 'ln', 'lk'].forEach(id => $(id).addEventListener('input', drawLetters));
['l', 'r', 't', 'a0', 'sc', 'sd'].forEach(id => $(id).addEventListener('input', drawRect));
$('pbtn').innerHTML = D.planes.map(p => `<button class="btn" data-k="${p.k}">(${p.plane.join(', ')})</button>`).join('');
document.querySelectorAll('#pbtn .btn').forEach(b => b.addEventListener('click', () => { PK = +b.dataset.k; drawLoop(); }));
$('srf').addEventListener('click', () => { SURF = 'surface'; drawLoop(); }); $('svn').addEventListener('click', () => { SURF = 'seven'; drawLoop(); });
['pa', 'pt'].forEach(id => $(id).addEventListener('input', drawLoop));
$('bm').addEventListener('input', drawSeventh);
$('fbtn').innerHTML = D.fam.map(f => `<button class="btn" data-f="${f.key}">${esc(f.label)}</button>`).join('');
document.querySelectorAll('#fbtn .btn').forEach(b => b.addEventListener('click', () => { FK = b.dataset.f; drawClasses(); drawSplit(); }));
$('wi').addEventListener('input', drawSplit);
['el', 'cc', 'bb'].forEach(id => $(id).addEventListener('input', drawClocks));
document.querySelectorAll('[data-q]').forEach(x => x.addEventListener('click', () => { QC = +x.dataset.q; drawClocks(); }));
if (D.planes.length) PK = D.planes[0].k;
drawGauss(); drawLetters(); drawRect(); drawLoop(); drawSeventh(); drawClasses(); drawConstants(); drawSplit(); drawClocks();
'''
    anchors = [('rows', '1 · The two rows'), ('gauss', "2 · Gauss's law"), ('letters', '3 · Letters'),
               ('centre', '4 · Centre and loops'), ('words', '5 · Words'), ('classes', '6 · Classes'),
               ('clocks', '7 · Two clocks'), ('not', '8 · What is not here')]
    foot = V.footer('The pictures are computed in the browser (float64) from the formulas of the Lean statements named '
                    'beside them, or from tables and definitions read from the Lean source when this page was '
                    'written: pictures of the definitions, not receipts and not statuses. Statements of the modules '
                    'that are on disk and not in the Lean reading are shown with their source text and the badge '
                    '"not in the Lean reading".')
    page = V.page('holonomy.html', 'ym_gap · holonomy and classes', anchors, body, foot, blob, script)
    V.write('holonomy.html', page)
    if problems:
        print('planes not drawn:', problems)
    if bad_fam:
        print('families not drawn:', bad_fam)
    unresolved = sorted(set(re.findall(r'<span class="mono">([^<]+)</span> <span class="badge v-inc">not in the Lean reading', page)))
    print(f'"not in the Lean reading": {page.count("not in the Lean reading of")} badges, {len(unresolved)} names')
    for n in unresolved:
        print('  ', n)


if __name__ == '__main__':
    main()
