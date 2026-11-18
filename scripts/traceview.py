#!/usr/bin/env python3
"""scripts/traceview.py — write dag/viewer/trace.html: the trace route, as the Lean states it.

The trace route bounds the ratio of the second eigenvalue of the transfer step to the first, uniformly in the
volume, through partition functions alone. Drawn here, each from the formula of a named Lean statement:

1. the trace `Z(n) = Σ λᵢⁿ` and its doubling defect `p(n) = 2 log Z(n) − log Z(2n)` (`TraceConcentration`,
   `TraceCountable`, `WindingCopies`);
2. the even and the odd trace of two copies, `Z(n)² = E + O`, `Z(2n) = E − O`, `O/E = tanh(p/2)` (`EvenOddTrace`);
3. the recursion `δ ↦ 4^{d+1} δ²` below `θ_d = 4^{−(d+3)}` and the gap it gives (`TraceDoubling`,
   `TraceDoublingFour`, `TraceFamily`, `SliceDoubling`);
4. the time direction alone, inputs (a) shape and (b) size (`OpeningTrace`, `OpeningTraceWilson`, `OpeningGrowth`,
   `OpeningSize`), with the runs `scratch_opening_growth/`, `scratch_opening_size/`, `scratch_opening_trace/`;
5. their odd blocks and the winding bound `p(bN) ≤ 2(p e^p)^b` (`BlockRoute`; `KerrOrbits` part 3);
6. the laboratory `scratch_small_torus/RESULTS.md`, as written, with its numbers charted from its files;
7. the doors of the route and the statements they assume (`TimeDefectRoute`, `TransferTrace`, `HolonomyTrace`), as a
   diagram computed from `dag/statements.jsonl`;
8. what is not here, from the modules' own passages.

Every picture is computed in the browser (float64) from the formula of a named Lean statement: a picture, not a
receipt and not a status. Every status is read from Lean's output through scripts/viewlib.py. Every number of a run
is read from the run's files when this script runs. Rows of PLAN.md and passages of module docstrings are shown as
written. Helpers of this script only (not in viewlib): `plan_row`, `row_html`, `not_here`, `md_parts`, the parsers
`read_*`, and `diagram`. Run from the ym_gap folder with /usr/bin/python3 (standard library only)."""
import html
import json
import re

import viewlib as V


# ------------------------------------------------------------------------------------------------ record helpers
def plan_text(start, stop):
    """PLAN.md from the first line starting with `start` to the next starting with `stop` (as written)."""
    with open(V.P('PLAN.md'), encoding='utf-8') as f:
        text = f.read()
    i = text.find(start)
    if i < 0:
        return ''
    j = text.find(stop, i + len(start))
    return text[i:j if j > 0 else len(text)]


def plan_row(text, first_header, key):
    """One row of the first table of `text` whose first header cell is `first_header`: (header, row)."""
    rows = V.table_of(text, first_header)
    for r in rows[1:]:
        if r and r[0].startswith(key):
            return rows[0], r
    return (rows[0] if rows else None), None


def row_html(head, row, src):
    if not row:
        return f'<p class="note">The row was not found in {html.escape(src)}.</p>'
    return ('<div class="tbl"><table><tbody>'
            + ''.join(f'<tr><th style="width:150px">{V.inline(h) or "&nbsp;"}</th><td>{V.inline(c)}</td></tr>'
                      for h, c in zip(head, row))
            + '</tbody></table></div>')


def row_fold(title, head, row, src, op=False):
    return (f'<details class="wr"{" open" if op else ""}><summary>{title}</summary>{row_html(head, row, src)}</details>')


def not_here(module, starts):
    for d in V.module_doc(module):
        if d['plain'].startswith(starts):
            return f'<details class="wr"><summary><code>YMGap/{module}.lean</code>: {d["h"]}</summary>{d["html"]}</details>'
    return f'<p class="note">No section "{html.escape(starts)}" in the docstring of YMGap/{module}.lean.</p>'


def doc_fold(module, starts, op=False):
    for d in V.module_doc(module):
        if d['plain'].startswith(starts):
            h = d['h'] or 'header'
            return (f'<details class="wr"{" open" if op else ""}><summary><code>YMGap/{module}.lean</code>: {h}'
                    f'</summary>{d["html"]}</details>')
    return f'<p class="note">No section "{html.escape(starts)}" in the docstring of YMGap/{module}.lean.</p>'


def md_parts(path):
    """A markdown file with `# ` parts each cut at `## `: [(part title, [(heading, html)])], as written."""
    with open(V.P(*path), encoding='utf-8') as f:
        text = f.read()
    out = []
    for part in re.split(r'^# ', text, flags=re.M)[1:]:
        title, _, body = part.partition('\n')
        head, *secs = re.split(r'^## ', body, flags=re.M)
        items = [('', V.block(head))] if head.strip() else []
        for s in secs:
            h, _, b = s.partition('\n')
            items.append((V.inline(h.strip()), V.block(b)))
        out.append((V.inline(title.strip()), items))
    return out


# ---------------------------------------------------------------------------------------------------- the runs
NUM = r'[-+]?(?:\d+\.?\d*|\.\d+)(?:e[-+]?\d+)?'


def read_text(*path):
    with open(V.P(*path), encoding='utf-8') as f:
        return f.read()


def read_opening_growth():
    """scratch_opening_growth/_out_opening_growth.txt. Part A columns (from the script's header): (N0,n0) | D(N0,n0) |
    c = max_k g_k (and c/2) | growth route 4max(1,c)D0 | K = max_k q_k | square route max(4,K)D0 | kmax."""
    t = read_text('scratch_opening_growth', '_out_opening_growth.txt')
    partA = t.split('Part A:')[1].split('Part B:')[0]
    rows, beta = {}, None
    rx = re.compile(r'^\s*\(\s*(\d+),\s*(\d+)\)\s*\|\s*(' + NUM + r')\s*\|\s*c=(' + NUM + r')\s*\((' + NUM + r')\)\s*\|\s*('
                    + NUM + r')\s*(OK)?\s*\|\s*K=(' + NUM + r')\s*\|\s*(' + NUM + r')\s*(OK)?\s*\|\s*(\d+)\s*$')
    for line in partA.split('\n'):
        m = re.match(r'^\s*beta = (' + NUM + r')\s*$', line)
        if m:
            beta = m.group(1)
            rows[beta] = []
            continue
        m = rx.match(line)
        if m and beta is not None:
            g = m.groups()
            rows[beta].append({'box': [int(g[0]), int(g[1])], 'D0': float(g[2]), 'c': float(g[3]), 'gv': float(g[5]),
                               'okg': bool(g[6]), 'K': float(g[7]), 'sv': float(g[8]), 'oks': bool(g[9]), 'kmax': int(g[10])})
    summ = re.search(r'boxes where the route value is < 1:[^\n]*', partA)
    seqs = []
    for m in re.finditer(r'beta (' + NUM + r') \(N0,n0\)=\((\d+),(\d+)\): D = ([^\n]*)\n\s*g = ([^;]*);\s*q = ([^\n]*)', partA):
        f = lambda s: [float(x) for x in re.findall(NUM, s)]
        seqs.append({'beta': m.group(1), 'box': [int(m.group(2)), int(m.group(3))], 'D': f(m.group(4)),
                     'g': f(m.group(5)), 'q': f(m.group(6))})
    partC = []
    for m in re.finditer(r'beta (' + NUM + r'): D\(1,2x2\)=(' + NUM + r')\s+g_0=(' + NUM + r')\s+q_0=(' + NUM
                         + r')\s+growth (' + NUM + r')\s+square (' + NUM + r')', t.split('Part C:')[1]):
        partC.append([float(x) for x in m.groups()])
    partB = re.findall(r'd=(\d) m=(' + NUM + r'): max over .*? = (' + NUM + r') at', t)
    return {'rows': rows, 'summary': summ.group(0) if summ else '', 'seqs': seqs, 'partC': partC,
            'partB': [[int(a), float(b), float(c)] for a, b, c in partB]}


def read_transverse():
    """scratch_opening_trace/_out_transverse_growth.txt. Part 1: Z2 ratio D(N,4x4)/D(N,2x2) at N = 1, 2 and the time
    defect at (2, 2x2); Part 2: 2D Ising, max over N ≤ 32 of D(N,2w)/(2D(N,w)) for w = 2..6; Part 3: the same ratio
    along N = t·w, with D(N,w)."""
    t = read_text('scratch_opening_trace', '_out_transverse_growth.txt')
    p1 = [[float(a), float(b), float(c), float(d)] for a, b, c, d in re.findall(
        r'beta (' + NUM + r'): N=1 (' + NUM + r')\s+N=2 (' + NUM + r')\s+time defect at the box [^:]*: (' + NUM + r')', t)]
    p2 = {}
    for line in t.split('Part 2:')[1].split('Part 3:')[0].split('\n'):
        m = re.match(r'^\s*beta (' + NUM + r'): (.*)$', line)
        if m:
            p2[m.group(1)] = [[int(w), float(r), int(n)] for w, r, n in
                              re.findall(r'w=(\d+)->\d+: (' + NUM + r') \(N=(\d+)\)', m.group(2))]
    p3 = {}
    for line in t.split('Part 3:')[1].split('\n'):
        m = re.match(r'^\s*beta (' + NUM + r') t=(\d+): (.*)$', line)
        if m:
            p3.setdefault(m.group(2), {})[m.group(1)] = [[int(w), float(r), float(d)] for w, r, d in
                                                          re.findall(r'w=(\d+): (' + NUM + r') \[D=(' + NUM + r')\]', m.group(3))]
    return {'p1': p1, 'p2': p2, 'p3': p3}


def read_tall():
    """scratch_opening_size/_out/tall_box_z2.json: per β the all-sector ratios λ₂/λ₁ at sides 2, 3, 4 (r2, r3, r4),
    the time defects p(N; side) at N = 1, 2, 4, …, the smallest N₀ with p(N₀) ≤ 1/32 per side (N0_32), the first
    step of (a) q(N₀) = p(2N₀; 4)/p(2N₀; 2) with its tail bound (q), the N₀ ≤ 2000 where both hold
    (both_first_step), and the proved-formula period at side 2 (N0_proved_side2)."""
    with open(V.P('scratch_opening_size', '_out', 'tall_box_z2.json'), encoding='utf-8') as f:
        d = json.load(f)
    out = []
    for r in d:
        out.append({'beta': float(r['beta']), 'r': [r['r2'], r['r3'], r['r4']], 'N': [int(x) for x in r['N']],
                    'p': [r['p2'], r['p3'], r['p4']], 'N0': [r['N0_32'].get(k) for k in ('2', '3', '4')],
                    'q': [[int(a), b] for a, b, _ in r['q'] if b == b], 'both': r['both_first_step'],
                    'proved': float(r['N0_proved_side2'])})
    return out


def read_small_torus():
    """scratch_small_torus/_out/doubling_defect_z2.json (Δ₃(2), r₀(4×4), ξ, the time defects p(n) on 2×2, 3×3, 4×4
    at n = 1, 2, 4) and the first table of RESULTS.md (the no-flux ratio r₀ against the slice)."""
    with open(V.P('scratch_small_torus', '_out', 'doubling_defect_z2.json'), encoding='utf-8') as f:
        d = json.load(f)
    rows = [{'beta': r['beta'], 'delta3': r['delta3'], 'r0': r['r0_44'], 'xi': r['xi'],
             'p': [r['p22'], r['p33'], r['p44']]} for r in d['rows']]
    tab = V.table_of(read_text('scratch_small_torus', 'RESULTS.md'), 'β')
    r0 = {'sides': tab[0][1:], 'rows': [[float(r[0])] + [float(x) for x in r[1:]] for r in tab[1:]]} if tab else {}
    return {'rows': rows, 'checks': d.get('checks_pass'), 'r0': r0}


# ------------------------------------------------------------------------------------------------- the diagram
def status_color(name):
    full = V.resolve(name)
    if full is None:
        return 'var(--muted)', 'not in the Lean reading', True
    kind, lab, cls = V.status_of(full)
    return ({'b-open': 'var(--open)', 'b-sealed': 'var(--sealed)', 'b-live': 'var(--live)', 'b-hyp': 'var(--equiv)'}
            .get(cls, 'var(--muted)'), lab, False)


def diagram(nodes, extra_edges):
    """An SVG of the statements `nodes` ({name: (x, y, label)}) with the edges read from dag/statements.jsonl
    (`implies`: from, to, the theorem, and the second statement it needs), each node coloured by its computed status.
    `extra_edges` are edges for names not in the reading, drawn dashed and grey."""
    L = V.lean()
    full = {n: V.resolve(n) for n in nodes}
    back = {f: n for n, f in full.items() if f}
    edges = {}
    for n, f in full.items():
        if not f or f not in L['S']:
            continue
        for e in L['S'][f].get('implies', []):
            if e['to'] in back:
                key = (n, back[e['to']])
                edges.setdefault(key, []).append((V.short(e['by']), [V.short(w) for w in e['with']]))
    W, H, bw, bh = 1120, 560, 210, 46
    s = ['<defs><marker id="ar" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto">'
         '<path d="M0,0L10,5L0,10z" fill="var(--muted)"/></marker></defs>']

    def anchor(a, b):
        (x1, y1, _), (x2, y2, _) = nodes[a], nodes[b]
        if x2 >= x1 + bw:
            return x1 + bw, y1 + bh / 2, x2, y2 + bh / 2, 'h'
        if x2 + bw <= x1:
            return x1, y1 + bh / 2, x2 + bw, y2 + bh / 2, 'h'
        if y2 > y1:
            return x1 + bw / 2, y1 + bh, x2 + bw / 2, y2, 'v'
        return x1 + bw / 2, y1, x2 + bw / 2, y2 + bh, 'v'

    def curve(a, b):
        sx, sy, tx, ty, o = anchor(a, b)
        if o == 'h':
            mx = (sx + tx) / 2
            return f'M{sx:.0f},{sy:.0f} C{mx:.0f},{sy:.0f} {mx:.0f},{ty:.0f} {tx:.0f},{ty:.0f}'
        return f'M{sx:.0f},{sy:.0f} L{tx:.0f},{ty:.0f}'

    for (a, b), lst in edges.items():
        tipx = html.escape('; '.join(by + (' (with ' + ', '.join(w) + ')' if w else '') for by, w in lst))
        s.append(f'<path d="{curve(a, b)}" fill="none" '
                 f'stroke="var(--muted)" stroke-width="1.3" marker-end="url(#ar)" data-tip="{tipx}"/>')
    for a, b, lab in extra_edges:
        s.append(f'<path d="{curve(a, b)}" fill="none" '
                 f'stroke="var(--line)" stroke-width="1.3" stroke-dasharray="4 4" marker-end="url(#ar)" data-tip="{html.escape(lab)}"/>')
    for n, (x, y, lab) in nodes.items():
        col, st, absent = status_color(n)
        dash = ' stroke-dasharray="5 4"' if absent else ''
        tipn = html.escape(f'{V.short(full[n]) if full[n] else n}: {st}')
        s.append(f'<g data-tip="{tipn}"><rect x="{x}" y="{y}" width="{bw}" height="{bh}" rx="9" fill="var(--panel)" '
                 f'stroke="{col}" stroke-width="2"{dash}/>'
                 f'<text class="ink" x="{x + 10}" y="{y + 19}" style="font-family:var(--mono);font-size:11.5px">'
                 f'{html.escape(n.split(".")[-1])}</text>'
                 f'<text x="{x + 10}" y="{y + 36}" fill="{col}" style="font-size:11px">{html.escape(lab)} · {html.escape(st)}</text></g>')
    return (f'<svg class="pic" viewBox="0 0 {W} {H}" role="img" aria-label="The statements of the trace route and the '
            f'theorems between them">{"".join(s)}</svg>')


# ------------------------------------------------------------------------------------------------------- page
def main():
    TC, EO, TD, T4, OT, OW, OG, OS, BR, TR = ('TraceConcentration.Spectrum.', 'EvenOddTrace.', 'TraceDoubling.',
                                              'TraceDoublingFour.', 'OpeningTrace.', 'OpeningTraceWilson.',
                                              'OpeningGrowth.', 'OpeningSize.', 'BlockRoute.', 'TimeDefectRoute.')
    route = V.section_of(('PLAN.md',), '1. The route this plan puts first')
    th, t8 = plan_row(route['text'] if route else '', '#', 'T8')
    evenodd = V.section_of(('PLAN.md',), 'The even and the odd trace', level=3)
    lineA = plan_text('**Line A: partition functions.**', '**Line B:')
    facts = plan_text('### Facts still to settle', '### The order')
    rowsA = {k: plan_row(lineA, '', k) for k in ('A1', 'A2', 'A3', 'A4′', 'A4″', 'A4‴', 'A4ᵇ', 'A5', 'lab')}
    f4h, f4 = plan_row(facts, '', 'F4')
    rows_A = lambda keys, op=(): ''.join(row_fold(f'PLAN.md, Line A, row {k}', *rowsA[k], 'PLAN.md "Line A"', k in op) for k in keys)

    og, tg, tb, st = read_opening_growth(), read_transverse(), read_tall(), read_small_torus()
    parts = md_parts(('scratch_small_torus', 'RESULTS.md'))
    lab_html = ''.join(
        f'<details class="wr"{" open" if k == 1 else ""}><summary>RESULTS.md: {t}</summary>'
        + ''.join((f'<h4>{h}</h4>' if h else '') + b for h, b in items) + '</details>'
        for k, (t, items) in enumerate(parts))

    D = TR
    nodes = {
        D + 'FamilyTimeDefect': (10, 40, 'inputs (a), (b) along the family'),
        BR + 'FamilyBlockDefect': (10, 130, '(a), (b) along their blocks'),
        D + 'FamilyDominated': (10, 220, 'I1: a confined holonomy integral'),
        'FamilyQuadPoincare': (10, 310, 'Poincaré on quadrature matrices'),
        D + 'FamilySliceGapInput': (330, 130, 'a gap Δ of the slice spectra'),
        D + 'SliceTransferBridge': (330, 330, 'T7'),
        D + 'ThermalVanishes': (330, 420, 'T7c'),
        D + 'ThermalByDefect': (10, 420, 'T7c by the defect'),
        'TransferTrace.QuadThermal': (10, 500, 'T7c on quadrature matrices'),
        D + 'TransferForm': (650, 420, 'T7a'),
        'TransferTrace.QuadratureForm': (650, 500, 'T7a-ii'),
        'JointExistenceWithGap': (900, 220, 'the terminal'),
    }
    extra = [('FamilyQuadPoincare', 'JointExistenceWithGap', 'jointExistenceWithGap_of_quadPoincare (with T7): not in the Lean reading')]
    diag = diagram(nodes, extra)

    L = V.lean()
    names_route = ['sliceGap', 'timeDefect', 'blockDefect', 'dominated']
    doors = [d for d in L['doors'] if any(k in d for k in names_route)]
    door_rows = ''.join(
        f'<tr><td>{V.stmt(d)}</td><td>{"<br>".join(V.stmt(h) for h in L["T"][d]["hyp_stmts"])}</td>'
        f'<td class="n">{html.escape(", ".join(L["T"][d].get("axioms") or []))}</td></tr>' for d in doors)
    door_rows += (f'<tr><td>{V.stmt("jointExistenceWithGap_of_quadPoincare")}</td><td>{V.stmt("FamilyQuadPoincare")} and '
                  f'T7 (PLAN.md\'s words; the theorem is not in the reading, so its hypotheses are not read)</td><td></td></tr>')

    blob = {'og': og, 'tg': tg, 'tb': tb, 'st': st}

    body = f'''
<section id="top">
<h2>The trace route</h2>
<p class="lede">The mass gap is the ratio of the second eigenvalue of the transfer step to the first. In every finite
volume it is below one (the Doeblin floor of {V.stmt('FiniteVolumeGap.finite_volume_gap')}), with a constant that
tends to one as the volume grows. The trace route bounds the same ratio uniformly in the volume, and it does so through
partition functions alone: the doubling defect of a trace, the even and the odd trace of two copies, a recursion that
squares a small defect at each doubling, and two open inputs. No observable and no vacuum subtraction enters. This page
draws each piece from the statement that proves it.</p>
<div class="open-note"><b>What is and is not proved.</b> The recursions, the identities and the reductions on this page
are theorems; the cards list each with its status, read from Lean. The inputs are not: the size of the defect at one
box (T8, row A5), the shape (a) along a diagonal, and the passage T7c to the terminal are hypotheses of the doors. The
project's one <code>sorry</code> is {V.stmt('wordLossContraction')}; the terminal {V.stmt('JointExistenceWithGap')} is
proved from it, and nothing on this page proves it otherwise.</div>
<h3>The steps of the route (PLAN.md §1, as written)</h3>
{V.block(chr(10).join(l for l in (route['text'] if route else '').split(chr(10)) if l.strip().startswith('|')))}
{doc_fold('TraceDoubling', '')}
</section>

<section id="trace">
<h2>1 · The trace and its doubling defect</h2>
<p class="lede">Let <span class="mono">λᵢ ≥ 0</span> be the eigenvalues of the transfer step (nonnegative by reflection
positivity), with a largest one, the vacuum. The partition function of the torus of time period
<span class="mono">n</span> is <span class="mono">Z(n) = Σ λᵢⁿ</span>. The doubling defect is
<span class="mono">p(n) = 2 log Z(n) − log Z(2n)</span>, and <span class="mono">Z(n)² − Z(2n) = Σ_{{i≠j}} λᵢⁿ λⱼⁿ</span>:
two copies minus one copy wound twice is the sum over pairs of distinct states. With the weights
<span class="mono">tᵢ = λᵢⁿ/Z(n)</span>, <span class="mono">e^{{−p}} = Σ tᵢ²</span>, so <span class="mono">p ≥ 0</span> and
<span class="mono">p</span> measures the weight of the excited states. With a unique vacuum and a gap,
<span class="mono">p</span> falls geometrically in <span class="mono">n</span>; with <span class="mono">k</span> degenerate
vacua it sits at <span class="mono">log k</span>: the defect counts degenerate vacua.</p>
<div class="controls">
<div class="ctl"><label>gap <span class="mono">m</span>: the first excited state is <span class="mono">e^{{−m}}</span>, <b id="mv"></b></label><input type="range" id="m" min="0.05" max="3" step="0.01" value="0.6"></div>
<div class="ctl"><label>excited states, spread over <span class="mono">[e^{{−2m}}, e^{{−m}}]</span>: <b id="Mv"></b></label><input type="range" id="M" min="1" max="40" step="1" value="8"></div>
<div class="ctl"><label>degenerate vacua <span class="mono">k</span>: <b id="kv"></b></label><input type="range" id="k" min="1" max="6" step="1" value="1"></div>
<div class="ctl"><label>period <span class="mono">n</span>: <b id="nv"></b></label><input type="range" id="n" min="1" max="30" step="1" value="3"></div>
</div>
<div class="controls"><button class="btn" data-case="gap">a unique vacuum with a gap</button><button class="btn" data-case="deg">four degenerate vacua</button><button class="btn" data-case="small">a small gap</button></div>
<div class="stats" id="st1"></div>
<div class="grid2">
<div class="chart"><h4>The model spectrum</h4><div class="cap">A spectrum chosen with the sliders, not the Wilson theory's. Each eigenvalue to the power <span class="mono">n</span> (open) and to the power 1 (filled), the vacuum at 1.</div><div id="c1a"></div></div>
<div class="chart"><h4>The defect against the period</h4><div class="cap">p(n), and the lower bound ½(λ₂/λ₁)ⁿ ≤ p(n) of <code>ratio_pow_le</code> (while p ≤ ¼). Dashed: log k and ¼.</div><div id="c1b"></div>
<div class="legend"><span style="color:var(--c1)"><i class="ln"></i>p(n)</span><span style="color:var(--c3)"><i class="ln"></i>½(λ₂/λ₁)ⁿ</span><span style="color:var(--c2)"><i class="ln"></i>excited trace s(n) = Z(n)/λ₁ⁿ − 1</span></div></div>
</div>
<p class="pic-note">The curves are computed in the browser from these formulas: a picture of the definitions. <code>one_add_s_le_exp</code> says <span class="mono">1 + s(n) ≤ e^{{p(n)}}</span>; the third curve stays under <span class="mono">e^p − 1</span>.</p>
{V.lean_card([TC + 'Z_sq_sub_Z_two_mul', TC + 'p_nonneg', TC + 'one_add_s_le_exp', TC + 'ratio_pow_le', TC + 'exp_p_sub_one',
              'TraceCountable.CSpectrum.ratio_pow_le', 'WindingCopies.copies_trace', 'WindingCopies.winding_trace',
              'WindingCopies.winding_le_copies'], 'Lean: the trace and its defect (TraceConcentration, TraceCountable, WindingCopies)')}
{doc_fold('TraceConcentration', '')}
</section>

<section id="evenodd">
<h2>2 · The even and the odd trace: sign, count, magnitude</h2>
<p class="lede">Two copies of the system have partition function <span class="mono">Z(n)²</span>; with the swap of the
copies inserted the trace is <span class="mono">Z(2n)</span>. Split the two copies into the swap-even and the swap-odd
part: <span class="mono">Z(n)² = E + O</span>, <span class="mono">Z(2n) = E − O</span>. The grid is every pair
<span class="mono">(i, j)</span> of states with its weight <span class="mono">λᵢⁿ λⱼⁿ</span>: a diagonal pair is in the even
part only; an off-diagonal pair puts half its weight in each. So <span class="mono">O ≥ 0</span> and
<span class="mono">O &lt; E</span> (sign), the pair (vacuum, vacuum) is in no term of <span class="mono">O</span> (count),
and <span class="mono">O/E = tanh(p/2)</span> (magnitude). The sign and the count are theorems. That the magnitude is
small at one box is the open input.</p>
<div class="stats" id="st2"></div>
<div class="grid2">
<div class="chart"><h4>The pairs λᵢⁿ λⱼⁿ</h4><div class="cap">Darker is heavier. Outlined in the first colour: the diagonal, even only. The rest: half even, half odd. At most 16 states drawn; the period is the slider of §1.</div><div id="c2a"></div>
<div class="legend"><span style="color:var(--c1)"><i></i>diagonal: in E</span><span style="color:var(--c2)"><i></i>off-diagonal: half in E, half in O</span></div></div>
<div class="chart"><h4>The four traces</h4><div class="cap">Z(n)² = E + O and Z(2n) = E − O, in units of λ₁^{{2n}}.</div><div id="c2b"></div></div>
</div>
<div class="grid2">
<div class="chart"><h4>Magnitude: O/E against tanh(p/2)</h4><div class="cap">Two different computations of the same number (<code>odd_div_even</code>): the open dots lie on the line.</div><div id="c2c"></div>
<div class="legend"><span style="color:var(--c1)"><i class="ln"></i>tanh(p(n)/2)</span><span style="color:var(--c2)"><i></i>O/E from the pairs</span></div></div>
<div class="chart"><h4>Count: the bounds on O</h4><div class="cap">λ₁^{{2n}} s(n) ≤ O ≤ ½(Z(n)² − λ₁^{{2n}}) (<code>oddTr_ge</code>, <code>oddTr_le</code>), in units of λ₁^{{2n}}.</div><div id="c2d"></div>
<div class="legend"><span style="color:var(--c3)"><i class="ln"></i>lower: s(n)</span><span style="color:var(--c2)"><i class="ln"></i>O</span><span style="color:var(--c4)"><i class="ln"></i>upper</span></div></div>
</div>
<h3>The table of the plan (PLAN.md, "The even and the odd trace", as written)</h3>
{evenodd['html'] if evenodd else '<p class="note">Not found in PLAN.md.</p>'}
{V.lean_card([EO + 'even_add_odd', EO + 'even_sub_odd', EO + 'oddTr_eq', EO + 'oddTr_nonneg', EO + 'oddTr_lt_evenTr',
              EO + 'top_le_even_sub_odd', EO + 'oddTr_le', EO + 'oddTr_ge', EO + 'exp_p_eq', EO + 'odd_div_even',
              EO + 'odd_div_even_nonneg', EO + 'odd_div_even_lt_one', EO + 'dominated_of_dominatedS'],
             'Lean: YMGap/EvenOddTrace.lean')}
{doc_fold('EvenOddTrace', '1. The swap of two copies')}
</section>

<section id="recursion">
<h2>3 · The recursion: a small defect squares at each doubling</h2>
<p class="lede">Let <span class="mono">L(x)</span> be the logarithm of the partition function of the torus with periods
<span class="mono">x</span> in <span class="mono">d</span> directions and <span class="mono">Δ(x) = 2^d L(x) − L(2x)</span>
the defect of doubling every direction; every term of <span class="mono">L</span> proportional to the volume cancels in
it. If every one-direction defect is nonnegative and squares when its own direction is doubled
(<code>Positivity</code>, a hypothesis here), then below the threshold <span class="mono">θ_d = 4^{{−(d+3)}}</span> the
defect of the doubled box is at most <span class="mono">4^{{d+1}}</span> times its square, and
<span class="mono">4^{{d+1}} θ_d = 1/16</span>. So <span class="mono">θ₂ = 2⁻¹⁰</span>, <span class="mono">θ₃ = 2⁻¹²</span>,
<span class="mono">θ₄ = 2⁻¹⁴</span>. Below the threshold the iterates fall doubly exponentially. Above it nothing is
claimed. The thresholds are sufficient; nothing says they are sharp.</p>
<div class="controls">
<div class="ctl"><label>directions <span class="mono">d</span>: <b id="dv"></b></label><input type="range" id="d" min="1" max="5" step="1" value="4"></div>
<div class="ctl"><label>starting defect <span class="mono">Δ₀ = 10^x</span>, <span class="mono">x</span> = <b id="xv"></b></label><input type="range" id="x0" min="-9" max="0" step="0.05" value="-4.6"></div>
<div class="ctl"><label>side of the starting cube <span class="mono">n</span>: <b id="sv"></b></label><input type="range" id="side" min="1" max="32" step="1" value="4"></div>
</div>
<div class="stats" id="st3"></div>
<div class="grid2">
<div class="chart"><h4>Cobweb of δ ↦ 4^{{d+1}} δ² (logarithmic axes)</h4><div class="cap">Shaded: above θ_d, where no statement applies. The map meets the diagonal at 4^{{−(d+1)}} = 16 θ_d.</div><div id="c3a"></div>
<div class="legend"><span style="color:var(--c1)"><i class="ln"></i>the map</span><span style="color:var(--muted)"><i class="ln"></i>δ' = δ</span><span style="color:var(--c2)"><i class="ln"></i>the iterates</span></div></div>
<div class="chart"><h4>The bound on Δ(2ᵏx) against k</h4><div class="cap">The iterated doubling, and the closed forms of the two files' <code>delta_iterate</code>.</div><div id="c3b"></div>
<div class="legend"><span style="color:var(--c2)"><i></i>4^{{d+1}}δ² iterated from Δ₀</span><span style="color:var(--c1)"><i class="ln"></i>4^{{−(d+1)}}(1/16)^{{2ᵏ}} (TraceDoublingFour)</span><span style="color:var(--c3)"><i class="ln"></i>(1/64)(1/2)^{{2ᵏ}} (TraceDoubling, d = 2 only)</span></div></div>
</div>
<p class="pic-note">The two closed forms differ: at two directions <code>TraceDoubling.delta_iterate</code> gives
<span class="mono">(1/64)(1/2)^{{2ᵏ}}</span> and <code>TraceDoublingFour.delta_iterate</code> gives
<span class="mono">(1/64)(1/16)^{{2ᵏ}}</span>, from the same threshold. The second is the stronger (statuses in the card below). Likewise the
gap: <span class="mono">exp(−log 2/n)</span> in the two-direction files, <span class="mono">exp(−log 16/n)</span> in
<code>TraceDoublingFour.gap_of_delta</code>.</p>
<div class="open-note">The gap that comes out: if the ratio of the second to the first eigenvalue satisfies
<span class="mono">rⁿ ≤ 2 D_time</span> whenever the time defect is at most ¼ (the form <code>ratio_pow_le</code> gives),
then <span class="mono">Δ ≤ θ_d</span> at the cube of side <span class="mono">n</span> bounds the ratio at every side
<span class="mono">2ᵏn</span>. <code>Positivity</code> in every direction is a hypothesis. For the Wilson tori it needs
tori with four unequal periods and a transfer operator in each direction (T6), not built; so these files do not feed
the doors of §7 (the docstring of <code>TimeDefectRoute</code>, "What it does not wire").</div>
{V.lean_card([TD + 'delta_double', TD + 'delta_iterate', TD + 'gap_of_delta', T4 + 'box_double', T4 + 'delta_double',
              T4 + 'delta_iterate', T4 + 'gap_of_delta', T4 + 'delta_double_two', T4 + 'delta_double_four',
              T4 + 'delta_iterate_four', T4 + 'delta_add_volume', TC + 'p_double_le', 'TraceCountable.CSpectrum.p_double_le',
              'TraceFamily.positivity_of_traces', 'TraceFamily.ratio_le_of_delta', 'TraceFamily.gap_of_traces',
              'TraceCountable.gap_of_ctraces'],
             'Lean: the recursion (TraceDoubling, TraceDoublingFour) and its joins to spectra (TraceFamily, TraceCountable)')}
{row_fold('PLAN.md, fact F4, as written', f4h, f4, 'PLAN.md "Facts still to settle"', True)}
{rows_A(['A1', 'A2', 'A3'])}
{doc_fold('TraceFamily', 'Why not `gap_of_delta` itself')}
<h3>The same recursion in the time direction, on their kernel</h3>
<p class="lede">On the submission's transfer kernel the time defect of the Wilson partition functions squares when the
period is doubled, with no hypothesis beyond <span class="mono">β ≥ 0</span>; at the strong coupling of one box
(<span class="mono">8βE &lt; 1</span>, <span class="mono">E</span> growing like the spatial volume) it falls doubly
exponentially along the periods <span class="mono">1, 2, 4, …</span>. Nothing in it is uniform in the volume.</p>
{V.lean_card(['SliceDoubling.defect_nonneg', 'SliceDoubling.defect_double_le', 'SliceDoubling.defect_one_le',
              'SliceDoubling.defect_pow_two_le', 'SliceDoubling.periodZ_pow_two_ge'], 'Lean: YMGap/SliceDoubling.lean')}
</section>

<section id="time">
<h2>4 · The time direction alone: the two inputs</h2>
<p class="lede">The conclusion of the recursion uses one direction only: the ratio of the time transfer step is bounded
by the time defect. So track the time defect <span class="mono">D(N, n)</span> (time period <span class="mono">N</span>,
spatial side <span class="mono">n</span>) alone, along one diagonal of boxes <span class="mono">(2ᵏN₀, 2ᵏn₀)</span>.
Doubling the time period squares it (<code>TimeConcentrates</code>; on their kernel <code>OpeningTraceWilson.timeConcentrates</code>, status in the card). Doubling the side is input
(a), the shape: <span class="mono">D(2M, 2n) ≤ c·D(2M, n)</span> at the boxes <span class="mono">(2ᵏ⁺¹N₀, 2ᵏn₀)</span>.
Input (b), the size: <span class="mono">4c·D(N₀, n₀) ≤ ρ &lt; 1</span> at one box. Then
<span class="mono">4c·D(2ᵏN₀, 2ᵏn₀) ≤ ρ^{{2ᵏ}}</span>, because one step is
<span class="mono">4c·D' ≤ 4c·c·4D² = (4c·D)²</span>, and every ratio at side <span class="mono">2ᵏn₀</span> is at most
<span class="mono">e^{{log ρ / N₀}}</span>. No tori of unequal periods are needed: their lattice already has a free time
period, and the space is doubled in all three directions at once. Input (a) alone is empty: <span class="mono">k</span>
degenerate vacua satisfy it with <span class="mono">c = 1</span>.</p>
<div class="controls">
<div class="ctl"><label>time period of the first box <span class="mono">N₀</span>: <b id="N0v"></b></label><input type="range" id="N0" min="1" max="16" step="1" value="2"></div>
<div class="ctl"><label>spatial side of the first box <span class="mono">n₀</span>: <b id="n0v"></b></label><input type="range" id="n0" min="1" max="8" step="1" value="2"></div>
<div class="ctl"><label>growth constant <span class="mono">c</span> (extensive: 8): <b id="cv"></b></label><input type="range" id="c" min="1" max="64" step="0.5" value="8"></div>
</div>
<div class="controls">
<div class="ctl"><label><span class="mono">ρ</span>: <b id="rhov"></b></label><input type="range" id="rho" min="0.02" max="0.98" step="0.01" value="0.5"></div>
<div class="ctl"><label>time defect at the first box <span class="mono">D(N₀, n₀) = 10^y</span>, <span class="mono">y</span> = <b id="yv"></b></label><input type="range" id="y0" min="-6" max="0" step="0.05" value="-2.2"></div>
</div>
<div class="stats" id="st4"></div>
<div class="grid2">
<div class="chart"><h4>The boxes of the route</h4><div class="cap">Spatial side against time period, both doubling. Filled: the diagonal (2ᵏN₀, 2ᵏn₀). Open: the boxes (2ᵏ⁺¹N₀, 2ᵏn₀) where (a) is asked. Up: time doubled (squares: <code>TimeConcentrates</code>). Right: side doubled (×c, input (a)).</div><div id="c4a"></div></div>
<div class="chart"><h4>The bound along the diagonal</h4><div class="cap">4c·D(2ᵏN₀, 2ᵏn₀) under (a) and (b): the squaring step iterated from the first box, against ρ^{{2ᵏ}} (<code>diag_iterate</code>).</div><div id="c4b"></div>
<div class="legend"><span style="color:var(--c2)"><i></i>(4c·D_k)² iterated</span><span style="color:var(--c1)"><i class="ln"></i>ρ^{{2ᵏ}}</span></div></div>
</div>
{V.lean_card([OT + 'TimeConcentrates', OT + 'DiagonalGrowth', OT + 'TimeDefectSmall', OT + 'diag_iterate', OT + 'gap_of_timeDefect',
              OT + 'TransverseGrowth', OT + 'diagonalGrowth_of_transverse', OT + 'mixed_symm', OT + 'PairGrowth',
              OT + 'delta_le_sum', OT + 'transverseGrowth_of_pairGrowth', OT + 'timeDefectSmall_of_delta'],
             'Lean: YMGap/OpeningTrace.lean (the reduction, and its comparison with T8)')}
{V.lean_card([OW + 'timeConcentrates', OW + 'WilsonDiagonalGrowth', OW + 'WilsonTimeDefectSmall', OW + 'wilson_defect_iterate',
              OW + 'wilson_gap', OW + 'timeDefectSmall_of_strong', OW + 'wilson_gap_strong'],
             'Lean: YMGap/OpeningTraceWilson.lean (on their kernel)')}
{doc_fold('OpeningTrace', 'The thresholds')}
<h3>Input (a), the shape (OpeningGrowth)</h3>
<p class="lede">In space-defect form (a) says that doubling the time period at most doubles the space defect, at the
extensive constant. What the recursion uses is less: <code>DiagonalSquare</code>, the whole box doubled at once,
<span class="mono">D(2M, 2n) ≤ K·D(M, n)²</span>, which (a) implies with <span class="mono">K = 4c</span>. A free bosonic
class satisfies (a) at every box with <span class="mono">c = 2^d</span>: a time defect that is an image sum of a
nonnegative kernel. The Wilson theory is not known to be in it, and 2D Ising is not.</p>
{V.lean_card([OG + 'mixed_time_space', OG + 'diagonalGrowth_iff_space', OG + 'diagonalGrowth_extensive_iff',
              OG + 'wilsonDiagonalGrowth_iff_space', OG + 'DiagonalSquare', OG + 'diagonalSquare_of_growth', OG + 'square_iterate',
              OG + 'gap_of_square', OG + 'WilsonDiagonalSquare', OG + 'wilson_gap_of_square', OG + 'ImageSum',
              OG + 'growth_of_imageSum', OG + 'fock_timeDefect', OG + 'torus_sum_cosSeries', OG + 'fock_growth'],
             'Lean: YMGap/OpeningGrowth.lean')}
<div class="controls" id="ogb"></div>
<div class="chart"><h4>2D Ising, exact: the two routes at each diagonal</h4><div class="cap" id="ogcap"></div><div id="c4c"></div>
<div class="legend"><span style="color:var(--c2)"><i></i>growth route 4·max(1, c)·D₀ (through (a))</span><span style="color:var(--c1)"><i></i>square route max(4, K)·D₀ (through DiagonalSquare)</span><span style="color:var(--muted)">each route needs its value below 1 (dashed)</span></div></div>
<div class="grid2">
<div class="chart"><h4>Along two diagonals: the growth ratios g_k</h4><div class="cap">g_k = D(2M, 2n)/D(2M, n); (a) asks g_k ≤ c. The extensive value in one spatial direction is 2.</div><div id="c4d"></div><div class="legend" id="lg4d"></div></div>
<div class="chart"><h4>Along the same diagonals: the square ratios q_k</h4><div class="cap">q_k = D(2M, 2n)/D(M, n)²; DiagonalSquare with K asks q_k ≤ K.</div><div id="c4e"></div><div class="legend" id="lg4e"></div></div>
</div>
<p class="pic-note" id="ognote"></p>
{rows_A(['A4′', 'A4″'])}
<h3>Growth at every box fails (scratch_opening_trace)</h3>
<p class="lede">Why (a) is asked on one diagonal only. In 2D Ising the ratio <span class="mono">D(N, 2w)/(2D(N, w))</span>,
maximised over the time period, is far above one at small <span class="mono">w</span> in the massive phase, because the
finite-size gap at side <span class="mono">2w</span> is below the one at <span class="mono">w</span>. Along a fixed aspect
ratio it stays near its extensive value.</p>
<div class="controls" id="tgb"></div>
<div class="grid2">
<div class="chart"><h4>max over N ≤ 32 of D(N, 2w)/(2D(N, w))</h4><div class="cap">2D Ising (Part 2 of the run). Dashed: 1, the extensive value.</div><div id="c4f"></div><div class="legend" id="lg4f"></div></div>
<div class="chart"><h4>The same ratio along N = t·w</h4><div class="cap" id="tgcap">2D Ising (Part 3 of the run).</div><div id="c4g"></div><div class="legend" id="lg4g"></div></div>
</div>
<p class="pic-note" id="tgnote"></p>
<h3>Input (b), the size, at a tall box (OpeningSize)</h3>
<p class="lede">At every <span class="mono">β ≥ 0</span> and every side, (b) holds at <span class="mono">(N₀, n₀)</span> for
all large <span class="mono">N₀</span>: the Doeblin floor bounds every quadrature spectrum of their kernel, and the bound
survives the limit that defines the partition function. What it costs: the ratio delivered is about the finite-volume
Doeblin ratio of the starting side, exponentially small in the starting volume; it holds at fixed
<span class="mono">β</span> and does not supply the box of fixed physical size that the doors ask; and at a tall box (a)
reads as "the finite-size gap does not decrease under spatial doubling" (a reading, not a theorem).</p>
<div class="controls"><div class="ctl"><label>illustration of <code>timeDefectSmall_of_period</code>: <span class="mono">β</span> = <b id="bpv"></b>, links <span class="mono">#L</span> = <b id="Lv"></b>, energy <span class="mono">E</span> = <b id="Ev"></b></label><input type="range" id="bp" min="0.05" max="1.5" step="0.01" value="0.5"></div>
<div class="ctl"><label><span class="mono">c</span> = <b id="c2v"></b>, <span class="mono">ρ</span> = <b id="r2v"></b></label><input type="range" id="c2" min="1" max="16" step="1" value="4"></div></div>
<div class="stats" id="st4b"></div>
<p class="pic-note">The period <span class="mono">N₀ ≥ 1 + (2βE + log(8c/ρ))·e^{{2β·#L}}</span> is the hypothesis of
<code>timeDefectSmall_of_period</code> solved for <span class="mono">N₀</span>, evaluated in the browser for the
ℤ₂ counts of the 2×2 slice that the run uses (<span class="mono">#L = 8</span>, <span class="mono">E = 24</span>; read from
the run's text). The ℤ₂ theory is not shown to be an instance of their gauge group; this is an illustration of the
formula, as the run says.</p>
<div class="grid2">
<div class="chart"><h4>The smallest N₀ for (b), exact ℤ₂ tori</h4><div class="cap">p(N₀) ≤ 1/32 (c = 4, ρ = ½), at sides 2, 3, 4, against β; and the proved-formula period at side 2. Logarithmic.</div><div id="c4h"></div>
<div class="legend"><span style="color:var(--c1)"><i class="ln"></i>side 2</span><span style="color:var(--c3)"><i class="ln"></i>side 3</span><span style="color:var(--c4)"><i class="ln"></i>side 4</span><span style="color:var(--c2)"><i></i>proved period, side 2</span></div></div>
<div class="chart"><h4>λ₂/λ₁ against β, all sectors</h4><div class="cap">At sides 2, 3, 4. Past the transition (β ≈ 0.76) the ratio rises with the side: the flux sectors.</div><div id="c4i"></div>
<div class="legend"><span style="color:var(--c1)"><i class="ln"></i>side 2</span><span style="color:var(--c3)"><i class="ln"></i>side 3</span><span style="color:var(--c4)"><i class="ln"></i>side 4</span></div></div>
</div>
<div class="chart"><h4>The first step of (a) at the tall box: q(N₀) = p(2N₀; 4)/p(2N₀; 2)</h4><div class="cap">Against c = 4 (dashed). Each curve one β; the vertical marks are the smallest N₀ where (b) holds at side 2.</div><div id="c4j"></div><div class="legend" id="lg4j"></div></div>
<div class="stats" id="st4c"></div>
{V.lean_card([OS + 'sample_eigenvalue_le', OS + 'slice_spectrum_ratio', OS + 'p_le_of_ratio', OS + 'defect_le_explicit',
              OS + 'timeDefectSmall_of_tall', OS + 'timeDefectSmall_of_period', OS + 'exists_tall', OS + 'wilson_gap_tall'],
             'Lean: YMGap/OpeningSize.lean')}
{rows_A(['A4‴'])}
{doc_fold('OpeningSize', 'What is open, and what moved where')}
</section>

<section id="blocks">
<h2>5 · Their blocks are odd: the winding</h2>
<p class="lede">Their lattice side is <span class="mono">period · block₀ ⋯ block_{{m−1}}</span> with
<span class="mono">4 ∣ period</span> and every block odd and at least 3. So the power of two in the side is fixed by the
physical period and does not grow with the cutoff: doublings can move along the period only, and removing the cutoff
multiplies the side by odd numbers. The step that fits a block is the winding of the trace by the block's size. For a
spectrum, <span class="mono">p(bN) ≤ 2(p(N) e^{{p(N)}})^b</span> for every <span class="mono">b ≥ 1</span>: one measure of
smallness, the doubling defect, serves every block size. The recursion then runs with any factors
<span class="mono">b_k ≥ 2</span> and one constant <span class="mono">A</span> with
<span class="mono">2c_k e^{{b_k}} ≤ A^{{b_k − 1}}</span>. The tripling defect is within the factor 3/2 of the doubling
defect: <a href="kerr.html#spectrum">the Kerr page, §6</a>.</p>
<div class="controls">
<div class="ctl"><label>defect <span class="mono">p(N) = 10^z</span>, <span class="mono">z</span> = <b id="zv"></b></label><input type="range" id="z" min="-6" max="0" step="0.05" value="-2"></div>
<div class="ctl"><label>growth constant <span class="mono">c</span>: <b id="cbv"></b></label><input type="range" id="cb" min="1" max="64" step="0.5" value="8"></div>
<div class="ctl"><label>period of the schedule (a multiple of 4): <b id="perv"></b></label><input type="range" id="per" min="4" max="64" step="4" value="12"></div>
</div>
<div class="stats" id="st5"></div>
<div class="grid2">
<div class="chart"><h4>The winding bound against the block</h4><div class="cap">2(p e^p)^b at the slider's p (<code>p_mul_le</code>), and the true p(b·n) of the model spectrum of §1 at its period n, with p = p(n). Filled: odd b ≥ 3, the blocks their schedule allows.</div><div id="c5a"></div>
<div class="legend"><span style="color:var(--c1)"><i class="ln"></i>2(p e^p)^b, slider p</span><span style="color:var(--c2)"><i class="ln"></i>2(p e^p)^b, p = p(n) of §1</span><span style="color:var(--c3)"><i></i>p(b·n) of §1</span></div></div>
<div class="chart"><h4>The constant A against the block</h4><div class="cap">The least A with 2c·e^b ≤ A^{{b−1}} (<code>Budget</code>), against OpeningTrace's 4c at b = 2 (dashed).</div><div id="c5b"></div></div>
</div>
<div class="stats" id="st5b"></div>
<p class="pic-note">The sides of a schedule with this period and blocks 3, 5, 3, 7: computed from <code>side_eq_blocks</code>; the power of two in every side is that of the period.</p>
{V.lean_card([BR + 's_mul_le', BR + 'p_mul_le', BR + 'BlockConcentrates', BR + 'BlockGrowth', BR + 'BlockDefectSmall', BR + 'Budget',
              BR + 'block_iterate', BR + 'defect_wind_le', BR + 'blockConcentrates', BR + 'sliceRatio_of_block', BR + 'side_eq_blocks',
              BR + 'FamilyBlockDefect', BR + 'familySliceGapInput_of_blockDefect', 'KerrOrbits.defect_between'],
             'Lean: YMGap/BlockRoute.lean, and KerrOrbits part 3')}
{rows_A(['A4ᵇ'])}
</section>

<section id="lab">
<h2>6 · The laboratory: the exact ℤ₂ tori</h2>
<p class="lede">The exact ℤ₂ lattice gauge theory in three dimensions, on slices 2×2 to 4×5, with the submission's slice
form of the transfer step. The second part computes the three-direction defect at the smallest box,
<span class="mono">Δ₃(2) = 8 log Z(2,2,2) − log Z(4,4,4)</span>, and the time defects. At the smallest box no coupling of
the table meets the three-direction threshold <span class="mono">2⁻¹²</span>. On the deconfined side the time
defect sits at <span class="mono">log 4</span>, the number of flux sectors of the slice. The charts read
<code>_out/doubling_defect_z2.json</code> and the first table of <code>RESULTS.md</code>.</p>
<div class="grid2">
<div class="chart"><h4>Δ₃(2) against β</h4><div class="cap">Dashed: θ₂ = 2⁻¹⁰ (the two-direction yardstick of the run) and θ₃ = 2⁻¹² (TraceDoublingFour at d = 3).</div><div id="c6a"></div></div>
<div class="chart"><h4>The no-flux ratio r₀ = λ₂/λ₁ against the slice</h4><div class="cap">RESULTS.md, first table. Stable in the volume away from β ≈ 0.76, climbing there.</div><div id="c6b"></div><div class="legend" id="lg6b"></div></div>
</div>
<div class="controls" id="labb"></div>
<div class="chart"><h4>The time defects p(n) against β</h4><div class="cap">Filled: p(n) on the chosen slice at n = 1, 2, 4. Open: 4p(n/2)², the bound of <code>defect_double_le</code> where p(n/2) ≤ ¼. Dashed: ¼ and log 4.</div><div id="c6c"></div>
<div class="legend"><span style="color:var(--c1)"><i></i>p(1)</span><span style="color:var(--c3)"><i></i>p(2)</span><span style="color:var(--c4)"><i></i>p(4)</span><span style="color:var(--muted)"><i></i>4p(n/2)²</span></div></div>
<p class="pic-note" id="labnote"></p>
{rows_A(['lab'], ('lab',))}
<h3>RESULTS.md, as written</h3>
{lab_html}
</section>

<section id="terminal">
<h2>7 · To the terminal</h2>
<p class="lede">The doors of this route conclude the terminal from two statements: an input that gives a gap of the
time-slice spectra along the family (<code>FamilySliceGapInput</code>) and the bridge from that gap to their family's
lattice gap (T7, <code>SliceTransferBridge</code>), or in place of T7 its third part T7c. The diagram is computed from
<code>dag/statements.jsonl</code>: a box is a statement, coloured by its status there; an arrow is a theorem of the
reading (hover for its name and the second statement it needs). Hypothesis: nothing proves it and theorems assume it.
Defined: nothing proves it and no theorem assumes it directly.</p>
<div class="chart">{diag}
<div class="legend"><span style="color:var(--equiv)"><i></i>hypothesis</span><span style="color:var(--live)"><i></i>from the sorry</span><span style="color:var(--sealed)"><i></i>proved</span><span style="color:var(--muted)"><i></i>defined, or not in the reading (dashed)</span></div></div>
<p class="pic-note">The positions of the boxes are this script's; the boxes, their colours and the arrows are read from Lean's output.</p>
<h3>The doors and what each assumes</h3>
<div class="tbl"><table><thead><tr><th>door</th><th>the statements it assumes</th><th>axioms (the kernel's)</th></tr></thead><tbody>{door_rows}</tbody></table></div>
{V.lean_card([D + 'SliceRatio', D + 'FamilySliceGap', D + 'FamilySliceGapInput', D + 'SliceTransferBridge', D + 'TransferForm',
              'TransferTrace.QuadratureForm', D + 'ThermalVanishes', D + 'ThermalByDefect', 'TransferTrace.QuadThermal',
              D + 'FamilyTimeDefect', D + 'FamilyDominated', BR + 'FamilyBlockDefect', 'FamilyQuadPoincare'],
             'Lean: the statements of the route')}
{V.lean_card([D + 'gap_form_ge', D + 'PairRep.gap', D + 'thermalPart_le', D + 'sliceTransferBridge_of_thermalVanishes',
              D + 'thermalVanishes_of_byDefect', D + 'transferForm_of_thermalVanishes', 'TransferTrace.trace_pair',
              'TransferTrace.transferForm_of_quadrature', 'TransferTrace.thermalVanishes_of_quadThermal', D + 'beta_nonneg',
              D + 'sliceRatio_of_timeDefect', D + 'familySliceGapInput_of_timeDefect', D + 'sliceRatio_of_dominated',
              D + 'familySliceGapInput_of_dominated', 'HolonomyTrace.p_le_of_dominated', 'HolonomyTrace.ratio_le_of_dominated'],
             'Lean: T7 split in three (T7b is gap_form_ge), the reductions, and the holonomy source')}
<h3>What is open, in the plan's words</h3>
{row_fold('PLAN.md, Line A, row A5', *rowsA['A5'], 'PLAN.md "Line A"', True)}
{row_fold('PLAN.md §1, step T8', th, t8, 'PLAN.md §1', True)}
{row_fold('PLAN.md, Line A, row A4 (T7 split in three)', *plan_row(lineA, '', 'A4'), 'PLAN.md "Line A"')}
{doc_fold('TimeDefectRoute', 'What is open')}
{doc_fold('TransferTrace', 'What is open')}
</section>

<section id="not">
<h2>What is not here</h2>
<p class="lede">The modules say what they do not prove. Their words, as written. Among them: no recursion for the
tripling defect; (a) alone is empty; the thresholds are sufficient, nothing says they are sharp; no Wilson tori with
unequal periods (T6); the inputs (a), (b), T7c and T8 are hypotheses of the doors.</p>
{not_here('TraceDoubling', 'What is not here')}
{not_here('TraceFamily', 'What this is not')}
{not_here('TraceCountable', 'What this is not')}
{not_here('TraceDoublingFour', 'What this is not')}
{not_here('EvenOddTrace', 'What this is not')}
{not_here('SliceDoubling', 'What this is not')}
{not_here('WindingCopies', 'What is not here')}
{not_here('OpeningTrace', 'What this is not')}
{not_here('OpeningTraceWilson', 'What this is not')}
{not_here('OpeningGrowth', 'What this is not')}
{not_here('OpeningSize', 'What this is not')}
{not_here('BlockRoute', 'What this is not')}
{not_here('KerrOrbits', 'What this gives and what it does not')}
{not_here('TimeDefectRoute', 'What it does not wire')}
</section>
'''

    script = r'''
const C = k => 'var(--c' + k + ')';
const stat = (b, s) => `<div class="stat"><b>${b}</b><span>${s}</span></div>`;
const LOG10 = Math.log10, pw = v => Math.pow(10, v);
const decTicks = (lo, hi, step) => { const t = []; for (let e = Math.ceil(lo / step) * step; e <= hi + 1e-9; e += step) t.push(pw(e)); return t; };
const efmt = v => v === 0 ? '0' : '1e' + Math.round(LOG10(v));
const btns = (el, items, cur, cb) => { el.innerHTML = items.map(([k, t]) => `<button class="btn${k === cur ? ' on' : ''}" data-k="${esc(k)}">${esc(t)}</button>`).join('');
  el.querySelectorAll('button').forEach(b => b.addEventListener('click', () => cb(b.dataset.k))); };

// ---------------------------------------------------------------- §1, §2, §5: one model spectrum
const SP = {m: 0.6, M: 8, k: 1, n: 3};
function spectrum(){ const lam = []; for (let i = 0; i < SP.k; i++) lam.push(1);
  for (let j = 0; j < SP.M; j++) lam.push(Math.exp(-SP.m * (1 + (SP.M > 1 ? j / (SP.M - 1) : 0)))); return lam; }
const Zof = (lam, n) => lam.reduce((s, l) => s + Math.pow(l, n), 0);
const pof = (lam, n) => 2 * Math.log(Zof(lam, n)) - Math.log(Zof(lam, 2 * n));

function drawTrace(){
  ['m', 'M', 'k', 'n'].forEach(id => { SP[id] = +$(id).value; });
  $('mv').textContent = fmt(SP.m); $('Mv').textContent = SP.M; $('kv').textContent = SP.k; $('nv').textContent = SP.n;
  const lam = spectrum(), n = SP.n, Z = Zof(lam, n), Z2 = Zof(lam, 2 * n), p = pof(lam, n), r = lam[SP.k] / lam[0];
  let off = 0; for (let i = 0; i < lam.length; i++) for (let j = 0; j < lam.length; j++) if (i !== j) off += Math.pow(lam[i], n) * Math.pow(lam[j], n);
  const t2 = lam.reduce((s, l) => s + Math.pow(Math.pow(l, n) / Z, 2), 0), s = Z - 1;
  $('st1').innerHTML = stat(lam.length, 'eigenvalues') + stat(fmt(Z), 'Z(n)') + stat(fmt(Z2), 'Z(2n)') + stat(fmt(p), 'p(n)')
    + stat(fmt(Z * Z - Z2) + ' = ' + fmt(off), 'Z(n)² − Z(2n) = Σ_{i≠j} λᵢⁿλⱼⁿ') + stat(fmt(Math.exp(-p)) + ' = ' + fmt(t2), 'e^(−p) = Σ tᵢ²')
    + stat(fmt(1 + s) + ' ≤ ' + fmt(Math.exp(p)), '1 + s(n) ≤ e^p') + stat(fmt(Math.log(SP.k)), 'log k');
  plot($('c1a'), {x: {min: -0.5, max: lam.length - 0.5, label: 'state i (vacua first)'}, y: {min: 0, max: 1.05, label: 'λᵢ, and λᵢⁿ'},
    series: [{pts: lam.map((l, i) => [i, l, 'λ = ' + fmt(l)]), color: C(1), r: 3.4}, {pts: lam.map((l, i) => [i, Math.pow(l, n), 'λⁿ = ' + fmt(Math.pow(l, n))]), color: C(2), open: true, r: 3.4}]});
  const P = [], R = [], S = []; let ymin = 1;
  for (let q = 1; q <= 40; q++){ const pq = pof(lam, q); P.push([q, pq]); S.push([q, Zof(lam, q) - SP.k]); if (pq <= 0.25 && SP.k === 1) R.push([q, Math.pow(r, q) / 2]); ymin = Math.min(ymin, pq); }
  const lo = Math.max(1e-14, ymin / 3);
  plot($('c1b'), {x: {min: 1, max: 40, label: 'period n'}, y: {min: lo, max: 20, log: true, label: 'defect', ticks: decTicks(Math.ceil(LOG10(lo)), 1, Math.max(1, Math.ceil((1 - LOG10(lo)) / 7))), fmt: efmt},
    vlines: [{x: n, label: 'n', color: 'var(--muted)'}], hlines: [{y: 0.25, label: '¼', color: 'var(--muted)'}].concat(SP.k > 1 ? [{y: Math.log(SP.k), label: 'log k', color: C(5)}] : []),
    series: [{pts: S, line: true, color: C(2), w: 1.3}, {pts: R, line: true, color: C(3)}, {pts: P, line: true, color: C(1)}]});
  drawEvenOdd(lam); drawBlocks();
}
document.querySelectorAll('[data-case]').forEach(b => b.addEventListener('click', () => {
  const c = {gap: [0.6, 8, 1, 3], deg: [0.6, 8, 4, 6], small: [0.12, 20, 1, 6]}[b.dataset.case];
  ['m', 'M', 'k', 'n'].forEach((id, i) => { $(id).value = c[i]; }); drawTrace(); }));

function drawEvenOdd(lam){
  const n = SP.n, top = 1, u = Math.pow(top, 2 * n), w = lam.map(l => Math.pow(l, n)), Z = w.reduce((a, b) => a + b, 0), Z2 = Zof(lam, 2 * n);
  let O = 0; for (let i = 0; i < w.length; i++) for (let j = i + 1; j < w.length; j++) O += w[i] * w[j];
  const E = Z * Z - O, p = pof(lam, n), s = Z - 1;
  $('st2').innerHTML = stat(fmt(E), 'E, even trace') + stat(fmt(O), 'O, odd trace') + stat(fmt(E + O) + ' = ' + fmt(Z * Z), 'E + O = Z(n)²') + stat(fmt(E - O) + ' = ' + fmt(Z2), 'E − O = Z(2n)')
    + stat(fmt(O / E), 'O/E') + stat(fmt(Math.tanh(p / 2)), 'tanh(p/2)') + stat(fmt(s) + ' ≤ ' + fmt(O) + ' ≤ ' + fmt((Z * Z - 1) / 2), 'λ₁²ⁿs ≤ O ≤ ½(Z² − λ₁²ⁿ)');
  const K = Math.min(16, w.length), F = 300 / K, mx = Math.max(...w.slice(0, K).map(a => a * w[0]));
  let g = '';
  for (let i = 0; i < K; i++) for (let j = 0; j < K; j++){ const v = w[i] * w[j], op = 0.08 + 0.92 * Math.pow(v / mx, 0.35);
    g += `<rect x="${(30 + j * F).toFixed(1)}" y="${(10 + i * F).toFixed(1)}" width="${(F - 1).toFixed(1)}" height="${(F - 1).toFixed(1)}" fill="${i === j ? C(1) : C(2)}" fill-opacity="${op.toFixed(3)}"${i === j ? ` stroke="${C(1)}" stroke-width="1.5"` : ''} data-tip="(${i}, ${j}): λᵢⁿλⱼⁿ = ${esc(fmt(v))}${i === j ? ', even only' : ', half even, half odd'}"/>`; }
  g += `<text x="${30 + 150}" y="${10 + 300 + 16}" text-anchor="middle">state j</text><text transform="translate(16,${160}) rotate(-90)" text-anchor="middle">state i</text>`;
  if (w.length > K) g += `<text x="${30 + 300}" y="${10 + 300 + 16}" text-anchor="end">first ${K} of ${w.length}</text>`;
  $('c2a').innerHTML = `<svg class="pic" viewBox="0 0 340 335" role="img" aria-label="The pairs of states">${g}</svg>`;
  bars($('c2b'), {y: {max: Math.max(Z * Z, 1) * 1.15, label: 'trace / λ₁²ⁿ'}, cats: [{label: 'Z(n)²', bars: [{v: Z * Z, color: C(5)}]}, {label: 'E', bars: [{v: E, color: C(1)}]},
    {label: 'O', bars: [{v: O, color: C(2)}]}, {label: 'Z(2n)', bars: [{v: Z2, color: C(3)}]}]});
  const T = [], Q = [], lo = [], mid = [], hi = [];
  for (let q = 1; q <= 30; q++){ const ww = lam.map(l => Math.pow(l, q)), z = ww.reduce((a, b) => a + b, 0); let o = 0; for (let i = 0; i < ww.length; i++) for (let j = i + 1; j < ww.length; j++) o += ww[i] * ww[j];
    T.push([q, Math.tanh(pof(lam, q) / 2)]); Q.push([q, o / (z * z - o)]); lo.push([q, z - 1]); mid.push([q, o]); hi.push([q, (z * z - 1) / 2]); }
  const ymn = Math.max(1e-14, Math.min(...T.map(t => t[1])) / 3);
  plot($('c2c'), {x: {min: 1, max: 30, label: 'period n'}, y: {min: ymn, max: 1.5, log: true, label: 'O/E', fmt: efmt, ticks: decTicks(Math.ceil(LOG10(ymn)), 0, Math.max(1, Math.ceil(-LOG10(ymn) / 6)))},
    vlines: [{x: n, label: 'n', color: 'var(--muted)'}], series: [{pts: T, line: true, color: C(1)}, {pts: Q, color: C(2), open: true, r: 3}]});
  const lmn = Math.max(1e-14, Math.min(...lo.filter(t => t[1] > 0).map(t => t[1]).concat([1])) / 3);
  plot($('c2d'), {x: {min: 1, max: 30, label: 'period n'}, y: {min: lmn, max: Math.max(...hi.map(h => h[1])) * 3, log: true, label: 'in units of λ₁²ⁿ', fmt: efmt},
    vlines: [{x: n, label: 'n', color: 'var(--muted)'}], series: [{pts: hi, line: true, color: C(4)}, {pts: mid, line: true, color: C(2)}, {pts: lo, line: true, color: C(3), dash: true}]});
}

// ---------------------------------------------------------------- §3: the recursion
function drawRecursion(){
  const d = +$('d').value, x0 = +$('x0').value, n = +$('side').value, th = Math.pow(4, -(d + 3)), A = Math.pow(4, d + 1), d0 = pw(x0);
  $('dv').textContent = d; $('xv').textContent = fmt(x0, 3); $('sv').textContent = n;
  const ok = d0 <= th, it = [d0]; if (ok) for (let k = 0; k < 6; k++) it.push(A * it[k] * it[k]);
  $('st3').innerHTML = stat('4^−' + (d + 3) + ' = ' + fmt(th), 'threshold θ_d') + stat(fmt(A), 'constant 4^(d+1)') + stat(fmt(A * th), '4^(d+1)·θ_d') + stat(fmt(d0), 'Δ₀')
    + stat(ok ? 'below' : 'above', ok ? 'Δ₀ ≤ θ_d: the recursion applies' : 'Δ₀ > θ_d: nothing is claimed')
    + stat(fmt(Math.exp(-Math.log(16) / n)), 'ratio bound exp(−log 16/n), every side 2ᵏn') + stat(fmt(Math.exp(-Math.log(2) / n)), 'exp(−log 2/n), the two-direction files')
    + stat(fmt(Math.log(16) / n), 'gap per step, log 16/n');
  const lo = 1e-40, map = [], idl = [];
  for (let e = -40; e <= 0.0001; e += 0.25){ const v = pw(e); idl.push([v, v]); map.push([v, A * v * v]); }
  const cob = []; if (ok){ cob.push([it[0], lo * 1.0001]); for (let k = 0; k < it.length - 1; k++){ cob.push([it[k], it[k + 1]]); cob.push([it[k + 1], it[k + 1]]); } }
  const T = decTicks(-40, 0, 5);
  plot($('c3a'), {h: 340, x: {min: lo, max: 1, log: true, label: 'δ = Δ(x)', ticks: T, fmt: efmt}, y: {min: lo, max: 1, log: true, label: "δ' = bound on Δ(2x)", ticks: T, fmt: efmt},
    xbands: [{x0: th, x1: 1, label: 'no statement'}], vlines: [{x: th, label: 'θ_d', color: 'var(--open)'}],
    series: [{pts: idl, line: true, color: 'var(--muted)', w: 1}, {pts: map, line: true, color: C(1)}, {pts: cob.filter(p => p[1] >= lo), line: true, color: C(2), w: 1.4, r: 0}],
    marks: [{x: d0, y: Math.max(lo * 2, Math.min(1, A * d0 * d0)), label: 'Δ₀', color: ok ? C(2) : 'var(--open)'}, {x: 1 / A, y: 1 / A, label: '4^−(d+1)', color: 'var(--muted)'}]});
  const B1 = [], B2 = [], It = it.map((v, k) => [k, v, 'k = ' + k + ': ' + fmt(v)]);
  for (let k = 0; k <= 6; k++){ B1.push([k, Math.pow(4, -(d + 1)) * Math.pow(1 / 16, Math.pow(2, k))]); if (d === 2) B2.push([k, (1 / 64) * Math.pow(0.5, Math.pow(2, k))]); }
  plot($('c3b'), {h: 340, x: {min: 0, max: 6, label: 'doublings k'}, y: {min: 1e-300, max: 1, log: true, label: 'bound on Δ(2ᵏx)', ticks: decTicks(-300, 0, 50), fmt: efmt},
    hlines: [{y: th, label: 'θ_d', color: 'var(--open)'}], series: [{pts: B1, line: true, color: C(1)}, {pts: B2, line: true, color: C(3)}, {pts: It.filter(p => p[1] > 1e-300), color: C(2), r: 4}]});
}

// ---------------------------------------------------------------- §4: the time direction
let OGB = null, TGB = null, TGT = '4';
function drawTime(){
  const N0 = +$('N0').value, n0 = +$('n0').value, c = +$('c').value, rho = +$('rho').value, D0 = pw(+$('y0').value);
  $('N0v').textContent = N0; $('n0v').textContent = n0; $('cv').textContent = fmt(c); $('rhov').textContent = fmt(rho); $('yv').textContent = fmt(+$('y0').value, 3);
  const b = 4 * c * D0 <= rho, Kx = 6, F = frame(560, 330, -0.6, Kx + 0.9, -0.6, Kx + 1.9, 26);
  let s = '';
  for (let k = 0; k <= Kx + 1; k++){ s += `<line class="gridl" x1="${F.X(k)}" y1="${F.Y(-0.5)}" x2="${F.X(k)}" y2="${F.Y(Kx + 1.8)}"/><text x="${F.X(k)}" y="${F.Y(-0.5) + 14}" text-anchor="middle">${n0 * 2 ** k}</text>`; }
  for (let k = 0; k <= Kx + 1; k++){ s += `<line class="gridl" x1="${F.X(-0.5)}" y1="${F.Y(k)}" x2="${F.X(Kx + 0.8)}" y2="${F.Y(k)}"/><text x="${F.X(-0.5) - 4}" y="${F.Y(k) + 4}" text-anchor="end">${N0 * 2 ** k}</text>`; }
  const arrow = (x1, y1, x2, y2, col, tp) => `<line x1="${F.X(x1)}" y1="${F.Y(y1)}" x2="${F.X(x2)}" y2="${F.Y(y2)}" stroke="${col}" stroke-width="2" marker-end="url(#ah)" data-tip="${esc(tp)}"/>`;
  s = `<defs><marker id="ah" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6" markerHeight="6" orient="auto"><path d="M0,0L10,5L0,10z" fill="var(--muted)"/></marker></defs>` + s;
  for (let k = 0; k < Kx; k++){ s += arrow(k, k + 0.08, k, k + 0.92, C(3), `time doubled at side ${n0 * 2 ** k}: D(2M, n) ≤ 4D(M, n)², OpeningTraceWilson.timeConcentrates`) + arrow(k + 0.08, k + 1, k + 0.92, k + 1, C(2), `side doubled at period ${N0 * 2 ** (k + 1)}: D(2M, 2n) ≤ c·D(2M, n), input (a)`); }
  for (let k = 0; k <= Kx; k++){ s += `<circle cx="${F.X(k)}" cy="${F.Y(k)}" r="5" fill="${C(1)}" data-tip="diagonal box (${N0 * 2 ** k}, ${n0 * 2 ** k})"/>`; if (k < Kx) s += `<circle cx="${F.X(k)}" cy="${F.Y(k + 1)}" r="5" fill="var(--panel)" stroke="${C(2)}" stroke-width="1.6" data-tip="(a) asked at (${N0 * 2 ** (k + 1)}, ${n0 * 2 ** k})"/>`; }
  s += `<text x="${F.X(Kx / 2)}" y="${F.H - 2}" text-anchor="middle">spatial side n</text><text transform="translate(10,${F.H / 2}) rotate(-90)" text-anchor="middle">time period N</text>`;
  s += `<text x="${F.X(0) + 8}" y="${F.Y(0) + 16}" class="ink">(b) here: 4c·D ≤ ρ ${b ? 'holds' : 'fails'} for these sliders</text>`;
  $('c4a').innerHTML = `<svg class="pic" viewBox="0 0 560 330" role="img" aria-label="The boxes of the route">${s}</svg>`;
  const It = [[0, 4 * c * D0]]; for (let k = 1; k <= 6; k++) It.push([k, It[k - 1][1] * It[k - 1][1]]);
  const Rh = []; for (let k = 0; k <= 6; k++) Rh.push([k, Math.pow(rho, Math.pow(2, k))]);
  plot($('c4b'), {h: 330, x: {min: 0, max: 6, label: 'k'}, y: {min: 1e-60, max: 100, log: true, label: '4c·D(2ᵏN₀, 2ᵏn₀)', ticks: decTicks(-60, 2, 10), fmt: efmt},
    hlines: [{y: 1, label: '1', color: 'var(--muted)'}, {y: rho, label: 'ρ', color: C(1)}], series: [{pts: Rh, line: true, color: C(1)}, {pts: It.filter(p => p[1] >= 1e-60), color: b ? C(2) : 'var(--open)', r: 4}]});
  $('st4').innerHTML = stat(fmt(4 * c * D0), '4c·D(N₀, n₀)') + stat(b ? 'holds' : 'fails', '(b): 4c·D ≤ ρ') + stat(fmt(Math.exp(Math.log(rho) / N0)), 'ratio bound e^(log ρ/N₀) at every side 2ᵏn₀')
    + stat(fmt(-Math.log(rho) / N0), 'gap per time step, −log ρ/N₀') + stat(fmt(1 / (4 * c)), '(b) at ρ → 1 asks D below 1/(4c)') + stat(fmt(rho / (8 * c)), 'wilson_gap_strong: β·E ≤ ρ/(8c) at N₀ = 1');
}
function drawGrowth(){
  const og = D.og, betas = Object.keys(og.rows); if (!OGB) OGB = betas.includes('0.4') ? '0.4' : betas[0];
  btns($('ogb'), betas.map(b => [b, 'β = ' + b]), OGB, k => { OGB = k; drawGrowth(); });
  const rows = og.rows[OGB] || [];
  $('ogcap').innerHTML = `β = ${esc(OGB)} (β_c = 0.4407). Each pair of bars is one diagonal, labelled by its first box (N₀, n₀) and the largest k computed. Logarithmic. Read from <code>_out_opening_growth.txt</code>.`;
  bars($('c4c'), {w: 1100, h: 300, b: 52, y: {log: true, min: 1e-9, max: 50, label: 'route value', ticks: [1e-9, 1e-6, 1e-3, 1, 10]}, cats: rows.map(r => ({label: `(${r.box[0]}, ${r.box[1]})\nk ≤ ${r.kmax}`,
    bars: [{v: r.gv, color: r.okg ? C(2) : 'var(--line)', tip: `growth route: c = ${r.c}, value ${r.gv}${r.okg ? ' < 1' : ''}`, text: ''}, {v: r.sv, color: r.oks ? C(1) : 'var(--line)', tip: `square route: K = ${r.K}, value ${r.sv}${r.oks ? ' < 1' : ''}`, text: ''}]}))});
  const cols = [C(1), C(2), C(4), C(3)];
  const G = og.seqs.map((q, i) => ({pts: q.g.map((v, k) => [k, v, 'g_' + k + ' = ' + v]), line: true, color: cols[i % 4], r: 3.2}));
  const Q = og.seqs.map((q, i) => ({pts: q.q.map((v, k) => [k, v, 'q_' + k + ' = ' + v]), line: true, color: cols[i % 4], r: 3.2}));
  const lg = og.seqs.map((q, i) => `<span style="color:${cols[i % 4]}"><i class="ln"></i>β = ${esc(q.beta)}, (N₀, n₀) = (${q.box})</span>`).join('');
  plot($('c4d'), {x: {min: 0, max: 5, label: 'k'}, y: {min: 0, max: 6.5, label: 'g_k'}, hlines: [{y: 2, label: 'extensive, 2', color: 'var(--muted)'}], series: G}); $('lg4d').innerHTML = lg;
  plot($('c4e'), {x: {min: 0, max: 5, label: 'k'}, y: {min: 0, max: 4, label: 'q_k'}, series: Q}); $('lg4e').innerHTML = lg;
  $('ognote').innerHTML = 'From the run: <i>' + esc(og.summary) + '</i>. Free lattice scalar (Part B), the largest D(N, 2n)/D(N, n): ' + og.partB.map(r => `d = ${r[0]}, m = ${r[1]}: ${r[2]}`).join('; ')
    + ' (never above 2^d). ℤ₂ gauge tori (Part C), first step only: growth route ' + og.partC.map(r => `${fmt(r[4], 2)} at β = ${r[0]}`).join(', ') + '. Finite sizes; no statement about larger k follows (the run\'s own words).';
}
function drawTransverse(){
  const tg = D.tg, betas = Object.keys(tg.p2), cols = [C(1), C(3), C(2), C(4), C(5), C(6), 'var(--muted)', 'var(--ink)'];
  const S2 = betas.map((b, i) => ({pts: tg.p2[b].map(r => [r[0], r[1], `β = ${b}, w = ${r[0]}: ${r[1]} (at N = ${r[2]})`]), line: true, color: cols[i % cols.length], r: 3}));
  plot($('c4f'), {x: {min: 2, max: 6, label: 'w (side doubled to 2w)'}, y: {min: 0.5, max: 2000, log: true, label: 'max_N D(N, 2w)/(2D(N, w))', ticks: [1, 10, 100, 1000], fmt: v => fmt(v)},
    hlines: [{y: 1, label: '1', color: 'var(--muted)'}], series: S2});
  $('lg4f').innerHTML = betas.map((b, i) => `<span style="color:${cols[i % cols.length]}"><i class="ln"></i>β = ${esc(b)}</span>`).join('');
  const ts = Object.keys(tg.p3); if (!ts.includes(TGT)) TGT = ts[ts.length - 1];
  btns($('tgb'), ts.map(t => [t, 'aspect N = ' + t + '·w']), TGT, k => { TGT = k; drawTransverse(); });
  const P3 = tg.p3[TGT] || {}, b3 = Object.keys(P3);
  plot($('c4g'), {x: {min: 2, max: 6, label: 'w'}, y: {min: 0, max: 3.2, label: 'D(N, 2w)/(2D(N, w)), N = t·w'}, hlines: [{y: 1, label: '1', color: 'var(--muted)'}],
    series: b3.map((b, i) => ({pts: P3[b].map(r => [r[0], r[1], `β = ${b}, w = ${r[0]}: ${r[1]}, D = ${r[2]}`]), line: true, color: cols[i % cols.length], r: 3}))});
  $('lg4g').innerHTML = b3.map((b, i) => `<span style="color:${cols[i % cols.length]}"><i class="ln"></i>β = ${esc(b)}</span>`).join('');
  $('tgnote').innerHTML = 'ℤ₂ gauge, 3D, slice 2×2 → 4×4 (Part 1 of the run): D(N, 4×4)/D(N, 2×2) at N = 1, 2 is ' + tg.p1.map(r => `${fmt(r[1], 3)}, ${fmt(r[2], 3)} at β = ${r[0]}`).join('; ') + ', against the extensive value 4. Finite sizes only, not a proof of anything (OpeningTrace\'s words).';
}
function drawTall(){
  const tb = D.tb, bp = +$('bp').value, c = +$('c2').value, rho = 0.5, Lk = 8, E = 24;
  $('bpv').textContent = fmt(bp); $('Lv').textContent = Lk; $('Ev').textContent = E; $('c2v').textContent = c; $('r2v').textContent = rho;
  const Np = 1 + (2 * bp * E + Math.log(8 * c / rho)) * Math.exp(2 * bp * Lk);
  $('st4b').innerHTML = stat(fmt(Math.exp(-2 * bp * Lk)), 'Doeblin floor e^(−2β·#L)') + stat(fmt(1 - Math.exp(-2 * bp * Lk)), 'ratioR = 1 − e^(−2β·#L)') + stat(fmt(Math.ceil(Np)), 'a sufficient N₀ (formula)')
    + stat(fmt(1 - Math.exp(Math.log(rho) / Math.ceil(Np))), 'one minus the ratio delivered, 1 − e^(log ρ/N₀)');
  const cols = [C(1), C(3), C(4)];
  const S = [0, 1, 2].map(i => ({pts: tb.filter(r => r.N0[i]).map(r => [r.beta, r.N0[i], `β = ${r.beta}, side ${i + 2}: N₀ = ${r.N0[i]}`]), line: true, color: cols[i], r: 3.2}));
  S.push({pts: tb.map(r => [r.beta, r.proved, `β = ${r.beta}: proved-formula period ${r.proved}`]), color: C(2), r: 3.6});
  plot($('c4h'), {x: {min: 0, max: 1.6, label: 'β'}, y: {min: 0.7, max: 1e13, log: true, label: 'N₀', fmt: efmt, ticks: decTicks(0, 13, 2)}, vlines: [{x: 0.76, label: 'transition', color: 'var(--muted)'}], series: S});
  plot($('c4i'), {x: {min: 0, max: 1.6, label: 'β'}, y: {min: 0, max: 1.02, label: 'λ₂/λ₁'}, vlines: [{x: 0.76, label: 'transition', color: 'var(--muted)'}],
    series: [0, 1, 2].map(i => ({pts: tb.map(r => [r.beta, r.r[i], `β = ${r.beta}, side ${i + 2}: ${fmt(r.r[i])}`]), line: true, color: cols[i], r: 3.2}))});
  const qc = [C(1), C(3), C(5), C(2), C(4), C(6)];
  plot($('c4j'), {w: 1100, h: 320, x: {min: 1, max: 1000, log: true, label: 'N₀', fmt: v => fmt(v)}, y: {min: 1e-60, max: 1e32, log: true, label: 'q(N₀)', ticks: decTicks(-60, 30, 15), fmt: efmt},
    hlines: [{y: 4, label: 'c = 4', color: 'var(--open)'}], vlines: tb.filter(r => r.N0[0] && r.N0[0] > 1).map((r, i) => ({x: r.N0[0], label: 'β = ' + r.beta, color: qc[tb.indexOf(r) % 6]})),
    series: tb.map((r, i) => ({pts: r.q.filter(p => p[1] > 0).map(p => [p[0], p[1], `β = ${r.beta}, N₀ = ${p[0]}: q = ${fmt(p[1])}`]), line: true, color: qc[i % 6], r: 3}))});
  $('lg4j').innerHTML = tb.map((r, i) => `<span style="color:${qc[i % 6]}"><i class="ln"></i>β = ${r.beta}</span>`).join('');
  $('st4c').innerHTML = tb.map(r => stat(r.both.length ? 'from ' + r.both[0] : 'none', `β = ${r.beta}: N₀ ≤ 2000 with (b) and (a)'s first step`)).join('');
}

// ---------------------------------------------------------------- §5: the blocks
function drawBlocks(){
  if (!$('z')) return;
  const z = +$('z').value, p = pw(z), c = +$('cb').value, per = +$('per').value;
  $('zv').textContent = fmt(z, 3); $('cbv').textContent = fmt(c); $('perv').textContent = per;
  const lam = spectrum(), n = SP.n, pn = pof(lam, n);
  const A = [], Bm = [], Tr = [];
  for (let b = 1; b <= 9; b++){ A.push([b, 2 * Math.pow(p * Math.exp(p), b), `b = ${b}: ${fmt(2 * Math.pow(p * Math.exp(p), b))}`]); Bm.push([b, 2 * Math.pow(pn * Math.exp(pn), b)]); Tr.push([b, pof(lam, b * n), `p(${b}·${n}) = ${fmt(pof(lam, b * n))}`]); }
  const ymin = Math.max(1e-60, Math.min(...A.concat(Bm, Tr).map(q => q[1]).filter(v => v > 0)) / 5);
  plot($('c5a'), {x: {min: 1, max: 9, label: 'block b', ticks: [1, 2, 3, 4, 5, 6, 7, 8, 9]}, y: {min: ymin, max: 1e3, log: true, label: 'bound on p(bN)', fmt: efmt, ticks: decTicks(Math.ceil(LOG10(ymin)), 3, Math.max(1, Math.ceil((3 - LOG10(ymin)) / 7)))},
    series: [{pts: A, line: true, color: C(1), r: 0}, {pts: A.filter(q => q[0] % 2 === 1 && q[0] >= 3), color: C(1), r: 4}, {pts: Bm, line: true, color: C(2), dash: true}, {pts: Tr.filter(q => q[1] > 0), color: C(3), r: 3.4, open: true}]});
  const Ab = []; for (let b = 2; b <= 9; b++) Ab.push([b, Math.pow(2 * c * Math.exp(b), 1 / (b - 1)), `b = ${b}: A ≥ ${fmt(Math.pow(2 * c * Math.exp(b), 1 / (b - 1)))}`]);
  plot($('c5b'), {x: {min: 2, max: 9, label: 'block b', ticks: [2, 3, 4, 5, 6, 7, 8, 9]}, y: {min: 0, max: Math.max(4 * c, Ab[0][1]) * 1.15, label: 'least A'}, hlines: [{y: 4 * c, label: '4c (OpeningTrace)', color: 'var(--muted)'}],
    series: [{pts: Ab, line: true, color: C(4), r: 3.4}]});
  const v2 = x => { let k = 0; while (x % 2 === 0 && x > 0){ x /= 2; k++; } return k; }, blocks = [3, 5, 3, 7]; let side = per; const sides = [per];
  blocks.forEach(b => { side *= b; sides.push(side); });
  $('st5').innerHTML = stat(fmt(2 * p * Math.exp(p)), '2p·e^p, the bound at b = 1') + stat(fmt(2 * Math.pow(p * Math.exp(p), 3)), 'b = 3') + stat(fmt(pn), 'p(n) of the §1 spectrum') + stat(fmt(pof(lam, 3 * n)) + ' ≤ ' + fmt(2 * Math.pow(pn * Math.exp(pn), 3)), 'p(3n) ≤ 2(p e^p)³, §1 spectrum');
  $('st5b').innerHTML = stat(fmt(Math.pow(2 * c * Math.exp(3), 0.5)), 'least A at b = 3: √(2c e³)') + stat(fmt(2 * c * Math.exp(2)), 'least A at b = 2: 2e²c') + stat(fmt(4 * c), "OpeningTrace's 4c")
    + stat(sides.join(' → '), 'sides, period ' + per + ', blocks ' + blocks.join(', ')) + stat('2^' + v2(per), 'power of two in every side');
}

// ---------------------------------------------------------------- §6: the laboratory
let LABS = 0;
function drawLab(){
  const st = D.st, rows = st.rows;
  plot($('c6a'), {x: {min: 0, max: 1.05, label: 'β'}, y: {min: 1e-4, max: 30, log: true, label: 'Δ₃(2)', fmt: efmt}, hlines: [{y: Math.pow(2, -10), label: '2⁻¹⁰', color: C(5)}, {y: Math.pow(4, -6), label: '2⁻¹² = θ₃', color: 'var(--open)'}],
    series: [{pts: rows.map(r => [r.beta, r.delta3, `β = ${r.beta}: Δ₃ = ${fmt(r.delta3)}, r₀(4×4) = ${fmt(r.r0)}, ξ = ${fmt(r.xi)}`]), line: true, color: C(1), r: 3.4}]});
  const r0 = st.r0, cols = [C(1), C(3), C(2), C(4), C(5), C(6)];
  if (r0.rows){ plot($('c6b'), {x: {min: -0.3, max: r0.sides.length - 0.7, label: 'slice', ticks: r0.sides.map((_, i) => i), fmt: v => r0.sides[Math.round(v)] || ''}, y: {min: 1e-3, max: 1, log: true, label: 'r₀ = λ₂/λ₁', fmt: v => fmt(v)},
      series: r0.rows.map((r, i) => ({pts: r.slice(1).map((v, j) => [j, v, `β = ${r[0]}, ${r0.sides[j]}: ${v}`]), line: true, color: cols[i % 6], r: 3.2}))});
    $('lg6b').innerHTML = r0.rows.map((r, i) => `<span style="color:${cols[i % 6]}"><i class="ln"></i>β = ${r[0]}</span>`).join(''); }
  const names = ['2×2', '3×3', '4×4'];
  btns($('labb'), names.map((t, i) => [String(i), 'slice ' + t]), String(LABS), k => { LABS = +k; drawLab(); });
  const pc = [C(1), C(3), C(4)], ser = [], bnd = [];
  [0, 1, 2].forEach(j => { const pts = rows.filter(r => r.p[LABS][j] !== undefined).map(r => [r.beta, r.p[LABS][j], `β = ${r.beta}: p(${2 ** j}) = ${fmt(r.p[LABS][j])}`]);
    if (pts.length) ser.push({pts, line: true, color: pc[j], r: 3.4});
    if (j > 0) rows.forEach(r => { const a = r.p[LABS][j - 1], b = r.p[LABS][j]; if (b !== undefined && a <= 0.25) bnd.push([r.beta, 4 * a * a, `β = ${r.beta}: 4p(${2 ** (j - 1)})² = ${fmt(4 * a * a)} ≥ p(${2 ** j}) = ${fmt(b)}`]); }); });
  ser.push({pts: bnd, color: 'var(--muted)', open: true, r: 4.2});
  plot($('c6c'), {w: 1100, h: 320, x: {min: 0, max: 1.05, label: 'β'}, y: {min: 1e-16, max: 20, log: true, label: 'p(n)', ticks: decTicks(-16, 1, 2), fmt: efmt},
    hlines: [{y: 0.25, label: '¼', color: 'var(--muted)'}, {y: Math.log(4), label: 'log 4', color: C(5)}], series: ser});
  $('labnote').innerHTML = 'The run reports all its checks passed: ' + esc(String(st.checks)) + ' (from <code>doubling_defect_z2.json</code>).';
}

['m', 'M', 'k', 'n'].forEach(id => $(id).addEventListener('input', drawTrace));
['d', 'x0', 'side'].forEach(id => $(id).addEventListener('input', drawRecursion));
['N0', 'n0', 'c', 'rho', 'y0'].forEach(id => $(id).addEventListener('input', drawTime));
['bp', 'c2'].forEach(id => $(id).addEventListener('input', drawTall));
['z', 'cb', 'per'].forEach(id => $(id).addEventListener('input', drawBlocks));
drawTrace(); drawRecursion(); drawTime(); drawGrowth(); drawTransverse(); drawTall(); drawLab();
'''
    anchors = [('trace', '1 · The defect'), ('evenodd', '2 · Even and odd'), ('recursion', '3 · The recursion'),
               ('time', '4 · Two inputs'), ('blocks', '5 · Odd blocks'), ('lab', '6 · Laboratory'),
               ('terminal', '7 · To the terminal'), ('not', 'What is not here')]
    foot = V.footer('The pictures are computed in the browser (float64) from the formulas of the Lean statements named '
                    'beside them: pictures of the definitions, not receipts and not statuses. The numbers of the runs '
                    'are read from <code>scratch_small_torus/</code>, <code>scratch_opening_growth/</code>, '
                    '<code>scratch_opening_size/</code> and <code>scratch_opening_trace/</code> when this page is written.')
    V.write('trace.html', V.page('trace.html', 'ym_gap · the trace route', anchors, body, foot, blob, script))


if __name__ == '__main__':
    main()
