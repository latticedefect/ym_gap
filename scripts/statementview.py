#!/usr/bin/env python3
"""scripts/statementview.py — write dag/viewer/statement.html: the mass gap statement, as the Lean states it.

What the page draws, section by section:

1. The terminal `YangMills.JointExistenceWithGap` (YMGap/MassGap.lean): their `JointExistence` with one more
   conclusion, `T.theory.HasMassGap Δ`; their theorem is proved, the addition rests on the one `sorry`. Their proof
   P1–P9 as a pipeline, read from PLAN.md's table, with the rows whose "what a gap still needs" asks for a rate marked.
2. The gap in momentum space (MassGap, LorentzGap, Boost, ZeroMomentumGap): the forward cone, the hyperboloid, the
   empty region `belowGap Δ`, the energy strip, a boost of `belowGap_forwardCone_cover` and of `nearZero_cover`.
3. The gap in Euclidean time (EuclideanGap, ComplexTime, BlockContraction, PhaseGap): `‖e^{−tH}y − P_D y‖` for a model
   spectrum with and without a gap, against the bound of `norm_E_sub_orth_le`; the complex-time bound.
4. `GapAbove` as the polynomial `(1 − T)(κ − T)` on a draggable model spectrum (SecondDifference).
5. The forms of the open statement: the closed statements of the limit family, their arrows read from
   dag/statements.jsonl, coloured by computed status; the predicate-level equivalences; a log-convex loss sequence
   (`lower_of_not_contract`, OpeningWord).
6. `FiniteVolumeGap.finite_volume_gap`: the constant `1 − e^{−2β·#links}` against the volume, with the exact ℤ₂ runs of
   scratch_small_torus/ read from their JSON for scale; PLAN.md's row Γ8 as written.
7. The phases (PhaseUniqueness, PhaseGap): what they give, and "The argument" of PhaseGap as written.
8. What is not here: the modules' own passages, as written.

Every picture is computed in the browser (float64) from the formula of a named Lean statement, on a model spectrum
chosen with sliders where one is needed: a picture of the definition, not a receipt and not a status. Every status is
read from Lean's output through scripts/viewlib.py; the arrows of section 5 are those of dag/statements.jsonl.
No library: HTML, CSS and JS inline. Run from the ym_gap folder with /usr/bin/python3 (standard library only).

Helpers of this script that viewlib does not have: `defn` (a definition that is not a statement, shown by its source
line, with no status), `plan_row`, `row_html`, `not_here`, `stmt_diagram` (the SVG of section 5)."""
import html
import json
import os
import re

import viewlib as V

DOCS = ['MassGap', 'GapSupport', 'EnergyGap', 'LorentzGap', 'Boost', 'ZeroMomentumGap', 'EuclideanGap', 'ComplexTime',
        'Reduction', 'PhaseUniqueness', 'PhaseGap', 'Challenge', 'SecondDifference', 'LossContraction', 'OpeningWord',
        'KreinPencil', 'ReplicaArea', 'SmearedVectors', 'BlockContraction', 'LatticeContraction', 'ConstructedVectors',
        'ConstructedTransfer', 'TheirTheorem', 'FiniteVolumeGap', 'EigenRatio', 'FirstEigenvalue',
        'PositiveEigenfunction']


# ------------------------------------------------------------------------------------------------------- helpers
def defn(module, name):
    """A definition of YMGap/<module>.lean that is not a statement (a set, a function): its source line, as written.
    It carries no status; the reading of dag/ lists statements and theorems only."""
    try:
        with open(V.P('YMGap', module + '.lean'), encoding='utf-8') as f:
            src = f.read()
    except OSError:
        src = ''
    m = re.search(r'^(?:noncomputable )?def ' + re.escape(name) + r'\b[^\n]*(?:\n  [^\n]+)*', src, re.M)
    line = m.group(0) if m else f'(no definition {name} found in YMGap/{module}.lean)'
    return (f'<div class="ctx"><span class="mono">{html.escape(name)}</span> '
            f'<span class="badge v-inc">definition, no status</span>'
            f'<pre class="cc">{html.escape(line)}</pre></div>')


def plan_row(section, first_header, key):
    s = V.section_of(('PLAN.md',), section)
    if s is None:
        return None, None
    rows = V.table_of(s['text'], first_header)
    for r in rows[1:]:
        if r and r[0].startswith(key):
            return rows[0], r
    return (rows[0] if rows else None), None


def row_html(head, row):
    if not row:
        return '<p class="note">The row was not found in PLAN.md.</p>'
    return ('<div class="tbl"><table><tbody>'
            + ''.join(f'<tr><th style="width:190px">{V.inline(h) or "&nbsp;"}</th><td>{V.inline(c)}</td></tr>'
                      for h, c in zip(head, row))
            + '</tbody></table></div>')


def doc_part(module, starts, open_=False):
    for d in V.module_doc(module):
        if d['plain'].startswith(starts):
            op = ' open' if open_ else ''
            return (f'<details class="wr"{op}><summary><code>YMGap/{module}.lean</code>: {d["h"] or "header"}</summary>'
                    f'{d["html"]}</details>')
    return f'<p class="note">No section "{starts}" in the docstring of YMGap/{module}.lean.</p>'


NOT_HEADS = ('What is not here', 'What is open', 'What this is not', 'What this gives and what it does not')


def not_here(modules):
    out = []
    for m in modules:
        for d in V.module_doc(m):
            if d['plain'].startswith(NOT_HEADS):
                out.append(f'<details class="wr"><summary><code>YMGap/{m}.lean</code>: {d["h"]}</summary>{d["html"]}</details>')
    return ''.join(out)


def para_after(text, marker):
    """The paragraph of `text` that starts with `marker` (markdown), as written."""
    for p in re.split(r'\n\s*\n', text):
        if p.strip().startswith(marker):
            return p.strip()
    return ''


# ------------------------------------------------------------------------ section 5: the diagram of statements
NODES = {   # name: (x, y) centre in the drawing; the layout is the page's, the arrows and colours are Lean's
    'OneScaleInequality': (500, 48),
    'OneScaleGap': (200, 150), 'VacuumUnique': (770, 150),
    'WordDyadicDrop': (82, 300), 'WordLossRate': (248, 300), 'WordLossContraction': (430, 300),
    'MixedWordDecay': (612, 300), 'WordCompressionRate': (790, 300),
    'ConstructedUniformClustering': (1010, 48),
    'ConstructedLatticeContraction': (1010, 150), 'ConstructedBlockContraction': (1010, 225),
    'ConstructedAreaContraction': (1010, 300), 'ConstructedKreinIndexOne': (1010, 375),
    'ConstructedLatticeArea': (1010, 450),
    'JointExistenceWithGap': (560, 560), 'JointExistence': (560, 635),
}
BUS_X = 880      # the lane the doors of the right column run down to the terminal
FILL = {'b-sealed': ('var(--sealed-bg)', 'var(--sealed)'), 'b-open': ('var(--open-bg)', 'var(--open)'),
        'b-live': ('var(--live-bg)', 'var(--live)'), 'b-hyp': ('var(--equiv-bg)', 'var(--equiv)'),
        'v-inc': ('var(--panel)', 'var(--muted)')}


def stmt_diagram():
    """The closed statements of NODES with every arrow between them that dag/statements.jsonl records: (svg, rows of
    the edge table, the equivalence classes). Numbers on the arrows index the table below the drawing."""
    L = V.lean()
    full = {n: V.resolve(n) for n in NODES}
    full = {n: f for n, f in full.items() if f in L['S']}
    back = {f: n for n, f in full.items()}
    pairs = {}                     # (a, b) -> list of (theorem, with)
    for n, f in full.items():
        for i in L['S'][f].get('implies', []):
            if i['to'] in back:
                pairs.setdefault((n, back[i['to']]), []).append((i['by'], i['with']))
    # equivalence classes: strongly connected parts of the arrows with no second hypothesis
    plain = {k for k, v in pairs.items() if any(not w for _, w in v)}
    reach = {n: {n} for n in full}
    changed = True
    while changed:
        changed = False
        for a, b in plain:
            new = reach[b] - reach[a]
            if new:
                reach[a] |= new
                changed = True
    classes = []
    for n in full:
        cls = sorted(m for m in full if m in reach[n] and n in reach[m])
        if len(cls) > 1 and cls not in classes:
            classes.append(cls)
    # one drawn edge per unordered pair
    drawn, rows = [], []
    seen = set()
    for (a, b), thms in sorted(pairs.items(), key=lambda kv: (NODES[kv[0][0]][1], NODES[kv[0][0]][0])):
        key = frozenset((a, b))
        if key in seen:
            continue
        seen.add(key)
        both = (b, a) in pairs
        ths = thms + (pairs[(b, a)] if both else [])
        uniq = []
        for t, w in ths:
            if (t, tuple(w)) not in [(u, tuple(x)) for u, x in uniq]:
                uniq.append((t, w))
        dashed = all(w for _, w in uniq)
        k = len(drawn) + 1
        drawn.append((k, a, b, both and (a, b) in plain and (b, a) in plain, dashed, uniq))
        sym = '⟹'
        if both:
            fwd, rev = (a, b) in plain, (b, a) in plain
            sym = '⟺' if fwd and rev else ('⟹; ⟸ with a second hypothesis' if fwd else '⟸; ⟹ with a second hypothesis')
        rows.append((k, a, b, sym, uniq))

    def size(n):
        return 7.0 * len(n) + 18, 30

    def clip(a, b):
        (x0, y0), (x1, y1) = NODES[a], NODES[b]
        w, h = size(a)
        dx, dy = x1 - x0, y1 - y0
        if dx == 0 and dy == 0:
            return x0, y0
        t = min((w / 2 + 3) / abs(dx) if dx else 1e9, (h / 2 + 3) / abs(dy) if dy else 1e9)
        return x0 + dx * t, y0 + dy * t

    s = ['<defs><marker id="ah" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">'
         '<path d="M0,0 L10,5 L0,10 z" fill="var(--muted)"/></marker></defs>']
    # the classes as soft frames
    for cls in classes:
        xs = [NODES[n][0] for n in cls]
        ys = [NODES[n][1] for n in cls]
        ws = [size(n)[0] for n in cls]
        x0 = min(x - w / 2 for x, w in zip(xs, ws)) - 12
        x1 = max(x + w / 2 for x, w in zip(xs, ws)) + 12
        y0, y1 = min(ys) - 30, max(ys) + 30
        s.append(f'<rect x="{x0:.0f}" y="{y0:.0f}" width="{x1 - x0:.0f}" height="{y1 - y0:.0f}" rx="14" fill="none" '
                 f'stroke="var(--equiv)" stroke-dasharray="3 4" stroke-width="1.2"/>'
                 f'<text x="{x0 + 8:.0f}" y="{y1 - 6:.0f}" style="fill:var(--equiv)">equivalent, by theorems ({len(cls)})</text>')
    for k, a, b, iff, dashed, uniq in drawn:
        (xa, ya), (xb, yb) = NODES[a], NODES[b]
        p0, p1 = clip(a, b), clip(b, a)
        tipt = ' · '.join(V.short(t) + (' (with ' + ', '.join(V.short(x) for x in w) + ')' if w else '') for t, w in uniq)
        dash = ' stroke-dasharray="5 4"' if dashed else ''
        mk = 'marker-end="url(#ah)"' + (' marker-start="url(#ah)"' if iff else '')
        T = 'JointExistenceWithGap'
        if b == T and xa >= BUS_X:                 # the right column: along the lane to the terminal
            wa, wt = size(a)[0], size(T)[0]
            d = f'M{xa - wa / 2 - 2:.1f},{ya:.1f} H{BUS_X} V{yb:.1f} H{xb + wt / 2 + 3:.1f}'
            mx, my = (xa - wa / 2 + BUS_X) / 2, ya
            mk = 'marker-end="url(#ah)"'
        elif ya == yb and abs(xa - xb) > 200:       # far along one row: an arc above
            bend = 40 + abs(xa - xb) * 0.12
            cx, cy = (xa + xb) / 2, ya - bend
            q0 = (xa + (8 if xb > xa else -8), ya - 15)
            q1 = (xb - (8 if xb > xa else -8), yb - 15)
            d = f'M{q0[0]:.1f},{q0[1]:.1f} Q{cx:.1f},{cy:.1f} {q1[0]:.1f},{q1[1]:.1f}'
            mx, my = (q0[0] + 2 * cx + q1[0]) / 4, (q0[1] + 2 * cy + q1[1]) / 4
        elif xa == xb and abs(ya - yb) > 110:      # far along the column: an arc to the right
            bend = 40 + abs(ya - yb) * 0.25
            cx, cy = xa + max(size(a)[0], size(b)[0]) / 2 + bend, (ya + yb) / 2
            q0 = (xa + size(a)[0] / 2 + 2, ya)
            q1 = (xb + size(b)[0] / 2 + 2, yb)
            d = f'M{q0[0]:.1f},{q0[1]:.1f} Q{cx:.1f},{cy:.1f} {q1[0]:.1f},{q1[1]:.1f}'
            mx, my = (q0[0] + 2 * cx + q1[0]) / 4, (q0[1] + 2 * cy + q1[1]) / 4
        else:
            d = f'M{p0[0]:.1f},{p0[1]:.1f} L{p1[0]:.1f},{p1[1]:.1f}'
            f = 0.8 if (b == T and ya < 200) else 0.5   # the long doors from the top: number near the terminal
            mx, my = p0[0] + f * (p1[0] - p0[0]), p0[1] + f * (p1[1] - p0[1])
        s.append(f'<path d="{d}" fill="none" stroke="var(--muted)" stroke-width="1.2"{dash} {mk} '
                 f'data-tip="{html.escape(tipt)}"/>')
        s.append(f'<g data-tip="{html.escape(str(k) + ": " + tipt)}"><circle cx="{mx:.1f}" cy="{my:.1f}" r="8" fill="var(--panel)" '
                 f'stroke="var(--muted)"/><text x="{mx:.1f}" y="{my + 3.5:.1f}" text-anchor="middle" '
                 f'style="font-size:9.5px">{k}</text></g>')
    for n, f in full.items():
        x, y = NODES[n]
        w, h = size(n)
        cls = V.status_of(f)[2]
        lab = V.status_of(f)[1]
        bg, fg = FILL.get(cls, FILL['v-inc'])
        term = n == 'JointExistenceWithGap'
        s.append(f'<a href="index.html#/stmt/{html.escape(f)}"><g data-tip="{html.escape(V.short(f) + ": " + lab)}">'
                 f'<rect x="{x - w / 2:.1f}" y="{y - h / 2:.1f}" width="{w:.1f}" height="{h}" rx="{15 if term else 7}" '
                 f'fill="{bg}" stroke="{fg}" stroke-width="{2.2 if term else 1.4}"/>'
                 f'<text x="{x:.1f}" y="{y + 4:.1f}" text-anchor="middle" class="ink" '
                 f'style="font-family:var(--mono);font-size:11.5px">{html.escape(n)}</text></g></a>')
    svg = (f'<svg class="pic" viewBox="0 0 1260 670" role="img" aria-label="The closed statements of the limit and their '
           f'arrows">{"".join(s)}</svg>')
    return svg, rows, classes


# ------------------------------------------------------------------------------------------------------ the page
def main():
    L = V.lean()
    plan_p = V.section_of(('PLAN.md',), 'The OpenAI proof')
    prow = V.table_of(plan_p['text'], '#') if plan_p else []
    one_line = para_after(plan_p['text'], '**In one line.**') if plan_p else ''
    attack = V.section_of(('PLAN.md',), 'The attack')
    obj = ''
    if attack:
        i = attack['text'].find('### The object')
        obj = para_after(attack['text'][i:].split('\n', 1)[1], 'A rate.') if i >= 0 else ''
    g8h, g8 = plan_row('What the record says the gap is', '', 'Γ8')
    chain = ''
    for d in V.module_doc('Challenge'):
        for p in re.split(r'\n\s*\n', d['text']):
            if p.strip().startswith('So `OneScaleInequality'):
                chain = p.strip()

    # P1–P9 as cards
    head = prow[0] if prow else []
    pipe, prows = [], []
    for r in prow[1:]:
        m = re.search(r'\*\*(.+?)\*\*', r[1])
        title = m.group(1).rstrip('.') if m else r[1][:40]
        rate = 'rate' in r[4]
        prows.append({'k': r[0], 'html': row_html(head, r)})
        pipe.append(f'<button class="pp{" rate" if rate else ""}" data-p="{len(prows) - 1}"><b>{html.escape(r[0])}</b>'
                    f'<span>{V.inline(title)}</span>{"<i>no rate</i>" if rate else ""}</button>')
    pipe_html = '<span class="arr">→</span>'.join(pipe)

    # the exact Z2 runs, read from their JSON
    runs = []
    pth = V.P('scratch_small_torus', '_out', 'small_torus_z2_main.json')
    if os.path.exists(pth):
        with open(pth, encoding='utf-8') as f:
            for r in json.load(f):
                runs.append({'dims': r['dims'], 'beta': r['beta'], 'L': r['L'], 'r0': r['ratio_zero'],
                             'rf': r['ratio_flux']})
    betas = sorted({r['beta'] for r in runs})

    svg, erows, classes = stmt_diagram()
    etable = ('<div class="tbl"><table><thead><tr><th>#</th><th>from</th><th></th><th>to</th><th>by (Lean)</th></tr>'
              '</thead><tbody>'
              + ''.join(f'<tr><td class="n">{k}</td><td>{V.stmt(a)}</td><td>{html.escape(both)}</td><td>{V.stmt(b)}</td>'
                        f'<td>{"<br>".join(V.stmt(t) + ((" <span class=note>with " + ", ".join(html.escape(V.short(x)) for x in w) + "</span>") if w else "") for t, w in uniq)}</td></tr>'
                        for k, a, b, both, uniq in erows)
              + '</tbody></table></div>')
    cls_html = ''.join('<p class="li"><span class="mk">•</span> ' + ' ⟺ '.join(V.stmt(n) for n in c) + '</p>'
                       for c in classes)

    js_section4 = 'kerr.html#rung' if os.path.exists(V.P('dag', 'viewer', 'kerr.html')) else ''
    gap_link = '<a href="gap.html">gap.html</a>' if os.path.exists(V.P('dag', 'viewer', 'gap.html')) else \
        '<span class="mono">gap.html</span> (not yet written)'

    body = f'''
<section id="top">
<h2>The mass gap statement</h2>
<p class="lede">This page is the mathematics of the statement this project is trying to prove, and of the chain of
reductions, each a theorem, from it down to the one open inequality. What the gap is geometrically (the readings
Γ1–Γ12) is drawn on {gap_link}; the Kerr reading of the transfer step on <a href="kerr.html">kerr.html</a>.</p>
<div class="open-note"><b>What is and is not proved.</b> The terminal {V.stmt('JointExistenceWithGap')} is proved
only from the project's one <code>sorry</code>, {V.stmt('wordLossContraction')}. Every other arrow on this page is a
theorem; the cards list each with its status, read from Lean. Nothing here says the gap is proved.</div>
</section>

<section id="terminal">
<h2>1 · The terminal</h2>
<p class="lede">The submission proves {V.stmt('JointExistence')}: for each compact matrix group with simple Lie
algebra there is a family of Wilson lattice theories, and for every sequence of volumes a subsequence and one
hierarchy <span class="mono">T</span> with four properties (the lattice limit, the reconstruction of a Wightman
theory, the operator product expansion, the trace law). The terminal of this project is the same statement with one
more conclusion: the reconstructed theory of the selected phase has a mass gap. In Lean, the only difference is the
last clause <span class="mono">∧ ∃ Δ, T.theory.HasMassGap Δ</span>.</p>
{V.lean_card(['JointExistence', 'JointExistenceWithGap', 'WightmanTheory.HasMassGap'], 'The statements, as Lean prints them')}
<div class="card lean"><h4>The set the gap empties (a definition of YMGap/MassGap.lean)</h4>{defn('MassGap', 'belowGap')}{defn('MassGap', 'energyBelow')}</div>
<p>So <span class="mono">HasMassGap Δ</span> says: <span class="mono">Δ &gt; 0</span>, and the joint energy–momentum
projection of the nonzero momenta with Minkowski square below <span class="mono">Δ²</span> is zero. Their theorem is
proved; the addition is what is open. The project's door from the <code>sorry</code> and the projection back:</p>
{V.lean_card(['theirJointExistence', 'JointExistenceWithGap.toJointExistence', 'jointExistenceWithGap',
              'wordLossContraction', 'jointExistenceWithGap_of_lossContraction', 'HasMassGap.mono', 'HasMassGap.energy',
              'EnergyMomentumMeasure.projection_eq_zero_iff_diagonal'], 'Lean: the terminal, the door from the sorry, the elementary facts')}
<h3>Their proof, point by point (PLAN.md's table; click a point for its row as written)</h3>
<div class="pipe">{pipe_html}</div>
<div id="prow" class="note">Click a point.</div>
<p class="quote">{V.inline(one_line)}</p>
<p class="quote">{V.inline(obj)}</p>
<p class="pic-note">The points marked "no rate" are the rows whose last column ("what a gap still needs from it") asks for a rate; the mark is computed from that column of PLAN.md.</p>
</section>

<section id="momentum">
<h2>2 · A mass gap in momentum space</h2>
<p class="lede">The spectrum condition (<span class="mono">W0.positiveEnergy</span>) puts the energy–momentum of every
state in the forward cone <span class="mono">E ≥ |p|</span>. The vacuum sits at the origin. A state of mass
<span class="mono">m</span> lives on the hyperboloid <span class="mono">E² − |p|² = m²</span>. A mass gap
<span class="mono">Δ</span> empties the region between the cone and the hyperboloid of mass <span class="mono">Δ</span>,
the origin excepted. An energy gap empties only the strip <span class="mono">0 &lt; E &lt; Δ</span>, in one frame. The
step between them is a boost: it moves a momentum along its own hyperboloid, and every nonzero momentum of the cone with
<span class="mono">p² &lt; Δ²</span> is either in the strip already or is carried into it by a boost
({V.stmt('belowGap_forwardCone_cover')}). Covariance of the energy–momentum measure then empties the whole
region ({V.stmt('WightmanTheory.hasMassGap_of_energy_gap')}), and {V.stmt('LorentzInput')} is proved ({V.stmt('lorentzInput_holds')}).
<span class="mono">ZeroMomentumGap</span> goes further: the boost can land in a thin tube <span class="mono">|p| &lt; ε</span>
round the energy axis, so the gap is a statement about the states of small total momentum only.</p>
<div class="controls">
<div class="ctl"><label>gap <span class="mono">Δ</span> = <b id="dlv"></b></label><input type="range" id="dl" min="0.3" max="2" step="0.01" value="1"></div>
<div class="ctl"><label>mass of the test momentum, <span class="mono">m</span> = <b id="mmv"></b></label><input type="range" id="mm" min="0" max="2.6" step="0.01" value="0.6"></div>
<div class="ctl"><label>its rapidity <span class="mono">θ</span> = <b id="thv"></b></label><input type="range" id="th" min="0" max="2.2" step="0.01" value="1.2"></div>
<div class="ctl"><label>tube width <span class="mono">ε</span> = <b id="epv"></b></label><input type="range" id="ep" min="0.04" max="1" step="0.01" value="0.25"></div></div>
<div class="grid2">
<div class="chart"><h4>The (|p|, E) plane</h4><div class="cap">Grey: outside the cone, empty by W0. Orange: <span class="mono">belowGap Δ</span> inside the cone, empty when the theory has the gap Δ. Dashed: the strip <span class="mono">energyBelow Δ</span>; dotted: the tube <span class="mono">nearZero Δ ε</span>.</div><div id="c_cone"></div>
<div class="legend"><span style="color:var(--c1)"><i class="ln"></i>the cone E = |p|</span><span style="color:var(--c2)"><i class="ln"></i>hyperboloid of mass Δ</span><span style="color:var(--c3)"><i class="ln"></i>hyperboloid of mass m</span><span style="color:var(--c4)"><i></i>p, and its boost into the tube</span></div></div>
<div class="chart"><h4>The boost of <span class="mono">nearZero_cover</span></h4><div class="cap">With <span class="mono">η = min(ε, Δ − m)/2</span> and <span class="mono">e^θ = (m + η)/(t + r)</span>, the boosted momentum has energy at most <span class="mono">m + η/2</span> and spatial length at most <span class="mono">η</span> (the module's words). The light-cone coordinates <span class="mono">u = t + r</span>, <span class="mono">v = t − r</span> are scaled by <span class="mono">e^θ</span> and <span class="mono">e^{{−θ}}</span>.</div>
<div class="stats" id="st_cone"></div></div>
</div>
<p class="pic-note">A picture of the definitions <span class="mono">forwardCone</span>, <span class="mono">minkowskiSquare</span>, <span class="mono">belowGap</span>, <span class="mono">energyBelow</span>, <span class="mono">nearZero</span> and of the boost formula of ZeroMomentumGap, in the plane of time and the direction of the momentum. Not a spectrum of any theory.</p>
{V.lean_card(['LorentzInput', 'lorentzInput_holds', 'WightmanTheory.hasMassGap_of_energy_gap', 'WightmanTheory.hasMassGap_iff_energy_gap',
              'belowGap_forwardCone_cover', 'minkowskiSquare_boostCS', 'det_lorentzBoost', 'WightmanTheory.diagonal_onStates',
              'WightmanTheory.diagonal_boost_preimage', 'nearZero_cover', 'WightmanTheory.hasMassGap_of_zero_momentum_gap',
              'WightmanTheory.hasMassGap_iff_zero_momentum_gap'], 'Lean: LorentzGap, Boost, ZeroMomentumGap')}
{doc_part('LorentzGap', 'The argument')}
<h3>The energy gap from decay in imaginary time</h3>
<p>The energy gap itself comes from a Paley–Wiener step: exponential decay at rate <span class="mono">Δ</span> of the
time evolution continued to imaginary time puts the spectral measure of a vector above <span class="mono">Δ</span>
({V.stmt('YM.Paley.supports', 'their YM.Paley.supports')}, with a gap in {V.stmt('YM.Paley.supports_above')}).</p>
{V.lean_card(['YM.Paley.supports_above', 'WightmanTheory.TimeDecay', 'WightmanTheory.energy_gap_of_timeDecay'], 'Lean: GapSupport, EnergyGap')}
</section>

<section id="euclid">
<h2>3 · The same gap in Euclidean time</h2>
<p class="lede">Their Osterwalder–Schrader space of the mixed limit carries a self-adjoint contraction semigroup
<span class="mono">E t = e^{{−tH}}</span>, its fixed space (the ground space, the vacua), and the projection
<span class="mono">orth</span> onto it. Their proof gives <span class="mono">E t x → orth x</span> as
<span class="mono">t → ∞</span>, with no rate ({V.stmt('Semigroup.emerges', 'their Semigroup.emerges')}, P6). A gap is that
convergence with a rate: one step <span class="mono">e^{{−ℓH}}</span> contracting everything off the ground space by
<span class="mono">w &lt; 1</span> gives <span class="mono">‖E t y − orth y‖ ≤ 2w⁻¹e^{{−Δt}}‖y‖</span> with
<span class="mono">Δ = −log w / ℓ</span> ({V.stmt('norm_E_sub_orth_le')}). Below, a vector with spectral
weights on a model spectrum. With a gap the curve is a straight line on the log scale with slope <span class="mono">−Δ</span>;
with a spectrum that accumulates at the vacuum it bends and flattens, slower than every exponential. Both converge.</p>
<div class="controls">
<div class="ctl"><label>gap of the model, <span class="mono">Δ</span> = <b id="egv"></b></label><input type="range" id="eg" min="0.05" max="1.5" step="0.01" value="0.5"></div>
<div class="ctl"><label>no-gap model: density <span class="mono">E^a</span> on <span class="mono">(0, 1]</span>, <span class="mono">a</span> = <b id="eav"></b></label><input type="range" id="ea" min="0" max="4" step="0.05" value="1"></div>
<div class="ctl"><label>one step <span class="mono">ℓ</span> = <b id="elv"></b></label><input type="range" id="el" min="0.2" max="4" step="0.05" value="1"></div></div>
<div class="grid2">
<div class="chart"><h4>‖E t y − orth y‖ against t</h4><div class="cap">Gapped model: energies Δ, Δ + ½, …, Δ + 3, weights ½ᵏ. Dashed: the bound of norm_E_sub_orth_le with w = e^(−Δℓ), the contraction that model has.</div><div id="c_eu"></div>
<div class="legend"><span style="color:var(--c1)"><i class="ln"></i>gapped model</span><span style="color:var(--c1)"><i class="ln" style="border-top-style:dashed"></i>bound 2w⁻¹e^(−Δt)‖y‖</span><span style="color:var(--c2)"><i class="ln"></i>no gap: density E^a</span></div></div>
<div class="chart"><h4>The local rate −d/dt log ‖E t y − orth y‖</h4><div class="cap">With a gap it tends to Δ. Without, it tends to 0, like (a + 1)/(2t).</div><div id="c_eu2"></div></div>
</div>
<div class="stats" id="st_eu"></div>
<h3>Complex time</h3>
<p>With the spectrum condition a mass gap bounds <span class="mono">F(τ) = ∫ e^{{−τE}} dμ_ψ</span> in the whole right
half-plane: <span class="mono">‖F(τ) − μ_ψ{{0}}‖ ≤ μ_ψ(univ) e^{{−Δ Re τ}}</span>, whatever <span class="mono">Im τ</span>
({V.stmt('WightmanTheory.HasMassGap.complexTime')}). On the imaginary axis <span class="mono">F</span> is the real-time
evolution. The real part of the time contracts; the imaginary part turns a phase.</p>
<div class="controls"><div class="ctl"><label>imaginary part of the time, <span class="mono">Im τ</span> = <b id="isv"></b></label><input type="range" id="is" min="0" max="12" step="0.05" value="3"></div></div>
<div class="chart"><h4>|F(t + i s) − μ{{0}}| against t, for the gapped model</h4><div class="cap">Three values of s (0, the slider, twice the slider) and the bound. The model's own spectrum, not a theory's.</div><div id="c_ct"></div>
<div class="legend"><span style="color:var(--c1)"><i class="ln"></i>s = 0</span><span style="color:var(--c3)"><i class="ln"></i>s = slider</span><span style="color:var(--c4)"><i class="ln"></i>s = 2 × slider</span><span style="color:var(--c2)"><i class="ln"></i>μ(univ) e^(−Δt)</span></div></div>
{V.lean_card(['ContractsAt', 'norm_E_le_exp', 'norm_E_le_of_eventually', 'norm_inner_E_sub_le', 'uniqueHeat_of_contractsAt',
              'norm_E_sub_orth_le', 'hasMassGap_of_contractsAt', 'measure_energyBelow_eq_zero_of_laplace',
              'Hierarchy.EuclideanVectors', 'hierarchy_euclideanVectors', 'Hierarchy.DiagonalDecay',
              'Hierarchy.hasMassGap_of_diagonalDecay', 'Hierarchy.hasMassGap_iff_diagonalDecay',
              'WightmanTheory.HasMassGap.complexTime', 'WightmanTheory.W0.complexTime_imaginary'],
             'Lean: BlockContraction, PhaseGap, EuclideanGap, ConstructedVectors, ComplexTime')}
{doc_part('EuclideanGap', 'Why the public fields do not reach it directly')}
</section>

<section id="poly">
<h2>4 · The gap inequality as a polynomial in the transfer step</h2>
<p class="lede">Put <span class="mono">T = e^{{−2ℓH}}</span>, a positive contraction fixing the vacuum. Its spectrum lies
in <span class="mono">[0, κ] ∪ {{1}}</span> exactly when <span class="mono">(1 − T)(κ − T) ≥ 0</span>. On a vector
<span class="mono">u</span> that is the three-term form <span class="mono">κ‖u‖² − (1 + κ)‖e^{{−ℓH}}u‖² + ‖e^{{−2ℓH}}u‖² ≥ 0</span>,
which is {V.stmt('GapAbove')}. No vacuum component is subtracted: the polynomial vanishes at
<span class="mono">T = 1</span>. Drag the eigenvalues of the model spectrum (the dots on the axis); each contributes its
weight times the polynomial, and the form fails as soon as one eigenvalue lies strictly between <span class="mono">κ</span>
and <span class="mono">1</span>.</p>
<div class="controls"><div class="ctl"><label><span class="mono">κ</span> = <b id="kav"></b></label><input type="range" id="ka" min="0.02" max="0.98" step="0.01" value="0.5"></div>
<button class="btn" id="poly_reset">reset the spectrum</button></div>
<div class="grid2">
<div class="chart"><h4>(1 − x)(κ − x) on the eigenvalues x of T</h4><div class="cap">Shaded: the forbidden interval (κ, 1). Sticks: each eigenvalue's term, weight × polynomial. The vacuum at 1 is fixed.</div><div id="c_poly"></div></div>
<div class="chart"><h4>GapAbove on the model, and its three forms on one vector</h4><div class="cap">GapAbove asks the form at every vector; it fails exactly when an eigenvalue lies in (κ, 1), on its eigenvector. On the one vector u whose weights are the dots' (vacuum weight ½), the second difference, the dissipation form and the squares form are the same number, rearranged; a mixed vector can pass while GapAbove fails.</div><div class="stats" id="st_poly"></div></div>
</div>
<div class="eq">GapAbove V ℓ κ :  κ‖u‖² − (1 + κ)‖E_ℓ u‖² + ‖E_2ℓ u‖² ≥ 0                         (the second difference)
gapAbove_iff_dissipation :  ‖E_ℓ u‖² − ‖E_2ℓ u‖² ≤ κ (‖u‖² − ‖E_ℓ u‖²)           (one step's loss contracts by κ)
gapAbove_iff_squares :  ‖(T − c)u‖² ≥ r²‖u‖²,  c = (1 + κ)/2,  r = (1 − κ)/2       (no spectrum in (κ, 1))</div>
<p>The horizon reading of this polynomial (the gap inequality at <span class="mono">κ = 1/q</span> as the horizon function of
the fold rung) is drawn on <a href="{js_section4 or 'kerr.html'}">kerr.html §4</a>.</p>
{V.lean_card(['GapAbove', 'gapAbove_iff_dissipation', 'gapAbove_iff_squares', 'gapAbove_of_contractsAt',
              'contracts_off_ground_of_gapAbove', 'contractsAt_iff_gapAbove_and_uniqueHeat', 'contractsAt_of_gapAbove_of_uniqueHeat',
              'LatticeGapAbove', 'latticeGapAbove_iff_gapAbove', 'hasMassGap_of_gapAbove'], 'Lean: SecondDifference, PhaseGap')}
{doc_part('SecondDifference', 'The gap above the ground space')}
</section>

<section id="forms">
<h2>5 · The forms of the open statement</h2>
<p class="lede">The open statement has many equivalent forms, and the equivalences are theorems. Below, the closed
statements about the limit, with every arrow between them that the Lean reading records (a theorem whose hypothesis is
headed by one and whose conclusion is headed by the other). The colour of a box is its computed status; a click goes to
the statement graph. Dashed arrows need a second hypothesis. The frames are the equivalence classes, computed from the
arrows.</p>
<p class="quote">{V.inline(chain)}</p>
<div class="chart"><h4>Closed statements of the limit, and the terminal</h4><div class="cap">Colours: <span class="badge b-open">open: the sorry</span><span class="badge b-live">from the sorry</span><span class="badge b-hyp">hypothesis</span><span class="badge b-sealed">proved</span>. Hover an arrow for its theorems.</div>{svg}</div>
<h3>The arrows, numbered as drawn</h3>
{etable}
<h3>The equivalence classes</h3>
{cls_html}
<p>Two classes, and they are not joined by an equivalence: the <span class="mono">Word…</span> class quantifies over
every <span class="mono">Final</span>, the <span class="mono">Constructed…</span> class asserts one family (the
quantifier of <code>TheirTheorem.lean</code>). {V.stmt('OneScaleInequality')} reaches both, and it is the conjunction
of a gap statement and a vacuum statement ({V.stmt('oneScaleInequality_iff_gap_and_vacuum')}).</p>
<h3>The forms on the semigroup (predicates)</h3>
<p>The same statement at one scale, on the Osterwalder–Schrader space of a chamber, in its linear-algebra forms: the
pencil <span class="mono">w²‖u‖² − ‖E_ℓu‖²</span> nonnegative off the vacuum; no negative-definite plane of the
pencil (Krein index one); contraction of the area of every pair (the swap-odd part of two copies, where there is no
vacuum); and the same on the lattice family, in both directions.</p>
{V.lean_card(['contractsAt_iff_pencil_nonneg', 'contractsAt_iff_pencil_paid', 'contractsAt_iff_no_negPlane', 'NegPlane',
              'contractsAt_iff_area', 'Swap.contractsAt_iff_even_odd', 'LatticeBlockContraction', 'contractsAt_of_lattice',
              'latticeBlockContraction_of_contractsAt', 'LatticeAreaContraction', 'contractsAt_of_latticeArea',
              'latticeAreaContraction_of_contractsAt', 'latticeGapAbove_iff_gapAbove'],
             'Lean: KreinPencil, ReplicaArea, LatticeContraction, SmearedVectors, SecondDifference')}
<h3>The loss of one word, and why one failure lasts for ever</h3>
<p>For a word <span class="mono">W</span> put <span class="mono">C(t) = S(θW · τ_t W)</span> and
<span class="mono">D_k = Re C(ks) − Re C((k+1)s)</span>. The loss sequence is nonnegative, nonincreasing and
log-convex: <span class="mono">D_{{k+1}}² ≤ D_k D_{{k+2}}</span> ({V.stmt('loss_sq_le')}), so the ratio
<span class="mono">D_{{k+1}}/D_k</span> never decreases. If it exceeds <span class="mono">q</span> once, at a step
<span class="mono">j</span>, then from that step on the sequence stays above a geometric sequence of ratio
<span class="mono">r &gt; q</span> ({V.stmt('lower_of_not_contract')}). So any bound <span class="mono">K qᵐ</span> at
arbitrarily sparse steps forces the contraction at every step ({V.stmt('contract_of_frequently_le_pow')}), and the
dyadic form {V.stmt('WordDyadicDrop')} is equivalent to the open statement. The model below is a vector with weight on
three eigenvalues of one step; its loss is a positive mixture of geometric sequences.</p>
<div class="controls">
<div class="ctl"><label>slowest eigenvalue of one step <span class="mono">e^{{−sE_min}}</span> = <b id="lrv"></b></label><input type="range" id="lr" min="0.3" max="0.995" step="0.005" value="0.8"></div>
<div class="ctl"><label>its weight = <b id="lwv"></b></label><input type="range" id="lw" min="0.0001" max="0.2" step="0.0001" value="0.004"></div>
<div class="ctl"><label>test ratio <span class="mono">q</span> = <b id="lqv"></b></label><input type="range" id="lq" min="0.2" max="0.99" step="0.005" value="0.6"></div></div>
<div class="grid2">
<div class="chart"><h4>log D_k: convex</h4><div class="cap">Dashed: the geometric lower bound rⁿ D_j from the first step j where the ratio exceeds q (r the ratio there), and the sequence q^(n) D_j it beats.</div><div id="c_lc"></div></div>
<div class="chart"><h4>The ratio D_(k+1)/D_k: nondecreasing</h4><div class="cap">It tends to the slowest eigenvalue; past q once, above q for ever.</div><div id="c_lc2"></div></div>
</div>
<div class="stats" id="st_lc"></div>
{V.lean_card(['loss_sq_le', 'loss_offGround', 'contract_of_later', 'loss_contract_of_form', 'mem_groundDecaying_of_loss',
              'lower_of_not_contract', 'contract_of_frequently_le_pow', 'Hierarchy.MixedLossContraction',
              'Hierarchy.MixedDyadicDrop', 'wordLossContraction_iff_mixedWordDecay', 'wordDyadicDrop_iff_lossContraction',
              'wordCompressionRate_iff_lossContraction', 'wordLossRate_iff_lossContraction', 'wordCompression_succ_le'],
             'Lean: LossContraction, OpeningWord')}
{doc_part('LossContraction', 'Where the four words enter')}
</section>

<section id="finite">
<h2>6 · What is proved in every finite volume, and why it is not the gap</h2>
<p class="lede">On their transfer kernel of a time slice, for every <span class="mono">β ≥ 0</span> and in every finite
volume, there is a positive continuous eigenfunction <span class="mono">Ω</span> with eigenvalue <span class="mono">λ &gt; 0</span>,
and on every function orthogonal to the half weight the form of the kernel is at most
<span class="mono">(1 − e^{{−2β·#links}}) λ</span> times the square norm
({V.stmt('FiniteVolumeGap.finite_volume_gap')}): the second eigenvalue is below the first by that factor. The factor
tends to one as the number of links grows, so the mass <span class="mono">−log(1 − e^{{−2β·#links}})</span> tends to
zero. That is the gap of a finite system. What the gap of the theory needs is a bound uniform in the volume. The number
of links of their slice of side <span class="mono">n</span> is <span class="mono">3n³</span> (their
<span class="mono">Tile a n = Row a n × Flat a</span>, <code>YM/Slice/Levels.lean</code>).</p>
<div class="controls"><div class="ctl"><label><span class="mono">β</span> = <b id="fbv"></b> (the couplings of the ℤ₂ runs)</label><input type="range" id="fb" min="0" max="{max(len(betas) - 1, 0)}" step="1" value="{min(3, max(len(betas) - 1, 0))}"></div></div>
<div class="grid2">
<div class="chart"><h4>The proved ratio against the number of links</h4><div class="cap">Line: 1 − e^(−2β·#links), the constant of finite_volume_gap. Dots: λ₂/λ₁ computed exactly on ℤ₂ tori (scratch_small_torus/, read from its JSON): a different gauge group, shown for scale only.</div><div id="c_fv"></div>
<div class="legend"><span style="color:var(--c2)"><i class="ln"></i>proved constant</span><span style="color:var(--c1)"><i></i>ℤ₂ run, no-flux sector r₀</span><span style="color:var(--c5)"><i></i>ℤ₂ run, flux top</span></div></div>
<div class="chart"><h4>The mass it gives, −log(1 − e^(−2β·#links))</h4><div class="cap">Its base-10 logarithm against the side n of their slice. It falls like e^(−6βn³): the mass of a finite system, gone at the volumes of a continuum limit.</div><div id="c_fv2"></div></div>
</div>
<div class="stats" id="st_fv"></div>
<h3>PLAN.md, Γ8, as written</h3>
{row_html(g8h, g8)}
{V.lean_card(['FiniteVolumeGap.finite_volume_gap', 'FiniteVolumeGap.second_eigenvalue_le', 'FiniteVolumeGap.exists_positive_eigenfunction',
              'FiniteVolumeGap.doeblin_heat', 'PositiveEigenfunction.Doeblin', 'PositiveEigenfunction.exists_pos_eigenfunction',
              'EigenRatio.heat_form_le_of_eigenfunction', 'FirstEigenvalue.heat_vacuum_ge', 'FirstEigenvalue.heat_gap_window'],
             'Lean: FiniteVolumeGap, PositiveEigenfunction, EigenRatio, FirstEigenvalue')}
</section>

<section id="phases">
<h2>7 · The phases and the unique vacuum</h2>
<p class="lede">Their limit is a mixture over a compact space of characters, and each phase has a unique vacuum; the
mixed state is not shown to cluster (P7). Two things are proved here. If the mixed state clustered, every phase would
agree with it ({V.stmt('Hierarchy.phase_eq_mixed')}): the assessment's "short calculation". And the gap inequality of
the mixed theory alone, with no statement about its vacuum, gives the mass gap of the selected phase, because a phase is
a character, a character is multiplicative and bounded, and the compression of "word, time t, word" converges to a
product at the rate of the gap ({V.stmt('jointExistenceWithGap_of_gap')}). The vacuum statement
{V.stmt('VacuumUnique')} is then off the route.</p>
{doc_part('PhaseGap', 'The argument', open_=True)}
{V.lean_card(['Hierarchy.phase_eq_mixed', 'Hierarchy.phases_agree', 'atom_sandwich_sub_le', 'character_bound',
              'diagonalDecay_of_off_ground', 'hasMassGap_of_gapAbove', 'jointExistenceWithGap_of_gap', 'phasesAgree_of_uniqueHeat',
              'jointExistenceWithGap_of_gap_and_vacuum'], 'Lean: PhaseUniqueness, PhaseGap, ConstructedPhases, SecondDifference')}
</section>

<section id="reduction">
<h2>The first reduction, kept for the record</h2>
<p class="lede">Before the route above, the terminal was reduced to inputs stated on the public objects: clustering of
the lattice family, its transfer to the continuum, and the spectral step. They are no longer on the route of the
<code>sorry</code>; for the submission's construction the transfer step and the Euclidean vectors are proved.</p>
{V.lean_card(['jointExistenceWithGap_of_inputs', 'jointExistenceWithGap_of_three_inputs', 'spectralInput_of_reconstruction',
              'spectralInput_of_euclidean', 'jointExistenceWithGap_of_vectors', 'hierarchy_timeClusters',
              'jointExistenceWithGap_of_constructedClustering', 'contractsAt_of_timeClusters', 'constructedBlockContraction_of_uniform'],
             'Lean: Reduction, LorentzGap, EuclideanGap, ConstructedTransfer, BlockContraction')}
</section>

<section id="not">
<h2>What is not here</h2>
<p class="lede">The modules drawn on this page say what they do not prove. Their words, as written.</p>
{not_here(DOCS)}
</section>
'''

    script = r'''
const C = k => 'var(--c' + k + ')';
const stat = (b, s) => `<div class="stat"><b>${b}</b><span>${s}</span></div>`;
function eqFrame(W, x0, x1, y0, y1, pad = 30){ const s = (W - 2 * pad) / (x1 - x0), Hh = s * (y1 - y0) + 2 * pad;
  return {W, H: Hh, s, X: v => pad + (v - x0) * s, Y: v => Hh - pad - (v - y0) * s}; }

// 1 · the pipeline: a click shows the row as written
document.querySelectorAll('[data-p]').forEach(b => b.addEventListener('click', () => {
  document.querySelectorAll('[data-p]').forEach(x => x.classList.remove('on')); b.classList.add('on');
  $('prow').innerHTML = D.prows[+b.dataset.p].html; }));

// 2 · the (|p|, E) plane
function drawCone(){
  const Dl = +$('dl').value, m = +$('mm').value, th = +$('th').value, ep = +$('ep').value;
  $('dlv').textContent = fmt(Dl); $('mmv').textContent = fmt(m); $('thv').textContent = fmt(th); $('epv').textContent = fmt(ep);
  const R = 3, F = eqFrame(560, 0, R, 0, R * 0.92);
  const P = pts => pts.map((p, i) => (i ? 'L' : 'M') + F.X(p[0]).toFixed(1) + ',' + F.Y(p[1]).toFixed(1)).join('');
  const hyp = (M, r1) => { const q = []; for (let r = 0; r <= r1 + 1e-9; r += r1 / 120) q.push([r, Math.sqrt(M * M + r * r)]); return q; };
  const Emax = R * 0.92;
  let s = '';
  s += `<path d="${P([[0, 0], [R, 0], [R, Emax], [Emax, Emax]])}Z" fill="var(--soft)" stroke="none"/>`;
  const hb = hyp(Dl, Math.sqrt(Math.max(0, Emax * Emax - Dl * Dl))).filter(p => p[1] <= Emax);
  const cone = []; for (let r = 0; r <= Emax; r += Emax / 60) cone.push([r, r]);
  s += `<path d="${P(cone.concat(hb.slice().reverse()))}Z" fill="var(--open-bg)" stroke="none"/>`;
  s += `<rect x="${F.X(0)}" y="${F.Y(Math.min(Dl, Emax))}" width="${F.X(R) - F.X(0)}" height="${F.Y(0) - F.Y(Math.min(Dl, Emax))}" fill="none" stroke="var(--open)" stroke-dasharray="5 4"/>`;
  s += `<rect x="${F.X(0)}" y="${F.Y(Math.min(Dl, Emax))}" width="${F.X(ep) - F.X(0)}" height="${F.Y(0) - F.Y(Math.min(Dl, Emax))}" fill="none" stroke="var(--c4)" stroke-dasharray="2 3" stroke-width="1.6"/>`;
  [0.5, 1, 1.5, 2, 2.5].forEach(v => { s += `<line class="gridl" x1="${F.X(v)}" y1="${F.Y(0)}" x2="${F.X(v)}" y2="${F.Y(Emax)}"/><text x="${F.X(v)}" y="${F.Y(0) + 15}" text-anchor="middle">${v}</text>`;
    if (v < Emax) s += `<line class="gridl" x1="${F.X(0)}" y1="${F.Y(v)}" x2="${F.X(R)}" y2="${F.Y(v)}"/><text x="${F.X(0) - 6}" y="${F.Y(v) + 4}" text-anchor="end">${v}</text>`; });
  s += `<line class="axis" x1="${F.X(0)}" y1="${F.Y(0)}" x2="${F.X(R)}" y2="${F.Y(0)}"/><line class="axis" x1="${F.X(0)}" y1="${F.Y(0)}" x2="${F.X(0)}" y2="${F.Y(Emax)}"/>`;
  s += `<path d="${P(cone)}" fill="none" stroke="${C(1)}" stroke-width="2"/>`;
  s += `<path d="${P(hb)}" fill="none" stroke="${C(2)}" stroke-width="2"/>`;
  const t = m > 0 ? m * Math.cosh(th) : 0.5 * Math.exp(th), r = m > 0 ? m * Math.sinh(th) : 0.5 * Math.exp(th);
  if (m > 0){ const hm = hyp(m, Math.sqrt(Math.max(0, Emax * Emax - m * m))).filter(p => p[1] <= Emax); s += `<path d="${P(hm)}" fill="none" stroke="${C(3)}" stroke-width="1.6"/>`; }
  const inBelow = m < Dl, eta = Math.min(ep, Dl - m) / 2;
  let t2 = null, r2 = null;
  if (inBelow){ const u = t + r, v = t - r, e = (m + eta) / u; t2 = (e * u + v / e) / 2; r2 = (e * u - v / e) / 2; }
  const dot = (x, y, c, lab, dy = -8) => (x <= R && y <= Emax) ? `<circle cx="${F.X(x).toFixed(1)}" cy="${F.Y(y).toFixed(1)}" r="5" fill="${c}" stroke="var(--panel)" stroke-width="1.4"/><text class="ink" x="${(F.X(x) + 8).toFixed(1)}" y="${(F.Y(y) + dy).toFixed(1)}">${lab}</text>` : '';
  s += `<circle cx="${F.X(0)}" cy="${F.Y(0)}" r="5" fill="var(--ink)"/><text class="ink" x="${F.X(0) + 7}" y="${F.Y(0) - 7}">vacuum</text>`;
  s += dot(r, t, C(4), 'p');
  if (inBelow) s += dot(r2, t2, C(4), 'boosted p', 14);
  s += `<text x="${F.X(R) - 4}" y="${F.Y(0) - 6}" text-anchor="end">|p|</text><text x="${F.X(0) + 6}" y="${F.Y(Emax) + 12}">E</text>`;
  s += `<text x="${F.X(R) - 6}" y="${F.Y(Math.min(Dl, Emax)) - 5}" text-anchor="end" style="fill:var(--open)">E = Δ</text>`;
  s += `<text x="${F.X(R * 0.78)}" y="${F.Y(R * 0.3)}" text-anchor="middle">E &lt; |p|: empty by W0</text>`;
  $('c_cone').innerHTML = `<svg class="pic" viewBox="0 0 ${F.W} ${F.H.toFixed(0)}" role="img" aria-label="Momentum plane">${s}</svg>`;
  let st = stat(fmt(m), 'invariant mass of p') + stat(fmt(t), 'energy of p') + stat(fmt(r), '|p|')
    + stat(inBelow ? (m === 0 ? 'on the cone' : 'yes') : 'no', 'p ∈ belowGap Δ (p ≠ 0, p² < Δ²)') + stat(t < Dl ? 'yes' : 'no', 'p ∈ energyBelow Δ already');
  if (inBelow) st += stat(fmt(eta), 'η = min(ε, Δ − m)/2') + stat(fmt(Math.log((m + eta) / (t + r))), 'rapidity of the boost, log e^θ')
    + stat(fmt(t2) + ' ≤ ' + fmt(m + eta / 2), 'boosted energy ≤ m + η/2') + stat(fmt(r2) + ' ≤ ' + fmt(eta), 'boosted |p| ≤ η') + stat(fmt(t2 * t2 - r2 * r2), 'p² after the boost (unchanged)');
  else st += stat('—', 'p is above the hyperboloid of mass Δ: allowed by the gap');
  $('st_cone').innerHTML = st;
}

// 3 · Euclidean time, on model spectra
const eulerGrid = (a, n = 400) => { const E = [], w = []; let z = 0; for (let k = 1; k <= n; k++){ const e = k / n; E.push(e); w.push(Math.pow(e, a) / n); z += Math.pow(e, a) / n; } return {E, w: w.map(v => v / z)}; };
function gappedModel(Dl){ const E = [], w = []; let z = 0; for (let k = 0; k <= 6; k++){ E.push(Dl + k / 2); w.push(Math.pow(0.5, k)); z += Math.pow(0.5, k); } return {E, w: w.map(v => v / z)}; }
const offNorm = (M, t) => Math.sqrt(M.E.reduce((s, e, i) => s + M.w[i] * Math.exp(-2 * e * t), 0));
function drawEuclid(){
  const Dl = +$('eg').value, a = +$('ea').value, ell = +$('el').value;
  $('egv').textContent = fmt(Dl); $('eav').textContent = fmt(a); $('elv').textContent = fmt(ell);
  const G = gappedModel(Dl), N = eulerGrid(a), vac = 0.5, yn = Math.sqrt(1 + vac);   // ‖y‖² = off-ground weight 1 + vacuum weight
  const w = Math.exp(-Dl * ell), tmax = 30;
  const A = [], B = [], Cn = [], RA = [], RB = [];
  for (let t = 0; t <= tmax + 1e-9; t += 0.1){ A.push([t, offNorm(G, t)]); Cn.push([t, offNorm(N, t)]); B.push([t, 2 / w * Math.exp(-Dl * t) * yn]);
    if (t > 0.05){ const h = 0.01, la = (Math.log(offNorm(G, t - h)) - Math.log(offNorm(G, t + h))) / (2 * h), lb = (Math.log(offNorm(N, t - h)) - Math.log(offNorm(N, t + h))) / (2 * h); RA.push([t, la]); RB.push([t, lb]); } }
  const ymin = Math.max(1e-14, Math.min(A[A.length - 1][1], Cn[Cn.length - 1][1]) / 3);
  plot($('c_eu'), {x: {min: 0, max: tmax, label: 'Euclidean time t'}, y: {min: ymin, max: 10, log: true, label: '‖E t y − orth y‖'},
    series: [{pts: B, line: true, color: C(1), dash: true, w: 1.2}, {pts: A, line: true, color: C(1)}, {pts: Cn, line: true, color: C(2)}]});
  plot($('c_eu2'), {x: {min: 0, max: tmax, label: 'Euclidean time t'}, y: {min: 0, max: Math.max(1.2 * Dl, 0.5), label: 'local rate'},
    hlines: [{y: Dl, label: 'Δ', color: C(1)}], series: [{pts: RA, line: true, color: C(1)}, {pts: RB, line: true, color: C(2)}]});
  $('st_eu').innerHTML = stat(fmt(w), 'w = e^(−Δℓ), one step off the ground space') + stat(fmt(-Math.log(w) / ell), 'Δ = −log w / ℓ')
    + stat(fmt(RA[RA.length - 1][1]), 'gapped: local rate at t = ' + tmax) + stat(fmt(RB[RB.length - 1][1]), 'no gap: local rate at t = ' + tmax)
    + stat(fmt((a + 1) / (2 * tmax)), '(a + 1)/(2t) at t = ' + tmax);
  drawComplex();
}
function drawComplex(){
  const Dl = +$('eg').value, sv = +$('is').value; $('isv').textContent = fmt(sv);
  const G = gappedModel(Dl), mu = 1 + 0.5;                       // μ(univ) = off-ground weight + vacuum weight
  const F = (t, s) => { let re = 0, im = 0; G.E.forEach((e, i) => { const r = G.w[i] * Math.exp(-t * e); re += r * Math.cos(s * e); im -= r * Math.sin(s * e); }); return Math.hypot(re, im); };
  const S = [0, sv, 2 * sv].map(s => { const q = []; for (let t = 0; t <= 12.0001; t += 0.04) q.push([t, Math.max(1e-12, F(t, s))]); return q; });
  const Bd = []; for (let t = 0; t <= 12.0001; t += 0.1) Bd.push([t, mu * Math.exp(-Dl * t)]);
  plot($('c_ct'), {w: 1100, h: 300, x: {min: 0, max: 12, label: 'Re τ = t'}, y: {min: 1e-6, max: 3, log: true, label: '|F(t + is) − μ{0}|'},
    series: [{pts: Bd, line: true, color: C(2)}, {pts: S[0], line: true, color: C(1)}, {pts: S[1], line: true, color: C(3)}, {pts: S[2], line: true, color: C(4)}]});
}

// 4 · the polynomial, with a draggable model spectrum
const POLY0 = [0.04, 0.12, 0.22, 0.33, 0.41, 0.62], WTS = [0.30, 0.22, 0.16, 0.12, 0.10, 0.10], VACW = 0.5;
let POLY = POLY0.slice(), DRAG = -1;
function drawPoly(){
  const ka = +$('ka').value; $('kav').textContent = fmt(ka);
  const W = 560, H = 330, m = {l: 50, r: 14, t: 14, b: 60}, x0 = 0, x1 = 1.08, y0 = -0.3, y1 = 1.05;
  const X = v => m.l + (v - x0) / (x1 - x0) * (W - m.l - m.r), Y = v => m.t + (y1 - v) / (y1 - y0) * (H - m.t - m.b);
  const pol = x => (1 - x) * (ka - x), ax = H - m.b + 22;
  let s = `<rect class="bandr" x="${X(ka)}" y="${m.t}" width="${X(1) - X(ka)}" height="${H - m.t - m.b}"/>`;
  [0, 0.25, 0.5, 0.75, 1].forEach(v => { s += `<line class="gridl" x1="${X(v)}" y1="${m.t}" x2="${X(v)}" y2="${H - m.b}"/><text x="${X(v)}" y="${H - m.b + 12}" text-anchor="middle">${v}</text>`; });
  [-0.25, 0, 0.25, 0.5, 0.75, 1].forEach(v => { s += `<line class="gridl" x1="${m.l}" y1="${Y(v)}" x2="${W - m.r}" y2="${Y(v)}"/><text x="${m.l - 6}" y="${Y(v) + 4}" text-anchor="end">${v}</text>`; });
  s += `<line class="axis" x1="${m.l}" y1="${Y(0)}" x2="${W - m.r}" y2="${Y(0)}"/>`;
  let d = ''; for (let k = 0; k <= 200; k++){ const x = x0 + (x1 - x0) * k / 200; d += (k ? 'L' : 'M') + X(x).toFixed(1) + ',' + Y(pol(x)).toFixed(1); }
  s += `<path d="${d}" fill="none" stroke="${C(1)}" stroke-width="2"/>`;
  s += `<line class="axis" x1="${m.l}" y1="${ax}" x2="${W - m.r}" y2="${ax}"/><text x="${m.l}" y="${ax + 16}">eigenvalues of T (drag)</text>`;
  POLY.forEach((x, i) => { const v = WTS[i] * pol(x) * 3, c = (x > ka && x < 1) ? 'var(--open)' : C(3);
    s += `<line x1="${X(x)}" y1="${Y(0)}" x2="${X(x)}" y2="${Y(v)}" stroke="${c}" stroke-width="4" opacity="0.75"/>`;
    s += `<circle class="drag" data-i="${i}" cx="${X(x).toFixed(1)}" cy="${ax}" r="7" fill="${c}" stroke="var(--panel)" stroke-width="1.5" style="cursor:ew-resize" data-tip="x = ${fmt(x, 3)}, weight ${WTS[i]}"/>`; });
  s += `<circle cx="${X(1)}" cy="${ax}" r="7" fill="var(--ink)"/><text class="ink" x="${X(1)}" y="${ax - 11}" text-anchor="middle">vacuum</text>`;
  s += `<text x="${(X(ka) + X(1)) / 2}" y="${m.t + 14}" text-anchor="middle" style="fill:var(--open)">no spectrum here</text><text x="${W - m.r - 4}" y="${Y(0) - 5}" text-anchor="end">sticks: 3 × weight × (1 − x)(κ − x)</text>`;
  const el = $('c_poly'); el.innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}" role="img" aria-label="The gap polynomial">${s}</svg>`;
  el._X = v => (v - m.l) / (W - m.l - m.r) * (x1 - x0) + x0;
  // the forms on u with |c_i|² = WTS[i] on the eigenvalue POLY[i] of T = E_2ℓ (‖E_ℓu‖² = Σ w x, ‖E_2ℓu‖² = Σ w x²), vacuum weight VACW
  const xs = POLY.concat([1]), ws = WTS.concat([VACW]);
  const n0 = ws.reduce((a, b) => a + b, 0), n1 = xs.reduce((a, x, i) => a + ws[i] * x, 0), n2 = xs.reduce((a, x, i) => a + ws[i] * x * x, 0);
  const second = ka * n0 - (1 + ka) * n1 + n2, dissL = n1 - n2, dissR = ka * (n0 - n1), cc = (1 + ka) / 2, rr = (1 - ka) / 2;
  const sqL = xs.reduce((a, x, i) => a + ws[i] * (x - cc) * (x - cc), 0), sqR = rr * rr * n0;
  const bad = POLY.filter(x => x > ka && x < 1).length, lam2 = Math.max(...POLY), worst = Math.min(...POLY.map(pol));
  $('st_poly').innerHTML = stat(bad ? 'fails' : 'holds', 'GapAbove on the model: every vector')
    + stat(fmt(worst), 'the form on the worst eigenvector, (1 − x)(κ − x)')
    + stat(fmt(second), 'on u with the dots\' weights: κ‖u‖² − (1 + κ)‖E_ℓu‖² + ‖E_2ℓu‖²') + stat(fmt(dissL) + ' ≤ ' + fmt(dissR) + (dissL <= dissR + 1e-12 ? '' : ' ✗'), 'dissipation form')
    + stat(fmt(sqL) + ' ≥ ' + fmt(sqR) + (sqL >= sqR - 1e-12 ? '' : ' ✗'), 'squares form ‖(T − c)u‖² ≥ r²‖u‖²')
    + stat(bad ? bad + ' in (κ, 1)' : 'none in (κ, 1)', 'eigenvalues between κ and the vacuum')
    + stat(fmt(-Math.log(Math.max(lam2, 1e-12)) / 2), 'the model\'s gap −log(max x)/2, units of 1/ℓ')
    + stat(fmt(-Math.log(Math.max(Math.sqrt(ka), 0.5))), 'PhaseGap\'s mass from κ: −log max(√κ, ½), units of 1/ℓ');
}
function polyDrag(){ const el = $('c_poly');
  el.addEventListener('pointerdown', ev => { const c = ev.target.closest && ev.target.closest('.drag'); if (!c) return; DRAG = +c.getAttribute('data-i'); ev.preventDefault && ev.preventDefault(); });
  document.addEventListener('pointermove', ev => { if (DRAG < 0) return; const svg = el.querySelector('svg'); if (!svg || !svg.getBoundingClientRect) return;
    const r = svg.getBoundingClientRect(), vx = (ev.clientX - r.left) / r.width * 560; POLY[DRAG] = Math.max(0, Math.min(0.999, el._X(vx))); drawPoly(); });
  document.addEventListener('pointerup', () => { DRAG = -1; }); }

// 5 · the loss sequence of one word on a model vector
function drawLoss(){
  const rmin = +$('lr').value, wmin = +$('lw').value, q = +$('lq').value;
  $('lrv').textContent = fmt(rmin); $('lwv').textContent = fmt(wmin); $('lqv').textContent = fmt(q);
  const rho = [0.25, 0.5, rmin], w = [0.6, 0.3, wmin], K = 60;
  const Dk = k => rho.reduce((s, r, i) => s + w[i] * Math.pow(r, k) * (1 - r), 0);
  const D = []; for (let k = 0; k <= K + 1; k++) D.push(Dk(k));
  const ratio = k => D[k + 1] / D[k];
  let j = -1; for (let k = 0; k < K; k++) if (ratio(k) > q){ j = k; break; }
  const S = D.slice(0, K + 1).map((v, k) => [k, v]);
  const lo = [], qq = [];
  if (j >= 0){ const r = ratio(j); for (let n = 0; j + n <= K; n++){ lo.push([j + n, Math.pow(r, n) * D[j]]); qq.push([j + n, Math.pow(q, n) * D[j]]); } }
  const ymin = Math.max(1e-300, Math.min(D[K], qq.length ? qq[qq.length - 1][1] : D[K]) / 3);
  plot($('c_lc'), {x: {min: 0, max: K, label: 'step k'}, y: {min: ymin, max: 1, log: true, label: 'D_k'},
    series: [{pts: S, line: true, color: C(1), r: 2.2}, {pts: lo, line: true, color: C(3), dash: true}, {pts: qq, line: true, color: C(2), dash: true}],
    vlines: j >= 0 ? [{x: j, label: 'j', color: 'var(--muted)'}] : []});
  const R = []; for (let k = 0; k < K; k++) R.push([k, ratio(k)]);
  plot($('c_lc2'), {x: {min: 0, max: K, label: 'step k'}, y: {min: 0, max: 1, label: 'D_(k+1) / D_k'}, hlines: [{y: q, label: 'q', color: C(2)}, {y: rmin, label: 'slowest eigenvalue', color: 'var(--muted)'}],
    series: [{pts: R, line: true, color: C(1), r: 2.2}], vlines: j >= 0 ? [{x: j, label: 'j', color: 'var(--muted)'}] : []});
  let mono = true, lcv = true; for (let k = 0; k < K; k++){ if (D[k + 1] > D[k] * (1 + 1e-12)) mono = false; if (D[k + 1] * D[k + 1] > D[k] * D[k + 2] * (1 + 1e-9)) lcv = false; }
  $('st_lc').innerHTML = stat(mono ? 'yes' : 'no', 'nonincreasing (loss_succ_le)') + stat(lcv ? 'yes' : 'no', 'D_(k+1)² ≤ D_k D_(k+2) at every k shown')
    + stat(j >= 0 ? j : 'never (k ≤ ' + K + ')', 'first step with D_(k+1)/D_k > q') + stat(j >= 0 ? fmt(ratio(j)) : '—', 'r, the ratio there');
}

// 6 · the finite-volume constant against the volume, with the Z2 runs read from their JSON
function drawFV(){
  const bi = +$('fb').value, betas = D.betas, beta = betas.length ? betas[bi] : 0.5; $('fbv').textContent = fmt(beta);
  const cst = L => 1 - Math.exp(-2 * beta * L);
  const P1 = []; for (let e = 0; e <= 4.0001; e += 0.02){ const L = Math.pow(10, e); P1.push([L, cst(L)]); }
  const rs = D.runs.filter(r => r.beta === beta);
  plot($('c_fv'), {x: {min: 1, max: 1e4, log: true, label: '#links of the slice'}, y: {min: 0, max: 1.05, label: 'ratio of the second eigenvalue to the first'},
    vlines: [2, 4, 8].map(n => ({x: 3 * n * n * n, label: 'n = ' + n, color: 'var(--line)'})), hlines: [{y: 1, label: '1: no gap', color: 'var(--muted)'}],
    series: [{pts: P1, line: true, color: C(2)}, {pts: rs.map(r => [r.L, r.r0, r.dims + ' at β = ' + r.beta + ': r₀ = ' + fmt(r.r0)]), color: C(1)},
             {pts: rs.map(r => [r.L, r.rf, r.dims + ' at β = ' + r.beta + ': flux top / λ₁ = ' + fmt(r.rf)]), color: C(5), open: true}]});
  // log₁₀ of the mass −log(1 − e^(−x)), x = 2β·#links, without underflow: for large x it is (−x + log(1 + e^(−x)/2 + …))/ln 10
  const lgMass = x => x < 30 ? Math.log10(-Math.log1p(-Math.exp(-x))) : -x / Math.LN10;
  const P2 = []; for (let n = 1; n <= 8.0001; n += 0.02) P2.push([n, lgMass(2 * beta * 3 * n * n * n)]);
  const ylo = Math.min(-1, P2[P2.length - 1][1]);
  plot($('c_fv2'), {x: {min: 1, max: 8, label: 'side n of the slice (#links = 3n³)'}, y: {min: ylo, max: 1, label: 'log₁₀ of the mass, lattice units'},
    series: [{pts: P2, line: true, color: C(2)}]});
  const ex = n => Math.exp(-2 * beta * 3 * n * n * n), pw = n => fmt(lgMass(2 * beta * 3 * n * n * n), 4);
  $('st_fv').innerHTML = stat(fmt(1 - ex(1)), 'constant at n = 1 (3 links)') + stat('1 − ' + fmt(ex(2)), 'at n = 2 (24 links)') + stat('1 − ' + fmt(ex(4)), 'at n = 4 (192 links)')
    + stat('10^' + pw(2), 'mass at n = 2') + stat('10^' + pw(4), 'mass at n = 4') + stat(rs.length, 'ℤ₂ runs at this β');
}

['dl', 'mm', 'th', 'ep'].forEach(id => $(id).addEventListener('input', drawCone));
['eg', 'ea', 'el'].forEach(id => $(id).addEventListener('input', drawEuclid));
$('is').addEventListener('input', drawComplex);
$('ka').addEventListener('input', drawPoly);
$('poly_reset').addEventListener('click', () => { POLY = POLY0.slice(); drawPoly(); });
['lr', 'lw', 'lq'].forEach(id => $(id).addEventListener('input', drawLoss));
$('fb').addEventListener('input', drawFV);
drawCone(); drawEuclid(); drawPoly(); polyDrag(); drawLoss(); drawFV();
'''
    css = '''<style>
.pipe{display:flex;flex-wrap:wrap;gap:6px;align-items:stretch;margin:6px 0 10px}
.pipe .arr{align-self:center;color:var(--muted)}
.pp{font:inherit;text-align:left;background:var(--panel);color:var(--ink);border:1px solid var(--line);border-radius:10px;padding:6px 10px;
  cursor:pointer;max-width:170px;display:flex;flex-direction:column;gap:2px}
.pp b{font-family:var(--mono);font-size:12.5px} .pp span{font-size:12.5px;line-height:1.3}
.pp i{font-style:normal;font-size:11.5px;font-weight:650;color:var(--open)}
.pp.rate{border-color:var(--open);background:var(--open-bg)} .pp.on{outline:2px solid var(--accent)}
</style>'''
    anchors = [('terminal', '1 · The terminal'), ('momentum', '2 · Momentum space'), ('euclid', '3 · Euclidean time'),
               ('poly', '4 · The polynomial'), ('forms', '5 · The forms'), ('finite', '6 · Finite volume'),
               ('phases', '7 · The phases'), ('reduction', 'First reduction'), ('not', 'What is not here')]
    foot = V.footer('The pictures are computed in the browser (float64) from the formulas of the Lean statements named '
                    'beside them, on model spectra chosen with the sliders: pictures of the definitions, not receipts and '
                    'not statuses. The ℤ₂ points of section 6 are read from scratch_small_torus/_out/small_torus_z2_main.json '
                    'when this page is written. The arrows of section 5 are read from dag/statements.jsonl.')
    text = V.page('statement.html', 'ym_gap · the mass gap statement', anchors, css + body, foot,
                  {'prows': prows, 'runs': runs, 'betas': betas}, script)
    V.write('statement.html', text)


if __name__ == '__main__':
    main()
