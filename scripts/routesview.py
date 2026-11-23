#!/usr/bin/env python3
"""scripts/routesview.py — write dag/viewer/routes.html: the routes to the terminal, reassessed.

Tom, 2026-11-23: "lets go thorugh an reassses and updte the reoutes and views pleaase".

The page shows, as written in PLAN.md: "Where they meet" and the table "Where each route stands" (2026-11-23), then
the full table "Routes to the terminal" in a fold. Every code span of a PLAN cell is looked up in the Lean reading
through scripts/attackview.py's lookup (`md`, `table_html`): a span that resolves becomes `V.stmt(...)` with its
computed status, every other span stays code.

Computed here, nothing typed:
* the diagram of the one quantity at connected groups: its nodes are named below (layout only), its arrows are the
  `implies` of `dag/statements.jsonl` between them, each with the theorem that proves it, and the colour of a node is
  its computed status; the refuting theorems are shown through `V.stmt`;
* the strong end: the edges of the three proved ranges are computed in this script from the formulas of the named
  Lean statements (`StrongRange.smallCoupling_le`: `e^{−4}/252`; `StrongRange.lt_edge_iff`: `log(64/63)/4`;
  `WilsonFlip.flip_edge_iff`: `log(19/17)/2`), and the SU(2) deconfinement coupling at time extent 4 is read from
  `scratch_halfturn/RESULTS.md` (the literature value that run compares with);
* the descent: the Migdal–Kadanoff counts are read from `scratch_mkflow/mk_steps.out`, a laboratory, not a proof.

Run from the ym_gap folder with /usr/bin/python3 (standard library only)."""
import html
import math
import re

import viewlib as V
import attackview as A

PLAN = ('PLAN.md',)
Y = 'YangMills.'

# the nodes of the diagram: (full name, column, row). Layout only; every arrow and colour is Lean's.
NODES = [
    (Y + 'FamilyOwnStart', 0, 0), (Y + 'LevelCount.FamilyLevelCount', 0, 1), (Y + 'FamilyPeriodRate', 1, 0.5),
    (Y + 'JointExistenceWithGap', 2, 0.5),
    (Y + 'ConnectedStart.FamilyStartConnected', 0, 2.4), (Y + 'ThermalStart.FamilyThermalStartConnected', 0, 3.4),
    (Y + 'LevelCount.FamilyLevelCountConnected', 0, 4.4), (Y + 'CompressionDoor.FamilyCompression', 0, 5.4),
    (Y + 'CompressionDoor.FamilyCompressionCorr', 1, 5.4),
    (Y + 'PeriodRateConnected.FamilyPeriodRateConnected', 1, 3.9),
    (Y + 'ConnectedStart.JointExistenceWithGapConnected', 2, 3.9),
]
REFUTE = {Y + 'FamilyOwnStart': 'TwoComponent.not_ownStart', Y + 'FamilyPeriodRate': 'PeriodRateRefuted.not_periodRate',
          Y + 'LevelCount.FamilyLevelCount': 'LevelCount.not_levelCount'}


def meet_html():
    sec = V.section_of(PLAN, 'Routes to the terminal')
    t = sec['text']
    a = t.index('**Where they meet')
    b = t.index('### Where each route stands')
    return A.md_block(t[a:b].strip())


def stand_html():
    s = A.sub3('Where each route stands')
    rows = V.table_of(s['text'], '#')
    return A.table_html(rows), len(rows) - 1


def full_html():
    sec = V.section_of(PLAN, 'Routes to the terminal')
    t = sec['text']
    rows = V.table_of(t[:t.index('**Where they meet')], '#')
    return A.table_html(rows), len(rows) - 1


def status_class(full):
    L = V.lean()
    if full in L['S']:
        st = L['S'][full].get('status', 'defined')
        return {'proved': 'st-proved', 'open: the sorry': 'st-sorry', 'from the sorry': 'st-from',
                'hypothesis': 'st-hyp'}.get(st, 'st-hyp'), st
    return 'st-hyp', 'not in the Lean reading'


def connected_svg():
    """The one quantity at connected groups: nodes placed by hand, arrows from Lean's `implies`."""
    L = V.lean()
    names = {n for n, _, _ in NODES}
    W, H, BW, BH, CX, RY, X0, Y0 = 1220, 540, 370, 40, 410, 86, 20, 30
    pos = {n: (X0 + c * CX, Y0 + r * RY) for n, c, r in NODES}
    edges = []
    for n in names:
        for e in L['S'].get(n, {}).get('implies', []) or []:
            if e['to'] in names and e['to'] != n:
                edges.append((n, e['to'], e['by'], e.get('with') or []))
    out = [f'<svg class="pic rv" width="{W}" height="{H}" viewBox="0 0 {W} {H}" role="img" '
           f'aria-label="The statements that carry the connected terminal">',
           '<defs><marker id="arr" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" '
           'orient="auto-start-reverse"><path d="M0,0L10,5L0,10z" fill="currentColor"/></marker></defs>']
    for a, b, by, wth in edges:
        (xa, ya), (xb, yb) = pos[a], pos[b]
        if xa < xb:
            x1, y1, x2, y2 = xa + BW, ya + BH / 2, xb, yb + BH / 2
        elif xa > xb:
            x1, y1, x2, y2 = xa, ya + BH / 2, xb + BW, yb + BH / 2
        else:
            x1, y1, x2, y2 = xa + BW / 2, ya + (BH if yb > ya else 0), xb + BW / 2, yb + (0 if yb > ya else BH)
        tip = (f'{V.short(a)} ⟹ {V.short(b)}, by {V.short(by)}'
               + (f' (with {", ".join(V.short(x) for x in wth)})' if wth else ''))
        mx = (x1 + x2) / 2
        d = f'M{x1:.0f},{y1:.0f} C{mx:.0f},{y1:.0f} {mx:.0f},{y2:.0f} {x2:.0f},{y2:.0f}'
        out.append(f'<path class="re" d="{d}" marker-end="url(#arr)" data-tip="{html.escape(tip, quote=True)}"/>')
    for n, _, _ in NODES:
        x, y = pos[n]
        cls, st = status_class(n)
        ref = REFUTE.get(n)
        reft = f'; refuted by {ref}' if ref else ''
        tip = html.escape(f'{V.short(n)}: {st}{reft}', quote=True)
        out.append(f'<a href="index.html#/stmt/{html.escape(n)}"><g class="rn {cls}" data-tip="{tip}">'
                   f'<rect x="{x}" y="{y}" width="{BW}" height="{BH}" rx="7"/>'
                   f'<text x="{x + 10}" y="{y + 17}">{html.escape(V.short(n))}</text>'
                   f'<text class="sub" x="{x + 10}" y="{y + 32}">{html.escape(st)}{" · refuted" if ref else ""}</text>'
                   f'</g></a>')
    out.append(f'<text class="colh" x="{X0}" y="{Y0 - 10}">asked of every simple group</text>')
    out.append(f'<text class="colh" x="{X0}" y="{Y0 + 2.4 * RY - 10}">asked of the simple connected groups</text>')
    out.append('</svg>')
    return ''.join(out), len(edges)


def crossover_beta():
    """The SU(2) deconfinement coupling at time extent 4 that scratch_halfturn compares with (literature)."""
    with open(V.P('scratch_halfturn', 'RESULTS.md'), encoding='utf-8') as f:
        for line in f:
            if line.startswith('| literature'):
                vals = re.findall(r'`([0-9.]+)`', line)
                return float(vals[-1]), line.strip()
    return None, ''


def mk_steps():
    out = []
    with open(V.P('scratch_mkflow', 'mk_steps.out'), encoding='utf-8') as f:
        for line in f:
            m = re.match(r'\s*beta=\s*([0-9.]+)\s+steps to a_1/2 < 0\.1:\s*([0-9]+)', line)
            if m:
                out.append((float(m.group(1)), int(m.group(2))))
    return out


def strong_svg(bc):
    """The three proved ranges and the crossover on a logarithmic axis."""
    edges = [('StrongDefect / StrongRange.smallCoupling_le', math.exp(-4) / 252),
             ('StrongRange.lt_edge_iff', math.log(64 / 63) / 4),
             ('WilsonFlip.flip_edge_iff', math.log(19 / 17) / 2)]
    W, H, L0, L1 = 1100, 210, 340, 1080
    lo, hi = -5, 1

    def X(v):
        return L0 + (math.log10(v) - lo) / (hi - lo) * (L1 - L0)
    out = [f'<svg class="pic rv" width="{W}" height="{H}" viewBox="0 0 {W} {H}" role="img" aria-label="The strong end">']
    for k in range(lo, hi + 1):
        x = X(10 ** k)
        out.append(f'<line class="grid" x1="{x:.1f}" y1="20" x2="{x:.1f}" y2="{H - 30}"/>'
                   f'<text class="colh" x="{x:.1f}" y="{H - 12}" text-anchor="middle">10^{k}</text>')
    for i, (nm, v) in enumerate(edges):
        y = 30 + i * 42
        out.append(f'<text class="lbl" x="{L0 - 8}" y="{y + 16}" text-anchor="end">{html.escape(nm)}</text>'
                   f'<rect class="bar" x="{L0}" y="{y}" width="{X(v) - L0:.1f}" height="24" rx="3" '
                   f'data-tip="{html.escape(nm)}: β &lt; {v:.3g}"/>'
                   f'<text class="val" x="{X(v) + 6:.1f}" y="{y + 16}">{v:.3g}</text>')
    if bc:
        x = X(bc)
        out.append(f'<line class="cross" x1="{x:.1f}" y1="20" x2="{x:.1f}" y2="{H - 30}"/>'
                   f'<text class="val" x="{x - 6:.1f}" y="{H - 40}" text-anchor="end">SU(2) crossover, time extent 4: '
                   f'β ≈ {bc:g}</text>')
    out.append('</svg>')
    return ''.join(out), edges


def descent_svg(pts):
    """The Migdal–Kadanoff counts, as read from the run."""
    W, H, L0, L1, T0, B0 = 640, 300, 60, 610, 20, 260
    bx = max(b for b, _ in pts) * 1.05
    sy = max(s for _, s in pts) * 1.1

    def X(b):
        return L0 + b / bx * (L1 - L0)

    def Yc(s):
        return B0 - s / sy * (B0 - T0)
    out = [f'<svg class="pic rv" width="{W}" height="{H}" viewBox="0 0 {W} {H}" role="img" aria-label="The descent">',
           f'<line class="axis" x1="{L0}" y1="{B0}" x2="{L1}" y2="{B0}"/><line class="axis" x1="{L0}" y1="{T0}" x2="{L0}" y2="{B0}"/>',
           f'<text class="colh" x="{(L0 + L1) / 2}" y="{H - 8}" text-anchor="middle">β (their coupling, SU(2))</text>',
           f'<text class="colh" x="14" y="{T0 + 10}">steps</text>']
    for b, s in pts:
        out.append(f'<circle class="pt" cx="{X(b):.1f}" cy="{Yc(s):.1f}" r="5" data-tip="β = {b:g}: {s} blockings to a₁/₂ &lt; 0.1"/>'
                   f'<text class="val" x="{X(b) + 7:.1f}" y="{Yc(s) - 6:.1f}">{s}</text>'
                   f'<text class="colh" x="{X(b):.1f}" y="{B0 + 16}" text-anchor="middle">{b:g}</text>')
    out.append('</svg>')
    return ''.join(out)


CSS = '''
<style>
.pic.rv{max-width:100%;height:auto;color:var(--muted)}
.pic.rv .rn rect{stroke-width:1.4} .pic.rv .rn text{font-family:var(--mono);font-size:11.5px;fill:var(--ink)}
.pic.rv .rn text.sub{font-family:var(--sans);font-size:11px;fill:var(--muted)}
.pic.rv .st-proved rect{fill:var(--sealed-bg);stroke:var(--sealed)} .pic.rv .st-sorry rect{fill:var(--open-bg);stroke:var(--open)}
.pic.rv .st-from rect{fill:var(--live-bg);stroke:var(--live)} .pic.rv .st-hyp rect{fill:var(--equiv-bg);stroke:var(--equiv)}
.pic.rv .re{fill:none;stroke:var(--muted);stroke-width:1.3;opacity:.7}
.pic.rv .colh{font-size:12px;fill:var(--muted)} .pic.rv .lbl{font-size:12px;fill:var(--ink);font-family:var(--mono)}
.pic.rv .val{font-size:12px;fill:var(--ink)} .pic.rv .bar{fill:var(--sealed-bg);stroke:var(--sealed)}
.pic.rv .grid{stroke:var(--grid)} .pic.rv .cross{stroke:var(--open);stroke-width:2;stroke-dasharray:5 4}
.pic.rv .axis{stroke:var(--line)} .pic.rv .pt{fill:var(--c1)}
details.full summary{cursor:pointer;font-weight:600}
</style>'''


def main():
    meet = meet_html()
    stand, n_stand = stand_html()
    full, n_full = full_html()
    csvg, n_edges = connected_svg()
    bc, bc_line = crossover_beta()
    ssvg, edges = strong_svg(bc)
    pts = mk_steps()
    dsvg = descent_svg(pts)
    refs = ''.join(f'<li>{V.stmt(n)} refuted by {V.stmt(r)}</li>' for n, r in REFUTE.items())
    body = f'''{CSS}
<section id="meet"><h2>Where they meet</h2>
<p class="lede">PLAN.md, "Routes to the terminal", the paragraph of 2026-11-23, as written. Every Lean name carries its
computed status.</p>
{meet}
</section>
<section id="stand"><h2>Where each route stands</h2>
<p class="lede">PLAN.md's table of 2026-11-23, {n_stand} rows, as written.</p>
{stand}
</section>
<section id="connected"><h2>The one quantity at connected groups</h2>
<p class="lede">The statements that carry the connected terminal. The places are chosen for the drawing; every arrow is
an <code>implies</code> of the Lean reading ({n_edges} between these nodes, the proving theorem in each tip), and every
colour is a computed status. The top three are asked of every simple group and are false:</p>
<ul>{refs}</ul>
<div class="chart">{csvg}</div>
</section>
<section id="strong"><h2>The strong end and the crossover</h2>
<p class="lede">The edges of the three proved strong ranges, computed from the formulas of the named statements, on a
logarithmic axis. The dashed line is the SU(2) deconfinement coupling at time extent 4 that
<code>scratch_halfturn</code> compares its runs with, read from the row "literature β_c" of its
<code>RESULTS.md</code>: {bc:g}. A picture of three formulas and one number read from a file, not a status.</p>
<div class="chart">{ssvg}</div>
{V.lean_card(['StrongRange.smallCoupling_le', 'StrongRange.lt_edge_iff', 'WilsonFlip.flip_edge_iff',
              'WilsonFlip.timeDefect_decays_flip', 'CompressionDoor.timeDefect_le_uniform'])}
</section>
<section id="descent"><h2>The descent: blockings to Haar (a laboratory)</h2>
<p class="lede">The Migdal–Kadanoff count of <code>scratch_mkflow/mk_steps.out</code>: how many blockings of scale 2 in
four dimensions bring the SU(2) plaquette coefficient below 0.1, at each coupling. Read from the run's file. It is the
shape <code>DescentAt</code> asks, in an approximation that bounds the step from one side only; it is not a proof.</p>
<div class="chart">{dsvg}</div>
{V.lean_card(['CompressionDoor.CompressionAt', 'CompressionDoor.DescentAt', 'CompressionDoor.compression_iterate',
              'CompressionDoor.periodRateAt_of_compression', 'CompressionDoor.jointExistenceWithGapConnected_of_compression',
              'CompressionDoor.stiffDecorrelationAt_of_aboveFlip'])}
</section>
<section id="full"><h2>Every route, as written</h2>
<details class="full"><summary>PLAN.md, "Routes to the terminal": {n_full} rows (long)</summary>
{full}
</details>
</section>
<section id="not"><h2>What is not here</h2>
{A.not_here('CompressionDoor', 'What it does not do')}
{A.not_here('WilsonFlip', 'What it does not do')}
<p class="note">No route reaches the terminal without an open input: the terminal rests on the project's one
<code>sorry</code>.</p>
</section>'''
    anchors = [('meet', 'Where they meet'), ('stand', 'Each route'), ('connected', 'Connected groups'),
               ('strong', 'Strong end'), ('descent', 'Descent'), ('full', 'Every route'), ('not', 'Not here')]
    text = V.page('routes.html', 'Routes to the terminal, reassessed', anchors, body,
                  V.footer('Routes reassessed 2026-11-23.'), {}, '')
    V.write('routes.html', text)
    print(f'rows: {n_stand} reassessed, {n_full} in full; diagram: {len(NODES)} nodes, {n_edges} arrows; '
          f'descent points: {len(pts)}; crossover read: {bc}')


if __name__ == '__main__':
    main()
