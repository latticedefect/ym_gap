#!/usr/bin/env python3
"""scripts/areaview.py — write dag/viewer/area.html: the vortex sheet's area, the Wilson-loop area law and the start
of line A along the family, as the Lean of 2026-11-18 states them.

Tom, 2026-11-18: "I don't see the new work and how the surface area wilson law and family is coming together".

Fifteen modules of that day are drawn, and no other page drew them: `FluxSectors`, `LatticeBridge` (the 't Hooft
twist and the flux sectors on their kernel, the two lattices one), `TomboulisYaffe`, `ReflectionSchwarz`,
`WilsonDoubling`, `VortexMerge`, `VortexChain`, `KanazawaTheorem2`, `KanazawaEndgame` (the Tomboulis–Yaffe chain:
a Wilson loop bounded by a power of the vortex deficit), `WilsonAreaLaw` (the join: the vortex area law gives the
Wilson-loop area law along the family), `FluxSplit`, `SplitDoor`, `VortexDecay`, `FluxCost` (the start split by the
centre, the flux half sufficient and necessary), `BoxFromDirections` (the no-flux half by one-direction defects).

The one quantity they share is the mean vortex deficit `Φ = (1/q) Σ_k (1 − Z_twisted(z^k)/Z)`. Every picture is
computed in the browser (float64) from the formula of a named Lean statement, or is a model chosen with sliders and
called that: a picture, not a receipt and not a status. Every status is read from Lean's output through
scripts/viewlib.py; the routes map draws its arrows from the theorems of the reading, none typed in. The numbers of
runs are read from scratch_wilson_doubling/ and scratch_own_start/ when this script runs. The PLAN.md rows and the
"what is not here" passages are shown as written. No library: HTML, CSS and JS inline.
Run from the ym_gap folder with /usr/bin/python3 (standard library only)."""
import json
import re

import viewlib as V

# the statements of the map, with a place on the drawing (layout only; every status and every arrow is Lean's)
MAP = [
    ('YangMills.VortexDecay.VortexArea', 0, 170, 'Φ ≤ K e^(−ρL²)'),
    ('YangMills.BoxFromDirections.NoFluxDirections', 0, 400, 'one direction at a time'),
    ('YangMills.WilsonAreaLaw.FamilyWilsonArea', 1, 58, '|W| ≤ K′ e^(−σ·area)'),
    ('YangMills.VortexDecay.NoFluxDecay', 1, 400, 'D₀ ≤ c e^(−ΔL)'),
    ('YangMills.WilsonAreaLaw.FamilyScalarCentreHalves', 2, 150, 'the halves, scalar centre'),
    ('YangMills.VortexDecay.FamilyCentreHalves', 2, 290, 'flux half ∧ no-flux half'),
    ('YangMills.SplitDoor.FamilySplitStart', 3, 200, 'Φ ≤ c e^(−ΔL), D₀ ≤ c e^(−ΔL)'),
    ('YangMills.FamilyOwnStart', 3, 400, 'the start of line A'),
    ('YangMills.JointExistenceWithGap', 4, 290, 'the terminal'),
    ('YangMills.FamilyVortexStart', 4, 480, 'Φ at the start cubes'),
]


def plan_row(section, key):
    """(header, row) of the table row of PLAN.md whose first cell is `key`, inside the section starting `section`."""
    s = V.section_of(('PLAN.md',), section)
    if s is None:
        return None, None
    head = None
    prev = False
    for line in s['text'].split('\n'):
        t = line.strip()
        if t.startswith('|'):
            c = V.cells(t)
            if not prev:
                head = c
            elif c and c[0] == key:
                return head, c
            prev = True
        else:
            prev = False
    return head, None


def row_html(head, row):
    if not row:
        return '<p class="note">The row was not found in PLAN.md.</p>'
    return ('<div class="tbl"><table><tbody>'
            + ''.join(f'<tr><th style="width:150px">{V.inline(h) or "&nbsp;"}</th><td>{V.inline(c)}</td></tr>'
                      for h, c in zip(head, row))
            + '</tbody></table></div>')


def not_here(module):
    for d in V.module_doc(module):
        if d['plain'].startswith('What is not here') or d['plain'].startswith('What it does not'):
            return f'<details class="wr"><summary><code>YMGap/{module}.lean</code>: {d["h"]}</summary>{d["html"]}</details>'
    return ''


def doc_part(module, starts):
    for d in V.module_doc(module):
        if d['plain'].startswith(starts):
            return f'<details class="wr"><summary><code>YMGap/{module}.lean</code>: {d["h"]}</summary>{d["html"]}</details>'
    return f'<p class="note">No section "{starts}" in the docstring of YMGap/{module}.lean.</p>'


def title_of(doc):
    """The bold opening of a docstring, as written ('' when there is none)."""
    m = re.match(r'\s*\*\*(.+?)\*\*', doc or '')
    return m.group(1) if m else ''


def routes_map():
    """Nodes with their Lean status and docstring title; edges from the theorems of the reading (hypothesis headed
    by one node, conclusion headed by another), and dashed edges where a node's statement names another node."""
    L = V.lean()
    names = [m[0] for m in MAP]
    nodes = []
    for n, col, y, sub in MAP:
        kind, lab, cls = V.status_of(n)
        doc = L['S'][n]['doc']
        nodes.append(dict(n=n, s=V.short(n), col=col, y=y, sub=sub, st=lab, cls=cls, doc=title_of(doc),
                          open='(open)' in title_of(doc)))
    pairs = {}
    for t in L['T'].values():
        b = t['concl_head']
        if b not in names:
            continue
        for a in t['hyp_stmts']:
            if a in names and a != b:
                pairs.setdefault((a, b), []).append(t)
    edges = []
    for (a, b), ts in sorted(pairs.items()):
        door = b == V.TERMINAL
        st = 'from the sorry' if any(t['reaches_sorry'] for t in ts) else 'proved'
        edges.append(dict(a=a, b=b, kind='thm', door=door, st=st, by=[V.short(t['name']) for t in ts][:4]))
    for b in names:
        val = L['S'][b]['value']
        for a in names:
            if a != b and re.search(r'(?<![\w.])' + re.escape(a) + r'(?![\w.])', val) and (a, b) not in pairs:
                edges.append(dict(a=a, b=b, kind='in', door=False, st='', by=[]))
    return nodes, edges


def closing_runs():
    """The Q8 closing counts, read from scratch_wilson_doubling/*.out."""
    out = {'two': [], 'four': None}
    try:
        with open(V.P('scratch_wilson_doubling', 'closing_2d_q8.out'), encoding='utf-8') as f:
            for line in f:
                m = re.search(r'L=(\d+) beta=([\d.]+): E\[G\]=1-E\[F0\]=([\d.eE+-]+)\s+E\[G W_fill\]=([\d.eE+-]+)\s+ratio=([\d.]+)', line)
                if m:
                    out['two'].append(dict(L=int(m.group(1)), beta=float(m.group(2)), g=float(m.group(3)),
                                           gw=float(m.group(4)), ratio=float(m.group(5))))
    except OSError:
        pass
    try:
        with open(V.P('scratch_wilson_doubling', 'closing_4d_q8_limit.out'), encoding='utf-8') as f:
            t = f.read()
        m1 = re.search(r'N_flat = (\d+), twisted 4-tuples N_tw = (\d+), r = ([\d.]+)', t)
        m2 = re.search(r'E\[1 - F0\] -> ([\d.]+), E\[\(1 - F0\) W_fill\] -> ([\d.]+), ratio -> ([\d.]+)', t)
        if m1 and m2:
            out['four'] = dict(flat=int(m1.group(1)), tw=int(m1.group(2)), r=float(m1.group(3)),
                               g=float(m2.group(1)), gw=float(m2.group(2)), ratio=float(m2.group(3)))
    except OSError:
        pass
    return out


def own_start_run():
    """The two-dimensional SU(2) start defect along a continuum family, read from scratch_own_start/own_start_2d.json."""
    try:
        with open(V.P('scratch_own_start', 'own_start_2d.json'), encoding='utf-8') as f:
            d = json.load(f)
        return {'family': d['family'], 'continuum': d['continuum']}
    except (OSError, KeyError, ValueError):
        return None


def stmt_list(items):
    """Lean names with their status, each with one line of the module's own words (the caller's, from a docstring)."""
    return ('<div class="card lean">' + ''.join(
        f'<div class="ctx">{V.stmt(n)}' + (f'<div class="say">{V.inline(s)}</div>' if s else '') + '</div>'
        for n, s in items) + '</div>')


def main():
    nodes, edges = routes_map()
    runs = closing_runs()
    own = own_start_run()

    r7h, r7 = plan_row('Routes to the terminal', 'R7')
    rows_a = [(k,) + plan_row('The attack', k) for k in ('A4ᶠ', 'A4ˢ', 'A4ᵛ', 'A4ʳ')]

    node_cards = stmt_list([(n['n'], n['doc']) for n in nodes])

    body = []
    # ------------------------------------------------------------------------------------------------- 1 · the map
    body.append(f'''<section id="map">
<h2>1 · How it comes together</h2>
<p class="lede">One quantity runs through all of it: the <b>mean vortex deficit</b>
<code>Φ = (1/q) Σ_k (1 − Z_twisted(z^k)/Z)</code>, the cost of the 't Hooft twist on a sheet of the torus
(<code>TomboulisYaffe.vortexDeficit</code>, <code>FluxSplit.deficit</code>; the two are one number,
{V.stmt('VortexDecay.deficit_eq_vortexDeficit')}, and the public lattice's deficit is theirs,
{V.stmt('WilsonAreaLaw.vortexDeficit_eq_public')}). If <code>Φ</code> falls with the <b>area</b> of the sheet's cross-section,
<code>Φ ≤ K e^(−ρL²)</code> (<code>VortexArea</code>), two things follow, each proved in Lean from it: the area law for Wilson
loops along the family (upward branch), and, with the no-flux half, the flux half of the start of line A and so the terminal
(the chain to the right). The start also <b>needs</b> the flux half: any proof of <code>FamilyOwnStart</code> bounds <code>Φ</code>
at the start cubes (lower right). The two open inputs are the left column.</p>
<div class="chart"><h4>The routes among these statements, read from the theorems of the Lean reading</h4>
<div class="cap">A box is a statement with its status as Lean's output gives it (hover for its docstring's title). A solid arrow
is one or more theorems with a hypothesis headed by the source and a conclusion headed by the target (hover for their
names); blue arrows conclude the terminal (doors). A dashed arrow: the target's statement names the source (a part of
it, not a theorem). Arrows into <code>FamilyOwnStart</code> from the stiffness line are on the attack page.</div>
<div id="map-svg"></div>
<div class="legend"><span style="color:var(--equiv)"><i></i>hypothesis (nothing proves it)</span>
<span style="color:var(--muted)"><i></i>predicate or defined (docstring says open where it does)</span>
<span style="color:var(--live)"><i></i>from the sorry</span><span style="color:var(--sealed)"><i class="ln"></i>theorem, proved</span>
<span style="color:var(--door)"><i class="ln"></i>door</span></div></div>
{node_cards}
<h3>Proved at every coupling, on every torus (no family, no open input)</h3>
{stmt_list([
        ('KanazawaEndgame.tomboulis_yaffe', '`|⟨W(R × T)⟩| ≤ ((d²)^{RT/n²} + 1) (1 − ⟨F⁰⟩)^{RT/n²}`, every gauge group with a scalar centre element of order `q ≥ 2`, every `β`.'),
        ('FluxSplit.excited_wilson', '`Z − Z₀ = Z · Φ`: the excited flux sectors carry exactly the mean vortex deficit.'),
        ('FluxSplit.doublingDefect_split', 'the start defect is the no-flux defect, up to `Φ(n)/(1 − Φ(n))` above and `Φ(2n)/(16(1 − Φ(2n)))` below.'),
        ('FluxCost.vortexDeficit_le', '`Φ(n) ≤ 2 (log Z(n) − log Z(2n)/16)`: the start defect bounds the vortex deficit.'),
        ('FluxSectors.wilson_flux_nonneg', 'the flux sectors of their transfer kernel are nonnegative at every even time period.'),
        ('LatticeBridge.twistedPartition_sheet_eq_twTrace', 'the public twisted partition function is the twisted trace `Tr(κᵏ K^{N+1})` of their kernel.'),
    ])}
</section>''')

    # ----------------------------------------------------------------------------------------- 2 · twist and sectors
    body.append(f'''<section id="twist">
<h2>2 · The sheet, the twist and the flux sectors</h2>
<p class="lede">The twist lives on a <b>sheet</b>: the plaquettes of the plane (time, <code>i</code>) at one time step and one value
<code>xᵢ = s</code>, wound round the two other directions (<code>FluxSectors.sheetTwist</code>). In space the sheet is the plane
<code>xᵢ = s</code>, an <code>L × L</code> cross-section of the torus. A central twist on it is a symmetry of their transfer kernel
({V.stmt('FluxSectors.heat_sheet')}); twisting one time step inserts it ({V.stmt('FluxSectors.heat_sheet_right')}). The
electric flux sectors are the finite Fourier transform of the twisted partition functions, and both sides are nonnegative:
{V.stmt('FluxSectors.sum_flux')}, {V.stmt('FluxSectors.twTrace_eq_sum_flux')}, {V.stmt('FluxSectors.flux_nonneg')}.
The sectors with flux carry exactly <code>Φ</code>: {V.stmt('FluxSplit.excited_eq')}.</p>
<div class="grid2">
<div class="chart"><h4>The sheet in space</h4><div class="cap">The spatial torus (side <code>L</code>, three directions); the twist's sheet is the
plane <code>xᵢ = s</code>, of area <code>L²</code>. Drag the slider to move it.</div>
<div class="controls"><div class="ctl"><label>sheet position <b id="sv">s</b></label><input type="range" id="s" min="0" max="7" step="1" value="3"></div></div>
<div id="cube"></div></div>
<div class="chart"><h4>Sectors and twisted values (a model)</h4><div class="cap">A model, chosen with the sliders: every sector with nonzero flux costs
<code>e^(−σA)</code> against the sector with none. From it the page computes the twisted values <code>Z(κᵏ)/Z = Σₑ χ(ke) Zₑ/Z</code>
(<code>twisted_eq_sum</code>), <code>Φ</code>, and both sides of <code>excited_eq</code>.</div>
<div class="controls"><div class="ctl"><label>centre of order <b id="Nv">N</b> (SU(N))</label><input type="range" id="N" min="2" max="6" step="1" value="3"></div>
<div class="ctl"><label>cost of a unit of flux <b id="sav">σA</b></label><input type="range" id="sa" min="0" max="10" step="0.05" value="2"></div></div>
<div id="sect"></div><div class="stats" id="st-sect"></div></div>
</div>
<p class="note">Why this is the surface area: in the model, a flux sector's weight <code>e^(−σA)</code> is a string tension times the area its flux
sweeps (a length <code>L</code> round the torus for a time <code>L</code>). The Lean does not say this; it says the sectors are
nonnegative, add up to <code>Z</code>, and carry <code>Φ</code>. Section 7 shows a case where the area is measured.</p>
{V.lean_card(['FluxSplit.excited_eq', 'FluxSectors.twistZ_eq_twTrace', 'LatticeBridge.twistedPartition_eq_twistZ'], 'The sectors in Lean')}
</section>''')

    # ------------------------------------------------------------------------------------------ 3 · the loop chain
    body.append(f'''<section id="loops">
<h2>3 · Wilson loops: the doubling chain</h2>
<p class="lede">The Tomboulis–Yaffe chain bounds a Wilson loop by the vortex deficit. Each step is one Schwarz inequality of reflection
positivity across a plane through an edge of the rectangle ({V.stmt('WilsonDoubling.doubling_step')},
{V.stmt('VortexMerge.vortex_doubling_step')}): the rectangle doubles, the bound takes a square root, and the vortex inserted
in the rectangle is carried along ({V.stmt('VortexChain.vortex_time_step')}, {V.stmt('VortexChain.vortex_space_step')}). The
endgame stops at the half-filled plane <code>n × L</code>, where one more Schwarz step closes on the Polyakov loop
({V.stmt('KanazawaEndgame.rect_half')}, {V.stmt('KanazawaEndgame.half_schwarz')}, {V.stmt('KanazawaEndgame.re_deficit_poly_le')}).
The result is {V.stmt('KanazawaEndgame.tomboulis_yaffe')}.</p>
<div class="grid2">
<div class="chart"><h4>The chain on the plane (<code>i</code>, time), torus of side n = 16</h4>
<div class="cap">The rectangle <code>R × T</code> with its corner at the origin and the vortex <code>V</code> (the marked plaquette) inside it. Step through
the doublings: time first, up to <code>T = L = 8</code>, then space up to <code>R = n</code>.</div>
<div class="controls"><span>R</span><span id="Rb"></span><span>T</span><span id="Tb"></span></div>
<div class="controls"><button class="btn" id="step">double</button><button class="btn" id="reset">back to R × T</button></div>
<div id="plane"></div><div id="chain-text" class="eq"></div></div>
<div class="chart"><h4>The bound against the area fraction</h4>
<div class="cap"><code>((d²)^a + 1) Φ^a</code> with <code>a = RT/n²</code>, the right side of <code>tomboulis_yaffe</code>; the marked point is the rectangle on the left.
It is an area law, <code>e^(−σ·RT)</code> with <code>σ = −log Φ / n²</code>, exactly when <code>Φ</code> is small; nothing proves that.</div>
<div class="controls"><div class="ctl"><label>log₁₀ Φ <b id="phv"></b></label><input type="range" id="ph" min="-12" max="0" step="0.1" value="-4"></div>
<div class="ctl"><label>d (representation dimension) <b id="dv"></b></label><input type="range" id="d" min="2" max="5" step="1" value="3"></div></div>
<div id="tyb"></div><div class="stats" id="st-ty"></div></div>
</div>
{V.lean_card(['KanazawaEndgame.tomboulis_yaffe', 'WilsonDoubling.chessboard_rpow', 'VortexChain.vortex_chessboard_rpow'], 'The chain in Lean')}
</section>''')

    # ---------------------------------------------------------------------------------------------- 4 · the closing
    two = runs['two']
    four = runs['four']
    two_txt = (f'{len(two)} couplings, ratio {", ".join(str(r["ratio"]) for r in two)}' if two else 'not found')
    body.append(f'''<section id="closing">
<h2>4 · The closing at the filled plane, and its repair</h2>
<p class="lede">Kanazawa's proof runs the chain to the filled plane <code>n × n</code>, where the loop is the commutator of the two
winding loops through a point ({V.stmt('WilsonDoubling.rect_filled')}), and closes with constant 1
({V.stmt('KanazawaTheorem2.DeficitClosing')}). For an abelian group the commutator is <code>1</code> and the inequality holds
outright ({V.stmt('KanazawaTheorem2.kanazawa_theorem2_comm')}). For <code>Q8 ⊂ SU(2)</code> the closing with constant 1 is
false: the runs below. The endgame avoids it: it stops at the half-filled plane, where the constant is <code>d²</code>.</p>
<div class="grid2">
<div class="chart"><h4>2D, Q8 on the 2 × 2 torus, exact (scratch_wilson_doubling/closing_2d_q8.out)</h4>
<div class="cap"><code>E[1 − F⁰]</code> and <code>E[(1 − F⁰) W_fill]</code> at each β, read from the run. The closing asks the second to be at most the first.</div>
<div id="cl2"></div></div>
<div class="chart"><h4>The ratio, 2D at every β and 4D as β → ∞ (closing_4d_q8_limit.out)</h4>
<div class="cap">The ratio <code>E[(1 − F⁰) W_fill] / E[1 − F⁰]</code>; the closing with constant 1 needs it at most 1 (the dashed line).</div>
<div id="clr"></div><div class="stats" id="st-cl"></div></div>
</div>
<p class="note">Read from the runs: 2D, {two_txt}; 4D limit: {('flat 4-tuples ' + str(four['flat']) + ', twisted ' + str(four['tw']) + ', r = ' + str(four['r']) + ', ratio ' + str(four['ratio'])) if four else 'not found'}.
Both models have every property the chain uses (reflection positivity, the merge, the moves), so no argument from those properties alone
proves the closing with constant 1 (the docstring of <code>DeficitClosing</code>).</p>
{V.lean_card(['KanazawaTheorem2.kanazawa_theorem2_with', 'KanazawaEndgame.deficit_area_law'], 'With a constant, and the repair')}
</section>''')

    # ------------------------------------------------------------------------------------------ 5 · along the family
    body.append(f'''<section id="family">
<h2>5 · Surface area along the family</h2>
<p class="lede">Along their family the physical side <code>L = a·n</code> grows without bound. The open input
{V.stmt('VortexDecay.VortexArea')} asks the deficit to fall with the area of the cross-section, <code>Φ ≤ K e^(−ρL²)</code>, on the
family's own torus and its double, every sheet. From it, {V.stmt('WilsonAreaLaw.familyWilsonArea_of_vortexArea')} gives the area
law for Wilson loops, <code>|⟨W(R × T)⟩| ≤ (d + 1) max(1, K) e^(−ρ (aR)(aT))</code> (the string tension is <code>ρ</code>). The start
needs much less: <code>Φ ≤ min(½, (c/4) e^(−ΔL))</code>, decay <b>linear</b> in <code>L</code>, and the area decay gives it once
<code>L</code> is large ({V.stmt('VortexDecay.area_le_min')}).</p>
<div class="controls"><div class="ctl"><label>ρ <b id="rhov"></b></label><input type="range" id="rho" min="0.02" max="1.5" step="0.01" value="0.375"></div>
<div class="ctl"><label>log₁₀ K <b id="Kv"></b></label><input type="range" id="K" min="-2" max="3" step="0.1" value="0"></div>
<div class="ctl"><label>log₁₀ c <b id="cv"></b></label><input type="range" id="c" min="-8" max="0" step="0.1" value="-3"></div>
<div class="ctl"><label>Δ as a fraction of ρ <b id="Dv"></b></label><input type="range" id="Dl" min="0.05" max="1" step="0.01" value="1"></div></div>
<div class="grid2">
<div class="chart"><h4>The vortex deficit the input allows, against what the start needs</h4>
<div class="cap"><code>K e^(−ρL²)</code> (area) and <code>min(½, (c/4) e^(−ΔL))</code> (linear) against the physical side <code>L</code>. The dashed line is the
side from which <code>area_le_min</code> proves the first below the second: <code>ρ(L − 1) ≥ max(log(4K/c), log(2K))</code>, <code>Δ ≤ ρ</code>.</div>
<div id="fam1"></div></div>
<div class="chart"><h4>The Wilson-loop area law it gives</h4>
<div class="cap"><code>(d + 1) max(1, K) e^(−ρ·A)</code> against the physical area <code>A = (aR)(aT)</code> of the loop (<code>familyWilsonArea_of_vortexArea</code>, scalar centre
in the time axis); <code>d</code> from the slider of section 3.</div>
<div id="fam2"></div></div>
</div>
<div class="stats" id="st-fam"></div>
<p class="note">The default <code>ρ = 0.375</code> is the rate measured in two dimensions (section 7), put here for scale; the four-dimensional
<code>ρ</code>, if there is one, is not known.</p>
{V.lean_card(['VortexDecay.VortexArea', 'WilsonAreaLaw.FamilyWilsonArea', 'VortexDecay.area_le_min'], 'The family statements')}
{doc_part('WilsonAreaLaw', 'What it means')}
</section>''')

    # ----------------------------------------------------------------------------------------- 6 · the start split
    body.append(f'''<section id="start">
<h2>6 · The start, split by the centre</h2>
<p class="lede">The start of line A is the doubling defect <code>D = log Z(n) − log Z(2n)/16</code> at the family's own torus. Split along the
flux sectors it is the no-flux defect <code>D₀</code> plus the flux part, bounded both ways: from above
{V.stmt('FluxSplit.doublingDefect_split')} (<code>D ≤ D₀ + Φ(n)/(1 − Φ(n))</code>, and <code>D ≥ D₀ − Φ(2n)/(16(1 − Φ(2n)))</code>), and from
below by the flux alone, {V.stmt('FluxCost.vortexDeficit_le')} (<code>D ≥ Φ(n)/2</code>, no hypothesis). So the start is, up to constants,
both halves: confinement of the centre flux and the defect of the sector with no flux. The door from the two halves is
{V.stmt('SplitDoor.jointExistenceWithGap_of_split')}.</p>
<div class="controls"><div class="ctl"><label>log₁₀ Φ(n) <b id="p1v"></b></label><input type="range" id="p1" min="-12" max="-0.31" step="0.05" value="-5"></div>
<div class="ctl"><label>log₁₀ Φ(2n) <b id="p2v"></b></label><input type="range" id="p2" min="-14" max="-0.31" step="0.05" value="-9"></div>
<div class="ctl"><label>log₁₀ D₀(n) <b id="d0v"></b></label><input type="range" id="d0" min="-12" max="0" step="0.05" value="-6"></div></div>
<div class="chart"><h4>Where the start defect D can lie</h4><div class="cap">The interval for <code>D</code> that the three proved inequalities leave, for the values on the sliders
(log scale). Green: the interval; the ticks are <code>Φ(n)/2</code> (<code>vortexDeficit_le</code>), <code>D₀</code>, and <code>D₀ + Φ/(1 − Φ)</code>
(<code>doublingDefect_split</code>).</div><div id="split"></div></div>
<div class="stats" id="st-split"></div>
{V.lean_card(['SplitDoor.FamilySplitStart', 'SplitDoor.ownStart_of_split', 'VortexDecay.splitStart_of_halves', 'familyVortexStart_of_ownStart'], 'The doors and the necessity')}
</section>''')

    # ----------------------------------------------------------------------------------------- 7 · measured, 2D
    body.append(f'''<section id="measured">
<h2>7 · Measured: the start defect in two dimensions, exactly</h2>
<p class="lede">The one case where the start defect can be followed exactly along a continuum family: SU(2) on an <code>n × n</code> torus, <code>g² = 1</code>,
spacing <code>a = L/n</code>, <code>β = 4n²/L²</code> (scratch_own_start/RESULTS.md; the numbers are read from <code>own_start_2d.json</code>). At fixed physical
side the lattice defect converges as the spacing goes to zero, and the continuum defect falls like the exponential of an <b>area</b>,
<code>−log D / L²</code> settling at a constant. Two-dimensional Yang–Mills has no glueballs; this checks the form of the start statement, not the
four-dimensional inequality.</p>
<div class="grid2"><div class="chart"><h4>D(n) along the family, at each physical side L</h4><div class="cap">Two dimensions: <code>D = log Z(n) − log Z(2n)/4</code> (four copies in place of sixteen); log scale; one series per lattice size, and the continuum.</div><div id="m1"></div></div>
<div class="chart"><h4>−log D / L² in the continuum</h4><div class="cap">The rate of the area decay; the dashed line is <code>C₂(½) g²/2</code> with <code>g² = 1</code>, the reading of RESULTS.md.</div><div id="m2"></div></div></div>
<div class="stats" id="st-m"></div>
</section>''')

    # ----------------------------------------------------------------------------------------- 8 · the no-flux half
    body.append(f'''<section id="noflux">
<h2>8 · The no-flux half, by one-direction defects and letters</h2>
<p class="lede">The other open input is the no-flux defect <code>D₀</code>, a four-direction doubling defect. {V.stmt('BoxFromDirections.delta_four_le')}
bounds the four-direction defect by fifteen times the largest one-direction defect, with no positivity; {V.stmt('BoxFromDirections.D_le_of_dominated')}
bounds a one-direction defect of a spectrum dominated by a confined holonomy integral by <code>2B</code>, <code>B = z/(1 − z)²</code> from the letter
<code>z</code>; together {V.stmt('BoxFromDirections.delta_four_le_letters')}. In that form the no-flux half is {V.stmt('BoxFromDirections.NoFluxDirections')},
and {V.stmt('BoxFromDirections.noFluxDecay_of_directions')} gives <code>NoFluxDecay</code>.</p>
<div class="controls"><div class="ctl"><label>letter z <b id="zv"></b></label><input type="range" id="z" min="0.001" max="0.9" step="0.001" value="0.05"></div></div>
<div class="chart"><h4>One direction 2B, four directions 30B, against the letter</h4><div class="cap">The right sides of <code>D_le_of_dominated</code> and
<code>delta_four_le_letters</code>, <code>B = z/(1 − z)²</code>. The domination itself (every winding of the no-flux sector massive, uniformly
along the family) is the open physics.</div><div id="lt"></div><div class="stats" id="st-lt"></div></div>
</section>''')

    # ----------------------------------------------------------------------------------------- 9 · the plan's rows
    rows_html = ''.join(f'<h3>Row {k}</h3>' + row_html(h, r) for k, h, r in rows_a)
    body.append(f'''<section id="plan">
<h2>9 · The plan's rows, as written</h2>
<p class="lede">Row R7 of "Routes to the terminal" and the rows of line A that these modules changed (PLAN.md, "The attack").</p>
<h3>Row R7</h3>{row_html(r7h, r7)}
{rows_html}
</section>''')

    # ------------------------------------------------------------------------------------------- what is not here
    nots = ''.join(not_here(m) for m in ('WilsonAreaLaw', 'VortexDecay', 'FluxSplit', 'SplitDoor', 'FluxCost',
                                          'BoxFromDirections', 'KanazawaTheorem2', 'VortexChain', 'TomboulisYaffe',
                                          'FluxSectors'))
    body.append(f'''<section id="not">
<h2>What is not here</h2>
<div class="open-note"><b>Neither open input is proved.</b> <code>VortexArea</code> (the decay of the vortex free energy with the cross-section)
is the Tomboulis–Yaffe open problem of confinement; <code>NoFluxDecay</code> (the defect of the sector with no flux) is the glueball gap. The
terminal <code>JointExistenceWithGap</code> rests on the project's one <code>sorry</code>; nothing on this page is a step on
<code>WordLossContraction</code>. The flux is along one direction (one sheet); the area law is for rectangles in the plane of the vortex,
not the whole plane.</div>
<div class="written">{nots}</div>
</section>''')

    blob = {'nodes': nodes, 'edges': edges, 'runs': runs, 'own': own}
    script = SCRIPT
    anchors = [('map', '1 · How it comes together'), ('twist', '2 · The sheet and the sectors'), ('loops', '3 · The loop chain'),
               ('closing', '4 · The closing'), ('family', '5 · Area along the family'), ('start', '6 · The start split'),
               ('measured', '7 · Measured in 2D'), ('noflux', '8 · The no-flux half'), ('plan', '9 · Plan rows'),
               ('not', 'What is not here')]
    foot = V.footer('The pictures are computed in the browser (float64) from the formulas of the Lean statements named beside them, or '
                    'are models chosen with sliders and called that: pictures, not receipts and not statuses. The routes map takes its '
                    'arrows from the theorems of the reading. The Q8 and two-dimensional numbers are read from the runs\' files.')
    V.write('area.html', V.page('area.html', 'ym_gap · area law, vortices and the start', anchors, '\n'.join(body), foot, blob, script))
    L = V.lean()
    print(f'map: {len(nodes)} statements, {len(edges)} arrows ({sum(e["kind"] == "thm" for e in edges)} from theorems); '
          f'Q8 runs: {len(two)} two-dimensional rows, four-dimensional limit {"read" if four else "missing"}; '
          f'two-dimensional family {"read" if own else "missing"}; reading of {L["read_on"]}')


SCRIPT = r'''
const C = k => 'var(--c' + k + ')';
const lfmt = v => { const e = Math.round(Math.log10(v)); return Math.abs(e) <= 2 ? fmt(v) : '1e' + e; };
const lticks = (lo, hi) => { const a = Math.ceil(Math.log10(lo) - 1e-9), b = Math.floor(Math.log10(hi) + 1e-9), st = b - a > 16 ? 4 : b - a > 8 ? 2 : 1, t = []; for (let e = b; e >= a; e -= st) t.push(Math.pow(10, e)); return t; };
const stat = (v, l) => `<div class="stat"><b>${esc(v)}</b><span>${esc(l)}</span></div>`;
const stCol = s => s === 'proved' ? 'var(--sealed)' : s === 'hypothesis' ? 'var(--equiv)' : s === 'from the sorry' ? 'var(--live)' : s === 'the sorry' || s === 'open: the sorry' ? 'var(--open)' : 'var(--muted)';
const stBg = s => s === 'proved' ? 'var(--sealed-bg)' : s === 'hypothesis' ? 'var(--equiv-bg)' : s === 'from the sorry' ? 'var(--live-bg)' : 'var(--soft)';

// ---------------------------------------------------------------------------------------------- 1 · the map
function drawMap(){
  const W = 1140, H = 530, BW = 204, BH = 60, cx = c => 110 + c * 230;
  const pos = {}; D.nodes.forEach(n => { pos[n.n] = {x: cx(n.col), y: n.y}; });
  let s = `<defs><marker id="ah" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M1 1L9 5L1 9" fill="none" stroke="context-stroke" stroke-width="1.6"/></marker></defs>`;
  D.edges.forEach(e => { const a = pos[e.a], b = pos[e.b]; if (!a || !b) return;
    let x1, y1, x2, y2;
    if (Math.abs(a.x - b.x) < 5){ x1 = a.x; x2 = b.x; y1 = a.y + (b.y > a.y ? BH / 2 : -BH / 2); y2 = b.y + (b.y > a.y ? -BH / 2 : BH / 2); }
    else { x1 = a.x + (b.x > a.x ? BW / 2 : -BW / 2); x2 = b.x + (b.x > a.x ? -BW / 2 : BW / 2); y1 = a.y; y2 = b.y; }
    const mx = (x1 + x2) / 2, d = Math.abs(a.x - b.x) < 5 ? `M${x1},${y1}L${x2},${y2 - Math.sign(y2 - y1) * 2}` : `M${x1},${y1}C${mx},${y1} ${mx},${y2} ${x2 - Math.sign(x2 - x1) * 2},${y2}`;
    const col = e.kind === 'in' ? 'var(--muted)' : e.door ? 'var(--door)' : stCol(e.st);
    const tipT = e.kind === 'in' ? `the statement <code>${esc(e.b.replace('YangMills.', ''))}</code> names <code>${esc(e.a.replace('YangMills.', ''))}</code>` : `${e.door ? 'door' : 'theorem'} (${esc(e.st)}): ` + e.by.map(x => '<code>' + esc(x) + '</code>').join(', ');
    s += `<path d="${d}" fill="none" stroke="${col}" stroke-width="${e.door ? 2.2 : 1.6}"${e.kind === 'in' ? ' stroke-dasharray="5 4"' : ''} marker-end="url(#ah)"/>`;
    s += `<path d="${d}" fill="none" stroke="transparent" stroke-width="12" data-tip="${esc(tipT)}"/>`; });
  D.nodes.forEach(n => { const p = pos[n.n], c = stCol(n.st), nm = n.s.split('.').pop();
    const tipT = `<b>${esc(n.s)}</b><br>${esc(n.st)}${n.doc ? '<br>' + esc(n.doc) : ''}`;
    s += `<a href="index.html#/stmt/${esc(n.n)}"><g data-tip="${esc(tipT)}"><rect x="${p.x - BW / 2}" y="${p.y - BH / 2}" width="${BW}" height="${BH}" rx="9" fill="${stBg(n.st)}" stroke="${c}" stroke-width="${n.n.endsWith('JointExistenceWithGap') ? 2 : 1.2}"/>`;
    s += `<text class="ink" x="${p.x}" y="${p.y - 9}" text-anchor="middle" style="font-size:12.5px;font-weight:650">${esc(nm)}</text>`;
    s += `<text x="${p.x}" y="${p.y + 7}" text-anchor="middle" style="font-size:11px">${esc(n.sub)}</text>`;
    s += `<text x="${p.x}" y="${p.y + 22}" text-anchor="middle" style="font-size:10.5px;fill:${c}">${esc(n.st)}${n.open && n.st !== 'hypothesis' ? ' · docstring: open' : ''}</text></g></a>`; });
  $('map-svg').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}" role="img" aria-label="Routes among the area-law and start statements">${s}</svg>`;
}

// ----------------------------------------------------------------------------------------- 2 · sheet and sectors
function drawCube(){
  const s = +$('s').value, n = 8, W = 420, H = 300, u = 22;
  $('sv').textContent = s;
  const P = (x, y, z) => [150 + u * x - u * 0.55 * z, 250 - u * y + u * 0.42 * z].map(v => v.toFixed(1));
  const L = (a, b, st) => { const p = P(...a), q = P(...b); return `<line x1="${p[0]}" y1="${p[1]}" x2="${q[0]}" y2="${q[1]}" ${st}/>`; };
  let g = '';
  const E = [[[0,0,0],[n,0,0]],[[0,n,0],[n,n,0]],[[0,0,n],[n,0,n]],[[0,n,n],[n,n,n]],[[0,0,0],[0,n,0]],[[n,0,0],[n,n,0]],[[0,0,n],[0,n,n]],[[n,0,n],[n,n,n]],[[0,0,0],[0,0,n]],[[n,0,0],[n,0,n]],[[0,n,0],[0,n,n]],[[n,n,0],[n,n,n]]];
  E.forEach(e => { g += L(e[0], e[1], 'class="axis"'); });
  for (let k = 1; k < n; k++){ g += L([s, k, 0], [s, k, n], 'class="gridl"') + L([s, 0, k], [s, n, k], 'class="gridl"'); }
  const q = [P(s, 0, 0), P(s, n, 0), P(s, n, n), P(s, 0, n)];
  g += `<polygon points="${q.map(p => p.join(',')).join(' ')}" fill="${C(2)}" fill-opacity="0.22" stroke="${C(2)}" stroke-width="1.6"/>`;
  const t = (x, y, z, str, extra = '') => { const p = P(x, y, z); return `<text x="${p[0]}" y="${p[1]}" ${extra}>${str}</text>`; };
  g += t(n + 0.3, -0.6, 0, 'i →') + t(-0.9, n + 0.4, 0, 'j') + t(-0.4, -0.5, n + 0.6, 'k');
  g += `<text x="14" y="22" fill="${C(2)}">the sheet xᵢ = ${s}: a plane of area L², wound round j and k</text>`;
  $('cube').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}" role="img" aria-label="The sheet of the twist in the spatial torus">${g}</svg>`;
}
function drawSect(){
  const N = +$('N').value, sa = +$('sa').value, x = Math.exp(-sa); $('Nv').textContent = N; $('sav').textContent = fmt(sa, 3);
  const s = []; for (let e = 0; e < N; e++) s.push(e === 0 ? 1 : x); const S = s.reduce((a, b) => a + b, 0);
  const w = []; for (let k = 0; k < N; k++){ let re = 0; for (let e = 0; e < N; e++) re += Math.cos(2 * Math.PI * k * e / N) * s[e]; w.push(re); }
  const phi = w.reduce((a, v) => a + (1 - v / S), 0) / N;
  const cats = []; for (let e = 0; e < N; e++) cats.push({label: 'e = ' + e + '\nk = ' + e, bars: [{v: s[e] / S, color: C(1), tip: 'sector e = ' + e + ': Zₑ/Z = ' + fmt(s[e] / S)}, {v: w[e] / S, color: C(2), tip: 'twist k = ' + e + ': Z(κᵏ)/Z = ' + fmt(w[e] / S)}]});
  bars($('sect'), {w: 560, h: 250, y: {max: 1, label: 'fraction of Z'}, cats, b: 52});
  $('st-sect').innerHTML = stat(fmt(phi), 'Φ = mean of 1 − Z(κᵏ)/Z') + stat(fmt(1 - s[0] / S), '(Z − Z₀)/Z') + stat(fmt(Math.abs((S - s[0]) - S * phi), 2), '|(Z − Z₀) − Z·Φ| (excited_eq)')
    + stat(fmt(Math.min(...s) / S), 'smallest sector (≥ 0)');
}

// ---------------------------------------------------------------------------------------------- 3 · loop chain
const n16 = 16, L8 = 8;
let R0 = 2, T0 = 2, R = 2, T = 2, va = 0, vb = 0, steps = [];
function btns(id, vals, cur, cb){ $(id).innerHTML = vals.map(v => `<button class="btn${v === cur ? ' on' : ''}" data-v="${v}">${v}</button>`).join(' ');
  $(id).querySelectorAll('button').forEach(b => b.addEventListener('click', () => cb(+b.dataset.v))); }
function resetChain(){ R = R0; T = T0; va = 0; vb = 0; steps = [`|⟨G W(${R} × ${T})⟩|`]; drawPlane(); drawTY(); }
function stepChain(){
  if (T < L8){ steps.push(`≤ |⟨G W(${R} × ${2 * T})⟩|^(1/2)   time step: the vortex from time ${va} to ${va + T}`); va += T; T *= 2; }
  else if (R < n16){ steps.push(`≤ |⟨G W(${2 * R} × ${T})⟩|^(1/2)   space step: the vortex from xᵢ = ${vb} to ${vb + R}`); vb += R; R *= 2; }
  else if (steps[steps.length - 1].indexOf('Polyakov') < 0){ steps.push(`half-filled plane n × L: one Schwarz step, ‖tr P‖² ≤ d²: |⟨G W(n × L)⟩|² ≤ d² (1 − ⟨F⁰⟩)   (re_deficit_poly_le, the Polyakov loop P)`); }
  drawPlane();
}
function drawPlane(){
  btns('Rb', [1, 2, 4, 8, 16], R0, v => { R0 = v; resetChain(); }); btns('Tb', [1, 2, 4, 8], T0, v => { T0 = v; resetChain(); });
  const W = 420, H = 420, u = 24, ox = 12, oy = H - 12, X = i => ox + i * u, Y = t => oy - t * u;
  let g = '';
  for (let k = 0; k <= n16; k++){ g += `<line class="gridl" x1="${X(k)}" y1="${Y(0)}" x2="${X(k)}" y2="${Y(n16)}"/><line class="gridl" x1="${X(0)}" y1="${Y(k)}" x2="${X(n16)}" y2="${Y(k)}"/>`; }
  g += `<rect x="${X(0)}" y="${Y(L8)}" width="${n16 * u}" height="${L8 * u}" fill="var(--band)"/>`;
  g += `<rect x="${X(0)}" y="${Y(T0)}" width="${R0 * u}" height="${T0 * u}" fill="none" stroke="var(--muted)" stroke-width="1.2" stroke-dasharray="4 3"/>`;
  g += `<rect x="${X(0)}" y="${Y(T)}" width="${R * u}" height="${T * u}" fill="${C(1)}" fill-opacity="0.12" stroke="${C(1)}" stroke-width="2.2"/>`;
  g += `<rect x="${X(vb) + 3}" y="${Y(va + 1) + 3}" width="${u - 6}" height="${u - 6}" fill="${C(2)}" rx="3"/>`;
  g += `<text x="${X(n16) - 4}" y="${Y(L8) + 14}" text-anchor="end">the half-filled plane n × L</text><text x="${X(vb) + u + 4}" y="${Y(va + 1) + 16}" fill="${C(2)}">V</text>`;
  g += `<text x="${X(n16)}" y="${Y(0) + 0}" text-anchor="end" dy="-3">i →</text><text x="${X(0) + 4}" y="${Y(n16) + 12}">time</text>`;
  $('plane').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}" role="img" aria-label="The doubling chain on the plane">${g}</svg>`;
  const a = R0 * T0 / (n16 * n16);
  $('chain-text').textContent = steps.join('\n') + `\n\nexponent after the whole chain: RT/n² = ${R0}·${T0}/256 = ${fmt(a, 4)}   (G = 1 − F⁰[V])`;
}
function drawTY(){
  const lp = +$('ph').value, phi = Math.pow(10, lp), d = +$('d').value; $('phv').textContent = fmt(lp, 3); $('dv').textContent = d;
  const f = a => (Math.pow(d * d, a) + 1) * Math.pow(phi, a), pts = [];
  for (let k = 1; k <= 200; k++){ const a = k / 400; pts.push([a, f(a)]); }
  const a0 = R0 * T0 / 256, marks = [];
  const dy = []; [1, 2, 4, 8, 16].forEach(r => [1, 2, 4, 8].forEach(t => { const a = r * t / 256; if (a <= 0.5) dy.push([a, f(a), r + ' × ' + t + ': a = ' + fmt(a) + ', bound ' + fmt(f(a))]); }));
  plot($('tyb'), {w: 560, h: 290, x: {min: 0, max: 0.5, label: 'a = RT/n²'}, y: {min: Math.max(1e-14, f(0.5) / 10), max: 10, log: true, label: 'bound on |⟨W(R × T)⟩|', fmt: lfmt, ticks: lticks(Math.max(1e-14, f(0.5) / 10), 10)},
    hlines: [{y: 1, label: '', color: 'var(--muted)'}], series: [{pts, line: true, color: C(1)}, {pts: dy, color: C(1), r: 2.6, open: true}],
    marks: [{x: a0, y: f(a0), label: R0 + ' × ' + T0, color: C(2)}]});
  $('st-ty').innerHTML = stat(fmt(f(a0)), 'bound for ' + R0 + ' × ' + T0) + stat(fmt(-Math.log(phi) / 256, 3), 'σ = −log Φ / n² per lattice area') + stat(fmt(Math.pow(d * d, a0), 3), '(d²)^a, the twist-eater cost');
}

// ------------------------------------------------------------------------------------------------ 4 · closing
function drawClosing(){
  const two = D.runs.two, four = D.runs.four;
  if (!two.length){ $('cl2').innerHTML = '<p class="note">The run file was not found.</p>'; }
  else bars($('cl2'), {w: 560, h: 270, y: {min: 1e-5, max: 2, log: true, label: 'expectation', ticks: [1e-5, 1e-4, 1e-3, 1e-2, 0.1, 1]}, cats: two.map(r => ({label: 'β = ' + r.beta, bars: [
    {v: r.g, color: C(3), text: '', tip: 'β = ' + r.beta + ': E[1 − F⁰] = ' + fmt(r.g, 6)}, {v: r.gw, color: C(2), text: '', tip: 'β = ' + r.beta + ': E[(1 − F⁰) W_fill] = ' + fmt(r.gw, 6)}]}))});
  const cats = two.map(r => ({label: '2D\nβ = ' + r.beta, bars: [{v: r.ratio, color: C(2), tip: 'ratio ' + r.ratio}]}));
  if (four) cats.push({label: '4D\nβ → ∞', bars: [{v: four.ratio, color: C(4), tip: 'flat ' + four.flat + ', twisted ' + four.tw + ', r = ' + four.r + ': ratio ' + four.ratio}]});
  bars($('clr'), {w: 560, h: 270, y: {max: 4.6, label: 'ratio', ticks: [0, 1, 2, 3, 4]}, cats, b: 50});
  { const svg = $('clr').querySelector('svg'), Hh = 270, m = {t: 16, b: 50}, y1 = Hh - m.b - (1 / 4.6) * (Hh - m.t - m.b);
    svg.insertAdjacentHTML('beforeend', `<line class="hl" x1="58" x2="546" y1="${y1}" y2="${y1}" stroke="var(--open)"/>`); }
  $('st-cl').innerHTML = (two.length ? stat(String(two[0].ratio), '2D ratio, every β') : '') + (four ? stat(String(four.ratio), '4D ratio as β → ∞') + stat(four.tw + ' / ' + four.flat, 'twist eaters / flat 4-tuples') : '');
}

// ---------------------------------------------------------------------------------------------- 5 · the family
function drawFamily(){
  const rho = +$('rho').value, K = Math.pow(10, +$('K').value), c = Math.pow(10, +$('c').value), Dl = +$('Dl').value * rho, d = +$('d').value;
  $('rhov').textContent = fmt(rho, 3); $('Kv').textContent = fmt(+$('K').value, 2); $('cv').textContent = fmt(+$('c').value, 2); $('Dv').textContent = fmt(+$('Dl').value, 2) + ' (Δ = ' + fmt(Dl, 3) + ')';
  const T = Math.max(Math.log(4 * K / c), Math.log(2 * K), 0), Lstar = Math.max(1, 1 + T / rho), Lmax = Math.max(16, Math.ceil(Lstar * 1.15));
  const area = [], need = [];
  for (let k = 0; k <= 600; k++){ const L = k * Lmax / 600; area.push([L, K * Math.exp(-rho * L * L)]); need.push([L, Math.min(0.5, c / 4 * Math.exp(-Dl * L))]); }
  let cross = null; for (let k = 1; k < area.length; k++) if (area[k][1] <= need[k][1] && area[k - 1][1] > need[k - 1][1]) cross = area[k][0];
  if (cross === null && area[0][1] <= need[0][1]) cross = 0;
  const ymin = Math.max(1e-40, Math.min(need[need.length - 1][1], 1e-6) / 1e4), ymax = Math.max(10, K * 2);
  plot($('fam1'), {w: 560, h: 300, x: {min: 0, max: Lmax, label: 'physical side L'}, y: {min: ymin, max: ymax, log: true, label: 'vortex deficit Φ', fmt: lfmt, ticks: lticks(ymin, ymax)},
    vlines: [{x: Lstar, label: 'area_le_min from here', color: 'var(--sealed)'}], series: [{pts: area, line: true, color: C(2)}, {pts: need, line: true, color: C(1), dash: true}],
    marks: cross !== null ? [{x: cross, y: Math.min(0.5, c / 4 * Math.exp(-Dl * cross)), label: 'the curves cross', color: 'var(--ink)'}] : []});
  const Kp = (d + 1) * Math.max(1, K), wl = []; for (let k = 0; k <= 300; k++){ const A = k * 0.1; wl.push([A, Kp * Math.exp(-rho * A)]); }
  plot($('fam2'), {w: 560, h: 300, x: {min: 0, max: 30, label: 'physical area A = (aR)(aT)'}, y: {min: Math.max(1e-30, Kp * Math.exp(-rho * 30) / 10), max: Kp * 3, log: true, label: 'bound on |⟨W⟩|', fmt: lfmt, ticks: lticks(Math.max(1e-30, Kp * Math.exp(-rho * 30) / 10), Kp * 3)},
    hlines: [{y: 1, label: '', color: 'var(--muted)'}], series: [{pts: wl, line: true, color: C(3)}]});
  $('st-fam').innerHTML = stat(fmt(Lstar, 3), 'side from which area_le_min applies') + stat(cross === null ? 'beyond ' + Lmax : fmt(cross, 3), 'where the curves actually cross')
    + stat(fmt(rho, 3), 'string tension σ = ρ (physical units)') + stat(fmt(Kp, 3), 'K′ = (d + 1) max(1, K)');
}

// ------------------------------------------------------------------------------------------------- 6 · the split
function drawSplit(){
  const p1 = Math.pow(10, +$('p1').value), p2 = Math.pow(10, +$('p2').value), d0 = Math.pow(10, +$('d0').value);
  $('p1v').textContent = fmt(+$('p1').value, 3); $('p2v').textContent = fmt(+$('p2').value, 3); $('d0v').textContent = fmt(+$('d0').value, 3);
  const up = d0 + p1 / (1 - p1), loS = d0 - p2 / (16 * (1 - p2)), loC = p1 / 2, lo = Math.max(loS, loC);
  const W = 1100, H = 150, x0 = 60, x1 = 1080, lmin = -14, lmax = 1, X = v => x0 + (Math.log10(Math.max(v, Math.pow(10, lmin))) - lmin) / (lmax - lmin) * (x1 - x0);
  let g = `<line class="axis" x1="${x0}" x2="${x1}" y1="80" y2="80"/>`;
  for (let k = lmin; k <= lmax; k++) g += `<line class="gridl" x1="${X(Math.pow(10, k))}" x2="${X(Math.pow(10, k))}" y1="70" y2="90"/><text x="${X(Math.pow(10, k))}" y="108" text-anchor="middle">1e${k}</text>`;
  if (lo <= up) g += `<rect x="${X(Math.max(lo, 1e-14))}" y="68" width="${Math.max(2, X(up) - X(Math.max(lo, 1e-14)))}" height="24" rx="4" fill="var(--sealed-bg)" stroke="var(--sealed)"/>`;
  const tick = (v, lab, col, dy) => `<line x1="${X(v)}" x2="${X(v)}" y1="58" y2="102" stroke="${col}" stroke-width="2"/><text x="${X(v)}" y="${dy}" text-anchor="middle" fill="${col}">${lab}</text>`;
  g += tick(loC, 'Φ(n)/2', C(2), 50) + tick(d0, 'D₀', C(4), 32) + tick(up, 'D₀ + Φ/(1 − Φ)', C(1), 130);
  if (loS > 1e-14) g += tick(loS, 'D₀ − Φ(2n)/(16(1 − Φ(2n)))', C(5), 145);
  $('split').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H + 5}" role="img" aria-label="The interval for the start defect">${g}</svg>`;
  $('st-split').innerHTML = stat(fmt(lo), 'lowest D allowed') + stat(fmt(up), 'highest D allowed') + stat(loC >= loS ? 'the flux, Φ(n)/2' : 'the no-flux defect', 'which lower bound binds')
    + stat(fmt(p1 / (1 - p1)), 'flux part Φ/(1 − Φ)');
}

// --------------------------------------------------------------------------------------------- 7 · measured, 2D
function drawMeasured(){
  if (!D.own){ $('m1').innerHTML = '<p class="note">own_start_2d.json was not found.</p>'; return; }
  const fam = D.own.family, cont = D.own.continuum, Ls = Object.keys(cont).map(Number).sort((a, b) => a - b), ns = Object.keys(fam[Ls[0]]).map(Number).sort((a, b) => a - b);
  const series = ns.map((n, k) => ({pts: Ls.map(L => [L, fam[L][n], 'n = ' + n + ', L = ' + L + ': D = ' + fmt(fam[L][n])]).filter(p => p[1] > 0), line: true, r: 2.8, color: C(1 + (k % 5)), w: 1.2}));
  series.push({pts: Ls.map(L => [L, cont[L], 'continuum, L = ' + L + ': D = ' + fmt(cont[L])]), line: true, r: 3.6, color: 'var(--ink)', w: 2.2});
  plot($('m1'), {w: 560, h: 300, x: {min: 0.5, max: 8.5, label: 'physical side L'}, y: {min: 1e-13, max: 3, log: true, label: 'D', fmt: lfmt, ticks: lticks(1e-13, 3)}, series});
  const rate = Ls.map(L => [L, -Math.log(cont[L]) / (L * L), 'L = ' + L + ': −log D / L² = ' + fmt(-Math.log(cont[L]) / (L * L), 5)]);
  plot($('m2'), {w: 560, h: 300, x: {min: 0.5, max: 8.5, label: 'physical side L'}, y: {min: 0, max: 0.5, label: '−log D / L²'}, hlines: [{y: 0.75 * 1 / 2, label: 'C₂(½) g²/2 = 3/8', color: C(2)}], series: [{pts: rate, line: true, color: 'var(--ink)', r: 3.6}]});
  $('st-m').innerHTML = stat(Ls.length + ' × ' + (ns.length + 1), 'sides × (lattice sizes + continuum) read') + stat(fmt(rate[rate.length - 1][1], 5), '−log D / L² at L = ' + Ls[Ls.length - 1]) + stat(fmt(cont[Ls[0]], 3), 'D at L = ' + Ls[0] + ' (small cube: not small)');
  const lg = ns.map((n, k) => `<span style="color:${C(1 + (k % 5))}"><i class="ln"></i>n = ${n}</span>`).join('') + '<span style="color:var(--ink)"><i class="ln"></i>continuum</span>';
  $('m1').insertAdjacentHTML('beforeend', `<div class="legend">${lg}</div>`);
}

// ------------------------------------------------------------------------------------------ 8 · the no-flux half
function drawLetters(){
  const z = +$('z').value, B = z => z / ((1 - z) * (1 - z)); $('zv').textContent = fmt(z, 3);
  const one = [], four = []; for (let k = 1; k <= 300; k++){ const t = k * 0.003; one.push([t, 2 * B(t)]); four.push([t, 30 * B(t)]); }
  plot($('lt'), {w: 1100, h: 280, x: {min: 0, max: 0.9, label: 'letter z'}, y: {min: 1e-3, max: 1e4, log: true, label: 'defect bound', fmt: lfmt},
    series: [{pts: one, line: true, color: C(1)}, {pts: four, line: true, color: C(2)}], marks: [{x: z, y: 2 * B(z), label: '2B', color: C(1)}, {x: z, y: 30 * B(z), label: '30B', color: C(2)}]});
  $('st-lt').innerHTML = stat(fmt(B(z)), 'B = z/(1 − z)²') + stat(fmt(2 * B(z)), 'one-direction defect ≤ 2B') + stat(fmt(30 * B(z)), 'four-direction defect ≤ 30B');
}

drawMap(); slider('s', drawCube); ['N', 'sa'].forEach(id => $(id).addEventListener('input', drawSect)); drawSect();
$('step').addEventListener('click', stepChain); $('reset').addEventListener('click', resetChain);
['ph', 'd'].forEach(id => $(id).addEventListener('input', () => { drawTY(); drawFamily(); })); resetChain();
drawClosing();
['rho', 'K', 'c', 'Dl'].forEach(id => $(id).addEventListener('input', drawFamily)); drawFamily();
['p1', 'p2', 'd0'].forEach(id => $(id).addEventListener('input', drawSplit)); drawSplit();
drawMeasured(); slider('z', drawLetters);
'''

if __name__ == '__main__':
    main()
