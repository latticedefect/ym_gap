#!/usr/bin/env python3
"""scripts/gapview.py — write dag/viewer/gap.html: the gap, geometrically, as the record and the Lean state it.

Tom, 2026-11-17: "we sort of know geometrically what the gap is". PLAN.md's section "What the record says the gap
is, geometrically" has twelve rows Γ1–Γ12. This page shows that table as written and draws the rows whose
statements are in this folder's Lean: Γ1 (the walk angle on the tree; the angle form itself is in rh-lean and not in
this folder's reading), Γ2 (rotation, Wick rotation, fold: `YMGap/LadderGap.lean`), Γ3 (the (2,3,n) ladder,
McKean, Gauss–Bonnet: `LadderGap.lean`), Γ5 (the Krein pencil: `KreinPencil`, `WilsonPencil`, `KreinSquares`,
`SecondDifference`), Γ6–Γ10 in brief (Γ7 from `LetterFlip`, `LatticeLetter`; Γ8 with the numbers of
`scratch_small_torus/RESULTS.md`, read from the file when this script runs), and the gap as a Poincaré inequality
(`SpectralTriple`, `TripleRatio`; on disk, not in the Lean reading). Γ4 has its own page (kerr.html); Γ11 and Γ12
have holonomy.html; the trace route has trace.html; the statement itself statement.html. Those rows are shown as
written and linked, not redrawn.

Every picture is computed in the browser (float64) from the formula of a named Lean statement (or, where the page
says so, of a row of the record that has no Lean statement here): a picture of the definition, not a receipt and not
a status. Every status is read from Lean's output through scripts/viewlib.py. Prose of PLAN.md, of RESULTS.md and of
the module docstrings is shown as written. No library: HTML, CSS and JS inline.
Run from the ym_gap folder with /usr/bin/python3 (standard library only).

Helpers of this script that would belong in viewlib.py: `plan_row` and `row_html` (the same as kerrview.py's),
`not_here` (kerrview.py's, with a list of headings), `paragraph_of` (one bold-led paragraph of a markdown text, as
written), `numbers_of` (the float values of a RESULTS.md table, for a chart)."""
import os
import re

import viewlib as V


def plan_row(section, first_header, key):
    """One row of a table of PLAN.md, as written: the row whose first cell starts with `key`."""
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


def not_here(module, starts):
    """The passages of the docstring of YMGap/<module>.lean whose heading starts with one of `starts`, as written."""
    out = []
    for d in V.module_doc(module):
        if any(d['plain'].startswith(s) for s in starts):
            out.append(f'<details class="wr"><summary><code>YMGap/{module}.lean</code>: {d["h"]}</summary>{d["html"]}</details>')
    return ''.join(out) or f'<p class="note">No section "{starts[0]}" in the docstring of YMGap/{module}.lean.</p>'


def paragraph_of(text, lead):
    """The paragraph of a markdown text that starts with the bold `lead`, as written (to the next blank line)."""
    m = re.search(r'^' + re.escape(lead) + r'.*?(?=\n\s*\n|\Z)', text, re.S | re.M)
    return m.group(0) if m else ''


def raw_table(text, first_header):
    """The source lines of the first markdown table of `text` whose first header cell is `first_header`, as written."""
    lines, i = text.split('\n'), 0
    while i < len(lines):
        if lines[i].strip().startswith('|') and V.cells(lines[i])[:1] == [first_header]:
            j = i
            while j < len(lines) and lines[j].strip().startswith('|'):
                j += 1
            return '\n'.join(lines[i:j])
        i += 1
    return ''


def numbers_of(rows):
    """A table read with V.table_of into {first cell: [floats or None]}, header first."""
    out = {}
    for r in rows[1:]:
        vals = []
        for c in r[1:]:
            try:
                vals.append(float(c.replace('`', '').replace('·10', 'e').replace('⁻', '-').replace('−', '-')))
            except ValueError:
                vals.append(None)
        out[r[0]] = vals
    return out


def main():
    L = 'LadderGap.'
    G = V.section_of(('PLAN.md',), 'What the record says the gap is')
    grows = V.table_of(G['text'], '') if G else []
    ghead = grows[0] if grows else []
    gmap = {r[0]: r for r in grows[1:]}
    common = paragraph_of(G['text'], '**What these have in common.**') if G else ''
    link = {'Γ1': '#g1', 'Γ2': '#g2', 'Γ3': '#g3', 'Γ4': 'kerr.html', 'Γ5': '#g5', 'Γ6': '#g6', 'Γ7': '#g7',
            'Γ8': '#g8', 'Γ9': '#g9', 'Γ10': '#g10', 'Γ11': 'holonomy.html', 'Γ12': 'holonomy.html'}

    def on_disk(h):
        p = h.split('#')[0]
        return (not p) or os.path.exists(V.P('dag', 'viewer', p))

    def drawn_at(k):
        h = link.get(k, '')
        if not h:
            return ''
        lab = 'drawn below' if h.startswith('#') else h
        return f'<a href="{h}">{lab}</a>' + ('' if on_disk(h) else ' <span class="badge v-inc">page not yet on disk</span>')

    table0 = ('<div class="tbl"><table><thead><tr>' + ''.join(f'<th>{V.inline(h)}</th>' for h in ghead)
              + '<th>On this page</th></tr></thead><tbody>'
              + ''.join('<tr>' + ''.join(f'<td>{V.inline(c)}</td>' for c in r) + f'<td>{drawn_at(r[0])}</td></tr>'
                        for r in grows[1:]) + '</tbody></table></div>')

    def grow(k):
        return row_html(ghead, gmap.get(k))

    sth, st_row = plan_row('The attack', 'Between', 'the transfer step as a spectral triple')

    # the run of scratch_small_torus, read now
    try:
        with open(V.P('scratch_small_torus', 'RESULTS.md'), encoding='utf-8') as f:
            res = f.read()
    except OSError:
        res = ''
    r0rows = V.table_of(res, 'β')
    r0 = numbers_of(r0rows) if r0rows else {}
    r0_html = V.block(raw_table(res, 'β')) if r0rows else '<p class="note">The table was not found in RESULTS.md.</p>'
    res1 = paragraph_of(res, '**1. The true gap is stable in volume away from the transition.**')
    res3 = paragraph_of(res, '**3. In the vacuum\'s own law the letter is about right at small coupling, and too small above it.**')
    blob = {'r0': {'slices': r0rows[0][1:] if r0rows else [], 'rows': r0}}

    gold = ['greens_function', 'GoldenTree.transfer_eigenvalue', 'GoldenTree.reflection_positive', 'golden_fold',
            'exists_golden_transfer', 'golden_gap_eq_regulator', 'photon_transfer', 'time_clustering_tree',
            'golden_plaquette_gap', 'hecke_plaquette_gap']

    body = f'''
<section id="top">
<h2>The gap, geometrically</h2>
<p class="lede">The mass gap is the distance from the vacuum to the rest of the spectrum of the transfer step. The
record writes down what that distance is in several geometries: an angle on a tree, a rotation and its Wick
rotation, the curvature of a tiled plane, a pair of horizons, a pencil with one negative direction, a partial flip,
a Poincaré inequality. In each it gives the value and the shape of the gap, and in each it records the same missing
piece. This page shows the twelve rows of PLAN.md as written, and draws the rows whose statements are in this
folder's Lean.</p>
<div class="open-note"><b>What is and is not proved.</b> The geometric statements drawn here are theorems about the
tree, the plane, the triangle and a pencil; the cards list each with its status, read from Lean. None of them proves
the gap of the Wilson theory. The project's one <code>sorry</code> is {V.stmt('wordLossContraction')}; the terminal
{V.stmt('JointExistenceWithGap')} is proved from it.</div>
<h3>0 · The twelve rows (PLAN.md, as written)</h3>
<p class="lede">Γ4 is drawn on <a href="kerr.html">the Kerr page</a>; Γ11 and Γ12 on the holonomy page; the trace
route on its own page; the statement of the gap on the statement page.</p>
{table0}
<div class="card">{V.block(common) if common else '<p class="note">The paragraph was not found in PLAN.md.</p>'}</div>
</section>

<section id="g1">
<h2>1 · Γ1 · The gap is an angle away from π/4</h2>
<p class="lede">On the <span class="mono">(q+1)</span>-regular tree a walker at a vertex has one neighbour one step
closer to any fixed vertex and <span class="mono">q</span> neighbours one step farther (in this folder,
<code>neighbours_ne</code>). Write the probability of the backward step as <span class="mono">cos²θ = 1/(q+1)</span>.
Then the spectral radius of the walk, the band edge <span class="mono">2√q</span> over the Perron value
<span class="mono">q + 1</span>, is <span class="mono">sin 2θ</span>, and the gap is
<span class="mono">(√q − 1)² = 2(q + 1) sin²(θ − π/4)</span>: the squared sine of the distance of θ from
<span class="mono">π/4</span>, the angle of the unbiased walk. At <span class="mono">q = 2</span> θ is the magic angle
(<span class="mono">cos²θ = 1/3</span>); at <span class="mono">q = 3</span>, <span class="mono">θ = π/3</span>.</p>
<div class="controls"><div class="ctl"><label>branching <span class="mono">q</span> = <b id="qv1"></b> (degree <span class="mono">q + 1</span>)</label><input type="range" id="q1" min="1" max="9" step="1" value="3"></div>
<div class="ctl"><label>spectral parameter <span class="mono">s</span> = <b id="sv1"></b>: eigenvalue <span class="mono">q^s + q^(1−s)</span>, weight per step <span class="mono">q^(−s)</span></label><input type="range" id="s1" min="0.5" max="1" step="0.0005" value="0.876"></div>
<button class="btn" data-s1="0.5">s = ½: the band edge</button><button class="btn" data-s1="1">s = 1: the photon</button><button class="btn" data-s1="gold">golden point (q = 3)</button></div>
<div class="stats" id="st1"></div>
<div class="grid2">
<div class="chart"><h4>The walk angle</h4><div class="cap">θ on the quarter circle; the dashed ray is π/4. The gap is 2(q + 1) times the squared sine of the shaded angle.</div><div id="c1a"></div></div>
<div class="chart"><h4>The tree, to a few generations</h4><div class="cap">From the marked vertex: one step back (orange) and q steps forward (blue), each with probability 1/(q + 1).</div><div id="c1b"></div></div>
</div>
<div class="chart"><h4>The spectrum of the adjacency operator of the tree, against the Perron value</h4><div class="cap">Shaded: the band [−2√q, 2√q]. The Perron value q + 1 is the photon (the vacuum). The gap (√q − 1)² is the distance from the band edge to it. The dot is the eigenvalue q^s + q^(1−s) of the kernel of spectral parameter s, which lies between them for ½ &lt; s &lt; 1.</div><div id="c1c"></div></div>
<div class="open-note">The angle form of the gap, <span class="mono">(√q − 1)² = 2(q + 1) sin²(θ − π/4)</span>, is
{V.stmt('RH.WalkAngle.gap_eq_angle')} and {V.stmt('RH.WalkAngle.gap_three')} in rh-lean (the row's word is "sealed");
it is not in this folder's reading. What this folder's Lean has is the gap, the contraction factor, the Perron point
and the kernels of the tree, in the card below; the angle on this page is computed from
<span class="mono">cos²θ = 1/(q + 1)</span>.</div>
{V.lean_card(['gap_floor', 'heckeFactor_lt_one', L + 'contraction_eq_sech', L + 'gap_le_rotEnergy', 'neighbours_ne',
              'photon_greens_function', 'spectral_greens_function', 'golden_spectral_parameter',
              'WilsonPencil.det_metric_nonneg_iff'], "Lean: the tree's gap in this folder (HeckeStep, LadderGap, GoldenTree, PrimeTrees, WilsonPencil)")}
<h3>The tree's transfer step, and the one place the Wilson theory meets it</h3>
<p class="lede">Cut the tree at an edge. The kernel <span class="mono">C u^d</span> is the Green's function of
<span class="mono">(u⁻¹ + qu) − A</span>; reflected across the edge it has rank one, and moving one argument
<span class="mono">n</span> steps deeper multiplies it by <span class="mono">uⁿ</span>: the transfer step of the
tree is multiplication by <span class="mono">u</span>, its gap is <span class="mono">−log u</span> per step. At the
golden weight <span class="mono">u = φ⁻²</span> on the 4-regular tree the gap is <span class="mono">2 log φ</span>,
twice the regulator of <span class="mono">ℚ(√5)</span>. The Wilson plaquette action is dominated by the tree kernel
with weight <span class="mono">63(e^{{4|β|}} − 1)</span> per step: this is strong coupling, and only there.</p>
<div class="stats" id="st1b"></div>
{V.lean_card(gold, 'Lean: GoldenTree, GoldenArithmetic, PrimeTrees, PlaquetteTree, HeckeStep')}
<h3>The row (PLAN.md, Γ1, as written)</h3>
{grow('Γ1')}
</section>

<section id="g2">
<h2>2 · Γ2 · Rotation, Wick rotation, fold</h2>
<p class="lede">A corner of order <span class="mono">n</span> of the triangle ladder is a rotation by
<span class="mono">π/n</span>. On the tree a rotation by θ costs <span class="mono">q + 1 − 2√q cos θ</span>, at least
<span class="mono">(√q − 1)²</span>, and the corners tend to exactly that value as <span class="mono">n → ∞</span>: the
gap is the end of the rotation ladder. Turn the angle to <span class="mono">θ = iy</span> and the cosine becomes a
hyperbolic cosine; the energy <span class="mono">q + 1 − 2√q cosh y</span> is zero at <span class="mono">y = ½ log q</span>:
the vacuum is the Wick rotation of the end of the ladder by <span class="mono">½ log q</span>, and the contraction
off it is <span class="mono">2√q/(q + 1) = 1/cosh(½ log q)</span>. In the plane the same thing is
<span class="mono">s(1 − s)</span>: the fold <span class="mono">s ↦ 1 − s</span> keeps it, on the fold's fixed line
<span class="mono">s = ½ + ir</span> it is <span class="mono">¼ + r²</span>, Wick-rotated it is
<span class="mono">¼ − u²</span>, zero at <span class="mono">u = ½</span>.</p>
<div class="controls"><div class="ctl"><label><span class="mono">q</span> = <b id="qv2"></b></label><input type="range" id="q2" min="1.05" max="12" step="0.05" value="3"></div>
<div class="ctl"><label>a point <span class="mono">s</span> on the real axis = <b id="sv2"></b> (and its fold <span class="mono">1 − s</span>)</label><input type="range" id="s2" min="-0.4" max="1.4" step="0.005" value="0.15"></div></div>
<div class="stats" id="st2"></div>
<div class="grid2">
<div class="chart"><h4>On the tree: real angle (right) and imaginary angle (left)</h4><div class="cap">Right of zero, θ real: q + 1 − 2√q cos θ, with the corners θ = π/n as dots. Left of zero, θ = iy plotted at −y: q + 1 − 2√q cosh y. They meet at θ = 0 at the gap; the left branch vanishes at the vacuum, y = ½ log q.</div><div id="c2a"></div></div>
<div class="chart"><h4>In the plane: the fold's fixed line (right) and its Wick rotation (left)</h4><div class="cap">Right: s = ½ + ir, s(1 − s) = ¼ + r². Left, at −u: r = iu, s(1 − s) = ¼ − u², zero at u = ½. The same picture with q + 1 − 2√q cos replaced by the Casimir.</div><div id="c2b"></div></div>
</div>
<div class="grid2">
<div class="chart"><h4>The fold on the real axis</h4><div class="cap">s(1 − s) for real s is at most ¼, with equality only at the fixed point s = ½. The fold sends s to 1 − s at the same value.</div><div id="c2c"></div></div>
<div class="chart"><h4>The tree's gap scaled to the plane's</h4><div class="cap">(√(e^h) − 1)²/h² → ¼ as h → 0. At h = log q it is (√q − 1)²/(log q)², the dot.</div><div id="c2d"></div></div>
</div>
{V.lean_card([L + 'rotEnergy_zero', L + 'gap_le_rotEnergy', L + 'rotEnergy_tendsto', L + 'rotEnergy_wick', L + 'wickEnergy_photon',
              L + 'gap_eq_rot_sub_wick', L + 'contraction_eq_sech', L + 'casimir_fold', L + 'casimir_line', L + 'casimir_wick',
              L + 'casimir_vacuum', L + 'quarter_sub_casimir_real', L + 'sphere_wick', L + 'rpow_eigen', L + 'tree_gap_scaling',
              L + 'hardy_halfline'], 'Lean: YMGap/LadderGap.lean, parts 2–4')}
<h3>The row (PLAN.md, Γ2, as written)</h3>
{grow('Γ2')}
</section>

<section id="g3">
<h2>3 · Γ3 · Curvature: the (2,3,n) ladder</h2>
<p class="lede">The triangle with angles <span class="mono">π/2, π/3, π/n</span> tiles a sphere for
<span class="mono">n &lt; 6</span>, the plane at <span class="mono">n = 6</span> and the hyperbolic plane for
<span class="mono">n &gt; 6</span>. Gauss–Bonnet fixes the curvature against the area,
<span class="mono">K·A = π(1/n − 1/6)</span>. On the hyperbolic side the bottom of the spectrum of
<span class="mono">−Δ</span> is <span class="mono">|K|/4</span> (McKean): the gap is
<span class="mono">π(1/6 − 1/n)/(4A)</span>, zero at <span class="mono">n = 6</span> only, increasing along the ladder,
and largest at the cusp, <span class="mono">π/(24A)</span>. In the ladder variable <span class="mono">s = 4cos²(π/n)</span>
the corners stay below the edge 4: 2 at <span class="mono">n = 4</span>, 3 at <span class="mono">n = 6</span>, 4 at the
cusp.</p>
<div class="controls"><div class="ctl"><label><span class="mono">n</span> = <b id="nv3"></b></label><input type="range" id="n3" min="2" max="41" step="1" value="7"></div>
<button class="btn" data-n3="5">n = 5 (E8)</button><button class="btn" data-n3="6">n = 6: flat</button><button class="btn" data-n3="7">n = 7 (Klein)</button><button class="btn" data-n3="8">n = 8 (Bolza)</button><button class="btn" data-n3="41">n = ∞: the cusp</button></div>
<div class="stats" id="st3"></div>
<div class="grid2">
<div class="chart"><h4 id="h3a">The triangle</h4><div class="cap" id="cap3a"></div><div id="c3a"></div></div>
<div class="chart"><h4>The gap against n, at area A = 1</h4><div class="cap">Filled: ladderGap n 1 = π(1/6 − 1/n)/4 on the hyperbolic side (Lean). Open: the sphere's first harmonic 2K = 2π(1/n − 1/6), from the record's table (not in Lean). Dashed: the cusp value π/24.</div><div id="c3b"></div></div>
</div>
<div class="chart"><h4>The ladder variable s = 4cos²(π/n)</h4><div class="cap">Below the edge 4 at every rung, and tending to it. The photon of the tree at q sits beyond the edge, at (q + 1)²/q (dashed, for q = 2 and 3).</div><div id="c3c"></div></div>
<p class="pic-note">The hyperbolic triangle is the one of the Lean file (vertices <code>(0, 1)</code>, <code>(0, triRad θ · sin θ)</code>,
<code>(cos φ, sin φ)</code>, with <code>triPhi</code>, <code>triRad</code>, <code>triCen</code> computed in the browser).
The sphere side and the flat triangle are drawings of the usual triangles; the module says the sphere side is not in
Lean. At curvature <span class="mono">−1</span> the area is <span class="mono">π/6 − π/n</span> and the gap is
<span class="mono">¼</span> at every rung; the record's normalisation fixes the area instead, and then the curvature
and the gap move with <span class="mono">n</span>.</p>
{V.lean_card([L + 'excess_eq', L + 'excess_pos_iff', L + 'excess_eq_zero_iff', L + 'excess_neg_iff', L + 'ladderGap_eq',
              L + 'ladderGap_six', L + 'ladderGap_pos', L + 'ladderGap_lt', L + 'ladderGap_lt_cusp', L + 'ladderGap_tendsto',
              L + 'ladderS_le_four', L + 'ladderS_tendsto', L + 'four_lt_photonS', L + 'photonS_sub_four'],
             'Lean: YMGap/LadderGap.lean, part 1: the ladder')}
{V.lean_card([L + 'mckean_halfplane', L + 'ladder_massGap', L + 'halfPlane_curvature', L + 'gaussianCurvature_hyperbolic',
              L + 'halfPlane_pullback', L + 'gaussBonnet_triangle', L + 'tri_vertices', L + 'tri_angles', L + 'triArea_metric',
              L + 'triArea_ladder', L + 'ladder_gap_of_triangle', L + 'triArea_eq_setIntegral', L + 'tri_sides_geodesic'],
             'Lean: YMGap/LadderGap.lean, parts 5–11: the bound, the curvature, Gauss–Bonnet')}
<h3>The row, with its four meeting points (PLAN.md, Γ3, as written)</h3>
{grow('Γ3')}
</section>

<section id="g4">
<h2>Γ4 · Extremality and the horizons</h2>
<p class="lede">Drawn on <a href="kerr.html">the Kerr page</a>. The row, as written:</p>
{grow('Γ4')}
</section>

<section id="g5">
<h2>4 · Γ5 · The Krein pencil</h2>
<p class="lede">The pencil of the transfer step is <span class="mono">w²‖u‖² − ‖e^{{−ℓH}}u‖²</span>. On the vacuum it is
<span class="mono">w² − 1 &lt; 0</span>: one negative direction. The open statement (contraction by
<span class="mono">w</span> off the vacuum) holds exactly when there is no second one: no negative-definite plane,
"Krein index at most one". A second vacuum, or a state with energy below the gap, would be a second negative
direction. On one eigenvalue the same is the Hecke pencil <span class="mono">1 − λz + qz²</span>: its companion
transfer keeps a metric of determinant <span class="mono">(4q − λ²)/4</span>, positive exactly in the Ramanujan range
<span class="mono">λ² ≤ 4q</span> and indefinite at the vacuum's <span class="mono">λ = q + 1</span>, whose roots are
<span class="mono">1/q</span> and <span class="mono">1</span>. The gap form <span class="mono">κ − (1 + κ)T + T²</span> is
<span class="mono">κ</span> times that pencil at <span class="mono">q = 1/κ</span>: a gap is the absence of spectrum
between the two roots.</p>
<div class="controls"><div class="ctl"><label><span class="mono">q</span> = <b id="qv4"></b></label><input type="range" id="q4" min="1.1" max="9" step="0.05" value="3"></div>
<div class="ctl"><label><span class="mono">λ</span> = <b id="lv4"></b></label><input type="range" id="l4" min="0" max="10" step="0.005" value="4"></div>
<button class="btn" data-l4="edge">λ = 2√q: the edge</button><button class="btn" data-l4="vac">λ = q + 1: the vacuum</button></div>
<div class="stats" id="st4"></div>
<div class="grid2">
<div class="chart"><h4>The pencil 1 − λz + qz²</h4><div class="cap">Real roots when λ² ≥ 4q. At λ = q + 1 they are 1/q and 1 (dashed lines).</div><div id="c4a"></div></div>
<div class="chart"><h4>The metric M = [[1, −λ/2], [−λ/2, q]] in the plane of the companion</h4><div class="cap">Solid: x² − λxy + qy² = 1. Dashed: = −1. Shaded: the directions where the form is negative. Positive definite (an ellipse) exactly when λ² &lt; 4q.</div><div id="c4b"></div></div>
</div>
<h3>One negative direction, and what a negative plane would be</h3>
<p class="lede">Take the vacuum Ω and one excited state e with eigenvalue μ of the step (a model spectrum chosen with
the slider). On their span the pencil is <span class="mono">(w² − 1)a² + (w² − μ²)b²</span>. With
<span class="mono">w = 2√q/(q + 1)</span> (a Hecke step at <span class="mono">q</span>): for
<span class="mono">μ ≤ w</span> the negative directions are a cone round Ω, one negative direction; for
<span class="mono">μ &gt; w</span> the whole plane is negative, a negative-definite plane, and the inequality fails.</p>
<div class="controls"><div class="ctl"><label>the excited eigenvalue <span class="mono">μ</span> = <b id="mv4"></b></label><input type="range" id="m4" min="0" max="1" step="0.002" value="0.6"></div></div>
<div class="stats" id="st4b"></div>
<div class="grid2">
<div class="chart"><h4>The pencil on the plane of Ω and e</h4><div class="cap">Shaded: where the pencil is negative. Axes: the vacuum component a and the excited component b.</div><div id="c4c"></div></div>
<div class="chart"><h4>The metric of one eigenvalue against μ</h4><div class="cap">det M((q + 1)μ, q) ≥ 0 exactly when |μ| ≤ 2√q/(q + 1): a positive metric is contraction by the Hecke factor.</div><div id="c4d"></div></div>
</div>
<div class="open-note">These are forms of the open statement, every implication reversible; none proves it (the
module's words: "Nothing here proves the one-scale inequality"). {V.stmt('ConstructedKreinIndexOne')} is the open
statement in this form.</div>
{V.lean_card(['contractsAt_iff_pencil_nonneg', 'pencil_omega', 'contractsAt_iff_pencil_paid', 'contractsAt_iff_no_negPlane',
              'Swap.pencil_odd_nonneg', 'contractsAt_iff_area', 'jointExistenceWithGap_of_kreinIndexOne'],
             'Lean: YMGap/KreinPencil.lean')}
{V.lean_card(['WilsonPencil.transfer_metric', 'det_metric', 'det_metric_nonneg_iff', 'vacuum_metric', 'vacuum_metric_neg',
              'metric_nonneg_iff_contract', 'second_difference_eq', 'odd_le_even', 'GapAbove', 'gapAbove_iff_squares',
              'contractsAt_iff_gapAbove_and_uniqueHeat'], 'Lean: WilsonPencil, KreinSquares, SecondDifference')}
<h3>The row (PLAN.md, Γ5, as written)</h3>
{grow('Γ5')}
</section>

<section id="g6">
<h2>5 · Γ6–Γ10, in brief</h2>
<h3>Γ6 · The window</h3>
{grow('Γ6')}
<p class="lede">The Perron value minus the Ramanujan bound is the gap floor of the Hecke step; that identity is in
this folder's Lean. The reading of it as a window between two temperatures is the thesis's, with no statement here.</p>
{V.lean_card(['gap_floor', 'gap_is_extremality'], 'Lean: the number d(q) (HeckeStep, LetterFlip)')}
</section>

<section id="g7">
<h3>Γ7 · The slice is where the two halves touch; the letter is a partial flip</h3>
{grow('Γ7')}
<p class="lede">The letter of one link is the mean of the normalised trace in the one-link measure
<span class="mono">e^{{−β·price g}}</span>, <span class="mono">price g = 1 − Re tr g/d</span>. The flip fraction is
<span class="mono">t₀ = (1 − letter)/2</span>, so the letter is <span class="mono">1 − 2t₀</span>, and a plaquette
decays as <span class="mono">(1 − 2t₀)^{{4t}}</span> over <span class="mono">t</span> steps at zero spatial coupling. At
<span class="mono">β = 0</span> the flip is the half flip for <span class="mono">SU(d)</span>; the flip fraction does not
increase with <span class="mono">β</span>.</p>
<div class="controls"><div class="ctl"><label>coupling <span class="mono">β</span> = <b id="bv7"></b></label><input type="range" id="b7" min="0" max="3" step="0.005" value="0.7"></div></div>
<div class="stats" id="st7"></div>
<div class="grid2">
<div class="chart"><h4>The letter against the coupling</h4><div class="cap">Computed in the browser by quadrature of the definition, with the Haar measure on the class angle of each group: two points for ℤ₂, uniform for U(1), the Weyl density (2/π) sin²θ for SU(2). Log scale in β.</div><div id="c7a"></div>
<div class="legend"><span style="color:var(--c1)"><i class="ln"></i>ℤ₂</span><span style="color:var(--c2)"><i class="ln"></i>U(1)</span><span style="color:var(--c3)"><i class="ln"></i>SU(2)</span></div></div>
<div class="chart"><h4>The flip fraction t₀ = (1 − letter)/2</h4><div class="cap">½ at β = 0, the half flip; it goes to zero as β grows, and with it the plaquette's rate −4 log(1 − 2t₀) per step (the gap in lattice units).</div><div id="c7b"></div>
<div class="legend"><span style="color:var(--c1)"><i class="ln"></i>ℤ₂</span><span style="color:var(--c2)"><i class="ln"></i>U(1)</span><span style="color:var(--c3)"><i class="ln"></i>SU(2)</span></div></div>
</div>
<div class="chart"><h4>The partial flip of the rung-3 horizons, at the SU(2) letter of this β</h4><div class="cap">The flip r ↦ 2M − r about M = ¾ exchanges r₋ = ½ and r₊ = 1. A fraction t₀ of it scales every distance from M by 1 − 2t₀, the letter (letter_scales_flipAt). Grey: the horizons; coloured: their images.</div><div id="c7c"></div></div>
<p class="pic-note">That the letter is a ratio of Bessel functions (<span class="mono">I₂/I₁</span> for SU(2),
<span class="mono">I₁/I₀</span> for U(1)) is not proved in Lean; the curves are quadratures of the definition, and the
Weyl densities are the usual ones, not statements of the Lean. That the flip fraction tends to zero as
<span class="mono">β → ∞</span> is the thesis's sentence; the Lean has that it does not increase
(<code>flipFraction_anti</code>).</p>
{V.lean_card(['letter_eq_flip', 'flipFraction_mem', 'letter_scales_flipAt', 'flipFraction_anti', 'flipFraction_zero_su',
              'abs_letter_lt_one_iff', 'plaquette_decay_flip_fraction', 'flip_fraction_real_angle', 'letter_imaginary_angle',
              'letter_mem', 'abs_letter_sub_le', 'kinetic_entry', 'kin_plaquette', 'besselI_two_le_hecke'],
             'Lean: LetterFlip, LatticeLetter, PlaquetteLetter, WilsonBessel')}
</section>

<section id="g8">
<h3>Γ8 · The gap lives in the vacuum's frame</h3>
{grow('Γ8')}
<p class="lede">The letter passes through the potential as an absolute bound on the second eigenvalue; the first
eigenvalue carries the vacuum's free energy, which the letter does not see. What a gap needs is the ratio
<span class="mono">r₀ = λ₂/λ₁</span>. The run on exact <span class="mono">ℤ₂</span> tori, as written in its
RESULTS.md (read when this page was generated):</p>
<div class="card">{V.block(res1) if res1 else ''}{r0_html}</div>
<div class="chart"><h4>r₀ against the slice, read from RESULTS.md</h4><div class="cap">One line per coupling of the table. Stable in the volume away from β = 0.76, climbing with it at 0.76.</div><div id="c8"></div><div class="legend" id="lg8"></div></div>
<div class="card">{V.block(res3) if res3 else ''}</div>
{V.lean_card(['letter_through_potential', 'heat_eq_evenPart_mul_kin', 'KineticSlice.heat_form_le', 'KineticContraction',
              'FiniteVolumeGap.finite_volume_gap'], 'Lean: the letter through the potential (LetterFlip, KineticSlice, FiniteVolumeGap)')}
</section>

<section id="g9">
<h3>Γ9 · The continuum limit is critical hopping</h3>
{grow('Γ9')}
<p class="lede">In the record (mechanisms note §3.11(d)): <span class="mono">K = I − uB = (1 − 3u)I + uH</span> with
<span class="mono">H = 3I − B</span>; the critical hopping is <span class="mono">κ_c = 1/3</span>, and the Wilson bare
mass is <span class="mono">a·m_W = ½(κ⁻¹ − κ_c⁻¹)</span>, zero exactly at the photon. The mass is the distance from
the critical hopping, and a continuum limit is the approach to it.</p>
<div class="chart"><h4>The bare mass against the hopping</h4><div class="cap">a·m_W = ½(1/κ − 3). A picture of the record's formula; no statement of this folder's Lean names it.</div><div id="c9"></div></div>
</section>

<section id="g10">
<h3>Γ10 · Curvature summed along the flow</h3>
{grow('Γ10')}
<p class="lede">No statement of this folder's Lean; nothing is drawn.</p>
</section>

<section id="g11">
<h3>Γ11, Γ12 · The prime as a blocking scale; the holonomy</h3>
<p class="lede">Drawn on the holonomy page{'' if on_disk('holonomy.html') else ' (not yet on disk)'}: <a href="holonomy.html">holonomy.html</a>.</p>
{grow('Γ11')}{grow('Γ12')}
</section>

<section id="poincare">
<h2>6 · The gap as a Poincaré inequality</h2>
<p class="lede">With a positive vacuum Ω, <span class="mono">kΩ = λΩ</span>, the jump energy
<span class="mono">½ Σ Ω(x) k(x,y) Ω(y) (f(y) − f(x))²</span> is <span class="mono">λ Σ Ω²f² − (form of the step at fΩ)</span>:
in the vacuum's frame the square of the differential is <span class="mono">λ</span> minus the step. The gap of the
step with ratio <span class="mono">κ</span> off Ω is then exactly the Poincaré inequality
<span class="mono">(1 − κ) λ Σ Ω² f² ≤ energy f</span> for every <span class="mono">f</span> of mean zero in the measure
<span class="mono">Ω²</span>. A restatement of the gap, not a weaker statement.</p>
<div class="controls"><div class="ctl"><label>sites on a ring, <span class="mono">N</span> = <b id="nv6"></b></label><input type="range" id="n6" min="4" max="40" step="1" value="12"></div>
<div class="ctl"><label>hopping <span class="mono">t</span> = <b id="tv6"></b></label><input type="range" id="t6" min="0.05" max="0.5" step="0.005" value="0.3"></div>
<div class="ctl"><label>potential amplitude = <b id="av6"></b></label><input type="range" id="a6" min="0" max="4" step="0.01" value="1.2"></div></div>
<div class="stats" id="st6"></div>
<div class="grid2">
<div class="chart"><h4>The vacuum of a model kernel k = D K D</h4><div class="cap">A model chosen with the sliders, not the Wilson theory: K = (1 − t)I + t·(mean of the two neighbours) on a ring, D = e^(−V/2) with a fixed pattern V. Bars: the potential; dots: Ω, the positive top eigenvector.</div><div id="c6a"></div></div>
<div class="chart"><h4>Energy over λΣΩ²f², for functions of mean zero</h4><div class="cap">Forty test functions of mean zero in Ω² (dots) and the second eigenvector over Ω (ringed). All lie on or above 1 − κ, κ = λ₂/λ₁: the Poincaré inequality is the gap.</div><div id="c6b"></div></div>
</div>
<h3>The row (PLAN.md, "The connections that are theorems", as written)</h3>
{row_html(sth, st_row)}
{V.lean_card(['SpectralTriple.d_mul', 'SpectralTriple.energy_eq', 'SpectralTriple.gap_iff_poincare', 'SpectralTriple.poincare_variance',
              'SpectralTriple.sliceEnergy_eq', 'SpectralTriple.slice_gap_iff_poincare'], 'Lean: YMGap/SpectralTriple.lean')}
{V.lean_card(['TripleRatio.slice_poincare', 'TripleRatio.eigenvalue_le_of_poincare', 'TripleRatio.sliceRatio_of_defect_decay',
              'TripleRatio.sliceRatio_finite_volume', 'TripleRatio.sliceRatio_of_quadPoincare', 'TripleRatio.FamilyQuadPoincare',
              'TripleRatio.jointExistenceWithGap_of_quadPoincare', 'FiniteVolumeGap.exists_positive_eigenfunction'],
             'Lean: YMGap/TripleRatio.lean, FiniteVolumeGap')}
<p class="pic-note">SpectralTriple and TripleRatio are on disk and were not compiled when the Lean reading was made;
their names show "not in the Lean reading", which is the state of the reading, not a verdict on the files.</p>
</section>

<section id="not">
<h2>7 · What is not here</h2>
<div class="open-note">The sentence the record repeats: each geometry gives the value and the shape of the gap, and
each records the same missing piece, the reason the Wilson theory on flat, amenable <span class="mono">ℤ⁴</span> is
gapped at all (Γ1: by Kesten every amenable graph has spectral radius one, the angle π/4; Γ3: flat space-time is
<span class="mono">n = 6</span>, no gap). The record names three places where that reason could be carried: a map
from the Yang–Mills states off the vacuum to a space with a gapped operator that dominates the transfer step (Γ3,
point 4; in Lean, <code>contractsAt_of_intertwiner</code>, which as an existence statement has no content); the
half-step of the blocking (Γ11); a letter in the vacuum's own law (Γ8).</div>
<p class="lede">The modules say what they do not prove. Their words, as written.</p>
{not_here('LadderGap', ['In the text, not in Lean'])}
{not_here('GoldenTree', ['What is not here'])}
{not_here('PlaquetteTree', ['What this is and is not'])}
{not_here('HeckeStep', ['What is not here'])}
{not_here('WilsonBessel', ['What this is and is not'])}
{not_here('KreinPencil', ['What is not here'])}
{not_here('SecondDifference', ['What is not here'])}
{not_here('LetterFlip', ['What is not here'])}
{not_here('LatticeLetter', ['What is not here'])}
{not_here('PlaquetteLetter', ['What is not here'])}
{not_here('HagedornGibbsBias', ['Tier discipline'])}
{not_here('SpectralTriple', ['The reading, and what is and is not established'])}
{not_here('TripleRatio', ['What is and is not joined'])}
</section>
'''

    script = r'''
const C = k => 'var(--c' + k + ')';
const stat = (b, s) => `<div class="stat"><b>${b}</b><span>${s}</span></div>`;
const PI = Math.PI, sq = Math.sqrt;
function eqFrame(W, x0, x1, y0, y1, pad = 12){ const s = (W - 2 * pad) / (x1 - x0), Hh = s * (y1 - y0) + 2 * pad;
  return {W, H: Hh, s, X: v => pad + (v - x0) * s, Y: v => Hh - pad - (v - y0) * s}; }
const svg = (F, s, aria) => `<svg class="pic" viewBox="0 0 ${F.W} ${(+F.H).toFixed(0)}" role="img" aria-label="${aria}">${s}</svg>`;
const seg = (F, a, b, c, w, dash) => `<line x1="${F.X(a[0]).toFixed(1)}" y1="${F.Y(a[1]).toFixed(1)}" x2="${F.X(b[0]).toFixed(1)}" y2="${F.Y(b[1]).toFixed(1)}" stroke="${c}" stroke-width="${w || 1.4}"${dash ? ' stroke-dasharray="5 4"' : ''}/>`;
const dot = (F, p, c, r) => `<circle cx="${F.X(p[0]).toFixed(1)}" cy="${F.Y(p[1]).toFixed(1)}" r="${r || 4}" fill="${c}" stroke="var(--panel)" stroke-width="1.2"/>`;
const txt = (F, p, t, dx, dy, anc) => `<text x="${(F.X(p[0]) + (dx || 0)).toFixed(1)}" y="${(F.Y(p[1]) + (dy || 0)).toFixed(1)}" text-anchor="${anc || 'start'}">${t}</text>`;
const GOLD_S = 2 * Math.log((1 + sq(5)) / 2) / Math.log(3);

// ------------------------------------------------------------------ 1 · Γ1
function drawG1(){
  const q = +$('q1').value, s = +$('s1').value;
  $('qv1').textContent = q; $('sv1').textContent = fmt(s, 4);
  const th = Math.acos(1 / sq(q + 1)), sin2 = Math.sin(2 * th), gap = (sq(q) - 1) ** 2, viaAngle = 2 * (q + 1) * Math.sin(th - PI / 4) ** 2;
  const ev = Math.pow(q, s) + Math.pow(q, 1 - s);
  $('st1').innerHTML = stat(fmt(th * 180 / PI, 5) + '°', 'θ, with cos²θ = 1/(q + 1)') + stat(fmt(1 / (q + 1)), 'backward step cos²θ')
    + stat(fmt(sin2, 5), 'sin 2θ') + stat(fmt(2 * sq(q) / (q + 1), 5), '2√q/(q + 1), the Hecke factor') + stat(fmt(1 / Math.cosh(Math.log(q) / 2), 5), '1/cosh(½ log q)')
    + stat(fmt(gap, 5), 'gap (√q − 1)²') + stat(fmt(viaAngle, 5), '2(q + 1) sin²(θ − π/4)') + stat(fmt(q > 1 ? Math.abs(th - PI / 4) * 180 / PI : 0, 4) + '°', '|θ − π/4|');
  // the angle
  const F = eqFrame(420, -0.08, 1.12, -0.08, 1.12);
  let a = seg(F, [0, 0], [1.08, 0], 'var(--line)') + seg(F, [0, 0], [0, 1.08], 'var(--line)');
  let arc = ''; for (let k = 0; k <= 60; k++){ const t = k / 60 * PI / 2; arc += (k ? 'L' : 'M') + F.X(Math.cos(t)).toFixed(1) + ',' + F.Y(Math.sin(t)).toFixed(1); }
  a += `<path d="${arc}" fill="none" stroke="var(--muted)" stroke-width="1.2"/>`;
  const t0 = Math.min(th, PI / 4), t1 = Math.max(th, PI / 4); let wedge = `M${F.X(0)},${F.Y(0)}`;
  for (let k = 0; k <= 30; k++){ const t = t0 + (t1 - t0) * k / 30; wedge += 'L' + F.X(0.55 * Math.cos(t)).toFixed(1) + ',' + F.Y(0.55 * Math.sin(t)).toFixed(1); }
  a += `<path d="${wedge}Z" fill="var(--band)" stroke="${C(2)}" stroke-width="1"/>`;
  a += seg(F, [0, 0], [Math.cos(PI / 4), Math.sin(PI / 4)], 'var(--muted)', 1.3, true) + txt(F, [0.74, 0.74], 'π/4', 4, -2);
  const P = [Math.cos(th), Math.sin(th)];
  a += seg(F, [0, 0], P, C(1), 2.4) + seg(F, P, [P[0], 0], C(1), 1, true) + dot(F, P, C(1)) + txt(F, P, 'θ', 6, -6);
  a += txt(F, [P[0], 0], 'cos θ', 0, 14, 'middle') + txt(F, [1.1, 0.02], 'forward', 0, -4, 'end') + txt(F, [0.02, 1.1], 'back', 4, 4);
  $('c1a').innerHTML = svg(F, a, 'The walk angle');
  // the tree
  const deg = q + 1; let D = 1; while (D < 4 && deg * Math.pow(q, D) <= 260) D++;
  const T = eqFrame(420, -1.1, 1.1, -1.1, 1.1); let tr = '', leaves = [], nodes = [{d: 0, a0: 0, a1: 2 * PI, x: 0, y: 0, path: true}];
  const R = d => d / D;
  const kids = (n) => { const m = n.d === 0 ? deg : q, out = []; for (let i = 0; i < m; i++){ const b0 = n.a0 + (n.a1 - n.a0) * i / m, b1 = n.a0 + (n.a1 - n.a0) * (i + 1) / m, am = (b0 + b1) / 2;
      out.push({d: n.d + 1, a0: b0, a1: b1, x: R(n.d + 1) * Math.cos(am), y: R(n.d + 1) * Math.sin(am), path: n.path && i === 0}); } return out; };
  let frontier = [nodes[0]], marked = null;
  for (let d = 0; d < D; d++){ const nf = []; frontier.forEach(n => kids(n).forEach(k => { const on = d === 0 && k.path; tr += seg(T, [n.x, n.y], [k.x, k.y], 'var(--line)', 1); nf.push(k); if (k.path && d === Math.min(1, D - 1)) marked = {node: k, parent: n}; })); frontier = nf; }
  if (marked){ const m = marked.node; tr += seg(T, [m.x, m.y], [marked.parent.x, marked.parent.y], C(2), 3);
    if (m.d < D) kids(m).forEach(k => { tr += seg(T, [m.x, m.y], [k.x, k.y], C(1), 2.4); });
    tr += dot(T, [m.x, m.y], 'var(--ink)', 5); }
  tr += dot(T, [0, 0], 'var(--muted)', 3);
  tr += `<text x="8" y="16">degree ${deg}, ${D} generations from a vertex, ${frontier.length} at the last</text>`;
  $('c1b').innerHTML = svg(T, tr, 'The regular tree');
  // the spectrum
  const xm = q + 1.6, edge = 2 * sq(q), S = frame(1100, 150, -xm, xm, -1, 1, 26);
  let sp = seg(S, [-xm, 0], [xm, 0], 'var(--line)');
  sp += `<rect x="${S.X(-edge)}" y="${S.Y(0.45)}" width="${S.X(edge) - S.X(-edge)}" height="${S.Y(-0.45) - S.Y(0.45)}" fill="var(--band)" stroke="${C(1)}"/>`;
  sp += txt(S, [0, 0.55], 'the band [−2√q, 2√q]', 0, 0, 'middle');
  sp += dot(S, [q + 1, 0], C(2), 6) + txt(S, [q + 1, -0.62], 'q + 1, the photon', 0, 0, 'middle');
  sp += seg(S, [edge, -0.75], [q + 1, -0.75], C(5), 2.4) + txt(S, [(edge + q + 1) / 2, -0.95], 'gap (√q − 1)² = ' + fmt(gap, 4), 0, 0, 'middle');
  sp += dot(S, [ev, 0], C(3), 5) + txt(S, [ev, 0.62], 'q^s + q^(1−s) = ' + fmt(ev, 4), 0, 0, ev > q ? 'end' : 'middle');
  ticks(-xm, xm, 10).forEach(v => { sp += `<text x="${S.X(v)}" y="${S.Y(-0.3) + 4}" text-anchor="middle">${fmt(v)}</text>`; });
  $('c1c').innerHTML = `<svg class="pic" viewBox="0 0 1100 150" role="img" aria-label="Spectrum of the tree">${sp}</svg>`;
  const u = Math.pow(q, -s), hc = Math.log(1 + 2 * sq(q) / (q + 1) / 63) / 4;
  $('st1b').innerHTML = stat(fmt(u, 5), 'weight per step u = q^(−s)') + stat(fmt(s * Math.log(q), 5), 'gap −log u = s log q') + stat(fmt(u / (1 - u * u), 5), 'amplitude u/(1 − u²)')
    + stat(fmt(hc, 4), 'heckeCoupling q: 63(e^(4β) − 1) = 2√q/(q + 1)') + stat(fmt(Math.log(1 + (3 - sq(5)) / 2 / 63) / 4, 4), 'goldenCoupling: weight φ⁻²');
}

// ------------------------------------------------------------------ 2 · Γ2
function drawG2(){
  const q = +$('q2').value, s = +$('s2').value, yv = Math.log(q) / 2, gap = (sq(q) - 1) ** 2;
  $('qv2').textContent = fmt(q, 3); $('sv2').textContent = fmt(s, 3);
  $('st2').innerHTML = stat(fmt(gap, 5), 'gap (√q − 1)² = rotEnergy q 0') + stat(fmt(yv, 5), 'vacuum y = ½ log q') + stat(fmt(q + 1 - 2 * sq(q) * Math.cosh(yv), 3), 'wickEnergy q (½ log q)')
    + stat(fmt(1 / Math.cosh(yv), 5), 'contraction 1/cosh(½ log q)') + stat(fmt(2 * sq(q) / (q + 1), 5), '2√q/(q + 1)') + stat(fmt((q + 1) ** 2 / q, 4), 'photon in s: (q + 1)²/q > 4')
    + stat(fmt(s * (1 - s), 4) + ' = ' + fmt((1 - s) * s, 4), 's(1 − s) at s and 1 − s');
  const ymax = Math.max(0.6, 1.5 * yv), R = [], I = [];
  for (let k = 0; k <= 200; k++){ const t = PI * k / 200; R.push([t, q + 1 - 2 * sq(q) * Math.cos(t)]); const y = ymax * k / 200; I.push([-y, q + 1 - 2 * sq(q) * Math.cosh(y)]); }
  const corners = []; for (let n = 2; n <= 30; n++) corners.push([PI / n, q + 1 - 2 * sq(q) * Math.cos(PI / n), 'corner n = ' + n]);
  const ylo = Math.min(-0.25 * (q + 1), q + 1 - 2 * sq(q) * Math.cosh(ymax)), yhi = (sq(q) + 1) ** 2 * 1.05;
  plot($('c2a'), {x: {min: -ymax, max: PI, label: '← imaginary angle y (θ = iy)     |     real angle θ →'}, y: {min: ylo, max: yhi, label: 'energy'},
    hlines: [{y: 0, label: '', color: 'var(--muted)'}, {y: gap, label: '(√q − 1)²', color: C(5)}], vlines: [{x: 0, label: '', color: 'var(--line)'}],
    series: [{pts: R, line: true, color: C(1)}, {pts: I, line: true, color: C(2)}, {pts: corners, color: C(1), r: 2.6}],
    marks: [{x: -yv, y: 0, label: 'vacuum, y = ½ log q', color: C(2)}, {x: 0, y: gap, label: 'the gap', color: C(5)}]});
  const A = [], B = []; for (let k = 0; k <= 200; k++){ const r = 1.2 * k / 200; A.push([r, 0.25 + r * r]); B.push([-r, 0.25 - r * r]); }
  plot($('c2b'), {x: {min: -1.2, max: 1.2, label: '← Wick-rotated u (r = iu)     |     r on the line s = ½ + ir →'}, y: {min: -0.6, max: 1.0, label: 's(1 − s)'},
    hlines: [{y: 0, label: '', color: 'var(--muted)'}, {y: 0.25, label: '¼', color: C(5)}], vlines: [{x: 0, label: '', color: 'var(--line)'}],
    series: [{pts: A, line: true, color: C(1)}, {pts: B, line: true, color: C(2)}], marks: [{x: -0.5, y: 0, label: 'vacuum, u = ½', color: C(2)}, {x: 0, y: 0.25, label: 'the fixed point', color: C(5)}]});
  const Rr = []; for (let k = 0; k <= 200; k++){ const t = -0.5 + 2 * k / 200; Rr.push([t, t * (1 - t)]); }
  plot($('c2c'), {x: {min: -0.5, max: 1.5, label: 's, real'}, y: {min: -0.8, max: 0.35, label: 's(1 − s)'}, hlines: [{y: 0.25, label: '¼', color: C(5)}],
    vlines: [{x: 0.5, label: 'fold line s = ½', color: 'var(--muted)'}], series: [{pts: Rr, line: true, color: C(1)}],
    marks: [{x: s, y: s * (1 - s), label: 's', color: C(1)}, {x: 1 - s, y: s * (1 - s), label: '1 − s', color: C(2)}]});
  const H = []; for (let k = -150; k <= 150; k++){ if (!k) continue; const h = 3 * k / 150; H.push([h, (sq(Math.exp(h)) - 1) ** 2 / (h * h)]); }
  const lq = Math.log(q);
  plot($('c2d'), {x: {min: -3, max: 3, label: 'h'}, y: {min: 0, max: 1.2, label: '(√(e^h) − 1)² / h²'}, hlines: [{y: 0.25, label: '¼, the plane', color: C(5)}],
    series: [{pts: H, line: true, color: C(1)}], marks: lq <= 3 ? [{x: lq, y: gap / (lq * lq), label: 'h = log q', color: C(2)}] : []});
}

// ------------------------------------------------------------------ 3 · Γ3
const triOf = th => { const phi = Math.asin(sq(3) / (2 * Math.cos(th))), psi = phi - PI / 3, r = Math.sin(phi) / Math.sin(psi), c = -(r * Math.cos(th)); return {phi, psi, r, c}; };
function drawG3(){
  const nv = +$('n3').value, inf = nv > 40, n = inf ? Infinity : nv;
  $('nv3').textContent = inf ? '∞' : n;
  const excess = inf ? -PI / 6 : PI * (1 / n - 1 / 6), gap1 = -excess / 4, sLad = inf ? 4 : 4 * Math.cos(PI / n) ** 2;
  const side = excess > 1e-12 ? 'sphere' : excess < -1e-12 ? 'hyperbolic plane' : 'plane';
  $('st3').innerHTML = stat(fmt(PI / 2 + PI / 3 + (inf ? 0 : PI / n) - PI, 4), 'angle excess π(1/n − 1/6)') + stat(side, 'the surface tiled')
    + stat(fmt(Math.abs(excess), 4), 'area at curvature ±1') + stat(fmt(excess, 4), 'curvature K at area 1')
    + stat(excess < 0 ? fmt(gap1, 4) : excess === 0 || Math.abs(excess) < 1e-12 ? '0' : '—', 'gap |K|/4 at area 1 (hyperbolic side)') + stat(fmt(sLad, 4), 's = 4cos²(π/n)') + stat(inf ? '—' : String(6 - n), 'Cartan determinant 6 − n');
  const W = 560; let s = '', F;
  if (excess < -1e-12){
    $('h3a').textContent = 'The triangle in the upper half-plane (curvature −1)';
    $('cap3a').textContent = 'The Lean triangle: the line x = 0, the unit circle, and the circle of centre (triCen θ, 0) and radius triRad θ, θ = π/n. All three sides are geodesics. At n = ∞ the third side is the line x = ½ and the vertex (0, r sin θ) has gone to the cusp.';
    F = eqFrame(W, -1.25, 1.25, 0, 2.6);
    s += seg(F, [-1.25, 0], [1.25, 0], 'var(--line)') + seg(F, [0, 0], [0, 2.6], 'var(--muted)', 1, true);
    let uc = ''; for (let k = 0; k <= 120; k++){ const t = PI * k / 120; uc += (k ? 'L' : 'M') + F.X(Math.cos(t)).toFixed(1) + ',' + F.Y(Math.sin(t)).toFixed(1); }
    s += `<path d="${uc}" fill="none" stroke="var(--muted)" stroke-width="1" stroke-dasharray="5 4"/>`;
    let reg, V2, V3 = [0, 1], V1;
    if (inf){ V1 = [0.5, sq(3) / 2]; reg = [];
      for (let k = 0; k <= 40; k++){ const t = PI / 2 - (PI / 2 - PI / 3) * k / 40; reg.push([Math.cos(t), Math.sin(t)]); }
      reg.push([0.5, 2.6], [0, 2.6]); s += seg(F, [0.5, 0], [0.5, 2.6], 'var(--muted)', 1, true); V2 = null;
    } else {
      const th = PI / n, T = triOf(th); V1 = [Math.cos(T.phi), Math.sin(T.phi)]; V2 = [0, T.r * Math.sin(th)];
      let tc = ''; for (let k = 0; k <= 160; k++){ const t = PI * k / 160, x = T.c + T.r * Math.cos(t), y = T.r * Math.sin(t); tc += (k ? 'L' : 'M') + F.X(Math.max(-3, Math.min(3, x))).toFixed(1) + ',' + F.Y(Math.min(8, y)).toFixed(1); }
      s += `<clipPath id="cl3"><rect x="0" y="0" width="${F.W}" height="${F.H}"/></clipPath><path d="${tc}" clip-path="url(#cl3)" fill="none" stroke="var(--muted)" stroke-width="1" stroke-dasharray="5 4"/>`;
      reg = []; for (let k = 0; k <= 40; k++){ const t = PI / 2 - (PI / 2 - T.phi) * k / 40; reg.push([Math.cos(t), Math.sin(t)]); }
      for (let k = 0; k <= 60; k++){ const t = T.psi + (th - T.psi) * k / 60; reg.push([T.c + T.r * Math.cos(t), Math.min(2.6, T.r * Math.sin(t))]); }
    }
    s += `<path d="${pathOf(reg.map(p => [p[0], Math.min(2.6, p[1])]), F)}Z" fill="var(--band)" stroke="${C(1)}" stroke-width="2"/>`;
    s += dot(F, V3, C(2)) + txt(F, V3, 'π/2', -8, 14, 'end') + dot(F, V1, C(3)) + txt(F, V1, 'π/3', 8, 0);
    if (V2 && V2[1] <= 2.6) s += dot(F, V2, C(4)) + txt(F, V2, 'π/n', -8, 4, 'end'); else s += txt(F, [0, 2.55], (inf ? 'the cusp (n = ∞)' : 'π/n vertex at height ' + fmt(V2[1], 3) + ' ↑'), 6, 4);
    s += txt(F, [1.2, 0.02], 'x', 0, -4, 'end');
  } else if (Math.abs(excess) < 1e-12){
    $('h3a').textContent = 'The flat triangle (n = 6)';
    $('cap3a').textContent = 'The plane: angles π/2, π/3, π/6, sum π. Zero curvature, no gap.';
    F = eqFrame(W, -0.15, 1.9, -0.15, 1.15);
    const P = [[0, 0], [1.7, 0], [0, 1.7 * Math.tan(PI / 6)]];   // right angle at the origin, π/6 at (1.7, 0), π/3 at the top
    s += `<path d="${pathOf(P, F)}Z" fill="var(--band)" stroke="${C(1)}" stroke-width="2"/>` + dot(F, P[0], C(2)) + txt(F, P[0], 'π/2', -6, 14, 'end') + dot(F, P[2], C(3)) + txt(F, P[2], 'π/3', 8, 0) + dot(F, P[1], C(4)) + txt(F, P[1], 'π/6', 0, 16, 'middle');
  } else {
    $('h3a').textContent = 'The triangle on the sphere (n < 6)';
    $('cap3a').textContent = 'A drawing of the spherical triangle with angles π/2, π/3, π/n on the unit sphere (orthographic view; the side lengths from the spherical law of cosines). Not a statement of the Lean file.';
    F = eqFrame(W, -1.15, 1.15, -1.15, 1.15);
    const cb = Math.cos(PI / 3) / Math.sin(PI / n), cc = Math.cos(PI / n) / Math.sin(PI / 3), b = Math.acos(Math.max(-1, Math.min(1, cb))), c = Math.acos(Math.max(-1, Math.min(1, cc)));
    const A3 = [0, 0, 1], C3 = [Math.sin(b), 0, Math.cos(b)], B3 = [0, Math.sin(c), Math.cos(c)];
    const norm = v => { const l = Math.hypot(...v); return v.map(x => x / l); };
    const vw = norm([A3[0] + B3[0] + C3[0], A3[1] + B3[1] + C3[1], A3[2] + B3[2] + C3[2]]);
    const e1 = norm([vw[2], 0, -vw[0]]), e2 = [vw[1] * e1[2] - vw[2] * e1[1], vw[2] * e1[0] - vw[0] * e1[2], vw[0] * e1[1] - vw[1] * e1[0]];
    const pr = v => [v[0] * e1[0] + v[1] * e1[1] + v[2] * e1[2], v[0] * e2[0] + v[1] * e2[1] + v[2] * e2[2]];
    const slerp = (u, v, k) => { const d = Math.acos(Math.max(-1, Math.min(1, u[0] * v[0] + u[1] * v[1] + u[2] * v[2]))); if (d < 1e-9) return u; const a = Math.sin((1 - k) * d) / Math.sin(d), bb = Math.sin(k * d) / Math.sin(d); return [0, 1, 2].map(i => a * u[i] + bb * v[i]); };
    s += `<circle cx="${F.X(0)}" cy="${F.Y(0)}" r="${F.s}" fill="none" stroke="var(--line)"/>`;
    const pts = []; [[A3, B3], [B3, C3], [C3, A3]].forEach(([u, v]) => { for (let k = 0; k <= 40; k++) pts.push(pr(slerp(u, v, k / 40))); });
    s += `<path d="${pathOf(pts, F)}Z" fill="var(--band)" stroke="${C(1)}" stroke-width="2"/>`;
    s += dot(F, pr(A3), C(2)) + txt(F, pr(A3), 'π/2', 8, 0) + dot(F, pr(B3), C(3)) + txt(F, pr(B3), 'π/3', 8, 0) + dot(F, pr(C3), C(4)) + txt(F, pr(C3), 'π/' + n, 8, 0);
  }
  $('c3a').innerHTML = svg(F, s, 'The (2,3,n) triangle');
  const hyp = [], sph = []; for (let k = 7; k <= 40; k++) hyp.push([k, PI * (1 / 6 - 1 / k) / 4, 'n = ' + k + ': ' + fmt(PI * (1 / 6 - 1 / k) / 4, 4)]);
  for (let k = 2; k <= 5; k++) sph.push([k, 2 * PI * (1 / k - 1 / 6), 'n = ' + k + ': 2K = ' + fmt(2 * PI * (1 / k - 1 / 6), 4)]);
  plot($('c3b'), {x: {min: 1.5, max: 41, label: 'n'}, y: {min: 0.005, max: 2.5, log: true, label: 'gap above the bottom (area 1)'}, hlines: [{y: PI / 24, label: 'π/24, the cusp', color: C(5)}],
    vlines: [{x: 6, label: 'n = 6: no gap', color: 'var(--open)'}].concat(inf ? [] : [{x: n, label: '', color: 'var(--muted)'}]),
    series: [{pts: hyp, color: C(1)}, {pts: sph, color: C(2), open: true}]});
  const lad = []; for (let k = 2; k <= 40; k++) lad.push([k, 4 * Math.cos(PI / k) ** 2, 'n = ' + k + ': ' + fmt(4 * Math.cos(PI / k) ** 2, 4)]);
  plot($('c3c'), {w: 1100, h: 280, x: {min: 1.5, max: 41, label: 'n'}, y: {min: 0, max: 5, label: 's = 4cos²(π/n)'},
    hlines: [{y: 4, label: 'the edge 4', color: C(5)}, {y: 4.5, label: 'photon, q = 2: 9/2', color: C(2)}, {y: 16 / 3, label: '', color: C(2)}],
    series: [{pts: lad, color: C(1)}], marks: [{x: 4, y: 2, label: '2 at n = 4', color: C(1)}, {x: 6, y: 3, label: '3 at n = 6', color: C(1)}]});
}

// ------------------------------------------------------------------ 4 · Γ5
function drawG5(){
  const q = +$('q4').value, l = +$('l4').value, mu = +$('m4').value, w = 2 * sq(q) / (q + 1);
  $('qv4').textContent = fmt(q, 3); $('lv4').textContent = fmt(l, 4); $('mv4').textContent = fmt(mu, 3);
  const disc = l * l - 4 * q, det = (4 * q - l * l) / 4;
  const roots = disc >= 0 ? [(l - sq(disc)) / (2 * q), (l + sq(disc)) / (2 * q)] : null;
  $('st4').innerHTML = stat(fmt(det, 4), 'det M = (4q − λ²)/4') + stat(det >= 0 ? 'positive semidefinite' : 'indefinite', 'the metric') + stat(fmt(2 * sq(q), 4), 'edge 2√q')
    + stat(roots ? fmt(roots[0], 4) + ' , ' + fmt(roots[1], 4) : 'complex', 'roots of 1 − λz + qz²') + stat(fmt(-((q - 1) ** 2) / 4, 4), 'det at the vacuum λ = q + 1: −(q − 1)²/4')
    + stat(fmt(1 / q, 4) + ' , 1', 'the vacuum\'s roots 1/q, 1');
  const P = []; for (let k = 0; k <= 240; k++){ const z = -0.2 + 1.6 * k / 240; P.push([z, 1 - l * z + q * z * z]); }
  plot($('c4a'), {x: {min: -0.2, max: 1.4, label: 'z'}, y: {min: -2, max: 3, label: '1 − λz + qz²'}, hlines: [{y: 0, label: '', color: 'var(--muted)'}],
    vlines: [{x: 1 / q, label: '1/q', color: C(2)}, {x: 1, label: '1', color: C(2)}], series: [{pts: P, line: true, color: C(1)}],
    marks: roots ? roots.filter(r => r <= 1.4 && r >= -0.2).map(r => ({x: r, y: 0, label: fmt(r, 3), color: C(1)})) : []});
  const F = eqFrame(560, -2.2, 2.2, -1.6, 1.6); let s = seg(F, [-2.2, 0], [2.2, 0], 'var(--line)') + seg(F, [0, -1.6], [0, 1.6], 'var(--line)');
  const Q = t => { const c = Math.cos(t), sn = Math.sin(t); return c * c - l * c * sn + q * sn * sn; };
  let pos = [], neg = [], cone = ''; const segs = [];
  for (let k = 0; k <= 720; k++){ const t = PI * k / 360, m = Q(t); const r = 1 / sq(Math.abs(m));
    const p = r < 3 ? [r * Math.cos(t), r * Math.sin(t)] : null;
    if (m > 0){ if (p) pos.push(p); else if (pos.length){ segs.push(['p', pos]); pos = []; } if (neg.length){ segs.push(['n', neg]); neg = []; } }
    else { if (p) neg.push(p); else if (neg.length){ segs.push(['n', neg]); neg = []; } if (pos.length){ segs.push(['p', pos]); pos = []; }
      cone += `M${F.X(0)},${F.Y(0)}L${F.X(3 * Math.cos(t)).toFixed(1)},${F.Y(3 * Math.sin(t)).toFixed(1)}L${F.X(3 * Math.cos(t + PI / 360)).toFixed(1)},${F.Y(3 * Math.sin(t + PI / 360)).toFixed(1)}Z`; } }
  if (pos.length) segs.push(['p', pos]); if (neg.length) segs.push(['n', neg]);
  s += `<clipPath id="cl4"><rect x="0" y="0" width="${F.W}" height="${F.H}"/></clipPath><g clip-path="url(#cl4)"><path d="${cone}" fill="var(--band)"/>`;
  segs.forEach(([k, p]) => { s += `<path d="${pathOf(p, F)}" fill="none" stroke="${k === 'p' ? C(1) : C(2)}" stroke-width="1.8"${k === 'n' ? ' stroke-dasharray="5 4"' : ''}/>`; });
  s += '</g>' + txt(F, [2.15, 0.02], 'x', 0, -4, 'end') + txt(F, [0.02, 1.55], 'y', 4, 4);
  $('c4b').innerHTML = svg(F, s, 'The metric of the pencil');
  // the plane of Ω and e
  const G2 = eqFrame(560, -1.3, 1.3, -1.3, 1.3), cA = w * w - 1, cB = w * w - mu * mu; let g = seg(G2, [-1.3, 0], [1.3, 0], 'var(--line)') + seg(G2, [0, -1.3], [0, 1.3], 'var(--line)');
  let negp = ''; for (let k = 0; k < 360; k++){ const t = 2 * PI * k / 360, t2 = t + 2 * PI / 360, v = cA * Math.cos(t + PI / 360) ** 2 + cB * Math.sin(t + PI / 360) ** 2;
    if (v < 0) negp += `M${G2.X(0)},${G2.Y(0)}L${G2.X(1.25 * Math.cos(t)).toFixed(1)},${G2.Y(1.25 * Math.sin(t)).toFixed(1)}L${G2.X(1.25 * Math.cos(t2)).toFixed(1)},${G2.Y(1.25 * Math.sin(t2)).toFixed(1)}Z`; }
  g += `<path d="${negp}" fill="var(--band)" stroke="none"/>`;
  if (cB > 0){ const tc = Math.atan(sq(-cA / cB)); [tc, -tc, PI - tc, PI + tc].forEach(t => { g += seg(G2, [0, 0], [1.25 * Math.cos(t), 1.25 * Math.sin(t)], C(2), 1.2, true); }); }
  g += seg(G2, [0, 0], [1.1, 0], C(1), 2.4) + txt(G2, [1.1, 0], 'Ω', 4, -6) + seg(G2, [0, 0], [0, 1.1], C(3), 2.4) + txt(G2, [0, 1.1], 'e', 6, 4);
  g += `<text x="10" y="18">${cB >= 0 ? 'one negative direction: the cone round Ω' : 'a negative-definite plane: μ > w'}</text>`;
  $('c4c').innerHTML = svg(G2, g, 'The pencil on the plane of the vacuum and one state');
  $('st4b').innerHTML = stat(fmt(w, 4), 'w = 2√q/(q + 1)') + stat(fmt(cA, 4), 'pencil on Ω: w² − 1') + stat(fmt(cB, 4), 'pencil on e: w² − μ²')
    + stat(cB >= 0 ? 'none' : 'yes', 'a negative plane') + stat(mu > 0 && mu < 1 ? fmt(-Math.log(mu), 4) : '—', 'energy of e per step, −log μ') + stat(fmt(-Math.log(w), 4), '−log w');
  const Dm = []; for (let k = 0; k <= 200; k++){ const m = -1 + 2 * k / 200; Dm.push([m, (4 * q - ((q + 1) * m) ** 2) / 4]); }
  plot($('c4d'), {x: {min: -1, max: 1, label: 'μ, an eigenvalue of the step normalised to fix the vacuum'}, y: {min: -((q - 1) ** 2) / 4 * 1.3 - 0.1, max: q * 1.1, label: 'det M((q + 1)μ, q)'},
    hlines: [{y: 0, label: '', color: 'var(--muted)'}], xbands: [{x0: -w, x1: w, label: '|μ| ≤ 2√q/(q + 1)'}], vlines: [{x: mu, label: 'μ', color: C(3)}],
    series: [{pts: Dm, line: true, color: C(1)}], marks: [{x: 1, y: -((q - 1) ** 2) / 4, label: 'the vacuum μ = 1', color: C(2)}]});
}

// ------------------------------------------------------------------ 5 · Γ7, Γ8, Γ9
function letterOf(g, b){
  if (g === 'z2') return Math.tanh(b);
  const N = 400; let num = 0, den = 0;
  for (let k = 0; k <= N; k++){ const t = PI * k / N, wk = (k === 0 || k === N) ? 1 : (k % 2 ? 4 : 2), dens = g === 'su2' ? Math.sin(t) ** 2 : 1, e = Math.exp(-b * (1 - Math.cos(t))) * dens * wk;
    num += e * Math.cos(t); den += e; }
  return num / den;
}
function drawG7(){
  const b = +$('b7').value; $('bv7').textContent = fmt(b, 3);
  const gs = [['z2', 1], ['u1', 2], ['su2', 3]], Ls = {}, Fs = {};
  gs.forEach(([g, c]) => { const A = [], B = []; for (let k = 0; k <= 160; k++){ const x = Math.pow(10, -2 + 3.3 * k / 160), l = letterOf(g, x); A.push([x, l]); B.push([x, (1 - l) / 2]); } Ls[g] = A; Fs[g] = B; });
  const lz = letterOf('z2', b), lu = letterOf('u1', b), ls = letterOf('su2', b), t0 = (1 - ls) / 2;
  $('st7').innerHTML = stat(fmt(lz, 4), 'letter, ℤ₂ (tanh β)') + stat(fmt(lu, 4), 'letter, U(1)') + stat(fmt(ls, 4), 'letter, SU(2)') + stat(fmt(t0, 4), 'flip fraction t₀, SU(2)')
    + stat(ls > 0 ? fmt(-4 * Math.log(ls), 4) : '∞', 'plaquette rate −4 log letter, SU(2)') + stat(fmt(Math.pow(Math.abs(ls), 4), 4), 'letter⁴, SU(2)');
  const bb = Math.max(0.01, b);
  plot($('c7a'), {x: {min: 0.01, max: 20, log: true, label: 'β'}, y: {min: 0, max: 1.02, label: 'letter'}, vlines: [{x: bb, label: 'β', color: 'var(--muted)'}],
    series: gs.map(([g, c]) => ({pts: Ls[g], line: true, color: C(c)}))});
  plot($('c7b'), {x: {min: 0.01, max: 20, log: true, label: 'β'}, y: {min: 0, max: 0.52, label: 'flip fraction (1 − letter)/2'}, hlines: [{y: 0.5, label: '½: the half flip', color: 'var(--muted)'}],
    vlines: [{x: bb, label: 'β', color: 'var(--muted)'}], series: gs.map(([g, c]) => ({pts: Fs[g], line: true, color: C(c)}))});
  const M = 0.75, f = r => r + t0 * (2 * M - 2 * r), Fq = frame(1100, 110, 0.35, 1.15, -1, 1, 20);
  let s = seg(Fq, [0.35, 0], [1.15, 0], 'var(--line)');
  s += seg(Fq, [M, -0.6], [M, 0.6], 'var(--muted)', 1, true) + txt(Fq, [M, 0.7], 'M = ¾', 0, 0, 'middle');
  [[0.5, 'r₋ = ½', C(2)], [1, 'r₊ = 1', C(1)]].forEach(([r, lab, c]) => { s += dot(Fq, [r, 0], 'var(--line)', 6) + txt(Fq, [r, -0.75], lab, 0, 0, 'middle') + dot(Fq, [f(r), 0], c, 5)
    + `<line x1="${Fq.X(r)}" y1="${Fq.Y(0.25)}" x2="${Fq.X(f(r))}" y2="${Fq.Y(0.25)}" stroke="${c}" stroke-width="1.5" marker-end=""/>`; });
  s += txt(Fq, [1.13, 0.6], 'distance from M scaled by 1 − 2t₀ = ' + fmt(1 - 2 * t0, 4), 0, 0, 'end');
  $('c7c').innerHTML = `<svg class="pic" viewBox="0 0 1100 110" role="img" aria-label="The partial flip">${s}</svg>`;
}
function drawG8(){
  const R = D.r0, sl = R.slices, keys = Object.keys(R.rows);
  if (!sl.length){ $('c8').innerHTML = '<p class="note">No table read.</p>'; return; }
  const series = keys.map((k, i) => ({pts: R.rows[k].map((v, j) => [j + 1, v, 'β = ' + k + ', ' + sl[j] + ': ' + v]).filter(p => p[1] !== null && p[1] > 0), line: true, color: C(i % 6 + 1), r: 3.2}));
  const all = series.flatMap(s => s.pts.map(p => p[1]));
  plot($('c8'), {w: 1100, h: 300, x: {min: 0.7, max: sl.length + 0.3, label: 'slice', ticks: sl.map((_, j) => j + 1), fmt: v => sl[Math.round(v) - 1] || ''},
    y: {min: Math.min(...all) / 1.6, max: Math.max(...all) * 1.6, log: true, label: 'r₀ = λ₂/λ₁, no flux'}, series});
  $('lg8').innerHTML = keys.map((k, i) => `<span style="color:${C(i % 6 + 1)}"><i class="ln"></i>β = ${esc(k)}</span>`).join('');
}
function drawG9(){
  const P = []; for (let k = 0; k <= 200; k++){ const kap = 0.12 + 0.5 * k / 200; P.push([kap, 0.5 * (1 / kap - 3)]); }
  plot($('c9'), {w: 1100, h: 260, x: {min: 0.12, max: 0.62, label: 'hopping κ'}, y: {min: -0.8, max: 2.8, label: 'a·m_W = ½(1/κ − 3)'}, hlines: [{y: 0, label: '', color: 'var(--muted)'}],
    vlines: [{x: 1 / 3, label: 'κ_c = 1/3: the photon, massless', color: C(2)}], series: [{pts: P, line: true, color: C(1)}]});
}

// ------------------------------------------------------------------ 6 · the Poincaré inequality
function lcg(seed){ let x = seed >>> 0; return () => { x = (1664525 * x + 1013904223) >>> 0; return x / 4294967296; }; }
function drawG6(){
  const N = +$('n6').value, t = +$('t6').value, amp = +$('a6').value;
  $('nv6').textContent = N; $('tv6').textContent = fmt(t, 3); $('av6').textContent = fmt(amp, 3);
  const rnd = lcg(12345), V = []; for (let x = 0; x < N; x++) V.push(amp * (0.5 + 0.5 * Math.sin(2 * PI * 2 * x / N) + 0.6 * (rnd() - 0.5)));
  const Dd = V.map(v => Math.exp(-v / 2)), k = [];
  for (let x = 0; x < N; x++){ k.push(new Array(N).fill(0)); }
  for (let x = 0; x < N; x++){ k[x][x] += (1 - t); k[x][(x + 1) % N] += t / 2; k[x][(x + N - 1) % N] += t / 2; }
  for (let x = 0; x < N; x++) for (let y = 0; y < N; y++) k[x][y] *= Dd[x] * Dd[y];
  const mv = v => k.map(r => r.reduce((s, a, j) => s + a * v[j], 0)), dotp = (a, b) => a.reduce((s, v, i) => s + v * b[i], 0), nrm = v => { const l = Math.sqrt(dotp(v, v)); return v.map(a => a / l); };
  let O = nrm(new Array(N).fill(1)); for (let it = 0; it < 3000; it++) O = nrm(mv(O));
  const lam = dotp(O, mv(O));
  let v2 = nrm(Array.from({length: N}, (_, i) => Math.cos(2 * PI * i / N) + 0.01 * i));
  for (let it = 0; it < 4000; it++){ let w = mv(v2); const c = dotp(w, O); w = w.map((a, i) => a - c * O[i]); v2 = nrm(w); }
  const lam2 = dotp(v2, mv(v2)), kap = lam2 / lam;
  const energy = f => { let e = 0; for (let x = 0; x < N; x++) for (let y = 0; y < N; y++) e += 0.5 * O[x] * k[x][y] * O[y] * (f[y] - f[x]) ** 2; return e; };
  const form = v => dotp(v, mv(v)), O2 = O.map(a => a * a), sO2 = O2.reduce((a, b) => a + b, 0);
  const pts = []; let worstId = 0, minR = 1e9;
  const r2 = lcg(777);
  for (let i = 0; i < 40; i++){ let f = Array.from({length: N}, () => r2() - 0.5); if (i % 3 === 1) f = f.map((a, x) => a + Math.cos(2 * PI * (1 + i % 4) * x / N)); const m = dotp(O2, f) / sO2; f = f.map(a => a - m);
    const den = lam * dotp(O2, f.map(a => a * a)), r = energy(f) / den; pts.push([i + 1, r, 'test ' + (i + 1) + ': ' + fmt(r, 4)]); if (r < minR){ minR = r; worstId = i; } }
  const f2 = v2.map((a, i) => a / O[i]), m2 = dotp(O2, f2) / sO2, f2c = f2.map(a => a - m2), r2v = energy(f2c) / (lam * dotp(O2, f2c.map(a => a * a)));
  const f0 = pts.length ? Array.from({length: N}, (_, x) => Math.sin(x)) : [], idErr = Math.abs(energy(f0) - (lam * dotp(O2, f0.map(a => a * a)) - form(f0.map((a, i) => a * O[i]))));
  $('st6').innerHTML = stat(fmt(lam, 5), 'λ, the top eigenvalue') + stat(fmt(lam2, 5), 'λ₂') + stat(fmt(kap, 5), 'κ = λ₂/λ') + stat(fmt(1 - kap, 5), 'Poincaré constant 1 − κ')
    + stat(fmt(r2v, 5), 'ratio at the second eigenvector') + stat(fmt(minR, 5), 'smallest ratio of the tests') + stat(idErr.toExponential(1), '|energy − (λΣΩ²f² − form(fΩ))|, a check of energy_eq');
  bars($('c6a'), {w: 560, h: 280, y: {max: Math.max(1, Math.max(...V) * 1.1), label: 'potential V / Ω (scaled)'}, b: 30,
    cats: V.map((v, x) => ({label: N <= 16 ? String(x) : (x % 4 ? '' : String(x)), bars: [{v, color: 'var(--line)', text: '', tip: 'V = ' + fmt(v, 3)}, {v: O[x] / Math.max(...O) * Math.max(1, Math.max(...V)), color: C(1), text: '', tip: 'Ω = ' + fmt(O[x], 4)}]}))});
  plot($('c6b'), {x: {min: 0, max: 42, label: 'test function'}, y: {min: 0, max: Math.max(...pts.map(p => p[1])) * 1.1, label: 'energy / (λ Σ Ω² f²)'},
    hlines: [{y: 1 - kap, label: '1 − κ', color: C(2)}], series: [{pts, color: C(1)}], marks: [{x: 0.6, y: r2v, label: 'f = v₂/Ω', color: C(2)}]});
}

$('q1').addEventListener('input', drawG1); $('s1').addEventListener('input', drawG1);
document.querySelectorAll('[data-s1]').forEach(b => b.addEventListener('click', () => { if (b.dataset.s1 === 'gold'){ $('q1').value = 3; $('s1').value = GOLD_S; } else $('s1').value = b.dataset.s1; drawG1(); }));
['q2', 's2'].forEach(id => $(id).addEventListener('input', drawG2));
$('n3').addEventListener('input', drawG3);
document.querySelectorAll('[data-n3]').forEach(b => b.addEventListener('click', () => { $('n3').value = b.dataset.n3; drawG3(); }));
['q4', 'l4', 'm4'].forEach(id => $(id).addEventListener('input', drawG5));
document.querySelectorAll('[data-l4]').forEach(b => b.addEventListener('click', () => { const q = +$('q4').value; $('l4').value = b.dataset.l4 === 'edge' ? 2 * Math.sqrt(q) : q + 1; drawG5(); }));
$('b7').addEventListener('input', drawG7);
['n6', 't6', 'a6'].forEach(id => $(id).addEventListener('input', drawG6));
drawG1(); drawG2(); drawG3(); drawG5(); drawG7(); drawG8(); drawG9(); drawG6();
'''
    anchors = [('top', '0 · The rows'), ('g1', '1 · Γ1 angle'), ('g2', '2 · Γ2 Wick'), ('g3', '3 · Γ3 curvature'),
               ('g4', 'Γ4'), ('g5', '4 · Γ5 Krein'), ('g6', '5 · Γ6–Γ10'), ('poincare', '6 · Poincaré'),
               ('not', '7 · Not here')]
    foot = V.footer('The pictures are computed in the browser (float64) from the formulas of the Lean statements named '
                    'beside them, or, where the page says so, from a row of the record with no Lean statement here: '
                    'pictures of the definitions, not receipts and not statuses. The numbers of Γ8 are read from '
                    '<code>scratch_small_torus/RESULTS.md</code> when this page is generated.')
    V.write('gap.html', V.page('gap.html', 'ym_gap · the gap, geometrically', anchors, body, foot, blob, script))


if __name__ == '__main__':
    main()
