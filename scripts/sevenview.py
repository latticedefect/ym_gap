#!/usr/bin/env python3
"""scripts/sevenview.py — write dag/viewer/seven.html: the coarse loop and order seven, as the Lean of 2026-11-18 and
2026-11-19 states it.

Tom, 2026-11-21: "can you update the ymviewer with the new stuff please the math"; "I want more of the geometry and the
shapes".

Twenty-six modules are drawn, none of them on another page. The core: the coarse plaquette of the half-step by
`1 + i + j` and its loop (`CoarseSpans`), the coarse plaquette as the Fano plane (`CoarseFano`, with `LetterBits`), the
closed sets of seven as Fano surfaces (`ClosedSeven`), the term of order seven as a sum over them (`SevenTerm`), the
nineteen Fano spheres and their runs of fusions (`LinkFusion`, `SphereFusion`, `SphereRun`, `SphereCerts`,
`SphereValue`, `SphereOrient`), the expansion uniform in the volume and its tails rooted to depth eight and nine
(`SevenTree`, `SevenOpt`, `ClosedEight`, `SevenClosedTail`, `ClosedNine`, `SevenNine`), and the area letter
(`PlaquetteAngle`, `VortexLetter`). Then the codes on the doubling cell (`CellCode`, `GolayTuryn`), `G2Group`, line B
(`ProjectedLocality`), and the classes at 23 (`ThetaBrandt23`, `Wilton23`, `CMReduction23`).

The coarse loops and the nineteen closed sets of seven are read from scratch_closed_tail/loops_eval.out (Lean's
`#eval` of `SpatialClosedSet.coarseLoop` and `ClosedSeven.closedSeven`), the seventy-nine closed sets of nine and the
touching counts from scratch_closed_tail/depth9_roots.json, when this script runs. The small tables of definitions
(`CoarseFano.dbl`, the labelling, `E8Names.thesisFano`, `GolayTuryn.basisH`, `basisHp`, the root matrices of `G2Group`,
the Gram matrices of `ThetaBrandt23`, `Level23.brandt23`, `CMReduction23.H23`) are read from the Lean source, and the
Lean's own lists (`closedSeven_length`, `latticeArea_table`, `tau_lmfdb`, `etaEta_lmfdb`, the touching bounds) from the
conclusions in dag/graph.jsonl. Every shape is computed in the browser from those definitions; every status is read
from Lean's output through scripts/viewlib.py. The common drawing code (the canvas renderer, the routes map) and the
page helpers are those of scripts/cubeview.py, imported. No library: HTML, CSS and JS inline.
Run from the ym_gap folder with /usr/bin/python3 (standard library only)."""
import ast
import json
import re

import viewlib as V
import cubeview as CV

Y = 'YangMills.'

MODULES = [
    ('loop', ['CoarseSpans', 'PlaquetteAngle']),
    ('fano', ['CoarseFano', 'LetterBits']),
    ('closed', ['ClosedSeven']),
    ('term', ['SevenTerm', 'LinkFusion', 'SphereFusion', 'SphereRun', 'SphereCerts', 'SphereValue', 'SphereOrient']),
    ('tail', ['SevenTree', 'SevenOpt', 'ClosedEight', 'SevenClosedTail', 'ClosedNine', 'SevenNine']),
    ('letter', ['VortexLetter']),
    ('codes', ['CellCode', 'GolayTuryn']),
    ('g2', ['G2Group']),
    ('lineb', ['ProjectedLocality']),
    ('l23', ['ThetaBrandt23', 'Wilton23', 'CMReduction23']),
]

MAP_R = [
    (Y + 'FamilyCoarseAreaAll', 110, 70, 'area law, coarse loops'),
    (Y + 'CoarseClassInput', 110, 200, 'model read where loops are small'),
    (Y + 'PlaquetteAngle.FamilyCoarseArea', 110, 330, 'one family'),
    (Y + 'AreaClassInput', 360, 135, 'model at the area coupling'),
    (Y + 'ClassBlockInput', 610, 135, 'the class model'),
    (Y + 'VortexLetter.VortexAreaLetter', 110, 460, 'area letter on the sheet'),
    (Y + 'VortexDecay.VortexArea', 360, 460, 'vortex area law'),
    (Y + 'WilsonAreaLaw.FamilyWilsonArea', 610, 460, 'Wilson area law'),
    (Y + 'ProjectedLocality.ReferenceSlabClusters', 110, 590, 'reference gap, operator form'),
    (Y + 'ProjectedLocality.DescentLocal', 360, 590, 'locality of the descent'),
    (Y + 'ConditionalInput', 610, 590, 'B1'),
    (Y + 'ReferenceGapAbove', 360, 700, 'the reference gap'),
    (Y + 'JointExistenceWithGap', 860, 330, 'the terminal'),
]


def lean_src(module):
    with open(V.P('YMGap', module + '.lean'), encoding='utf-8') as f:
        return f.read()


def lean_def(text, name):
    """The body of `def name … :=` in a Lean source, up to the next blank line or declaration, as written."""
    m = re.search(r'^def\s+' + re.escape(name) + r'\b[^\n]*?:=\s*(.*?)(?=\n\s*\n|\n/--|\ndef |\ntheorem |\nlemma )', text, re.M | re.S)
    if not m:
        raise SystemExit(f'no def {name}')
    return m.group(1).strip()


def ints_nested(s):
    """`![![1, 2], ![3, 4]]` or `[[1, 2]]` as nested lists of integers."""
    return ast.literal_eval(s.replace('![', '['))


def matrix7(s):
    """`!![a, b, …; …]` (seven rows) as a list of rows of integers."""
    body = s.strip()[3:-1]
    return [[int(v) for v in row.split(',')] for row in body.split(';')]


def concl_list(name, pattern):
    t = V.lean()['T'].get(V.resolve(name) or '', None)
    if not t:
        return None
    m = re.search(pattern, t['concl'], re.S)
    return [int(v) for v in re.findall(r'-?\d+', m.group(1))] if m else None


def concl_int(name, pattern):
    t = V.lean()['T'].get(V.resolve(name) or '', None)
    if not t:
        return None
    m = re.search(pattern, t['concl'], re.S)
    return int(m.group(1)) if m else None


def read_runs():
    """The loops and the closed sets of seven (Lean's #eval), the closed sets of nine and the touching counts."""
    out = {'loops': None, 'sevens': None, 'nines': None, 'touch7': None, 'touch9': None, 'surface': None}
    try:
        with open(V.P('scratch_closed_tail', 'loops_eval.out'), encoding='utf-8') as f:
            text = f.read()
        blocks = [b for b in re.split(r'\n(?=\[)', text) if b.strip().startswith('[')]
        loops = ast.literal_eval(blocks[0].replace('true', 'True').replace('false', 'False'))
        sevens = ast.literal_eval(blocks[1])
        out['loops'] = [[[list(r[0]), r[1], 1 if r[2] else -1] for r in lp] for lp in loops]
        out['sevens'] = [[[[list(f[0]), f[1]] for f in L] for L in plane] for plane in sevens]
    except (OSError, ValueError, SyntaxError, IndexError):
        pass
    try:
        with open(V.P('scratch_closed_tail', 'depth9_roots.json'), encoding='utf-8') as f:
            d = json.load(f)
        out['nines'] = [[[[list(f[0]), f[1]] for f in L] for L in d[str(k)]['nine']] for k in range(6)]
        out['touch7'] = [d[str(k)]['touch7'] for k in range(6)]
        out['touch9'] = [d[str(k)]['touch9'] for k in range(6)]
    except (OSError, ValueError, KeyError):
        pass
    try:
        with open(V.P('scratch_plaquette_angle', 'surface_eval.out'), encoding='utf-8') as f:
            t = f.read().split('\n[(0, 1)')[0]
        surf = ast.literal_eval(t.strip())
        out['surface'] = [[[list(f[0]), f[1]] for f in L] for L in surf]
    except (OSError, ValueError, SyntaxError):
        pass
    return out


def lean_data():
    cf, e8, gt, g2, tb, l23, cm = (lean_src(m) for m in ('CoarseFano', 'E8Names', 'GolayTuryn', 'G2Group',
                                                       'ThetaBrandt23', 'Level23', 'CMReduction23'))
    d = {}
    d['dbl'] = ints_nested(lean_def(cf, 'dbl'))
    m = re.search(r'def label[^\n]*\n\s*if IsExtra k i then 0 else (!\[[\d, ]+\])', cf)
    d['label'] = ints_nested(m.group(1)) if m else None
    d['thesisFano'] = ints_nested(lean_def(e8, 'thesisFano'))
    d['basisH'] = ints_nested(lean_def(gt, 'basisH'))
    d['basisHp'] = ints_nested(lean_def(gt, 'basisHp'))
    d['g2'] = {n: matrix7(lean_def(g2, n + 'z')) for n in ['H1', 'H2', 'E1', 'F1', 'E2', 'F2', 'E3', 'F3', 'E4', 'F4',
                                                         'E5', 'F5', 'E6', 'F6']}
    d['gram'] = [ints_nested(lean_def(tb, 'G%d' % k)) for k in range(1, 7)]
    d['latOf'] = [[int(x.strip()[1:]) - 1 for x in row.split(',')]
                  for row in re.findall(r'!\[([G\d, ]+)\]', lean_def(tb, 'latOf'))]
    d['units'] = ints_nested(lean_def(tb, 'units'))
    d['B3'] = ints_nested(lean_def(tb, 'brandt23three'))
    d['B2'] = ints_nested(lean_def(l23, 'brandt23'))
    d['ssJ23'] = ints_nested(lean_def(l23, 'ssJ23'))
    h = lean_def(cm, 'H23')
    c = re.match(r'X \^ 3 \+ (\d+) \* X \^ 2 - (\d+) \* X \+ (\d+)', h)
    d['H23'] = [1, int(c.group(1)), -int(c.group(2)), int(c.group(3))] if c else None   # X³, X², X, 1
    d['cmMult'] = ints_nested(lean_def(cm, 'cmMult'))
    # the Lean's own values of H23 at 0 and 1728, from the conclusions, evaluated here exactly
    out = {}
    for nm, x in (('H23_eval_zero', 0), ('H23_eval_1728', 1728)):
        t = V.lean()['T'].get(V.resolve('CMReduction23.' + nm) or '', None)
        rhs = t['concl'].split('=')[-1].strip() if t else ''
        ok = re.fullmatch(r'[\d\s\^\*\(\)]+', rhs)
        lean_val = eval(rhs.replace('^', '**'), {'__builtins__': {}}) if ok else None
        mine = sum(cc * x ** (3 - i) for i, cc in enumerate(d['H23'])) if d['H23'] else None
        out[nm] = dict(lean=rhs, agree=(lean_val == mine) if lean_val is not None else None, value=str(mine))
    d['H23eval'] = out
    return d


def main():
    L = V.lean()
    T = L['T']
    runs = read_runs()
    data = lean_data()
    lean_nums = dict(
        closedLen=concl_list('ClosedSeven.closedSeven_length', r'=\s*!\[([\d,\s]+)\]'),
        area=concl_list('PlaquetteAngle.latticeArea_table', r'(.*)'),
        tau=concl_list('Wilton23.tau_lmfdb', r'=\s*\[([-\d,\s]+)\]'),
        eta=concl_list('Wilton23.etaEta_lmfdb', r'=\s*\[([-\d,\s]+)\]'),
        touchLoop=concl_int('SevenClosedTail.touchLoop_le', r'≤\s*(\d+)'),
        touchRoot=concl_int('SevenClosedTail.touchRoot_le', r'≤\s*(\d+)'),
        touchN9=concl_int('SevenNine.touchN_le', r'length = 9 →[^≤]*≤\s*(\d+)'),
    )
    # the lattice-area table, as three lists: the conclusion is "… (1, 1, 0, 0) 1 k = ![2, 4, …] k) ∧ …"
    t = T.get(V.resolve('PlaquetteAngle.latticeArea_table') or '', None)
    if t:
        rows = re.findall(r'latticeArea \(([-\d, ]+)\) 1 k = (?:!\[([\d, ]+)\] k|(\d+))', t['concl'])
        lean_nums['area'] = [[[int(v) for v in a.split(',')], [int(v) for v in b.split(',')] if b else [int(c)] * 6]
                             for a, b, c in rows]
    nodesR, edgesR = CV.routes_map(MAP_R)
    mods_all = [m for _, ms in MODULES for m in ms]
    n_thm = sum(len(L['by_module'].get('YMGap.' + m, [])) for m in mods_all)
    frm = [n for m in mods_all for n in L['by_module'].get('YMGap.' + m, []) if T[n]['reaches_sorry']]
    stmt_list, lean_card = CV.stmt_list, V.lean_card

    def rowk(section, key):
        return CV.row_html(*CV.plan_row(section, key))

    body = []
    # ---------------------------------------------------------------------------------------------------- top
    body.append(f'''<section id="top">
<h2>The coarse loop and order seven</h2>
<p class="lede">One step of the quaternion half-step by <code>1 + i + j</code> turns a plaquette of the lattice into a <b>coarse
plaquette</b>, whose sides are staircases. Its loop runs over twelve links of <code>ℤ⁴</code> (ten in two of the six planes), and the
smallest set of fine plaquettes that closes on it has <b>seven</b> (its lattice area; its Euclidean area is three). Those seven plaquettes carry the <b>Fano plane</b>, the seven-point geometry of the octonions and of the Hamming code. At
strong coupling the coarse plaquette first moves at order seven, and the term of order seven is a sum over the closed sets of seven,
which are nineteen Fano surfaces, each a sphere with the loop. Each sphere is integrated link by link, by fusions and splittings; the
centre kills every orientation but two; the coefficient is not zero. Then the expansion is made uniform in the volume, with its tail
rooted at the closed sets of eight and nine.</p>
<div class="open-note"><b>Where this stands.</b> This is the class route's coarse loop (PLAN.md row R3′, the lattice classes; the
door {V.stmt('jointExistenceWithGap_of_coarseArea')}). Everything in sections 1 to 5 is at <b>strong coupling</b>, in the Haar kinetic
law (zero temporal coupling), for one half-step: nothing here reaches the family's coupling (<code>β > 6.5·10⁵</code>), and nothing here is a
step on the <code>sorry</code> <code>WordLossContraction</code>. The codes, <code>G₂</code>, line B and the classes at 23 are given their own sections
below; they are joined to the coarse loop only where a theorem says so.</div>
<div class="stats">
<div class="stat"><b>{len(mods_all)}</b><span>modules drawn here</span></div>
<div class="stat"><b>{n_thm}</b><span>their theorems in the reading</span></div>
<div class="stat"><b>{len(frm)}</b><span>of them proved from a sorry</span></div>
<div class="stat"><b>{sum(len(p) for p in runs['sevens']) if runs['sevens'] else '—'}</b><span>closed sets of seven (loops_eval.out)</span></div>
<div class="stat"><b>{sum(len(p) for p in runs['nines']) if runs['nines'] else '—'}</b><span>closed sets of nine (depth9_roots.json)</span></div>
</div>
<p class="note">The plaquette action and the <code>E₈</code> code are drawn on <a href="plaquette.html">plaquette.html</a> and
<a href="code.html">code.html</a>; the lattice classes on <a href="holonomy.html">holonomy.html</a>; the area law on
<a href="area.html">area.html</a>.</p>
</section>''')

    # -------------------------------------------------------------------------------------------- 1 · the loop
    body.append(f'''<section id="loop">
<h2>1 · The coarse loop needs seven plaquettes</h2>
<p class="lede">The coarse plaquette in the coordinate plane <code>k</code> has sides <code>(1 + i + j)·e_μ</code> and
<code>(1 + i + j)·e_ν</code>, drawn on the lattice as staircases; its loop is the word <code>SpatialClosedSet.coarseLoop k</code>. A set of
plaquettes <b>closes</b> on it when every link of the loop lies on one of them and every other link of theirs on another. No set of six
closes; sets of seven do. On their torus this is the order of vanishing of the loop's Wilson integral at strong coupling: seven strips
with disjoint coboundaries, one per plaquette of a smallest surface, so six plaquettes always miss one
({V.stmt('CoarseSpans.spans_coarse')}, {V.stmt('CoarseSpans.norm_integral_wilsonLoop_coarse_le')}). Seven is the coarse plaquette's
<b>lattice area</b>, the sum of the absolute values of its six projected areas; its Euclidean area is <code>N(1 + i + j) = 3</code>
({V.stmt('PlaquetteAngle.latticeArea_α₃')}, {V.stmt('PlaquetteAngle.euclidArea_sq')}).</p>
<div class="chart"><h4>The coarse loop and a closed set of seven, in ℤ⁴</h4><div class="cap">The loop of the plane chosen, read from
Lean's <code>#eval</code> of <code>coarseLoop k</code> (<code>scratch_closed_tail/loops_eval.out</code>), and one of its closed sets of seven
(<code>ClosedSeven.closedSeven k</code>, the same file). <code>ℤ⁴</code> is drawn in three dimensions with the fourth axis along a slanted
direction, a projection. The loop's links carry arrows; each plaquette is coloured by its point of the Fano plane (section 2). Drag to
turn.</div>
<div class="controls"><span>plane k</span><span id="kb"></span><span>closed set</span><span id="sb"></span></div>
<div class="grid2"><div><canvas id="cvL" style="display:block;width:100%;touch-action:none;cursor:grab;border-radius:8px" role="img" aria-label="The coarse loop and a closed set"></canvas></div>
<div><div id="fanoL"></div><div class="controls"><span>labels</span><span id="labb"></span></div><div id="fano-text" class="eq"></div></div></div>
<div class="stats" id="st-loop"></div></div>
<div class="chart"><h4>The two areas of a coarse plaquette, for any half-step</h4><div class="cap">For a quaternion <code>a</code> and
<code>n</code> half-steps the sides are <code>aⁿ e_μ</code>, <code>aⁿ e_ν</code> (<code>PlaquetteAngle.side</code>, with <code>HalfBlock.mul</code>); the bars
are the six components of their wedge, the projected areas (<code>CoarseLoopPairs.wedge</code>). The lattice area is the sum of their
absolute values (<code>latticeArea</code>), the Euclidean area the square root of the sum of their squares, <code>N(a)ⁿ</code> (Lagrange,
<code>euclidArea_sq</code>). Computed here; the Lean's <code>latticeArea_table</code> is checked below.</div>
<div class="controls"><div class="ctl"><label>a = (<b id="aqv"></b>)</label><span id="aqb"></span></div>
<div class="ctl"><label>half-steps n <b id="anv"></b></label><input type="range" id="an" min="1" max="3" step="1" value="1"></div>
<div class="ctl"><label>plane k <b id="akv"></b></label><input type="range" id="ak" min="0" max="5" step="1" value="0"></div></div>
<div id="areas"></div><div class="stats" id="st-area"></div></div>
{stmt_list([
        ('CoarseSpans.plaqCoboundary_stripP', 'a strip’s coboundary vanishes off the plane `(μ, ν)` and off two rows of it.'),
        ('CoarseSpans.spans_coarse_latticeArea', 'the order of the loop at strong coupling is the lattice area of the coarse plaquette.'),
        ('PlaquetteAngle.normSq_pow_le_latticeArea', 'the lattice area is at least the Euclidean area `qⁿ`.'),
        ('PlaquetteAngle.latticeArea_table', 'the projected areas `2, 4, 4, 4, 4, 2` (`1 + i`), `5, 9, 9, 9, 9, 5` (`2 + i`), `8` (`1 + i + j + k`).'),
        ('PlaquetteAngle.latticeArea_le_closed', 'for `1 + i + j` every closed set on the coarse loop has at least the lattice area.'),
    ])}
</section>''')

    # -------------------------------------------------------------------------------------------- 2 · Fano
    body.append(f'''<section id="fano">
<h2>2 · The coarse plaquette is the Fano plane</h2>
<p class="lede">The six coordinate planes of <code>ℤ⁴</code> are the six edges of the complete graph on the four axes; with one more point
they are the Fano plane. A closed set of seven has one plaquette in each plane and two in one plane, the plane of projected area two
(<code>CoarseFano.dbl</code>); the second of those is the <b>extra</b> point. The lines are defined from the planes: the four triangles
(the three planes of a three-dimensional sublattice) and the three perfect matchings (two complementary planes) with the extra point
({V.stmt('CoarseFano.surface_fano')}). Labelled extra ↦ 0, planes <code>01, 23, 02, 13, 12, 03</code> ↦ <code>1 … 6</code>, they are the
thesis's Fano plane line for line ({V.stmt('CoarseFano.surface_eq_thesisFano')}), and the code they span is the <code>[7, 4, 3]</code> Hamming
code, <code>E₈</code>'s <code>[8, 4, 4]</code> code punctured ({V.stmt('CoarseFano.surface_code_eq_hamming_puncture')}). <code>LetterBits</code>
reads the same points off their letters: the reflections of the axes act on the plaquette component <code>F_μν</code> by the character of
<code>e_μ + e_ν ∈ 𝔽₂⁴</code> ({V.stmt('LetterBits.plaquette_letter')}); the six planes and the vector <code>1111</code> of all four axes are the seven
nonzero even vectors, a line is three that add to zero, and three plaquette letters multiply to a reflection-invariant word exactly on a
triangle ({V.stmt('LetterBits.triple_invariant_iff')}). The colour never changes a word ({V.stmt('LetterBits.colour_glues')}).</p>
<p class="note">Click a line of the Fano plane above to light its three plaquettes in the three-dimensional view. In <code>CoarseFano</code> each
line is also the quaternion group <code>Q₈ ⊂ SU(2)</code> on an <code>S³ ⊂ S⁷</code>, and the extra plaquette the octonions' doubling unit
<code>ℓ</code>; the plaquettes of a line do not in general meet at a common site (the module's "What is not here").</p>
{stmt_list([
        ('CoarseFano.doubled_plane', 'the doubled plane carries two of the plaquettes, every other plane one: the surface follows the projected areas.'),
        ('CoarseFano.surface_lines_mul', 'two plaquettes of a line multiply, up to sign, to the third: the lines are the octonion products.'),
        ('CoarseFano.line_iso', 'every line is `Q₈ ⊂ SU(2)`, products to products.'),
        ('CoarseFano.q8_design', 'as a one-link step a line kills spins `1/2`, `1`, `3/2` exactly.'),
        ('CoarseFano.unitOf_e8', 'twice the octonion unit of every plaquette is a root of `E₈`.'),
        ('LetterBits.word_mul', 'the word of a product of plaquette letters is the sum of their planes’ vectors, in the even code.'),
    ])}
</section>''')

    # -------------------------------------------------------------------------------------------- 3 · closed sets
    body.append(f'''<section id="closed">
<h2>3 · Every closed set of seven is a Fano surface, and a sphere</h2>
<p class="lede">Through the potential <code>D</code> of their kernel a coarse plaquette moves only through the closed sets on its loop, so the term
of order seven is a sum over the closed sets of exactly seven. The search finds all of them: two, two, three, five, two and five in the
six planes, nineteen in all ({V.stmt('ClosedSeven.closed_seven_eq')}, {V.stmt('ClosedSeven.closedSeven_length')}). Each carries the
thesis's Fano plane by the same labelling ({V.stmt('ClosedSeven.closedSeven_fano')}), and each, with the loop, is a <b>sphere</b>: every link
lies on exactly two of the eight loops, and <code>V − E + F = 2</code> ({V.stmt('ClosedSeven.closedSeven_sphere')}). Choose the set in the view
of section 1; the checks below are recomputed here from the file.</p>
<div class="stats" id="st-closed"></div>
<div class="tbl" id="closed-table"></div>
</section>''')

    # -------------------------------------------------------------------------------------------- 4 · the term
    body.append(f'''<section id="term">
<h2>4 · The term of order seven: orientations, the run, the coefficient</h2>
<p class="lede">The term of order seven is <code>(−s/2)⁷ termA</code>, and only the closed sets of seven contribute to <code>termA</code>
({V.stmt('SevenTerm.coarse_seven_term')}, {V.stmt('SevenTerm.coarse_term_fano')}). Each sphere contributes the integral of eight real
parts of traces, one per plaquette and one for the loop; the real parts expand over the <code>2⁸</code> orientations of the eight words.
One Haar link appearing in two traces, once each way, is integrated by <b>fusion</b>, <code>∫ tr(A g) tr(g⁻¹ B) = tr(AB)/d</code>
({V.stmt('LinkFusion.integral_trace_mul_trace')}); appearing twice in one trace, by <b>splitting</b>,
<code>∫ tr(A g B g⁻¹) = tr A tr B / d</code> ({V.stmt('LinkFusion.integral_trace_conj')}); inside the product law
({V.stmt('SphereFusion.integral_fuse')}, {V.stmt('SphereFusion.integral_split')}). A run of such steps ending in empty words is a certificate
({V.stmt('SphereRun.Chain.value')}): <code>(1/d)^(links) d^(empty words)</code>. For every sphere the kernel checked a run with six more links
than empty words, <code>d^(−6) = d^(2−8)</code> ({V.stmt('SphereCerts.sphere_certs')}). Of the <code>2⁸</code> orientations exactly two are
consistent; every other uses some link twice the same way, and a central <code>ω</code> with <code>ω² ≠ 1</code> kills it
({V.stmt('SphereOrient.sphere_orients')}, {V.stmt('SphereValue.integral_prodTr_eq_zero')}).</p>
<div class="grid2">
<div class="chart"><h4>The sphere's orientations</h4><div class="cap">The eight words of the closed set chosen in section 1 (seven plaquettes
<code>faceWord</code>, and the loop). Flip any word; a link used twice the same way (net <code>±2</code>) is drawn red. Over all
<code>2⁸</code> orientations, counted here: the consistent ones (every link once each way) and the ones the centre kills.</div>
<div class="controls"><span>flip word</span><span id="flipw"></span><button class="btn" id="findc">a consistent orientation</button></div>
<canvas id="cvS" style="display:block;width:100%;touch-action:none;cursor:grab;border-radius:8px" role="img" aria-label="The sphere and its orientation"></canvas>
<div class="stats" id="st-orient"></div></div>
<div class="chart"><h4>A run of fusions and splittings, step by step</h4><div class="cap">On the consistent orientation, one link at a
time, by the rule of <code>SphereCerts.autoStep</code>: a fusion when the link lies on two words, a splitting (after a rotation) when it lies
twice on one. Computed here; the Lean's runs were checked by the kernel. Each step multiplies by <code>1/d</code>; an empty word is
<code>tr 1 = d</code>.</div>
<div class="controls"><button class="btn" id="rstep">one step</button><button class="btn" id="rplay">run</button><button class="btn" id="rreset">back to the start</button></div>
<div id="run-text" class="eq" style="max-height:280px;overflow:auto"></div><div class="stats" id="st-run"></div></div>
</div>
<div class="grid2">
<div class="chart"><h4>The coefficient of order seven</h4><div class="cap"><code>termA = −#(closed sets of seven) · c</code> with the sphere's
value <code>c = 2 (1/(2N))⁸ (1/N)⁶</code> for <code>SU(N)</code>, <code>N ≥ 3</code>, and every <code>U(N)</code>; for <code>SU(2)</code> the traces are
real, all <code>2⁸</code> orientations count, and <code>c = (1/2)¹⁴</code> (<code>SevenNonzero</code>; formulas of
<code>coefficient_eq</code>, <code>coefficient_eq_su2</code>, <code>coefficient_eq_u</code>). log₁₀ of <code>c</code> against <code>N</code>.</div>
<div id="coef"></div></div>
<div class="chart"><h4>Why only two orientations survive</h4><div class="cap">Multiplying one link by a central <code>z</code> with
<code>ρ(z) = ω·1</code> multiplies a product of traces by <code>ω</code> to the link's net use and does not change the Haar law
(<code>prodTr_shift</code>, <code>integral_shift</code>), so the integral vanishes when <code>ω^net ≠ 1</code>. For <code>SU(N)</code>,
<code>ω = e^(2πi/N)</code>: the slider moves <code>N</code>; the bars are the orientations of the chosen sphere by their largest net use.</div>
<div class="controls"><div class="ctl"><label>N <b id="cnv"></b></label><input type="range" id="cn" min="2" max="8" step="1" value="3"></div></div>
<div id="nets"></div></div>
</div>
<p class="note">The coefficient itself is proved in <code>YMGap/SevenNonzero.lean</code> ({V.stmt('SevenNonzero.coefficient_ne_zero_su')},
{V.stmt('SevenNonzero.coarse_loop_seven_su2')}), a module this page names but does not draw: it was not in this page's list.</p>
{stmt_list([
        ('LinkFusion.second_moment', '`∫ ρ(g) X ρ(g)⁻¹ dg = (tr X / d) · 1`, from Schur’s lemma (`ScalarCommutant`).'),
        ('SphereRun.Chain.sound', 'a run multiplies the integral by `(1/d)` per step.'),
        ('SphereValue.value_map', 'a run carried along a map injective on its links integrates to `(1/d)^(links) dᵏ`.'),
        ('SevenTerm.termA_eq_closed', 'only the closed sets of `k` plaquettes contribute to `termA`.'),
    ])}
</section>''')

    # -------------------------------------------------------------------------------------------- 5 · tails
    secs = ''.join(f'<details class="wr"><summary><code>YMGap/{m}.lean</code>: {d["h"]}</summary>{d["html"]}</details>'
                   for m in ('SevenTree', 'SevenOpt', 'SevenClosedTail', 'SevenNine') for d in V.module_doc(m)
                   if d['plain'].startswith('The constants'))
    body.append(f'''<section id="tail">
<h2>5 · Uniform in the volume: the tail rooted to depth eight and nine</h2>
<p class="lede">To make the remainder <code>O(s⁸)</code> uniform in the volume, a set of plaquettes is split into its part linked to the loop
and a clear part that factors out of the Haar integral (<code>SevenUniform</code>), and the linked sets are summed by the cluster induction,
one touching plaquette at a time ({V.stmt('SevenTree.tree_bound')}). Only sets holding a closed set have a term. Every closed set of at most
eight plaquettes holds one of the nineteen Fano surfaces ({V.stmt('ClosedEight.closed_holds_seven')}), so the tail is rooted at them
({V.stmt('SevenClosedTail.rooted_bound_split')}); to depth nine the search finds seventy-nine closed sets of nine that hold no Fano surface,
and every closed set of at most nine holds one of the ninety-eight ({V.stmt('ClosedNine.closed_holds_root')}), which moves the generic part to
<code>|s|¹⁰</code> ({V.stmt('SevenNine.coarse_loop_seven_nine_su2')}).</p>
<div class="chart"><h4>A closed set of nine, and the touching counts</h4><div class="cap">The closed sets of nine of the plane chosen in
section 1, read from <code>scratch_closed_tail/depth9_roots.json</code> (the search mirrored in Python; the Lean list is
<code>ClosedNine.rootsL</code>). Whether it holds one of the plane's Fano surfaces is recomputed here. The bars: for each root, the
number of plaquettes outside it on the links of the loop or the root, from the same file, against the Lean's bounds
(<code>touchRoot_le</code>, <code>touchN_le</code>).</div>
<div class="controls"><span>closed set of nine</span><span id="nb"></span></div>
<div class="grid2"><div><canvas id="cvT" style="display:block;width:100%;touch-action:none;cursor:grab;border-radius:8px" role="img" aria-label="A closed set of nine"></canvas></div>
<div><div id="touch"></div></div></div>
<div class="stats" id="st-tail"></div></div>
<div class="chart"><h4>Where the order-seven term dominates</h4><div class="cap">The bound of <code>SevenNine</code> for <code>SU(2)</code>:
the term <code>(s/2)⁷ · #(closed sets) · (1/2)¹⁴</code> against the remainder <code>K8·s⁸ + K9·s⁹ + K10·s¹⁰</code>, the constants as the
module's docstring gives them (<code>K8c 1 ≈ 798</code>, <code>K9n 1 ≈ 3.08·10⁵</code>, <code>K10n 1 ≈ 3.3·10¹⁸</code>, read from that
passage when this script runs), on a log scale; one closed set in the region. The crossing is where the order-seven term stops
dominating.</div><div id="dom"></div><div class="stats" id="st-dom"></div></div>
<div class="written">{secs}</div>
{stmt_list([
        ('SevenTree.abs_tilt_sub_term_le_tree', 'the order-`k` term with a remainder uniform in the volume, by the cluster induction.'),
        ('SevenOpt.card_closed_le', 'at most five closed sets of seven on a coarse loop in a region.'),
        ('SevenClosedTail.touchRoot_le', 'at most 80 plaquettes outside a Fano surface touch the loop or the surface.'),
        ('SevenNine.touchN_le', 'at most 94 outside a closed set of nine.'),
        ('SevenNine.rootsL_count', 'at most five roots of seven and eighteen of nine in a plane.'),
    ])}
</section>''')

    # -------------------------------------------------------------------------------------------- 6 · area letter
    body.append(f'''<section id="letter">
<h2>6 · The area letter</h2>
<p class="lede">The plaquette's letter is an angle: <code>letter = cos θ</code>, and against the block of norm <code>q</code> its curve trace
<code>2√q·letter</code> leaves the gap <code>(q + 1) − 2√q·letter = (√q − 1)² + 4√q·sin²(θ/2)</code>
({V.stmt('PlaquetteAngle.block_sub_curve_eq_cusp_add')}), at least <code>(√q − 1)²</code> at every coupling
({V.stmt('PlaquetteAngle.block_gap')}). A loop of <code>A</code> plaquettes with an area law carries the <b>area letter</b>
<code>(ℓ⁴)^A</code>. On the twist's sheet of <code>n × n</code> plaquettes, the vortex area law is exactly that letter with the tension
letter <code>e^(−ρa²/4)</code>: <code>VortexArea ⟺ Φ ≤ K · areaLetter(tensionLetter ρ a, n·n)</code>
({V.stmt('VortexLetter.vortexArea_iff_letter')}). That is a restatement: the bound for any letter is not proved.</p>
<div class="grid2">
<div class="chart"><h4>The gap of the letter against the block</h4><div class="cap"><code>(q + 1) − 2√q cos θ</code> split into the cusp
<code>(√q − 1)²</code> and <code>4√q sin²(θ/2)</code> (the flip fraction), against the angle of the letter; the dashed line is the cusp.</div>
<div class="controls"><div class="ctl"><label>q <b id="lqv"></b></label><input type="range" id="lq" min="2" max="23" step="1" value="5"></div></div>
<div id="gapq"></div></div>
<div class="chart"><h4>The twist's sheet and its area letter</h4><div class="cap">The cross-section <code>(i, time)</code> of side <code>n</code>:
<code>n²</code> plaquettes, each carrying the tension letter four times, <code>(e^(−ρa²/4))^(4n²) = e^(−ρ(an)²) = e^(−ρL²)</code>
(<code>tensionLetter_pow_four</code>, <code>exp_physSide_sq</code>). The tests of <code>scratch_vortex_letter/</code> found one letter per
plaquette, not four, on the sheet (the module's docstring).</div>
<div class="controls"><div class="ctl"><label>n <b id="lnv"></b></label><input type="range" id="ln" min="1" max="10" step="1" value="4"></div>
<div class="ctl"><label>ρa² <b id="lrv"></b></label><input type="range" id="lr" min="0.01" max="1" step="0.01" value="0.2"></div></div>
<div id="sheet"></div></div>
</div>
</section>''')

    # -------------------------------------------------------------------------------------------- the routes
    body.append(f'''<section id="routes">
<h2>The doors these modules feed</h2>
<p class="lede">The area law of coarse loops holds trivially at the unit half-step ({V.stmt('familyCoarseAreaAll_holds')}), so the class door
of the coarse loops asks <code>CoarseClassInput</code> alone (row R3′); the vortex area law is the area letter on the sheet (row R7); line B's
projected input is reduced to the operator form of the reference gap and the locality of the descent (row R3). Read from the theorems of the
Lean reading, as on <a href="cube.html">cube.html</a>.</p>
<div class="chart"><h4>The doors among these statements, read from the theorems of the Lean reading</h4><div class="cap">As on
cube.html: a box is a statement with its status as Lean's output gives it; a solid arrow is a theorem with a hypothesis headed by the source
and a conclusion headed by the target (hover for its name), blue when it concludes the terminal; purple with two heads, an <code>iff</code>;
dashed, the target's statement names the source.</div><div id="mapR"></div>
<div class="legend"><span style="color:var(--equiv)"><i></i>hypothesis</span><span style="color:var(--muted)"><i></i>predicate</span>
<span style="color:var(--sealed)"><i></i>proved</span><span style="color:var(--live)"><i></i>from a sorry</span><span style="color:var(--door)"><i class="ln"></i>door</span></div></div>
</section>''')

    # -------------------------------------------------------------------------------------------- 7 · codes
    body.append(f'''<section id="codes">
<h2>7 · The codes on the doubling cell</h2>
<p class="lede">Doubling the torus puts a cell of side two under every site. On the cell <code>(ℤ/2)^m</code>, the <code>ℤ/2</code> fields that are
even on every plaquette (the four corners add to zero) are exactly the affine functions <code>c + Σ ℓᵢ xᵢ</code>, the Reed–Muller code
<code>RM(1, m)</code> ({V.stmt('CellCode.plaqEven_iff_affine')}): on <code>2³</code> the Hamming code <code>[8, 4, 4]</code> of <code>E₈</code>
({V.stmt('CellCode.hamming_eq_cell')}), on <code>2⁴</code> the code <code>[16, 5, 8]</code> ({V.stmt('CellCode.weights_four')}). Doubling the cell
in one direction is Plotkin's <code>(u, u + v)</code> ({V.stmt('CellCode.doubling')}). Three Hamming blocks make the Golay code
<code>[24, 12, 8]</code> (Turyn: <code>(a + x, b + x, a + b + x)</code>, {V.stmt('GolayTuryn.turyn_eq_golay')}), the QR code mod 23. The code
sees the three classes at 23 as it sees any three bits ({V.stmt('GolayTuryn.classes_restrict_onto')}), so that reading says nothing about the
walk between them. The <code>E₈</code> code itself is on <a href="code.html">code.html</a>.</p>
<div class="grid2">
<div class="chart"><h4>The cell 2³ and a plaquette-even field</h4><div class="cap">The sites of the cube, in binary order
<code>x₀ + 2x₁ + 4x₂</code> (<code>CellCode.pos</code>); a filled vertex is a 1. The code is the span of <code>basisH</code> (read from
<code>GolayTuryn.lean</code>); a face is green when its four corners add to zero. Choose a word, or a word off the code.</div>
<div class="controls"><span id="hb"></span></div>
<canvas id="cvCell" style="display:block;width:100%;touch-action:none;cursor:grab;border-radius:8px" role="img" aria-label="The cell 2^3"></canvas>
<div class="stats" id="st-cell"></div></div>
<div class="chart"><h4>The cell 2⁴: two slices, Plotkin's doubling</h4><div class="cap">The sixteen sites of <code>2⁴</code>, the slice
<code>x₃ = 0</code> inside and <code>x₃ = 1</code> outside; the field <code>c + ℓ·x</code> of the buttons. On the two slices it is <code>u</code> and
<code>u + v</code> with <code>v = ℓ₃</code> constant (<code>doubling</code>); every nonconstant one has weight 8 (<code>weights_four</code>).</div>
<div class="controls"><span>ℓ</span><span id="lb"></span><span>c</span><span id="cb"></span></div>
<canvas id="cvTess" style="display:block;width:100%;touch-action:none;cursor:grab;border-radius:8px" role="img" aria-label="The cell 2^4"></canvas>
<div class="stats" id="st-tess"></div></div>
</div>
<div class="chart"><h4>Golay on three cells</h4><div class="cap">A word of Turyn's code, <code>(a + x, b + x, a + b + x)</code> with <code>a, b</code>
in the Hamming code of <code>basisH</code> and <code>x</code> in the second code of <code>basisHp</code>, drawn on three cells. The weight enumerator of
all <code>2¹²</code> words is computed here from the twelve generators (<code>gen</code>).</div>
<div class="controls"><div class="ctl"><label>a <b id="gav"></b></label><input type="range" id="ga" min="0" max="15" step="1" value="3"></div>
<div class="ctl"><label>b <b id="gbv"></b></label><input type="range" id="gb" min="0" max="15" step="1" value="5"></div>
<div class="ctl"><label>x <b id="gxv"></b></label><input type="range" id="gx" min="0" max="15" step="1" value="6"></div></div>
<div id="golay"></div><div class="stats" id="st-golay"></div></div>
</section>''')

    # -------------------------------------------------------------------------------------------- 8 · G2
    body.append(f'''<section id="g2">
<h2>8 · G₂, the automorphisms of the octonions, as a gauge group</h2>
<p class="lede">The octonions' table on the Fano lines <code>{{i, i + 1, i + 3}}</code> mod 7, <code>e_i e_(i+1) = e_(i+3)</code>
(<code>G2Group.epsZ</code>), and the three-form <code>φ(x, y, z) = Σ ε_abc x_a y_b z_c</code>. <code>G₂</code> is the real unitary <code>7 × 7</code>
matrices preserving <code>φ</code>; it is a simple gauge group with no centre ({V.stmt('G2Group.isSimpleG2')}, {V.stmt('G2Group.noCentreG2')}). At
<code>G₂</code> there are no 't Hooft flux sectors, so every vortex door there asks line A's start (fact F7). The derivations killing
<code>ℓ = e₆</code> are the Cartan subalgebra and the three long root planes, eight-dimensional with the roots of <code>A₂</code>
({V.stmt('G2Group.stab_ell')}): Baez's <code>SU(3)</code> as the automorphisms fixing a square root of <code>−1</code>, at the level of the Lie
algebra.</p>
<div class="grid2">
<div class="chart"><h4>Signed permutations in G₂ acting on the octonion Fano plane</h4><div class="cap">The signed permutation matrices that
preserve <code>φ</code> (the condition <code>Pres</code>), found here by checking all <code>7!·2⁷</code>: each moves the seven units
<code>e_i ↦ ±e_π(i)</code> and carries lines to lines with their orientations (arrows: <code>e_a e_b = e_c</code>). Step through them. A count
computed here, not a theorem of the module.</div>
<div class="controls"><button class="btn" id="g2next">next element</button><button class="btn" id="g2shift">i ↦ i + 1</button><button class="btn" id="g2dbl">i ↦ 2i</button><button class="btn" id="g2id">identity</button></div>
<div id="g2fano"></div><div class="stats" id="st-g2"></div></div>
<div class="chart"><h4>The roots of G₂ from its root matrices</h4><div class="cap">For each pair <code>E_r, F_r</code> of the module's integer
root matrices (read from <code>G2Group.lean</code>) the page computes <code>[H₁, E_r]</code>, <code>[H₂, E_r]</code> as multiples of <code>F_r</code>, and
draws the twelve roots <code>±α</code> with the metric of the trace form <code>−tr(H_i H_j)</code>. Filled: the long roots, the <code>A₂</code> of the
stabiliser of <code>ℓ</code>.</div>
<div id="g2roots"></div><div class="stats" id="st-roots"></div></div>
</div>
{stmt_list([
        ('G2Group.mem_lie_iff', 'its Lie algebra is the real skew matrices that are derivations of `φ`.'),
        ('G2Group.lie_eq', 'every element is a combination of the fourteen basis matrices.'),
        ('G2Group.torusStartG2_of_familyCentreHalves', 'at `G₂`, the vortex input with a no-flux half asks line A’s start.'),
    ])}
</section>''')

    # -------------------------------------------------------------------------------------------- 9 · line B
    body.append(f'''<section id="lineb">
<h2>9 · Line B: the projected input from the slab gap and the locality of the descent</h2>
<p class="lede">This is not part of the coarse loop. Line B asks the reference gap, the conditional input (B1) and the projected input (B2). The
cluster form of the reference gap carries a factor <code>θ^|X|</code> that grows faster than the tails of a conditional expectation fall, so
it cannot be carried through the descent; the operator form can (<code>θ = 1</code>). <code>ProjectedLocality</code> reduces B2 to two
statements: the reference gap in operator form along every axis ({V.stmt('ProjectedLocality.ReferenceSlabClusters')}), and the locality of the
descent ({V.stmt('ProjectedLocality.DescentLocal')}): the conditional expectations are within <code>K e^(−κr)</code> of observables on two sets at
<code>μ</code>-distance at least <code>d/2 − 2(M + r)</code>. With <code>r = d/8</code> the projected term decays at the rate
<code>min(Δ/4, κ/8)</code> ({V.stmt('ProjectedLocality.projectedDecay_of_slab')}); the door is
{V.stmt('ProjectedLocality.jointExistenceWithGap_of_slabLocality')}. None of the three inputs is proved.</p>
<div class="chart"><h4>The geometry of DescentLocal</h4><div class="cap">Two groups of insertions at physical distance <code>d</code>; their
supports grown by <code>M + r</code>; the axis that carries half the distance, and the separation <code>d/2 − 2(M + r)</code> left between the
grown supports. Right: the two terms of the bound with <code>r = d/8</code>, <code>e^(−Δ(d/4 − 2M))</code> and <code>e^(−κd/8)</code>,
against <code>d</code>.</div>
<div class="controls"><div class="ctl"><label>d <b id="bdv"></b></label><input type="range" id="bd" min="4" max="120" step="1" value="60"></div>
<div class="ctl"><label>M <b id="bmv"></b></label><input type="range" id="bm" min="0" max="10" step="0.5" value="3"></div>
<div class="ctl"><label>Δ <b id="bDv"></b></label><input type="range" id="bD" min="0.05" max="2" step="0.05" value="0.6"></div>
<div class="ctl"><label>κ <b id="bkv"></b></label><input type="range" id="bk" min="0.05" max="2" step="0.05" value="0.8"></div></div>
<div class="grid2"><div id="lbgeo"></div><div id="lbplot"></div></div><div class="stats" id="st-lb"></div></div>
</section>''')

    # -------------------------------------------------------------------------------------------- 10 · level 23
    body.append(f'''<section id="l23">
<h2>10 · The classes at 23: theta series, Wilton, CM reduction</h2>
<p class="lede">The class side at the Leech prime, its own section. The 2-isogeny walk on the three supersingular <code>j</code>'s mod 23 is a
theta series: <code>B₂(23) i j · units j</code> is the number of vectors of norm four in one of six explicit lattices of LMFDB's genus
<code>4.4.529.2.0</code> ({V.stmt('ThetaBrandt23.theta_brandt23')}), the units are the vectors of norm two, the 3-isogeny walk the norm-six
coefficient, and off the constants <code>B₃ = ±√5</code> ({V.stmt('ThetaBrandt23.B3_charpoly')}). Wilton's congruence
<code>Δ ≡ η(z) η(23z)</code> mod 23 holds for every coefficient ({V.stmt('Wilton23.tau_mod_23')}). The Hilbert class polynomial of
<code>−23</code> reduces mod 23 to <code>(X − 3)(X − 19)²</code>: the class group of <code>ℚ(√−23)</code> lands on the classes <code>j = 1728</code>
once and <code>j = 19</code> twice ({V.stmt('CMReduction23.H23_mod23_ssJ23')}). The lattice classes are drawn on
<a href="holonomy.html">holonomy.html</a>.</p>
<div class="grid2">
<div class="chart"><h4>The walk as theta coefficients</h4><div class="cap">For each pair of classes the lattice <code>latOf i j</code> (Gram
matrices read from <code>ThetaBrandt23.lean</code>); the page counts its vectors in <code>[−3, 3]⁴</code> (every vector of norm at most six lies
there, <code>box_of_len</code>) at the norms 2, 4, 6, against <code>units</code>, <code>B₂·units</code>, <code>B₃·units</code>.</div>
<div id="theta23"></div><div class="stats" id="st-theta"></div></div>
<div class="chart"><h4>The three classes, the walk, and the CM divisor</h4><div class="cap">The classes <code>j = 0, 1728, 19</code>
(<code>ssJ23</code>), the 2-isogeny walk <code>B₂(23)</code> (arrows with their multiplicities), and the CM divisor <code>(0, 1, 2)</code>
(<code>cmMult</code>): where the three CM curves of <code>ℚ(√−23)</code> reduce.</div>
<div id="graph23"></div><div class="stats" id="st-cm"></div></div>
</div>
<div class="chart"><h4>Wilton's congruence, computed</h4><div class="cap"><code>τ(n)</code>, the coefficients of
<code>q ∏ (1 − qᵐ)²⁴</code>, and <code>a_n</code>, those of <code>q ∏ (1 − qᵐ)(1 − q²³ᵐ)</code>, both mod 23 (computed here from the products), with
the Lean's lists <code>tau_lmfdb</code> and <code>etaEta_lmfdb</code> (read from the reading) for <code>n ≤ 30</code>.</div>
<div id="wilton"></div><div class="stats" id="st-wilton"></div></div>
</section>''')

    # -------------------------------------------------------------------------------------------- plan, modules, not
    body.append(f'''<section id="plan">
<h2>The plan's rows, as written</h2>
<p class="lede">Row R3′ of "Routes to the terminal", which carries the coarse loop's record; row R3 (line B) and row B2.</p>
<h3>Row R3′</h3>{rowk('Routes to the terminal', 'R3′')}
<h3>Row R3</h3>{rowk('Routes to the terminal', 'R3')}
<h3>Row B2</h3>{rowk('The attack', 'B2')}
</section>''')
    rows = []
    for sec, mods in MODULES:
        for m in mods:
            names = L['by_module'].get('YMGap.' + m, [])
            rows.append(f'<tr><td><code>{m}</code></td><td>{V.inline(V.module_title(m))}</td><td><a href="#{sec}">{sec}</a></td>'
                        f'<td class="n">{len(names)}</td><td class="n">{sum(1 for n in names if T[n]["reaches_sorry"])}</td></tr>')
    body.append('<section id="modules"><h2>Every module on this page</h2><p class="lede">The first heading of each module\'s docstring, '
                'as written, the section that draws it, and its theorems in the Lean reading.</p><div class="tbl"><table><thead><tr>'
                '<th>module</th><th>its title, as written</th><th>section</th><th>theorems</th><th>from a sorry</th></tr></thead><tbody>'
                + ''.join(rows) + '</tbody></table></div></section>')
    nots, none = [], []
    for _, mods in MODULES:
        for m in mods:
            ps = CV.limits_of(m)
            if not ps:
                none.append(m)
            for d in ps:
                nots.append(f'<details class="wr"><summary><code>YMGap/{m}.lean</code>: {d["h"]}</summary>{d["html"]}</details>')
    body.append(f'''<section id="not">
<h2>What is not here</h2>
<div class="open-note"><b>Strong coupling, one half-step, no limit.</b> The order-seven expansion is in the Haar kinetic law (zero temporal
coupling) at small <code>|s|</code>, for the half-step by <code>1 + i + j</code>; no infinite-volume limit is stated, nothing reaches the family's
coupling, and the area law of coarse loops on their lattice (<code>FamilyCoarseArea</code> for a nontrivial half-step) and
<code>CoarseClassInput</code> are open. The Fano lines are defined from the planes, not seen by the geometry of the surface. The codes, <code>G₂</code>
and the classes at 23 are not joined to the transfer step of their theory. Line B's three inputs are open. Nothing here is a step on the
<code>sorry</code>.</div>
<div class="written">{"".join(nots)}</div>
<p class="note">Modules whose docstring has no such passage: {", ".join("<code>" + m + "</code>" for m in none) or "none"}.</p>
</section>''')

    # the constants of SevenNine, read from its docstring ("The constants")
    consts = {}
    for d in V.module_doc('SevenNine'):
        if d['plain'].startswith('The constants'):
            for k, pat in (('K8', r'K8c 1 ≈ ([\d.]+)'), ('K9', r'K9n 1 = [^≈]*≈ ([\d.]+) · 10([⁰¹²³⁴⁵⁶⁷⁸⁹]+)'),
                           ('K10', r'K10n 1 ≈ ([\d.]+) · 10([⁰¹²³⁴⁵⁶⁷⁸⁹]+)')):
                m = re.search(pat, d['text'])
                if m:
                    sup = str.maketrans('⁰¹²³⁴⁵⁶⁷⁸⁹', '0123456789')
                    consts[k] = float(m.group(1)) * (10 ** int(m.group(2).translate(sup)) if m.lastindex > 1 else 1)
    blob = {'runs': runs, 'data': data, 'lean': lean_nums, 'mapR': {'nodes': nodesR, 'edges': edgesR}, 'consts': consts}
    anchors = [('top', 'Order seven'), ('loop', '1 · The loop'), ('fano', '2 · Fano'), ('closed', '3 · Closed sets'),
               ('term', '4 · The term'), ('tail', '5 · The tail'), ('letter', '6 · Area letter'), ('routes', 'Doors'),
               ('codes', '7 · Codes'), ('g2', '8 · G₂'), ('lineb', '9 · Line B'), ('l23', '10 · At 23'), ('plan', 'Plan rows'),
               ('modules', 'Modules'), ('not', 'What is not here')]
    foot = CV.footer_here('The shapes are computed in the browser (float64; the codes and the counts exactly) from the definitions named '
                          'beside them, read from the Lean source or from Lean\'s #eval output when the script runs, or are models '
                          'chosen with sliders and called that: pictures, not receipts and not statuses.')
    V.write('seven.html', V.page('seven.html', 'ym_gap · the coarse loop and order seven', anchors, '\n'.join(body), foot, blob,
                                 COMMON + SCRIPT))
    print('runs: ' + ', '.join(f'{k} {"read" if v else "MISSING"}' for k, v in runs.items()) + '; Lean lists: '
          + ', '.join(f'{k} {"read" if v else "MISSING"}' for k, v in lean_nums.items()) + f'; constants {sorted(consts)}; '
          f'H23 at 0, 1728 agree with the Lean: {[v["agree"] for v in data["H23eval"].values()]}; doors map {len(nodesR)} nodes, '
          f'{len(edgesR)} arrows')


# the common drawing code of cube.html: the helpers, the canvas renderer and the routes map
COMMON = CV.COMMON_JS + '\n'

SCRIPT = r'''
// ------------------------------------------------------------------------------------------- the data of the runs
const R = D.runs, DA = D.data;
const PLANE = [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]];
const e4 = m => [0, 1, 2, 3].map(i => i === m ? 1 : 0), add4 = (a, b) => a.map((v, i) => v + b[i]);
const P4 = x => [x[0] - 0.5 * x[3], x[1] - 0.38 * x[3], x[2] + 0.55 * x[3]];   // ℤ⁴ drawn in 3D: the fourth axis slanted
const lkey = (x, m) => x.join(',') + '|' + m;
const faceLinks = f => { const [m, n] = PLANE[f[1]], x = f[0]; return [[x, m], [add4(x, e4(m)), n], [add4(x, e4(n)), m], [x, n]]; };
const faceWord = f => { const [m, n] = PLANE[f[1]], x = f[0]; return [[lkey(x, m), 1], [lkey(add4(x, e4(m)), n), 1], [lkey(add4(x, e4(n)), m), -1], [lkey(x, n), -1]]; };
const loopWord = k => R.loops[k].map(r => [lkey(r[0], r[1]), r[2]]);
const fkey = f => f[0].join(',') + '/' + f[1];
// the Fano labelling of CoarseFano / ClosedSeven: the later of the two plaquettes of the doubled plane is the extra point 0
function labelsOf(k, Lst){ const lab = []; let seen = false; Lst.forEach(f => { if (f[1] === DA.dbl[k] && seen) lab.push(0); else { if (f[1] === DA.dbl[k]) seen = true; lab.push(DA.label[f[1]]); } }); return lab; }
function linesOf(k, Lst){ // triLines and matchLines, from the planes
  const lab = labelsOf(k, Lst), isX = i => lab[i] === 0, on = (c, m) => PLANE[c][0] === m || PLANE[c][1] === m, out = [];
  for (let m = 0; m < 4; m++) out.push(Lst.map((f, i) => i).filter(i => !isX(i) && !on(Lst[i][1], m)));
  [[0, 5], [1, 4], [2, 3]].forEach(([a, b]) => out.push(Lst.map((f, i) => i).filter(i => isX(i) || Lst[i][1] === a || Lst[i][1] === b)));
  return {lab, lines: out}; }
const sortKey = L => L.slice().sort((a, b) => a - b).join(',');
const fanoOk = (k, Lst) => { const {lab, lines} = linesOf(k, Lst), mine = lines.map(L => sortKey(L.map(i => lab[i]))).sort(), th = DA.thesisFano.map(sortKey).sort(); return mine.join(';') === th.join(';') && new Set(lab).size === 7; };
const vec4 = c => PLANE[c].reduce((s, m) => s | (1 << m), 0);
const bits4 = v => [0, 1, 2, 3].map(m => (v >> m) & 1).join('');
let kSel = 0, sSel = 0, labMode = 'thesis', lineSel = -1, nineSel = 0;
const curSet = () => R.sevens[kSel][sSel];
const FCOL = ['--ink', '--c1', '--c2', '--c3', '--c4', '--c5', '--c6'];
function isClosed(k, Lst){ const A = new Set(R.loops[k].map(r => lkey(r[0], r[1]))), cnt = {};
  Lst.forEach(f => faceLinks(f).forEach(([x, m]) => { const kk = lkey(x, m); cnt[kk] = (cnt[kk] || 0) + 1; }));
  for (const a of A) if (!cnt[a]) return false; for (const kk in cnt) if (!A.has(kk) && cnt[kk] < 2) return false; return true; }
function sphereCheck(k, Lst){ const all = R.loops[k].map(r => lkey(r[0], r[1])); Lst.forEach(f => faceLinks(f).forEach(([x, m]) => all.push(lkey(x, m))));
  const cnt = {}; all.forEach(u => { cnt[u] = (cnt[u] || 0) + 1; }); const E = Object.keys(cnt), V = new Set();
  E.forEach(u => { const [xs, m] = u.split('|'), x = xs.split(',').map(Number); V.add(x.join(',')); V.add(add4(x, e4(+m)).join(',')); });
  return {two: E.every(u => cnt[u] === 2), E: E.length, V: V.size, F: Lst.length + 1, chi: V.size - E.length + Lst.length + 1}; }

// ------------------------------------------------------------------------------------- 1 · the loop in 3D, Fano
let SL = null, ST = null, SS = null;
function centre(k){ const pts = R.loops[k].map(r => P4(r[0])); const c = [0, 1, 2].map(i => pts.reduce((s, p) => s + p[i], 0) / pts.length); return p => [p[0] - c[0], p[1] - c[1], p[2] - c[2]]; }
function quadOf(f, cen){ const [m, n] = PLANE[f[1]], x = f[0]; return [x, add4(x, e4(m)), add4(add4(x, e4(m)), e4(n)), add4(x, e4(n))].map(v => cen(P4(v))); }
function loopItems(items, k, cen, hot, faded){ const ink = cssRGB('--ink'), red = cssRGB('--open'), mu = cssRGB('--muted');
  R.loops[k].forEach(r => { const a = cen(P4(r[0])), b = cen(P4(add4(r[0], e4(r[1])))), kk = lkey(r[0], r[1]), h = hot && hot.has(kk), fd = faded && faded.has(kk);
    const [s, t] = r[2] > 0 ? [a, b] : [b, a]; items.push({t: 'l', p: [s, t], c: h ? red : fd ? mu : ink, w: h ? 4.5 : 3, a: fd ? 0.35 : 1, lift: 0.1}); if (!fd) arrowHead(items, s, t, [0.2, 0.3, 0.9], h ? red : ink, 0.6, 2.2); }); }
function faceItems(items, k, Lst, cen, alpha, hiLine){ const {lab, lines} = linesOf(k, Lst);
  Lst.forEach((f, i) => { const Q = quadOf(f, cen), col = cssRGB(FCOL[lab[i]]), on = hiLine >= 0 && lines[hiLine].includes(i), a = hiLine >= 0 ? (on ? 0.85 : 0.12) : alpha;
    items.push({t: 'f', p: [Q[0], Q[1], Q[2]], c: col, a, e: 0.5}, {t: 'f', p: [Q[0], Q[2], Q[3]], c: col, a, e: 0.5});
    const m = [0, 1, 2].map(j => (Q[0][j] + Q[2][j]) / 2); items.push({t: 's', p: m, s: String(labMode === 'thesis' ? lab[i] : labMode === 'planes' ? (lab[i] === 0 ? 'extra' : PLANE[f[1]].join('')) : (lab[i] === 0 ? '1111' : bits4(vec4(f[1])))), c: cssRGB('--ink'), size: 11}); }); }
function drawL(){
  btns('kb', [0, 1, 2, 3, 4, 5], kSel, v => { kSel = v; sSel = 0; nineSel = 0; lineSel = -1; drawAllK(); }, v => PLANE[v].join(''));
  btns('sb', R.sevens[kSel].map((x, i) => i), sSel, v => { sSel = v; lineSel = -1; drawAllK(); }, v => String(v + 1) + (R.surface && sortKey0(R.sevens[kSel][v]) === sortKey0(R.surface[kSel]) ? ' (surface)' : ''));
  btns('labb', ['thesis', 'planes', '𝔽₂⁴ words'], labMode === 'bits' ? '𝔽₂⁴ words' : labMode, v => { labMode = v === '𝔽₂⁴ words' ? 'bits' : v; drawL(); });
  const cen = centre(kSel), items = []; loopItems(items, kSel, cen); faceItems(items, kSel, curSet(), cen, 0.55, lineSel); SL.render(items);
  drawFano(); const sc = sphereCheck(kSel, curSet());
  $('st-loop').innerHTML = stat(String(R.loops[kSel].length), 'links of the loop') + stat(String(curSet().length), 'plaquettes of the set') + stat(isClosed(kSel, curSet()) ? 'yes' : 'NO', 'closed on the loop (recomputed)')
    + stat(fanoOk(kSel, curSet()) ? 'yes' : 'NO', 'its lines, labelled, are thesisFano') + stat('V − E + F = ' + sc.V + ' − ' + sc.E + ' + ' + sc.F + ' = ' + sc.chi, 'with the loop: a sphere (closedSeven_sphere)');
}
const sortKey0 = Lst => Lst.map(fkey).sort().join(';');
// the Fano plane: centre the extra point 0, the circle a line not through it
function fanoLayout(lines, c){ const circ = lines.find(L => !L.includes(c)), pos = {}; pos[c] = [0, 0];
  circ.forEach((m, i) => { const med = lines.find(L => L.includes(c) && L.includes(m)), v = med.find(p => p !== c && p !== m), a = -Math.PI / 2 + i * 2 * Math.PI / 3 + Math.PI;
    pos[v] = [Math.cos(a + Math.PI), Math.sin(a + Math.PI)]; });
  circ.forEach(m => { const med = lines.find(L => L.includes(c) && L.includes(m)), v = med.find(p => p !== c && p !== m), o = circ.filter(x => x !== m).map(x => lines.find(L => L.includes(c) && L.includes(x)).find(p => p !== c && p !== x));
    pos[m] = [(pos[o[0]][0] + pos[o[1]][0]) / 2, (pos[o[0]][1] + pos[o[1]][1]) / 2]; });
  return {pos, circ}; }
function fanoSVG(lines, c, labelOf, colOf, hi, onClick, W = 380){ const {pos, circ} = fanoLayout(lines, c), s0 = W * 0.36, X = p => W / 2 + s0 * p[0], Yp = p => W / 2 + 8 + s0 * p[1];
  let g = '';
  lines.forEach((L, i) => { const hl = i === hi, col = hl ? 'var(--open)' : 'var(--muted)', w = hl ? 3.5 : 1.6;
    if (L === circ){ g += `<circle cx="${X([0, 0])}" cy="${Yp([0, 0])}" r="${s0 * 0.5}" fill="none" stroke="${col}" stroke-width="${w}" data-l="${i}" style="cursor:pointer"/>`; return; }
    const ps = L.map(p => pos[p]); let best = [0, 1], bd = 0; for (let a = 0; a < 3; a++) for (let b = a + 1; b < 3; b++){ const d = Math.hypot(ps[a][0] - ps[b][0], ps[a][1] - ps[b][1]); if (d > bd){ bd = d; best = [a, b]; } }
    g += `<line x1="${X(ps[best[0]])}" y1="${Yp(ps[best[0]])}" x2="${X(ps[best[1]])}" y2="${Yp(ps[best[1]])}" stroke="${col}" stroke-width="${w}" data-l="${i}" style="cursor:pointer"/>`;
    g += `<line x1="${X(ps[best[0]])}" y1="${Yp(ps[best[0]])}" x2="${X(ps[best[1]])}" y2="${Yp(ps[best[1]])}" stroke="transparent" stroke-width="12" data-l="${i}" style="cursor:pointer"/>`; });
  Object.keys(pos).forEach(p => { const q = pos[p]; g += `<circle cx="${X(q)}" cy="${Yp(q)}" r="15" fill="${colOf(+p)}" stroke="var(--panel)" stroke-width="2"/><text x="${X(q)}" y="${Yp(q) + 4}" text-anchor="middle" style="font-size:10.5px;fill:var(--panel);font-weight:650">${esc(labelOf(+p))}</text>`; });
  return `<svg class="pic" viewBox="0 0 ${W} ${W + 16}" role="img" aria-label="The Fano plane">${g}</svg>`; }
function drawFano(){
  const Lst = curSet(), {lab, lines} = linesOf(kSel, Lst), th = lines.map(L => L.map(i => lab[i]));
  const planeOfLab = {}; Lst.forEach((f, i) => { planeOfLab[lab[i]] = lab[i] === 0 ? 'extra' : PLANE[f[1]].join(''); });
  const bitsOfLab = {}; Lst.forEach((f, i) => { bitsOfLab[lab[i]] = lab[i] === 0 ? '1111' : bits4(vec4(f[1])); });
  const labelOf = p => labMode === 'thesis' ? String(p) : labMode === 'planes' ? planeOfLab[p] : bitsOfLab[p];
  $('fanoL').innerHTML = fanoSVG(th, 0, labelOf, p => 'var(' + FCOL[p] + ')', lineSel);
  $('fanoL').querySelectorAll('[data-l]').forEach(el => el.addEventListener('click', () => { const i = +el.getAttribute('data-l'); lineSel = lineSel === i ? -1 : i; drawL(); }));
  const sumBits = L => L.reduce((s, p) => s ^ parseInt(bitsOfLab[p].split('').reverse().join(''), 2), 0);
  $('fano-text').textContent = th.map((L, i) => `line ${i + 1}: ${L.map(labelOf).join(', ')}${i < 4 ? '  (a triangle: a 3D sublattice)' : '  (the extra point and two complementary planes)'}; words add to ${bits4(sumBits(L))}`).join('\n')
    + `\nthe thesis's lines (E8Names.thesisFano): ${DA.thesisFano.map(L => '{' + L.join(',') + '}').join(' ')}`;
}
// the two areas of a coarse plaquette (PlaquetteAngle): HalfBlock.mul, side, wedge, latticeArea
const qmul = (a, x) => [a[0] * x[0] - a[1] * x[1] - a[2] * x[2] - a[3] * x[3], a[0] * x[1] + a[1] * x[0] + a[2] * x[3] - a[3] * x[2], a[0] * x[2] - a[1] * x[3] + a[2] * x[0] + a[3] * x[1], a[0] * x[3] + a[1] * x[2] - a[2] * x[1] + a[3] * x[0]];
const sideQ = (a, n, m) => { let v = e4(m); for (let i = 0; i < n; i++) v = qmul(a, v); return v; };
const wedgeQ = (u, v, c) => u[PLANE[c][0]] * v[PLANE[c][1]] - u[PLANE[c][1]] * v[PLANE[c][0]];
const latticeArea = (a, n, k) => [0, 1, 2, 3, 4, 5].reduce((s, c) => s + Math.abs(wedgeQ(sideQ(a, n, PLANE[k][0]), sideQ(a, n, PLANE[k][1]), c)), 0);
let aQ = [1, 1, 1, 0];
function drawAreas(){
  $('aqb').innerHTML = [0, 1, 2, 3].map(i => `<button class="btn" data-q="${i}" data-d="-1">−</button><b class="mono"> ${'1ijk'[i]}:${aQ[i]} </b><button class="btn" data-q="${i}" data-d="1">+</button>`).join(' ');
  $('aqb').querySelectorAll('button').forEach(b => b.addEventListener('click', () => { const i = +b.dataset.q; aQ[i] = Math.max(-3, Math.min(3, aQ[i] + +b.dataset.d)); drawAreas(); }));
  const n = +$('an').value, k = +$('ak').value; $('aqv').textContent = aQ.join(', '); $('anv').textContent = n; $('akv').textContent = k + ' (' + PLANE[k].join('') + ')';
  const u = sideQ(aQ, n, PLANE[k][0]), v = sideQ(aQ, n, PLANE[k][1]), w = [0, 1, 2, 3, 4, 5].map(c => wedgeQ(u, v, c)), Nq = aQ.reduce((s, x) => s + x * x, 0);
  const la = w.reduce((s, x) => s + Math.abs(x), 0), sq = w.reduce((s, x) => s + x * x, 0);
  bars($('areas'), {w: 560, h: 240, y: {max: Math.max(2, ...w.map(Math.abs)) * 1.15, label: '|projected area|'}, cats: w.map((x, c) => ({label: 'plane ' + PLANE[c].join(''), bars: [{v: Math.abs(x), color: x >= 0 ? C(1) : C(2), text: String(x)}]})), b: 46});
  let tab = 'not read'; if (D.lean.area && D.lean.area.length){ tab = D.lean.area.every(([q, vals]) => vals.every((val, kk) => latticeArea(q, 1, kk) === val)) ? 'agree' : 'DISAGREE'; }
  $('st-area').innerHTML = stat(String(la), 'lattice area (sum of |w|)') + stat(String(sq) + ' = ' + Nq + (n > 1 ? '^' + 2 * n : '²'), 'sum of squares = N(a)^(2n) (Lagrange)') + stat(fmt(Math.sqrt(sq), 4), 'Euclidean area N(a)ⁿ')
    + stat([0, 1, 2, 3, 4, 5].map(kk => latticeArea(aQ, n, kk)).join(', '), 'lattice area in the six planes') + stat(tab, 'latticeArea_table, recomputed');
}

// ---------------------------------------------------------------------------------- 3 · the table of closed sets
function drawClosedTable(){
  let rows = '', all = 0, closed = 0, fano = 0, sph = 0;
  R.sevens.forEach((P, k) => P.forEach((Lst, i) => { all++; const c = isClosed(k, Lst), f = fanoOk(k, Lst), s = sphereCheck(k, Lst); closed += c; fano += f; sph += s.two && s.chi === 2;
    rows += `<tr><td class="n">${PLANE[k].join('')}</td><td class="n">${i + 1}</td><td class="n">${Lst.map(f2 => PLANE[f2[1]].join('')).join(' ')}</td><td>${c ? 'closed' : 'NO'}</td><td>${f ? 'Fano' : 'NO'}</td><td class="n">${s.V} − ${s.E} + ${s.F} = ${s.chi}</td><td>${R.surface && sortKey0(Lst) === sortKey0(R.surface[k]) ? 'CoarseLoopPairs.surface' : ''}</td></tr>`; }));
  $('closed-table').innerHTML = `<table><thead><tr><th>plane</th><th>set</th><th>planes of its plaquettes</th><th>closed</th><th>lines</th><th>V − E + F</th><th></th></tr></thead><tbody>${rows}</tbody></table>`;
  const cl = D.lean.closedLen, mine = R.sevens.map(P => P.length);
  $('st-closed').innerHTML = stat(String(all), 'closed sets of seven in the file') + stat(mine.join(', '), 'by plane') + stat(cl ? (cl.join(',') === mine.join(',') ? 'agree' : 'DISAGREE') : 'not read', 'with closedSeven_length')
    + stat(closed + ' / ' + fano + ' / ' + sph, 'closed / Fano / sphere, recomputed');
}

// --------------------------------------------------------------------- 4 · orientations and the run on the sphere
let flips = [0, 0, 0, 0, 0, 0, 0, 0];
const words8 = () => curSet().map(faceWord).concat([loopWord(kSel)]);
const orientW = (w, f) => f ? w.slice().reverse().map(([k, s]) => [k, -s]) : w;
function nets(fl){ const n = {}; words8().forEach((w, i) => orientW(w, fl[i]).forEach(([k, s]) => { n[k] = (n[k] || 0) + s; })); return n; }
function orientStats(){ let cons = 0, killed = 0, cs = []; for (let m = 0; m < 256; m++){ const fl = [0, 1, 2, 3, 4, 5, 6, 7].map(i => (m >> i) & 1), n = nets(fl); if (Object.values(n).every(v => v === 0)){ cons++; cs.push(fl); } else if (Object.values(n).some(v => Math.abs(v) === 2)) killed++; } return {cons, killed, cs}; }
function drawS(){
  $('flipw').innerHTML = flips.map((f, i) => `<button class="btn${f ? ' on' : ''}" data-i="${i}">${i < 7 ? 'p' + (i + 1) : 'loop'}</button>`).join(' ');
  $('flipw').querySelectorAll('button').forEach(b => b.addEventListener('click', () => { const i = +b.dataset.i; flips[i] = 1 - flips[i]; drawS(); }));
  const n = nets(flips), bad = new Set(Object.keys(n).filter(k => n[k] !== 0)), cen = centre(kSel), items = [], ink = cssRGB('--ink'), red = cssRGB('--open');
  // plaquettes with their oriented boundaries
  curSet().forEach((f, i) => { const Q = quadOf(f, cen), lab = labelsOf(kSel, curSet()), col = cssRGB(FCOL[lab[i]]); items.push({t: 'f', p: [Q[0], Q[1], Q[2]], c: col, a: 0.3, e: 0}, {t: 'f', p: [Q[0], Q[2], Q[3]], c: col, a: 0.3, e: 0});
    const ord = flips[i] ? [0, 3, 2, 1] : [0, 1, 2, 3], nv = nrm3(cross3(sub3(Q[1], Q[0]), sub3(Q[3], Q[0]))), lk = faceLinks(f).map(([x, m]) => lkey(x, m));
    for (let j = 0; j < 4; j++){ const a = Q[ord[j]], b = Q[ord[(j + 1) % 4]], mid = [0, 1, 2].map(t => (Q[0][t] + Q[2][t]) / 2), sh = v => v.map((x, t) => x + (mid[t] - x) * 0.18);
      const edgeIdx = flips[i] ? [3, 2, 1, 0][j] : j, kk = lk[edgeIdx], cc = bad.has(kk) ? red : col; items.push({t: 'l', p: [sh(a), sh(b)], c: cc, w: bad.has(kk) ? 3 : 1.8, lift: 0.05}); arrowHead(items, sh(a), sh(b), nv, cc, 0.6, 1.6); } });
  loopItems(items, kSel, cen, bad); SS.render(items);
  const st = orientStats(), consNow = bad.size === 0;
  $('st-orient').innerHTML = stat(consNow ? 'consistent' : bad.size + ' links with net ±2', 'this orientation') + stat(String(st.cons), 'consistent orientations of 256') + stat(String(st.killed), 'with a link of net ±2 (killed when ω² ≠ 1)')
    + stat(st.cs.length === 2 && st.cs[0].every((v, i) => v === 1 - st.cs[1][i]) ? 'yes' : 'no', 'the two consistent ones are complements (sphere_orients)');
  drawNets(); resetRun();
}
// the run: SphereCerts.autoStep, recomputed — a fusion when the link lies on two words, a splitting when twice on one
let runW = [], runSteps = [], runDone = new Set(), runCur = null, runTimer = null;
function consistentFlips(){ for (let m = 0; m < 256; m++){ const fl = [0, 1, 2, 3, 4, 5, 6, 7].map(i => (m >> i) & 1); if (Object.values(nets(fl)).every(v => v === 0)) return fl; } return null; }
const linkName = {}; let linkCount = 0;
function nameOf(k){ if (!(k in linkName)) linkName[k] = 'L' + (++linkCount); return linkName[k]; }
function resetRun(){ if (runTimer){ clearInterval(runTimer); runTimer = null; } const fl = consistentFlips(); runSteps = []; runDone = new Set(); runCur = null;
  Object.keys(linkName).forEach(k => delete linkName[k]); linkCount = 0;
  runW = fl ? words8().map((w, i) => orientW(w, fl[i])) : []; runW.forEach(w => w.forEach(([k]) => nameOf(k))); showRun(); }
function runStep(){
  const W = runW, idx = W.findIndex(w => w.length); if (idx < 0) return false;
  const e = W[idx][0][0]; const occ = []; W.forEach((w, i) => w.forEach(([k, s], j) => { if (k === e) occ.push([i, j, s]); }));
  if (occ.length !== 2 || occ[0][2] === occ[1][2]){ runSteps.push('link ' + nameOf(e) + ' is not used once each way: stop'); return false; }
  const P = occ.find(o => o[2] > 0), M = occ.find(o => o[2] < 0);
  if (P[0] !== M[0]){ const w1 = W[P[0]], w2 = W[M[0]], A = w1.slice(0, P[1]), B = w1.slice(P[1] + 1), Cc = w2.slice(0, M[1]), Dd = w2.slice(M[1] + 1);
    const nw = B.concat(A, Dd, Cc), keep = W.filter((w, i) => i !== P[0] && i !== M[0]); runW = keep.concat([nw]);
    runSteps.push(`fusion along ${nameOf(e)}: words ${P[0] + 1} and ${M[0] + 1} join into one of ${nw.length} links  (× 1/d)`); }
  else { const w = W[P[0]], rot = w.slice(P[1]).concat(w.slice(0, P[1])), j = rot.findIndex(([k, s]) => k === e && s < 0), Bw = rot.slice(1, j), Cw = rot.slice(j + 1);
    const keep = W.filter((x, i) => i !== P[0]); runW = keep.concat([Cw, Bw]);
    runSteps.push(`splitting of word ${P[0] + 1} at ${nameOf(e)} (after a rotation): words of ${Cw.length} and ${Bw.length} links  (× 1/d)`); }
  runDone.add(e); runCur = e; return true; }
function showRun(){ const lines = runW.map((w, i) => `word ${i + 1}: ` + (w.length ? w.map(([k, s]) => nameOf(k) + (s > 0 ? '⁺' : '⁻')).join(' ') : '∅ (tr 1 = d)'));
  $('run-text').textContent = (runSteps.length ? runSteps.slice(-4).join('\n') + '\n\n' : '') + lines.join('\n');
  const empties = runW.filter(w => !w.length).length, finished = runW.every(w => !w.length), sc = sphereCheck(kSel, curSet());
  $('st-run').innerHTML = stat(String(runDone.size), 'links integrated') + stat(String(runW.length), 'words now') + stat(finished ? String(empties) : '—', 'empty words at the end')
    + stat(finished ? 'd^(' + (empties - runDone.size) + ')' : '—', 'value (1/d)^links · d^empties') + stat(finished ? (empties - runDone.size === -6 && empties === sc.V ? 'yes' : 'NO') : '—', 'six more links than empty words; empties = V');
  const cen = centre(kSel), items = [], mu = cssRGB('--muted'); curSet().forEach((f, i) => { const Q = quadOf(f, cen), lab = labelsOf(kSel, curSet()), col = cssRGB(FCOL[lab[i]]); items.push({t: 'f', p: [Q[0], Q[1], Q[2]], c: col, a: 0.22, e: 0}, {t: 'f', p: [Q[0], Q[2], Q[3]], c: col, a: 0.22, e: 0});
    faceLinks(f).forEach(([x, m]) => { const kk = lkey(x, m), a = cen(P4(x)), b = cen(P4(add4(x, e4(m)))); items.push({t: 'l', p: [a, b], c: kk === runCur ? cssRGB('--open') : runDone.has(kk) ? mu : cssRGB('--ink'), w: kk === runCur ? 5 : runDone.has(kk) ? 1 : 2, a: runDone.has(kk) && kk !== runCur ? 0.35 : 1, lift: 0.05}); }); });
  loopItems(items, kSel, cen, runCur ? new Set([runCur]) : null, runDone); SS.render(items); }
function drawNets(){ const N = +$('cn').value; $('cnv').textContent = N; const w = Math.cos(2 * Math.PI / N), killedSq = N > 2;
  let c0 = 0, c2 = 0; for (let m = 0; m < 256; m++){ const fl = [0, 1, 2, 3, 4, 5, 6, 7].map(i => (m >> i) & 1), mx = Math.max(...Object.values(nets(fl)).map(Math.abs)); if (mx === 0) c0++; else c2++; }
  bars($('nets'), {w: 560, h: 230, y: {max: 280, label: 'orientations', ticks: [0, 64, 128, 192, 256]}, cats: [{label: 'largest net 0\n(consistent)', bars: [{v: c0, color: C(3)}]}, {label: 'largest net 2\n' + (killedSq ? 'killed: ω² ≠ 1' : 'kept: ω² = 1 (SU(2))'), bars: [{v: c2, color: killedSq ? C(2) : C(1)}]}], b: 52}); }
function drawCoef(){ const pts = [], pu = []; for (let N = 2; N <= 10; N++){ pts.push([N, Math.log10(2 * Math.pow(1 / (2 * N), 8) * Math.pow(1 / N, 6)), 'SU(N ≥ 3), U(N): c = 2(1/(2N))⁸(1/N)⁶']); }
  plot($('coef'), {w: 560, h: 260, x: {min: 1.5, max: 10.5, label: 'N', ticks: [2, 3, 4, 5, 6, 7, 8, 9, 10]}, y: {min: -26, max: -2, label: 'log₁₀ c'}, series: [{pts, line: true, color: C(1), r: 3}], marks: [{x: 2, y: Math.log10(Math.pow(0.5, 14)), label: 'SU(2): (1/2)¹⁴', color: C(2)}]}); }

// --------------------------------------------------------------------------------------------- 5 · the tail
function drawT(){ const nines = R.nines ? R.nines[kSel] : [];
  btns('nb', nines.map((x, i) => i), Math.min(nineSel, nines.length - 1), v => { nineSel = v; drawT(); }, v => String(v + 1));
  if (!nines.length){ $('st-tail').innerHTML = '<p class="note">depth9_roots.json was not read.</p>'; return; }
  const N9 = nines[Math.min(nineSel, nines.length - 1)], cen = centre(kSel), items = [], keys = new Set(N9.map(fkey)); loopItems(items, kSel, cen);
  N9.forEach(f => { const Q = quadOf(f, cen), col = cssRGB('--c4'); items.push({t: 'f', p: [Q[0], Q[1], Q[2]], c: col, a: 0.5, e: 0.6}, {t: 'f', p: [Q[0], Q[2], Q[3]], c: col, a: 0.5, e: 0.6}); });
  ST.render(items);
  const holds = R.sevens[kSel].some(L => L.every(f => keys.has(fkey(f))));
  const t7 = R.touch7[kSel], t9 = R.touch9[kSel], cats = t7.map((v, i) => ({label: '7·' + (i + 1), bars: [{v, color: C(1)}]})).concat(t9.map((v, i) => ({label: i % 3 === 0 ? '9·' + (i + 1) : '', bars: [{v, color: C(4), tip: 'closed set of nine ' + (i + 1) + ': ' + v}]})));
  bars($('touch'), {w: 560, h: 280, y: {max: 100, label: 'plaquettes touching', ticks: [0, 20, 40, 60, 80, 100]}, cats, b: 40});
  const svg = $('touch').querySelector('svg'); if (svg && svg.insertAdjacentHTML){ const y = v => 280 - 40 - v / 100 * (280 - 16 - 40); [[D.lean.touchRoot, 'touchRoot_le'], [D.lean.touchN9, 'touchN_le (nine)']].forEach(([b, l]) => { if (b) svg.insertAdjacentHTML('beforeend', `<line class="hl" x1="58" x2="546" y1="${y(b)}" y2="${y(b)}" stroke="var(--open)"/><text class="hl-t" x="64" y="${y(b) - 4}" fill="var(--open)">${l}: ${b}</text>`); }); }
  const tot = R.nines.reduce((s, P) => s + P.length, 0), anyHold = R.nines.some((P, k) => P.some(Nn => { const ks = new Set(Nn.map(fkey)); return R.sevens[k].some(L => L.every(f => ks.has(fkey(f)))); }));
  $('st-tail').innerHTML = stat(String(N9.length), 'plaquettes') + stat(isClosed(kSel, N9) ? 'yes' : 'NO', 'closed on the loop (recomputed)') + stat(holds ? 'yes' : 'no', 'holds a Fano surface') + stat(R.nines.map(P => P.length).join(', '), 'closed sets of nine by plane')
    + stat(String(tot), 'in all') + stat(anyHold ? 'some do' : 'none', 'of them holding a Fano surface') + stat(Math.max(...R.touch7.flat()) + ' ≤ ' + D.lean.touchRoot + ', ' + Math.max(...R.touch9.flat()) + ' ≤ ' + D.lean.touchN9, 'largest touching counts against the Lean bounds');
}
function drawDom(){ const K = D.consts; if (!K.K8){ $('dom').innerHTML = '<p class="note">The constants were not read.</p>'; return; }
  const c = Math.pow(0.5, 14), term = s => Math.pow(s / 2, 7) * c, rem = s => K.K8 * Math.pow(s, 8) + (K.K9 || 0) * Math.pow(s, 9) + (K.K10 || 0) * Math.pow(s, 10), a = [], b = []; let cross = null;
  for (let k = 0; k <= 300; k++){ const s = Math.pow(10, -14 + k * 12.2 / 300); a.push([s, term(s)]); b.push([s, rem(s)]); if (cross === null && rem(s) > term(s)) cross = s; }
  if (cross !== null){ let lo = Math.log10(cross) - 0.05, hi = Math.log10(cross); for (let it = 0; it < 60; it++){ const md = (lo + hi) / 2, s = Math.pow(10, md); if (rem(s) > term(s)) hi = md; else lo = md; } cross = Math.pow(10, hi); }
  plot($('dom'), {w: 1100, h: 280, x: {min: 1e-14, max: 1 / 60, log: true, label: '|s|', fmt: lfmt}, y: {min: 1e-120, max: 1e-10, log: true, label: 'size', fmt: lfmt, ticks: lticks(1e-120, 1e-10)}, series: [{pts: a, line: true, color: C(1)}, {pts: b, line: true, color: C(2), dash: true}], vlines: cross ? [{x: cross, label: 'remainder takes over', color: 'var(--open)'}] : []});
  $('st-dom').innerHTML = stat(cross ? fmt(cross, 3) : '—', 'crossing, computed here (SU(2), one closed set)') + stat(fmt(K.K8, 4) + ', ' + fmt(K.K9 || 0, 3) + ', ' + fmt(K.K10 || 0, 3), 'K8, K9, K10 as read'); }

// ----------------------------------------------------------------------------------------- 6 · the area letter
function drawGapq(){ const q = +$('lq').value, sq = Math.sqrt(q), cusp = (sq - 1) ** 2; $('lqv').textContent = q;
  const tot = [], flip = []; for (let k = 0; k <= 200; k++){ const th = k * Math.PI / 200; tot.push([th, q + 1 - 2 * sq * Math.cos(th)]); flip.push([th, 4 * sq * Math.sin(th / 2) ** 2]); }
  plot($('gapq'), {w: 560, h: 260, x: {min: 0, max: Math.PI, label: 'the letter\'s angle θ (letter = cos θ)'}, y: {min: 0, max: (sq + 1) ** 2 * 1.05, label: 'value'}, hlines: [{y: cusp, label: '(√q − 1)², the cusp', color: C(2)}], series: [{pts: tot, line: true, color: C(1)}, {pts: flip, line: true, color: C(3), dash: true}]});
  $('gapq').insertAdjacentHTML('beforeend', `<div class="legend"><span style="color:${C(1)}"><i class="ln"></i>(q + 1) − 2√q cos θ</span><span style="color:${C(3)}"><i class="ln"></i>dashed: 4√q sin²(θ/2); the gap is the cusp plus it</span></div>`); }
function drawSheet(){ const n = +$('ln').value, r = +$('lr').value; $('lnv').textContent = n; $('lrv').textContent = fmt(r, 3);
  const W = 540, H = 230, cell = Math.min(180 / n, 30); let g = '';
  for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) g += `<rect x="${20 + i * cell}" y="${20 + j * cell}" width="${cell - 2}" height="${cell - 2}" rx="2" fill="${C(4)}" fill-opacity="0.35"/>`;
  const L = Math.exp(-r / 4); g += `<text x="${40 + n * cell}" y="50" class="ink">n² = ${n * n} plaquettes, tension letter e^(−ρa²/4) = ${fmt(L, 4)}</text><text x="${40 + n * cell}" y="74">areaLetter = (letter⁴)^(n²) = ${fmt(Math.pow(L, 4 * n * n), 4)}</text><text x="${40 + n * cell}" y="98">= e^(−ρa²n²) = ${fmt(Math.exp(-r * n * n), 4)}</text>`;
  $('sheet').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}" role="img" aria-label="The twist's sheet">${g}</svg>`; }

// ----------------------------------------------------------------------------------------------- 7 · the codes
const xorSpan = B => { let S = [0]; B.forEach(b => { S = S.concat(S.map(x => x ^ b)); }); return S; };
const pop = x => { let c = 0; while (x){ c += x & 1; x >>>= 1; } return c; };
const HAM = xorSpan(DA.basisH), HAMp = xorSpan(DA.basisHp);
let hWord = 1, offCode = false, SCell = null, STess = null, tl = [1, 0, 1, 1], tc = 0;
function drawCell(){ $('hb').innerHTML = HAM.map((w, i) => `<button class="btn${!offCode && i === hWord ? ' on' : ''}" data-i="${i}">${w}</button>`).join(' ') + ` <button class="btn${offCode ? ' on' : ''}" data-i="-1">off the code</button>`;
  $('hb').querySelectorAll('button').forEach(b => b.addEventListener('click', () => { const i = +b.dataset.i; if (i < 0) offCode = !offCode; else { hWord = i; offCode = false; } drawCell(); }));
  const M = offCode ? (HAM[hWord] ^ 1) : HAM[hWord], bit = x => (M >> (x[0] + 2 * x[1] + 4 * x[2])) & 1, items = [], ink = cssRGB('--ink'), good = cssRGB('--sealed'), bad = cssRGB('--open');
  const cv = x => x.map(v => v * 2 - 1), V8 = []; for (let i = 0; i < 8; i++) V8.push([i & 1, (i >> 1) & 1, (i >> 2) & 1]);
  let even = 0; [0, 1, 2].forEach(a => [0, 1].forEach(t => { const fc = V8.filter(x => x[a] === t), [b, c] = [0, 1, 2].filter(z => z !== a), ord = [[0, 0], [1, 0], [1, 1], [0, 1]].map(([u, w]) => fc.find(x => x[b] === u && x[c] === w));
    const s = ord.reduce((z, x) => z ^ bit(x), 0); even += s === 0; const P = ord.map(cv).map(p => p.map(v => v * 0.98));
    items.push({t: 'f', p: [P[0], P[1], P[2]], c: s ? bad : good, a: 0.22, e: 0}, {t: 'f', p: [P[0], P[2], P[3]], c: s ? bad : good, a: 0.22, e: 0}); }));
  V8.forEach(x => { V8.forEach(y => { const d = x.reduce((z, v, i) => z + Math.abs(v - y[i]), 0); if (d === 1 && x.join() < y.join()) items.push({t: 'l', p: [cv(x), cv(y)], c: ink, a: 0.6, w: 1.3}); });
    items.push({t: 'p', p: cv(x), r: 9, c: ink, hollow: !bit(x)}, {t: 's', p: cv(x).map(v => v * 1.18), s: String(x[0] + 2 * x[1] + 4 * x[2]), c: ink, size: 11}); });
  SCell.render(items);
  const wts = {}; HAM.forEach(w => { wts[pop(w)] = (wts[pop(w)] || 0) + 1; });
  $('st-cell').innerHTML = stat(String(M), 'the word (bits at the sites)') + stat(String(pop(M)), 'weight') + stat(even + ' of 6', 'faces even') + stat(Object.keys(wts).map(k => wts[k] + '·y^' + k).join(' + '), 'weights of the 16 words of the span'); }
function drawTess(){ $('lb').innerHTML = tl.map((v, i) => `<button class="btn${v ? ' on' : ''}" data-i="${i}">ℓ${'₀₁₂₃'[i]}</button>`).join(' '); $('cb').innerHTML = `<button class="btn${tc ? ' on' : ''}" id="tcb">c = ${tc}</button>`;
  $('lb').querySelectorAll('button').forEach(b => b.addEventListener('click', () => { const i = +b.dataset.i; tl[i] = 1 - tl[i]; drawTess(); })); $('tcb').addEventListener('click', () => { tc = 1 - tc; drawTess(); });
  const f = x => (tc + x.reduce((s, v, i) => s + v * tl[i], 0)) % 2, items = [], ink = cssRGB('--ink'), c1 = cssRGB('--c1'), c2 = cssRGB('--c2'), V16 = [];
  for (let i = 0; i < 16; i++) V16.push([i & 1, (i >> 1) & 1, (i >> 2) & 1, (i >> 3) & 1]);
  const pos = x => x.slice(0, 3).map(v => (v * 2 - 1) * (x[3] ? 1.9 : 0.9));
  V16.forEach(x => V16.forEach(y => { const d = x.reduce((z, v, i) => z + Math.abs(v - y[i]), 0); if (d === 1 && x.join() < y.join()) items.push({t: 'l', p: [pos(x), pos(y)], c: x[3] !== y[3] ? c2 : ink, a: x[3] !== y[3] ? 0.45 : 0.7, w: 1.2}); }));
  V16.forEach(x => items.push({t: 'p', p: pos(x), r: 8, c: x[3] ? c1 : ink, hollow: !f(x)}));
  STess.render(items);
  const w = V16.reduce((s, x) => s + f(x), 0), u = V16.filter(x => !x[3]).map(f), uv = V16.filter(x => x[3]).map(f), v = uv.map((b, i) => b ^ u[i]);
  $('st-tess').innerHTML = stat(String(w), 'weight (16 sites)') + stat(new Set(v).size === 1 ? 'v = ' + v[0] + ', constant' : 'v not constant', 'the second slice is u + v') + stat(String(32), 'words c + ℓ·x of RM(1, 4)'); }
let GOL = null;
function golayCode(){ if (GOL) return GOL; const gens = []; DA.basisH.forEach(a => gens.push(a + 65536 * a)); DA.basisH.forEach(b => gens.push(256 * b + 65536 * b)); DA.basisHp.forEach(x => gens.push(x + 256 * x + 65536 * x));
  const S = xorSpan(gens), wts = {}; S.forEach(w => { const k = pop(w); wts[k] = (wts[k] || 0) + 1; }); GOL = {size: new Set(S).size, wts}; return GOL; }
function drawGolay(){ const ai = +$('ga').value, bi = +$('gb').value, xi = +$('gx').value; $('gav').textContent = HAM[ai]; $('gbv').textContent = HAM[bi]; $('gxv').textContent = HAMp[xi];
  const a = HAM[ai], b = HAM[bi], x = HAMp[xi], blocks = [a ^ x, b ^ x, a ^ b ^ x], W = 1100, H = 230; let g = '';
  const iso = (v, ox) => [ox + 60 * v[0] - 32 * v[2], 170 - 60 * v[1] + 22 * v[2]];
  blocks.forEach((M, k) => { const ox = 80 + k * 360, V8 = []; for (let i = 0; i < 8; i++) V8.push([i & 1, (i >> 1) & 1, (i >> 2) & 1]);
    V8.forEach(p => V8.forEach(q => { const d = p.reduce((z, v, i) => z + Math.abs(v - q[i]), 0); if (d === 1 && p.join() < q.join()){ const P = iso(p, ox), Q = iso(q, ox); g += `<line x1="${P[0]}" y1="${P[1]}" x2="${Q[0]}" y2="${Q[1]}" class="axis"/>`; } }));
    V8.forEach(p => { const P = iso(p, ox), on = (M >> (p[0] + 2 * p[1] + 4 * p[2])) & 1; g += `<circle cx="${P[0]}" cy="${P[1]}" r="8" fill="${on ? 'var(--ink)' : 'var(--panel)'}" stroke="var(--ink)" stroke-width="1.5"/>`; });
    g += `<text x="${ox + 20}" y="${H - 8}" class="ink">${['a + x', 'b + x', 'a + b + x'][k]} = ${M} (weight ${pop(M)})</text>`; });
  $('golay').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}" role="img" aria-label="Golay on three cells">${g}</svg>`;
  const G = golayCode(), total = pop(blocks[0]) + pop(blocks[1]) + pop(blocks[2]), minw = Math.min(...Object.keys(G.wts).map(Number).filter(k => k > 0));
  $('st-golay').innerHTML = stat(String(total), 'weight of this word') + stat(String(G.size), 'words in the span of the 12 generators') + stat(Object.keys(G.wts).sort((p, q) => p - q).map(k => G.wts[k] + (k > 0 ? 'y^' + k : '')).join(' + '), 'weight enumerator, computed') + stat(String(minw), 'minimum distance'); }

// --------------------------------------------------------------------------------------------------- 8 · G2
const eps = (a, b, c) => { const m = x => ((x % 7) + 7) % 7; if ((b === m(a + 1) && c === m(a + 3)) || (b === m(a + 2) && c === m(a + 6)) || (b === m(a + 4) && c === m(a + 5))) return 1;
  if ((c === m(a + 1) && b === m(a + 3)) || (c === m(a + 2) && b === m(a + 6)) || (c === m(a + 4) && b === m(a + 5))) return -1; return 0; };
const G2LINES = [0, 1, 2, 3, 4, 5, 6].map(a => [a, (a + 1) % 7, (a + 3) % 7]);
let G2EL = null, g2i = 0;
function g2elements(){ if (G2EL) return G2EL; const out = [], perm = (arr, l) => { if (l === 7){ for (let s = 0; s < 128; s++){ const sg = [0, 1, 2, 3, 4, 5, 6].map(i => (s >> i) & 1 ? -1 : 1);
      if (G2LINES.every(([a, b, c]) => eps(arr[a], arr[b], arr[c]) * sg[a] * sg[b] * sg[c] === 1)) out.push({p: arr.slice(), s: sg}); } return; }
    for (let i = l; i < 7; i++){ [arr[l], arr[i]] = [arr[i], arr[l]]; perm(arr, l + 1); [arr[l], arr[i]] = [arr[i], arr[l]]; } };
  perm([0, 1, 2, 3, 4, 5, 6], 0); out.sort((x, y) => x.p.join() < y.p.join() ? -1 : x.p.join() > y.p.join() ? 1 : x.s.join() < y.s.join() ? -1 : 1); G2EL = out; return out; }
function drawG2(){ const E = g2elements(), el = E[((g2i % E.length) + E.length) % E.length], W = 400;
  const {pos} = fanoLayout(G2LINES, 6), s0 = W * 0.36, X = p => W / 2 + s0 * p[0], Yp = p => W / 2 + s0 * p[1];
  let g = `<defs><marker id="ah2" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse"><path d="M1 1L9 5L1 9" fill="none" stroke="context-stroke" stroke-width="1.6"/></marker></defs>`;
  G2LINES.forEach(L => { const ps = L.map(p => pos[p]); let best = [0, 1], bd = 0; for (let a = 0; a < 3; a++) for (let b = a + 1; b < 3; b++){ const d = Math.hypot(ps[a][0] - ps[b][0], ps[a][1] - ps[b][1]); if (d > bd){ bd = d; best = [a, b]; } }
    const circle = bd < 0.9 && Math.abs(Math.hypot(...ps[0]) - Math.hypot(...ps[1])) < 1e-6 && Math.abs(Math.hypot(...ps[0]) - 0.5) < 0.05;
    if (circle) g += `<circle cx="${X([0, 0])}" cy="${Yp([0, 0])}" r="${s0 * 0.5}" fill="none" stroke="var(--muted)" stroke-width="1.4"/>`; else g += `<line x1="${X(ps[best[0]])}" y1="${Yp(ps[best[0]])}" x2="${X(ps[best[1]])}" y2="${Yp(ps[best[1]])}" stroke="var(--muted)" stroke-width="1.4"/>`; });
  [0, 1, 2, 3, 4, 5, 6].forEach(i => { const a = pos[i], b = pos[el.p[i]]; if (i !== el.p[i]){ const mx = (X(a) + X(b)) / 2 + (Yp(b) - Yp(a)) * 0.18, my = (Yp(a) + Yp(b)) / 2 - (X(b) - X(a)) * 0.18;
      g += `<path d="M${X(a)},${Yp(a)} Q${mx},${my} ${X(b)},${Yp(b)}" fill="none" stroke="${el.s[i] < 0 ? 'var(--open)' : 'var(--c1)'}" stroke-width="1.8" marker-end="url(#ah2)" opacity="0.8"/>`; } });
  Object.keys(pos).forEach(p => { const q = pos[p]; g += `<circle cx="${X(q)}" cy="${Yp(q)}" r="15" fill="${+p === 6 ? 'var(--c2)' : 'var(--ink)'}"/><text x="${X(q)}" y="${Yp(q) + 4}" text-anchor="middle" style="font-size:11px;fill:var(--panel);font-weight:650">e${p}</text>`; });
  $('g2fano').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${W}" role="img" aria-label="The octonion Fano plane under an element of G2">${g}</svg>`;
  const perms = new Set(E.map(x => x.p.join())), fix6 = E.filter(x => x.p[6] === 6 && x.s[6] === 1).length;
  $('st-g2').innerHTML = stat(String(E.length), 'signed permutations preserving φ') + stat(String(perms.size), 'their permutations (all collineations of the Fano plane)') + stat(String(fix6), 'fixing e₆ = ℓ')
    + stat(el.p.map((q, i) => (el.s[i] < 0 ? '−' : '') + 'e' + q).join(' '), 'this element: images of e₀ … e₆ (red: sign −1)'); }
const mm7 = (A, B) => A.map((r, i) => B[0].map((x, j) => r.reduce((s, v, k) => s + v * B[k][j], 0)));
const br7 = (A, B) => { const P = mm7(A, B), Q = mm7(B, A); return P.map((r, i) => r.map((v, j) => v - Q[i][j])); };
function ratioOf(Cm, F){ let r = null; for (let i = 0; i < 7; i++) for (let j = 0; j < 7; j++){ if (F[i][j] !== 0){ const q = Cm[i][j] / F[i][j]; if (r === null) r = q; else if (Math.abs(q - r) > 1e-9) return NaN; } else if (Cm[i][j] !== 0) return NaN; } return r; }
function drawRoots(){ const G = DA.g2, H = [G.H1, G.H2], roots = [];
  for (let r = 1; r <= 6; r++){ const E = G['E' + r], F = G['F' + r]; roots.push({r, a: H.map(h => ratioOf(br7(h, E), F)), long: r <= 3}); }
  const tr = (A, B) => mm7(A, B).reduce((s, row, i) => s + row[i], 0), g = [[-tr(H[0], H[0]), -tr(H[0], H[1])], [-tr(H[1], H[0]), -tr(H[1], H[1])]], det = g[0][0] * g[1][1] - g[0][1] * g[1][0];
  const gi = [[g[1][1] / det, -g[0][1] / det], [-g[1][0] / det, g[0][0] / det]], l11 = Math.sqrt(gi[0][0]), l21 = gi[1][0] / l11, l22 = Math.sqrt(gi[1][1] - l21 * l21);
  const emb = a => [a[0] * l11 + a[1] * l21, a[1] * l22], len = a => Math.sqrt(a[0] * (gi[0][0] * a[0] + gi[0][1] * a[1]) + a[1] * (gi[1][0] * a[0] + gi[1][1] * a[1]));
  const W = 400, all = roots.flatMap(x => [x, {r: -x.r, a: x.a.map(v => -v), long: x.long}]), sc = 150 / Math.max(...all.map(x => Math.hypot(...emb(x.a)))); let s = `<circle cx="${W / 2}" cy="${W / 2}" r="3" fill="var(--ink)"/>`;
  all.forEach(x => { const p = emb(x.a), X = W / 2 + sc * p[0], Yv = W / 2 - sc * p[1]; s += `<line x1="${W / 2}" y1="${W / 2}" x2="${X}" y2="${Yv}" stroke="${x.long ? 'var(--c2)' : 'var(--c1)'}" stroke-width="${x.long ? 2.2 : 1.5}"/><circle cx="${X}" cy="${Yv}" r="7" fill="${x.long ? 'var(--c2)' : 'var(--panel)'}" stroke="${x.long ? 'var(--c2)' : 'var(--c1)'}" stroke-width="2"/><text x="${X + 9}" y="${Yv - 8}">(${x.a.map(v => fmt(v, 3)).join(', ')})</text>`; });
  $('g2roots').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${W}" role="img" aria-label="The roots of G2">${s}</svg>`;
  const ok = roots.every(x => x.a.every(isFinite)), rl = roots.filter(x => x.long).map(x => len(x.a)), rs = roots.filter(x => !x.long).map(x => len(x.a));
  $('st-roots').innerHTML = stat(ok ? 'yes' : 'NO', '[H, E_r] is a multiple of F_r for every r') + stat(roots.map(x => '(' + x.a.join(',') + ')').join(' '), 'values on H₁, H₂ (computed)') + stat(fmt(rl[0] / rs[0], 5), 'long / short length (√3 = ' + fmt(Math.sqrt(3), 5) + ')'); }

// ------------------------------------------------------------------------------------------------ 9 · line B
function drawLB(){ const d = +$('bd').value, M = +$('bm').value, De = +$('bD').value, ka = +$('bk').value, r = d / 8;
  $('bdv').textContent = d; $('bmv').textContent = M; $('bDv').textContent = fmt(De, 3); $('bkv').textContent = fmt(ka, 3);
  const W = 540, H = 230, X = v => 30 + v / (d + 2 * (M + r) + 4) * (W - 60) + (M + r) / (d + 2 * (M + r) + 4) * (W - 60); let g = `<line class="axis" x1="20" y1="120" x2="${W - 20}" y2="120"/>`;
  [[0, 'X'], [d, 'Y']].forEach(([c, n]) => { g += `<rect x="${X(c - M - r)}" y="96" width="${X(c + M + r) - X(c - M - r)}" height="48" rx="6" fill="${C(1)}" fill-opacity="0.15" stroke="${C(1)}"/><rect x="${X(c - M)}" y="104" width="${X(c + M) - X(c - M)}" height="32" rx="4" fill="${C(1)}" fill-opacity="0.3"/><circle cx="${X(c)}" cy="120" r="5" fill="var(--ink)"/><text x="${X(c)}" y="90" text-anchor="middle" class="ink">${n}</text>`; });
  const sep = d / 2 - 2 * (M + r); g += `<line x1="${X(d / 2 - sep / 2 + d / 4)}" y1="170" x2="${X(d / 2 + sep / 2 + d / 4)}" y2="170" stroke="${sep > 0 ? 'var(--sealed)' : 'var(--open)'}" stroke-width="3"/>`;
  g += `<text x="20" y="200">grown by M + r = ${fmt(M + r, 3)} (r = d/8); separation along the half axis d/2 − 2(M + r) = ${fmt(sep, 3)}</text><text x="20" y="220">distance d = ${d}; the bars show the supports (inner) and the grown supports (outer)</text>`;
  $('lbgeo').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}" role="img" aria-label="The geometry of DescentLocal">${g}</svg>`;
  const a = [], b = []; for (let k = 1; k <= 120; k++){ a.push([k, Math.exp(-De * Math.max(0, k / 4 - 2 * M))]); b.push([k, Math.exp(-ka * k / 8)]); }
  plot($('lbplot'), {w: 560, h: 260, x: {min: 0, max: 120, label: 'd'}, y: {min: 1e-12, max: 2, log: true, label: 'bound', fmt: lfmt, ticks: lticks(1e-12, 2)}, series: [{pts: a, line: true, color: C(1)}, {pts: b, line: true, color: C(2), dash: true}], vlines: [{x: d, label: '', color: 'var(--muted)'}]});
  $('st-lb').innerHTML = stat(fmt(Math.min(De / 4, ka / 8), 4), 'rate min(Δ/4, κ/8) of projectedDecay_of_slab') + stat(fmt(sep, 4), 'separation at this d'); }

// ------------------------------------------------------------------------------------------------- 10 · at 23
function drawTheta(){ const cnt = G => { const c = {2: 0, 4: 0, 6: 0}; for (let a = -3; a <= 3; a++) for (let b = -3; b <= 3; b++) for (let e = -3; e <= 3; e++) for (let f = -3; f <= 3; f++){ const x = [a, b, e, f]; let q = 0; for (let i = 0; i < 4; i++) for (let j = 0; j < 4; j++) q += x[i] * G[i][j] * x[j]; if (q in c) c[q]++; } return c; };
  const C6 = DA.gram.map(cnt), names = ['j = 0', 'j = 1728', 'j = 19']; let rows = '', all = true;
  for (let i = 0; i < 3; i++) for (let j = 0; j < 3; j++){ const c = C6[DA.latOf[i][j]], b2 = DA.B2[i][j] * DA.units[j], b3 = DA.B3[i][j] * DA.units[j], ok = c[4] === b2 && c[6] === b3 && (i !== j || c[2] === DA.units[i]); all = all && ok;
    rows += `<tr><td>${names[i]}, ${names[j]}</td><td class="n">G${DA.latOf[i][j] + 1}</td><td class="n">${c[2]}${i === j ? ' / ' + DA.units[i] : ''}</td><td class="n">${c[4]} / ${b2}</td><td class="n">${c[6]} / ${b3}</td><td>${ok ? 'agree' : 'NO'}</td></tr>`; }
  $('theta23').innerHTML = `<div class="tbl"><table><thead><tr><th>classes i, j</th><th>lattice</th><th>norm 2 / units</th><th>norm 4 / B₂·units</th><th>norm 6 / B₃·units</th><th></th></tr></thead><tbody>${rows}</tbody></table></div>`;
  const B3 = DA.B3, B3sq = mm3(B3, B3), lhs = mm3(sub33(B3, scal3(4)), sub33(B3sq, scal3(5)));
  $('st-theta').innerHTML = stat(all ? 'all nine agree' : 'DISAGREE', 'counted here against B₂, B₃ and the units') + stat(lhs.every(r => r.every(v => v === 0)) ? '0' : 'not 0', '(B₃ − 4)(B₃² − 5), computed (B3_charpoly)') + stat(JSON.stringify(mm3(DA.B2, B3)) === JSON.stringify(mm3(B3, DA.B2)) ? 'yes' : 'no', 'B₂ B₃ = B₃ B₂ (B2_mul_B3)'); }
const mm3 = (A, B) => A.map(r => B[0].map((x, j) => r.reduce((s, v, k) => s + v * B[k][j], 0))), scal3 = c => [0, 1, 2].map(i => [0, 1, 2].map(j => i === j ? c : 0)), sub33 = (A, B) => A.map((r, i) => r.map((v, j) => v - B[i][j]));
function drawGraph23(){ const W = 540, H = 300, P = [[110, 210], [430, 210], [270, 60]], names = ['0', '1728', '19'], B = DA.B2, cm = DA.cmMult; let g = DEFS;
  for (let i = 0; i < 3; i++) for (let j = 0; j < 3; j++){ const m = B[i][j]; if (!m) continue;
    if (i === j){ g += `<path d="M${P[i][0] - 14},${P[i][1] - 30} C${P[i][0] - 60},${P[i][1] - 100} ${P[i][0] + 60},${P[i][1] - 100} ${P[i][0] + 14},${P[i][1] - 30}" fill="none" stroke="var(--muted)" stroke-width="1.6" marker-end="url(#ah)"/><text x="${P[i][0]}" y="${P[i][1] - 88}" text-anchor="middle">${m}</text>`; continue; }
    const a = P[i], b = P[j], dx = b[0] - a[0], dy = b[1] - a[1], L = Math.hypot(dx, dy), ux = dx / L, uy = dy / L, ox = -uy * 9, oy = ux * 9;
    g += `<line x1="${a[0] + ux * 32 + ox}" y1="${a[1] + uy * 32 + oy}" x2="${b[0] - ux * 32 + ox}" y2="${b[1] - uy * 32 + oy}" stroke="var(--muted)" stroke-width="1.6" marker-end="url(#ah)"/><text x="${(a[0] + b[0]) / 2 + ox * 2.2}" y="${(a[1] + b[1]) / 2 + oy * 2.2}" text-anchor="middle">${m}</text>`; }
  P.forEach((p, i) => { g += `<circle cx="${p[0]}" cy="${p[1]}" r="${24 + 6 * cm[i]}" fill="${C(4)}" fill-opacity="${0.15 + 0.25 * cm[i]}" stroke="${C(4)}"/><text x="${p[0]}" y="${p[1] + 4}" text-anchor="middle" class="ink">j = ${names[i]}</text><text x="${p[0]}" y="${p[1] + 50 + 6 * cm[i]}" text-anchor="middle">CM: ${cm[i]}</text>`; });
  $('graph23').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}" role="img" aria-label="The classes at 23">${g}</svg>`;
  const H23 = DA.H23, md = v => ((v % 23) + 23) % 23, mine = H23 ? H23.map(md) : [], target = [1, md(-41), md(3 * 19 * 2 + 19 * 19), md(-3 * 19 * 19)];
  const ev = DA.H23eval; $('st-cm').innerHTML = stat(mine.join(', '), 'H₋₂₃ mod 23 (X³ … 1)') + stat(target.join(', '), '(X − 3)(X − 19)² mod 23') + stat(mine.join() === target.join() ? 'equal' : 'DIFFERENT', 'H23_mod23, recomputed')
    + stat(ev.H23_eval_zero.agree ? 'agrees' : 'differs', 'H₋₂₃(0) = ' + ev.H23_eval_zero.lean) + stat(ev.H23_eval_1728.agree ? 'agrees' : 'differs', 'H₋₂₃(1728) = ' + ev.H23_eval_1728.lean); }
function drawWilton(){ const N = 30, mulT = (a, b) => { const c = new Array(N + 2).fill(0); for (let i = 0; i < a.length; i++) if (a[i]) for (let j = 0; i + j <= N + 1 && j < b.length; j++) c[i + j] += a[i] * b[j]; return c; };
  let pd = [1], pe = [1]; for (let m = 1; m <= N; m++){ const f = new Array(N + 2).fill(0); f[0] = 1; f[m] = -1; for (let k = 0; k < 24; k++) pd = mulT(pd, f); pe = mulT(pe, f); if (23 * m <= N + 1){ const g = new Array(N + 2).fill(0); g[0] = 1; g[23 * m] = -1; pe = mulT(pe, g); } }
  const tau = [], an = []; for (let n = 1; n <= N; n++){ tau.push(pd[n - 1] || 0); an.push(pe[n - 1] || 0); }
  const md = v => ((v % 23) + 23) % 23, s1 = tau.map((v, i) => [i + 1, md(v)]), s2 = an.map((v, i) => [i + 1, md(v)]);
  plot($('wilton'), {w: 1100, h: 260, x: {min: 0, max: 31, label: 'n'}, y: {min: -1, max: 23, label: 'mod 23', ticks: [0, 5, 10, 15, 20]}, series: [{pts: s1, color: C(1), r: 6, open: true}, {pts: s2, color: C(2), r: 3}]});
  $('wilton').insertAdjacentHTML('beforeend', `<div class="legend"><span style="color:${C(1)}"><i></i>τ(n) mod 23 (open)</span><span style="color:${C(2)}"><i></i>a_n(η(z)η(23z)) mod 23</span></div>`);
  const same = tau.every((v, i) => md(v) === md(an[i])), lt = D.lean.tau, le = D.lean.eta;
  $('st-wilton').innerHTML = stat(same ? 'equal for n ≤ 30' : 'DIFFERENT', 'τ(n) ≡ a_n mod 23 (tau_mod_23)') + stat(lt ? (lt.join() === tau.join() ? 'agree' : 'DISAGREE') : 'not read', 'τ(1…30) against tau_lmfdb') + stat(le ? (le.join() === an.join() ? 'agree' : 'DISAGREE') : 'not read', 'a_n against etaEta_lmfdb') + stat(String(tau[29]), 'τ(30)'); }

// ------------------------------------------------------------------------------------------------------ start
function drawAllK(){ drawL(); flips = [0, 0, 0, 0, 0, 0, 0, 0]; drawS(); drawT(); }
SL = scene($('cvL'), {az: -0.6, el: 0.35, scale: 3.2, aspect: 0.9, fit: 1.05}); SL.redraw = drawL;
SS = scene($('cvS'), {az: -0.6, el: 0.35, scale: 3.2, aspect: 0.8, fit: 1.05}); SS.redraw = () => { if (runDone.size) showRun(); else drawS(); };
ST = scene($('cvT'), {az: -0.6, el: 0.35, scale: 3.2, aspect: 0.9, fit: 1.05}); ST.redraw = drawT;
SCell = scene($('cvCell'), {az: -0.7, el: 0.4, scale: 1.9, aspect: 0.8}); SCell.redraw = drawCell;
STess = scene($('cvTess'), {az: -0.7, el: 0.4, scale: 2.9, aspect: 0.8}); STess.redraw = drawTess;
drawAllK(); drawClosedTable(); slider('an', drawAreas); $('ak').addEventListener('input', drawAreas);
$('findc').addEventListener('click', () => { const fl = consistentFlips(); if (fl){ flips = fl.slice(); drawS(); } });
$('rstep').addEventListener('click', () => { runStep(); showRun(); });
$('rplay').addEventListener('click', () => { if (runTimer || typeof setInterval !== 'function') return; runTimer = setInterval(() => { if (!runStep()){ clearInterval(runTimer); runTimer = null; } showRun(); }, 450); });
$('rreset').addEventListener('click', resetRun);
slider('cn', drawNets); drawCoef(); drawDom(); slider('lq', drawGapq); ['ln', 'lr'].forEach(id => $(id).addEventListener('input', drawSheet)); drawSheet();
drawMap('mapR', D.mapR, 1000, 760, 200, 66);
drawCell(); drawTess(); ['ga', 'gb', 'gx'].forEach(id => $(id).addEventListener('input', drawGolay)); drawGolay();
$('g2next').addEventListener('click', () => { g2i++; drawG2(); }); $('g2id').addEventListener('click', () => { g2i = g2elements().findIndex(x => x.p.every((q, i) => q === i) && x.s.every(v => v === 1)); drawG2(); });
$('g2shift').addEventListener('click', () => { g2i = g2elements().findIndex(x => x.p.every((q, i) => q === (i + 1) % 7) && x.s.every(v => v === 1)); drawG2(); });
$('g2dbl').addEventListener('click', () => { g2i = g2elements().findIndex(x => x.p.every((q, i) => q === (2 * i) % 7) && x.s.every(v => v === 1)); drawG2(); });
g2i = g2elements().findIndex(x => x.p.every((q, i) => q === i) && x.s.every(v => v === 1)); drawG2(); drawRoots();
['bd', 'bm', 'bD', 'bk'].forEach(id => $(id).addEventListener('input', drawLB)); drawLB();
drawTheta(); drawGraph23(); drawWilton();
'''

if __name__ == '__main__':
    main()
