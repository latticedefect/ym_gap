#!/usr/bin/env python3
"""scripts/pathview.py — write dag/viewer/path.html: the proof path of `YMGap/ProofPath.lean`, as the Lean states it,
with its shapes.

Tom, 2026-11-21: "can you update the ymviewer with the new stuff please the math"; on the pages, "I want more of the
geometry and the shapes".

The centre is `ProofPath` (2026-11-21): one path to the terminal written as a skeleton, its open steps named theorems
proved by `sorry`, the assembly between them and the terminal proved. Around it, the modules of 2026-11-20 and
2026-11-21 that it stands on or that run beside it: `StiffnessConnected`, `StiffnessPair`, `ErgoStiffness` (the
stiffness of a cell is a pair's, and a pair's is its ergoregion), `E8Touch` (the `E₈` pair as two touching
horizons), `BraidLadder`, `BraidTime`, `PetrieRings`, `IcosianLadder` (only its tie to the braid ladder; the icosian
tower is on code.html), `LinkAdjoint`, `ConjCommutant`, `PlaquetteNeighbour`, `PlaquetteLevels`, `LinkCount`,
`SpatialSum`, `EigenFloor` (the plaquette, its neighbour and the counts on their kernel). Statements of `RicciFlow`,
`BlockAndCurve`, `ReferenceStiffness`, `LadderGap`, `LadderBridge` appear where ProofPath names them. The open steps,
the map and the cards are read from the Lean reading as it is on disk when the script runs.

The shapes are computed from definitions: the Kerr pair (`ergoOut`, horizons `x`, `y`) in the coordinates of the
model page; the `(2,3,n)` triangles from their angles (on the sphere, the plane, the Poincaré disc, by reflections);
the cube group from their `Signed` (`YM/Space/Index.lean`, `act`, `*`); the cell from `jitterA`, `jitterB`,
`quarterV`; the 240 roots from `PetrieRings.cox`, `srmMat`, `foldA`, `foldB` and the first root of each ring
(read from the Lean source when this script runs; the rings themselves are the orbits of `cox`, computed in the
browser, and the script checks them against `PetrieRings.rings`); the plaquettes from `smallLoop` and `tallLoop`.
Solid shapes are drawn on a canvas turned by dragging, in the manner of scripts/modelview.py.

Every picture is computed in the browser (float64; integers of `E₈` as BigInt) from the formula of a named Lean
statement or definition, or is a model chosen with sliders and called that: a picture, not a receipt and not a
status. Every status is read from Lean's output through scripts/viewlib.py; the map of the path draws its arrows from
the theorems of the reading (`deps`, `hyp_stmts`, `concl_head`), none typed in. The PLAN.md rows and the "what is
not here" passages are shown as written. No library: HTML, CSS and JS inline. Run from the ym_gap folder with
/usr/bin/python3."""
import re
import subprocess

import viewlib as V

PP = 'YangMills.ProofPath.'

# the nodes of the map, with a place on the drawing (layout only; every status and every arrow is Lean's)
MAP = [
    (PP + 'referenceCells_connected', 0, 44, 'P1 · reference cells'),
    (PP + 'oneDoubling_connected', 0, 122, 'P2 · one doubling (the core)'),
    (PP + 'FollowsFlowConnected', 0, 200, 'P2 named: the flow’s step'),
    (PP + 'decorrelation_connected', 0, 278, 'P3 · decorrelation'),
    (PP + 'componentsSectorDefects', 0, 362, 'P4 · several components'),
    (PP + 'weakAboveCusp_connected', 0, 446, 'G · weak term above the cusp'),
    ('YangMills.CubeSkeleton.periodDefect_connected', 0, 524, 'S5 · the cube route’s thermal input'),
    (PP + 'cornerClassInput', 0, 616, 'H′ · a corner π/n, n ≤ 6'),
    (PP + 'FamilySliceReadsBoost', 0, 700, 'V · the slice reads the boost'),
    ('YangMills.TimeDefectRoute.SliceTransferBridge', 1, 700, 'the slice transfer bridge'),
    (PP + 'jointExistenceWithGap_of_readsBoost', 4, 700, 'door of Part V'),
    (PP + 'iteratesFrom_of_oneDoubling', 1, 122, 'one doubling, repeated'),
    (PP + 'oneDoubling_of_flow', 1, 200, 'the flow’s step gives P2'),
    (PP + 'jointExistenceWithGapAt_of_sectorDefects', 1, 382, 'the door by sectors'),
    (PP + 'cubeTransferGapAt_of_weak', 1, 524, 'the cube route with G for S6'),
    (PP + 'areaClassInput_of_corner', 1, 616, 'a corner gives the area class input'),
    (PP + 'referenceIterationAt_connected', 2, 122, 'the iteration from reference cells'),
    (PP + 'referenceIterationAt_of_flow', 2, 222, 'the same, with the flow’s step'),
    (PP + 'components', 2, 340, 'the terminal at that group'),
    (PP + 'cubeTransferGapAt_of_squeeze', 2, 470, 'the cube route’s gap'),
    (PP + 'jointExistenceWithGap_of_corner', 2, 616, 'door of Part III'),
    (PP + 'startAt_connected', 3, 122, 'line A’s start at the group'),
    (PP + 'jointExistenceWithGapConnected_of_flow', 3, 222, 'connected groups, by the flow'),
    (PP + 'jointExistenceWithGapConnected_of_squeeze', 3, 470, 'connected groups, Part II'),
    (PP + 'jointExistenceWithGapConnected_of_path', 4, 122, 'connected groups, Part I'),
    (PP + 'jointExistenceWithGap_of_path', 4, 318, 'Part I with P4'),
    (PP + 'jointExistenceWithGap_of_squeeze', 4, 420, 'Part II with P4'),
    (PP + 'jointExistenceWithGap_of_cornerPath', 4, 616, 'Part III'),
    ('YangMills.ConnectedStart.JointExistenceWithGapConnected', 5, 200, 'the terminal at connected groups'),
    ('YangMills.JointExistenceWithGap', 5, 430, 'the terminal'),
]

# the open steps of the path, each with one line of the module's own words
STEPS = [
    ('ProofPath.referenceCells_connected', '**P1** (open: their renormalisation group on pinned, twisted cells). Along every family, cells of bounded physical size have stiffness at most a number of the family: their running, read on our cells.'),
    ('ProofPath.oneDoubling_connected', '**P2** (open: the core). `OneDoublingAt g θ δ`: one doubling of the side of a cell lowers its stiffness by `δ` while it is above `θ`.'),
    ('ProofPath.decorrelation_connected', '**P3** (open: the O(3) paper\'s second half, for the Wilson law). Cells of stiffness `θ` give a doubling defect that decays on their scale.'),
    ('ProofPath.componentsSectorDefects', '**P4** (open, cut 2026-11-21 to the sectors): the sectors\' time defects at a simple group with several components (`SectorDefectsAt`, every joint flux sector about its own top); `components` is proved from it.'),
    ('ProofPath.weakAboveCusp_connected', '**G** (open, Part II). At all large lattices some period `N` has their cube-fixed ratio `sA(N) ≥ 4 + 5 B_k²/N`, `k` linear in the physical period.'),
    ('CubeSkeleton.periodDefect_connected', '**S5** (open, the cube route\'s thermal input, used by Part II as it stands).'),
    ('ProofPath.FamilySliceReadsBoost', '**Part V** (open, a hypothesis of its door, not a `sorry`). Their (vacuum, excited) pairs are boosted over `N` steps at least as far as an `E₈` point raised `k` levels, `c a N ≤ 2k`; the door also takes `TimeDefectRoute.SliceTransferBridge`, open.'),
    ('ProofPath.cornerClassInput', '**H′** (open, Part III). A class model of their descent on a norm-3 half-step family whose step\'s link angle is a corner `π/n`, `2 ≤ n ≤ 6`.'),
]

CANVAS = ('<canvas id="{id}" style="display:block;width:100%;touch-action:none;cursor:grab;border-radius:8px" '
          'role="img" aria-label="{label}"></canvas>')


def plan_row(section, key):
    """(header, row) of the table row of PLAN.md whose first cell is `key`, inside the section starting `section`."""
    s = V.section_of(('PLAN.md',), section)
    if s is None:
        return None, None
    head, prev = None, False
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


def doc_of_text(text):
    """viewlib.module_doc on a source text: the module docstring cut at its `## ` headings, as written."""
    m = re.search(r'/-!\s*\n(.*?)\n-/', text, re.S)
    if not m:
        return []
    head, *secs = re.split(r'^## ', m.group(1), flags=re.M)
    head = re.sub(r'^# .*\n', '', head, count=1)
    out = [{'h': '', 'plain': '', 'text': head, 'html': V.block(head)}] if head.strip() else []
    for s in secs:
        h, _, body = s.partition('\n')
        out.append({'h': V.inline(h.strip()), 'plain': h.strip(), 'text': body, 'html': V.block(body)})
    return out


def proofpath_doc():
    """The docstring of ProofPath.lean. When the working file's docstring differs from the committed one (another
    session's uncommitted lines), the committed one is quoted and the page says so. Returns (sections, which)."""
    with open(V.P('YMGap', 'ProofPath.lean'), encoding='utf-8') as f:
        disk = f.read()
    try:
        r = subprocess.run(['git', 'show', 'HEAD:./YMGap/ProofPath.lean'], cwd=V.ROOT, capture_output=True,
                           text=True, timeout=30)
        head = r.stdout if r.returncode == 0 else ''
    except (OSError, subprocess.SubprocessError):
        head = ''
    dd = re.search(r'/-!\s*\n(.*?)\n-/', disk, re.S)
    hd = re.search(r'/-!\s*\n(.*?)\n-/', head, re.S) if head else None
    if hd and dd and hd.group(1) != dd.group(1):
        return doc_of_text(head), 'HEAD'
    return doc_of_text(disk), 'disk'


def part(secs, starts, label='YMGap/ProofPath.lean', open_=False):
    for d in secs:
        if d['plain'].startswith(starts):
            op = ' open' if open_ else ''
            return f'<details class="wr"{op}><summary><code>{label}</code>: {d["h"]}</summary>{d["html"]}</details>'
    return f'<p class="note">No section "{V.inline(starts)}" in the docstring of {label}.</p>'


def not_here(module, starts=('What is not here', 'Not here', 'What it is not', 'What this settles')):
    for d in V.module_doc(module):
        if any(d['plain'].startswith(s) for s in starts):
            return f'<details class="wr"><summary><code>YMGap/{module}.lean</code>: {d["h"]}</summary>{d["html"]}</details>'
    return f'<p class="note">No "what is not here" passage in the docstring of YMGap/{module}.lean.</p>'


def stmt_list(items):
    """Lean names with their status, each with one line of the module's own words (the caller's, from a docstring)."""
    return ('<div class="card lean">' + ''.join(
        f'<div class="ctx">{V.stmt(n)}' + (f'<div class="say">{V.inline(s)}</div>' if s else '') + '</div>'
        for n, s in items) + '</div>')


def reading(text):
    """A passage the docstring itself marks as a reading, not proved, shown with that mark."""
    return (f'<p class="quote"><span class="badge v-inc">the docstring: a reading, not proved</span> '
            f'{V.inline(text)}</p>')


def title_of(doc):
    m = re.match(r'\s*\*\*(.+?)\*\*', doc or '')
    return m.group(1) if m else ''


def path_map():
    """Nodes with their Lean status; an arrow a → b when b's proof uses a (`deps`), when a statement a is a hypothesis
    of b (`hyp_stmts`), or when the theorem a concludes the statement b (`concl_head`)."""
    L = V.lean()
    names = [m[0] for m in MAP]
    nodes = []
    for n, col, y, role in MAP:
        full = V.resolve(n)
        if full is None:
            nodes.append(dict(n=n, s=V.short(n), col=col, y=y, role=role, st='not in the Lean reading', kind='none',
                              tipd='', door=False))
            continue
        kind, lab, cls = V.status_of(full)
        tipd = title_of(L['S'][full]['doc']) if kind == 'statement' else ''
        door = kind == 'theorem' and L['T'][full]['concl_head'] == V.TERMINAL
        nodes.append(dict(n=full, s=V.short(full), col=col, y=y, role=role, st=lab, kind=kind, tipd=tipd, door=door))
    edges = []
    for b in names:
        if b in L['T']:
            t = L['T'][b]
            for a in names:
                if a != b and (a in t['deps'] or a in t['hyp_stmts']):
                    edges.append(dict(a=a, b=b, kind='uses' if a in t['deps'] else 'hyp', door=False))
        if b in L['S']:
            for a in names:
                if a in L['T'] and L['T'][a]['concl_head'] == b:
                    edges.append(dict(a=a, b=b, kind='concl', door=b == V.TERMINAL))
    return nodes, edges


def petrie_data():
    """`cox`, `srmMat`, `foldA`, `foldB` and the first root of each of the eight `rings`, read from PetrieRings.lean;
    the rings are checked here to be the orbits of `cox` (`ring_step`), so the page can compute them."""
    with open(V.P('YMGap', 'PetrieRings.lean'), encoding='utf-8') as f:
        t = f.read()

    def mat(name, rows):
        m = re.search(r'^def ' + name + r' : Matrix \(Fin ' + str(rows) + r'\) \(Fin 8\) ℤ := !!\[(.*?)\]', t, re.S | re.M)
        return [[int(x) for x in r.split(',')] for r in m.group(1).split(';')]
    cox, srm, fa, fb = mat('cox', 8), mat('srmMat', 8), mat('foldA', 4), mat('foldB', 4)
    i = t.index('def rings : List')
    j = t.index('\n\n', i)
    rings = [[[int(x) for x in e.split(',')] for e in re.findall(r'\[(-?\d+(?:, -?\d+){7})\]', line)]
             for line in t[i:j].split('\n')[1:] if line.strip()]
    mv = lambda M, v: [sum(M[r][c] * v[c] for c in range(len(v))) for r in range(len(M))]
    ok = len(rings) == 8 and all(len(r) == 30 for r in rings) and all(
        mv(cox, r[k]) == r[(k + 1) % 30] for r in rings for k in range(30))
    if not ok:
        raise SystemExit('PetrieRings.rings is not the orbits of cox as read')
    return {'cox': cox, 'srm': srm, 'fa': fa, 'fb': fb, 'seeds': [r[0] for r in rings]}


def main():
    L = V.lean()
    nodes, edges = path_map()
    secs, which = proofpath_doc()
    petrie = petrie_data()
    pp_thms = L['by_module'].get('YMGap.ProofPath', [])
    n_sorry = sum(1 for n in pp_thms if L['T'][n]['sorry'])
    n_live = sum(1 for n in pp_thms if not L['T'][n]['sorry'] and L['T'][n]['reaches_sorry'])
    n_proved = len(pp_thms) - n_sorry - n_live
    n_doors = sum(1 for n in pp_thms if L['T'][n]['concl_head'] == V.TERMINAL)

    doc_note = ''
    if which == 'HEAD':
        doc_note = (f'<p class="note"><code>YMGap/ProofPath.lean</code> on disk has lines no commit holds yet (another session\'s '
                    f'work): its docstring differs from the committed one. The passages quoted on this page are the committed '
                    f'docstring (<code>git show HEAD</code>); the statuses are the Lean reading\'s.</p>')

    r8h, r8 = plan_row('Routes to the terminal', 'R8')
    r8hh, r8hr = plan_row('Routes to the terminal', 'R8ʰ')
    r8ch, r8c = plan_row('Routes to the terminal', 'R8ᶜ')

    body = []
    # --------------------------------------------------------------------------------------------- 0 · the path
    body.append(f'''<section id="top">
<h2>The proof path: named open steps, the assembly proved</h2>
<p class="lede"><code>YMGap/ProofPath.lean</code> (2026-11-21) writes one path to the terminal as a skeleton. Each open step is a theorem
whose proof is <code>sorry</code>, with a name; everything between those steps and the terminal is proved. The file is imported by
nothing, so the default target has no <code>sorry</code>. On this path the terminal rests on the named steps: <b>it is not proved</b>.
Part I goes through the stiffness door: reference cells (P1), one doubling of a cell (P2, the core), decorrelation (P3), and, for a group
with several components, P4. Part II reads the code compression as gravity's squeeze on <code>E₈</code> (G, with the cube route's S5).
Part III asks the step's angle to sit at a corner <code>π/n</code> with <code>n ≤ 6</code> (H′). Part IV cuts P4 to the flux sectors and puts
the stiffness line on centre twists. Part V reads the squeeze as a boost in light-cone coordinates.</p>
<div class="stats">
<div class="stat"><b>{len(pp_thms)}</b><span>theorems of ProofPath in the reading</span></div>
<div class="stat"><b>{n_sorry}</b><span>of them proved by <code>sorry</code> (the named steps)</span></div>
<div class="stat"><b>{n_live}</b><span>proved from those steps</span></div>
<div class="stat"><b>{n_proved}</b><span>proved, no <code>sorry</code> below</span></div>
<div class="stat"><b>{n_doors}</b><span>conclude the terminal</span></div></div>
{doc_note}
<div class="chart"><h4>The path, read from the theorems of the Lean reading</h4>
<div class="cap">A box is a theorem or a statement with its status as Lean's output gives it (hover for the full name). An arrow
<code>a → b</code>: the proof of <code>b</code> uses <code>a</code>, or <code>a</code> is a hypothesis of <code>b</code> (dashed), or the theorem
<code>a</code> concludes the statement <code>b</code>; blue arrows conclude the terminal. The left column is the open steps. The bold words on
each box are this page's labels; the names under them are Lean's.</div>
<div id="map-svg"></div>
<div class="legend"><span style="color:var(--open)"><i></i>the sorry (a named open step)</span>
<span style="color:var(--live)"><i></i>from the sorry</span><span style="color:var(--sealed)"><i></i>proved</span>
<span style="color:var(--equiv)"><i></i>hypothesis (nothing proves it)</span><span style="color:var(--door)"><i class="ln"></i>concludes the terminal</span></div></div>
<h3>The named open steps</h3>
{stmt_list(STEPS)}
<p class="note">P4 is the step for groups like <code>SO(3) × ℤ/2</code>, where line A's plain start is false
({V.stmt('TwoComponent.not_ownStart')}) and the terminal at that group is reached from the time defect of its identity part and its
<code>ℤ/2</code> sectors ({V.stmt('CycleDoor.jointExistenceWithGapAt₂_of_SO')}): the page <a href="sectors.html">Line A’s start: ℤ/2 sectors</a>.
S5 and the cube route are on <a href="cube.html">the cube route</a> page.</p>
<div class="written">{part(secs, 'Where this comes from')}{part(secs, 'What we have')}{part(secs, 'The path', open_=True)}{part(secs, 'What each step would take')}</div>
</section>''')

    # ---------------------------------------------------------------------------------------- 1 · the pair
    body.append(f'''<section id="pair">
<h2>1 · Every cell is a pair, and a pair's stiffness is its ergoregion</h2>
<p class="lede">The stiffness door bounds the <b>stiffness</b> of a pinned cell under a twist <code>τ</code>,
<code>2 log Z(1) − log Z(τ) − log Z(τ⁻¹)</code>, the second difference of its free energy in the twist. Any three positive numbers
are a pair of levels: put <code>x + y = Z(1)</code> and <code>x − y = √(Z(τ) Z(τ⁻¹))</code>; then the second difference is
<code>−2 log((x − y)/(x + y))</code> ({V.stmt('StiffnessPair.secondDiff_eq_velocity')}), for every cell and every twist with no
hypothesis ({V.stmt('StiffnessPair.stiffness_eq_pairStiff')}). For a pair closed through a twist carried by the excited level,
<code>x + y cos θ</code>, minus the second derivative of the logarithm at zero twist is <code>y/(x + y)</code>
({V.stmt('ErgoStiffness.neg_deriv2_log_twistTrace')}); for the Kerr hole whose horizons are <code>x</code> and <code>y</code> that number is the
equatorial thickness of the ergoregion over the radius of the ergosurface ({V.stmt('ErgoStiffness.pairStiff_eq_ergo')}). So the quantity
the door bounds is the ergoregion's share.</p>
<div class="grid2">
<div class="chart"><h4>The pair as a Kerr hole, in section</h4>
<div class="cap">Outer horizon <code>x = 1</code>, inner horizon <code>y</code>; the ergosurface <code>ergoOut M a² cos θ = M + √(M² − a² cos²θ)</code>
with <code>M = (x + y)/2</code>, <code>a² = xy</code>: at the pole it meets the outer horizon (<code>ergoOut_pole</code>), at the equator it is at
<code>x + y</code> (<code>ergoOut_equator</code>), so the equatorial thickness is <code>y</code> (<code>ergo_thickness</code>). Shaded: the
ergoregion. Drawn with <code>r</code> as the distance on the page.</div>
<div class="controls"><div class="ctl"><label>inner level y / x <b id="eyv"></b></label><input type="range" id="ey" min="0" max="0.99" step="0.01" value="0.4"></div></div>
<div id="ergo"></div><div class="stats" id="st-ergo"></div></div>
<div class="chart"><h4>A cell under a twist, read as a pair (a model)</h4>
<div class="cap">Three partition functions chosen with the sliders, <code>Z(1) = 1</code>; the section on the left is drawn for the pair they
make. The page forms <code>pairX</code>, <code>pairY</code> and compares the second difference with <code>−2 log velocity</code>
(<code>secondDiff_eq_velocity</code>). That <code>√(Z(τ)Z(τ⁻¹)) ≤ Z(1)</code> holds for a pinned cell is not proved (StiffnessPair, "What is
not here"); here it holds because the sliders stop at zero.</div>
<div class="controls"><div class="ctl"><label>log Z(τ)/Z(1) <b id="ltv"></b></label><input type="range" id="lt" min="-4" max="0" step="0.01" value="-0.6"></div>
<div class="ctl"><label>log Z(τ⁻¹)/Z(1) <b id="liv"></b></label><input type="range" id="li" min="-4" max="0" step="0.01" value="-0.9"></div></div>
<div><button class="btn" id="cellpair">draw this cell's pair on the left</button></div>
<div class="stats" id="st-cell"></div></div>
</div>
<p class="lede">The doors of the stiffness line were asked of every simple group, and <code>SO(3) × ℤ/2</code> refutes their inputs
(<code>SO3Defect</code>). <code>StiffnessConnected</code> asks the same three inputs of the simple <b>connected</b> groups only, with doors to the
terminal at those groups ({V.stmt('StiffnessConnected.jointExistenceWithGapConnected_of_reference')}); a group with two components is
outside them ({V.stmt('ConnectedStart.not_connected₂')}). Part I of the path is the third of these doors with its inputs split into P1–P3.</p>
{V.lean_card(['ErgoStiffness.ergo_thickness', 'ErgoStiffness.neg_deriv2_log_twistTrace', 'ErgoStiffness.pairStiff_eq_ergo', 'ErgoStiffness.pairStiff_odds', 'StiffnessPair.secondDiff_eq_velocity', 'StiffnessPair.stiffness_eq_pairStiff', 'StiffnessConnected.jointExistenceWithGapConnected_of_reference'], 'The pair in Lean')}
</section>''')

    # ------------------------------------------------------------------------------------- 2 · one doubling
    body.append(f'''<section id="double">
<h2>2 · One doubling of a pair: <code>h ↦ 2 log cosh(h/2)</code></h2>
<p class="lede">For a pair, doubling the period squares both levels, and the stiffness <code>h = −2 log((x − y)/(x + y))</code> goes to exactly
<code>2 log cosh(h/2)</code> ({V.stmt('StiffnessPair.doorStiff_double')}). The drop is <code>2 log(2/(1 + e^(−h)))</code>
({V.stmt('StiffnessPair.two_log_cosh_eq')}): while the pair is stiff it is close to, and never more than, <code>2 log 2</code>
({V.stmt('ProofPath.pair_drop_le')}): a bounded drop per doubling, a linear flow in the logarithm of the scale. Once <code>h</code> is small
the new value is at most <code>h²/4</code> ({V.stmt('ProofPath.pair_double_le_sq')}), so after <code>j</code> doublings
<code>h ≤ 4(h₀/4)^(2^j)</code> ({V.stmt('ProofPath.pair_iterate_collapse')}): doubly exponential. A pair in the period obeys P2's law exactly,
with <code>δ = 2 log(2/(1 + e^(−θ)))</code> ({V.stmt('ProofPath.pair_one_doubling')}). P2 asks the same of a cell doubled <b>in space</b>, at every
coupling and side, for the worst pin; that is open.</p>
<div class="controls"><div class="ctl"><label>starting stiffness h₀ <b id="h0v"></b></label><input type="range" id="h0" min="0.05" max="14" step="0.01" value="9"></div>
<div class="ctl"><label>threshold θ <b id="thv"></b></label><input type="range" id="th" min="0.05" max="6" step="0.01" value="1.5"></div></div>
<div class="grid2">
<div class="chart"><h4>The map and its iteration</h4><div class="cap"><code>2 log cosh(h/2)</code> (blue) against the diagonal; the two proved bounds
<code>h − 2 log 2</code> (orange, dashed: the new value is at least this) and <code>h²/4</code> (green, dashed: at most this). The staircase is the
iteration from <code>h₀</code>.</div><div id="dbl-map"></div></div>
<div class="chart"><h4>The stiffness after j doublings</h4><div class="cap">The iterates (blue, log scale), the bound <code>4(h₀/4)^(2^j)</code> of
<code>pair_iterate_collapse</code> (green, dashed; it says something only once <code>h₀ &lt; 4</code>) and the threshold <code>θ</code>.</div><div id="dbl-it"></div></div>
</div>
<div class="stats" id="st-dbl"></div>
<p class="note">The last tile is <code>iteratesFrom_of_oneDoubling</code>'s factor: with <code>OneDoublingAt g θ δ</code>, a cell of stiffness <code>h₀</code> reaches
<code>θ</code> within the side factor <code>2^⌈(h₀ − θ)/δ⌉</code>; no rate is asked of <code>δ</code>. For the pair, with <code>δ</code> the drop at <code>θ</code>.</p>
{V.lean_card(['StiffnessPair.doorStiff_double', 'StiffnessPair.two_log_cosh_eq', 'ProofPath.pair_drop_le', 'ProofPath.pair_double_le_sq', 'ProofPath.pair_collapse', 'ProofPath.pair_iterate_collapse', 'ProofPath.pair_one_doubling', 'ProofPath.OneDoublingAt', 'ProofPath.iteratesFrom_of_oneDoubling'], 'One doubling in Lean')}
</section>''')

    # ----------------------------------------------------------------------------------- 3 · the time half
    body.append(f'''<section id="time">
<h2>3 · The time half on their kernel, and the hole compressed to a dot</h2>
<p class="lede">A Kerr hole, two horizons <code>y &lt; x</code>, is past the cusp, <code>4 &lt; (x + y)²/(xy)</code>, and the stiffness of its ladder
value is its pair stiffness ({V.stmt('ProofPath.kerr_hole_start')}): the start is automatic at the bottom rung. Doubling the period squares
the two levels; scaled to <code>x = 1</code> the inner horizon goes from <code>y</code> to <code>y²</code>, <code>y⁴</code>, …, and the hole's stiffness tends
to zero ({V.stmt('ProofPath.kerr_hole_to_dot')}): the inner level vanishes against the outer and the hole compresses to <b>the dot</b>, one level,
stiffness zero ({V.stmt('ProofPath.dot_stiff')}). In the ladder variable <code>s = (x + y)²/(xy)</code> the stiffness is
<code>ladderStiff s = log(s/(s − 4))</code> and the doubling is <code>s ↦ (s − 2)²</code>: the two laws are one
({V.stmt('ProofPath.pair_law_ladderStiff')}). Their kernel's time direction obeys the tick as an inequality, <code>(s(N) − 2)² ≤ s(2N)</code>
({V.stmt('BlockAndCurve.wilson_tick')}), at every coupling and on every spatial torus, so a time ladder past the cusp has stiffness falling at least
as a pair's ({V.stmt('ProofPath.wilson_stiff_double')}), doubly exponentially along <code>2^j N₀</code> ({V.stmt('ProofPath.wilson_stiff_collapse')}).</p>
<div class="open-note"><b>Not proved: the start.</b> In the docstring's words: "a period <code>N₀</code> of bounded physical size, uniformly in the
volume, at which the time ladder is past the cusp by a fixed margin. In a large box at a fixed physical period the many excited states pull
<code>s</code> toward <code>2</code>, and a start that waits for the volume (<code>N₀ ≈ log(volume)/m</code>) gives a rate that falls like
<code>1/log(volume)</code>." The start in a box of bounded size is the space half, P1–P3.</div>
<div class="controls"><div class="ctl"><label>inner level y / x of the pair <b id="ryv"></b></label><input type="range" id="ry" min="0.02" max="0.98" step="0.005" value="0.8"></div>
<div class="ctl"><label>doublings of the period j <b id="rjv"></b></label><input type="range" id="rj" min="0" max="6" step="1" value="0"></div></div>
<div class="grid2">
<div class="chart"><h4>The hole after j doublings (turn it by dragging)</h4><div class="cap">Outer horizon (blue) <code>r = x = 1</code>, inner horizon
(orange) <code>r = y^(2^j)</code>, ergosurface (yellow) <code>ergoOut</code>, a quarter cut away; the hole has <code>2M = x + y</code>, <code>a² = xy</code>
(<code>KerrOrbits</code>), drawn in the coordinates of the model page, <code>ρ = √(r² + a²) sin θ</code>, <code>z = r cos θ</code>. As <code>j</code>
grows the spin and the inner horizon go to zero: the dot at the centre.</div>{CANVAS.format(id='cv-hole', label='The Kerr hole of the pair after j doublings')}<div class="stats" id="st-hole"></div></div>
<div class="chart"><h4><code>ladderStiff s = log(s/(s − 4))</code> and the pair's orbit</h4><div class="cap">The curve (log–log); the points are the pair at the
periods <code>N, 2N, 4N, …</code>, where <code>s ↦ (s − 2)²</code> exactly. On their kernel <code>s(2N)</code> is at least that, so its points lie at or to the right
of these.</div><div id="ls-curve"></div></div>
</div>
<div id="ls-table"></div>
{V.lean_card(['ProofPath.kerr_hole_start', 'ProofPath.dot_stiff', 'ProofPath.kerr_hole_to_dot', 'ProofPath.pair_law_ladderStiff', 'BlockAndCurve.wilson_tick', 'ProofPath.wilson_stiff_double', 'ProofPath.wilson_stiff_collapse'], 'The time half in Lean')}
</section>''')

    # ------------------------------------------------------------------------------------------ 4 · the flow
    body.append(f'''<section id="flow">
<h2>4 · Their running as a Ricci flow; the flow, then the core</h2>
<p class="lede">Their renormalisation group runs the coupling down to their reference level at the one-loop rate, which is the Ricci flow of the
group's metric ({V.stmt('RicciFlow.hatBeta_coarse')}; the flow is <code>β ↦ bar − slope · σ</code> at log-dilation <code>σ</code>,
{V.stmt('RicciFlow.flow_flowTime')}). Wherever on the flow, one doubling of the scale lowers the coupling by exactly <code>slope · log 2</code>
({V.stmt('ProofPath.flow_doubling_step')}), a positive number at a simple group ({V.stmt('ProofPath.flowStep_pos')}). P2 with its drop named as that
step is {V.stmt('ProofPath.FollowsFlowConnected')}: a doubling lowers a cell's stiffness by <code>c</code> times the step while it is above
<code>θ</code>. It is P2 with the drop named, so at least as strong as P2 ({V.stmt('ProofPath.oneDoubling_of_followsFlow')}); its door is
{V.stmt('ProofPath.jointExistenceWithGapConnected_of_flow')}. Below <code>θ</code> the bottom rung asks the cell to act as its core pair,
{V.stmt('ProofPath.StiffCorePairAt')}. With both, {V.stmt('ProofPath.flow_then_core')}: a side <code>R′ ≤ M R</code> brings any cell to
<code>θ</code>, and <code>j</code> more doublings bring it to <code>4(θ/4)^(2^j)</code>.</p>
{reading("at weak coupling P2's drop per doubling is the flow's step.")}
{reading("Why two phases: in the stiff regime the pair law would drop the stiffness by nearly `2 log 2` per doubling, faster than the running's step `slope · log 2` at `c = 1` whenever `slope < 2`, so above `θ` the flow is the right law and the core's law only below it.")}
<div class="controls"><div class="ctl"><label>stiffness of the reference cells h₀ <b id="fhv"></b></label><input type="range" id="fh" min="0" max="3" step="0.01" value="1.5"></div>
<div class="ctl"><label>slope (their <code>slopeConstant</code>) <b id="fsv"></b></label><input type="range" id="fs" min="0.05" max="3" step="0.001" value="0.836"></div>
<div class="ctl"><label>rate c of <code>StiffFollowsFlowAt</code> <b id="fcv"></b></label><input type="range" id="fc" min="0.1" max="3" step="0.01" value="1"></div>
<div class="ctl"><label>threshold θ (≤ 4) <b id="ftv"></b></label><input type="range" id="ft" min="0.1" max="4" step="0.01" value="2"></div></div>
<div class="chart"><h4>The two open laws, and what <code>flow_then_core</code> gives (a model)</h4><div class="cap">Blue: a cell that meets both
hypotheses with equality, <code>h − c · slope · log 2</code> per doubling (kept at <code>θ</code> by <code>max θ</code>, as <code>OneDoublingAt</code> has it) and
then <code>h ↦ 2 log cosh(h/2)</code> below <code>θ</code>. Green, dashed: the theorem's bound <code>4(θ/4)^(2^j)</code> from the doubling at which <code>θ</code> is
reached. Purple, dashed: the pair law from the start, for the comparison of the reading above. The default slope <code>0.836</code> is the docstring's
value for SU(3) in their normalisation (<code>casimir = 2N² = 18</code>, README; not in Lean); <code>h₀</code> is on a log slider, 1 to 1000.</div>
<div id="flow-plot"></div><div class="stats" id="st-flow"></div></div>
{V.lean_card(['RicciFlow.flow_flowTime', 'ProofPath.flow_doubling_step', 'ProofPath.flowStep_pos', 'ProofPath.StiffFollowsFlowAt', 'ProofPath.FollowsFlowConnected', 'ProofPath.oneDoubling_of_followsFlow', 'ProofPath.StiffCorePairAt', 'ProofPath.flow_then_core', 'ProofPath.jointExistenceWithGapConnected_of_flow'], 'The flow and the core in Lean')}
</section>''')

    # ----------------------------------------------------------------------------------- 5 · Part IV, the centre
    body.append(f'''<section id="centre">
<h2>5 · Part IV: the centre cut, and the <code>ℤ/2</code> centre as the core pair</h2>
<p class="lede">A centre twist in the time direction is a phase in imaginary time: the twisted partition functions are the Fourier transform of
the electric-flux sectors, each sector is nonnegative, and phase closure selects the sector with no flux. Cut along it, P4 asks the sectors'
time defects at a group with several components ({V.stmt('ProofPath.SectorDefectsAt')}, {V.stmt('ProofPath.componentsSectorDefects')}), and the
terminal at that group follows ({V.stmt('ProofPath.jointExistenceWithGapAt_of_sectorDefects')}). The stiffness line on centre twists:
<code>centreStiff = 2 log Z − log Z(z^k) − log Z(z^(−k))</code>; the vortex deficit is at most half its mean, with no hypothesis
({V.stmt('ProofPath.deficit_le_stiff')}, {V.stmt('ProofPath.phiAt_le_centreStiff')}); its area decay ({V.stmt('ProofPath.CentreStiffArea')}, open)
gives the confinement half ({V.stmt('ProofPath.vortexArea_of_centreStiff')}). For the centre <code>ℤ/2</code> on their torus of even side,
<code>Z(z) = Z₀ − Z₁</code> ({V.stmt('ProofPath.twisted_two')}), and the centre stiffness is exactly the door stiffness of the pair (no flux, flux)
({V.stmt('ProofPath.centre_pair_two')}, {V.stmt('ProofPath.centreStiff_two')}): the bottom rung's core pair is the pair of the two flux sectors.</p>
<div class="grid2">
<div class="chart"><h4>The two flux sectors as a pair (a model)</h4><div class="cap">Sector weights <code>Z₀</code> (no flux) and <code>Z₁</code> (flux)
chosen with the slider, <code>Z₀ = 1</code>. The section is the Kerr pair of section 1 with horizons <code>Z₀</code>, <code>Z₁</code>: the pair that
<code>centre_pair_two</code> makes of <code>Z(1) = Z₀ + Z₁</code> and <code>Z(z) = Z(z⁻¹) = Z₀ − Z₁</code>.</div>
<div class="controls"><div class="ctl"><label>flux sector Z₁ / Z₀ <b id="zfv"></b></label><input type="range" id="zf" min="0" max="0.95" step="0.005" value="0.2"></div></div>
<div id="ctr-pic"></div></div>
<div class="chart"><h4>The deficit against the centre stiffness</h4><div class="cap">For <code>q = 2</code>: the vortex deficit
<code>Φ = Z₁/(Z₀ + Z₁)</code> (blue) and the bound of <code>deficit_le_stiff</code>, <code>(1/4) · centreStiff</code> (orange), against
<code>Z₁/Z₀</code>.</div><div id="ctr-plot"></div><div class="stats" id="st-ctr"></div></div>
</div>
<div class="open-note">The docstring, plainly: "The no-flux half is not a centre statement … at <code>SU(N)</code> it is the gap of the colour-neutral
states, the glueball gap. Phase closure removes the flux sectors from the problem and leaves that gap as it was. The centre stiffness's area decay
is 't Hooft's confinement criterion at bounded physical size, not proved here either." The sectors themselves are on the page
<a href="sectors.html">Line A’s start: ℤ/2 sectors</a> and on <a href="area.html">the area page</a>.</div>
{V.lean_card(['ProofPath.SectorDefectsAt', 'ProofPath.componentsSectorDefects', 'ProofPath.jointExistenceWithGapAt_of_sectorDefects', 'ProofPath.components', 'ProofPath.deficit_le_stiff', 'ProofPath.twisted_two', 'ProofPath.centre_pair_two', 'ProofPath.centreStiff_two', 'ProofPath.CentreStiffArea', 'ProofPath.vortexArea_of_centreStiff', 'ProofPath.jointExistenceWithGap_of_centreStiff'], 'The centre cut in Lean')}
</section>''')

    # ---------------------------------------------------------------------------------------- 6 · the squeeze
    body.append(f'''<section id="squeeze">
<h2>6 · Part II: the code compression as gravity's squeeze, and Part V: the light cone</h2>
<p class="lede">A point <code>x</code> of the icosians <code>ℤ[φ]⁴</code> (with the form <code>A</code>, <code>E₈</code>) has two squared lengths,
<code>par = A + Bφ</code> and <code>perp = A + Bψ</code>, whose product is the integer <code>N = A² + AB − B²</code>, at least one for every point but
zero ({V.stmt('CubeSkeleton.horizons_bound')}): a pair of horizons held together. One level up multiplies <code>par</code> by <code>φ²</code> and
<code>perp</code> by <code>φ⁻²</code> and keeps <code>N</code> ({V.stmt('ProofPath.gravity_squeeze')}), so the touch angle <code>½ log(par/perp)</code>
grows by <code>2 log φ</code> per level ({V.stmt('CubeSkeleton.touchE_up')}). The ergospheres of the hole with those horizons touch at the imaginary
angle <code>i · touch</code> ({V.stmt('CubeSkeleton.e8_ergo_touch')}). The ladder value of the pair is the cusp plus a weak term,
<code>4 cosh²(touch) = 4 + 5B²/N</code> ({V.stmt('ProofPath.cusp_add_weak')}); <code>B = 0</code> exactly when <code>par = perp</code>
({V.stmt('ProofPath.perfect_iff')}), and a defect stands above the cusp by at least <code>5/N</code> ({V.stmt('ProofPath.weak_floor')}). On the rungs
the stiffness takes only the values <code>1/(1 + φ^(4k) par/perp)</code> ({V.stmt('ErgoStiffness.stiffE_iterate')}): it holds, then drops a rung.</p>
<p class="quote">The thesis's reading, as the docstring records it: the fold <code>E₈ → H₄ ⊕ φH₄</code> carries electromagnetism on the parallel
<code>H₄</code> and gravity on the perpendicular <code>φH₄</code>; the weak force is the ramification of <code>ℚ(√5)</code> at <code>5</code>. "The force
assignments are identifications throughout."</p>
<div class="controls" id="ico-in"></div>
<div class="controls"><span>a point:</span><span id="ico-pre"></span></div>
<div class="controls"><div class="ctl"><label>levels up k <b id="kkv"></b></label><input type="range" id="kk" min="0" max="12" step="1" value="1"></div></div>
<div class="grid2">
<div class="chart"><h4>The two ergospheres touching</h4><div class="cap">Left: the section of the hole with horizons <code>par</code>, <code>perp</code> of
<code>up^k x</code> (scaled to <code>M = 1</code>): outer and inner ergosurfaces <code>M ± √(M² − a² cos²θ)</code> (<code>ergoOut</code>, <code>ergoIn</code>).
Right: the same two radii continued to the imaginary angle <code>θ = iu</code>, <code>cos θ = cosh u</code>; they close at <code>r = M</code> exactly at
<code>u = touch</code> (<code>e8_ergo_touch</code>).</div><div id="sq-touch"></div></div>
<div class="chart"><h4>The stiffness on its rungs</h4><div class="cap">The rungs <code>stiffE(up^k x) = 1/(1 + φ^(4k) par/perp)</code> of
<code>stiffE_iterate</code> on a log scale, a ladder whose rungs are <code>φ⁴</code> apart in the odds (<code>stiffE_odds</code>); the point stands on
rung <code>k</code>. Between two rungs there is nothing: the touch moves only by whole steps of <code>2 log φ</code>.</div><div id="sq-rungs"></div></div>
</div>
<div class="grid2">
<div class="chart"><h4>The squeeze, level by level</h4><div class="cap"><code>par</code> (blue) and <code>perp</code> (orange) of <code>up^k x</code>, log scale,
from <code>gravity_squeeze</code>; their product <code>N</code> (green) is the same at every level (<code>norm_up_iterate</code>, checked on the integers).</div><div id="sq-pp"></div></div>
<div class="chart"><h4>The ladder value: the cusp plus the weak term</h4><div class="cap"><code>4 + 5B_k²/N</code> at each level, from the integers
<code>B_k</code> of <code>up^k x</code> (<code>cusp_add_weak_iterate</code>), against the cusp <code>4</code>.</div><div id="sq-lad"></div></div>
</div>
<div class="stats" id="st-sq"></div>
<h3>What G asks of their kernel (open)</h3>
<p class="lede">{V.stmt('ProofPath.weakAboveCusp_connected')}: along every family of a simple connected group, at all large lattices, some period
<code>N</code> has their cube-fixed ratio <code>sA(N) ≥ 4 + 5B_k²/N(x₀)</code> for a fixed point <code>x₀ ≠ 0</code> with <code>perp ≤ par</code>, with
<code>2k ≥ c · aN + 2</code>. It is {V.stmt('CubeSkeleton.A1gReadsE8At')} word for word ({V.stmt('ProofPath.weakAboveCusp_iff_readsE8')}; the
docstrings call it <code>E8Touch.A1gReadsE8At</code>, after its module), and with S5 it gives the cube route's gap
({V.stmt('ProofPath.cubeTransferGapAt_of_squeeze')}). The chart is the threshold G sets for the point above, at a rate <code>c</code>; nothing places
their kernel's <code>sA</code> on it.</p>
<div class="controls"><div class="ctl"><label>rate c <b id="gcv"></b></label><input type="range" id="gc" min="0.1" max="6" step="0.05" value="1"></div></div>
<div class="chart"><h4>The threshold against the physical period aN</h4><div class="cap"><code>4 + 5B_k²/N</code> at the least <code>k</code> with
<code>2k ≥ c · aN + 2</code>, log scale.</div><div id="sq-g"></div></div>
<h3>Part V: the light cone</h3>
<p class="lede">A pair of levels is a point in light-cone coordinates: its velocity <code>(x − y)/(x + y)</code> is <code>tanh</code> of its rapidity
({V.stmt('SurfaceGravity.velocity_param')}), and doubling the period adds the rapidity to itself ({V.stmt('SurfaceGravity.velocity_sq')}). On the
<code>E₈</code> lattice the coordinates are <code>(par, perp)</code> and the mass is <code>N = par · perp</code>. The lattice meets the light cone only at the
vacuum, every other point has <code>par · perp ≥ 1</code>, and the squeeze keeps it ({V.stmt('ProofPath.matter_minus_light')}); every point off the
vacuum moves strictly inside the cone ({V.stmt('ProofPath.velocity_lt_one')}). One level of the squeeze is a boost of speed <code>√5/3</code>, rapidity
<code>2 log φ</code> ({V.stmt('ProofPath.squeeze_speed')}), composed by the relativistic law ({V.stmt('ProofPath.squeeze_boost')}); <code>v² = 5B²/(5B² + 4N)</code>
({V.stmt('ProofPath.velocity_sq_E8')}), so off the perfect lattice the speed is at least <code>√(5/(5 + 4N))</code> ({V.stmt('ProofPath.weak_speed_floor')}).
The open reading {V.stmt('ProofPath.SliceReadsBoost')} gives the light-cone floor ({V.stmt('ProofPath.familySliceVelocity_of_readsBoost')}) and, with
{V.stmt('TimeDefectRoute.SliceTransferBridge')}, the terminal ({V.stmt('ProofPath.jointExistenceWithGap_of_readsBoost')}).</p>
<div class="grid2">
<div class="chart"><h4>The point's orbit in light-cone coordinates</h4><div class="cap">Log–log axes <code>par</code>, <code>perp</code>: the light cone is at
infinity on both axes, the mass shells <code>par · perp = N</code> are the straight lines of slope <code>−1</code>, the shell <code>N = 1</code> (orange) bounds the
lattice's matter cone. The points are <code>up^k x</code> for <code>k = −4 … 8</code> (<code>gravity_squeeze</code>): the squeeze slides the point along its
shell by the rapidity <code>2 log φ</code>.</div><div id="lc-svg"></div></div>
<div class="chart"><h4>The velocity, level by level</h4><div class="cap"><code>v = (par − perp)/(par + perp)</code> of <code>up^k x</code> (blue), from the two
lengths; <code>√(5B²/(5B² + 4N))</code> from the integers (rings, <code>velocity_sq_E8</code>); the floor <code>√(5/(5 + 4N))</code> (green) and the speed
of light <code>1</code>.</div><div id="lc-v"></div></div>
</div>
<div class="stats" id="st-lc"></div>
{V.lean_card(['ProofPath.gravity_squeeze', 'ProofPath.norm_up_iterate', 'ProofPath.perfect_iff', 'ProofPath.weak_floor', 'ProofPath.cusp_add_weak', 'ProofPath.cusp_add_weak_iterate', 'CubeSkeleton.horizons_bound', 'CubeSkeleton.touchE_up', 'CubeSkeleton.e8_ergo_touch', 'CubeSkeleton.four_cosh_sq_touchE', 'ErgoStiffness.stiffE_iterate', 'ErgoStiffness.stiffE_odds', 'ProofPath.WeakAboveCuspAt', 'ProofPath.weakAboveCusp_iff_readsE8', 'ProofPath.cubeTransferGapAt_of_weak', 'ProofPath.matter_minus_light', 'ProofPath.squeeze_speed', 'ProofPath.squeeze_boost', 'ProofPath.velocity_sq_E8', 'ProofPath.weak_speed_floor', 'ProofPath.SliceReadsBoost', 'ProofPath.jointExistenceWithGap_of_readsBoost'], 'The squeeze and the light cone in Lean')}
</section>''')

    # ------------------------------------------------------------------------------------------ 7 · the depth
    body.append(f'''<section id="depth">
<h2>7 · Part II: the depth, two counts, and the Planck cell</h2>
<p class="lede">How many levels <code>k</code> per unit of physical period? <code>RootRate c</code> is G at a fixed rate. Two counts were tried:
{V.stmt('ProofPath.AllRootsRate')} (<code>n = 240</code>, every root of <code>E₈</code>) and {V.stmt('ProofPath.GravityRootsRate')} (<code>n = 214</code>,
<code>240 − 26</code>); the first implies the second ({V.stmt('ProofPath.gravityRoots_of_allRoots')}), and each gives G and the terminal at connected
groups with S5. Against their running: from their reference level to the end of the flow there are more than 240 golden rungs at every group with
<code>slope ≤ 5000</code> ({V.stmt('ProofPath.depth_gt')}, from {V.stmt('RicciFlow.extinction_gt')}), so neither count is the depth of their families.
With the Planck cell as a second scale, <code>planckCoupling = n · slope · log φ</code>: from the Planck cell to the end of the flow is exactly
<code>n log φ</code> ({V.stmt('ProofPath.planck_depth')}); for every family their theorem delivers, the Planck cell is coarser than their reference
level by more than <code>(6.5·10⁵ − β_P)/slope</code> ({V.stmt('ProofPath.planckTime_gt')}); a gap <code>φ^(−n)</code> per Planck length is
<code>e^(−bar/slope)</code> per unit of their length, whatever <code>n</code> ({V.stmt('ProofPath.planck_gap_eq')}).</p>
<p class="quote">The docstring, on the counts as rates (physics, not Lean): "So both readings, as rates in their units, are expected false by that
margin." And: "The count places the Planck cell and leaves G as it is, with its rate per family."</p>
<div class="controls"><div class="ctl"><label>slope (their <code>slopeConstant</code>) <b id="dsv"></b></label><input type="range" id="ds" min="-1.3" max="3.7" step="0.001" value="-0.0778"></div>
<div class="ctl"><label>bar (their reference coupling) <b id="dbv"></b></label><input type="range" id="db" min="5.813" max="8" step="0.001" value="6.0"></div>
<div><span>n:</span> <span id="dn"></span> <span>group:</span> <span id="dg"></span></div></div>
<div class="grid2">
<div class="chart"><h4>The coupling along the flow, from their reference level</h4><div class="cap"><code>β = bar − slope · σ</code> against the log-dilation
<code>σ</code> toward coarser lattices (<code>flow_flowTime</code>), log scale in <code>β</code>. Marked: the Planck coupling <code>β_P</code> at
<code>σ = planckTime</code>; shaded: where the inequality of <code>reference_weak</code> fails (computed from its formula, right).</div><div id="dp-flow"></div></div>
<div class="chart"><h4>The inequality of <code>reference_weak</code></h4><div class="cap"><code>exp((log log b)²)/√b</code> against <code>b</code> (log–log); their
<code>History</code> has it at most <code>1</code> at <code>bar</code>. The page finds where it is at most one by bisection.</div><div id="dp-rw"></div></div>
</div>
<div class="stats" id="st-dp"></div>
<p class="note">The SU(2) and SU(3) buttons set <code>slope = 11 · casimir/(24π²)</code> (RicciFlow's <code>slopeConstant</code>) with <code>casimir = 2N²</code>, their
normalisation as the docstring reads it from the README; that value is not in Lean.</p>
{V.lean_card(['ProofPath.RootRate', 'ProofPath.gravityRoots_of_allRoots', 'ProofPath.depth_gt', 'RicciFlow.extinction_gt', 'ProofPath.flow_planckTime', 'ProofPath.planck_depth', 'ProofPath.planckTime_gt', 'ProofPath.planck_gap_eq', 'YM.RG.History.reference_weak'], 'The depth in Lean')}
</section>''')

    # ---------------------------------------------------------------------------------------- 8 · the corners
    body.append(f'''<section id="corners">
<h2>8 · Part III: the steps at the mapped corners</h2>
<p class="lede">The <code>(2,3,n)</code> triangle has angles <code>π/2</code>, <code>π/3</code>, <code>π/n</code>. Its angle excess
<code>π(1/n − 1/6)</code> ({V.stmt('LadderGap.excess_eq')}) is positive for <code>n ≤ 5</code> (it lives on the sphere), zero at the hexagon
<code>n = 6</code> (the plane), negative from the Hurwitz triangle <code>(2,3,7)</code> on (the hyperbolic plane). The modular triangle
<code>(2,3,∞)</code> has its corners at <code>i</code> (angle <code>π/2</code>, ladder value <code>0</code>), <code>ρ</code> (<code>π/3</code>, ladder
value <code>1</code>) and the cusp (ladder value <code>4</code>) ({V.stmt('LadderBridge.ladderS_two')}, {V.stmt('LadderBridge.ladderS_three')},
{V.stmt('LadderGap.ladderS_tendsto')}). The link angle of a step is <code>arccos</code> of its link term; at a corner <code>π/n</code> the link term is
<code>cos(π/n)</code> ({V.stmt('ProofPath.linkTerm_of_corner')}). For the strong half-step of norm <code>3</code> the contraction is <code>κ = 3/4</code>
({V.stmt('ProofPath.kappa_of_three')}), and a corner passes when <code>cos²(π/n) ≤ 3/4</code>: exactly for <code>2 ≤ n ≤ 6</code>
({V.stmt('ProofPath.cornerPasses_iff_le_six')}), exactly when the triangle closes, spherical or flat ({V.stmt('ProofPath.cornerPasses_iff_closes')}),
the hexagon on the edge ({V.stmt('ProofPath.cos_sq_hexagon')}) and the heptagon out ({V.stmt('ProofPath.three_quarters_lt_cos_sq_heptagon')}). Zero
coupling is the corner <code>i</code> ({V.stmt('ProofPath.linkAngle_zero')}). The open input {V.stmt('ProofPath.CornerClassInput')} asks every family
for a class model of its descent whose link angle is such a corner; the door from it is proved ({V.stmt('ProofPath.jointExistenceWithGap_of_corner')}).</p>
<div class="open-note">The docstring: "The angle is that of the model's link term, not the plaquette letter of their kernel (<code>letterAngle</code>),
which tends to the cusp at their reference coupling." That the model's coupling can sit at a corner coupling is the renormalisation step, not proved.</div>
<div class="controls"><div class="ctl"><label>the third corner π/n, n = <b id="cnv"></b></label><input type="range" id="cn" min="2" max="15" step="1" value="5"></div>
<div><span id="cnpre"></span></div></div>
<div class="grid2">
<div class="chart"><h4 id="tri-h">The (2,3,n) triangle and its tiling</h4><div class="cap" id="tri-cap"></div>
<div id="tri-flat"></div>{CANVAS.format(id='cv-tri', label='The (2,3,n) triangles on the sphere')}<div class="stats" id="st-tri"></div></div>
<div class="chart"><h4>The corner on the circle, and the ladder</h4><div class="cap">The angle <code>π/n</code>, its cosine (the link term) and its ladder
value <code>4cos²(π/n)</code> (<code>PlaquetteAngle.ladder_of_corner</code>) on the line from <code>i</code> through <code>ρ</code> to the cusp. Below:
<code>cos²(π/n)</code> against <code>3/4</code> for every <code>n</code> (green: passes).</div><div id="cn-circ"></div><div id="cn-bars"></div><div class="stats" id="st-cn"></div></div>
</div>
{V.lean_card(['LadderGap.excess_eq', 'ProofPath.linkTerm_of_corner', 'ProofPath.kappa_of_three', 'ProofPath.cos_sq_corner_le', 'ProofPath.cos_sq_hexagon', 'ProofPath.three_quarters_lt_cos_sq_heptagon', 'ProofPath.cornerPasses_iff_le_six', 'ProofPath.cornerPasses_iff_closes', 'ProofPath.linkAngle_zero', 'PlaquetteAngle.ladder_of_corner', 'ProofPath.corner_cells', 'ProofPath.odd_vanishes_at_corners', 'ProofPath.CornerClassInput', 'ProofPath.areaClassInput_of_corner', 'ProofPath.jointExistenceWithGap_of_corner'], 'The corners in Lean')}
<h3>The Miller planes in their cube group</h3>
<p class="lede">Their cube group is the 48 signed permutations of the three space axes, time fixed (<code>YM.Signed</code>: an axis <code>i</code> goes to
<code>perm i</code>, with a sign when <code>flip i</code>). The three colours are the three axes, the vertices of the <code>(111)</code> triangle. A
<b>colour swap</b> is the reflection in the <code>(100)</code> plane of one axis: it keeps every colour, is an involution and commutes with the others
({V.stmt('ProofPath.colourSwap_perm')}, {V.stmt('ProofPath.colourSwap_sq')}, {V.stmt('ProofPath.colourSwap_comm')}). The <b>colour cycle</b> is a third
of a turn about <code>[111]</code>, order three ({V.stmt('ProofPath.colourCycle_order')}): the corner <code>ρ</code>. The <b>quarter turn</b> has order
four and its square is two colour swaps ({V.stmt('ProofPath.quarterTurn_order')}, {V.stmt('ProofPath.quarterTurn_sq')}): the corner <code>i</code>. Every
cube move is a permutation of the colours times colour swaps ({V.stmt('ProofPath.cube_eq_perm_mul_swaps')}).</p>
<div class="controls"><span>apply:</span><span id="cube-btn"></span><button class="btn" id="cube-reset">start again</button></div>
<div class="grid2">
<div class="chart"><h4>The cube and a move (turn it by dragging)</h4><div class="cap">The three <code>(100)</code> sheets in the colours of their axes, the
<code>[111]</code> diagonal, and the <code>(111)</code> triangle on the three axis points: pale where it started, solid where the moves put it, each
vertex in the colour it started with. The moves act by their <code>act</code>; the word is composed on the left.</div>{CANVAS.format(id='cv-cube', label='The cube group acting on the (111) triangle')}</div>
<div class="chart"><h4>The move, written as Lean writes it</h4><div id="cube-text" class="eq"></div><div class="stats" id="st-cube"></div></div>
</div>
<h3>The jitterbugging cell</h3>
<p class="lede">Twelve vertices, colour <code>k</code> at <code>(0, ±1, ±t)</code> cyclically from axis <code>k</code> (<code>jitterA</code>); each colour lies in its
own <code>(100)</code> sheet ({V.stmt('ProofPath.jitterA_sheet')}); the <code>(111)</code> face <code>(0,1,t), (t,0,1), (1,t,0)</code> is equilateral at
every twist ({V.stmt('ProofPath.face_equilateral')}); the colour cycle keeps the twist and moves the colours ({V.stmt('ProofPath.cycle_jitterA')}); the
quarter turn takes one twist to the other ({V.stmt('ProofPath.quarter_jitterA')}), and at the cuboctahedron the two are one cell
({V.stmt('ProofPath.jitter_one')}).</p>
{reading("the Ricci flow compressing the cell is Tom's reading, and the thesis's flow is the Ollivier–Ricci flow on `B₂(167)`, §4.6.6, a different object from the coupling's flow of `RicciFlow`. The twist as a function of the flow's time is not in Lean.")}
<div class="controls"><div class="ctl"><label>twist t <b id="jtv"></b></label><input type="range" id="jt" min="0" max="1" step="0.001" value="0.618"></div>
<div><span id="jpre"></span> <button class="btn" id="jq">show the quarter turn's image</button></div></div>
<div class="chart"><h4>The cell at twist t (turn it by dragging)</h4><div class="cap">Vertices in the colours of their axes; each colour's four vertices
outline its sheet, a rectangle <code>2 × 2t</code>; grey: the eight octant faces, the <code>(+,+,+)</code> one dark. <code>t = 0</code>: they meet in pairs at the
octahedron; <code>t = 1/φ</code>: the icosahedron's three golden rectangles; <code>t = 1</code>: the cuboctahedron. With the button: the images under the
quarter turn <code>quarterV (x, y, z) = (−y, x, z)</code> (black dots), which are the vertices of the other twist <code>jitterB</code> (rings).</div>
{CANVAS.format(id='cv-jit', label='The jitterbugging cell')}<div class="stats" id="st-jit"></div></div>
{V.lean_card(['ProofPath.colourSwap_perm', 'ProofPath.colourSwap_sq', 'ProofPath.colourSwap_comm', 'ProofPath.colourCycle_order', 'ProofPath.quarterTurn_order', 'ProofPath.quarterTurn_sq', 'ProofPath.cube_eq_perm_mul_swaps', 'ProofPath.jitterA_sheet', 'ProofPath.face_equilateral', 'ProofPath.cycle_jitterA', 'ProofPath.flip_jitterA', 'ProofPath.quarter_jitterA', 'ProofPath.jitter_one'], 'The cube group and the cell in Lean')}
</section>''')

    # ------------------------------------------------------------------------------------------ 9 · the braid
    body.append(f'''<section id="braid">
<h2>9 · The eight rings of thirty, the fold, and the braid ladder</h2>
<p class="lede"><code>PetrieRings</code> has an element <code>C</code> of order 30 on the 240 roots of <code>E₈</code> ({V.stmt('PetrieRings.orderOf_cox')}),
with characteristic polynomial <code>Φ₃₀</code> ({V.stmt('PetrieRings.cox_charpoly')}); the roots are eight orbits of thirty, the rings
({V.stmt('PetrieRings.eight_rings')}). On a complex eigenline of <code>C</code> with eigenvalue <code>ζ^m</code> the golden element
<code>G = C⁶ + C²⁴</code> is the number <code>2cos(2πm/5)</code>: <code>ϕ = φ − 1</code> for <code>m ≡ ±1 mod 5</code>, <code>−φ</code> for
<code>m ≡ ±2</code> ({V.stmt('PetrieRings.exponent_split')}); the first eigenlines make the fold, the others the twin ({V.stmt('PetrieRings.eigen_split')}),
and <code>G² + G − 1 = 0</code> ({V.stmt('PetrieRings.gold_golden')}). The thesis's braid ladder <code>braid n = φ^(2n) + φ^(−2n) = 2, 3, 7, 18, 47, …</code>
({V.stmt('BraidLadder.braid_values')}) is the ladder of <code>G</code>: rung <code>n</code> is the scalar <code>G^(2n) + G^(−2n)</code>
({V.stmt('BraidLadder.gold_ladder')}); <code>G⁴</code> squeezes the fold by <code>φ⁻⁴</code> and stretches the twin by <code>φ⁴</code>, the two adding to
<code>7</code> ({V.stmt('BraidLadder.phi_four')}).</p>
<div class="controls"><span>the plane of the eigenline m:</span><span id="pt-m"></span>
<div class="ctl"><label>apply G^k, k = <b id="ptkv"></b></label><input type="range" id="ptk" min="-3" max="3" step="1" value="0"></div></div>
<div class="grid2">
<div class="chart"><h4>The 240 roots in the plane of an eigenline of C</h4><div class="cap">Each root <code>S·n</code> (<code>srmMat</code>, the simple-root
coordinates <code>n</code>) projected on the real plane of the eigenvector <code>Σⱼ ζ^(−mj) Cʲ w</code>, computed in the browser from <code>cox</code>. The rings
are the orbits of <code>C</code> from the first root of each of <code>PetrieRings.rings</code>, one colour each: in this plane <code>C</code> turns by
<code>2πm/30</code>, so each ring is a regular 30-gon. With <code>G^k</code>: the projections of <code>G^k n</code>. This is the eigenplane of this <code>C</code>; the
plane of the paper's Fig. 1 is not invariant under it, and Fig. 1 is not proved (PetrieRings).</div><div id="pt-svg"></div></div>
<div class="chart"><h4>The braid ladder: the fold squeezed, the twin stretched</h4><div class="cap">Rung by rung, <code>G^k</code> multiplies the fold by
<code>ϕ^k</code> (blue) and the twin by <code>(−φ)^k</code> (orange; log scale of the size). At even <code>k = 2n</code> the two add to <code>braid n</code>
(grey bars, from the recurrence <code>u(n + 2) = 3u(n + 1) − u(n)</code>).</div><div id="br-ladder"></div></div>
</div>
<div class="stats" id="st-pt"></div>
<p class="lede">Against the time steps: in the variable <code>t = s − 2</code> the ladder is an orbit of the doubling map <code>t ↦ t² − 2</code>
({V.stmt('BraidTime.braid_double')}), the map their tick bounds; a pair is on rung <code>m</code> exactly when its ratio over the period is
<code>φ^(±2m)</code> ({V.stmt('BraidTime.pair_on_rung_iff')}); their kernel, once at or above a rung, stays at or above the doubled rungs
({V.stmt('BraidTime.wilson_rung_iterate')}), and the time defect is <code>log(1 + 2/t)</code> ({V.stmt('BraidTime.wilson_defect_eq_log')}). The rung
sequence is the icosian tower's rung of <code>λ = 3</code> at <code>q = 1</code>: <code>braid(mk) = dk(braid m, 1, k)</code>
({V.stmt('IcosianLadder.braid_mul')}), one layer up the ×5 step ({V.stmt('IcosianLadder.braid_layer_succ')}); for a pair the period <code>kN</code> is
exactly rung <code>k</code> ({V.stmt('IcosianLadder.pair_rung_pow')}). The tower itself is on the <a href="code.html">code page</a>.</p>
<div class="open-note"><b>What these do not settle</b> (the modules' words). "No theorem places their kernel on a rung: <code>SOBraidRungAt</code> is open
and is the time defect restated" (BraidTime). The door at <code>SO(3) × ℤ/2</code> from it, {V.stmt('BraidTime.jointExistenceWithGapAt₂_of_braidRung')},
is "a door, not progress on its input". The tick of period 5 is open ({V.stmt('IcosianLadder.FinitePeriodTick')}; "I believe it true; it is not proved"),
and below the edge it is false ({V.stmt('IcosianLadder.not_tick_five_below_edge')}).</div>
<div class="controls"><div class="ctl"><label>starting rung m <b id="bmv"></b></label><input type="range" id="bm" min="1" max="5" step="1" value="1"></div>
<div class="ctl"><label>doublings k <b id="bkv"></b></label><input type="range" id="bk" min="0" max="5" step="1" value="2"></div>
<div class="ctl"><label>equal eigenvalues d (tick below the edge) <b id="bdv"></b></label><input type="range" id="bd" min="2" max="8" step="1" value="4"></div></div>
<div class="grid2">
<div class="chart"><h4>The time defect against the ladder: <code>log(1 + 2/t)</code></h4><div class="cap">The defect of <code>wilson_defect_eq_log</code>
(log–log), the rungs <code>t = braid n</code> marked, and the bound <code>2 ϕ^(2·2^k m)</code> of <code>wilson_defect_iterate</code> at the period
<code>2^k N</code> for a kernel at rung <code>m</code> at <code>N</code>.</div><div id="br-def"></div></div>
<div class="chart"><h4>The tick of period k below the edge</h4><div class="cap"><code>d</code> equal eigenvalues: <code>s = 2d/(d − 1)</code>, <code>t = s − 2</code>
the same at every period; the tick of period <code>k</code> would ask <code>dk(t, 1, k) ≤ t</code>. The bars are <code>dk(t, 1, k)</code> for <code>k = 1 … 6</code>
(orange: the tick fails): the case of <code>not_tick_five_below_edge</code> is <code>d = 4</code>, <code>k = 5</code>.</div><div id="br-tick"></div></div>
</div>
<div class="stats" id="st-br"></div>
{V.lean_card(['PetrieRings.orderOf_cox', 'PetrieRings.cox_charpoly', 'PetrieRings.eight_rings', 'PetrieRings.gold_golden', 'PetrieRings.exponent_split', 'PetrieRings.exponent_classes', 'BraidLadder.braid_values', 'BraidLadder.gold_ladder', 'BraidLadder.phi_four', 'BraidTime.braid_double', 'BraidTime.pair_on_rung_iff', 'BraidTime.wilson_rung_iterate', 'BraidTime.wilson_defect_eq_log', 'BraidTime.wilson_defect_iterate', 'BraidTime.SOBraidRungAt', 'IcosianLadder.braid_mul', 'IcosianLadder.braid_layer_succ', 'IcosianLadder.pair_rung_pow', 'IcosianLadder.periodTick_two_pow', 'IcosianLadder.FinitePeriodTick', 'IcosianLadder.not_tick_five_below_edge'], 'The rings and the braid ladder in Lean')}
</section>''')

    # -------------------------------------------------------------------------------------- 10 · the neighbours
    body.append(f'''<section id="neighbour">
<h2>10 · A plaquette, its neighbour across one link, and the counts on their kernel</h2>
<p class="lede">On their kinetic step a plaquette is multiplied by one letter per link, <code>letter⁴</code>, and that is a number of levels of
<code>E₈</code> set by the coupling: <code>ℓ^(4k) = φ^(−4κk)</code> with <code>κ = log(1/ℓ)/log φ</code> ({V.stmt('PlaquetteLevels.letter_pow_eq_rung')},
{V.stmt('PlaquetteLevels.relPlaq_rate')}); for <code>SU(d)</code> every positive rational rate <code>m/k</code> of levels per step occurs at some coupling
({V.stmt('PlaquetteLevels.plaquette_levels_su')}). Where two plaquettes share a link, that link carries one letter of the conjugation action, of
dimension <code>d² − 1</code>, the <b>adjoint letter</b> ({V.stmt('LinkAdjoint.isAdjNum_eq')}): the pair of traces keeps <code>adjLetter</code>, and
<code>(1 − adjLetter)/d</code> goes to the trace of the two plaquettes joined with the shared link removed ({V.stmt('LinkAdjoint.kinetic_trace_pair_letter')}).
The number exists because only <code>X ↦ cX + b (tr X) 1</code> commutes with conjugation by the unitary group, Schur's lemma for that action
({V.stmt('ConjCommutant.conj_commutant')}, so {V.stmt('LinkAdjoint.adjointCommutant_suGauge')}). On their slice, two faces <code>(x, (s, t))</code> and
<code>(x + t, (s, t))</code> share the tile <code>(x + t, s)</code> in opposite directions: <code>letter⁶ (adjLetter · Φ + (1 − adjLetter) · tr(rectangle)/d)</code>
({V.stmt('PlaquetteNeighbour.kin_neighbours_letter')}).</p>
<div class="controls"><div class="ctl"><label>one-link letter ℓ <b id="nlv"></b></label><input type="range" id="nl" min="0.01" max="0.99" step="0.01" value="0.62"></div>
<div class="ctl"><label>adjoint letter (a model: its sign and size are not proved) <b id="nav"></b></label><input type="range" id="na" min="0" max="1" step="0.01" value="0.35"></div>
<div class="ctl"><label>dimension d <b id="ndv"></b></label><input type="range" id="nd" min="2" max="6" step="1" value="3"></div>
<div><button class="btn" id="nbjoin">show the joined loop</button></div></div>
<div class="grid2">
<div class="chart"><h4>Two plaquettes of a slice sharing one tile (turn it by dragging)</h4><div class="cap">A patch of the spatial slice; the faces
<code>smallLoop (x, (s, t))</code> (blue) and <code>smallLoop (x + t, (s, t))</code> (green), with arrows in the order of their loops; the seven tiles are
distinct (<code>neighbour_tiles_nodup</code>, side <code>n &gt; 2</code>). Six carry the defining letter; the shared tile (orange) the adjoint letter, traversed
backward by the first loop and forward by the second. With the button: the six-link loop <code>tallLoop</code>, the <code>1 × 2</code> rectangle that
receives <code>(1 − adjLetter)/d</code>.</div>{CANVAS.format(id='cv-nb', label='Two plaquettes sharing one link')}<div class="stats" id="st-nb"></div></div>
<div class="chart"><h4>Levels per kinetic step: <code>κ = log(1/ℓ)/log φ</code></h4><div class="cap">The rate of <code>relPlaq_rate</code> against the letter; at
<code>ℓ = 1/φ</code> one step is one level (<code>κ = 1</code>). Orange: the shared link's <code>κ_adj</code> at the adjoint letter
(<code>kinetic_trace_pair_levels</code>, which assumes <code>0 &lt; adjLetter</code>).</div><div id="nb-kappa"></div></div>
</div>
<p class="lede">The counts. A word on <code>k</code> links contracts on the kinetic step by the Doeblin letter to the power <code>k</code>, in every volume:
<code>‖P h‖ ≤ linkZ^(#links) ℓ^k ‖h‖</code> ({V.stmt('LinkCount.norm_prodOp_le_of_kernels')}); multiplying by a function of the links of <code>T</code> costs
<code>|T|</code> of them ({V.stmt('LinkCount.norm_prodOp_mulOp_le')}), four for a plaquette. The spatial expansion summed: at a small spatial coupling
<code>|s|</code> a word's dependence on a far plaquette decays with rate <code>63(e^(2|s|) − 1)</code>, below one for <code>|s| &lt; log(64/63)/2</code>
({V.stmt('SpatialSum.rate_lt_one')}), uniformly in the volume. The first eigenvector is flat link by link up to
<code>linkFloor = e^(−2β − 3·pairs·β)</code> ({V.stmt('EigenFloor.eigenfunction_link_floor')}).</p>
<div class="controls"><div class="ctl"><label>spatial coupling |s| <b id="nsv"></b></label><input type="range" id="ns" min="0" max="0.02" step="0.0001" value="0.004"></div>
<div class="ctl"><label>log₁₀ β <b id="nbv"></b></label><input type="range" id="nbeta" min="-2" max="6" step="0.01" value="0"></div></div>
<div class="grid2">
<div class="chart"><h4>The kinetic count: <code>ℓ^k</code> and <code>ℓ^(k − 4)</code></h4><div class="cap">The factor of <code>norm_prodOp_le_of_kernels</code> for a word on
<code>k</code> links (blue), and after a plaquette factor of the potential (orange, <code>norm_prodOp_mulOp_le</code> with <code>|T| = 4</code>), at the letter above.</div><div id="nb-count"></div></div>
<div class="chart"><h4>The summed expansion's rate</h4><div class="cap"><code>63(e^(2|s|) − 1)</code> against <code>|s|</code> with the line <code>1</code>
(<code>rate_lt_one</code>). The tiles give <code>linkFloor</code> at the <code>β</code> above with three pairs of spatial directions (<code>e^(−11β)</code>).</div><div id="nb-rate"></div></div>
</div>
<div class="stats" id="st-nb2"></div>
<div class="open-note">None of this reaches the family: "The rate needs <code>|s| &lt; 0.0078</code>; at their family the spatial coupling equals the
temporal one, above <code>6.5·10⁵</code>" (SpatialSum); <code>linkFloor</code> "at the family's coupling … is of the order <code>e^(−10⁷)</code>" (EigenFloor); the
count with the spatial plaquettes on, relative to the true vacuum, is open (LinkCount).</div>
{V.lean_card(['PlaquetteLevels.letter_pow_eq_rung', 'PlaquetteLevels.relPlaq_rate', 'ConjCommutant.conj_commutant', 'LinkAdjoint.adjointCommutant_suGauge', 'LinkAdjoint.isAdjNum_eq', 'LinkAdjoint.kinetic_trace_pair_letter', 'PlaquetteNeighbour.neighbour_tiles_nodup', 'PlaquetteNeighbour.kin_neighbours_letter', 'LinkCount.norm_prodOp_le_of_kernels', 'LinkCount.norm_prodOp_mulOp_le', 'SpatialSum.rate_lt_one', 'EigenFloor.eigenfunction_link_floor'], 'The neighbours and the counts in Lean')}
</section>''')

    # ------------------------------------------------------------------------------------------- 11 · plan rows
    body.append(f'''<section id="plan">
<h2>11 · The plan's rows, as written</h2>
<p class="lede">Rows R8, R8ʰ and R8ᶜ of "Routes to the terminal" (PLAN.md), as written.</p>
<h3>Row R8</h3>{row_html(r8h, r8)}
<h3>Row R8ʰ</h3>{row_html(r8hh, r8hr)}
<h3>Row R8ᶜ</h3>{row_html(r8ch, r8c)}
<p class="note">The docstring's Parts II and III are drawn in sections 6–8 and summarised in rows R8ʰ and R8ᶜ above; its Parts IV and V are quoted here.</p>
<div class="written">{part(secs, 'Part IV')}{part(secs, 'Part V')}</div>
</section>''')

    # ----------------------------------------------------------------------------------------- what is not here
    nots = (part(secs, 'What is not here', open_=True)
            + ''.join(not_here(m) for m in ('StiffnessConnected', 'StiffnessPair', 'ErgoStiffness', 'E8Touch', 'BraidLadder',
                                            'BraidTime', 'PetrieRings', 'IcosianLadder', 'LinkAdjoint', 'ConjCommutant',
                                            'PlaquetteLevels', 'PlaquetteNeighbour', 'LinkCount', 'SpatialSum', 'EigenFloor')))
    body.append(f'''<section id="not">
<h2>What is not here</h2>
<div class="open-note"><b>None of the named steps is proved.</b> P1–P4, G with S5, and H′ are theorems proved by <code>sorry</code>; the terminal on
every part of this path is proved only from them. The project's terminal <code>JointExistenceWithGap</code> rests on its one <code>sorry</code>
(<code>wordLossContraction</code>) as well; nothing on this page is a step on <code>WordLossContraction</code>. The shapes are drawings of the
definitions and statements beside them; the models chosen with sliders are models.</div>
<div class="written">{nots}</div>
</section>''')

    blob = {'nodes': nodes, 'edges': edges, 'petrie': petrie}
    anchors = [('top', 'The path'), ('pair', '1 · The pair'), ('double', '2 · One doubling'), ('time', '3 · The hole to the dot'),
               ('flow', '4 · Flow, then core'), ('centre', '5 · The centre cut'), ('squeeze', '6 · Squeeze, light cone'),
               ('depth', '7 · The depth'), ('corners', '8 · The corners'), ('braid', '9 · Rings and braid'),
               ('neighbour', '10 · Neighbours'), ('plan', '11 · Plan rows'), ('not', 'What is not here')]
    foot = V.footer('The shapes and pictures are computed in the browser (float64; the integers of an icosian as BigInt) from the '
                    'definitions and formulas of the Lean statements named beside them, or are models chosen with sliders and called '
                    'that: pictures, not receipts and not statuses. The map of the path takes its arrows from the theorems of the '
                    'reading. The matrices <code>cox</code>, <code>srmMat</code>, <code>foldA</code>, <code>foldB</code> and the first root '
                    'of each ring are read from <code>YMGap/PetrieRings.lean</code> when the script runs.'
                    + (' The ProofPath docstring is quoted as committed (HEAD); the working file has another session\'s lines.'
                       if which == 'HEAD' else ''))
    V.write('path.html', V.page('path.html', 'ym_gap · the proof path', anchors, '\n'.join(body), foot, blob, SCRIPT))
    missing = [n['s'] for n in nodes if n['kind'] == 'none']
    print(f'map: {len(nodes)} nodes, {len(edges)} arrows; ProofPath: {len(pp_thms)} theorems ({n_sorry} sorry, {n_live} from the '
          f'sorry, {n_proved} proved, {n_doors} doors); docstring from {which}; reading of {L["read_on"]}'
          + (f'; map nodes not in the reading: {missing}' if missing else ''))


SCRIPT = r'''
const C = k => 'var(--c' + k + ')';
const PHI = (1 + Math.sqrt(5)) / 2, PSI = 1 - PHI, LPHI = Math.log(PHI), L2 = Math.log(2);
const stat = (v, l) => `<div class="stat"><b>${esc(v)}</b><span>${esc(l)}</span></div>`;
const lfmt = v => { const e = Math.round(Math.log10(v)); return Math.abs(e) <= 2 ? fmt(v) : '1e' + e; };
const lticks = (lo, hi) => { const a = Math.ceil(Math.log10(lo) - 1e-9), b = Math.floor(Math.log10(hi) + 1e-9), st = b - a > 24 ? 8 : b - a > 16 ? 4 : b - a > 8 ? 2 : 1, t = []; for (let e = b; e >= a; e -= st) t.push(Math.pow(10, e)); return t; };
const stCol = s => s === 'proved' ? 'var(--sealed)' : s === 'hypothesis' ? 'var(--equiv)' : s === 'from the sorry' ? 'var(--live)' : (s === 'the sorry' || s === 'open: the sorry') ? 'var(--open)' : 'var(--muted)';
const stBg = s => s === 'proved' ? 'var(--sealed-bg)' : s === 'hypothesis' ? 'var(--equiv-bg)' : s === 'from the sorry' ? 'var(--live-bg)' : (s === 'the sorry' || s === 'open: the sorry') ? 'var(--open-bg)' : 'var(--soft)';
// the pair's doubling law 2 log cosh(h/2), written stably (StiffnessPair.two_log_cosh_eq for large h; 2 log(1 + 2 sinh²(h/4)) for small)
const dbl = h => h > 30 ? h - 2 * Math.log(2 / (1 + Math.exp(-h))) : 2 * Math.log1p(2 * Math.pow(Math.sinh(h / 4), 2));
const drop = th => 2 * Math.log(2 / (1 + Math.exp(-th)));            // ProofPath.drop
const ladderStiff = s => -Math.log1p(-4 / s);                          // ProofPath.ladderStiff s = log(s/(s − 4)), s > 4
const doorStiffR = r => 2 * (Math.log1p(r) - Math.log1p(-r));         // StiffnessPair.doorStiff x y = −2 log((x − y)/(x + y)), r = y/x
const ergoOut = (M, a2, c) => M + Math.sqrt(Math.max(0, M * M - a2 * c * c)), ergoIn = (M, a2, c) => M - Math.sqrt(Math.max(0, M * M - a2 * c * c));
function wrapName(nm, w){ if (nm.length <= w) return [nm]; const parts = nm.split('_'), out = []; let cur = '';
  parts.forEach((p, i) => { const add = (i ? '_' : '') + p; if (cur && (cur + add).length > w){ out.push(cur); cur = add; } else cur += add; }); if (cur) out.push(cur); return out; }

// ------------------------------------------------------------------ a small canvas renderer (as scripts/modelview.py): flat faces, lines, points, labels, in painter's order
const cssRGB = name => { const v = getComputedStyle(document.documentElement).getPropertyValue(name).trim(), m = /^#([0-9a-f]{6})$/i.exec(v); if (!m) return [128, 128, 128]; const n = parseInt(m[1], 16); return [n >> 16, (n >> 8) & 255, n & 255]; };
const mix = (a, b, t) => a.map((x, i) => x + (b[i] - x) * t);
const rgba = (c, a) => `rgba(${Math.round(c[0])},${Math.round(c[1])},${Math.round(c[2])},${a})`;
const RGB = k => cssRGB('--c' + k);
function scene(canvas, o){
  const S = {az: o.az, el: o.el, scale: o.scale, ratio: o.ratio || 0.86};
  let drag = null;
  canvas.addEventListener('pointerdown', e => { drag = [e.clientX, e.clientY, S.az, S.el]; try { canvas.setPointerCapture(e.pointerId); } catch (x) {} canvas.style.cursor = 'grabbing'; });
  canvas.addEventListener('pointermove', e => { if (!drag) return; S.az = drag[2] + (e.clientX - drag[0]) * 0.01; S.el = Math.max(-1.55, Math.min(1.55, drag[3] + (e.clientY - drag[1]) * 0.01)); if (S.redraw) S.redraw(); });
  ['pointerup', 'pointercancel', 'pointerleave'].forEach(n => canvas.addEventListener(n, () => { drag = null; canvas.style.cursor = 'grab'; }));
  S.render = items => {
    const dpr = window.devicePixelRatio || 1, W = canvas.clientWidth || 600, Hh = Math.round(W * S.ratio);
    if (canvas.width !== Math.round(W * dpr) || canvas.height !== Math.round(Hh * dpr)){ canvas.width = Math.round(W * dpr); canvas.height = Math.round(Hh * dpr); canvas.style.height = Hh + 'px'; }
    const g = canvas.getContext('2d'); g.setTransform(dpr, 0, 0, dpr, 0, 0); g.clearRect(0, 0, W, Hh);
    const ca = Math.cos(S.az), sa = Math.sin(S.az), ce = Math.cos(S.el), se = Math.sin(S.el), k = Math.min(W, Hh) / 2 / S.scale, cx = W / 2, cy = Hh / 2;
    const tr = p => { const x = p[0] * ca - p[1] * sa, y = p[0] * sa + p[1] * ca; return [x, p[2] * ce + y * se, y * ce - p[2] * se]; };
    const px = q => [cx + q[0] * k, cy - q[1] * k];
    const Lx = -0.42, Ly = 0.68, Lz = -0.6, edge = cssRGB('--ink'), panel = cssRGB('--panel');
    const list = items.map(it => { const q = it.p.length && typeof it.p[0] === 'number' ? [tr(it.p)] : it.p.map(tr); return {it, q, d: q.reduce((s, v) => s + v[2], 0) / q.length + (it.t === 'x' ? -9 : 0)}; });
    list.sort((a, b) => b.d - a.d);
    for (const {it, q} of list){
      if (it.t === 'f'){
        const a = q[0], b = q[1], c = q[2], ux = b[0] - a[0], uy = b[1] - a[1], uz = b[2] - a[2], vx = c[0] - a[0], vy = c[1] - a[1], vz = c[2] - a[2];
        const nx = uy * vz - uz * vy, ny = uz * vx - ux * vz, nz = ux * vy - uy * vx, nn = Math.hypot(nx, ny, nz) || 1;
        const sh = 0.42 + 0.58 * Math.abs((nx * Lx + ny * Ly + nz * Lz) / nn), col = mix(panel, it.c, 0.25 + 0.75 * sh);
        g.beginPath(); q.forEach((v, i) => { const s = px(v); if (i) g.lineTo(s[0], s[1]); else g.moveTo(s[0], s[1]); }); g.closePath();
        g.fillStyle = rgba(col, it.a === undefined ? 1 : it.a); g.fill();
        if (it.e !== 0){ g.strokeStyle = rgba(mix(it.c, edge, 0.45), (it.e === undefined ? 0.35 : it.e) * (it.a === undefined ? 1 : Math.min(1, it.a + 0.3))); g.lineWidth = it.w || 0.6; g.stroke(); }
      } else if (it.t === 'l'){
        const s0 = px(q[0]), s1 = px(q[1]); g.beginPath(); g.moveTo(s0[0], s0[1]); g.lineTo(s1[0], s1[1]); g.setLineDash(it.dash || []); g.strokeStyle = rgba(it.c, it.a === undefined ? 1 : it.a); g.lineWidth = it.w || 1; g.stroke(); g.setLineDash([]);
        if (it.head){ const dx = s1[0] - s0[0], dy = s1[1] - s0[1], L = Math.hypot(dx, dy) || 1, ux = dx / L, uy = dy / L, mx = (s0[0] + s1[0]) / 2 + ux * 6, my = (s0[1] + s1[1]) / 2 + uy * 6;
          g.beginPath(); g.moveTo(mx, my); g.lineTo(mx - ux * 11 - uy * 5, my - uy * 11 + ux * 5); g.lineTo(mx - ux * 11 + uy * 5, my - uy * 11 - ux * 5); g.closePath(); g.fillStyle = rgba(it.c, 1); g.fill(); }
      } else if (it.t === 'x'){ const s0 = px(q[0]); g.font = (it.size || 12) + 'px ' + getComputedStyle(document.body).fontFamily; g.fillStyle = rgba(it.c, 1); g.textAlign = 'center'; g.fillText(it.s, s0[0] + (it.dx || 0), s0[1] + (it.dy || 0));
      } else { const s0 = px(q[0]); g.beginPath(); g.arc(s0[0], s0[1], it.r || 4, 0, 6.2832); if (it.ring){ g.strokeStyle = rgba(it.c, 1); g.lineWidth = 1.6; g.stroke(); } else { g.fillStyle = rgba(it.c, 1); g.fill(); g.strokeStyle = rgba(panel, 0.9); g.lineWidth = 1; g.stroke(); } }
    }
  };
  return S;
}

// ---------------------------------------------------------------------------------------------- the map
function drawMap(){
  const W = 1160, BW = 182, cx = c => 98 + c * 193;
  const box = {}; D.nodes.forEach(n => { const nm = n.s.split('.').slice(-1)[0], lines = wrapName(nm, 27); const h = 18 + (n.role ? 13 : 0) + 12 * lines.length + 12; box[n.n] = {x: cx(n.col), y: n.y, h, lines, nm}; });
  const H = Math.max(...D.nodes.map(n => n.y + box[n.n].h / 2)) + 12;
  let s = `<defs><marker id="ah" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M1 1L9 5L1 9" fill="none" stroke="context-stroke" stroke-width="1.6"/></marker></defs>`;
  D.edges.forEach(e => { const a = box[e.a], b = box[e.b]; if (!a || !b) return;
    let d;
    if (Math.abs(a.x - b.x) < 5){ const y1 = a.y + (b.y > a.y ? a.h / 2 : -a.h / 2), y2 = b.y + (b.y > a.y ? -b.h / 2 : b.h / 2); d = `M${a.x},${y1}L${b.x},${y2 - Math.sign(y2 - y1) * 2}`; }
    else { const x1 = a.x + (b.x > a.x ? BW / 2 : -BW / 2), x2 = b.x + (b.x > a.x ? -BW / 2 : BW / 2), mx = (x1 + x2) / 2; d = `M${x1},${a.y}C${mx},${a.y} ${mx},${b.y} ${x2 - Math.sign(x2 - x1) * 2},${b.y}`; }
    const col = e.door ? 'var(--door)' : e.kind === 'hyp' ? 'var(--equiv)' : 'var(--muted)', A = '<code>' + esc(e.a.replace('YangMills.', '')) + '</code>', B = '<code>' + esc(e.b.replace('YangMills.', '')) + '</code>';
    const tipT = e.kind === 'uses' ? 'the proof of ' + B + ' uses ' + A : e.kind === 'hyp' ? A + ' is a hypothesis of ' + B : A + ' concludes ' + B;
    s += `<path d="${d}" fill="none" stroke="${col}" stroke-width="${e.door ? 2.2 : 1.4}"${e.kind === 'hyp' ? ' stroke-dasharray="5 4"' : ''} marker-end="url(#ah)" opacity="0.85"/>`;
    s += `<path d="${d}" fill="none" stroke="transparent" stroke-width="12" data-tip="${esc(tipT)}"/>`; });
  D.nodes.forEach(n => { const p = box[n.n], c = stCol(n.st), top = p.y - p.h / 2;
    const tipT = `<b>${esc(n.s)}</b><br>${esc(n.kind)}: ${esc(n.st)}${n.tipd ? '<br>' + esc(n.tipd) : ''}`;
    const href = n.kind === 'statement' ? 'index.html#/stmt/' + n.n : 'index.html#/' + (n.door ? 'door/' : 'node/') + n.n;
    s += `<a href="${esc(href)}"><g data-tip="${esc(tipT)}"><rect x="${p.x - BW / 2}" y="${top}" width="${BW}" height="${p.h}" rx="9" fill="${stBg(n.st)}" stroke="${c}" stroke-width="${n.n.endsWith('.JointExistenceWithGap') ? 2.2 : 1.2}"/>`;
    let y = top + 14;
    if (n.role){ s += `<text class="ink" x="${p.x}" y="${y}" text-anchor="middle" style="font-size:11px;font-weight:650">${esc(n.role)}</text>`; y += 13; }
    p.lines.forEach(l => { s += `<text x="${p.x}" y="${y}" text-anchor="middle" style="font-size:10px">${esc(l)}</text>`; y += 12; });
    s += `<text x="${p.x}" y="${y + 1}" text-anchor="middle" style="font-size:10px;fill:${c}">${esc(n.st)}</text></g></a>`; });
  $('map-svg').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}" role="img" aria-label="The proof path, from the theorems of the Lean reading">${s}</svg>`;
}

// ---------------------------------------------------------------------------------------------- 1 · the pair
function pairSection(el, x, y, labels){   // the section of the Kerr pair with horizons x ≥ y: ergoOut, horizons, the equatorial thickness y
  const M = (x + y) / 2, a2 = x * y, ext = (x + y) * 1.12, W = 420, H = 330, F = frame(W, H, -ext * 1.3, ext * 1.3, -ext, ext, 8);
  const pts = []; for (let k = 0; k <= 360; k++){ const th = k * Math.PI / 180, r = ergoOut(M, a2, Math.cos(th)); pts.push([r * Math.sin(th), r * Math.cos(th)]); }
  const circ = rr => { const q = []; for (let k = 0; k <= 120; k++){ const t = k * Math.PI / 60; q.push([rr * Math.cos(t), rr * Math.sin(t)]); } return q; };
  let g = `<path d="${pathOf(pts, F)}Z" fill="${C(5)}" fill-opacity="0.2" stroke="${C(5)}" stroke-width="1.6"/>`;
  g += `<path d="${pathOf(circ(x), F)}Z" fill="var(--panel)" stroke="${C(1)}" stroke-width="1.8"/>`;
  if (y > 0) g += `<path d="${pathOf(circ(y), F)}Z" fill="${C(2)}" fill-opacity="0.12" stroke="${C(2)}" stroke-width="1.4"/>`; else g += `<circle cx="${F.X(0)}" cy="${F.Y(0)}" r="2.5" fill="var(--ink)"/>`;
  g += `<line class="axis" x1="${F.X(0)}" y1="${F.Y(-ext * 0.95)}" x2="${F.X(0)}" y2="${F.Y(ext * 0.95)}" stroke-dasharray="2 3"/>`;
  g += `<line x1="${F.X(x)}" y1="${F.Y(0)}" x2="${F.X(x + y)}" y2="${F.Y(0)}" stroke="var(--ink)" stroke-width="3"/><text x="${F.X(x + y / 2)}" y="${F.Y(0) - 8}" text-anchor="middle" class="ink">${esc(labels[2])}</text>`;
  g += `<text x="${F.X(0) + 6}" y="${F.Y(ext * 0.9)}">spin axis</text><text x="10" y="${H - 28}" fill="${C(5)}">ergoregion</text>`;
  g += `<text x="10" y="18" fill="${C(1)}">${esc(labels[0])}</text><text x="10" y="34" fill="${C(2)}">${esc(labels[1])}</text>`;
  el.innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}" role="img" aria-label="The pair as a Kerr hole, in section">${g}</svg>`;
}
let ERGO_FROM_CELL = false;
function drawErgo(){
  let y = +$('ey').value, x = 1;
  if (ERGO_FROM_CELL){ const sq = Math.sqrt(Math.exp(+$('lt').value) * Math.exp(+$('li').value)); x = (1 + sq) / 2; y = (1 - sq) / 2; }
  $('eyv').textContent = ERGO_FROM_CELL ? 'the cell’s pair' : fmt(y, 3);
  pairSection($('ergo'), x, y, ['outer horizon x = ' + fmt(x, 3), 'inner horizon y = ' + fmt(y, 3), 'y']);
  const M = (x + y) / 2, ps = y / (x + y), F2 = t => Math.log(x + y * Math.cos(t)), dd = 1e-3, d2 = -(F2(dd) - 2 * F2(0) + F2(-dd)) / (dd * dd);
  const eq = ergoOut(M, x * y, 0), pole = ergoOut(M, x * y, 1);
  $('st-ergo').innerHTML = stat(fmt(ps), 'pairStiff = y/(x + y)') + stat(fmt((eq - pole) / eq), '(ergoOut at the equator − at the pole) / radius')
    + stat(fmt(d2), '−(log(x + y cos θ))″ at 0, by differences') + stat(y > 0 ? fmt(ps / (1 - ps)) : '0', 'odds = y/x (pairStiff_odds)')
    + stat(y < x ? fmt(-2 * Math.log(1 - 2 * ps)) : '∞', 'stiffness −2 log(1 − 2·pairStiff)');
}
function drawCell(){
  const lt = +$('lt').value, li = +$('li').value; $('ltv').textContent = fmt(lt, 3); $('liv').textContent = fmt(li, 3);
  const Z1 = 1, Zt = Math.exp(lt), Zi = Math.exp(li), sq = Math.sqrt(Zt * Zi), X = (Z1 + sq) / 2, Y = (Z1 - sq) / 2, vel = (X - Y) / (X + Y);
  $('st-cell').innerHTML = stat(fmt(X), 'pairX = (Z(1) + √(Z(τ)Z(τ⁻¹)))/2') + stat(fmt(Y), 'pairY') + stat(fmt(Y / (X + Y)), 'pairStiff of the cell')
    + stat(fmt(2 * Math.log(Z1) - lt - li), '2 log Z(1) − log Z(τ) − log Z(τ⁻¹)') + stat(fmt(-2 * Math.log(vel)), '−2 log velocity(pairX, pairY)');
  if (ERGO_FROM_CELL) drawErgo();
}

// ---------------------------------------------------------------------------------------------- 2 · one doubling
function drawDouble(){
  const h0 = +$('h0').value, th = +$('th').value; $('h0v').textContent = fmt(h0, 3); $('thv').textContent = fmt(th, 3);
  const Hm = Math.max(2, h0 * 1.08), f = [], dg = [], lo = [], hi = [];
  for (let k = 0; k <= 300; k++){ const h = k * Hm / 300; f.push([h, dbl(h)]); dg.push([h, h]); lo.push([h, h - 2 * L2]); hi.push([h, h * h / 4]); }
  const cob = [[h0, 0], [h0, h0]]; let h = h0; for (let j = 0; j < 14; j++){ const n = dbl(h); cob.push([h, n]); cob.push([n, n]); h = n; }
  plot($('dbl-map'), {w: 560, h: 300, x: {min: 0, max: Hm, label: 'stiffness h'}, y: {min: 0, max: Hm, label: 'after one doubling'},
    series: [{pts: dg, line: true, color: 'var(--muted)', w: 1, dash: true}, {pts: hi, line: true, color: C(3), dash: true}, {pts: lo, line: true, color: C(2), dash: true},
      {pts: f, line: true, color: C(1), w: 2.2}, {pts: cob, line: true, color: 'var(--ink)', w: 1, r: 0}], hlines: [{y: th, label: 'θ', color: 'var(--muted)'}]});
  const it = [], bd = []; h = h0; let reach = null;
  for (let j = 0; j <= 12; j++){ it.push([j, Math.max(h, 1e-300), 'j = ' + j + ': h = ' + fmt(h)]); const b = 4 * Math.pow(h0 / 4, Math.pow(2, j)); if (isFinite(b) && b < 1e6) bd.push([j, Math.max(b, 1e-300)]); if (reach === null && h <= th) reach = j; h = dbl(h); }
  plot($('dbl-it'), {w: 560, h: 300, x: {min: 0, max: 12, label: 'doublings j'}, y: {min: 1e-60, max: Math.max(20, h0 * 2), log: true, label: 'stiffness', fmt: lfmt, ticks: lticks(1e-60, Math.max(20, h0 * 2))},
    hlines: [{y: th, label: 'θ', color: 'var(--muted)'}], series: [{pts: bd, line: true, color: C(3), dash: true, r: 0}, {pts: it, line: true, color: C(1), r: 3}]});
  const dl = drop(th), need = Math.max(0, Math.ceil((h0 - th) / dl));
  $('st-dbl').innerHTML = stat(fmt(dbl(h0)), '2 log cosh(h₀/2)') + stat(fmt(h0 - dbl(h0)), 'the drop h₀ − 2 log cosh(h₀/2)') + stat(fmt(drop(h0)), '2 log(2/(1 + e^(−h₀))) (two_log_cosh_eq)')
    + stat(fmt(2 * L2), '2 log 2 (pair_drop_le)') + stat(fmt(dl), 'δ = drop θ (pair_one_doubling)') + stat(reach === null ? '> 12' : String(reach), 'doublings the pair takes to θ')
    + stat(need + ' → 2^' + need, '⌈(h₀ − θ)/δ⌉ and the side factor');
}

// ------------------------------------------------------------------------------------- 3 · the hole to the dot
const S_HOLE = scene($('cv-hole'), {az: -0.62, el: 0.36, scale: 1.25});
function holeItems(x, y){
  const M = (x + y) / 2, a2 = x * y, unit = Math.sqrt((x + y) * (x + y) + a2), items = [];
  const pos = (r, th, ph) => { const R = Math.sqrt(r * r + a2) * Math.sin(th); return [R * Math.cos(ph) / unit, R * Math.sin(ph) / unit, r * Math.cos(th) / unit]; };
  const surf = (rf, col, alpha) => { const nt = 14, np = 21, p1 = 1.5 * Math.PI;
    for (let i = 0; i < nt; i++) for (let j = 0; j < np; j++){ const t0 = i * Math.PI / nt, t1 = (i + 1) * Math.PI / nt, f0 = j * p1 / np, f1 = (j + 1) * p1 / np;
      const A = pos(rf(t0), t0, f0), B = pos(rf(t1), t1, f0), Cc = pos(rf(t1), t1, f1), Dd = pos(rf(t0), t0, f1);
      if (i < nt - 1) items.push({t: 'f', p: [A, B, Cc], c: col, a: alpha}); if (i > 0) items.push({t: 'f', p: [A, Cc, Dd], c: col, a: alpha}); } };
  surf(th => ergoOut(M, a2, Math.cos(th)), RGB(5), 0.32);
  surf(() => x, RGB(1), 0.92);
  if (y / x > 0.004) surf(() => y, RGB(2), 0.97); else items.push({t: 'p', p: [0, 0, 0], r: 4, c: cssRGB('--ink')});
  items.push({t: 'l', p: [[0, 0, -1.15], [0, 0, 1.15]], c: cssRGB('--muted'), a: 0.7, w: 1});
  return items;
}
function drawHole(){
  const r = +$('ry').value, j = +$('rj').value; $('ryv').textContent = fmt(r, 3); $('rjv').textContent = j;
  const y = Math.pow(r, Math.pow(2, j)); S_HOLE.render(holeItems(1, y));
  $('st-hole').innerHTML = stat(fmt(y, 4), 'inner horizon y^(2^j), x = 1') + stat(fmt(doorStiffR(y), 4), 'stiffness doorStiff x y') + stat(fmt((1 + y) * (1 + y) / y, 5), 'ladder value s = (x + y)²/(xy) > 4')
    + stat(fmt(ladderStiff((1 + y) * (1 + y) / y), 4), 'ladderStiff s (kerr_hole_start: the same)') + stat(fmt(Math.sqrt(y), 4), 'spin a = √(xy)');
}
S_HOLE.redraw = drawHole;
function drawTime(){
  const r = +$('ry').value;
  const rows = []; let rr = r;
  for (let j = 0; j <= 6; j++){ const s = (1 + rr) * (1 + rr) / rr; rows.push({j, r: rr, s, L: ladderStiff(s), dS: doorStiffR(rr)}); rr = rr * rr; }
  const curve = []; for (let k = 0; k <= 400; k++){ const s = 4 + Math.pow(10, -4 + k * 11 / 400); curve.push([s - 4, ladderStiff(s)]); }
  const pts = rows.filter(q => isFinite(q.s) && q.s < 1e300 && q.L > 0).map(q => [q.s - 4, q.L, 'period 2^' + q.j + 'N: s = ' + fmt(q.s) + ', ladderStiff = ' + fmt(q.L)]);
  const jj = +$('rj').value, cur = rows[jj];
  plot($('ls-curve'), {w: 560, h: 330, x: {min: 1e-4, max: 1e7, log: true, label: 's − 4 (distance past the cusp)', fmt: lfmt}, y: {min: 1e-7, max: 20, log: true, label: 'ladderStiff s', fmt: lfmt, ticks: lticks(1e-7, 20)},
    series: [{pts: curve, line: true, color: C(1)}, {pts, color: C(2), r: 4}], marks: cur && cur.L > 1e-7 && cur.s - 4 < 1e7 ? [{x: cur.s - 4, y: cur.L, label: 'j = ' + jj, color: 'var(--ink)'}] : []});
  $('ls-table').innerHTML = '<div class="tbl"><table><thead><tr><th>doublings j</th><th>y/x of the pair</th><th>s = (x + y)²/(xy)</th><th>(s_prev − 2)²</th><th>ladderStiff s</th><th>doorStiff x y</th><th>2 log cosh(prev/2)</th><th>4(L₀/4)^(2^j)</th></tr></thead><tbody>'
    + rows.map((q, i) => `<tr><td class="n">${q.j}</td><td class="n">${fmt(q.r, 5)}</td><td class="n">${fmt(q.s, 6)}</td><td class="n">${i ? fmt(Math.pow(rows[i - 1].s - 2, 2), 6) : '—'}</td><td class="n">${fmt(q.L, 6)}</td><td class="n">${fmt(q.dS, 6)}</td><td class="n">${i ? fmt(dbl(rows[i - 1].L), 6) : '—'}</td><td class="n">${fmt(4 * Math.pow(rows[0].L / 4, Math.pow(2, q.j)), 4)}</td></tr>`).join('')
    + '</tbody></table></div><p class="note">Columns 3–4: the pair\'s orbit <code>s ↦ (s − 2)²</code> (equality for a pair; on their kernel <code>s(2N) ≥ (s(N) − 2)²</code>). Columns 5–7: <code>ladderStiff s = doorStiff x y</code> (<code>kerr_hole_start</code>) and the pair law (<code>pair_law_ladderStiff</code>). Last: the bound of <code>wilson_stiff_collapse</code>, informative once <code>L₀ &lt; 4</code>.</p>';
  drawHole();
}

// ------------------------------------------------------------------------------------------------- 4 · the flow
function drawFlow(){
  const h0 = Math.pow(10, +$('fh').value), sl = +$('fs').value, c = +$('fc').value, th = +$('ft').value;
  $('fhv').textContent = fmt(h0, 4); $('fsv').textContent = fmt(sl, 4); $('fcv').textContent = fmt(c, 3); $('ftv').textContent = fmt(th, 3);
  const step = c * sl * L2, traj = [], pair = [], bnd = []; let h = h0, jstar = null; const J = 60;
  for (let j = 0; j <= J; j++){ traj.push([j, Math.max(h, 1e-300), 'j = ' + j + ': ' + fmt(h)]); if (jstar === null && h <= th) jstar = j; h = h > th ? Math.max(th, h - step) : dbl(h); }
  h = h0; for (let j = 0; j <= J; j++){ pair.push([j, Math.max(h, 1e-300)]); h = dbl(h); }
  if (jstar !== null) for (let j = jstar; j <= J; j++){ const b = 4 * Math.pow(th / 4, Math.pow(2, j - jstar)); bnd.push([j, Math.max(b, 1e-300)]); }
  const top = Math.max(10, h0 * 2);
  plot($('flow-plot'), {w: 1100, h: 320, x: {min: 0, max: J, label: 'doublings of the side'}, y: {min: 1e-30, max: top, log: true, label: 'stiffness', fmt: lfmt, ticks: lticks(1e-30, top)},
    hlines: [{y: th, label: 'θ', color: 'var(--muted)'}], vlines: jstar !== null ? [{x: jstar, label: 'θ reached', color: 'var(--sealed)'}] : [],
    series: [{pts: pair, line: true, color: C(4), dash: true, r: 0, w: 1.2}, {pts: bnd, line: true, color: C(3), dash: true, r: 0}, {pts: traj, line: true, color: C(1), r: 2.4}]});
  const rho = sl * 6 * Math.PI * Math.PI / 11, ft = s => 11 / (12 * Math.PI * Math.PI) * s, flow = t => 1 - 2 * rho * t, need = Math.max(0, Math.ceil((h0 - th) / step));
  $('st-flow').innerHTML = stat(fmt(step), 'flow step c · slope · log 2') + stat(fmt(flow(ft(3)) - flow(ft(3 + L2))), 'flow(σ) − flow(σ + log 2) from flow and flowTime: slope · log 2')
    + stat(need + ' → 2^' + need, 'doublings to θ and the side factor M') + stat(fmt(2 * L2), 'the pair law’s drop while stiff, at most 2 log 2')
    + stat(jstar === null ? 'beyond ' + J : String(jstar), 'doubling at which θ is reached (model)');
}

// -------------------------------------------------------------------------------------------- 5 · the centre cut
function drawCentre(){
  const r = +$('zf').value; $('zfv').textContent = fmt(r, 3);
  pairSection($('ctr-pic'), 1, r, ['no flux: Z₀ = 1', 'flux: Z₁ = ' + fmt(r, 3), 'Z₁']);
  const phi = x => x / (1 + x), cs = x => doorStiffR(x), a = [], b = [];
  for (let i = 0; i <= 300; i++){ const x = i * 0.95 / 300; a.push([x, phi(x)]); b.push([x, cs(x) / 4]); }
  plot($('ctr-plot'), {w: 560, h: 300, x: {min: 0, max: 0.95, label: 'Z₁ / Z₀'}, y: {min: 0, max: 1.2, label: 'deficit, bound'}, series: [{pts: b, line: true, color: C(2)}, {pts: a, line: true, color: C(1)}],
    vlines: [{x: r, label: '', color: 'var(--ink)'}], marks: [{x: r, y: phi(r), label: 'Φ', color: C(1)}, {x: r, y: Math.min(1.2, cs(r) / 4), label: '¼·centreStiff', color: C(2)}]});
  const Z1 = 1 + r, Zz = 1 - r;
  $('st-ctr').innerHTML = stat(fmt(Z1, 4) + ', ' + fmt(Zz, 4), 'Z(1) = Z₀ + Z₁, Z(z) = Z₀ − Z₁ (twisted_two)') + stat(fmt(2 * Math.log(Z1) - 2 * Math.log(Zz), 6), '2 log Z − log Z(z) − log Z(z⁻¹)')
    + stat(fmt(cs(r), 6), 'doorStiff Z₀ Z₁ (centreStiff_two: the same)') + stat(fmt(phi(r), 5) + ' ≤ ' + fmt(cs(r) / 4, 5), 'Φ ≤ (1/2q) Σ_k centreStiff, q = 2');
}

// ---------------------------------------------------------------------------------------------- 6 · the squeeze
const PRE = [['(1, 0, 0, 0 | 0, 0, 0, 0)', [1, 0, 0, 0, 0, 0, 0, 0]], ['(1, 1, 0, 0 | 0, 0, 0, 0)', [1, 1, 0, 0, 0, 0, 0, 0]], ['(1, 0, 0, 0 | 1, 0, 0, 0)', [1, 0, 0, 0, 1, 0, 0, 0]], ['(2, 1, 0, 0 | 0, 1, 0, 0)', [2, 1, 0, 0, 0, 1, 0, 0]], ['(1, 1, 1, 1 | 0, 0, 0, 0)', [1, 1, 1, 1, 0, 0, 0, 0]], ['(3, 0, 1, 0 | −1, 1, 0, 0)', [3, 0, 1, 0, -1, 1, 0, 0]]];
let ICO = PRE[3][1].slice();
function icoInputs(){
  $('ico-in').innerHTML = '<span>the point (a₀, a₁, a₂, a₃ | b₀, b₁, b₂, b₃), coordinates aᵢ + bᵢφ:</span>' + ICO.map((v, i) => `<input type="number" id="ico${i}" value="${v}" step="1" style="width:56px;font:inherit;font-size:13px">`).join('');
  ICO.forEach((v, i) => $('ico' + i).addEventListener('input', () => { const z = parseInt($('ico' + i).value, 10); ICO[i] = isFinite(z) ? z : 0; drawSqueeze(); }));
  $('ico-pre').innerHTML = PRE.map((p, i) => `<button class="btn" data-i="${i}">${esc(p[0])}</button>`).join(' ');
  $('ico-pre').querySelectorAll('button').forEach(b => b.addEventListener('click', () => { ICO = PRE[+b.dataset.i][1].slice(); ICO.forEach((v, i) => { $('ico' + i).value = v; }); drawSqueeze(); }));
}
const icoUp = v => [v[4], v[5], v[6], v[7], v[0] + v[4], v[1] + v[5], v[2] + v[6], v[3] + v[7]];     // E8Block.Ico.up: (a + bφ)φ = b + (a + b)φ
function levelsBig(v, K){ const out = []; let x = v.map(BigInt); for (let k = 0; k <= K; k++){ let A = 0n, B = 0n; for (let i = 0; i < 4; i++){ A += x[i] * x[i] + x[i + 4] * x[i + 4]; B += 2n * x[i] * x[i + 4] + x[i + 4] * x[i + 4]; } out.push({k, A, B, N: A * A + A * B - B * B}); x = icoUp(x); } return out; }
function touchPic(el, par, perp){
  const M = (par + perp) / 2, a2 = par * perp, s = 1 / M, W = 560, H = 290;
  const F = frame(260, H, -2.3, 2.3, -2.3, 2.3, 6);
  let g = '';
  const curve = f => { const q = []; for (let k = 0; k <= 360; k++){ const th = k * Math.PI / 180, r = f(Math.cos(th)) * s; q.push([r * Math.sin(th), r * Math.cos(th)]); } return q; };
  g += `<path d="${pathOf(curve(c => ergoOut(M, a2, c)), F)}Z" fill="${C(5)}" fill-opacity="0.18" stroke="${C(5)}" stroke-width="1.6"/>`;
  g += `<path d="${pathOf(curve(c => ergoIn(M, a2, c)), F)}Z" fill="none" stroke="${C(4)}" stroke-width="1.4"/>`;
  const circ = rr => { const q = []; for (let k = 0; k <= 120; k++){ const t = k * Math.PI / 60; q.push([rr * Math.cos(t), rr * Math.sin(t)]); } return q; };
  g += `<path d="${pathOf(circ(par * s), F)}Z" fill="none" stroke="${C(1)}" stroke-width="1.4" stroke-dasharray="4 3"/>`;
  if (perp * s > 0.01) g += `<path d="${pathOf(circ(perp * s), F)}Z" fill="none" stroke="${C(2)}" stroke-width="1.4" stroke-dasharray="4 3"/>`;
  g += `<text x="6" y="16" fill="${C(5)}">ergoOut</text><text x="6" y="30" fill="${C(4)}">ergoIn</text><text x="6" y="${H - 22}" fill="${C(1)}">par (dashed)</text><text x="6" y="${H - 8}" fill="${C(2)}">perp</text>`;
  const touch = Math.log(par / perp) / 2, U = Math.max(touch * 1.15, 0.2), G = {X: v => 300 + v / U * 240, Y: v => H - 30 - v / 2.2 * (H - 50)};
  const up = [], dn = []; for (let k = 0; k <= 200; k++){ const u = touch * k / 200, c = Math.cosh(u); up.push([u, ergoOut(M, a2, c) * s]); dn.push([u, ergoIn(M, a2, c) * s]); }
  g += `<line class="axis" x1="${G.X(0)}" y1="${G.Y(0)}" x2="${G.X(U)}" y2="${G.Y(0)}"/><line class="axis" x1="${G.X(0)}" y1="${G.Y(0)}" x2="${G.X(0)}" y2="${G.Y(2.2)}"/>`;
  g += `<line class="gridl" x1="${G.X(0)}" y1="${G.Y(1)}" x2="${G.X(U)}" y2="${G.Y(1)}"/><text x="${G.X(0) - 4}" y="${G.Y(1) + 4}" text-anchor="end">M</text><text x="${G.X(0) - 4}" y="${G.Y(2) + 4}" text-anchor="end">2M</text>`;
  g += `<path d="${pathOf(up, G)}" fill="none" stroke="${C(5)}" stroke-width="2"/><path d="${pathOf(dn, G)}" fill="none" stroke="${C(4)}" stroke-width="2"/>`;
  g += `<circle cx="${G.X(touch)}" cy="${G.Y(1)}" r="5" fill="var(--ink)"/><text x="${G.X(touch)}" y="${G.Y(1) - 10}" text-anchor="middle" class="ink">they touch: u = ${esc(fmt(touch, 4))}</text>`;
  g += `<text x="${G.X(U / 2)}" y="${H - 6}" text-anchor="middle">imaginary angle u (θ = iu)</text>`;
  el.innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}" role="img" aria-label="The two ergospheres touching">${g}</svg>`;
}
function rungPic(el, par0, perp0, k){
  const W = 560, H = 290, K = 12, lv = j => Math.log10(1 / (1 + Math.pow(PHI, 4 * j) * par0 / perp0)), top = lv(0) + 0.3, bot = lv(K) - 0.3, Y = v => 20 + (top - v) / (top - bot) * (H - 40);
  let g = `<line x1="150" y1="${Y(top)}" x2="150" y2="${Y(bot)}" stroke="var(--muted)" stroke-width="3"/><line x1="290" y1="${Y(top)}" x2="290" y2="${Y(bot)}" stroke="var(--muted)" stroke-width="3"/>`;
  for (let j = 0; j <= K; j++){ const y = Y(lv(j)); g += `<line x1="150" y1="${y}" x2="290" y2="${y}" stroke="${j === k ? C(2) : 'var(--muted)'}" stroke-width="${j === k ? 3 : 1.6}"/><text x="300" y="${y + 4}">k = ${j}: ${esc(fmt(Math.pow(10, lv(j)), 3))}</text>`; }
  g += `<circle cx="220" cy="${Y(lv(k)) - 9}" r="8" fill="${C(2)}"/><text x="140" y="${Y(top) + 4}" text-anchor="end">stiffE</text><text x="140" y="${Y(top) + 18}" text-anchor="end">(log scale)</text>`;
  g += `<text x="140" y="${Y(bot)}" text-anchor="end">odds × φ⁻⁴</text><text x="140" y="${Y(bot) + 14}" text-anchor="end">per rung</text>`;
  el.innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}" role="img" aria-label="The stiffness on its rungs">${g}</svg>`;
}
function drawSqueeze(){
  const K = 12, k = +$('kk').value; $('kkv').textContent = k;
  const lv = levelsBig(ICO, K), z = lv[0];
  if (z.N === 0n){ ['sq-pp', 'sq-lad', 'sq-g', 'sq-touch', 'sq-rungs'].forEach(id => { $(id).innerHTML = '<p class="note">The point zero: N = 0, no pair.</p>'; }); $('st-sq').innerHTML = ''; return; }
  const A = Number(z.A), B = Number(z.B), N = Number(z.N), par0 = A + B * PHI, perp0 = A + B * PSI;
  const parK = Math.pow(PHI, 2 * k) * par0, perpK = Math.pow(PSI, 2 * k) * perp0, big = Math.max(parK, perpK), small = Math.min(parK, perpK);
  touchPic($('sq-touch'), big, small); rungPic($('sq-rungs'), par0, perp0, k);
  const pp = [], qq = [], nn = [], lad = [];
  lv.forEach(q => { const par = Math.pow(PHI, 2 * q.k) * par0, perp = Math.pow(PSI, 2 * q.k) * perp0; pp.push([q.k, par, 'level ' + q.k + ': par = ' + fmt(par)]); qq.push([q.k, perp, 'level ' + q.k + ': perp = ' + fmt(perp)]); nn.push([q.k, par * perp]);
    const Bk = Number(q.B); lad.push([q.k, 4 + 5 * Bk * Bk / N, 'level ' + q.k + ': 4 + 5B²/N = ' + fmt(4 + 5 * Bk * Bk / N) + ' (B = ' + q.B + ')']); });
  const ymin = Math.min(...qq.map(p => p[1])) / 3, ymax = Math.max(...pp.map(p => p[1])) * 3;
  plot($('sq-pp'), {w: 560, h: 260, x: {min: 0, max: K, label: 'level k'}, y: {min: ymin, max: ymax, log: true, label: 'squared length', fmt: lfmt, ticks: lticks(ymin, ymax)},
    series: [{pts: pp, line: true, color: C(1), r: 2.6}, {pts: qq, line: true, color: C(2), r: 2.6}, {pts: nn, line: true, color: C(3), r: 0, dash: true}], vlines: [{x: k, label: '', color: 'var(--ink)'}]});
  const lmax = Math.max(...lad.map(p => p[1])) * 3;
  plot($('sq-lad'), {w: 560, h: 260, x: {min: 0, max: K, label: 'level k'}, y: {min: 3, max: lmax, log: true, label: '4 cosh²(touch)', fmt: lfmt, ticks: lticks(3, lmax)},
    hlines: [{y: 4, label: 'the cusp 4', color: C(2)}], series: [{pts: lad, line: true, color: C(1), r: 2.6}], marks: [{x: k, y: lad[k][1], label: 'k = ' + k, color: 'var(--ink)'}]});
  const q = lv[k], Bk = Number(q.B), touch = Math.log(parK / perpK) / 2;
  const idOk = (2n * q.A + q.B) * (2n * q.A + q.B) === 4n * q.N + 5n * q.B * q.B, nOk = lv.every(w => w.N === z.N);
  $('st-sq').innerHTML = stat('A = ' + z.A + ', B = ' + z.B, 'at level 0') + stat(String(z.N), 'N = A² + AB − B²') + stat(nOk ? 'yes' : 'NO', 'N the same at levels 0–' + K + ' (integers)')
    + stat(idOk ? 'yes' : 'NO', '(2A + B)² = 4N + 5B² at level ' + k + ' (integers)') + stat(fmt(touch), 'touch ½ log(par/perp) at level ' + k)
    + stat(k ? fmt(touch - Math.log(par0 / perp0) / 2, 6) + ' = ' + fmt(2 * k * LPHI, 6) : '0', 'touch gained = 2k log φ')
    + stat(fmt(4 * Math.pow(Math.sinh(touch), 2)) + (Bk !== 0 ? ' ≥ ' + fmt(5 / N) : ''), '4 sinh²(touch) (weak_floor: ≥ 5/N when B ≠ 0)')
    + stat(fmt(1 / (1 + Math.pow(PHI, 4 * k) * par0 / perp0)), 'stiffE at level k (stiffE_iterate)') + stat(perp0 <= par0 ? 'yes' : 'no', 'perp ≤ par at level 0 (G asks it of x₀)');
  lightCone(par0, perp0, N, lv);
  const c = +$('gc').value; $('gcv').textContent = fmt(c, 3);
  const gp = []; let maxk = 0; for (let i = 0; i <= 200; i++){ const P = i * 0.1, kmin = Math.max(0, Math.ceil((c * P + 2) / 2)); maxk = Math.max(maxk, kmin); gp.push([P, kmin]); }
  const bl = levelsBig(ICO, Math.min(maxk, 70)), thr = gp.filter(p => p[1] < bl.length).map(p => { const Bq = Number(bl[p[1]].B); return [p[0], 4 + 5 * Bq * Bq / N, 'aN = ' + fmt(p[0], 3) + ': k ≥ ' + p[1] + ', sA ≥ ' + fmt(4 + 5 * Bq * Bq / N)]; });
  const tmax = Math.max(...thr.map(p => p[1])) * 3;
  plot($('sq-g'), {w: 1100, h: 240, x: {min: 0, max: 20, label: 'physical period aN'}, y: {min: 3, max: tmax, log: true, label: 'threshold for sA(N)', fmt: lfmt, ticks: lticks(3, tmax)},
    hlines: [{y: 4, label: 'the cusp 4', color: C(2)}], series: [{pts: thr, line: true, color: C(5), r: 0, w: 2}]});
}

function lightCone(par0, perp0, N, lv){   // Part V: (par, perp) of up^k x = (φ^(2k) par, φ^(−2k) perp), velocity = tanh(rapidity)
  const ks = []; for (let k = -4; k <= 8; k++) ks.push(k);
  const pts = ks.map(k => [Math.pow(PHI, 2 * k) * par0, Math.pow(PSI, 2 * k) * perp0, k]).filter(p => p[0] > 0 && p[1] > 0);
  const lx = pts.map(p => Math.log10(p[0])), ly = pts.map(p => Math.log10(p[1])), lo = Math.floor(Math.min(...lx, ...ly, -1)), hi = Math.ceil(Math.max(...lx, ...ly, 1));
  const W = 560, H = 300, X = v => 50 + (v - lo) / (hi - lo) * (W - 70), Y = v => H - 30 - (v - lo) / (hi - lo) * (H - 50);
  let g = `<rect x="50" y="20" width="${W - 70}" height="${H - 50}" fill="none" class="axis"/>`;
  for (let e = lo; e <= hi; e++){ g += `<text x="${X(e)}" y="${H - 14}" text-anchor="middle">1e${e}</text><text x="44" y="${Y(e) + 4}" text-anchor="end">1e${e}</text>`; }
  const shell = (n0, col, lab) => { const a = Math.log10(n0); g += `<line x1="${X(lo)}" y1="${Y(a - lo)}" x2="${X(a - lo)}" y2="${Y(lo)}" stroke="${col}" stroke-width="1.4" stroke-dasharray="5 3"/><text x="${X(Math.min(hi, a - lo)) - 4}" y="${Y(lo) - 6}" text-anchor="end" fill="${col}">${esc(lab)}</text>`; };
  shell(1, 'var(--c2)', 'N = 1'); if (N > 1) shell(N, 'var(--c1)', 'N = ' + N);
  g += `<line x1="${X(lo)}" y1="${Y(lo)}" x2="${X(hi)}" y2="${Y(hi)}" stroke="var(--muted)" stroke-dasharray="2 3"/><text x="${X(hi) - 4}" y="${Y(hi) + 14}" text-anchor="end">par = perp: rest</text>`;
  pts.forEach(p => { g += `<circle cx="${X(Math.log10(p[0])).toFixed(1)}" cy="${Y(Math.log10(p[1])).toFixed(1)}" r="${p[2] === 0 ? 6 : 4}" fill="${p[2] === 0 ? 'var(--ink)' : C(1)}" data-tip="k = ${p[2]}: par = ${fmt(p[0])}, perp = ${fmt(p[1])}"/>`; });
  g += `<text x="56" y="34">par (across) and perp (up), log scale</text>`;
  $('lc-svg').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}" role="img" aria-label="The orbit in light-cone coordinates">${g}</svg>`;
  const vel = lv.map(q => { const par = Math.pow(PHI, 2 * q.k) * par0, perp = Math.pow(PSI, 2 * q.k) * perp0; return [q.k, (par - perp) / (par + perp)]; });
  const vint = lv.map(q => { const B = Number(q.B); return [q.k, Math.sqrt(5 * B * B / (5 * B * B + 4 * N))]; }), floor = Math.sqrt(5 / (5 + 4 * N));
  plot($('lc-v'), {w: 560, h: 300, x: {min: 0, max: lv.length - 1, label: 'level k'}, y: {min: -1.05, max: 1.05, label: 'velocity'}, hlines: [{y: 1, label: 'light', color: 'var(--muted)'}, {y: floor, label: '√(5/(5 + 4N))', color: C(3)}],
    series: [{pts: vel, line: true, color: C(1), r: 3}, {pts: vint, color: C(4), r: 6, open: true}]});
  const v0 = (par0 - perp0) / (par0 + perp0), add = (v0 + Math.sqrt(5) / 3) / (1 + v0 * Math.sqrt(5) / 3);
  $('st-lc').innerHTML = stat(fmt(Math.tanh(2 * LPHI), 12) + ' = ' + fmt(Math.sqrt(5) / 3, 12), 'tanh(2 log φ) and √5/3 (squeeze_speed)') + stat(fmt(add, 10) + ' = ' + fmt(vel[1][1], 10), 'v ⊕ √5/3 by the relativistic law, and v one level up (squeeze_boost)')
    + stat(fmt(Math.abs(vel[0][1]), 8) + ' = ' + fmt(vint[0][1], 8), '|v| and √(5B²/(5B² + 4N)) at level 0 (velocity_sq_E8)') + stat(String(N), 'the mass N = par · perp, at least 1 (matter_minus_light)');
}

// ----------------------------------------------------------------------------------------------- 7 · the depth
let DN = 214;
const rwF = b => Math.exp(Math.pow(Math.log(Math.log(b)), 2)) / Math.sqrt(b);   // the inequality of reference_weak
function rwBand(){ const g = u => Math.pow(Math.log(u), 2) - u / 2, bis = (a, b) => { for (let i = 0; i < 200; i++){ const m = (a + b) / 2; if ((g(a) > 0) === (g(m) > 0)) a = m; else b = m; } return (a + b) / 2; };
  return [Math.exp(bis(1.5, 8)), Math.exp(bis(8, 40))]; }
function drawDepth(){
  const sl = Math.pow(10, +$('ds').value), bar = Math.pow(10, +$('db').value); $('dsv').textContent = fmt(sl, 4); $('dbv').textContent = fmt(bar, 4);
  $('dn').innerHTML = [214, 240].map(n => `<button class="btn${n === DN ? ' on' : ''}" data-n="${n}">${n}</button>`).join(' ');
  $('dn').querySelectorAll('button').forEach(b => b.addEventListener('click', () => { DN = +b.dataset.n; drawDepth(); }));
  $('dg').innerHTML = [['SU(2)', 8], ['SU(3)', 18]].map(g => `<button class="btn" data-c="${g[1]}">${g[0]}</button>`).join(' ');
  $('dg').querySelectorAll('button').forEach(b => b.addEventListener('click', () => { $('ds').value = Math.log10(11 * (+b.dataset.c) / (24 * Math.PI * Math.PI)); drawDepth(); }));
  const ext = bar / sl, bP = DN * sl * LPHI, tP = (bar - bP) / sl, [b1, b2] = rwBand();
  const pts = []; for (let k = 0; k <= 600; k++){ const t = ext * k / 600; pts.push([t, Math.max(bar - sl * t, 1e-3)]); }
  plot($('dp-flow'), {w: 560, h: 300, x: {min: 0, max: ext, label: 'log-dilation σ from the reference level'}, y: {min: 1, max: bar * 3, log: true, label: 'coupling β', fmt: lfmt, ticks: lticks(1, bar * 3)},
    bands: [{y0: b1, y1: b2, label: 'reference_weak fails'}], vlines: [{x: tP, label: 'Planck cell', color: C(2)}], series: [{pts, line: true, color: C(1)}],
    marks: [{x: tP, y: bP, label: 'β_P = ' + fmt(bP, 3), color: C(2)}, {x: 0, y: bar, label: 'bar', color: 'var(--ink)'}]});
  const rw = []; for (let k = 0; k <= 500; k++){ const b = Math.pow(10, 0.05 + k * 7.95 / 500); rw.push([b, rwF(b)]); }
  plot($('dp-rw'), {w: 560, h: 300, x: {min: 1.12, max: 1e8, log: true, label: 'b', fmt: lfmt}, y: {min: 0.05, max: 20, log: true, label: 'exp((log log b)²)/√b', fmt: lfmt},
    hlines: [{y: 1, label: '1', color: C(2)}], vlines: [{x: b1, label: fmt(b1, 3), color: 'var(--muted)'}, {x: b2, label: fmt(b2, 4), color: 'var(--muted)'}, {x: bar, label: 'bar', color: C(1)}],
    series: [{pts: rw, line: true, color: C(1)}], marks: [{x: bP, y: rwF(bP), label: 'β_P', color: C(2)}]});
  $('st-dp').innerHTML = stat(fmt(ext / LPHI, 4), 'depth in golden rungs, extinction/log φ (depth_gt: > 240)') + stat(fmt(bP, 4), 'planckCoupling n · slope · log φ')
    + stat(fmt(tP, 5), 'planckTime (bar − β_P)/slope') + stat(fmt(ext - tP, 6) + ' = ' + fmt(DN * LPHI, 6), 'extinction − planckTime = n log φ (planck_depth)')
    + stat(fmt((650000 - bP) / sl, 5) + (bar > 650000 ? ' < ' : ' ? ') + fmt(tP, 5), 'planckTime_gt, at this bar') + stat(fmt(b1, 4) + ' and ' + fmt(b2, 7), 'where reference_weak’s inequality turns');
}

// --------------------------------------------------------------------------------------------- 8 · the corners
// the (2,3,n) triangle with its right angle at A (the corner i), π/3 at B (the corner ρ), π/n at C; tilings by reflections in its sides
const S_TRI = scene($('cv-tri'), {az: 0.5, el: 0.55, scale: 1.18});
let TRI_N = 5;
const triSides = n => { const g = n === Infinity ? 0 : Math.PI / n; return {cc: Math.cos(g) / Math.sin(Math.PI / 3), cb: Math.cos(Math.PI / 3) / Math.sin(g)}; };  // cos/cosh of the sides AB (c) and AC (b), the law of cosines for angles
function sphereTiles(n){
  const {cc, cb} = triSides(n), c = Math.acos(Math.min(1, cc)), b = Math.acos(Math.min(1, cb)), A = [0, 0, 1], B = [Math.sin(c), 0, Math.cos(c)], Cv = [0, Math.sin(b), Math.cos(b)];
  const cross = (u, v) => [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]], dot = (u, v) => u[0] * v[0] + u[1] * v[1] + u[2] * v[2];
  const refl = (v, p, q) => { const m = cross(p, q), k = 2 * dot(v, m) / dot(m, m); return [v[0] - k * m[0], v[1] - k * m[1], v[2] - k * m[2]]; };
  const key = t => t.map(v => v.map(x => Math.round(x * 1e4)).join(',')).sort().join('|');
  const start = {v: [A, B, Cv], par: 0}, seen = new Set([key(start.v)]), out = [start], queue = [start], want = 24 * n / (6 - n);
  while (queue.length && out.length < want + 5){ const t = queue.shift(); [[0, 1], [1, 2], [2, 0]].forEach(([i, j]) => { const v = t.v.map(w => refl(w, t.v[i], t.v[j])), kk = key(v); if (!seen.has(kk)){ seen.add(kk); const u = {v, par: 1 - t.par}; out.push(u); queue.push(u); } }); }
  return {tiles: out, want, sides: [c, b]};
}
function drawTriangle(){
  const n = TRI_N, ninf = n === Infinity; $('cnv').textContent = ninf ? '∞' : n;
  const kind = ninf || n > 6 ? 'hyp' : n === 6 ? 'flat' : 'sph', ex = ninf ? -Math.PI / 6 : Math.PI * (1 / n - 1 / 6);
  $('tri-h').textContent = 'The (2,3,' + (ninf ? '∞' : n) + ') triangle and its tiling: ' + (kind === 'sph' ? 'on the sphere' : kind === 'flat' ? 'in the plane' : 'in the Poincaré disc');
  $('tri-cap').innerHTML = 'The triangle with angles <code>π/2</code> (at <code>i</code>), <code>π/3</code> (at <code>ρ</code>) and <code>π/' + (ninf ? '∞ = 0' : n) + '</code>, its sides from the law of cosines for angles, and its images under the reflections in its sides; the first triangle is dark. '
    + (kind === 'sph' ? 'On the sphere there are <code>4π/excess = 24n/(6 − n)</code> of them (turn it by dragging).' : kind === 'flat' ? 'The hexagon: excess zero, the flat <code>30°–60°–90°</code> triangle.' : (ninf ? 'The modular triangle: its third corner is ideal, on the circle at infinity, the cusp.' : 'The excess is negative: the triangles shrink toward the circle at infinity.'));
  const tc = $('tri-flat'), cv = $('cv-tri'), labels = ['i · π/2 · ladder 0', 'ρ · π/3 · ladder 1', ninf ? '∞ · the cusp · ladder 4' : 'π/' + n + ' · ladder ' + fmt(4 * Math.pow(Math.cos(Math.PI / n), 2), 4)];
  if (kind === 'sph'){
    tc.style.display = 'none'; cv.style.display = 'block';
    const T = sphereTiles(n), items = [], ink = cssRGB('--ink'), cA = RGB(1), cB = cssRGB('--panel');
    const sub = 6, nrm = v => { const L = Math.hypot(v[0], v[1], v[2]); return [v[0] / L, v[1] / L, v[2] / L]; };
    T.tiles.forEach((t, ti) => { const [P, Q, R] = t.v, pt = (i, j) => { const k = sub - i - j; return nrm([(P[0] * k + Q[0] * i + R[0] * j) / sub, (P[1] * k + Q[1] * i + R[1] * j) / sub, (P[2] * k + Q[2] * i + R[2] * j) / sub]); };
      const col = ti === 0 ? mix(cA, ink, 0.35) : t.par ? cA : mix(cB, cA, 0.25);
      for (let i = 0; i < sub; i++) for (let j = 0; j < sub - i; j++){ items.push({t: 'f', p: [pt(i, j), pt(i + 1, j), pt(i, j + 1)], c: col, a: 1, e: 0}); if (i + j < sub - 1) items.push({t: 'f', p: [pt(i + 1, j), pt(i + 1, j + 1), pt(i, j + 1)], c: col, a: 1, e: 0}); }
      [[P, Q], [Q, R], [R, P]].forEach(([u, v]) => { for (let s = 0; s < 6; s++){ const a = s / 6, b = (s + 1) / 6, m1 = nrm(u.map((x, i) => x * (1 - a) + v[i] * a)), m2 = nrm(u.map((x, i) => x * (1 - b) + v[i] * b)); items.push({t: 'l', p: [m1.map(x => x * 1.002), m2.map(x => x * 1.002)], c: ink, a: 0.5, w: 0.7}); } }); });
    const V0 = T.tiles[0].v; [0, 1, 2].forEach(i => { items.push({t: 'p', p: V0[i].map(x => x * 1.01), r: 4.5, c: [RGB(2), RGB(3), RGB(4)][i]}); items.push({t: 'x', p: V0[i].map(x => x * 1.16), s: labels[i], c: [RGB(2), RGB(3), RGB(4)][i]}); });
    S_TRI.render(items);
    $('st-tri').innerHTML = stat(String(T.tiles.length) + ' = ' + T.want, 'triangles found by reflection, against 24n/(6 − n)') + stat(fmt(ex, 5), 'excess π(1/n − 1/6) = area') + stat(fmt(T.sides[0], 4) + ', ' + fmt(T.sides[1], 4), 'sides i–ρ and i–(π/n)');
    return;
  }
  tc.style.display = 'block'; cv.style.display = 'none';
  const W = 560, H = 470, R0 = 210, cx = W / 2, cy = H / 2 + 6;
  let g = '', count = 0;
  if (kind === 'flat'){
    const s = 70, X = p => cx - 60 + p[0] * s, Y = p => cy + 60 - p[1] * s, A = [0, 0], B = [1, 0], Cv = [0, Math.sqrt(3)];
    const refl = (v, p, q) => { const dx = q[0] - p[0], dy = q[1] - p[1], L = dx * dx + dy * dy, t = ((v[0] - p[0]) * dx + (v[1] - p[1]) * dy) / L, fx = p[0] + t * dx, fy = p[1] + t * dy; return [2 * fx - v[0], 2 * fy - v[1]]; };
    const key = t => t.map(v => v.map(x => Math.round(x * 1e3)).join(',')).sort().join('|'), start = {v: [A, B, Cv], par: 0}, seen = new Set([key(start.v)]), out = [start], queue = [start];
    while (queue.length && out.length < 900){ const t = queue.shift(); [[0, 1], [1, 2], [2, 0]].forEach(([i, j]) => { const v = t.v.map(w => refl(w, t.v[i], t.v[j])), kk = key(v), cxm = (v[0][0] + v[1][0] + v[2][0]) / 3, cym = (v[0][1] + v[1][1] + v[2][1]) / 3;
      if (!seen.has(kk) && Math.abs(X([cxm, 0]) - cx) < W / 2 + 40 && Math.abs(Y([0, cym]) - cy) < H / 2 + 40){ seen.add(kk); const u = {v, par: 1 - t.par}; out.push(u); queue.push(u); } }); }
    out.forEach((t, ti) => { g += `<polygon points="${t.v.map(p => X(p).toFixed(1) + ',' + Y(p).toFixed(1)).join(' ')}" fill="${ti === 0 ? 'var(--ink)' : C(1)}" fill-opacity="${ti === 0 ? 0.5 : t.par ? 0.28 : 0.06}" stroke="var(--muted)" stroke-width="0.6"/>`; });
    count = out.length; [A, B, Cv].forEach((p, i) => { g += `<circle cx="${X(p)}" cy="${Y(p)}" r="5" fill="${C(i + 2)}"/><text x="${X(p) + 8}" y="${Y(p) - 8}" fill="${C(i + 2)}" style="font-weight:650">${esc(labels[i])}</text>`; });
    g = `<rect x="0" y="0" width="${W}" height="${H}" fill="var(--panel)"/>` + g;
  } else {
    const {cc, cb} = triSides(n), c = Math.acosh(cc), b = ninf ? Infinity : Math.acosh(cb);
    const A = [0, 0], B = [Math.tanh(c / 2), 0], Cv = [0, ninf ? 1 : Math.tanh(b / 2)];
    const geo = (p, q) => { const cr = p[0] * q[1] - p[1] * q[0]; if (Math.abs(cr) < 1e-12) return null; const a11 = 2 * p[0], a12 = 2 * p[1], a21 = 2 * q[0], a22 = 2 * q[1], r1 = p[0] * p[0] + p[1] * p[1] + 1, r2 = q[0] * q[0] + q[1] * q[1] + 1, det = a11 * a22 - a12 * a21;
      const ccx = (r1 * a22 - a12 * r2) / det, ccy = (a11 * r2 - r1 * a21) / det; return {c: [ccx, ccy], r2: ccx * ccx + ccy * ccy - 1}; };
    const refl = (v, p, q) => { const G = geo(p, q); if (!G){ const L = Math.hypot(p[0] - q[0], p[1] - q[1]) > 1e-12 ? [q[0] - p[0], q[1] - p[1]] : [p[0], p[1]], l2 = L[0] * L[0] + L[1] * L[1], t = (v[0] * L[0] + v[1] * L[1]) / l2; return [2 * t * L[0] - v[0], 2 * t * L[1] - v[1]]; }
      const dx = v[0] - G.c[0], dy = v[1] - G.c[1], d2 = dx * dx + dy * dy; return [G.c[0] + G.r2 * dx / d2, G.c[1] + G.r2 * dy / d2]; };
    const X = p => cx + R0 * p[0], Y = p => cy - R0 * p[1];
    const key = t => t.map(v => v.map(x => Math.round(x * 1e5)).join(',')).sort().join('|'), size = t => Math.max(...[[0, 1], [1, 2], [2, 0]].map(([i, j]) => Math.hypot(t[i][0] - t[j][0], t[i][1] - t[j][1])));
    const start = {v: [A, B, Cv], par: 0}, seen = new Set([key(start.v)]), out = [start], queue = [start];
    while (queue.length && out.length < 2600){ const t = queue.shift(); [[0, 1], [1, 2], [2, 0]].forEach(([i, j]) => { const v = t.v.map(w => refl(w, t.v[i], t.v[j])), kk = key(v);
      if (!seen.has(kk) && size(v) > 0.012 && v.every(w => Math.hypot(w[0], w[1]) < 1 + 1e-9)){ seen.add(kk); const u = {v, par: 1 - t.par}; out.push(u); queue.push(u); } }); }
    const side = (p, q) => { const G = geo(p, q); if (!G) return `L${X(q).toFixed(2)},${Y(q).toFixed(2)}`; const r = Math.sqrt(G.r2) * R0, P = [X(p), Y(p)], Q = [X(q), Y(q)], Cc = [X(G.c), Y(G.c)], cr = (P[0] - Cc[0]) * (Q[1] - Cc[1]) - (P[1] - Cc[1]) * (Q[0] - Cc[0]); return `A${r.toFixed(2)},${r.toFixed(2)} 0 0 ${cr > 0 ? 1 : 0} ${Q[0].toFixed(2)},${Q[1].toFixed(2)}`; };
    g += `<circle cx="${cx}" cy="${cy}" r="${R0}" fill="var(--panel)" stroke="var(--line)" stroke-width="1.4"/>`;
    out.forEach((t, ti) => { const [P, Q, Rr] = t.v; g += `<path d="M${X(P).toFixed(2)},${Y(P).toFixed(2)}${side(P, Q)}${side(Q, Rr)}${side(Rr, P)}Z" fill="${ti === 0 ? 'var(--ink)' : C(1)}" fill-opacity="${ti === 0 ? 0.5 : t.par ? 0.3 : 0.05}" stroke="var(--muted)" stroke-width="0.5"/>`; });
    count = out.length; [A, B, Cv].forEach((p, i) => { g += `<circle cx="${X(p)}" cy="${Y(p)}" r="5" fill="${C(i + 2)}"/><text x="${X(p) + 8}" y="${Y(p) + (i === 2 ? -10 : 18)}" fill="${C(i + 2)}" style="font-weight:650">${esc(labels[i])}</text>`; });
  }
  tc.innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}" role="img" aria-label="The (2,3,n) tiling">${g}</svg>`;
  $('st-tri').innerHTML = stat(String(count), 'triangles drawn') + stat(fmt(ex, 5), 'excess π(1/n − 1/6)' + (kind === 'flat' ? ': zero, flat' : ': negative, hyperbolic'));
}
const S_CUBE = scene($('cv-cube'), {az: 0.62, el: 0.42, scale: 2.05});
// YM.Signed on the three space axes (time fixed): an axis i goes to perm i, with a sign when flip i (YM/Space/Index.lean, act and *)
const sg = (p, f) => ({p, f}), sgId = sg([0, 1, 2], [0, 0, 0]);
const sgMul = (a, b) => sg([0, 1, 2].map(i => a.p[b.p[i]]), [0, 1, 2].map(i => a.f[b.p[i]] ^ b.f[i]));
const sgAct = (s, x) => { const y = [0, 0, 0]; [0, 1, 2].forEach(i => { y[s.p[i]] = s.f[i] ? -x[i] : x[i]; }); return y; };
const sgEq = (a, b) => a.p.every((v, i) => v === b.p[i]) && a.f.every((v, i) => v === b.f[i]);
const MOVES = [['colourSwap 0', sg([0, 1, 2], [1, 0, 0])], ['colourSwap 1', sg([0, 1, 2], [0, 1, 0])], ['colourSwap 2', sg([0, 1, 2], [0, 0, 1])], ['colourCycle', sg([1, 2, 0], [0, 0, 0])], ['quarterTurn', sg([1, 0, 2], [1, 0, 0])]];
let CUBE_G = sgId, CUBE_W = [];
const sgPow = (a, k) => { let r = sgId; for (let i = 0; i < k; i++) r = sgMul(a, r); return r; };
const sgStr = s => 'perm: 0 ↦ ' + s.p[0] + ', 1 ↦ ' + s.p[1] + ', 2 ↦ ' + s.p[2] + ' (time 3 ↦ 3);  flip: ' + s.f.map((v, i) => i + ' ' + (v ? 'true' : 'false')).join(', ');
function cubeItems(){
  const items = [], ink = cssRGB('--ink'), mut = cssRGB('--muted'), V = [-1, 1];
  V.forEach(a => V.forEach(b => { items.push({t: 'l', p: [[-1, a, b], [1, a, b]], c: mut, a: 0.7, w: 1}); items.push({t: 'l', p: [[a, -1, b], [a, 1, b]], c: mut, a: 0.7, w: 1}); items.push({t: 'l', p: [[a, b, -1], [a, b, 1]], c: mut, a: 0.7, w: 1}); }));
  [0, 1, 2].forEach(k => { const q = (u, v) => { const p = [0, 0, 0]; p[k] = 0; p[(k + 1) % 3] = u; p[(k + 2) % 3] = v; return p; };
    items.push({t: 'f', p: [q(-1, -1), q(1, -1), q(1, 1)], c: RGB(k + 1), a: 0.13, e: 0}); items.push({t: 'f', p: [q(-1, -1), q(1, 1), q(-1, 1)], c: RGB(k + 1), a: 0.13, e: 0});
    items.push({t: 'x', p: q(1.15, 1.15), s: '(100) sheet of axis ' + k, c: RGB(k + 1), size: 11}); });
  items.push({t: 'l', p: [[-1.25, -1.25, -1.25], [1.25, 1.25, 1.25]], c: ink, a: 0.6, w: 1.2, dash: [4, 3]}); items.push({t: 'x', p: [1.36, 1.36, 1.36], s: '[111]', c: ink});
  const E = [[1, 0, 0], [0, 1, 0], [0, 0, 1]], img = E.map(e => sgAct(CUBE_G, e));
  items.push({t: 'f', p: E, c: mut, a: 0.18, e: 0.4}); items.push({t: 'f', p: img, c: cssRGB('--c5'), a: 0.85, e: 0.9, w: 1.2});
  E.forEach((e, i) => { items.push({t: 'p', p: e, r: 3, c: RGB(i + 1)}); items.push({t: 'p', p: img[i], r: 6, c: RGB(i + 1)}); items.push({t: 'l', p: [[0, 0, 0], img[i]], c: RGB(i + 1), w: 2, head: true}); });
  return items;
}
function drawCube(){
  S_CUBE.render(cubeItems());
  const cyc = MOVES[3][1], qt = MOVES[4][1], s0 = MOVES[0][1], s1 = MOVES[1][1], s2 = MOVES[2][1];
  const perm = sg(CUBE_G.p, [0, 0, 0]), flips = sg([0, 1, 2], CUBE_G.f), fac = sgMul(perm, flips);
  const all = new Set(), stack = [sgId]; while (stack.length){ const x = stack.pop(), kk = JSON.stringify(x); if (all.has(kk)) continue; all.add(kk); MOVES.forEach(m => stack.push(sgMul(m[1], x))); }
  $('cube-text').textContent = 'word: ' + (CUBE_W.length ? CUBE_W.join(' · ') : '1') + '\n\ng = ' + sgStr(CUBE_G) + '\n\ncube_eq_perm_mul_swaps:  g = {perm := g.perm, flip := false} * {perm := refl, flip := g.flip}\n  {perm, no flip} = ' + sgStr(perm) + '\n  {refl, g.flip}  = ' + sgStr(flips) + '\n  product equals g: ' + (sgEq(fac, CUBE_G) ? 'yes' : 'NO');
  $('st-cube').innerHTML = stat(sgEq(sgPow(cyc, 3), sgId) && !sgEq(cyc, sgId) ? 'yes' : 'NO', 'colourCycle³ = 1, colourCycle ≠ 1') + stat(sgEq(sgPow(qt, 4), sgId) && !sgEq(sgPow(qt, 2), sgId) ? 'yes' : 'NO', 'quarterTurn has order 4')
    + stat(sgEq(sgMul(qt, qt), sgMul(s0, s1)) ? 'yes' : 'NO', 'quarterTurn² = colourSwap 0 · colourSwap 1') + stat(sgEq(sgMul(s0, s2), sgMul(s2, s0)) && sgEq(sgMul(s0, s0), sgId) ? 'yes' : 'NO', 'swaps: involutions, commuting')
    + stat(String(all.size), 'elements the five moves generate');
}
S_CUBE.redraw = drawCube;
const S_JIT = scene($('cv-jit'), {az: 0.55, el: 0.38, scale: 1.55, ratio: 0.6});
let JQ = false;
function jitter(t, B){ const out = []; [0, 1, 2].forEach(k => [1, -1].forEach(a => [1, -1].forEach(b => { const v = [0, 0, 0]; v[(k + 1) % 3] = B ? b * t : a; v[(k + 2) % 3] = B ? a : b * t; out.push({k, a, b, v}); }))); return out; }   // jitterA (B = false), jitterB (B = true)
function drawJitter(){
  const t = +$('jt').value; $('jtv').textContent = fmt(t, 4);
  const A = jitter(t, false), items = [], mut = cssRGB('--muted'), ink = cssRGB('--ink');
  const face = (s0, s1, s2) => [[0, s1, s2 * t], [s0 * t, 0, s2], [s0, s1 * t, 0]];
  [1, -1].forEach(s0 => [1, -1].forEach(s1 => [1, -1].forEach(s2 => { const on = s0 > 0 && s1 > 0 && s2 > 0; items.push({t: 'f', p: face(s0, s1, s2), c: on ? ink : mut, a: on ? 0.55 : 0.22, e: 0.6}); })));
  [0, 1, 2].forEach(k => { const vs = A.filter(q => q.k === k), ord = [[1, 1], [1, -1], [-1, -1], [-1, 1]].map(([a, b]) => vs.find(q => q.a === a && q.b === b).v);
    for (let i = 0; i < 4; i++) items.push({t: 'l', p: [ord[i], ord[(i + 1) % 4]], c: RGB(k + 1), w: 2.2}); });
  A.forEach(q => items.push({t: 'p', p: q.v, r: 5.5, c: RGB(q.k + 1)}));
  let match = 0;
  if (JQ){ const Bv = jitter(t, true), d2 = (u, w) => u.reduce((s, x, i) => s + (x - w[i]) * (x - w[i]), 0);
    Bv.forEach(q => items.push({t: 'p', p: q.v, r: 9, c: ink, ring: true})); A.forEach(q => { const w = [-q.v[1], q.v[0], q.v[2]]; items.push({t: 'p', p: w, r: 3, c: ink}); if (Bv.some(r => d2(r.v, w) < 1e-12)) match++; }); }
  S_JIT.render(items);
  const d2 = (u, w) => u.reduce((s, x, i) => s + (x - w[i]) * (x - w[i]), 0), fc = face(1, 1, 1);
  $('st-jit').innerHTML = stat(fmt(d2(fc[0], fc[1]), 6) + ', ' + fmt(d2(fc[1], fc[2]), 6) + ', ' + fmt(d2(fc[2], fc[0]), 6), 'the (111) face’s three sides² (face_equilateral)')
    + stat('2 × ' + fmt(2 * t, 4), 'each sheet’s rectangle') + stat(A.every(q => q.v[q.k] === 0) ? 'yes' : 'NO', 'colour k has coordinate k zero (jitterA_sheet)') + (JQ ? stat(match + ' of 12', 'quarter-turn images that are vertices of jitterB') : '');
}
S_JIT.redraw = drawJitter;
function drawCorners(){
  const n = TRI_N === Infinity ? 1e9 : TRI_N, a = Math.PI / n, co = Math.cos(a);
  const W = 560, H = 210, F = frame(W, H, -1.3, 3.2, -1.2, 1.2, 8);
  let g = `<circle cx="${F.X(0)}" cy="${F.Y(0)}" r="${F.X(1) - F.X(0)}" fill="none" class="axis"/><line class="axis" x1="${F.X(-1.2)}" y1="${F.Y(0)}" x2="${F.X(1.2)}" y2="${F.Y(0)}"/>`;
  const arc = []; for (let k = 0; k <= 40; k++){ const t = a * k / 40; arc.push([0.32 * Math.cos(t), 0.32 * Math.sin(t)]); }
  g += `<path d="${pathOf(arc, F)}" fill="none" stroke="${C(2)}" stroke-width="1.6"/><line x1="${F.X(0)}" y1="${F.Y(0)}" x2="${F.X(co)}" y2="${F.Y(Math.sin(a))}" stroke="${C(1)}" stroke-width="2"/>`;
  g += `<line x1="${F.X(co)}" y1="${F.Y(Math.sin(a))}" x2="${F.X(co)}" y2="${F.Y(0)}" stroke="var(--muted)" stroke-dasharray="3 3"/><line x1="${F.X(0)}" y1="${F.Y(0)}" x2="${F.X(co)}" y2="${F.Y(0)}" stroke="${C(1)}" stroke-width="4" opacity="0.5"/>`;
  g += `<text x="${F.X(0.36)}" y="${F.Y(0.14)}" fill="${C(2)}">π/${TRI_N === Infinity ? '∞' : n}</text><text x="${F.X(co / 2)}" y="${F.Y(-0.16)}" text-anchor="middle" fill="${C(1)}">cos = ${esc(fmt(co, 4))}</text>`;
  const X0 = F.X(1.5), X1 = F.X(3.05), LX = v => X0 + v / 4 * (X1 - X0), ly = F.Y(-0.55);
  g += `<line class="axis" x1="${X0}" y1="${ly}" x2="${X1}" y2="${ly}"/>`;
  [[0, 'i'], [1, 'ρ'], [2, ''], [3, 'hexagon'], [4, 'cusp']].forEach(([v, l], k) => { g += `<line class="axis" x1="${LX(v)}" y1="${ly - 6}" x2="${LX(v)}" y2="${ly + 6}"/><text x="${LX(v)}" y="${ly + (k % 2 ? 34 : 20)}" text-anchor="middle">${v} ${esc(l)}</text>`; });
  const s = 4 * co * co; g += `<circle cx="${LX(s)}" cy="${ly}" r="6" fill="${s <= 3 + 1e-9 ? 'var(--sealed)' : 'var(--open)'}"/><text x="${LX(s)}" y="${ly - 12}" text-anchor="middle" class="ink">4cos²(π/n) = ${esc(fmt(s, 4))}</text>`;
  g += `<text x="${X0}" y="${F.Y(1.0)}">the ladder value of the corner</text>`;
  $('cn-circ').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}" role="img" aria-label="The corner on the circle">${g}</svg>`;
  const pass = [], fail = []; for (let m = 2; m <= 15; m++){ const c2 = Math.pow(Math.cos(Math.PI / m), 2); (c2 <= 0.75 + 1e-12 ? pass : fail).push([m, c2, 'n = ' + m + ': cos²(π/n) = ' + fmt(c2, 6) + '; excess ' + fmt(Math.PI * (1 / m - 1 / 6), 4)]); }
  plot($('cn-bars'), {w: 560, h: 200, x: {min: 1.5, max: 15.5, label: 'n', ticks: [2, 3, 4, 5, 6, 7, 8, 10, 12, 15]}, y: {min: 0, max: 1.02, label: 'cos²(π/n)', ticks: [0, 0.25, 0.5, 0.75, 1]},
    hlines: [{y: 0.75, label: '3/4 = κ at norm 3', color: C(2)}], vlines: TRI_N === Infinity ? [] : [{x: n, label: '', color: 'var(--ink)'}], series: [{pts: pass, color: 'var(--sealed)', r: 4.5}, {pts: fail, color: 'var(--open)', r: 4.5}]});
  $('st-cn').innerHTML = stat(fmt(co * co, 6), 'cos²(π/n)') + stat(co * co <= 0.75 + 1e-12 ? 'passes' : 'does not pass', 'against 3/4 (cornerPasses_iff_le_six)')
    + stat(fmt(4 * 3 / 16, 4), 'κ = 4q/(q + 1)² at q = 3 (kappa_of_three)') + stat(fmt(Math.pow(Math.cos(Math.PI / 6), 2), 15), 'cos²(π/6) (cos_sq_hexagon: 3/4)') + stat(fmt(Math.pow(Math.cos(Math.PI / 7), 2), 6), 'cos²(π/7) > 3/4');
}
function setN(n){ TRI_N = n; if (n !== Infinity) $('cn').value = n; drawTriangle(); drawCorners(); }
S_TRI.redraw = drawTriangle;

// ---------------------------------------------------------------------------------------------- 9 · the rings and the braid
let PT_M = 1;
const mv8 = (M, v) => M.map(row => row.reduce((s, x, j) => s + x * v[j], 0));
const PET = (() => { const P = D.petrie, rings = P.seeds.map(s => { const r = [s]; for (let i = 1; i < 30; i++) r.push(mv8(P.cox, r[i - 1])); return r; });
  const mm = (A, B) => A.map(row => B[0].map((_, j) => row.reduce((s, x, k) => s + x * B[k][j], 0))), I = P.cox.map((r, i) => r.map((_, j) => +(i === j)));
  const pw = [I]; for (let k = 1; k <= 30; k++) pw.push(mm(pw[k - 1], P.cox));
  const gold = pw[6].map((r, i) => r.map((x, j) => x + pw[24][i][j]));
  return {rings, pw, gold, closes: rings.every(r => mv8(P.cox, r[29]).every((x, i) => x === r[0][i])), cox30: pw[30].every((r, i) => r.every((x, j) => x === +(i === j)))}; })();
function petriePlane(m){   // the real plane of the ζ^m eigenvector Σ_j ζ^(−mj) C^j w, in the coordinates S·n; an orthonormal pair (u, v)
  const w = D.petrie.seeds[0], re = Array(8).fill(0), im = Array(8).fill(0);
  for (let j = 0; j < 30; j++){ const cj = mv8(PET.pw[j], w), ang = -2 * Math.PI * m * j / 30; for (let i = 0; i < 8; i++){ re[i] += Math.cos(ang) * cj[i]; im[i] += Math.sin(ang) * cj[i]; } }
  const a = mv8(D.petrie.srm, re), b = mv8(D.petrie.srm, im), dot = (x, y) => x.reduce((s, t, i) => s + t * y[i], 0), na = Math.sqrt(dot(a, a));
  const u = a.map(x => x / na), bb = b.map((x, i) => x - dot(b, u) * u[i]), nb = Math.sqrt(dot(bb, bb)), v = bb.map(x => x / nb);
  return {u, v, re, im, ortho: Math.abs(dot(a, b)) / (na * Math.sqrt(dot(b, b))), ratio: Math.sqrt(dot(b, b)) / na};
}
function drawPetrie(){
  const k = +$('ptk').value; $('ptkv').textContent = k;
  $('pt-m').innerHTML = [[1, 'fold'], [11, 'fold'], [7, 'twin'], [13, 'twin']].map(([m, s]) => `<button class="btn${m === PT_M ? ' on' : ''}" data-m="${m}">m = ${m} (${s})</button>`).join(' ');
  $('pt-m').querySelectorAll('button').forEach(b => b.addEventListener('click', () => { PT_M = +b.dataset.m; drawPetrie(); }));
  const P = petriePlane(PT_M), ev = 2 * Math.cos(2 * Math.PI * PT_M / 5);
  const apply = n => { let x = n.slice(); if (k > 0) for (let i = 0; i < k; i++) x = mv8(PET.gold, x); if (k < 0) for (let i = 0; i < -k; i++){ const gx = mv8(PET.gold, x); x = x.map((t, j) => gx[j] + t); } return x; };   // G⁻¹ = G + 1 (BraidLadder.gold_mul_inv)
  const proj = n => { const s = mv8(D.petrie.srm, n); return [s.reduce((a, t, i) => a + t * P.u[i], 0), s.reduce((a, t, i) => a + t * P.v[i], 0)]; };
  const pts = PET.rings.map(r => r.map(n => proj(apply(n)))), base = PET.rings.map(r => r.map(n => proj(n)));
  const rmax = Math.max(...base.flat().map(p => Math.hypot(p[0], p[1]))) * Math.max(1, Math.pow(Math.abs(ev), k));
  const W = 560, H = 520, R0 = 235 / rmax, cx = W / 2, cy = H / 2;
  const cols = ['var(--c1)', 'var(--c2)', 'var(--c3)', 'var(--c4)', 'var(--c5)', 'var(--c6)', 'var(--ink)', 'var(--muted)'];
  let g = `<rect width="${W}" height="${H}" fill="var(--panel)"/>`, spread = 0;
  pts.forEach((r, ri) => { const rad = r.map(p => Math.hypot(p[0], p[1])), mean = rad.reduce((a, b) => a + b, 0) / 30; spread = Math.max(spread, ...rad.map(x => Math.abs(x - mean) / mean));
    g += `<polygon points="${r.map(p => (cx + R0 * p[0]).toFixed(1) + ',' + (cy - R0 * p[1]).toFixed(1)).join(' ')}" fill="none" stroke="${cols[ri]}" stroke-width="0.6" stroke-opacity="0.45"/>`;
    r.forEach((p, j) => { g += `<circle cx="${(cx + R0 * p[0]).toFixed(1)}" cy="${(cy - R0 * p[1]).toFixed(1)}" r="3.4" fill="${cols[ri]}" data-tip="ring ${ri + 1}, C^${j} of its first root"/>`; }); });
  g += `<text x="10" y="18">m = ${PT_M}: C turns this plane by 2π·${PT_M}/30; G = 2cos(2π·${PT_M}/5) = ${esc(fmt(ev, 6))} here</text>`;
  $('pt-svg').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}" role="img" aria-label="The 240 roots in the plane of an eigenline of C">${g}</svg>`;
  // the scale G^k gives on this plane, measured
  const r0 = base[0][0], r1 = pts[0][0], meas = Math.hypot(r0[0], r0[1]) > 1e-9 ? (r1[0] * r0[0] + r1[1] * r0[1]) / (r0[0] * r0[0] + r0[1] * r0[1]) : NaN;
  const tw = D.petrie.fa.map((row, i) => row.reduce((s, x, j) => s + x * P.re[j], 0) + D.petrie.fb[i].reduce((s, x, j) => s + x * P.re[j], 0) * PSI), fo = D.petrie.fa.map((row, i) => row.reduce((s, x, j) => s + x * P.re[j], 0) + D.petrie.fb[i].reduce((s, x, j) => s + x * P.re[j], 0) * PHI);
  const twn = Math.hypot(...tw), fon = Math.hypot(...fo);
  $('st-pt').innerHTML = stat(PET.closes && PET.cox30 ? 'yes' : 'NO', 'each orbit closes after 30, C³⁰ = 1') + stat('8 × 30 = ' + PET.rings.flat().length, 'roots in the rings') + stat(fmt(spread, 3), 'largest spread of a ring’s radii (a regular 30-gon: 0)')
    + stat(fmt(meas, 6) + ' = ' + fmt(Math.pow(ev, k), 6), 'G^k on this plane, measured and (2cos(2πm/5))^k')
    + stat((PT_M % 5 === 1 || PT_M % 5 === 4) ? 'twin rows: ' + fmt(twn / fon, 2) : 'fold rows: ' + fmt(fon / twn, 2), 'eigen_split: the rows that kill the eigenvector (relative size)');
}
function drawBraidLadder(){
  const K = 8, fold = [], twin = [], bs = []; for (let k = 0; k <= K; k++){ fold.push([k, Math.pow(PHI - 1, k), 'G^' + k + ' on the fold: ϕ^' + k + ' = ' + fmt(Math.pow(PHI - 1, k))]); twin.push([k, Math.pow(PHI, k), 'G^' + k + ' on the twin: (−φ)^' + k + ' = ' + fmt(Math.pow(-PHI, k))]); }
  const U = [2, 3]; for (let i = 2; i <= 4; i++) U.push(3 * U[i - 1] - U[i - 2]);
  for (let n = 0; n <= 4; n++) bs.push([2 * n, U[n], 'braid ' + n + ' = ' + U[n] + ' = ϕ^' + (2 * n) + ' + φ^' + (2 * n) + ' = ' + fmt(Math.pow(PHI - 1, 2 * n) + Math.pow(PHI, 2 * n), 12)]);
  plot($('br-ladder'), {w: 560, h: 520, x: {min: -0.5, max: K + 0.5, label: 'rungs k (G^k)'}, y: {min: 0.01, max: 100, log: true, label: '|scale|', fmt: lfmt},
    series: [{pts: bs, color: 'var(--muted)', r: 7, open: true}, {pts: fold, line: true, color: C(1), r: 4}, {pts: twin, line: true, color: C(2), r: 4}], hlines: [{y: 1, label: '', color: 'var(--muted)'}], vlines: [{x: +$('ptk').value, label: 'k on the left', color: 'var(--ink)'}]});
}
const braidSeq = n => { const u = [2, 3]; for (let i = 2; i <= n; i++) u.push(3 * u[i - 1] - u[i - 2]); return u.slice(0, n + 1); };
const dk1 = (t, k) => { let a = 2, b = t; if (k === 0) return 2; for (let i = 1; i < k; i++){ const c = t * b - a; a = b; b = c; } return b; };   // α^k + β^k with α + β = t, αβ = 1
function drawBraid(){
  const m = +$('bm').value, k = +$('bk').value, d = +$('bd').value; $('bmv').textContent = m; $('bkv').textContent = k; $('bdv').textContent = d;
  const U = braidSeq(20);
  const curve = []; for (let i = 0; i <= 400; i++){ const t = Math.pow(10, Math.log10(2) + i * (12 - Math.log10(2)) / 400); curve.push([t, Math.log1p(2 / t)]); }
  const rungs = U.slice(1, 16).map((v, n) => [v, Math.log1p(2 / v), 'rung ' + (n + 1) + ': t = ' + v + ', defect ' + fmt(Math.log1p(2 / v))]);
  const mk = m * Math.pow(2, k), tk = mk <= 20 ? U[mk] : Math.pow(PHI, 2 * mk), bound = 2 * Math.pow(PHI, -2 * mk);
  plot($('br-def'), {w: 560, h: 290, x: {min: 2, max: 1e12, log: true, label: 't = s − 2', fmt: lfmt}, y: {min: 1e-13, max: 1, log: true, label: 'time defect', fmt: lfmt, ticks: lticks(1e-13, 1)},
    series: [{pts: curve, line: true, color: C(1)}, {pts: rungs, color: 'var(--muted)', r: 2.6}], hlines: [{y: bound, label: '2ϕ^(2·2^k m) = ' + fmt(bound), color: C(3)}],
    marks: tk < 1e12 ? [{x: tk, y: Math.log1p(2 / tk), label: 'rung ' + mk, color: C(2)}] : []});
  const s = 2 * d / (d - 1), t = s - 2;
  bars($('br-tick'), {w: 560, h: 290, y: {max: Math.max(2.2, dk1(t, 6) * 1.15, t * 1.2), label: 'dk(t, 1, k)'}, cats: [1, 2, 3, 4, 5, 6].map(kk => ({label: 'k = ' + kk, bars: [{v: dk1(t, kk), color: dk1(t, kk) <= t + 1e-12 ? 'var(--sealed)' : 'var(--open)', text: fmt(dk1(t, kk), 4), tip: 'dk(' + fmt(t, 4) + ', 1, ' + kk + ') = ' + fmt(dk1(t, kk), 8) + ' against t(kN) = ' + fmt(t, 6)}]}))});
  $('st-br').innerHTML = stat(U.slice(0, 8).join(', '), 'braid 0…7, from the recurrence') + stat(String(U[2 * m]) + ' = ' + (U[m] * U[m] - 2), 'braid(2m) = braid(m)² − 2 (braid_double)')
    + stat(5 * m <= 20 ? String(U[5 * m]) + ' = ' + (Math.pow(U[m], 5) - 5 * Math.pow(U[m], 3) + 5 * U[m]) : '—', 'braid(5m) = b⁵ − 5b³ + 5b (braid_five)')
    + stat(fmt(Math.pow(PHI, 4) + Math.pow(PHI, -4), 12), 'φ⁴ + φ⁻⁴ (phi_four: 7)') + stat(fmt(dk1(2 / 3, 5) * 243, 8) + '/243', 'dk(2/3, 1, 5): 482/243 > 2/3 (d = 4)')
    + stat(fmt(dk1(1 / 2, 4) * 16, 8) + '/16', 'dk(1/2, 1, 4): 17/16 > 1/2 (d = 5)');
}

// ------------------------------------------------------------------------------------------ 10 · the neighbours
const S_NB = scene($('cv-nb'), {az: -0.5, el: 0.62, scale: 2.0, ratio: 0.8});
let NB_JOIN = false;
function nbItems(){
  const items = [], mut = cssRGB('--muted'), b = RGB(1), gr = RGB(3), o = RGB(2), ink = cssRGB('--ink');
  const P = (s, t, z) => [s - 0.5, t - 1, z - 0.5];        // s, t: the plane (s, t) of the two faces; z: the third spatial direction
  for (let s = 0; s <= 1; s++) for (let t = 0; t <= 2; t++){ items.push({t: 'l', p: [P(s, t, 0), P(s, t, 1)], c: mut, a: 0.35, w: 0.8}); }
  for (let t = 0; t <= 2; t++) items.push({t: 'l', p: [P(0, t, 1), P(1, t, 1)], c: mut, a: 0.35, w: 0.8});
  for (let s = 0; s <= 1; s++) for (let t = 0; t < 2; t++) items.push({t: 'l', p: [P(s, t, 1), P(s, t + 1, 1)], c: mut, a: 0.35, w: 0.8});
  items.push({t: 'f', p: [P(0, 0, 0), P(1, 0, 0), P(1, 1, 0)], c: b, a: 0.22, e: 0}); items.push({t: 'f', p: [P(0, 0, 0), P(1, 1, 0), P(0, 1, 0)], c: b, a: 0.22, e: 0});
  items.push({t: 'f', p: [P(0, 1, 0), P(1, 1, 0), P(1, 2, 0)], c: gr, a: 0.22, e: 0}); items.push({t: 'f', p: [P(0, 1, 0), P(1, 2, 0), P(0, 2, 0)], c: gr, a: 0.22, e: 0});
  // smallLoop (x, (s, t)): X(x, s) X(x + s, t) X(x + t, s)⁻¹ X(x, t)⁻¹, drawn in the order of the loop
  const seg = (p, q, c, w, lab) => { items.push({t: 'l', p: [p, q], c, w, head: true}); if (lab) items.push({t: 'x', p: p.map((x, i) => (x + q[i]) / 2 + (i === 2 ? 0.12 : 0)), s: lab, c, size: 12}); };
  const off = 0.035;
  seg(P(0, 0, 0), P(1, 0, 0), b, 3, 'ℓ'); seg(P(1, 0, 0), P(1, 1, 0).map((x, i) => i === 1 ? x - off : x), b, 3, 'ℓ'); seg(P(1, 1 - off, 0), P(0, 1 - off, 0), o, 4, ''); seg(P(0, 1, 0), P(0, 0, 0), b, 3, 'ℓ');
  seg(P(0, 1 + off, 0), P(1, 1 + off, 0), o, 4, 'adjoint'); seg(P(1, 1, 0), P(1, 2, 0), gr, 3, 'ℓ'); seg(P(1, 2, 0), P(0, 2, 0), gr, 3, 'ℓ'); seg(P(0, 2, 0), P(0, 1, 0).map((x, i) => i === 1 ? x + off : x), gr, 3, 'ℓ');
  items.push({t: 'x', p: P(0.5, 0.5, 0.05), s: 'f = (x, (s, t))', c: b, size: 11}); items.push({t: 'x', p: P(0.5, 1.5, 0.05), s: 'f′ = (x + t, (s, t))', c: gr, size: 11});
  items.push({t: 'x', p: P(-0.15, -0.1, 0), s: 'x', c: ink});
  if (NB_JOIN){ const c5 = RGB(5), z = 0.06; [[P(0, 0, z), P(1, 0, z)], [P(1, 0, z), P(1, 2, z)], [P(1, 2, z), P(0, 2, z)], [P(0, 2, z), P(0, 0, z)]].forEach(([p, q]) => items.push({t: 'l', p: [p, q], c: c5, w: 2.4, dash: [6, 4], head: true})); items.push({t: 'x', p: P(1.25, 1, 0.1), s: 'tallLoop', c: c5}); }
  return items;
}
function drawNeighbour(){
  const l = +$('nl').value, a = +$('na').value, d = +$('nd').value; $('nlv').textContent = fmt(l, 3); $('nav').textContent = fmt(a, 3); $('ndv').textContent = d;
  S_NB.render(nbItems());
  const keep = Math.pow(l, 6) * a, join = Math.pow(l, 6) * (1 - a) / d;
  const kap = []; for (let i = 1; i <= 300; i++){ const x = i / 301; kap.push([x, Math.log(1 / x) / LPHI]); }
  const mk = [{x: l, y: Math.log(1 / l) / LPHI, label: 'κ = ' + fmt(Math.log(1 / l) / LPHI, 3), color: C(1)}];
  if (a > 0 && a < 1) mk.push({x: a, y: Math.log(1 / a) / LPHI, label: 'κ_adj = ' + fmt(Math.log(1 / a) / LPHI, 3), color: C(2)});
  plot($('nb-kappa'), {w: 560, h: 380, x: {min: 0, max: 1, label: 'letter'}, y: {min: 0, max: 8, label: 'levels per step κ'}, vlines: [{x: 1 / PHI, label: '1/φ', color: 'var(--muted)'}], hlines: [{y: 1, label: '', color: 'var(--muted)'}], series: [{pts: kap, line: true, color: C(1)}], marks: mk});
  $('st-nb').innerHTML = stat(fmt(keep), 'pair kept: ℓ⁶ · adjLetter') + stat(fmt(join), 'to the rectangle: ℓ⁶ (1 − adjLetter)/d') + stat(String(d * d - 1), 'dimension of the conjugation letter, d² − 1')
    + stat(fmt(Math.pow(l, 4)), 'ℓ⁴: one plaquette per kinetic step') + stat(fmt(Math.pow(PHI, -4 * Math.log(1 / l) / LPHI)), 'φ^(−4κ): the same number');
}
S_NB.redraw = drawNeighbour;
function drawCounts(){
  const l = +$('nl').value, s = +$('ns').value, lb = +$('nbeta').value, beta = Math.pow(10, lb); $('nsv').textContent = fmt(s, 4); $('nbv').textContent = fmt(lb, 3) + ' (β = ' + fmt(beta, 3) + ')';
  bars($('nb-count'), {w: 560, h: 260, y: {min: 1e-6, max: 2, log: true, label: 'factor'}, cats: [1, 2, 3, 4, 5, 6, 7, 8, 10, 12].map(k => ({label: 'k = ' + k, bars: [{v: Math.pow(l, k), color: C(1), text: '', tip: 'ℓ^' + k + ' = ' + fmt(Math.pow(l, k))}, {v: Math.pow(l, Math.max(0, k - 4)), color: C(2), text: '', tip: 'ℓ^' + Math.max(0, k - 4) + ' = ' + fmt(Math.pow(l, Math.max(0, k - 4)))}]}))});
  const rate = []; for (let i = 0; i <= 300; i++){ const x = i * 0.02 / 300; rate.push([x, 63 * (Math.exp(2 * x) - 1)]); }
  const thr = Math.log(64 / 63) / 2;
  plot($('nb-rate'), {w: 560, h: 260, x: {min: 0, max: 0.02, label: '|s|'}, y: {min: 0, max: 3, label: '63(e^(2|s|) − 1)'}, hlines: [{y: 1, label: '1', color: C(2)}], vlines: [{x: thr, label: 'log(64/63)/2', color: 'var(--sealed)'}],
    series: [{pts: rate, line: true, color: C(1)}], marks: [{x: s, y: 63 * (Math.exp(2 * s) - 1), label: fmt(63 * (Math.exp(2 * s) - 1), 3), color: 'var(--ink)'}]});
  const pairs = 3, lf = -(2 + 3 * pairs) * beta / Math.LN10;
  $('st-nb2').innerHTML = stat(fmt(thr, 5), 'log(64/63)/2, the summed expansion’s edge') + stat(fmt(63 * (Math.exp(2 * s) - 1), 4), 'rate at |s|') + stat('10^' + fmt(lf, 4), 'linkFloor = e^(−11β) at β')
    + stat('10^' + fmt(-(11 * 650000) / Math.LN10, 4), 'e^(−11β) at β = 6.5·10⁵');
}

drawMap(); slider('ey', () => { ERGO_FROM_CELL = false; $('cellpair').classList.remove('on'); drawErgo(); }); ['lt', 'li'].forEach(id => $(id).addEventListener('input', drawCell)); drawCell();
$('cellpair').addEventListener('click', () => { ERGO_FROM_CELL = !ERGO_FROM_CELL; $('cellpair').classList.toggle('on', ERGO_FROM_CELL); drawErgo(); });
['h0', 'th'].forEach(id => $(id).addEventListener('input', drawDouble)); drawDouble();
['ry', 'rj'].forEach(id => $(id).addEventListener('input', drawTime)); drawTime();
['fh', 'fs', 'fc', 'ft'].forEach(id => $(id).addEventListener('input', drawFlow)); drawFlow();
slider('zf', drawCentre);
icoInputs(); ['kk', 'gc'].forEach(id => $(id).addEventListener('input', drawSqueeze)); drawSqueeze();
['ds', 'db'].forEach(id => $(id).addEventListener('input', drawDepth)); drawDepth();
$('cnpre').innerHTML = [[3, '(2,3,3)'], [5, '(2,3,5)'], [6, 'hexagon'], [7, 'Hurwitz (2,3,7)'], [Infinity, 'modular (2,3,∞)']].map(([n, l]) => `<button class="btn" data-n="${n}">${esc(l)}</button>`).join(' ');
$('cnpre').querySelectorAll('button').forEach(b => b.addEventListener('click', () => setN(b.dataset.n === 'Infinity' ? Infinity : +b.dataset.n)));
$('cn').addEventListener('input', () => setN(+$('cn').value)); setN(5);
$('cube-btn').innerHTML = MOVES.map((m, i) => `<button class="btn" data-i="${i}">${esc(m[0])}</button>`).join(' ');
$('cube-btn').querySelectorAll('button').forEach(b => b.addEventListener('click', () => { const m = MOVES[+b.dataset.i]; CUBE_G = sgMul(m[1], CUBE_G); CUBE_W.unshift(m[0]); drawCube(); }));
$('cube-reset').addEventListener('click', () => { CUBE_G = sgId; CUBE_W = []; drawCube(); }); drawCube();
$('jpre').innerHTML = [['octahedron, t = 0', 0], ['icosahedron, t = 1/φ', 1 / PHI], ['cuboctahedron, t = 1', 1]].map(p => `<button class="btn" data-t="${p[1]}">${esc(p[0])}</button>`).join(' ');
$('jpre').querySelectorAll('button').forEach(b => b.addEventListener('click', () => { $('jt').value = b.dataset.t; drawJitter(); }));
$('jq').addEventListener('click', () => { JQ = !JQ; $('jq').classList.toggle('on', JQ); drawJitter(); });
$('jt').addEventListener('input', drawJitter); drawJitter();
$('ptk').addEventListener('input', () => { drawPetrie(); drawBraidLadder(); }); drawPetrie(); drawBraidLadder();
['bm', 'bk', 'bd'].forEach(id => $(id).addEventListener('input', drawBraid)); drawBraid();
$('nbjoin').addEventListener('click', () => { NB_JOIN = !NB_JOIN; $('nbjoin').classList.toggle('on', NB_JOIN); drawNeighbour(); });
['nl', 'na', 'nd'].forEach(id => $(id).addEventListener('input', () => { drawNeighbour(); drawCounts(); })); drawNeighbour();
['ns', 'nbeta'].forEach(id => $(id).addEventListener('input', drawCounts)); drawCounts();
addEventListener('resize', () => { drawHole(); drawTriangle(); drawCube(); drawJitter(); drawNeighbour(); });
'''

if __name__ == '__main__':
    main()
