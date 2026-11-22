#!/usr/bin/env python3
"""scripts/sectorsview.py — write dag/viewer/sectors.html: line A's start at a group with two components, and the
ℤ/2 sectors that carry the terminal there, as the Lean of 2026-11-18 to 2026-11-20 states it, with its shapes.

Tom, 2026-11-21: "can you update the ymviewer with the new stuff please the math"; on the pages, "I want more of the
geometry and the shapes".

The chain of the record: line A's start and its equivalent forms (`DirectionalStart`, `FamilyDoubling`, `StartExact`,
`TorusStartConst`, `PenaltyOne`, `ConnectedStart`); the start refuted at `SO(3) × ℤ/2` (`TwoComponent`, on the ℤ/2
lattice of `Z2Torus`, `Z2Count`, `Z2Gauge`, `Z2Poisson`, `Z2Vacua`, `Z2Peierls`, `Z2Animals`, `FlatCode`, and the
bit of `SheetBit`); the twist kept (`TwistKept`, `TwistProduct`, `DualStart`, `Z2FluxFano`); the torus with four
periods and its twists (`TorusTwist`, `SectorFourier`, `SectorTorus`, `SectorCycles`, `CycleCount`); the ℤ/2 gas and
its tails (`ClosedGas`, `ClosedGasReady`, `SignedGas`, `SignedGasReady`, `SmallExact`, `SignedTail`, `ClusterReach`,
`TorusCover`, `TorusPoly`, `TorusClusters`); the time cover (`TimeCover`, `TimeCoverPoly`, `TimeCoverClusters`); the
sectors on their kernel (`SectorBridge`, `SectorKernel`, `SectorSum`, `SectorBrick`, `SlabTwist`, `SectorRatio`,
`SectorChess`, `QuarterTwist`, `SectorStart`, `SectorProduct`); the count and the door (`CycleDefect`, `CycleDoor`,
`SO3Defect`). The flux sectors and the area-law start are on area.html, linked, not redrawn.

The shapes are computed in the browser from the definitions, on three of the four axes where a solid is drawn (the
definitions read the same there): the eight vacua from `theta` and `hol` (FlatCode); a closed field `d1 s` and the
co-torus, with `d1`, `d2` (Z2Torus, SectorCycles); the sheet `xsheetZ` and the coordinate torus `xtorus` on the torus
`(n, n, M)` (CycleCount); a lattice animal and the closed walk of `exists_cover` (Z2Animals); the covering of the
side-`n` torus by the side-`2n` torus and the time cover of fibre two (TorusCover, TimeCover); the six planes of the
4-torus as the edges of `K₄`, `faceVec`, `compQ`, `fluxVec`, `κ` (Z2FluxFano). Solid shapes are drawn on a canvas
turned by dragging, in the manner of scripts/modelview.py.

Every picture is a drawing of a definition or of the formula of a named statement, or is a model chosen with sliders
and called that: a picture, not a receipt and not a status. Every status is read from Lean's output through
scripts/viewlib.py; the map draws its arrows from the theorems of the reading (`hyp_stmts`, `concl_head`, and the
theorems whose conclusion is a negation), none typed in. The PLAN.md rows and the "what is not here" passages are
shown as written. No library: HTML, CSS and JS inline. Run from the ym_gap folder with /usr/bin/python3."""
import re

import viewlib as V

MODS = ('DirectionalStart FamilyDoubling StartExact TorusStartConst PenaltyOne ConnectedStart TwoComponent Z2Torus '
        'Z2Count Z2Gauge Z2Vacua Z2Peierls Z2Animals Z2Poisson Z2FluxFano FlatCode TwistKept TwistProduct DualStart '
        'TorusTwist TorusCover TorusPoly TorusClusters ClusterReach ClosedGas ClosedGasReady SignedGas SignedGasReady '
        'SmallExact SignedTail TimeCover TimeCoverPoly TimeCoverClusters SectorBridge SectorBrick SectorKernel '
        'SectorSum SlabTwist SectorRatio QuarterTwist SectorChess SectorStart SectorProduct SectorFourier SectorTorus '
        'SectorCycles CycleCount CycleDefect CycleDoor SO3Defect SheetBit').split()

# the nodes of the map, with a place on the drawing (layout only; every status and every arrow is Lean's)
MAP = [
    ('YangMills.FamilyOwnStart', 0, 46, 'line A’s start'),
    ('YangMills.SplitDoor.FamilySplitStart', 0, 128, 'the start split by the centre'),
    ('YangMills.DirectionalStart.FamilyDirectionalStart', 0, 210, 'one direction at a time'),
    ('YangMills.MixingExponent.MixingByGroup', 0, 292, 'mixing, every group'),
    ('YangMills.FamilyOwnTorusStart', 1, 46, 'on the family’s own torus'),
    ('YangMills.FamilySplitStartEvery', 1, 128, 'split, every centre datum'),
    ('YangMills.CentrelessDoors.FamilyTorusStartConst', 1, 210, 'one constant per family'),
    ('YangMills.PenaltyOne.FamilyTorusStartConstOne', 1, 292, 'only the penalty-one families'),
    ('YangMills.ConnectedStart.FamilyStartConnected', 2, 292, 'connected groups only'),
    ('YangMills.QuarterTwist.FamilySectorDefectGap', 2, 128, 'the sectors’ time defects'),
    ('YangMills.JointExistenceWithGap', 4, 170, 'the terminal'),
    ('YangMills.ConnectedStart.JointExistenceWithGapConnected', 4, 300, 'the terminal, connected groups'),
    ('YangMills.ConnectedStart.StartAt', 0, 420, 'line A’s start at one group'),
    ('YangMills.SectorBridge.SectorGapAt', 1, 384, 'the gap by sectors'),
    ('YangMills.SectorSum.SumGapAt', 1, 456, 'the gap as a sum over sectors'),
    ('YangMills.QuarterTwist.SectorDefectGap', 1, 540, 'the sectors’ time defects, a family'),
    ('YangMills.SectorBrick.BrickSectorGap', 2, 540, 'the gap by sectors on their kernel'),
    ('YangMills.SectorSum.SumGapFamily', 3, 540, 'a sum over sectors, a family'),
    ('YangMills.ProofPath.SectorDefectsAt', 2, 430, 'P4 of the proof path'),
    ('YangMills.ConnectedStart.JointExistenceWithGapAt', 4, 470, 'the terminal at one group'),
    ('YangMills.SO3Defect.SOTimeMixing', 0, 640, 'SO(3) ⊕ 1₄ mixes in time'),
    ('YangMills.BraidTime.SOBraidRungAt', 0, 722, 'SO(3) ⊕ 1₄ on a braid rung'),
    ('YangMills.SO3Defect.SOTimeDefectAt', 1, 680, 'SO(3) ⊕ 1₄’s time defect'),
    ('YangMills.CycleDoor.jointExistenceWithGapAt₂_of_SO', 3, 680, 'the door at SO(3) × ℤ/2'),
]

CANVAS = ('<canvas id="{id}" style="display:block;width:100%;touch-action:none;cursor:grab;border-radius:8px" '
          'role="img" aria-label="{label}"></canvas>')


def plan_row_at(key):
    """(header, row) of the table row of PLAN.md whose first cell is `key`, anywhere in the file."""
    with open(V.P('PLAN.md'), encoding='utf-8') as f:
        lines = f.read().split('\n')
    for i, line in enumerate(lines):
        t = line.strip()
        if t.startswith('|') and V.cells(t)[:1] == [key]:
            j = i
            while j > 0 and lines[j - 1].strip().startswith('|'):
                j -= 1
            return V.cells(lines[j].strip()), V.cells(t)
    return None, None


def row_html(head, row, fold=None):
    if not row:
        return '<p class="note">The row was not found in PLAN.md.</p>'
    t = ('<div class="tbl"><table><tbody>'
         + ''.join(f'<tr><th style="width:150px">{V.inline(h) or "&nbsp;"}</th><td>{V.inline(c)}</td></tr>'
                   for h, c in zip(head, row))
         + '</tbody></table></div>')
    return f'<details class="wr"><summary>{fold}</summary>{t}</details>' if fold else t


def not_here(module, starts=('What is not here', 'Not here', 'What it is not', 'What this settles', 'What it does not',
                             'Not yet', 'What is left', 'What is open', 'How it would connect')):
    for d in V.module_doc(module):
        if any(d['plain'].startswith(s) for s in starts):
            return f'<details class="wr"><summary><code>YMGap/{module}.lean</code>: {d["h"]}</summary>{d["html"]}</details>'
    return ''


def doc_part(module, starts):
    for d in V.module_doc(module):
        if d['plain'].startswith(starts):
            return f'<details class="wr"><summary><code>YMGap/{module}.lean</code>: {d["h"]}</summary>{d["html"]}</details>'
    return f'<p class="note">No section "{V.inline(starts)}" in the docstring of YMGap/{module}.lean.</p>'


def stmt_list(items):
    return ('<div class="card lean">' + ''.join(
        f'<div class="ctx">{V.stmt(n)}' + (f'<div class="say">{V.inline(s)}</div>' if s else '') + '</div>'
        for n, s in items) + '</div>')


def title_of(doc):
    m = re.match(r'\s*\*\*(.+?)\*\*', doc or '')
    return m.group(1) if m else ''


def sectors_map():
    """Nodes with their Lean status. An arrow a → b for each theorem with a hypothesis headed by the statement a and a
    conclusion headed by the statement b (hover: the theorems); for a theorem node, its hypotheses and its conclusion.
    A node is marked refuted by the theorems of the reading whose conclusion is its negation."""
    L = V.lean()
    names = [m[0] for m in MAP]
    nodes, edges = [], []
    for n, col, y, role in MAP:
        full = V.resolve(n)
        if full is None:
            nodes.append(dict(n=n, s=V.short(n), col=col, y=y, role=role, st='not in the Lean reading', kind='none',
                              tipd='', ref=[], door=False))
            continue
        kind, lab, cls = V.status_of(full)
        tipd = title_of(L['S'][full]['doc']) if kind == 'statement' else ''
        ref = sorted(V.short(t['name']) for t in L['T'].values()
                     if t['concl'].lstrip().startswith('¬') and full in t['concl_stmts'] and not t['reaches_sorry'])
        door = kind == 'theorem' and L['T'][full]['concl_head'] == V.TERMINAL
        nodes.append(dict(n=full, s=V.short(full), col=col, y=y, role=role, st=lab, kind=kind, tipd=tipd, ref=ref,
                          door=door))
    stmts = [n for n in names if n in L['S']]
    pairs = {}
    for t in L['T'].values():
        b = t['concl_head']
        if b in stmts:
            for a in t['hyp_stmts']:
                if a in stmts and a != b:
                    pairs.setdefault((a, b), []).append(t)
    for (a, b), ts in sorted(pairs.items()):
        edges.append(dict(a=a, b=b, kind='thm', door=b == V.TERMINAL,
                          st='from the sorry' if any(t['reaches_sorry'] for t in ts) else 'proved',
                          by=[V.short(t['name']) for t in ts][:4]))
    for d in names:
        if d in L['T']:
            t = L['T'][d]
            if t['concl_head'] in names:
                edges.append(dict(a=d, b=t['concl_head'], kind='concl', door=t['concl_head'] == V.TERMINAL, st='', by=[]))
            for a in t['hyp_stmts']:
                if a in names:
                    edges.append(dict(a=a, b=d, kind='hyp', door=False, st='', by=[]))
    return nodes, edges


def main():
    L = V.lean()
    nodes, edges = sectors_map()
    thms = [n for m in MODS for n in L['by_module'].get('YMGap.' + m, [])]
    n_proved = sum(1 for n in thms if V.status_of(n)[1] == 'proved')
    absent = [m for m in MODS if not L['by_module'].get('YMGap.' + m)]
    r2h, r2 = plan_row_at('R2')
    azh, az = plan_row_at('A4ᶻ')
    aeh, ae = plan_row_at('A4ᵉᶠ')

    body = []
    # ------------------------------------------------------------------------------------------------ 0 · the chain
    body.append(f'''<section id="top">
<h2>Line A’s start at a group with two components, and the <code>ℤ/2</code> sectors</h2>
<p class="lede">Line A's open input is <b>the start</b>: on the family's own torus, the doubling defect
<code>log Z(n) − log Z(2n)/16</code> falls exponentially in the physical side. It was asked of every simple gauge group. Their
<code>GaugeGroup</code> asks simplicity of the Lie algebra only, so it admits <code>SO(3) × ℤ/2</code>, a group with two components. There
the <code>ℤ/2</code> part is deconfined: each slice of the torus has eight degenerate vacua, the defect keeps a constant, and <b>the start
is false</b>. The record then goes four ways at once: ask the start of connected groups only; keep the twist, which takes the constant out;
split the transfer form of their kernel by electric-flux sectors, each sector about its own top; and, for <code>SO(3) × ℤ/2</code>,
prove the <code>ℤ/2</code> sectors' time defects outright (a cluster expansion of the <code>ℤ/2</code> field, its tails, a covering in time,
a count of cycles). What is left at that group is the time defect of the connected group <code>SO(3) ⊕ 1₄</code> alone, which is open.
Nothing here proves the gap.</p>
<div class="stats"><div class="stat"><b>{len(MODS)}</b><span>modules on this page</span></div>
<div class="stat"><b>{len(thms)}</b><span>their theorems in the reading</span></div>
<div class="stat"><b>{n_proved}</b><span>of them proved, no <code>sorry</code> below</span></div>
<div class="stat"><b>{len(absent)}</b><span>modules with no theorem in the reading</span></div></div>
<div class="chart"><h4>The doors among these statements, read from the theorems of the Lean reading</h4>
<div class="cap">A box is a statement with its status (hover for its docstring's title); the one theorem drawn as a box is the door at
<code>SO(3) × ℤ/2</code>, whose hypothesis is written out in Lean rather than named. A solid arrow is one or more theorems with a hypothesis
headed by the source and a conclusion headed by the target (hover for their names); blue arrows conclude the terminal. A red line under a
box names the theorems whose conclusion is its negation (for a predicate, at the arguments the theorem names: <code>StartAt</code> is false at
<code>SO(3) × ℤ/2</code>); a statement equivalent to a refuted one is not marked unless its own negation is a theorem. The bold words are this page's labels; the names are Lean's.</div>
<div id="map-svg"></div>
<div class="legend"><span style="color:var(--equiv)"><i></i>hypothesis (nothing proves it)</span><span style="color:var(--muted)"><i></i>predicate</span>
<span style="color:var(--live)"><i></i>from the sorry</span><span style="color:var(--sealed)"><i></i>proved</span><span style="color:var(--open)"><i></i>refuted (its negation is a theorem)</span>
<span style="color:var(--door)"><i class="ln"></i>concludes the terminal</span></div></div>
<p class="note">The flux sectors themselves, the vortex deficit and the area-law form of the start are on <a href="area.html">the area page</a>;
the proof path's P4 and its centre cut on <a href="path.html">the proof path</a>. <code>SO3Defect.SOTimeDefectAt</code> is, in the docstring of
<code>SO3Defect</code>, the input the door at <code>SO(3) × ℤ/2</code> asks; in Lean that door states it written out, so no arrow joins them here.</p>
</section>''')

    # ----------------------------------------------------------------------------------------------- 1 · the start
    body.append(f'''<section id="start">
<h2>1 · The start, and its forms</h2>
<p class="lede">Four forms of line A's start written on 2026-11-18 are one statement ({V.stmt('ownStart_iff_ownTorusStart')},
{V.stmt('ownStart_iff_splitStartEvery')}): the start may be taken on the family's own torus, and split along the centre with nothing lost. One
constant per family is enough ({V.stmt('ownStart_iff_torusStartConst')}), and only the families their construction returns at penalty one are
used ({V.stmt('PenaltyOne.jointExistenceWithGap_of_torusStartConstOne')}). The box defect is bounded by one direction at a time: along the chain
from the torus to its double, one period doubled at each step, <code>Δ = 8D₀ + 4D₁ + 2D₂ + D₃</code> ({V.stmt('DirectionalStart.delta_chain')}), so the
start is at most <code>(15/16)ε</code> when each one-direction defect is at most <code>ε</code> ({V.stmt('DirectionalStart.start_le_directional')}).
Their family relates its own volumes only at the reference level ({V.stmt('FamilyDoubling.nativeDefect_eq_level0')}), and the recast of the start
onto that level needs the bare coupling shared between volumes, which nothing of theirs says ({V.stmt('PenaltyOne.doublingDefect_eq_levelZero')}).</p>
<div class="chart"><h4>The directional chain: the torus to its double, one direction at a time</h4><div class="cap">Each torus is drawn with three of
its periods as a box and the fourth (time, axis 3) as a bar; the arrow doubles one period. The number on an arrow is the weight of that step's
one-direction defect in <code>delta_chain</code>; the four add to <code>15</code>, hence <code>15/16</code>. The docstring of
<code>DirectionalStart</code>: "The tori of the chain are not tori of the family (PLAN fact F6: the bare coupling is shot per volume;
<code>partition_eq</code> is exact only on the family's own cube)."</div>
<div class="controls"><div class="ctl"><label>one-direction defect bound ε (log₁₀) <b id="deps-v"></b></label><input type="range" id="deps" min="-12" max="0" step="0.1" value="-4"></div></div>
<div id="chain-svg"></div><div class="stats" id="st-chain"></div></div>
{V.lean_card(['ownStart_iff_ownTorusStart', 'ownStart_iff_torusStartConst', 'CentrelessDoors.torusStartAt_iff_const', 'PenaltyOne.jointExistenceWithGap_of_torusStartConstOne', 'DirectionalStart.delta_chain', 'DirectionalStart.start_le_directional', 'FamilyDoubling.book_period_double', 'ConnectedStart.jointExistenceWithGapAt_of_startAt', 'ConnectedStart.not_connected₂'], 'The start in Lean')}
</section>''')

    # ------------------------------------------------------------------------------------------- 2 · the refutation
    body.append(f'''<section id="refute">
<h2>2 · The start is false at <code>SO(3) × ℤ/2</code></h2>
<p class="lede"><code>SO(3) × ℤ/2</code> sits in <code>U(7)</code> as <code>diag(R, ±1₄)</code>; it is simple ({V.stmt('TwoComponent.isSimple₂')}) and its
partition function is <code>Z_SO(3)⊕1₄(β) · Z_ℤ/2(4β/7)</code> ({V.stmt('TwoComponent.partition_eq₂')}). The <code>ℤ/2</code> field on their torus is a code:
a link is a bit, a plaquette a parity check, the partition function the weight enumerator of the syndrome ({V.stmt('Z2Gauge.partition_eq')}). Its
flat fields number exactly <code>2^(n⁴+3)</code> ({V.stmt('Z2Torus.card_flat')}): a gauge field plus a holonomy class, sixteen classes on the 4-torus
({V.stmt('Z2Torus.exact_of_hol')}), eight on a slice: <b>the eight vacua</b>. By Poisson summation ({V.stmt('Z2Poisson.poisson')}), the duality of cubes
and links ({V.stmt('Z2Torus.d2T_eq_d1')}), the count <code>|Z¹| ≤ 2^(V+3)</code> of closed link fields ({V.stmt('Z2Torus.card_kerM_d1_le')}), and a Peierls bound for the vortex sheets (a closed piece with odd flux has at least <code>n²</code> faces, {V.stmt('Z2Torus.piece_card_ge')};
the lattice animals, {V.stmt('Animals.card_conn_le')}), the doubling defect keeps <code>(45/16) log 2 + log Peven</code> ({V.stmt('Z2Torus.vacuum_bound')}),
at least <code>(29/16) log 2</code> at their couplings ({V.stmt('Z2Gauge.z2_defect_ge')}, {V.stmt('TwoComponent.doublingDefect₂_ge')}). So
{V.stmt('TwoComponent.not_ownStart')}.</p>
<div class="grid2">
<div class="chart"><h4>The eight vacua of a slice (turn it by dragging)</h4><div class="cap">The spatial torus of side <code>n</code> (three of the four
axes). A holonomy class <code>h</code> is drawn as the flat field <code>Σ h_ν theta_ν</code>: <code>theta_ν</code> is the link field <code>1</code> on the
links along <code>ν</code> leaving the plane <code>x_ν = 0</code> (a wall of <code>n²</code> links). The page computes <code>hol_μ</code>, the sum round the
circle along <code>μ</code> through <code>0</code>, and the plaquette field <code>d1 s</code> (zero: flat). "A gauge transformation" adds
<code>d0 t</code> for a random <code>t</code>: the links change, the holonomies do not.</div>
<div class="controls"><span>class h:</span><span id="vac-btn"></span><button class="btn" id="vac-gauge">a gauge transformation</button></div>
{CANVAS.format(id='cv-vac', label='The eight vacua as flat link fields')}<div class="stats" id="st-vac"></div></div>
<div class="chart"><h4>A lattice animal and its closed walk</h4><div class="cap">A connected set of <code>k</code> cells of the square grid, from a seed,
and a closed walk from its first cell that visits every cell in exactly <code>2(k − 1)</code> steps (<code>exists_cover</code>: grow the walk by detours
<code>a → b → a</code>). So the connected sets through a cell of size <code>k</code> number at most <code>|ι|^(2(k−1))</code>, <code>|ι| = 4</code> candidates
here (<code>card_conn_le</code>); for the faces of the 4-torus, <code>|ι| = 486</code> (<code>Z2Peierls</code>). Below: the true counts, enumerated in the
browser, against the bound.</div>
<div class="controls"><div class="ctl"><label>cells k <b id="ank-v"></b></label><input type="range" id="ank" min="2" max="14" step="1" value="8"></div><button class="btn" id="an-new">another animal</button></div>
<div id="an-svg"></div><div id="an-count"></div><div class="stats" id="st-an"></div></div>
</div>
<p class="lede">The bit itself ({V.stmt('SheetBit.act_z₂')}): the generator <code>diag(1₃, −1₄)</code> of the second component, read on the seven
imaginary octonions, is the Cayley–Dickson sign of <code>𝕆 = ℍ ⊕ ℍℓ</code>, and on <code>E₈</code> the sign change by the Hamming codeword <code>15</code>.
That it is the sheet bit <code>E₈/D₈</code> is false as stated: no sign change of axes moves a root between the sheets ({V.stmt('SheetBit.sheetBit_flip')}).</p>
{V.lean_card(['TwoComponent.partition_eq₂', 'TwoComponent.doublingDefect₂_ge', 'TwoComponent.not_ownStart', 'TwoComponent.not_torusStartConstOne', 'Z2Gauge.z2_defect_ge', 'Z2Torus.vacuum_bound', 'Z2Torus.Peven_ge', 'Z2Torus.piece_card_ge', 'Animals.exists_cover', 'Animals.card_conn_le', 'Z2Torus.card_flat', 'Z2Torus.hol_theta', 'Z2Torus.exact_of_hol', 'ConnectedStart.startAt₂_false'], 'The refutation in Lean')}
{doc_part('TwoComponent', 'What it means')}
</section>''')

    # -------------------------------------------------------------------------------------------- 3 · twist kept
    body.append(f'''<section id="twist">
<h2>3 · With the twist kept, the constant goes</h2>
<p class="lede">The constant of <code>TwoComponent</code> is the sum over the electric-flux sectors, not a property of one sector. The sector with no
flux is the average of the torus partition functions twisted in the three planes through the time axis, <code>ZK = (1/8) Σ_k Zt(k)</code>; a twist
costs at least the Peierls factor ({V.stmt('TwistKept.Zt_le_Zs')}), so <code>Zs/8 ≤ ZK ≤ (Zs/8)(1 + 7 Gs/Peven)</code> ({V.stmt('TwistKept.ZK_ge')},
{V.stmt('TwistKept.ZK_le')}), and the twist-kept defect is the dual (strong-coupling) defect up to terms that fall like <code>n⁴ (C y)^(n²)</code>
({V.stmt('TwistKept.twistKept_defect_le_decay')}). At <code>SO(3) × ℤ/2</code> the twisted torus factors ({V.stmt('TwistProduct.twistZ_eq₂')}), and the
twist-kept defect is <code>SO(3) ⊕ 1₄</code>'s plus the <code>ℤ/2</code> one ({V.stmt('TwistProduct.twistKeptDefect₂_eq')}). The dual <code>ℤ/2</code> start is
proved by their cluster expansion, the clusters near a face going down the 16-fold covering ({V.stmt('TorusCover.closedSum_defect_le')},
{V.stmt('TorusCover.dDual_eq')}); so at <code>SO(3) × ℤ/2</code> the twist-kept defect is <code>SO(3) ⊕ 1₄</code>'s up to these terms
({V.stmt('TorusCover.twistKeptDefect₂_le_dual')}).</p>
<div class="grid2">
<div class="chart"><h4>The 64 flux classes as the twists of the six planes</h4><div class="cap">The four axes of the torus as the vertices of
<code>K₄</code>; a plane is an edge; a class <code>h ∈ (ℤ/2)⁶</code> twists the planes it marks (click an edge). Its Fano label is
<code>fluxVec h = Σ h_q faceVec q</code>, <code>faceVec</code> of the plane <code>{{a, b}}</code> the vector <code>e_a + e_b</code> of <code>F₂⁴</code>; the seven nonzero
even vectors are the Fano plane (right), whose lines are the triples that add to zero. <code>compQ</code> pairs each plane with its complement (the
three matchings of <code>K₄</code>); <code>κ(h) = Σ_(q ∋ 0) h_q h_(compQ q)</code> (<code>kappa_eq</code>). Axis <code>0</code> is the time axis of <code>TwistKept</code>
and <code>Z2FluxFano</code>.</div>
<div class="controls"><button class="btn" id="fx-time">the eight time twists in turn</button><button class="btn" id="fx-clear">no twist</button></div>
<div id="fano-svg"></div><div class="stats" id="st-fano"></div></div>
<div class="chart"><h4>The plain torus against the twist kept (formulas of the statements)</h4><div class="cap">For the <code>ℤ/2</code> factor of
<code>SO(3) × ℤ/2</code> at <code>y = e^(−8β/7)</code>: the floor <code>(29/16) log 2</code> of the plain torus (orange, constant in the side), and, for the
twist kept, the Peierls terms of <code>twistKept_defect_le_decay</code> (blue) and the bound <code>12 n⁴ epsFar</code> of <code>closedSum_defect_le</code> on the
dual defect (green), log scale. The twist-kept bound is their sum; it falls with the side.</div>
<div class="controls"><div class="ctl"><label>coupling β <b id="tkb-v"></b></label><input type="range" id="tkb" min="30" max="300" step="1" value="120"></div>
<div class="ctl"><label>a (the cover-number weight of the expansion) <b id="tka-v"></b></label><input type="range" id="tka" min="0" max="2" step="0.01" value="0.2"></div></div>
<div id="tk-plot"></div><div class="stats" id="st-tk"></div></div>
</div>
{V.lean_card(['TwistKept.Zt_le_Zs', 'TwistKept.ZK_ge', 'TwistKept.ZK_le', 'TwistKept.twistKept_defect_le_decay', 'TwistProduct.twistZ_eq₂', 'TwistProduct.twistKeptDefect₂_eq', 'TorusCover.closedSum_defect_le', 'TorusCover.dDual_eq', 'TorusCover.twistKeptDefect₂_le_dual', 'Z2FluxFano.kappa_eq', 'Z2FluxFano.time_fano_points', 'Z2FluxFano.intersection', 'Z2FluxFano.sum_sgn_time'], 'The twist kept in Lean')}
</section>''')

    # ------------------------------------------------------------------------------------------- 4 · the torus
    body.append(f'''<section id="torus">
<h2>4 · The torus with four periods, its sheets, and the sectors as cycle sums</h2>
<p class="lede">The 't Hooft twist on the torus with four periods: on every cross-section the centre twist on a sheet is a symmetry of the kernel
({V.stmt('TorusTwist.gheat_sheet')}); the twisted partition function is the twisted trace of the kernel ({V.stmt('TorusTwist.xtwistZ_eq_twTrace')}); the
vortex deficit is the same cut along either axis of its plane ({V.stmt('TorusTwist.xvortexDeficit_swap')}). A joint sector of their kernel is a character
sum of twisted partition functions of the torus <code>(M; n, n, n)</code> with three sheets ({V.stmt('SectorFourier.joint_fourier')},
{V.stmt('SectorTorus.brickSectorZ_xtwist')}). For <code>ℤ/2</code>, Poisson summation over the 2-cycles makes each sector an explicit sum: over the
2-cycles <code>τ</code> whose intersection numbers with the three sheets are <code>e</code>, of the closed-field sums
<code>G(τ) = Σ_(ω closed) y^|ω| (−1)^(τ·ω)</code> ({V.stmt('SectorCycles.brickSectorZ_cycles')}), and the factor <code>2^(−|F|)</code> cancels in the time
defect ({V.stmt('SectorCycles.brickSectorDefect_cycles')}). The counts: <code>2^(V+3)</code> closed link fields ({V.stmt('CycleCount.card_kerM')}),
<code>2^(3V+3)</code> 2-cycles ({V.stmt('CycleCount.card_kerT')}), <code>2^(3V)</code> in each sector ({V.stmt('CycleCount.card_sectorCycles')}); the coordinate
torus of the plane <code>(i, a)</code> meets the sheet of the plane <code>(j, a)</code> once if <code>i = j</code> and not at all otherwise
({V.stmt('CycleCount.xtorus_dot_sheet')}), so adding it moves a cycle from one sector to the next.</p>
<div class="controls"><div class="ctl"><label>side n <b id="tn-v"></b></label><input type="range" id="tn" min="2" max="6" step="1" value="4"></div>
<div class="ctl"><label>time period M <b id="tm-v"></b></label><input type="range" id="tm" min="2" max="8" step="1" value="4"></div>
<div class="ctl"><label>sheet coordinate s <b id="ts-v"></b></label><input type="range" id="ts" min="0" max="5" step="1" value="1"></div>
<div><span>show:</span> <button class="btn on" id="tsh-i">sheet of (i, t)</button> <button class="btn" id="tsh-j">sheet of (j, t)</button> <button class="btn on" id="tto-i">torus of (i, t)</button> <button class="btn" id="tto-j">torus of (j, t)</button></div></div>
<div class="grid2">
<div class="chart"><h4>The sheets and the coordinate tori (turn it by dragging)</h4><div class="cap">The torus <code>(n, n, M)</code> on the axes <code>i</code>,
<code>j</code> and time <code>t</code> (the fourth axis <code>l</code> held at <code>0</code>), faces drawn as squares. The sheet <code>xsheetZ t i s</code>: the faces
of the plane <code>(i, t)</code> at <code>x_t = −1</code>, <code>x_i = s</code> (orange). The coordinate torus <code>xtorus (i, t) 0</code>: the faces of that plane
through <code>0</code> (blue). Dark: the faces they share. The sheet of the plane <code>(l, t)</code> is along the axis not drawn.</div>
{CANVAS.format(id='cv-torus', label='The sheets and the coordinate tori on the torus with four periods')}</div>
<div class="chart"><h4>The counts, on this torus</h4><div class="cap">With <code>V = n³ M</code> sites of the four-period torus <code>(M; n, n, n)</code>, from
<code>card_kerM</code>, <code>card_kerT</code>, <code>card_sectorCycles</code>, as powers of two; and the meetings of the drawn sheets and tori, counted on the
drawing.</div><div id="torus-counts"></div><div class="stats" id="st-torus"></div></div>
</div>
{V.lean_card(['TorusTwist.gheat_sheet', 'TorusTwist.xtwistZ_eq_twTrace', 'TorusTwist.xvortexDeficit_swap', 'SectorTorus.brickSectorZ_xtwist', 'SectorCycles.xd2_xd1', 'SectorCycles.brickSectorDefect_cycles', 'CycleCount.card_kerM', 'CycleCount.card_kerT', 'CycleCount.card_sectorCycles', 'CycleCount.xtorus_dot_sheet'], 'The four-period torus in Lean')}
</section>''')

    # ---------------------------------------------------------------------------------------------- 5 · the gas
    body.append(f'''<section id="gas">
<h2>5 · The <code>ℤ/2</code> gas, the fields that do not wrap, and the tails</h2>
<p class="lede">A closed field is the disjoint union of its connected closed pieces, so the closed-field sum is a hard-core gas of polymers
({V.stmt('ClosedGas.closedSum_eq_gas')}), ready for their cluster expansion ({V.stmt('ClosedGas.log_closedSum')}); with the character of a 2-cycle the
activities are <code>y^|γ| (−1)^(τ·γ)</code> ({V.stmt('SignedGas.xG_eq_gas')}, {V.stmt('SignedGasReady.log_xG')}). A polymer that is a coboundary has the
activity <code>y^|γ|</code> for every cycle ({V.stmt('SignedGas.activity_eq_of_exact')}), and <b>a closed field with fewer faces than each spatial period is
a coboundary</b> ({V.stmt('SmallExact.exact_of_wt_lt')}). So <code>G(τ)</code> and <code>G(0)</code> differ only through polymers of at least <code>n</code> faces,
each paying <code>(y/t)^n</code> from its own activity: <code>|log G(τ) − log G(0)| ≤ epsTail</code> for every cycle ({V.stmt('SignedTail.log_xG_sub_le')}).
For the doubling defect of the closed-field sum, the clusters near a face go down the covering of the side-<code>n</code> torus by the side-<code>2n</code>
torus with their Ursell term ({V.stmt('TorusCover.clash_proj_iff')}, {V.stmt('TorusCover.term_projClu')}) and cancel, sixteen above each below
({V.stmt('TorusCover.sum_anear_double')}); a cluster that reaches far has a large cover number ({V.stmt('ClosedGas.reach')}) and pays for it
({V.stmt('TorusCover.bfar_le')}).</p>
<div class="controls"><span>field:</span><span id="fw-btn"></span><button class="btn" id="fw-new">another s</button>
<div class="ctl"><label>side n <b id="fwn-v"></b></label><input type="range" id="fwn" min="3" max="7" step="1" value="5"></div></div>
<div class="grid2">
<div class="chart"><h4>A closed field that does not wrap, and one that does (turn it by dragging)</h4><div class="cap">Three of the four axes. "<code>d1 s</code>": a
few links <code>s</code> (black) and their coboundary, the faces with an odd number of links in <code>s</code>: closed, a coboundary by construction, coloured by its polymers: the connected closed pieces, two faces joined when they bound a
common cube (<code>ClosedGas.Poly</code>, <code>decomp</code>). "The co-torus": the faces of type <code>(0, 1)</code> with both coordinates <code>0</code>, one along the third axis at each point (<code>cotorus</code>): closed,
with flux <code>1</code> through the coordinate torus of its type (<code>cotorus_dot_torus</code>), so not a coboundary, and it has as many faces as the
period. The page checks <code>d2 ω = 0</code> on every cube.</div>{CANVAS.format(id='cv-field', label='A closed plaquette field')}<div class="stats" id="st-field"></div></div>
<div class="chart"><h4>The covering of the side-n torus by the side-2n torus</h4><div class="cap">Two of the four axes: the torus of side
<code>2n</code> and its image of side <code>n</code> (coordinates reduced mod <code>n</code>; four sheets here, sixteen in four dimensions). A polymer near a site,
within <code>r</code> with <code>2r + 4 &lt; n</code>, goes down injectively and comes back (<code>proj_inj</code>, <code>projPoly</code>, <code>liftPoly</code>): its four lifts
are drawn above. Drag the polymer's base with the slider.</div>
<div class="controls"><div class="ctl"><label>polymer cells <b id="cvk-v"></b></label><input type="range" id="cvk" min="1" max="8" step="1" value="5"></div>
<div class="ctl"><label>base x <b id="cvx-v"></b></label><input type="range" id="cvx" min="0" max="13" step="1" value="3"></div></div>
<div id="cover-svg"></div></div>
</div>
<div class="chart"><h4>The tails, as the statements give them</h4><div class="cap">At <code>y = e^(−8β/7)</code> (the <code>ℤ/2</code> factor of
<code>SO(3) × ℤ/2</code>), <code>t = √y</code>: <code>epsTail = 2 (y/t)^n n⁴ γ_t (1 − 4γ_t)⁻¹</code>, <code>γ_t = 972 K t e^(81(a+1))</code>, <code>K = 1</code>
(<code>log_xG_sub_le</code>, blue), and <code>12 n⁴ epsFar</code>, <code>epsFar = e^(−a(r+1)) γ (1 − 4γ)⁻¹</code>, <code>γ = 972 y e^(81(a+1))</code>,
<code>r = ⌊(n − 5)/2⌋</code> (<code>closedSum_defect_le</code>, green), against the side; log₁₀. Each is drawn only where its smallness hypothesis holds.</div>
<div class="controls"><div class="ctl"><label>coupling β <b id="tlb-v"></b></label><input type="range" id="tlb" min="60" max="600" step="1" value="240"></div>
<div class="ctl"><label>a <b id="tla-v"></b></label><input type="range" id="tla" min="0" max="2" step="0.01" value="0.2"></div></div>
<div id="tail-plot"></div><div class="stats" id="st-tail"></div></div>
{V.lean_card(['ClosedGas.closedSum_eq_gas', 'ClosedGas.log_closedSum', 'SignedGas.xG_eq_gas', 'SignedGas.activity_eq_of_exact', 'SmallExact.exact_of_wt_lt', 'SmallExact.activity_eq_of_small_slab', 'SignedTail.log_xG_sub_le', 'Z2Torus.cotorus_mem_kerM', 'Z2Torus.cotorus_dot_torus', 'TorusCover.proj_inj', 'TorusCover.sum_anear_double', 'TorusCover.bfar_le', 'ClosedGas.reach'], 'The gas and the tails in Lean')}
</section>''')

    # ---------------------------------------------------------------------------------------- 6 · the time cover
    body.append(f'''<section id="time">
<h2>6 · The time cover of fibre two</h2>
<p class="lede">The time defect compares the torus <code>(M; n, n, n)</code> with <code>(2M; n, n, n)</code>, which covers it two to one in time
({V.stmt('TimeCover.fibK_slab')}). Each cluster sum is split over the faces each cluster contains ({V.stmt('TimeCover.logSum_split')}): the clusters within
time distance <code>r</code> of their face go down the covering with their Ursell term ({V.stmt('TimeCover.proj_inj')}), two above each face below
({V.stmt('TimeCover.sum_anear_eq')}), and cancel in <code>2 log G_M − log G_2M</code>; a cluster that reaches farther has at least <code>r + 2</code> faces
({V.stmt('TimeCover.reach_faces')}) and pays <code>(y/t)^(r+2)</code> from its own activity ({V.stmt('TimeCover.abs_sum_bfar_le')}). Together:
{V.stmt('TimeCover.time_defect_le_self')}.</p>
<div class="grid2">
<div class="chart"><h4>The covering in time (a picture of the two tori)</h4><div class="cap">Time up, one spatial axis across; the torus with time
period <code>2M</code> (left) over the one with period <code>M</code> (right). A cluster within time distance <code>r</code> of a face (blue) has two lifts and its
image; a cluster that reaches past <code>r</code> (orange) has at least <code>r + 2</code> faces, counted here on its time extent.</div>
<div class="controls"><div class="ctl"><label>time window r <b id="tcr-v"></b></label><input type="range" id="tcr" min="0" max="3" step="1" value="1"></div>
<div class="ctl"><label>period M <b id="tcm-v"></b></label><input type="range" id="tcm" min="6" max="12" step="1" value="10"></div></div>
<div id="tc-svg"></div></div>
<div class="chart"><h4>The bound of <code>time_defect_le_self</code>, and the cycle-sum defect</h4><div class="cap">At <code>y = e^(−8β/7)</code>,
<code>t = e^(−4β/7)</code>, <code>a = 0</code> (the choice of <code>CycleDoor</code>): <code>(y/t)^m (2 budget(1) + budget(2))</code>, <code>m = ⌊(n − 5)/2⌋ + 2</code>,
<code>budget(K) = n⁴ γ (1 − 4γ)⁻¹</code>, <code>γ = 972 K t e^81</code> (blue); with <code>2 epsTail(1) + epsTail(2)</code> added, the bound of
<code>cycleSum_defect_le'</code> (purple); and <code>e^(−n)</code> (orange), which <code>cycle_input_at</code> reaches from <code>β ≥ 875</code>. log₁₀.</div>
<div class="controls"><div class="ctl"><label>coupling β <b id="cdb-v"></b></label><input type="range" id="cdb" min="875" max="3000" step="5" value="875"></div></div>
<div id="cd-plot"></div><div class="stats" id="st-cd"></div></div>
</div>
{V.lean_card(['TimeCover.fibK_slab', 'TimeCover.sum_anear_eq', 'TimeCover.reach_faces', 'TimeCover.abs_sum_bfar_le', 'TimeCover.time_defect_le', 'TimeCover.time_defect_le_self'], 'The time cover in Lean')}
</section>''')

    # ------------------------------------------------------------------------------------------- 7 · the sectors
    body.append(f'''<section id="sectors">
<h2>7 · The sectors on their kernel: each about its own top</h2>
<p class="lede">Every door of line A reaches their mass gap with <b>one</b> top state of the time transfer spectrum. At <code>SO(3) × ℤ/2</code> the
deconfined <code>ℤ/2</code> gives nearly degenerate vacua, one per electric-flux sector, so that fails. The gap inequality does not need one top:
local words do not change the flux, so their pair weights vanish between sectors, and each pair is paid for when its state is below <b>its own
sector's</b> top by the ratio ({V.stmt('SectorBridge.gap_form_ge_sectors')}); the vacua of the other sectors cost nothing. Line A's start gives this at
any group ({V.stmt('SectorBridge.sectorGapAt_of_startAt')}), so it asks less. On their kernel the sectors are split at the kernels: the reflected pair is
the sum over the joint sectors of the same cycle of sector kernels ({V.stmt('SectorKernel.sum_joint_pair')}); their kernel with the centre twists on three sheets is a triple of commuting symmetries
({V.stmt('SectorBrick.triple')}), and the door on their kernel is {V.stmt('SectorBrick.jointExistenceWithGap_of_brickSectorGap')}; the slab of the family is
invariant under the centre twists on the antipodal sheets ({V.stmt('QuarterTwist.quarterSlab_twist')}; for their <code>slabPairs</code>,
{V.stmt('SlabTwist.slabPairs_twist')}); the ratio in each sector comes from that sector's time
defect ({V.stmt('SectorSum.SectorQuad.ratio_of_defect')}) and so does the excited part ({V.stmt('SectorSum.SectorQuad.thermal_sq_le')}). The door:
{V.stmt('QuarterTwist.jointExistenceWithGap_of_sectorDefect')}, from the sectors' time defects alone, a statement about partition functions. With the
trivial central element it is line A's time defect ({V.stmt('SectorStart.sectorDefectGap_of_startAt')}); at <code>SO(3) × ℤ/2</code> each sector's time
defect is <code>SO(3) ⊕ 1₄</code>'s plus the <code>ℤ/2</code> sector's ({V.stmt('SectorProduct.heat_Φ')}, {V.stmt('SectorProduct.brickSectorDefect₂')}).
Two more doors are valid and off the route, the docstrings say, because their excited clause is asked of every invariant slab
({V.stmt('SlabTwist.jointExistenceWithGap_of_twistSpectra')}, {V.stmt('SectorRatio.jointExistenceWithGap_of_twistDefect')}).</p>
<div class="chart"><h4>One top against a top in each sector (a model)</h4><div class="cap">Eight sectors (the electric fluxes <code>e ∈ (ℤ/2)³</code>), each
with a top and excited levels, chosen with the sliders: the tops of the sectors <code>e ≠ 0</code> lie within <code>δ</code> of the top of <code>e = 0</code> (the
deconfined vacua), and each sector's excited levels lie at the ratio <code>r</code> below its own top. Line A's form asks every non-top level below the
<b>one</b> top by the ratio; the sector form asks it below its own sector's top (<code>gap_form_ge_sectors</code>).</div>
<div class="controls"><div class="ctl"><label>splitting of the vacua δ <b id="sd-v"></b></label><input type="range" id="sd" min="0" max="0.5" step="0.001" value="0.02"></div>
<div class="ctl"><label>ratio in each sector r <b id="sr-v"></b></label><input type="range" id="sr" min="0.05" max="0.95" step="0.01" value="0.4"></div></div>
<div id="sec-svg"></div><div class="stats" id="st-sec"></div></div>
{V.lean_card(['SectorBridge.gap_form_ge_sectors', 'SectorBridge.sectorGapAt_of_startAt', 'SectorBridge.jointExistenceWithGapAt_of_sectorGapAt', 'SectorKernel.sum_joint_pair', 'SectorSum.SumRep.gap', 'SectorSum.SectorQuad.ratio_of_defect', 'SectorSum.SectorQuad.thermal_sq_le', 'QuarterTwist.brickSectorGap_of_sectorDefect', 'QuarterTwist.jointExistenceWithGap_of_sectorDefect', 'SectorStart.sectorDefectGap_of_startAt', 'SectorProduct.heat_Φ', 'SectorProduct.brickSectorDefect₂', 'SectorProduct.jointExistenceWithGapAt₂'], 'The sectors in Lean')}
</section>''')

    # -------------------------------------------------------------------------------------------- 8 · the door
    body.append(f'''<section id="door">
<h2>8 · The count, and the door at <code>SO(3) × ℤ/2</code></h2>
<p class="lede">The counts cancel: with <code>|T₂| = |T₁|²</code>, two sums of positive terms each within <code>ε_k</code> of <code>e^(L_k)</code> have
<code>2 log Σ_T₁ − log Σ_T₂ ≤ (2L₁ − L₂) + 2ε₁ + ε₂</code> ({V.stmt('CycleDefect.log_sum_defect_le')}); the number of cycles in a sector at <code>2n</code> is the
square of the number at <code>n</code> ({V.stmt('CycleCount.card_sector_double')}). With the tails of section 5 and the time cover of section 6, every
<code>ℤ/2</code> sector's time defect is bounded ({V.stmt("CycleDefect.cycleSum_defect_le'")}); at <code>β ≥ 875</code>, which their families satisfy at every
lattice ({V.stmt('CycleDoor.beta_ge')}), it is at most <code>e^(−P)</code> for every period <code>P ≤ n</code> ({V.stmt('CycleDoor.cycle_input_at')},
{V.stmt('CycleDoor.cycleInput₂')}). So the <code>ℤ/2</code> sectors ask nothing more, and the terminal at <code>SO(3) × ℤ/2</code> follows from
<b>the time defect of <code>SO(3) ⊕ 1₄</code> alone</b>: {V.stmt('CycleDoor.jointExistenceWithGapAt₂_of_SO')}.</p>
<div class="open-note"><b>What is open.</b> In <code>CycleDoor</code>'s words: "along every family returned for <code>SO(3) × ℤ/2</code> at penalty one, the time
defect of <code>SO(3) ⊕ 1₄</code> at the family's coupling falling like <code>e^(−ΔP)</code>." Named in <code>SO3Defect</code> as {V.stmt('SO3Defect.SOTimeDefectAt')};
its coupling-uniform form {V.stmt('SO3Defect.SOTimeMixing')} gives it with the mixing length of their running
({V.stmt('SO3Defect.soTimeDefectAt_of_mixing')}, {V.stmt('SO3Defect.jointExistenceWithGapAt₂_of_mixing')}). At the couplings of the family, above
<code>6.5·10⁵</code>, it is the gap of <code>SO(3)</code> Yang–Mills on a torus at weak coupling. The all-group inputs below the start are false for the
start's own reason ({V.stmt('SO3Defect.not_pinnedMixingAt₂')}).</div>
{V.lean_card(['CycleDefect.log_sum_defect_le', 'CycleCount.card_sector_double', 'CycleDoor.beta_ge', 'CycleDoor.cycle_input_at', 'CycleDoor.jointExistenceWithGapAt₂_of_SO', 'SO3Defect.timeDefect_le_two', 'SO3Defect.SOTimeDefectAt', 'SO3Defect.SOTimeMixing', 'SO3Defect.soTimeDefectAt_of_mixing'], 'The door in Lean')}
{doc_part('SO3Defect', 'What it means')}
</section>''')

    # ------------------------------------------------------------------------------------------- 9 · plan rows
    body.append(f'''<section id="plan">
<h2>9 · The plan's rows, as written</h2>
<p class="lede">Row R2 of "Routes to the terminal" (line A), and rows A4ᶻ and A4ᵉᶠ of "The attack" (PLAN.md).</p>
<h3>Row R2</h3>{row_html(r2h, r2)}
<h3>Row A4ᶻ</h3>{row_html(azh, az)}
<h3>Row A4ᵉᶠ</h3>{row_html(aeh, ae, 'the row (long), as written')}
</section>''')

    # ------------------------------------------------------------------------------------------ what is not here
    nots = ''.join(not_here(m) for m in MODS)
    body.append(f'''<section id="not">
<h2>What is not here</h2>
<div class="open-note"><b>The time defect of <code>SO(3) ⊕ 1₄</code> along the families of <code>SO(3) × ℤ/2</code> is not proved</b>, and neither is line
A's start at a connected group: the door at <code>SO(3) × ℤ/2</code> and the connected door rest on them. The project's terminal
<code>JointExistenceWithGap</code> rests on its one <code>sorry</code> (<code>wordLossContraction</code>); nothing on this page is a step on
<code>WordLossContraction</code>. The shapes are drawings of definitions on three of the four axes; the models chosen with sliders are models.</div>
<div class="written">{nots}</div>
</section>''')

    blob = {'nodes': nodes, 'edges': edges}
    anchors = [('top', 'The chain'), ('start', '1 · The start'), ('refute', '2 · False at SO(3) × ℤ/2'), ('twist', '3 · The twist kept'),
               ('torus', '4 · Four periods'), ('gas', '5 · The gas'), ('time', '6 · The time cover'), ('sectors', '7 · The sectors'),
               ('door', '8 · The door'), ('plan', '9 · Plan rows'), ('not', 'What is not here')]
    foot = V.footer('The shapes and pictures are computed in the browser (float64) from the definitions and formulas of the Lean '
                    'statements named beside them, or are models chosen with sliders and called that: pictures, not receipts and not '
                    'statuses. The map takes its arrows from the theorems of the reading.')
    V.write('sectors.html', V.page('sectors.html', 'ym_gap · line A’s start: ℤ/2 sectors', anchors, '\n'.join(body), foot, blob, SCRIPT))
    print(f'map: {len(nodes)} nodes, {len(edges)} arrows; {len(thms)} theorems in {len(MODS)} modules ({n_proved} proved); '
          f'modules without theorems: {absent}; reading of {L["read_on"]}')


SCRIPT = r'''
const C = k => 'var(--c' + k + ')';
const L2 = Math.log(2), LN10 = Math.LN10;
const stat = (v, l) => `<div class="stat"><b>${esc(v)}</b><span>${esc(l)}</span></div>`;
const stCol = s => s === 'proved' ? 'var(--sealed)' : s === 'hypothesis' ? 'var(--equiv)' : s === 'from the sorry' ? 'var(--live)' : (s === 'the sorry' || s === 'open: the sorry') ? 'var(--open)' : 'var(--muted)';
const stBg = s => s === 'proved' ? 'var(--sealed-bg)' : s === 'hypothesis' ? 'var(--equiv-bg)' : s === 'from the sorry' ? 'var(--live-bg)' : (s === 'the sorry' || s === 'open: the sorry') ? 'var(--open-bg)' : 'var(--soft)';
function wrapName(nm, w){ if (nm.length <= w) return [nm]; const parts = nm.split('_'), out = []; let cur = '';
  parts.forEach((p, i) => { const add = (i ? '_' : '') + p; if (cur && (cur + add).length > w){ out.push(cur); cur = add; } else cur += add; }); if (cur) out.push(cur); return out; }
let SEED = 7; const rnd = () => { SEED = (SEED * 1103515245 + 12345) % 2147483648; return SEED / 2147483648; };
const log10sum = ls => { const m = Math.max(...ls); return m === -Infinity ? -Infinity : m + Math.log10(ls.reduce((s, x) => s + Math.pow(10, x - m), 0)); };

// ------------------------------------------------------------------ a small canvas renderer (as scripts/modelview.py): flat faces, lines, points, labels, in painter's order
const cssRGB = name => { const v = getComputedStyle(document.documentElement).getPropertyValue(name).trim(), m = /^#([0-9a-f]{6})$/i.exec(v); if (!m) return [128, 128, 128]; const n = parseInt(m[1], 16); return [n >> 16, (n >> 8) & 255, n & 255]; };
const mix = (a, b, t) => a.map((x, i) => x + (b[i] - x) * t);
const rgba = (c, a) => `rgba(${Math.round(c[0])},${Math.round(c[1])},${Math.round(c[2])},${a})`;
const RGB = k => cssRGB('--c' + k);
function scene(canvas, o){
  const S = {az: o.az, el: o.el, scale: o.scale, ratio: o.ratio || 0.86, fit: o.fit || 0};
  let drag = null;
  canvas.addEventListener('pointerdown', e => { drag = [e.clientX, e.clientY, S.az, S.el]; try { canvas.setPointerCapture(e.pointerId); } catch (x) {} canvas.style.cursor = 'grabbing'; });
  canvas.addEventListener('pointermove', e => { if (!drag) return; S.az = drag[2] + (e.clientX - drag[0]) * 0.01; S.el = Math.max(-1.55, Math.min(1.55, drag[3] + (e.clientY - drag[1]) * 0.01)); if (S.redraw) S.redraw(); });
  ['pointerup', 'pointercancel', 'pointerleave'].forEach(n => canvas.addEventListener(n, () => { drag = null; canvas.style.cursor = 'grab'; }));
  S.render = items => {
    const dpr = window.devicePixelRatio || 1, W = canvas.clientWidth || 600, Hh = Math.round(W * S.ratio);
    if (canvas.width !== Math.round(W * dpr) || canvas.height !== Math.round(Hh * dpr)){ canvas.width = Math.round(W * dpr); canvas.height = Math.round(Hh * dpr); canvas.style.height = Hh + 'px'; }
    const g = canvas.getContext('2d'); g.setTransform(dpr, 0, 0, dpr, 0, 0); g.clearRect(0, 0, W, Hh);
    // with `fit`, the picture is centred on the middle of its points and its bounding sphere fills the canvas (times `fit`)
    let o3 = [0, 0, 0], half = S.scale;
    if (S.fit){ const pts = []; items.forEach(it => { if (it.p.length && typeof it.p[0] === 'number') pts.push(it.p); else it.p.forEach(v => pts.push(v)); });
      if (pts.length){ const lo = [0, 1, 2].map(i => Math.min(...pts.map(v => v[i]))), hi = [0, 1, 2].map(i => Math.max(...pts.map(v => v[i])));
        o3 = lo.map((v, i) => (v + hi[i]) / 2); half = S.fit * Math.max(1e-9, ...pts.map(v => Math.hypot(v[0] - o3[0], v[1] - o3[1], v[2] - o3[2]))); } }
    const ca = Math.cos(S.az), sa = Math.sin(S.az), ce = Math.cos(S.el), se = Math.sin(S.el), k = Math.min(W, Hh) / 2 / half, cx = W / 2, cy = Hh / 2;
    const tr = p0 => { const p = [p0[0] - o3[0], p0[1] - o3[1], p0[2] - o3[2]], x = p[0] * ca - p[1] * sa, y = p[0] * sa + p[1] * ca; return [x, p[2] * ce + y * se, y * ce - p[2] * se]; };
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
      } else if (it.t === 'x'){ const s0 = px(q[0]); g.font = (it.size || 12) + 'px ' + getComputedStyle(document.body).fontFamily; g.fillStyle = rgba(it.c, 1); g.textAlign = 'center'; g.fillText(it.s, s0[0], s0[1]);
      } else { const s0 = px(q[0]); g.beginPath(); g.arc(s0[0], s0[1], it.r || 4, 0, 6.2832); g.fillStyle = rgba(it.c, 1); g.fill(); g.strokeStyle = rgba(panel, 0.9); g.lineWidth = 1; g.stroke(); }
    }
  };
  return S;
}
// a square face as two flat triangles, with an inset so neighbouring faces stay apart
const quad = (P, c, a, inset) => { const m = [0, 1, 2].map(i => (P[0][i] + P[1][i] + P[2][i] + P[3][i]) / 4), Q = P.map(p => p.map((x, i) => m[i] + (x - m[i]) * (1 - (inset || 0)))); return [{t: 'f', p: [Q[0], Q[1], Q[2]], c, a, e: 0}, {t: 'f', p: [Q[0], Q[2], Q[3]], c, a, e: 0}]; };

// ---------------------------------------------------------------------------------------------- the map
function drawMap(){
  const W = 1160, BW = 196, cx = c => 104 + c * 238;
  const box = {}; D.nodes.forEach(n => { const nm = n.s.split('.').slice(-1)[0], lines = wrapName(nm, 29); const h = 18 + (n.role ? 13 : 0) + 12 * lines.length + 12 + (n.ref.length ? 12 * Math.min(2, n.ref.length) : 0); box[n.n] = {x: cx(n.col), y: n.y, h, lines}; });
  const H = Math.max(...D.nodes.map(n => n.y + box[n.n].h / 2)) + 12;
  let s = `<defs><marker id="ah" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M1 1L9 5L1 9" fill="none" stroke="context-stroke" stroke-width="1.6"/></marker></defs>`;
  D.edges.forEach(e => { const a = box[e.a], b = box[e.b]; if (!a || !b) return;
    let d;
    if (Math.abs(a.x - b.x) < 5){ const y1 = a.y + (b.y > a.y ? a.h / 2 : -a.h / 2), y2 = b.y + (b.y > a.y ? -b.h / 2 : b.h / 2), off = 0; d = `M${a.x + off},${y1}L${b.x + off},${y2 - Math.sign(y2 - y1) * 2}`; }
    else { const x1 = a.x + (b.x > a.x ? BW / 2 : -BW / 2), x2 = b.x + (b.x > a.x ? -BW / 2 : BW / 2), mx = (x1 + x2) / 2; d = `M${x1},${a.y}C${mx},${a.y} ${mx},${b.y} ${x2 - Math.sign(x2 - x1) * 2},${b.y}`; }
    const col = e.door ? 'var(--door)' : e.kind === 'hyp' ? 'var(--equiv)' : e.kind === 'concl' ? 'var(--muted)' : stCol(e.st), A = '<code>' + esc(e.a.replace('YangMills.', '')) + '</code>', B = '<code>' + esc(e.b.replace('YangMills.', '')) + '</code>';
    const tipT = e.kind === 'thm' ? (e.door ? 'door' : 'theorem') + ' (' + esc(e.st) + '): ' + e.by.map(x => '<code>' + esc(x) + '</code>').join(', ') : e.kind === 'hyp' ? A + ' is a hypothesis of ' + B : A + ' concludes ' + B;
    s += `<path d="${d}" fill="none" stroke="${col}" stroke-width="${e.door ? 2.2 : 1.4}"${e.kind === 'hyp' ? ' stroke-dasharray="5 4"' : ''} marker-end="url(#ah)" opacity="0.85"/>`;
    s += `<path d="${d}" fill="none" stroke="transparent" stroke-width="12" data-tip="${esc(tipT)}"/>`; });
  D.nodes.forEach(n => { const p = box[n.n], c = n.ref.length ? 'var(--open)' : stCol(n.st), top = p.y - p.h / 2;
    const tipT = `<b>${esc(n.s)}</b><br>${esc(n.kind)}: ${esc(n.st)}${n.tipd ? '<br>' + esc(n.tipd) : ''}${n.ref.length ? '<br>its negation: ' + n.ref.map(x => '<code>' + esc(x) + '</code>').join(', ') : ''}`;
    const href = n.kind === 'statement' ? 'index.html#/stmt/' + n.n : 'index.html#/' + (n.door ? 'door/' : 'node/') + n.n;
    s += `<a href="${esc(href)}"><g data-tip="${esc(tipT)}"><rect x="${p.x - BW / 2}" y="${top}" width="${BW}" height="${p.h}" rx="9" fill="${n.ref.length ? 'var(--open-bg)' : stBg(n.st)}" stroke="${c}" stroke-width="${n.n.endsWith('.JointExistenceWithGap') ? 2.2 : 1.2}"${n.kind === 'theorem' ? ' stroke-dasharray="3 2"' : ''}/>`;
    let y = top + 14;
    if (n.role){ s += `<text class="ink" x="${p.x}" y="${y}" text-anchor="middle" style="font-size:11px;font-weight:650">${esc(n.role)}</text>`; y += 13; }
    p.lines.forEach(l => { s += `<text x="${p.x}" y="${y}" text-anchor="middle" style="font-size:10px">${esc(l)}</text>`; y += 12; });
    s += `<text x="${p.x}" y="${y + 1}" text-anchor="middle" style="font-size:10px;fill:${stCol(n.st)}">${esc(n.kind === 'theorem' ? 'theorem, ' + n.st : n.st)}</text>`; y += 12;
    n.ref.slice(0, 2).forEach(r => { s += `<text x="${p.x}" y="${y + 1}" text-anchor="middle" style="font-size:9.5px;fill:var(--open)">✗ ${esc(r.split('.').pop())}</text>`; y += 12; });
    s += `</g></a>`; });
  $('map-svg').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}" role="img" aria-label="The doors of line A and of the sectors, from the theorems of the Lean reading">${s}</svg>`;
}

// ---------------------------------------------------------------------------------------------- 1 · the chain
function drawChain(){
  const le = +$('deps').value, eps = Math.pow(10, le); $('deps-v').textContent = fmt(le, 3);
  const W = 1100, H = 230, P = [[1, 1, 1, 1], [2, 1, 1, 1], [2, 2, 1, 1], [2, 2, 2, 1], [2, 2, 2, 2]], wts = [8, 4, 2, 1];
  let g = '';
  P.forEach((p, k) => { const x0 = 40 + k * 215, y0 = 170, u = 34, d = 0.45;
    const X = (a, b, c) => x0 + u * a + u * d * c, Y = (a, b, c) => y0 - u * b - u * d * 0.8 * c;
    const [a, b, c] = [p[0], p[1], p[2]], v = [[0, 0, 0], [a, 0, 0], [a, b, 0], [0, b, 0], [0, 0, c], [a, 0, c], [a, b, c], [0, b, c]], E = [[0, 1], [1, 2], [2, 3], [3, 0], [4, 5], [5, 6], [6, 7], [7, 4], [0, 4], [1, 5], [2, 6], [3, 7]];
    g += `<polygon points="${[v[0], v[1], v[2], v[3]].map(q => X(...q).toFixed(1) + ',' + Y(...q).toFixed(1)).join(' ')}" fill="${C(1)}" fill-opacity="0.08"/>`;
    E.forEach(([i, j]) => { g += `<line x1="${X(...v[i])}" y1="${Y(...v[i])}" x2="${X(...v[j])}" y2="${Y(...v[j])}" stroke="var(--ink)" stroke-width="1.2"/>`; });
    g += `<rect x="${x0}" y="${y0 + 16}" width="${u * p[3] * 1.6}" height="7" rx="3" fill="${C(5)}"/>`;
    g += `<text x="${x0}" y="${y0 + 42}" class="ink">(${p.map(t => t === 1 ? 'n' : '2n').join(', ')})</text>`;
    if (k < 4){ const ax = x0 + 150, ay = 110; g += `<line x1="${ax}" y1="${ay}" x2="${ax + 48}" y2="${ay}" stroke="${C(2)}" stroke-width="2" marker-end="url(#ch)"/><text x="${ax + 24}" y="${ay - 10}" text-anchor="middle" fill="${C(2)}" style="font-weight:650">${wts[k]} · D${'₀₁₂₃'[k]}</text><text x="${ax + 24}" y="${ay + 18}" text-anchor="middle">axis ${k}</text>`; } });
  g = `<defs><marker id="ch" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto"><path d="M1 1L9 5L1 9" fill="none" stroke="context-stroke" stroke-width="1.6"/></marker></defs>` + g;
  g += `<text x="40" y="20">the family's own torus</text><text x="900" y="20">its double</text>`;
  $('chain-svg').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}" role="img" aria-label="The directional chain">${g}</svg>`;
  $('st-chain').innerHTML = stat('8 + 4 + 2 + 1 = 15', 'the weights of delta_chain') + stat(fmt(15 / 16 * eps), 'the start bound (15/16) ε (start_le_directional)') + stat(fmt(eps / 16 * 8, 3) + ', ' + fmt(eps / 16 * 4, 3) + ', ' + fmt(eps / 16 * 2, 3) + ', ' + fmt(eps / 16, 3), 'each step’s share of it, per sixteenth');
}

// ---------------------------------------------------------------------------------------------- 2 · the vacua (FlatCode on three axes)
const S_VAC = scene($('cv-vac'), {az: 0.6, el: 0.45, scale: 2.6, fit: 1.0});
let VAC_H = [1, 0, 1], VAC_GAUGE = null;
const NV = 4, mod = (a, n) => ((a % n) + n) % n;
function vacField(){   // links (x, ν) with value Σ h_ν theta_ν + d0 t: theta_ν is 1 on the links along ν with x_ν = 0
  const s = new Map(); const key = (x, nu) => x.join(',') + '|' + nu;
  for (let a = 0; a < NV; a++) for (let b = 0; b < NV; b++) for (let c = 0; c < NV; c++) { const x = [a, b, c]; for (let nu = 0; nu < 3; nu++){ let v = (VAC_H[nu] && x[nu] === 0) ? 1 : 0;
    if (VAC_GAUGE){ const y = x.slice(); y[nu] = mod(y[nu] + 1, NV); v ^= VAC_GAUGE[y.join(',')] ^ VAC_GAUGE[x.join(',')]; }   // d0 t (l) = t(l.1 + e) + t(l.1)
    if (v) s.set(key(x, nu), 1); } }
  return {s, key};
}
function drawVac(){
  const {s, key} = vacField(), items = [], mut = cssRGB('--muted'), sc = 1 / (NV / 2), P = x => x.map(t => (t - (NV - 1) / 2) * sc);
  for (let a = 0; a < NV; a++) for (let b = 0; b < NV; b++) for (let c = 0; c < NV; c++) items.push({t: 'p', p: P([a, b, c]), r: 1.6, c: mut});
  s.forEach((v, k) => { const [xs, nu] = k.split('|'), x = xs.split(',').map(Number), y = x.slice(); y[+nu] += 1; items.push({t: 'l', p: [P(x), P(y)], c: RGB(+nu + 1), w: 3}); });
  // the three circles through 0 along each axis, for hol
  for (let mu = 0; mu < 3; mu++){ const a = [0, 0, 0], b = [0, 0, 0]; b[mu] = NV; items.push({t: 'l', p: [P(a), P(b)], c: cssRGB('--ink'), a: 0.35, w: 1, dash: [3, 3]}); }
  S_VAC.render(items);
  const hol = mu => { let t = 0; for (let k = 0; k < NV; k++){ const x = [0, 0, 0]; x[mu] = k; t ^= s.has(key(x, mu)) ? 1 : 0; } return t; };
  let d1 = 0; for (let a = 0; a < NV; a++) for (let b = 0; b < NV; b++) for (let c = 0; c < NV; c++) for (let p = 0; p < 3; p++) for (let q = p + 1; q < 3; q++){ const x = [a, b, c], xp = x.slice(), xq = x.slice(); xp[p] = mod(xp[p] + 1, NV); xq[q] = mod(xq[q] + 1, NV);
    const v = (s.has(key(x, p)) ? 1 : 0) ^ (s.has(key(xp, q)) ? 1 : 0) ^ (s.has(key(xq, p)) ? 1 : 0) ^ (s.has(key(x, q)) ? 1 : 0); d1 += v; }
  $('st-vac').innerHTML = stat('(' + VAC_H.join(', ') + ')', 'the class h') + stat('(' + [0, 1, 2].map(hol).join(', ') + ')', 'hol₀, hol₁, hol₂ computed on the field') + stat(String(s.size), 'links with value 1')
    + stat(String(d1), 'faces of d1 s (flat: 0)') + stat('2^(' + NV + '⁴ + 3)', 'flat fields on the 4-torus of side ' + NV + ' (card_flat)');
}
S_VAC.redraw = drawVac;
function vacButtons(){
  $('vac-btn').innerHTML = [0, 1, 2, 3, 4, 5, 6, 7].map(i => { const h = [i & 1, (i >> 1) & 1, (i >> 2) & 1]; return `<button class="btn" data-h="${h.join('')}">${h.join('')}</button>`; }).join(' ');
  $('vac-btn').querySelectorAll('button').forEach(b => b.addEventListener('click', () => { VAC_H = b.dataset.h.split('').map(Number); VAC_GAUGE = null; drawVac(); }));
  $('vac-gauge').addEventListener('click', () => { VAC_GAUGE = {}; for (let a = 0; a < NV; a++) for (let b = 0; b < NV; b++) for (let c = 0; c < NV; c++) VAC_GAUGE[[a, b, c].join(',')] = rnd() < 0.18 ? 1 : 0; drawVac(); });
}

// ---------------------------------------------------------------------------------------------- 2 · animals (Z2Animals on the square grid)
let AN_SEED = 3;
function animal(k){ SEED = AN_SEED; const cells = [[0, 0]], has = new Set(['0,0']);
  while (cells.length < k){ const c = cells[Math.floor(rnd() * cells.length)], d = [[1, 0], [-1, 0], [0, 1], [0, -1]][Math.floor(rnd() * 4)], n = [c[0] + d[0], c[1] + d[1]];
    if (!has.has(n.join(','))){ has.add(n.join(',')); cells.push(n); } } return {cells, has}; }
function coverWalk(cells, has){   // a closed walk from the first cell visiting every cell: depth-first with detours a → b → a (exists_cover)
  const seen = new Set([cells[0].join(',')]), walk = [cells[0]];
  const go = c => { [[1, 0], [0, 1], [-1, 0], [0, -1]].forEach(d => { const n = [c[0] + d[0], c[1] + d[1]], k = n.join(','); if (has.has(k) && !seen.has(k)){ seen.add(k); walk.push(n); go(n); walk.push(c); } }); };
  go(cells[0]); return walk; }
let AN_COUNTS = null;
function animalCounts(K){   // connected sets of k cells of the square grid through a cell: k times the fixed polyominoes of k cells, counted by Redelmeier's method
  const A = Array(K + 1).fill(0), key = (x, y) => (x + 64) * 256 + y, ok = (x, y) => y > 0 || (y === 0 && x >= 0), reached = new Set([key(0, 0)]);
  const rec = (untried, size) => { while (untried.length){ const c = untried.pop(), m = size + 1; A[m]++;
      if (m < K){ const added = []; [[1, 0], [-1, 0], [0, 1], [0, -1]].forEach(d => { const x = c[0] + d[0], y = c[1] + d[1]; if (ok(x, y) && !reached.has(key(x, y))){ reached.add(key(x, y)); added.push([x, y]); } });
        rec(untried.concat(added), m); added.forEach(q => reached.delete(key(q[0], q[1]))); } } };
  rec([[0, 0]], 0);
  return A.map((v, k) => v * k); }
function drawAnimal(){
  const k = +$('ank').value; $('ank-v').textContent = k;
  const {cells, has} = animal(k), walk = coverWalk(cells, has), xs = cells.map(c => c[0]), ys = cells.map(c => c[1]);
  const minx = Math.min(...xs), maxx = Math.max(...xs), miny = Math.min(...ys), maxy = Math.max(...ys), u = Math.min(36, 300 / (Math.max(maxx - minx, maxy - miny) + 1));
  const W = 560, H = 300, X = x => W / 2 + (x - (minx + maxx) / 2) * u, Y = y => H / 2 - (y - (miny + maxy) / 2) * u;
  let g = '';
  cells.forEach((c, i) => { g += `<rect x="${X(c[0]) - u / 2 + 1}" y="${Y(c[1]) - u / 2 + 1}" width="${u - 2}" height="${u - 2}" rx="3" fill="${i ? C(1) : 'var(--ink)'}" fill-opacity="${i ? 0.25 : 0.45}"/>`; });
  for (let i = 1; i < walk.length; i++){ const a = walk[i - 1], b = walk[i], off = (i % 2 ? 3 : -3); g += `<line x1="${X(a[0]) + off}" y1="${Y(a[1]) + off}" x2="${X(b[0]) + off}" y2="${Y(b[1]) + off}" stroke="${C(2)}" stroke-width="1.5" marker-end="url(#aw)"/>`; }
  g = `<defs><marker id="aw" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="5" markerHeight="5" orient="auto"><path d="M1 1L9 5L1 9" fill="none" stroke="context-stroke" stroke-width="1.6"/></marker></defs>` + g;
  $('an-svg').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}" role="img" aria-label="A lattice animal and its closed walk">${g}</svg>`;
  if (!AN_COUNTS) AN_COUNTS = animalCounts(9);
  const ks = [1, 2, 3, 4, 5, 6, 7, 8, 9];
  bars($('an-count'), {w: 560, h: 220, y: {min: 1, max: 1e10, log: true, label: 'sets through a cell'}, cats: ks.map(j => ({label: 'k = ' + j, bars: [{v: AN_COUNTS[j], color: C(1), text: '', tip: 'k = ' + j + ': ' + AN_COUNTS[j] + ' connected sets through the cell'}, {v: Math.pow(4, 2 * (j - 1)), color: C(2), text: '', tip: 'bound 4^(2(k−1)) = ' + Math.pow(4, 2 * (j - 1))}]}))});
  $('st-an').innerHTML = stat(String(walk.length - 1), 'steps of the closed walk') + stat(String(2 * (k - 1)), '2(k − 1)') + stat(walk[walk.length - 1].join(',') === cells[0].join(',') ? 'yes' : 'NO', 'the walk ends where it started')
    + stat(new Set(walk.map(c => c.join(','))).size + ' of ' + k, 'cells visited') + stat(AN_COUNTS.slice(1, 7).join(', '), 'counts k = 1…6 (blue)');
}

// ---------------------------------------------------------------------------------------------- 3 · the Fano flux classes
const PL = [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]];   // the six planes q01 … q23, in TwistFano's order
const compIdx = i => PL.findIndex(p => p.every(a => !PL[i].includes(a)));   // compQ: the complementary plane
let FX = [0, 0, 0, 0, 0, 0], FXT = -1;
const faceVec = i => [0, 1, 2, 3].map(t => (PL[i].includes(t) ? 1 : 0));
const fluxVec = h => [0, 1, 2, 3].map(t => h.reduce((s, x, i) => s ^ (x & faceVec(i)[t]), 0));
const kappa = h => [0, 1, 2].reduce((s, i) => s ^ (h[i] & h[compIdx(i)]), 0);   // the planes through the time axis 0 are q01, q02, q03
function drawFano(){
  const W = 560, H = 300, V4 = [[120, 60], [40, 230], [200, 230], [120, 168]];
  let g = '';
  PL.forEach((p, i) => { const a = V4[p[0]], b = V4[p[1]], on = FX[i]; g += `<line x1="${a[0]}" y1="${a[1]}" x2="${b[0]}" y2="${b[1]}" stroke="${on ? C(2) : 'var(--muted)'}" stroke-width="${on ? 5 : 2}" stroke-opacity="${on ? 1 : 0.6}"/>`;
    g += `<line x1="${a[0]}" y1="${a[1]}" x2="${b[0]}" y2="${b[1]}" stroke="transparent" stroke-width="16" style="cursor:pointer" data-plane="${i}" data-tip="the plane (${p[0]}, ${p[1]}); its complement (${PL[compIdx(i)].join(', ')})"/>`;
    g += `<text x="${(a[0] + b[0]) / 2 + 6}" y="${(a[1] + b[1]) / 2 - 4}">${p.join('')}</text>`; });
  V4.forEach((v, k) => { g += `<circle cx="${v[0]}" cy="${v[1]}" r="9" fill="${k === 0 ? C(5) : 'var(--panel)'}" stroke="var(--ink)"/><text x="${v[0]}" y="${v[1] + 4}" text-anchor="middle" class="ink">${k}</text>`; });
  g += `<text x="10" y="18">K₄: axes and planes (click a plane)</text><text x="10" y="290">axis 0 = time</text>`;
  // the Fano plane of the seven nonzero even vectors of F₂⁴
  const pts = []; for (let m = 1; m < 16; m++){ const v = [0, 1, 2, 3].map(t => (m >> (3 - t)) & 1); if (v.reduce((s, x) => s + x, 0) % 2 === 0) pts.push(v); }
  const cx = 420, cy = 165, R = 95, pos = [[cx, cy - R], [cx - R * 0.87, cy + R * 0.5], [cx + R * 0.87, cy + R * 0.5], [cx - R * 0.43, cy - R * 0.25 + 22], [cx + R * 0.43, cy - R * 0.25 + 22], [cx, cy + R * 0.5], [cx, cy + 10]];
  const lines = []; for (let a = 0; a < 7; a++) for (let b = a + 1; b < 7; b++) for (let c = b + 1; c < 7; c++) if ([0, 1, 2, 3].every(t => (pts[a][t] ^ pts[b][t] ^ pts[c][t]) === 0)) lines.push([a, b, c]);
  lines.forEach(L => { const P = L.map(i => pos[i]); g += `<polyline points="${P.map(p => p.join(',')).join(' ')}" fill="none" stroke="var(--line)" stroke-width="1.2"/>`; });
  const lab = fluxVec(FX), li = pts.findIndex(p => p.every((x, t) => x === lab[t]));
  pts.forEach((p, i) => { g += `<circle cx="${pos[i][0]}" cy="${pos[i][1]}" r="${i === li ? 11 : 7}" fill="${i === li ? C(2) : 'var(--panel)'}" stroke="var(--ink)" data-tip="${p.join('')}"/><text x="${pos[i][0] + 12}" y="${pos[i][1] - 8}" style="font-size:10px">${p.join('')}</text>`; });
  g += `<text x="300" y="18">the Fano plane: nonzero even vectors of F₂⁴ (${lines.length} lines)</text>`;
  $('fano-svg').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}" role="img" aria-label="The 64 flux classes and the Fano plane">${g}</svg>`;
  $('fano-svg').querySelectorAll('[data-plane]').forEach(el => el.addEventListener('click', () => { const i = +el.getAttribute('data-plane'); FX[i] ^= 1; FXT = -1; drawFano(); }));
  const all = []; for (let m = 0; m < 64; m++){ const h = [0, 1, 2, 3, 4, 5].map(i => (m >> i) & 1); all.push(h); }
  const timeLabels = [0, 1, 2, 3, 4, 5, 6, 7].map(m => fluxVec([m & 1, (m >> 1) & 1, (m >> 2) & 1, 0, 0, 0]).join(''));
  $('st-fano').innerHTML = stat('(' + FX.join('') + ')', 'the class h on q01 … q23') + stat(lab.join(''), 'fluxVec h' + (li >= 0 ? ': a Fano point' : lab.every(x => !x) ? ': zero' : ': ℓ = 1111 or odd')) + stat(String(kappa(FX)), 'κ(h) = Σ_(q ∋ 0) h_q h_(compQ q)')
    + stat(String(new Set(timeLabels).size) + ' labels: ' + timeLabels.join(' '), 'the eight time twists (time_fano_points: 0 and the seven points)') + stat(String(all.filter(h => kappa(h)).length) + ' of 64', 'classes with odd κ');
}

// ---------------------------------------------------------------------------------------------- 3 · plain against twist kept
function drawTK(){
  const beta = +$('tkb').value, a = +$('tka').value; $('tkb-v').textContent = beta; $('tka-v').textContent = fmt(a, 3);
  const y = Math.exp(-8 * beta / 7), lx = Math.log10(486 * 486) - 8 * beta / 7 / LN10;   // log10 x, x = 486² y
  const peier = [], dual = [], tot = [];
  for (let n = 2; n <= 16; n++){ const lg = Math.log10(12) + 4 * Math.log10(n) + n * n * lx, lg2 = Math.log10(12) + 4 * Math.log10(2 * n) + 4 * n * n * lx;
    // log(1 + 7 g/(1 − g)) − log(1 − g₂)/16 ≈ 7g + g₂/16 for small g, in log10
    const lp = lg > -8 ? Math.log10(Math.log1p(7 * Math.pow(10, lg) / (1 - Math.pow(10, lg))) - Math.log1p(-Math.pow(10, lg2)) / 16) : log10sum([Math.log10(7) + lg, lg2 - Math.log10(16)]); peier.push([n, lp]);
    const g = 972 * y * Math.exp(81 * (a + 1)), ok = 486 * 486 * y * Math.exp(81 * (a + 1)) <= 0.5, r = Math.floor((n - 5) / 2);
    if (ok && n >= 5 && 2 * r + 4 < n){ const ld = Math.log10(12) + 4 * Math.log10(n) + (-(a * (r + 1)) + Math.log(g) - Math.log(1 - 4 * g)) / LN10; dual.push([n, ld]); tot.push([n, log10sum([lp, ld])]); } }
  const floor = Math.log10(29 / 16 * L2);
  plot($('tk-plot'), {w: 560, h: 290, x: {min: 2, max: 16, label: 'side n'}, y: {min: -12, max: 1, label: 'log₁₀ of the bound'}, hlines: [{y: floor, label: 'plain torus: (29/16) log 2', color: C(2)}],
    series: [{pts: peier.filter(p => p[1] > -12), line: true, color: C(1), r: 3}, {pts: dual.filter(p => p[1] > -12), line: true, color: C(3), r: 3}]});
  const ok = 486 * 486 * y * Math.exp(81 * (a + 1)) <= 0.5;
  $('st-tk').innerHTML = stat(fmt(29 / 16 * L2, 6), '(29/16) log 2') + stat(fmt(45 / 16 * L2, 6), '(45/16) log 2 = (15/16) log 8') + stat('1e' + fmt(8 * -beta / 7 / LN10, 4), 'y = e^(−8β/7)')
    + stat(ok ? 'holds' : 'fails: no green curve', '486² y e^(81(a+1)) ≤ 1/2') + stat(peier.length ? fmt(peier[0][1], 4) : '—', 'log₁₀ of the Peierls terms at n = 2');
}

// ---------------------------------------------------------------------------------------------- 4 · the four-period torus
const S_TOR = scene($('cv-torus'), {az: 0.7, el: 0.38, scale: 1.35});
let TSH = {i: true, j: false}, TTO = {i: true, j: false};
function drawTorus(){
  const n = +$('tn').value, M = +$('tm').value; $('tn-v').textContent = n; $('tm-v').textContent = M;
  const s = Math.min(+$('ts').value, n - 1); $('ts-v').textContent = s;
  const sc = 2 / Math.max(n, M), P = (i, j, t) => [(i - n / 2) * sc, (j - n / 2) * sc, (t - M / 2) * sc], items = [], mut = cssRGB('--muted');
  // the lattice frame
  [[0, 0], [n, 0], [0, n], [n, n]].forEach(([i, j]) => items.push({t: 'l', p: [P(i, j, 0), P(i, j, M)], c: mut, a: 0.5, w: 1}));
  [[0, 0], [n, 0], [0, M], [n, M]].forEach(([i, t]) => items.push({t: 'l', p: [P(i, 0, t), P(i, n, t)], c: mut, a: 0.5, w: 1}));
  [[0, 0], [n, 0], [0, M], [n, M]].forEach(([j, t]) => items.push({t: 'l', p: [P(0, j, t), P(n, j, t)], c: mut, a: 0.5, w: 1}));
  items.push({t: 'x', p: P(n + 0.6, 0, 0), s: 'i', c: cssRGB('--ink')}); items.push({t: 'x', p: P(0, n + 0.6, 0), s: 'j', c: cssRGB('--ink')}); items.push({t: 'x', p: P(0, 0, M + 0.6), s: 't', c: cssRGB('--ink')});
  // faces of the plane (i, t) at (i0, j0, t0): the square spanned by e_i, e_t; of the plane (j, t): spanned by e_j, e_t
  const faceIT = (i, j, t) => [P(i, j, t), P(i + 1, j, t), P(i + 1, j, t + 1), P(i, j, t + 1)], faceJT = (i, j, t) => [P(i, j, t), P(i, j + 1, t), P(i, j + 1, t + 1), P(i, j, t + 1)];
  const sheet = new Set(), torus = new Set(), sheetJ = new Set(), torusJ = new Set();
  if (TSH.i) for (let j = 0; j < n; j++) sheet.add([s, j, M - 1].join(','));           // xsheetZ t i s: plane (i, t), x_t = −1, x_i = s, every x_j
  if (TTO.i) for (let i = 0; i < n; i++) for (let t = 0; t < M; t++) torus.add([i, 0, t].join(','));   // xtorus (i, t) 0: plane (i, t) through 0
  if (TSH.j) for (let i = 0; i < n; i++) sheetJ.add([i, s, M - 1].join(','));
  if (TTO.j) for (let j = 0; j < n; j++) for (let t = 0; t < M; t++) torusJ.add([0, j, t].join(','));
  const both = [...sheet].filter(k => torus.has(k)), bothJ = [...sheetJ].filter(k => torusJ.has(k));
  torus.forEach(k => { const [i, j, t] = k.split(',').map(Number); quad(faceIT(i, j, t), both.includes(k) ? cssRGB('--ink') : RGB(1), both.includes(k) ? 0.9 : 0.3, 0.08).forEach(f => items.push(f)); });
  sheet.forEach(k => { if (both.includes(k)) return; const [i, j, t] = k.split(',').map(Number); quad(faceIT(i, j, t), RGB(2), 0.85, 0.08).forEach(f => items.push(f)); });
  torusJ.forEach(k => { const [i, j, t] = k.split(',').map(Number); quad(faceJT(i, j, t), bothJ.includes(k) ? cssRGB('--ink') : RGB(3), bothJ.includes(k) ? 0.9 : 0.3, 0.08).forEach(f => items.push(f)); });
  sheetJ.forEach(k => { if (bothJ.includes(k)) return; const [i, j, t] = k.split(',').map(Number); quad(faceJT(i, j, t), RGB(5), 0.85, 0.08).forEach(f => items.push(f)); });
  S_TOR.render(items);
  const V = n * n * n * M, cross = (A, B) => [...A].filter(k => B.has(k)).length;
  $('torus-counts').innerHTML = `<div class="tbl"><table><thead><tr><th>on (M; n, n, n), V = n³M = ${V}</th><th>count</th><th>Lean</th></tr></thead><tbody>
<tr><td>closed link fields</td><td class="n">2^${V + 3}</td><td><code>card_kerM</code></td></tr><tr><td>2-cycles</td><td class="n">2^${3 * V + 3}</td><td><code>card_kerT</code></td></tr>
<tr><td>2-cycles in each of the 8 sectors</td><td class="n">2^${3 * V}</td><td><code>card_sectorCycles</code></td></tr><tr><td>faces</td><td class="n">${6 * V}</td><td><code>|F| = 6 n³ M</code></td></tr>
<tr><td>the same at the period 2M</td><td class="n">2^${6 * V} per sector = (2^${3 * V})²</td><td><code>card_sector_double</code></td></tr></tbody></table></div>`;
  $('st-torus').innerHTML = stat(TSH.i && TTO.i ? String(cross(sheet, torus)) : '—', 'faces the sheet of (i, t) shares with the torus of (i, t): xtorus_dot_sheet says 1')
    + stat(TSH.j && TTO.i ? '0' : '—', 'sheet of (j, t) with the torus of (i, t): faces of different planes, none in common (i ≠ j)')
    + stat(TSH.j && TTO.j ? String(cross(sheetJ, torusJ)) : '—', 'sheet of (j, t) with the torus of (j, t): 1') + stat(String(n * 1), 'faces of a sheet drawn (n; n² in four dimensions)');
}
S_TOR.redraw = drawTorus;

// ---------------------------------------------------------------------------------------------- 5 · closed fields on three axes
const S_FLD = scene($('cv-field'), {az: 0.55, el: 0.42, scale: 1.5});
let FW = 'd1', FW_SEED = 11;
function fieldOf(n){   // a plaquette field on the 3-torus of side n: faces (x, p, q), p < q; d1 s or the co-torus of type (0, 1)
  const F = new Set(), S = [];
  if (FW === 'd1'){ SEED = FW_SEED; const k = 2 + Math.floor(rnd() * 3); for (let i = 0; i < k; i++) S.push([Math.floor(rnd() * n), Math.floor(rnd() * n), Math.floor(rnd() * n), Math.floor(rnd() * 3)]);
    const sset = new Set(S.map(l => l.join(','))), has = (x, nu) => sset.has([mod(x[0], n), mod(x[1], n), mod(x[2], n), nu].join(','));
    for (let a = 0; a < n; a++) for (let b = 0; b < n; b++) for (let c = 0; c < n; c++) for (let p = 0; p < 3; p++) for (let q = p + 1; q < 3; q++){ const x = [a, b, c], xp = x.slice(), xq = x.slice(); xp[p]++; xq[q]++;
      if ((has(x, p) ^ has(xp, q) ^ has(xq, p) ^ has(x, q))) F.add([a, b, c, p, q].join(',')); } }
  else for (let c = 0; c < n; c++) F.add([0, 0, c, 0, 1].join(','));   // cotorus (0, 1): faces of type (0, 1) with both of its coordinates 0
  return {F, S};
}
function drawField(){
  const n = +$('fwn').value; $('fwn-v').textContent = n;
  const {F, S} = fieldOf(n), sc = 2 / n, P = x => x.map(t => (t - n / 2) * sc), items = [], mut = cssRGB('--muted');
  [[0, 0], [n, 0], [0, n], [n, n]].forEach(([a, b]) => { items.push({t: 'l', p: [P([a, b, 0]), P([a, b, n])], c: mut, a: 0.45}); items.push({t: 'l', p: [P([a, 0, b]), P([a, n, b])], c: mut, a: 0.45}); items.push({t: 'l', p: [P([0, a, b]), P([n, a, b])], c: mut, a: 0.45}); });
  // the polymers: components of the support, two faces joined when they bound a common cube (the face (x, p, q) bounds the cubes at x and x − e_r)
  const faces = [...F], par = faces.map((_, i) => i), find = i => par[i] === i ? i : (par[i] = find(par[i])), byCube = new Map();
  faces.forEach((k, i) => { const [a, b, c, p, q] = k.split(',').map(Number), r = 3 - p - q, x = [a, b, c], y = x.slice(); y[r] = mod(y[r] - 1, n);
    [x, y].forEach(z => { const ck = z.join(','); if (byCube.has(ck)) par[find(i)] = find(byCube.get(ck)); else byCube.set(ck, i); }); });
  const roots = [...new Set(faces.map((_, i) => find(i)))], comp = new Map(roots.map((r0, j) => [r0, j]));
  faces.forEach((k, i) => { const [a, b, c, p, q] = k.split(',').map(Number), x = [a, b, c], v = (dp, dq) => { const y = x.slice(); y[p] += dp; y[q] += dq; return P(y); };
    quad([v(0, 0), v(1, 0), v(1, 1), v(0, 1)], FW === 'd1' ? RGB(1 + (comp.get(find(i)) % 6)) : RGB(2), 0.75, 0.06).forEach(f => items.push(f)); });
  const pieceClosed = roots.every(r0 => { const Fp = new Set(faces.filter((_, i) => find(i) === r0)); let bad = 0;
    for (let a = 0; a < n; a++) for (let b = 0; b < n; b++) for (let c = 0; c < n; c++){ const x = [a, b, c]; let v = 0; for (let p = 0; p < 3; p++) for (let q = p + 1; q < 3; q++){ const r = 3 - p - q, y = x.slice(); y[r] = mod(y[r] + 1, n); v ^= (Fp.has(x.concat([p, q]).join(',')) ? 1 : 0) ^ (Fp.has(y.concat([p, q]).join(',')) ? 1 : 0); } bad += v; }
    return bad === 0; });
  S.forEach(l => { const x = l.slice(0, 3), y = x.slice(); y[l[3]]++; items.push({t: 'l', p: [P(x), P(y)], c: cssRGB('--ink'), w: 3.2}); });
  S_FLD.render(items);
  // d2 ω on every cube: the six faces of the cube at x
  let bad = 0; for (let a = 0; a < n; a++) for (let b = 0; b < n; b++) for (let c = 0; c < n; c++){ const x = [a, b, c]; let v = 0;
    for (let p = 0; p < 3; p++) for (let q = p + 1; q < 3; q++){ const r = 3 - p - q, y = x.slice(); y[r] = mod(y[r] + 1, n); v ^= (F.has(x.concat([p, q]).join(',')) ? 1 : 0) ^ (F.has(y.concat([p, q]).join(',')) ? 1 : 0); } bad += v; }
  // the flux through the coordinate torus of type (0, 1) at x₂ = 0: the faces of type (0, 1) in the plane x₂ = 0
  let flux = 0; for (let a = 0; a < n; a++) for (let b = 0; b < n; b++) flux ^= F.has([a, b, 0, 0, 1].join(',')) ? 1 : 0;
  $('st-field').innerHTML = stat(String(F.size), 'faces of ω') + stat(roots.length + (pieceClosed ? ', each closed' : ', NOT each closed'), 'polymers (connected closed pieces)') + stat(bad ? 'NO (' + bad + ')' : 'yes', 'closed: d2 ω = 0 on every cube') + stat(String(flux), 'flux through the coordinate torus of type (0, 1)')
    + stat(FW === 'd1' ? (F.size < n ? 'fewer faces than the period: exact_of_wt_lt applies' : 'exact by construction (d1 s)') : n + ' faces, flux 1: not a coboundary', 'what the record says of it');
}
S_FLD.redraw = drawField;

// ---------------------------------------------------------------------------------------------- 5 · the covering T_2n → T_n (two axes)
function drawCover(){
  const k = +$('cvk').value, n = 7, bx = Math.min(+$('cvx').value, 2 * n - 1); $('cvk-v').textContent = k; $('cvx-v').textContent = bx;
  SEED = 5; const cells = [[0, 0]], has = new Set(['0,0']); while (cells.length < k){ const c = cells[Math.floor(rnd() * cells.length)], d = [[1, 0], [-1, 0], [0, 1], [0, -1]][Math.floor(rnd() * 4)], m = [c[0] + d[0], c[1] + d[1]]; if (Math.abs(m[0]) <= 1 && Math.abs(m[1]) <= 1 && !has.has(m.join(','))){ has.add(m.join(',')); cells.push(m); } }
  const W = 1100, H = 360, u = 20, g0 = [40, 30], g1 = [700, 100];
  let g = '';
  const grid = (o, N, lab) => { let s = ''; for (let i = 0; i <= N; i++){ s += `<line class="gridl" x1="${o[0] + i * u}" y1="${o[1]}" x2="${o[0] + i * u}" y2="${o[1] + N * u}"/><line class="gridl" x1="${o[0]}" y1="${o[1] + i * u}" x2="${o[0] + N * u}" y2="${o[1] + i * u}"/>`; }
    return s + `<rect x="${o[0]}" y="${o[1]}" width="${N * u}" height="${N * u}" fill="none" stroke="var(--ink)" stroke-width="1.4"/><text x="${o[0]}" y="${o[1] + N * u + 16}" class="ink">${lab}</text>`; };
  g += grid(g0, 2 * n, 'the torus of side 2n = ' + (2 * n)) + grid(g1, n, 'the torus of side n = ' + n);
  g += `<line x1="${g0[0] + n * u}" y1="${g0[1]}" x2="${g0[0] + n * u}" y2="${g0[1] + 2 * n * u}" stroke="var(--muted)" stroke-dasharray="4 3"/><line x1="${g0[0]}" y1="${g0[1] + n * u}" x2="${g0[0] + 2 * n * u}" y2="${g0[1] + n * u}" stroke="var(--muted)" stroke-dasharray="4 3"/>`;
  const by = 4; [[0, 0], [n, 0], [0, n], [n, n]].forEach((sh, si) => cells.forEach(c => { const X = mod(bx + c[0] + sh[0], 2 * n), Y = mod(by + c[1] + sh[1], 2 * n); g += `<rect x="${g0[0] + X * u + 2}" y="${g0[1] + Y * u + 2}" width="${u - 4}" height="${u - 4}" rx="2" fill="${si ? C(1) : C(2)}" fill-opacity="${si ? 0.35 : 0.8}"/>`; }));
  cells.forEach(c => { const X = mod(bx + c[0], n), Y = mod(by + c[1], n); g += `<rect x="${g1[0] + X * u + 2}" y="${g1[1] + Y * u + 2}" width="${u - 4}" height="${u - 4}" rx="2" fill="${C(2)}" fill-opacity="0.8"/>`; });
  const sx = g0[0] + (mod(bx, 2 * n) + 0.5) * u, sy = g0[1] + (by + 0.5) * u, tx = g1[0] + (mod(bx, n) + 0.5) * u, ty = g1[1] + (by + 0.5) * u;
  g += `<path d="M${sx},${sy}C${(sx + tx) / 2},${sy - 90} ${(sx + tx) / 2},${ty - 90} ${tx},${ty}" fill="none" stroke="${C(2)}" stroke-width="1.6" marker-end="url(#cm)"/><text x="${(sx + tx) / 2}" y="${Math.min(sy, ty) - 70}" text-anchor="middle" fill="${C(2)}">proj (coordinates mod n)</text>`;
  g = `<defs><marker id="cm" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto"><path d="M1 1L9 5L1 9" fill="none" stroke="context-stroke" stroke-width="1.6"/></marker></defs>` + g;
  const r = 1; g += `<text x="${g1[0]}" y="${g1[1] - 14}">a polymer within r = ${r} of its base: 2r + 4 = ${2 * r + 4} &lt; n = ${n}</text><text x="${g1[0]}" y="${g1[1] + n * u + 36}">four lifts above (orange: the one drawn down; blue: its translates by n)</text>`;
  $('cover-svg').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}" role="img" aria-label="The covering of the side-n torus by the side-2n torus">${g}</svg>`;
}

// ---------------------------------------------------------------------------------------------- 5 · the tails
function drawTail(){
  const beta = +$('tlb').value, a = +$('tla').value; $('tlb-v').textContent = beta; $('tla-v').textContent = fmt(a, 3);
  const ly = -8 * beta / 7 / LN10, lt = ly / 2, e81 = 81 * (a + 1) / LN10, tail = [], far = [];
  const gt = Math.pow(10, Math.log10(972) + lt + e81), okT = Math.log10(486 * 486) + lt + e81 <= Math.log10(0.5), gy = Math.pow(10, Math.log10(972) + ly + e81), okF = Math.log10(486 * 486) + ly + e81 <= Math.log10(0.5);
  for (let n = 5; n <= 40; n++){ if (okT) tail.push([n, Math.log10(2) + n * (ly - lt) + 4 * Math.log10(n) + Math.log10(gt) - Math.log10(1 - 4 * gt)]);
    const r = Math.floor((n - 5) / 2); if (okF && 2 * r + 4 < n) far.push([n, Math.log10(12) + 4 * Math.log10(n) + (-(a * (r + 1))) / LN10 + Math.log10(gy) - Math.log10(1 - 4 * gy)]); }
  const lo = Math.min(-5, ...tail.map(p => p[1]), ...far.map(p => p[1])) - 2;
  plot($('tail-plot'), {w: 1100, h: 280, x: {min: 5, max: 40, label: 'side n'}, y: {min: lo, max: 2, label: 'log₁₀ of the bound'}, series: [{pts: tail, line: true, color: C(1), r: 2.6}, {pts: far, line: true, color: C(3), r: 2.6}]});
  $('st-tail').innerHTML = stat('1e' + fmt(ly, 4), 'y = e^(−8β/7)') + stat(okT ? 'holds' : 'fails', 'readiness at t = √y: 486² t e^(81(a+1)) ≤ 1/2') + stat(okF ? 'holds' : 'fails', 'smallness at y: 486² y e^(81(a+1)) ≤ 1/2')
    + stat(tail.length ? fmt(tail[tail.length - 1][1], 5) : '—', 'log₁₀ epsTail at n = 40') + stat(far.length ? fmt(far[far.length - 1][1], 5) : '—', 'log₁₀ 12 n⁴ epsFar at n = 40');
}

// ---------------------------------------------------------------------------------------------- 6 · the time cover
function drawTC(){
  const r = +$('tcr').value, M = +$('tcm').value, n = 6; $('tcr-v').textContent = r; $('tcm-v').textContent = M;
  const W = 560, H = 430, u = 14, o2 = [40, 20], o1 = [330, 20 + M * u / 2];
  let g = '';
  const grid = (o, N, T, lab) => { let s = ''; for (let i = 0; i <= N; i++) s += `<line class="gridl" x1="${o[0] + i * u}" y1="${o[1]}" x2="${o[0] + i * u}" y2="${o[1] + T * u}"/>`; for (let t = 0; t <= T; t++) s += `<line class="gridl" x1="${o[0]}" y1="${o[1] + t * u}" x2="${o[0] + N * u}" y2="${o[1] + t * u}"/>`;
    return s + `<rect x="${o[0]}" y="${o[1]}" width="${N * u}" height="${T * u}" fill="none" stroke="var(--ink)" stroke-width="1.3"/><text x="${o[0]}" y="${o[1] + T * u + 16}" class="ink">${lab}</text>`; };
  g += grid(o2, n, 2 * M, 'time period 2M = ' + (2 * M)) + grid(o1, n, M, 'time period M = ' + M);
  g += `<line x1="${o2[0]}" y1="${o2[1] + M * u}" x2="${o2[0] + n * u}" y2="${o2[1] + M * u}" stroke="var(--muted)" stroke-dasharray="4 3"/>`;
  const t0 = 2, x0 = 2, near = [[0, 0], [1, 0], [1, 1], [0, Math.min(1, r)]].filter(c => c[1] <= r), farc = []; for (let t = 0; t <= r + 2; t++) farc.push([4, t]);
  const cellAt = (o, x, t, col, op) => `<rect x="${o[0] + x * u + 2}" y="${o[1] + t * u + 2}" width="${u - 4}" height="${u - 4}" rx="2" fill="${col}" fill-opacity="${op}"/>`;
  [0, M].forEach(sh => { near.forEach(c => { g += cellAt(o2, x0 + c[0], t0 + c[1] + sh, C(1), 0.75); }); farc.forEach(c => { g += cellAt(o2, c[0], (t0 + c[1] + sh) % (2 * M), C(2), 0.55); }); });
  near.forEach(c => { g += cellAt(o1, x0 + c[0], (t0 + c[1]) % M, C(1), 0.85); });
  g += `<rect x="${o2[0] + x0 * u}" y="${o2[1] + t0 * u}" width="${u}" height="${u}" fill="none" stroke="var(--ink)" stroke-width="2"/><rect x="${o1[0] + x0 * u}" y="${o1[1] + t0 * u}" width="${u}" height="${u}" fill="none" stroke="var(--ink)" stroke-width="2"/>`;
  g += `<rect x="${o2[0] - 6}" y="${o2[1] + (t0 - r) * u}" width="4" height="${(2 * r + 1) * u}" fill="${C(1)}"/><text x="${o1[0] + n * u + 12}" y="${o1[1] + 14}">the face (black)</text><text x="${o1[0] + n * u + 12}" y="${o1[1] + 30}" fill="${C(1)}">near: within r = ${r}</text><text x="${o1[0] + n * u + 12}" y="${o1[1] + 46}" fill="${C(2)}">far: ≥ r + 2 = ${r + 2} faces</text>`;
  $('tc-svg').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}" role="img" aria-label="The time cover of fibre two">${g}</svg>`;
}
function drawCD(){
  const beta = +$('cdb').value; $('cdb-v').textContent = beta;
  const lt = -4 * beta / 7 / LN10, ly = 2 * lt, e81 = 81 / LN10;
  const bud = (K, n) => 4 * Math.log10(n) + Math.log10(972 * K) + lt + e81 - Math.log10(1 - 4 * 972 * K * Math.pow(10, lt + e81));
  const eT = (K, n) => Math.log10(2) + n * (ly - lt) + bud(K, n);
  const first = [], all = [], en = [];
  for (let n = 5; n <= 40; n++){ const m = Math.floor((n - 5) / 2) + 2, f = m * (ly - lt) + log10sum([Math.log10(2) + bud(1, n), bud(2, n)]); first.push([n, f]); all.push([n, log10sum([f, Math.log10(2) + eT(1, n), eT(2, n)])]); en.push([n, -n / LN10]); }
  const lo = Math.min(...all.map(p => p[1])) - 20;
  plot($('cd-plot'), {w: 560, h: 290, x: {min: 5, max: 40, label: 'side n'}, y: {min: lo, max: 5, label: 'log₁₀'}, series: [{pts: en, line: true, color: C(2), r: 0}, {pts: first, line: true, color: C(1), r: 2}, {pts: all, line: true, color: C(4), r: 2, dash: true}]});
  const ok = Math.log10(486 * 486 * 2) + lt + e81 <= Math.log10(0.5);
  $('st-cd').innerHTML = stat(ok ? 'holds' : 'fails', 'readiness 2 · 486² t e^81 ≤ 1/2 at t = e^(−4β/7)') + stat(fmt(all[0][1], 6), 'log₁₀ of the bound at n = 5') + stat(fmt(-5 / LN10, 4), 'log₁₀ e^(−5)')
    + stat(all.every((p, i) => p[1] <= en[i][1]) ? 'yes' : 'no', 'the bound below e^(−n) for n = 5 … 40');
}

// ---------------------------------------------------------------------------------------------- 7 · one top against a top per sector
function drawSec(){
  const dl = +$('sd').value, r = +$('sr').value; $('sd-v').textContent = fmt(dl, 3); $('sr-v').textContent = fmt(r, 3);
  const W = 1100, H = 300, secs = []; for (let e = 0; e < 8; e++){ const top = e ? Math.exp(-dl * (1 + 0.37 * e)) : 1, lv = [top]; for (let k = 1; k <= 3; k++) lv.push(top * Math.pow(r, k) * (1 - 0.06 * e)); secs.push(lv); }
  const Y = v => H - 30 - v * (H - 70), cw = (W - 80) / 8;
  let g = `<line class="axis" x1="60" y1="${Y(0)}" x2="${W - 10}" y2="${Y(0)}"/><line class="hl" x1="60" y1="${Y(r)}" x2="${W - 10}" y2="${Y(r)}" stroke="${C(2)}"/><text x="64" y="${Y(r) - 5}" fill="${C(2)}" class="hl-t">r × the one top</text>`;
  secs.forEach((lv, e) => { const x0 = 70 + e * cw; g += `<text x="${x0 + cw / 2}" y="${H - 8}" text-anchor="middle">e = ${[e & 1, (e >> 1) & 1, (e >> 2) & 1].join('')}</text>`;
    g += `<line x1="${x0 + 10}" y1="${Y(lv[0] * r)}" x2="${x0 + cw - 10}" y2="${Y(lv[0] * r)}" stroke="${C(3)}" stroke-dasharray="3 3"/>`;
    lv.forEach((v, k) => { const bad = k === 0 ? (e > 0 && v > r) : v > r * 1 + 1e-12; g += `<line x1="${x0 + 14}" y1="${Y(v)}" x2="${x0 + cw - 14}" y2="${Y(v)}" stroke="${k === 0 ? (e === 0 ? 'var(--ink)' : C(4)) : C(1)}" stroke-width="${k === 0 ? 3 : 2}" data-tip="sector ${e}, level ${k}: ${fmt(v, 4)}${k === 0 ? ' (its top)' : ''}"/>`; }); });
  g += `<text x="64" y="20">each sector's levels (top thick), its own ratio line (green dashed), and the one top's ratio line (orange)</text>`;
  $('sec-svg').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}" role="img" aria-label="One top against a top per sector">${g}</svg>`;
  const others = secs.flatMap((lv, e) => e === 0 ? lv.slice(1) : lv), oneTop = Math.max(...others), perSector = Math.max(...secs.map(lv => Math.max(...lv.slice(1)) / lv[0]));
  $('st-sec').innerHTML = stat(fmt(oneTop, 4), 'largest level but the one top, over the one top: line A’s ratio') + stat(oneTop <= r ? 'holds' : 'fails', 'line A asks it below r') + stat(fmt(perSector, 4), 'largest level / its own sector’s top') + stat(perSector <= r + 1e-12 ? 'holds' : 'fails', 'the sector form asks this below r');
}

drawMap(); slider('deps', drawChain);
vacButtons(); drawVac(); slider('ank', drawAnimal); $('an-new').addEventListener('click', () => { AN_SEED = AN_SEED * 7 + 1; drawAnimal(); });
drawFano(); $('fx-clear').addEventListener('click', () => { FX = [0, 0, 0, 0, 0, 0]; FXT = -1; drawFano(); });
$('fx-time').addEventListener('click', () => { FXT = (FXT + 1) % 8; FX = [FXT & 1, (FXT >> 1) & 1, (FXT >> 2) & 1, 0, 0, 0]; drawFano(); });
['tkb', 'tka'].forEach(id => $(id).addEventListener('input', drawTK)); drawTK();
['tn', 'tm', 'ts'].forEach(id => $(id).addEventListener('input', drawTorus));
[['tsh-i', 'i', TSH], ['tsh-j', 'j', TSH], ['tto-i', 'i', TTO], ['tto-j', 'j', TTO]].forEach(([id, k, o]) => $(id).addEventListener('click', () => { o[k] = !o[k]; $(id).classList.toggle('on', o[k]); drawTorus(); })); drawTorus();
$('fw-btn').innerHTML = [['d1', 'd1 s'], ['co', 'the co-torus']].map(([k, l]) => `<button class="btn" data-k="${k}">${esc(l)}</button>`).join(' ');
$('fw-btn').querySelectorAll('button').forEach(b => b.addEventListener('click', () => { FW = b.dataset.k; drawField(); }));
$('fw-new').addEventListener('click', () => { FW = 'd1'; FW_SEED = FW_SEED * 5 + 3; drawField(); }); $('fwn').addEventListener('input', drawField); drawField();
['cvk', 'cvx'].forEach(id => $(id).addEventListener('input', drawCover)); drawCover();
['tlb', 'tla'].forEach(id => $(id).addEventListener('input', drawTail)); drawTail();
['tcr', 'tcm'].forEach(id => $(id).addEventListener('input', drawTC)); drawTC(); slider('cdb', drawCD);
['sd', 'sr'].forEach(id => $(id).addEventListener('input', drawSec)); drawSec();
addEventListener('resize', () => { drawVac(); drawTorus(); drawField(); });
'''

if __name__ == '__main__':
    main()
