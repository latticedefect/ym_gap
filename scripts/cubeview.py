#!/usr/bin/env python3
"""scripts/cubeview.py — write dag/viewer/cube.html: the cube route, as the Lean of 2026-11-19 to 2026-11-21 states it.

Tom, 2026-11-21: "can you update the ymviewer with the new stuff please the math".

Thirty-eight modules are drawn, none of them on another page: the mirrors and the split by parity (`ParitySwap`,
`OddFromEven`, `ThreeMirrors`), the 48 signed permutations and the chessboard (`DiagonalPositivity`, `CubeChessboard`,
`CubeSchwarz`, `CubeCluster`), the door from the cube-invariant gap and its landing on line A (`CubeGap`,
`GoldenCubeGap`, `MixedToSelected`, `GroundCube`, `CubeSector`, `CubeLattice`, `CubeBridge`), the route as a skeleton
(`CubeTransfer`, `CubeTransferQuad`, `CubeAction`, `CubeInvariance`, `CubePlaquettes`, `CubeChessSym`, `CubeSlab`,
`CubeOrbitSlab`, `CubeStem`, `CubeVacuum`, `CubeDefect`, `CubeSkeleton`) and the A₁g block with its rung
(`CubeTwistTrace`, `CubeA1g`, `CubeA1gBraid`, `CubeA1gDefect`, `CubeA1gFull`, `CubeA1gPointwise`, `CubeA1gLevels`,
`CubeA1gMixing`, `CubeA1gCount`, `CubeA1gFcc`, `CubeA1gTouch`, `CubeA1gTwistRatio`).

Every picture is computed in the browser (float64) from the formula of a named Lean statement, or is a model chosen
with sliders and called that: a picture, not a receipt and not a status. Every status is read from Lean's output through
scripts/viewlib.py. The two routes maps take their arrows from the theorems of the reading (a hypothesis headed by one
node and a conclusion headed by another; an `iff` between two nodes), the skeleton its arrows from the theorems'
dependencies; none is typed in. The FCC shell counts are read from scratch_lmfdb/ladder_lattices.json, and the Lean's own
counts (`fcc_shell_counts`, `fccOrbit_values`, `hammingCount_values`, `fccWeight_values`) from the conclusions in
dag/graph.jsonl, when this script runs. The PLAN.md rows and the "what is not here" passages are shown as written.
No library: HTML, CSS and JS inline. Run from the ym_gap folder with /usr/bin/python3 (standard library only).

A helper of this script that viewlib.py would want: `footer_here`, the standard footer with the number of `sorry`
theorems read from the reading (viewlib's footer still says one)."""
import json
import re

import viewlib as V

Y = 'YangMills.'
CS = 'CubeSkeleton.'

# the modules of this page, by section (every one has a place)
MODULES = [
    ('mirrors', ['ParitySwap', 'OddFromEven', 'ThreeMirrors']),
    ('chess', ['DiagonalPositivity', 'CubeChessboard', 'CubeSchwarz', 'CubeCluster']),
    ('door', ['CubeGap', 'GoldenCubeGap', 'MixedToSelected', 'GroundCube', 'CubeSector', 'CubeLattice', 'CubeBridge']),
    ('skeleton', ['CubeTransfer', 'CubeTransferQuad', 'CubeAction', 'CubeInvariance', 'CubePlaquettes', 'CubeChessSym',
                  'CubeSlab', 'CubeOrbitSlab', 'CubeStem', 'CubeVacuum', 'CubeDefect', 'CubeSkeleton']),
    ('a1g', ['CubeTwistTrace', 'CubeA1g', 'CubeA1gBraid', 'CubeA1gDefect', 'CubeA1gFull', 'CubeA1gPointwise',
             'CubeA1gLevels', 'CubeA1gMixing', 'CubeA1gCount', 'CubeA1gFcc', 'CubeA1gTouch', 'CubeA1gTwistRatio']),
]

# map A: the doors of the cube sectors (layout only; every status and every arrow is Lean's)
MAP_A = [
    (Y + 'ParitySwap.SectorLossContraction', 90, 70, 'the open statement, by parity'),
    (Y + 'WordLossContraction', 90, 250, 'the sorry of R1'),
    (Y + 'OneScaleGap', 90, 430, 'the gap of the mixed theory'),
    (Y + 'OddFromEven.SelectedEvenGap', 285, 70, 'even under one mirror'),
    (Y + 'MixedToSelected.SelectedGapRead', 285, 250, 'the whole selected phase'),
    (Y + 'CubeLattice.LatticeCubeGap', 285, 430, 'lattice, 48 images of tests'),
    (Y + 'ThreeMirrors.SelectedFullEvenGap', 480, 70, 'fixed by the three mirrors'),
    (Y + 'CubeSector.MixedCubeGap', 480, 430, 'mixed, cube-fixed vectors'),
    (Y + 'CubeGap.SelectedCubeGap', 675, 160, 'selected, A₁g sector'),
    (Y + 'GoldenCubeGap.GoldenSelectedCubeGap', 675, 340, 'the same, on a golden rung'),
    (Y + 'CubeBridge.FamilyCubeSliceGap', 675, 520, 'ratio on labelled states'),
    (Y + 'CubeTransfer.FamilyCubeTransferGap', 675, 610, 'ratio on the top\'s block'),
    (Y + 'MixedToSelected.SelectedCubeGapRead', 870, 250, 'A₁g, families with a reader'),
    (Y + 'JointExistenceWithGap', 1050, 340, 'the terminal'),
    (Y + 'ConnectedStart.JointExistenceWithGapConnected', 1050, 560, 'the terminal, connected groups'),
]
# map B: the doors into the A₁g rung
MAP_B = [
    (Y + 'CubeSkeleton.A1gFccAt', 105, 60, 'FCC orbits count ZA'),
    (Y + 'CubeSkeleton.A1gHammingAt', 105, 150, 'Hamming counts ZA'),
    (Y + 'MixingExponent.PinnedMixingAt', 105, 300, 'line A\'s per-group mixing'),
    (Y + 'MixingExponent.MixingByGroup', 105, 390, 'line A\'s mixing, every group'),
    (Y + 'MixingExponent.MixingLengthAt', 105, 480, 'the mixing length'),
    (Y + 'CubeSkeleton.CutoffCarry', 105, 590, 'carry along the cutoffs'),
    (Y + 'CubeSkeleton.VolumeCarry', 105, 680, 'carry along the volumes'),
    (Y + 'CubeSkeleton.A1gEnumeratorAt', 335, 105, 'a code counts ZA'),
    (Y + 'CubeSkeleton.A1gTimeMixingAt', 335, 300, 'A₁g time mixing'),
    (Y + 'CubeSkeleton.RungAt', 335, 635, 'the rung at one lattice'),
    (Y + 'ProofPath.WeakAboveCuspAt', 335, 470, 'ProofPath Part II, G'),
    ('thm:' + Y + 'ProofPath.weakAboveCusp_connected', 335, 545, ''),
    (Y + 'CubeSkeleton.A1gDominatedAt', 575, 60, 'ZA dominated at distance d'),
    (Y + 'CubeSkeleton.A1gLadderAt', 575, 170, 'on the braid ladder'),
    (Y + 'CubeSkeleton.A1gTouchAt', 575, 260, 'the touch angle grows'),
    (Y + 'CubeSkeleton.A1gReadsE8At', 575, 410, 'reads the E₈ pair'),
    (Y + 'ErgoStiffness.A1gStiffRungsAt', 575, 500, 'stiffness down the E₈ rungs'),
    ('thm:' + Y + 'CubeSkeleton.a1gRung_connected', 830, 560, ''),
    (Y + 'CubeSkeleton.A1gRungAt', 830, 330, 'the open step S6'),
]

# the skeleton: its named steps, each a group of theorems (the arrows between groups are the theorems' dependencies)
SKEL = [
    ('S1', 'the cube acts on a slice', 'CubeAction', 120, 70,
     ['leafMove_one', 'leafMove_mul', 'leafMove_continuous', 'leafMove_measurePreserving', 'cubeSmul_one',
      'cubeSmul_mul', 'cubeSmul_continuous', 'cubeSmul_measurePreserving']),
    ('S2', 'their heat is cube-invariant', 'CubeInvariance, CubePlaquettes', 120, 330,
     ['potential_cubeSmul', 'transition_cubeSmul', 'heat_of_invariant', 'heat_cubeAct']),
    ('S3a', 'the orbit slab\'s symbol is invariant', 'CubeStem, CubeOrbitSlab, CubeSlab', 365, 70,
     ['stem_moveTest_of', 'stem_moveTest', 'orbitComb_invariant', 'orbitSlab_symbol', 'pulse_invariant',
      'orbitSlab_invariant']),
    ('S3b', 'the symmetrised quadrature learns', 'CubeTransferQuad, CubeChessSym, CubeTwistTrace', 365, 300,
     ['symMat_learns', 'symMat_twist_tendsto', 'symHeat_avg_tendsto', 'adapted_cubeRecast']),
    ('S4', 'the vacuum is in the fixed block', 'CubeVacuum', 365, 480, ['vacuum_fixed', 'top_fixed']),
    ('S3', 'a cube-adapted form exists', 'CubeSkeleton', 610, 110, ['cubeChess_exists']),
    ('S6', 'the A₁g rung, and the ratio from it', 'CubeA1g, CubeSkeleton', 610, 300,
     ['blockTrace_tendsto', 'ratio_of_traces', 'a1gRatio_of_rung', 'a1gRung_connected', 'a1gRatio_connected']),
    ('S5', 'the period defect vanishes', 'CubeSkeleton, CubeDefect', 610, 500,
     ['periodDefect_connected', 'periodDefect_of_blockStartAt']),
    ('as', 'the assembly', 'CubeSkeleton', 855, 200,
     ['cubeTransferGapFamily_of_steps', 'cubeTransferGapAt_of_steps', 'jointExistenceWithGapConnected_of_cube']),
    ('w', 'the words', 'CubeSkeleton', 855, 430, ['word_bound_half', 'word_bound_unit', 'decay_rate']),
]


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


LIMITS = ('What is not here', 'What it does not', 'Not here', 'What is open', 'What this settles',
          'What it is, and what is not', 'What the tick gives', 'What it means', 'Why connected groups')


def limits_of(module):
    """The passages of a module docstring that say what it does not do, as written; for a module that has only
    'What it is', that passage (it says what the module is not)."""
    secs = V.module_doc(module)
    out = [d for d in secs if d['plain'].startswith(LIMITS)]
    if not out:
        out = [d for d in secs if d['plain'] == 'What it is']
    return out


def doc_part(module, starts):
    for d in V.module_doc(module):
        if d['plain'].startswith(starts):
            return f'<details class="wr"><summary><code>YMGap/{module}.lean</code>: {d["h"]}</summary>{d["html"]}</details>'
    return f'<p class="note">No section "{starts}" in the docstring of YMGap/{module}.lean.</p>'


def title_of(doc):
    m = re.match(r'\s*\*\*(.+?)\*\*', doc or '')
    return m.group(1) if m else ''


def stmt_list(items):
    """Lean names with their status, each with one line of the module's own words."""
    return ('<div class="card lean">' + ''.join(
        f'<div class="ctx">{V.stmt(n)}' + (f'<div class="say">{V.inline(s)}</div>' if s else '') + '</div>'
        for n, s in items) + '</div>')


def routes_map(spec):
    """Nodes with their Lean status; edges from the theorems of the reading: a hypothesis headed by one node and the
    conclusion headed by another (solid), an `iff` between two nodes (both ways), a node's statement naming another
    (dashed). A node 'thm:<name>' is a theorem: its arrow goes to the node its conclusion is headed by."""
    L = V.lean()
    names = [n for n, *_ in spec if not n.startswith('thm:')]
    nodes = []
    for n, x, y, sub in spec:
        if n.startswith('thm:'):
            t = n[4:]
            kind, lab, cls = V.status_of(t)
            nodes.append(dict(n=t, s=V.short(t), x=x, y=y, sub='theorem', st=lab, doc='', thm=True,
                              href='index.html#/node/' + t))
            continue
        kind, lab, cls = V.status_of(n)
        doc = L['S'][n]['doc'] if n in L['S'] else ''
        nodes.append(dict(n=n, s=V.short(n), x=x, y=y, sub=sub, st=lab, doc=title_of(doc), thm=False,
                          href='index.html#/stmt/' + n))
    pairs, iffs = {}, {}
    for t in L['T'].values():
        b = t['concl_head']
        if b in names:
            for a in t['hyp_stmts']:
                if a in names and a != b:
                    pairs.setdefault((a, b), []).append(t)
        if t['iff'] and t['iff_left'] in names and t['iff_right'] in names and t['iff_left'] != t['iff_right']:
            iffs.setdefault((t['iff_left'], t['iff_right']), []).append(t)
    edges = []
    for (a, b), ts in sorted(pairs.items()):
        st = 'from the sorry' if any(t['reaches_sorry'] for t in ts) else 'proved'
        edges.append(dict(a=a, b=b, kind='thm', door=b == V.TERMINAL, st=st, by=[V.short(t['name']) for t in ts][:4]))
    for (a, b), ts in sorted(iffs.items()):
        st = 'from the sorry' if any(t['reaches_sorry'] for t in ts) else 'proved'
        edges.append(dict(a=a, b=b, kind='iff', door=False, st=st, by=[V.short(t['name']) for t in ts][:4]))
    for nd in nodes:
        if nd['thm']:
            b = L['T'][nd['n']]['concl_head']
            if b in names:
                edges.append(dict(a=nd['n'], b=b, kind='sorry' if L['T'][nd['n']]['sorry'] else 'thm', door=False,
                                  st=nd['st'], by=[nd['s']]))
    for b in names:
        val = L['S'][b]['value'] if b in L['S'] else ''
        for a in names:
            if a != b and re.search(r'(?<![\w.])' + re.escape(a) + r'(?![\w.])', val) and (a, b) not in pairs:
                edges.append(dict(a=a, b=b, kind='in', door=False, st='', by=[]))
    return nodes, edges


def skeleton():
    """The steps of CubeSkeleton as groups of theorems with their Lean status; an arrow between two groups when a
    theorem of the second uses one of the first (through dependencies that pass through no other drawn theorem)."""
    L = V.lean()
    T = L['T']
    groups, owner = [], {}
    for gid, title, mods, x, y, items in SKEL:
        its = []
        for it in items:
            full = V.resolve(CS + it)
            if full is None or full not in T:
                its.append(dict(n=CS + it, s=it, st='not in the Lean reading'))
                continue
            owner[full] = gid
            kind, lab, cls = V.status_of(full)
            its.append(dict(n=full, s=it, st=lab, mod=T[full]['module'][len('YMGap.'):]))
        groups.append(dict(id=gid, title=title, mods=mods, x=x, y=y, items=its))
    S = set(owner)
    edges = set()
    for b in S:
        seen, stack = set(), list(T[b]['deps'])
        while stack:
            x = stack.pop()
            if x in seen:
                continue
            seen.add(x)
            if x in S and x != b:
                if owner[x] != owner[b]:
                    edges.add((owner[x], owner[b]))
                continue
            if x in T:
                stack += T[x]['deps']
    return groups, sorted(edges)


def lean_list(name, pattern):
    """A list of integers in the conclusion of a theorem of the reading (the Lean's own numbers)."""
    t = V.lean()['T'].get(V.resolve(name) or '', None)
    if not t:
        return None
    m = re.search(pattern, t['concl'], re.S)
    return [int(v) for v in re.findall(r'\d+', m.group(1))] if m else None


def lean_counts(name, fn):
    """The pairs `fn k = v` of a conjunction in the conclusion of a theorem of the reading."""
    t = V.lean()['T'].get(V.resolve(name) or '', None)
    if not t:
        return None
    return {int(k): int(v) for k, v in re.findall(re.escape(fn) + r'\s+(\d+)\s*=\s*(\d+)', t['concl'])}


def lmfdb_fcc():
    try:
        with open(V.P('scratch_lmfdb', 'ladder_lattices.json'), encoding='utf-8') as f:
            d = json.load(f)
        for r in d['rows']:
            if r.get('label') == '3.3.4.01.6e.1':
                return dict(theta=[int(v) for v in (r['theta_norm_0_to_16'] if isinstance(r['theta_norm_0_to_16'], list) else json.loads(r['theta_norm_0_to_16']))], aut=int(r['aut_size']), label=r['label'],
                            what=r.get('what', ''), source=d.get('source', ''))
    except (OSError, ValueError, KeyError):
        pass
    return None


def footer_here(extra=''):
    """viewlib's footer with the number of `sorry` theorems as the reading has it."""
    L = V.lean()
    sor = sorted(V.short(n) for n, t in L['T'].items() if t['sorry'])
    absent = ', '.join(m[len('YMGap.'):] for m in L['absent']) or 'none'
    return (f'{extra} Every status on this page is read from <code>dag/graph.jsonl</code> and '
            f'<code>dag/statements.jsonl</code>, written by <code>scripts/graph.py</code> from the compiled project on '
            f'{L["read_on"]}: {len(L["T"])} theorems, {len(L["S"])} statements, {len(L["doors"])} doors, '
            f'{len(sor)} theorems proved by <code>sorry</code> ({", ".join("<code>" + s + "</code>" for s in sor)}), all '
            f'in files the default target does not import. Modules of <code>YMGap/</code> on disk with no theorem in that '
            f'reading: {absent}. The terminal <code>{V.short(V.TERMINAL)}</code> is proved only from a <code>sorry</code>; '
            f'nothing here says the gap is proved. Regenerate: <code>python3 scripts/graph.py</code>, then this page\'s '
            f'script.')


def module_index():
    L = V.lean()
    rows = []
    for sec, mods in MODULES:
        for m in mods:
            names = L['by_module'].get('YMGap.' + m, [])
            ns = sum(1 for s in L['S'].values() if s['module'] == 'YMGap.' + m)
            sor = [V.short(n) for n in names if L['T'][n]['sorry']]
            frm = sum(1 for n in names if L['T'][n]['reaches_sorry'] and not L['T'][n]['sorry'])
            rows.append(f'<tr><td><code>{m}</code></td><td>{V.inline(V.module_title(m))}</td>'
                        f'<td><a href="#{sec}">{sec}</a></td><td class="n">{len(names)}</td><td class="n">{ns}</td>'
                        f'<td class="n">{frm}</td><td>{", ".join("<code>" + s + "</code>" for s in sor) or "none"}</td></tr>')
    return ('<div class="tbl"><table><thead><tr><th>module</th><th>its title, as written</th><th>section</th>'
            '<th>theorems</th><th>statements</th><th>from a sorry</th><th>sorry</th></tr></thead><tbody>'
            + ''.join(rows) + '</tbody></table></div>')


def main():
    L = V.lean()
    T = L['T']
    nodesA, edgesA = routes_map(MAP_A)
    nodesB, edgesB = routes_map(MAP_B)
    groups, gedges = skeleton()
    fcc = lmfdb_fcc()
    lean_nums = dict(
        shells=lean_list(CS + 'fcc_shell_counts', r'=\s*\[([\d,\s]+)\]'),
        orbits=lean_list(CS + 'fccOrbit_values', r'=\s*\[([\d,\s]+)\]'),
        hamming=lean_counts(CS + 'hammingCount_values', 'hammingCount'),
        fccw=lean_counts(CS + 'fccWeight_values', 'fccWeightCount'),
        eighteen=lean_list(CS + 'fcc_shell_eighteen', r'length\s*=\s*(\d+)'),
    )
    mods_all = [m for _, ms in MODULES for m in ms]
    n_thm = sum(len(L['by_module'].get('YMGap.' + m, [])) for m in mods_all)
    n_st = sum(1 for s in L['S'].values() if s['module'][len('YMGap.'):] in mods_all)
    sor = [n for m in mods_all for n in L['by_module'].get('YMGap.' + m, []) if T[n]['sorry']]
    frm = [n for m in mods_all for n in L['by_module'].get('YMGap.' + m, []) if T[n]['reaches_sorry'] and not T[n]['sorry']]

    body = []
    # -------------------------------------------------------------------------------------------------- the top
    body.append(f'''<section id="top">
<h2>The cube route</h2>
<p class="lede">The open statement of the project asks one step of their transfer to contract every state off the vacuum.
The cube route asks it on one sector only. A spatial mirror commutes with the transfer, so every state splits into an even
and an odd part; three mirrors split it into eight parts; the 48 signed permutations of the spatial cube split it into ten
representations. The route proves, in Lean, that a contraction on the one representation that holds the vacuum, the
cube-fixed sector <code>A₁g</code> (where the lightest scalar glueball sits), already gives every word of the selected phase
a decay, at the rate divided by 48. Then it writes that sector on their lattice, builds the cube acting on their slice
space, and reduces what is left to two named steps: line A's thermal input and one inequality on the cube-twisted partition
functions <code>ZA</code>. Both are open: each is a theorem proved by <code>sorry</code> in <code>YMGap/CubeSkeleton.lean</code>, a
file nothing imports.</p>
<div class="open-note"><b>What this page does not say.</b> The route ends in {V.stmt('CubeSkeleton.jointExistenceWithGapConnected_of_cube')},
whose conclusion is {V.stmt('ConnectedStart.JointExistenceWithGapConnected')} (the terminal at every simple <b>connected</b> group, not
<code>JointExistenceWithGap</code>), and it is proved from the two <code>sorry</code>s {V.stmt('CubeSkeleton.periodDefect_connected')} and
{V.stmt('CubeSkeleton.a1gRung_connected')}. The other doors on this page each take an open input. Nothing here proves the gap.</div>
<div class="stats">
<div class="stat"><b>{len(mods_all)}</b><span>modules drawn here</span></div>
<div class="stat"><b>{n_thm}</b><span>their theorems in the reading</span></div>
<div class="stat"><b>{n_st}</b><span>their statements</span></div>
<div class="stat"><b>{len(sor)}</b><span>proved by sorry: {", ".join(V.short(n).split(".")[-1] for n in sor)}</span></div>
<div class="stat"><b>{len(frm)}</b><span>proved from a sorry</span></div>
</div>
<p class="note">The sections: <a href="#mirrors">1 · the mirrors</a>, <a href="#chess">2 · the 48 and the chessboard</a>,
<a href="#door">3 · the cube-fixed gap is a door</a>, <a href="#skeleton">4 · the skeleton</a>, <a href="#a1g">5 · the A₁g block
and its rung</a>, <a href="#path">6 · ProofPath's S6</a>, <a href="#plan">7 · the plan's rows</a>, <a href="#modules">8 · every
module</a>, <a href="#not">what is not here</a>. The Kerr reading of a pair of eigenvalues is on <a href="kerr.html">kerr.html</a>;
the codes on <a href="code.html">code.html</a>.</p>
</section>''')

    # ---------------------------------------------------------------------------------------------- 1 · mirrors
    body.append(f'''<section id="mirrors">
<h2>1 · The mirrors split the open statement by parity</h2>
<p class="lede">A mirror of one spatial axis fixes the time axis, so it commutes with the time reflection that defines
their inner product and with the time shift: it acts on the chamber as a unitary that commutes with the transfer and fixes the
vacuum ({V.stmt('ParitySwap.rep_E')}, {V.stmt('ParitySwap.rep_omega')}). The loss of a state at every step is the loss of its
even part plus the loss of its odd part ({V.stmt('ParitySwap.loss_even_add_odd')}), so the open statement can be asked sector by
sector ({V.stmt('ParitySwap.wordLossContraction_of_sectors')}); that is a door, not a weaker statement. What makes it a reduction is
<code>OddFromEven</code>: an odd piece, doubled across a <b>second</b> mirror <code>c</code>, is even, and reflection positivity in the
direction <code>c</code> bounds the odd piece by the square root of its double. "The square of an odd thing is even."</p>
<div class="chart"><h4>The cube group on one time slice: its mirrors, its diagonal planes, and an element acting</h4>
<div class="cap">One time slice of a torus of side 5, drawn with the symmetric lift (coordinates −2 … 2). The 48 elements are the signed
permutations that fix the time axis without flipping it (<code>ParitySwap.Spatial</code>, <code>CubeSkeleton.cubeGroup</code>): axis
<code>j</code> goes to axis <code>π(j)</code>, reversed when <code>j</code> is flipped. The three coordinate mirrors are the elements with no permutation
and one flip (<code>ParitySwap.swap</code>); the diagonal plane <code>x₀ = x₁</code> is the wall of <code>DiagonalPositivity</code>, and its images under the
group are the six planes <code>x_a = ±x_b</code> (<code>reflectAcross</code>). Choose an element and an object: a word near <code>a·(3, 2, 1)</code>
(<code>CubeSchwarz.NearPt</code>, <code>a = 0.6</code>), a link (<code>CubeAction</code>: the moved configuration reads the image link, inverted on a
flipped direction, <code>pull_slice</code>), or a plaquette with its orientation (<code>CubePlaquettes</code>: the moved face has the price of the
original, <code>potential_cubeSmul</code>). Drag to turn.</div>
<div class="controls"><span>axes 0, 1, 2 go to</span><span id="permb"></span></div>
<div class="controls"><span>flip</span><span id="flipb"></span><span>object</span><span id="objb"></span><span>direction</span><span id="dirb"></span></div>
<div class="controls"><button class="btn on" id="tg-mir">coordinate mirrors</button><button class="btn on" id="tg-diag">x₀ = x₁</button>
<button class="btn" id="tg-diag6">all six diagonal planes</button><button class="btn" id="tg-all">all 48 images</button>
<button class="btn" id="g-next">next element of the 48</button></div>
<canvas id="cvG" style="display:block;width:100%;max-width:760px;touch-action:none;cursor:grab;border-radius:8px" role="img" aria-label="The cube group on one time slice"></canvas>
<div id="g-text" class="eq"></div></div>
<div class="grid2">
<div class="chart"><h4>Doubling across the mirror c</h4><div class="cap">The plane (axis <code>c</code>, time). A word <code>u</code> in
<code>t > 0, c > 0</code> and its mirror image across <code>c = 0</code>, reflected and conjugated: the doubled vector
<code>v = Σ f̄ᵢ fⱼ (θ_c wᵢ, wⱼ)</code>. Then <code>|⟪u, e^(−sH) u⟫|² ≤ ⟪v, e^(−sH) v⟫</code> (<code>norm_inner_le_quadVec</code>). Moving the
word by <code>a</code> along <code>c</code> moves the copies apart; the vacuum part of <code>v</code> is <code>‖e^(−aH) ũ‖²</code>, which tends
to 0 with a unique vacuum.</div>
<div class="controls"><div class="ctl"><label>distance moved along c, a = <b id="dav"></b></label><input type="range" id="da" min="0" max="6" step="0.1" value="1.5"></div></div>
<div id="dbl"></div></div>
<div class="chart"><h4>All three mirrors: the eight sectors and the cut of a word</h4><div class="cap">A sector is a sign under each of the
three mirrors (axis 0, 1, 2). <code>ThreeMirrors</code> cuts a word placed in <code>x₀ > 0, x₁ > 0</code> as
<code>z = Z₃ + P₀⁺U + P₂⁻P₀⁺z + P₂⁺P₀⁻z + P₂⁻P₀⁻z</code>, <code>U = P₁⁻P₂⁺z</code>. Each colour is one piece; click a sector.</div>
<div id="oct"></div><div id="oct-text" class="eq"></div></div>
</div>
{stmt_list([
        ('OddFromEven.norm_inner_le_quadVec', 'the doubling inequality: the correlation squared is at most the correlation of the double.'),
        ('OddFromEven.pairVec_odd_even', 'for `u` the odd part of a word under the mirror `b`, the double `v` is fixed by `b`.'),
        ('OddFromEven.odd_bound', 'in a chamber with a unique vacuum, the even gap with `κ` gives the odd sector `√κ` per step.'),
        ('OddFromEven.jointExistenceWithGap_of_selectedEvenGap', 'the door from the even sector of the selected phase (row R1ᵉ).'),
        ('ThreeMirrors.pairVec_even_self', 'the mirror `c` fixes the double of a self-conjugate family; every combination is `Re + i Im` of two.'),
        ('ThreeMirrors.word_bound', 'the gap of the fully even sector gives every placed word the bound `|⟪Ω, z⟫|² + κᴺ K`.'),
        ('ThreeMirrors.jointExistenceWithGap_of_selectedFullEvenGap', 'the door from the fully even sector (row R1ᵉ³).'),
        ('ThreeMirrors.selectedFullEvenGap_of_selectedEvenGap', 'its input is weaker than the input of `OddFromEven`.'),
    ])}
{V.lean_card(['ParitySwap.loss_even_add_odd', 'OddFromEven.odd_bound', 'ThreeMirrors.word_bound'], 'The split and the two bounds')}
</section>''')

    # ---------------------------------------------------------------------------------------------- 2 · chessboard
    body.append(f'''<section id="chess">
<h2>2 · The 48 signed permutations and the chessboard</h2>
<p class="lede">Doubling one plane at a time keeps the number of copies a power of two, and 48 is not one, so the cube-fixed
sector needs a configuration symmetric under all 48 at once. That is the chessboard estimate of Fröhlich–Israel–Lieb–Simon:
the Schwarz inequality across a wall with copies on both sides, and a maximum. Three walls are enough, <code>x₂ = 0</code>,
<code>x₀ = x₁</code>, <code>x₁ = x₂</code>, the walls of the chamber <code>x₀ > x₁ > x₂ > 0</code>. Positivity across <code>x₂ = 0</code> is
their axiom turned by an axis swap; across the diagonal <code>x₀ = x₁</code> it comes from a half-step turn
({V.stmt('DiagonalPositivity.kturn_comm')}, {V.stmt('DiagonalPositivity.selected_diagonalRP')}): the 45° turn of the plane of the
axes 0 and 1, which carries the side <code>x₀ > x₁</code> to positive time and moves nothing backward in time. The 48 chambers tile the
cube's surface in triangles, black and white like a chessboard: the colour is the parity of a chamber, the number of the nine
planes between it and the fundamental chamber, modulo 2 ({V.stmt('CubeChessboard.parity_reflC')}).</p>
<div class="grid2">
<div class="chart"><h4>The chessboard: the 48 chambers and the 48 copies of a word</h4><div class="cap">Each triangle is one chamber
<code>g C₀</code>, with corners <code>g·(1,0,0)</code>, <code>g·(1,1,0)</code>, <code>g·(1,1,1)</code> on the cube; dark and light are the two parities
(<code>CubeChessboard.parity</code>, recomputed from the nine positive roots). On each lies the copy of the word of section 1
(<code>CubeChessboard.copy</code>): moved by <code>g</code>, and in an odd chamber also reversed and conjugated (drawn hollow; the large dot is the
word's first token). The fundamental chamber <code>x₀ > x₁ > x₂ > 0</code> is outlined. Click a chamber, then fold it: the folds across
<code>x₁ = x₂</code>, <code>x₀ = x₁</code>, <code>x₂ = 0</code>, three rounds, carry every chamber to the fundamental one (<code>comp_walls</code>, checked by the
kernel over the 48; recomputed here). Drag to turn.</div>
<div class="controls"><button class="btn" id="fold1">fold once</button><button class="btn" id="foldall">fold to the end</button>
<button class="btn" id="foldreset">back</button></div>
<canvas id="cvC" style="display:block;width:100%;touch-action:none;cursor:grab;border-radius:8px" role="img" aria-label="The 48 chambers and copies"></canvas>
<div class="stats" id="st48"></div><div id="foldtxt" class="eq"></div></div>
<div class="chart"><h4>The 48 copies put in time order</h4><div class="cap">To cluster the 48 copies, <code>CubeCluster</code> turns the
direction <code>(2, 14, 23)/27</code> of space into time (<code>2² + 14² + 23² = 27²</code>, so the turn <code>qturn</code> is rational). The copy in
the chamber <code>g C₀</code> then sits at the time <code>a·hZ(g)/27</code>, <code>hZ(g) = (2, 14, 23)·g(3, 2, 1)</code>. The 48 heights are
distinct integers (<code>hZ_inj</code>, by the kernel; recomputed here), so consecutive groups are at least <code>a/27</code> apart, and their
slab operators cluster them: the expectation of the configuration tends to the product of the 48 expectations as <code>a → ∞</code>.</div>
<div id="hz"></div><div class="stats" id="st-hz"></div>
<h4 style="margin-top:14px">The half-step turn across the diagonal</h4><div class="cap"><code>kturn</code> sends
<code>x ↦ (−x₃, (x₀ + x₁)/√2, x₂, (x₀ − x₁)/√2)</code>: the new time is <code>(x₀ − x₁)/√2</code>, positive exactly on the side <code>x₀ > x₁</code>,
and the mirror across the diagonal becomes the time mirror (<code>kturn_comm</code>). Drag the slider to move a point of a word.</div>
<div class="controls"><div class="ctl"><label>angle of the point in the plane (x₀, x₁) <b id="ktv"></b></label><input type="range" id="kta" min="-180" max="180" step="1" value="20"></div></div>
<div id="kt"></div></div>
</div>
<p class="eq">chessboard:   z(B)^48 ≤ c^(count B),  so with one marked chamber  z⁴⁸ ≤ c
for a word near a·(3, 2, 1):   |⟪z, e^(−τH) z⟫|⁴⁸ ≤ |⟪v, e^(−τH) v⟫|,   v the vector of its 48 copies</p>
{stmt_list([
        ('CubeChessboard.chessboard', 'the abstract estimate over any walls whose positive folds carry every chamber to one.'),
        ('CubeChessboard.comp_walls', 'three rounds of the three folds reach the fundamental chamber (kernel, over the 48).'),
        ('CubeChessboard.card_cube', 'the cube group of their signed permutations fixing time has 48 elements.'),
        ('CubeChessboard.tilde_copy', 'a wall’s reflection carries the copy in `g C₀` to the copy in the reflected chamber, as words.'),
        ('DiagonalPositivity.selected_diagonalRP_moved', 'positivity across every plane `g(x₀ = x₁)`: the six planes `x_a = ±x_b`.'),
        ('CubeSchwarz.chamber_eq', 'copies in different chambers do not meet.'),
        ('CubeSchwarz.schwarz_marking', 'the Schwarz inequality for every marking of the chambers.'),
        ('CubeSchwarz.selected_corr_chessboard', 'the chessboard for the time pair of a word of their selected phase, every family.'),
        ('CubeCluster.hZ_inj', 'the 48 heights are distinct (kernel).'),
        ('CubeCluster.cube_cluster', 'the expectation of the 48 moved groups tends to the product of their expectations.'),
    ])}
{V.lean_card(['CubeChessboard.chessboard', 'CubeSchwarz.selected_corr_chessboard', 'CubeCluster.cube_cluster'], 'The chessboard and the clustering')}
</section>''')

    # ------------------------------------------------------------------------------------------- 3 · the door
    body.append(f'''<section id="door">
<h2>3 · The cube-fixed gap is a door to the terminal</h2>
<p class="lede">Take a real word (every token its own conjugate) near <code>a·(3, 2, 1)</code>. Its 48 copies are permuted by every cube
move, so their vector <code>v_a</code> is cube-fixed ({V.stmt('CubeGap.cubeFixed_confP')}). A contraction <code>κ</code> of the cube-fixed sector
bounds <code>v_a</code>; the chessboard gives the word the 48th root; as <code>a → ∞</code> the clustering removes the copies. The result is
<code>X − c₀ ≤ (κ^(1/24))ᴺ M^(1/48)</code> for <code>X = ‖e^(−NℓH) w‖²</code> ({V.stmt('CubeGap.real_bound')}), every word is a sum of real words
({V.stmt('CubeGap.split_real')}), and the door is {V.stmt('CubeGap.jointExistenceWithGap_of_selectedCubeGap')}. In the ladder's unit
(<code>GoldenCubeGap</code>): a rung <code>φ⁻ⁿ</code> on the cube-fixed sector is <code>φ^(−n/48)</code> on every word; <b>the chessboard divides the
exponent by 48</b>. Then the landing on line A: the vacua of the mixed theory are cube-fixed
({V.stmt('GroundCube.ground_fixed')}), so a gap on the mixed cube-fixed vectors passes to the selected phase
({V.stmt('CubeSector.cubeGap_of_gapAboveOn')}, at <code>√κ</code>), and its lattice form, their lattice inequality on the 48 images of every
family of tests, is exactly that gap ({V.stmt('CubeLattice.latticeCubeGapAbove_iff')}). The <code>sorry</code> of R1 implies the cube gap on
the families with a reader ({V.stmt('MixedToSelected.selectedCubeGapRead_of_wordLossContraction')}); the converse is not shown.</p>
<div class="chart"><h4>The doors of the cube sectors, read from the theorems of the Lean reading</h4>
<div class="cap">A box is a statement with its status as Lean's output gives it (hover for its docstring's title). A solid arrow is one or
more theorems with a hypothesis headed by the source and a conclusion headed by the target (hover for their names); blue arrows conclude
the terminal (doors); a purple arrow with two heads is an <code>iff</code>. Every input on the left is open.</div>
<div id="mapA"></div>
<div class="legend"><span style="color:var(--equiv)"><i></i>hypothesis (nothing proves it)</span>
<span style="color:var(--muted)"><i></i>predicate or defined</span><span style="color:var(--open)"><i></i>the sorry</span>
<span style="color:var(--live)"><i></i>from a sorry</span><span style="color:var(--sealed)"><i class="ln"></i>theorem, proved</span>
<span style="color:var(--door)"><i class="ln"></i>door</span><span style="color:var(--equiv)"><i class="ln"></i>iff</span></div></div>
<div class="grid2">
<div class="chart"><h4>The exponent through the chain, on a golden rung</h4><div class="cap">The exponents of the chain of
<code>CubeTransfer</code>, each the conclusion of the theorem named, for the rate <code>n</code> on the slider (<code>n</code> rungs of <code>φ</code> per unit
of physical time on the labelled states). Which <code>n</code> their kernel has, if any, is the open question.</div>
<div class="controls"><div class="ctl"><label>n (rungs per unit time on the A₁g states) <b id="nrv"></b></label><input type="range" id="nr" min="0.1" max="12" step="0.1" value="4"></div></div>
<div id="chain"></div></div>
<div class="chart"><h4>Sector against word, per unit of physical time</h4><div class="cap">On a log scale: the ratio of the cube-fixed block,
<code>φ^(−n t)</code>, and the bound on every word's square norm off the vacuum, <code>φ^(−n t/24)</code> (<code>word_bound_unit</code>; on the norm
<code>φ^(−n t/48)</code>). The constant <code>K</code> of the word is set to 1. A picture of the exponents, not of their kernel.</div>
<div id="expo"></div><div class="stats" id="st-expo"></div></div>
</div>
{stmt_list([
        ('CubeGap.act_confP_perm', 'a cube move permutes the copies of a real word.'),
        ('CubeGap.selectedCubeGap_of_selectedFullEvenGap', 'the cube-fixed input is weaker than the input of `ThreeMirrors`.'),
        ('GoldenCubeGap.rungFactor_rpow', '`(φ⁻ⁿ)^(1/24) = φ^(−n/24)`.'),
        ('GoldenCubeGap.golden_diagonalDecay', 'decay of every word of the selected phase at the rate `n log φ/(48ℓ)`.'),
        ('GoldenCubeGap.goldenSelectedCubeGap_iff', 'the golden form is `SelectedCubeGap` (every `κ ∈ (0, 1)` is `φ⁻ⁿ`): not weaker.'),
        ('MixedToSelected.selectedGapRead_of_wordLossContraction', 'the `sorry` gives the gap of the whole selected phase on the families with a reader.'),
        ('CubeSector.place_rep', 'their slab operators are covariant: `place(g·w) ∘ R_g = R_g ∘ place(w)`.'),
        ('CubeSector.mixedCubeGap_of_oneScaleGap', '`MixedCubeGap` is weaker than `OneScaleGap`.'),
        ('CubeLattice.smearedVec_move', 'the vector of a moved test is the moved vector (a change of variables).'),
        ('CubeBridge.gap_form_ge_reach', 'line A’s T7b with the ratio asked only on the states the top row reaches.'),
        ('CubeBridge.cubeSliceGapAt_of_startAt', 'line A’s start gives the bridge’s input with every state labelled: it asks no more than line A.'),
    ])}
{V.lean_card(['CubeGap.real_bound', 'GroundCube.ground_fixed', 'CubeSector.cubeGap_of_gapAboveOn', 'CubeLattice.latticeCubeGapAbove_iff'], 'The bound, the landing, the lattice form')}
</section>''')

    # ------------------------------------------------------------------------------------------- 4 · the skeleton
    body.append(f'''<section id="skeleton">
<h2>4 · The skeleton: every construction step proved, two steps open</h2>
<p class="lede"><code>CubeBridge</code> needs a transfer form adapted to the cube, with the <code>A₁g</code> states labelled. Their transfer form
diagonalises a quadrature matrix of <code>heat</code> on a quadrature that is a <code>Classical.choose</code>, so nothing relates its tiles to a cube
move. <code>CubeTransfer</code> splits a form by any projection commuting with the matrix and the insertion: two blocks, one spectrum, one top,
the traces and pairs unchanged ({V.stmt('CubeTransfer.Proj.trace_blocks_pow')}, {V.stmt('CubeTransfer.Proj.trace_blocks_pair')}); for the average of a
group the labelled states are the fixed ones ({V.stmt('CubeTransfer.fixed_of_labelled')}). <code>CubeTransferQuad</code> gets round the
obstruction by keeping their quadrature and taking all its images at once: indices <code>Γ × Fin N</code>, weight <code>mᵢ/|Γ|</code> at
<code>(g, i)</code>, and their <code>learns</code> theorem holds for it ({V.stmt('CubeTransfer.symSample_move')}, {V.stmt('CubeTransfer.symSample_learns')}).
<code>CubeSkeleton</code> then names what is left as steps. The steps S1–S4 are filled; S5 and S6 are the two <code>sorry</code>s.</p>
<div class="chart"><h4>The steps of CubeSkeleton and how the assembly uses them</h4><div class="cap">A box is a step: its theorems, each
with its status as Lean's output gives it. An arrow: a theorem of the target uses a theorem of the source, through dependencies that pass
through no other drawn theorem (read from <code>deps</code> in <code>dag/graph.jsonl</code>). The sufficient condition of S5
(<code>periodDefect_of_blockStartAt</code>) is used by nothing: the block start is line A's start and by itself gives the terminal.</div>
<div id="skel"></div></div>
<p class="note">S1, the move on the links of a slice (<code>pull_slice</code>), is drawn in section 1: choose the object "link".</p>
<div class="chart"><h4>The split by a commuting projection, computed on a model of the symmetrised quadrature</h4><div class="cap">A model,
computed here: three tiles <code>tᵢ</code> of weight <code>1/3</code> in space, all their 48 images, and the Gaussian kernel
<code>k(x, y) = e^(−|x − y|²)</code>, which every cube move preserves, real, nonnegative and positive. Left: the sample matrix
<code>S((g, i), (h, j)) = √(mᵢ/48) k(g·tᵢ, h·tⱼ) √(mⱼ/48)</code> on the 144 indices, rows and columns in the order <code>(g, i)</code>; it is
invariant under <code>(g, i) ↦ (f g, i)</code> (<code>symSample_move</code>). Right: the same matrix in a basis adapted to
<code>P = (1/48) Σ_f M_f</code> (<code>avgMat</code>): first the three cube-fixed vectors, then the 141 others. The two blocks are diagonalised apart,
the weights between them are 0 (<code>reach</code>), and the largest eigenvalue is in the fixed block (<code>vacuum_fixed</code>). Colour: log₁₀ of the
entry's size; white is zero.</div>
<div class="grid2"><div><canvas id="cvM1" width="440" height="440" style="width:100%;max-width:440px;image-rendering:pixelated" role="img" aria-label="The sample matrix"></canvas></div>
<div><canvas id="cvM2" width="440" height="440" style="width:100%;max-width:440px;image-rendering:pixelated" role="img" aria-label="The sample matrix in the adapted basis"></canvas></div></div>
<div class="stats" id="st-blocks"></div></div>
<div class="grid2">
<div class="chart"><h4>S3a: the seam of the torus</h4><div class="cap">A moved test is the test on the pulled-back lattice, off the seam
(<code>stem_moveTest_of</code>). Their cells are placed through the symmetric lift <code>ZMod.valMinAbs</code>, which is odd except where
<code>2y = n</code>: there <code>−y = y</code> (<code>neg_seam</code>) and the lift is <code>n/2</code> on both. A point with a coordinate <code>±L/2</code> is
outside their box, where the tests vanish at large volume, so the seam costs nothing.</div>
<div class="controls"><div class="ctl"><label>side n <b id="snv"></b></label><input type="range" id="sn" min="3" max="12" step="1" value="8"></div></div>
<div id="seam"></div></div>
<div class="chart"><h4>S3a: the quarter slab is half the period</h4><div class="cap">Their quarter slab of width <code>w</code> with
<code>4w = n</code> and <code>2w + (R + 2k) = n</code>: the slab and its reflection fill half the time period, the free propagation <code>R</code> and the
two shifts <code>k</code> the other half (<code>quarterSlab_halves</code>; Tom: "Quarter slab is half step").</div>
<div class="controls"><div class="ctl"><label>slab width w <b id="qwv"></b></label><input type="range" id="qw" min="1" max="8" step="1" value="3"></div>
<div class="ctl"><label>shift k <b id="qkv"></b></label><input type="range" id="qk" min="0" max="3" step="1" value="1"></div></div>
<div id="qslab"></div></div>
</div>
{stmt_list([
        (CS + 'leafMove_measurePreserving', 'S1: the move preserves their measure `trans n G timeAxis` (a permutation of the tiles with inversion).'),
        (CS + 'heat_cubeAct', 'S2: `heat β (g • X) (g • Y) = heat β X Y`, from the two plaquette identities.'),
        (CS + 'stem_moveTest_of', 'S3a″: off the seam a cube move commutes with their cell map, and the observables move as `Family.rotated` says.'),
        (CS + 'pulse_invariant', 'a cube-invariant symbol gives a cube-invariant kernel `D.pulse β`.'),
        (CS + 'symHeat_avg_tendsto', 'the traces of the cube-fixed block of the symmetrised quadrature converge (the twisted learns).'),
        (CS + 'cubeChess_exists', 'S3: a cube-adapted form exists at all large lattices; it has no `sorry`.'),
        (CS + 'vacuum_fixed', 'S4: the block of the fixed states attains the largest eigenvalue.'),
        (CS + 'periodDefect_of_blockStartAt', 'S5 from the block start along the family (not used as the open step).'),
        ('CubeTransfer.cubeTransferGapAt_of_startAt', 'line A’s start gives the cube-adapted input with the trivial projection.'),
        ('CubeTransfer.jointExistenceWithGap_of_cubeTransfer', 'the door from the cube-adapted gap at every simple group.'),
    ])}
{V.lean_card([CS + 'periodDefect_connected', CS + 'a1gRung_connected', CS + 'a1gRatio_connected', CS + 'jointExistenceWithGapConnected_of_cube'],
             'The two open steps, the ratio from the second, and the end of the route')}
{doc_part('CubeSkeleton', 'Why connected groups')}
</section>''')

    # ------------------------------------------------------------------------------------------- 5 · the A1g block
    body.append(f'''<section id="a1g">
<h2>5 · The A₁g block and its rung</h2>
<p class="lede">The traces of the cube-fixed block are averages of twisted traces, <code>tr(Hᴺ P) = (1/48) Σ_g tr(Hᴺ M_g)</code>, and on the
symmetrised quadrature a move of the indices is a move of the kernel's second argument ({V.stmt(CS + 'symMat_mul_moveMat')}). So their
limits are the <b>cube-twisted partition functions</b>: <code>twistZ g N</code> is the slice's cyclic integral of <code>N</code> copies of
<code>heat</code> closed through the move <code>g</code> (at <code>g = 1</code> their partition function, {V.stmt(CS + 'twistZ_one')}), and
<code>ZA(N) = (1/48) Σ_g twistZ g N</code>. The open step S6 is one inequality on them, {V.stmt(CS + 'A1gRungAt')}: a rate <code>n > 0</code> such that at
all large lattices, at one period <code>N</code>,</p>
<p class="eq">(ZA(N)² − ZA(2N)) · ZA(N)²  &lt;  2 φ^(−n a N) · ZA(2N)²</p>
<p class="lede">and from it the ratio on the block is a theorem ({V.stmt(CS + 'ratio_of_traces')}, {V.stmt(CS + 'a1gRatio_of_rung')}): every
other state of the block is at most <code>φ^(−n a)</code> times the top. <b>Pointwise the rung holds with no hypothesis</b>
({V.stmt(CS + 'rung_pointwise')}): at every lattice some <code>n > 0</code> works. What is open is that one <code>n</code> works <b>uniformly</b> along
the family. Many inputs give the rung (the map below); the record shows none of them weaker than it: some restate it, the ones from line A ask more.</p>
<div class="chart"><h4>The doors into the rung, read from the theorems of the Lean reading</h4><div class="cap">As the map of section 3.
A box with a dark border is a theorem (the <code>sorry</code> of S6, and ProofPath's G); its arrow goes to the statement its conclusion is headed
by. How the rung reaches the terminal is the skeleton of section 4.</div><div id="mapB"></div></div>

<h3 id="model">The rung on a model block</h3>
<p class="lede">A model spectrum of the cube-fixed block, chosen with the sliders (not their kernel's): the vacuum <code>λ₀ = 1</code>, a level
<code>r₁</code> with multiplicity <code>m₁</code>, a level <code>r₂</code> with multiplicity <code>m₂</code>. The page computes the power sums
<code>s_M = 1 + m₁ r₁ᴹ + m₂ r₂ᴹ</code> in place of <code>ZA(M)</code>, both sides of the rung, and the quantities of <code>CubeA1gBraid</code> and
<code>CubeA1gTouch</code>. For two levels <code>u_N = x + 1/x</code> with <code>x = r₁^(N/2)</code> and <code>u_2N = u_N² − 2</code> exactly
({V.stmt(CS + 'pair_u_double')}); for a general block <code>u_2N ≥ u_N² − 2</code> ({V.stmt(CS + 'uA_double_ge')}). The rung quantity is
<code>2u²/(u² − 2)²</code> ({V.stmt(CS + 'rung_quantity_eq')}), and the rung at rate <code>n</code> puts the pair above the braid rung of index about
<code>n·aN/2</code> ({V.stmt(CS + 'ladder_of_rung')}).</p>
<div class="controls"><div class="ctl"><label>r₁ = λ₁/λ₀ <b id="r1v"></b></label><input type="range" id="r1" min="0.02" max="0.99" step="0.01" value="0.6"></div>
<div class="ctl"><label>m₁ <b id="m1v"></b></label><input type="range" id="m1" min="1" max="6" step="1" value="1"></div>
<div class="ctl"><label>r₂ = λ₂/λ₀ <b id="r2v"></b></label><input type="range" id="r2" min="0" max="0.99" step="0.01" value="0.3"></div>
<div class="ctl"><label>m₂ <b id="m2v"></b></label><input type="range" id="m2" min="0" max="6" step="1" value="0"></div></div>
<div class="controls"><div class="ctl"><label>period N <b id="Nv"></b></label><input type="range" id="Np" min="1" max="40" step="1" value="6"></div>
<div class="ctl"><label>rate n·a (rungs per lattice step) <b id="nav"></b></label><input type="range" id="na" min="0.01" max="1.5" step="0.01" value="0.5"></div></div>
<div class="grid2">
<div class="chart"><h4>Both sides of the rung against the period</h4><div class="cap"><code>(s_N² − s_2N) s_N² / s_2N²</code> and
<code>2 φ^(−n a N)</code>, log scale. The rung holds where the first is below the second; the marked point is the period on the slider.</div>
<div id="rung"></div><div class="stats" id="st-rung"></div></div>
<div class="chart"><h4>The block as a Kerr hole: its ergospheres touch</h4><div class="cap">Mass <code>M = s_N/2</code>, spin squared
<code>a² = (s_N² − s_2N)/2</code> (<code>massA</code>, <code>OA</code>; <code>M²/a² = sA/4</code>). The two ergosurfaces <code>M ± √(M² − a² C²)</code> add
to <code>2M</code>; for a real angle (<code>C = cos θ ≤ 1</code>) they never meet; continued to the imaginary angle <code>θ = iy</code>
(<code>C = cosh y</code>) they touch at <code>r = M</code> where <code>cosh y = M/a</code> (<code>ergoA_touch</code>). The rung at <code>N</code> is
<code>cosh² y / cosh² 2y &lt; ρᴺ</code> (<code>rung_iff_touch</code>). The Kerr reading is drawn on <a href="kerr.html">kerr.html</a>.</div>
<div id="touch"></div><div class="stats" id="st-touch"></div></div>
</div>
<div class="chart"><h4>The hole of the model block in three dimensions</h4><div class="cap">The hole with <code>M = s_N/2</code> and
<code>a² = (s_N² − s_2N)/2</code> of the sliders above, in the coordinates <code>ρ = √(r² + a²) sin θ</code>, <code>z = r cos θ</code> turned about the spin
axis, a quarter cut away (as on <a href="model.html">model.html</a>): the horizons <code>r = M ± √(M² − a²)</code> (for two levels they are
<code>λ₀ᴺ</code> and <code>λ₁ᴺ</code>, <code>KerrOrbits</code>), the two ergosurfaces <code>ergoOut</code>, <code>ergoIn</code> (<code>M ± √(M² − a² cos² θ)</code>, adding to
<code>2M</code>, exchanged by the flip <code>r ↦ 2M − r</code>, <code>ergo_mirror</code>, <code>ergo_flip</code>), and the dashed equator of the sphere
<code>r = M</code>, the fixed point of the flip, where they touch at the imaginary angle <code>θ = iy</code>. At a real angle they do not meet; the touch is
not a point of this picture. Drag to turn.</div>
<div class="controls"><button class="btn on" id="tk-ergo">ergosurfaces</button><button class="btn on" id="tk-hor">horizons</button></div>
<canvas id="cvK" style="display:block;width:100%;max-width:760px;touch-action:none;cursor:grab;border-radius:8px" role="img" aria-label="The hole of the cube-fixed pair"></canvas></div>
{stmt_list([
        (CS + 'blockTrace_tendsto', 'on a cube-adapted form the block’s power sums tend to `re ZA(N)`.'),
        (CS + 'tickA', '`(sA(N) − 2)² ≤ sA(2N)`: the surviving direction of the tick on a general block.'),
        (CS + 'rungA_iterate', 'a rung at `N` gives the rung at `2ᵏN`.'),
        (CS + 'a1gRungAt_of_ladder', 'the ladder form gives the rung (`n = 2c`); a door, not progress on its input.'),
        (CS + 'pair_touch', 'two levels: the touch angle is half the gap times the period.'),
        (CS + 'pair_propagator', '`(y/x)ᴺ = e^(−2·touch)`: the propagator over the period is minus twice the touch angle.'),
        (CS + 'ladder_iff_touch', 'the pair is above the braid rung `m` iff its touch angle is at least `m log φ`.'),
        (CS + 'a1gRungAt_of_touch', 'the touch angle growing linearly in physical time gives the rung: a restatement, not a weakening.'),
    ])}

<h3 id="pointwise">Pointwise, the rate goes to zero with the volume</h3>
<p class="lede">{V.stmt(CS + 'rung_pointwise')} holds at every <code>ρ</code> with <code>ratioR &lt; ρ &lt; 1</code>, <code>ratioR = 1 − e^(−2β·#links)</code>,
<code>#links = 3n³</code> the links of a slice of side <code>n</code>. So the per-lattice rate is at least <code>−log ratioR</code> per step, and that rate
tends to zero as the volume (and <code>β</code>) grows. The open content of the rung is exactly the uniformity of <code>n</code> along the family.</p>
<div class="grid2">
<div class="chart"><h4>The pointwise rate −log(1 − e^(−6βn³)) against the side</h4><div class="cap">log₁₀ of the rate per step, from the
formula of <code>ratioR</code>, for the coupling on the slider. Their families run to large <code>n</code> and large <code>β</code>.</div>
<div class="controls"><div class="ctl"><label>β <b id="pbv"></b></label><input type="range" id="pb" min="0.05" max="3" step="0.05" value="0.5"></div></div>
<div id="pw"></div></div>
<div class="chart"><h4>The tick: a rate per step from one period</h4><div class="cap"><code>DA(N) = 2 log ZA(N) − log ZA(2N)</code>; where
<code>DA(N) ≤ 1/4</code>, <code>DA(2ᵏN) ≤ (4 DA(N))^(2ᵏ)/4</code> (<code>DA_pow_two_le</code>), log scale against <code>k</code>. It is a rate per lattice
step fixed by one value at one lattice, not a uniform physical rate.</div>
<div class="controls"><div class="ctl"><label>log₁₀ DA(N) <b id="dav2"></b></label><input type="range" id="dA" min="-8" max="-0.61" step="0.01" value="-2"></div></div>
<div id="tick"></div><div class="stats" id="st-tick"></div></div>
</div>
<div class="chart"><h4>Carrying the rung along the family</h4><div class="cap">A lattice of the family is (cutoff <code>N</code>, volume
<code>p</code>). Their filter asks for all large volumes and all cutoffs past a threshold that may depend on the volume (shaded), so a carry has to
reach a whole quadrant. From one lattice the cutoff steps reach the column <code>p = p₀</code> only, the volume steps the row <code>N = N₀</code> only;
both together reach the quadrant with the one rate <code>c c′ n₀</code> (<code>rungAt_carry</code>). The carries are as strong as the rung: the free
start has a rate exponentially small in the volume.</div>
<div class="controls"><button class="btn on" id="cc1">cutoff carry</button><button class="btn on" id="cc2">volume carry</button>
<div class="ctl"><label>start (N₀, p₀) = <b id="c0v"></b></label><input type="range" id="c0" min="0" max="5" step="1" value="2"></div></div>
<div id="carry"></div></div>
{stmt_list([
        (CS + 'rung_at_each_lattice', 'along any family, at every lattice some `n > 0` and `N > 0` satisfy the rung.'),
        (CS + 'DA_le_two_mul', '`DA ≤ 2D` where the full time defect `D ≤ 1/8`.'),
        (CS + 'a1gRungAt_of_carry', 'the rung at one lattice and two carries with losses of positive product give it.'),
        (CS + 'ZA_facts', '`ZA(N) ≤ Z(N)`, `ZA(2N) ≤ ZA(N)²`, `Z(2N)⁴ ≤ ZA(2N)² Z(N)⁴`, `0 < ZA(N)`.'),
        (CS + 'a1gRungAt_of_periodRate', 'line A’s period rate at the family gives the rung with `n = Δ/(2 log φ)`: the cube route asks no more than line A.'),
        (CS + 'steps_of_periodRate', 'both open steps, S5 and S6, from line A’s period rate.'),
        (CS + 'a1gTimeMixingAt_of_pinned', 'line A’s pinned mixing gives the A₁g time mixing with `4K`.'),
        (CS + 'a1gRungAt_of_a1gMixing', 'the A₁g mixing and the mixing length give the rung, `n = 1/(4 L log φ)`.'),
    ])}

<h3 id="count">The count gives the rate: a code's distance is the exponent</h3>
<p class="lede">Suppose <code>ZA(N) = λᴺ Σ_k c_k (φ^(−a))^(kN)</code> with whole counts, one word of weight 0 and none of weight strictly between 0
and <code>d</code>: a weight enumerator in the golden variable. Then the rung holds at every rate below <code>d</code>
({V.stmt(CS + 'rung_of_enumerator')}, {V.stmt(CS + 'a1gRungAt_of_enumerator')}). No rate is assumed; the number of words only moves the period
from which it holds. The exponent is <code>φ⁻ⁿ</code> with <code>n</code> the distance of whichever count applies, in that count's unit; it is not a
fixed number, and it is not <code>φ⁻⁴</code> (Tom, 2026-11-21). Coins with no code have distance one; the Hamming code
<code>1 + 14y⁴ + y⁸</code> distance four; the cube orbits of the FCC shells, with the unit chosen in <code>CubeA1gFcc</code>, distance four. That
<code>ZA</code> of their kernel is counted, or dominated, by any code is <b>not proved</b>.</p>
<div class="controls"><span>count</span><span id="codeb"></span>
<div class="ctl"><label>coins m <b id="cmv"></b></label><input type="range" id="cm" min="1" max="12" step="1" value="4"></div>
<div class="ctl"><label>spacing a <b id="cav"></b></label><input type="range" id="ca" min="0.05" max="1" step="0.01" value="0.25"></div>
<div class="ctl"><label>rate (rungs per unit time) <b id="crv"></b></label><input type="range" id="cr" min="0.1" max="9" step="0.1" value="3"></div></div>
<div class="grid2">
<div class="chart"><h4>The rung for the enumerator, against the period</h4><div class="cap">With <code>e(N) = Σ c_k y^(kN)</code>,
<code>y = φ^(−a)</code> (the <code>λᴺ</code> cancels): <code>(e(N)² − e(2N)) e(N)² / e(2N)²</code> against <code>2 φ^(−rate·aN)</code>, log scale. The counts
are the Lean's: <code>hammingCount_values</code>, <code>fccWeight_values</code> (read from the reading), <code>coin_enumerator</code>
(<code>(1 + y)^m</code>).</div>
<div id="cnt"></div><div class="stats" id="st-cnt"></div></div>
<div class="chart"><h4>The FCC shells and the cube's orbits</h4><div class="cap">The time slice's lattice is FCC (the vectors of
<code>ℤ³</code> with even coordinate sum). Its shells at the norms 2 to 18, three ways: LMFDB's theta series (read from
<code>scratch_lmfdb/ladder_lattices.json</code>), the Lean's <code>fcc_shell_counts</code> (by the kernel), and counted here. Each shell up to 16 is one
orbit of the 48 (<code>fcc_shells_one_orbit</code>); at 18 there are two (<code>fcc_shell_eighteen</code>). The first shell is the twelve plaquette
letters of a slice, <code>12 = 3 planes × 4 signs</code>.</div>
<div id="fcc"></div><div class="stats" id="st-fcc"></div></div>
</div>
<div class="chart"><h4>The FCC shells in three dimensions, coloured by their cube orbits</h4><div class="cap">The vectors of each shell,
computed from the definition of <code>fccShell n</code> (integer triples of even sum and norm <code>n</code>). A colour is one orbit of the 48
(<code>cube48</code>): one colour per shell up to 16, and at 18 the two orbits of <code>(3, 3, 0)</code> and <code>(4, 1, 1)</code>, which no signed
permutation joins (<code>fcc_shell_eighteen</code>). The first shell is joined where two of its vectors are <code>√2</code> apart (the cuboctahedron); its
twelve vectors <code>±e_i ± e_j</code> lie four in each coordinate plane (<code>fcc_first_shell_planes</code>). Choose the shells; drag to turn.</div>
<div class="controls"><span>shells</span><span id="fccb"></span></div>
<canvas id="cvF" style="display:block;width:100%;max-width:760px;touch-action:none;cursor:grab;border-radius:8px" role="img" aria-label="The FCC shells"></canvas>
<div class="stats" id="st-fcc3"></div></div>
{stmt_list([
        (CS + 'coin_enumerator', 'free coins `(1 + y)^m`: distance one.'),
        (CS + 'hammingEnum', 'the Hamming code of `E8Names`: `1 + 14 y^(4N) + y^(8N)`.'),
        (CS + 'rungs_below_four_of_hamming', 'the Hamming count gives the rung at every rate below four.'),
        (CS + 'fcc_shell_counts', 'LMFDB’s shell counts `12, 6, 24, 12, 24, 8, 48, 6`, by the kernel.'),
        (CS + 'fcc_shells_one_orbit', 'each of those eight shells is a single orbit of the 48.'),
        (CS + 'fcc_distance', 'no FCC orbit word of weight 1, 2, 3; the first at 4, the orbit of the twelve plaquette letters.'),
        (CS + 'fccEnum_eight', 'to weight 8 the FCC enumerator is `1 + y⁴ + y⁸`: the Hamming exponents, the counts brought to one.'),
        (CS + 'a1gRungAt_of_fcc', 'the FCC count, if it held for their kernel, would give the open step.'),
        (CS + 'rung_of_dominated', 'the form with an inequality: `λᴺ ≤ A(N) ≤ λᴺ(1 + K ρ₀ᴺ)` gives the rung at every `ρ > ρ₀`.'),
    ])}

<h3 id="twist">What cannot work: the twisted ratios alone</h3>
<p class="lede">The ratios <code>twistZ g N / twistZ 1 N</code> fix the A₁g share of each trace, <code>ZA(N) = Z(N)·R(N)</code>
({V.stmt(CS + 'ZA_re_eq_mul_ratio')}), and nothing inside the block. Tensor the data with <code>diag(1, t)</code> on a second index the cube does
not move: every twisted trace is multiplied by <code>1 + tᴺ</code>, so every ratio is unchanged ({V.stmt(CS + 'ratio_dbl')}), and the rung fails at
every <code>ρ ≤ t</code> ({V.stmt(CS + 'rung_fails_dbl')}). Hence no condition on the ratio function alone can imply the rung
({V.stmt(CS + 'no_ratio_criterion')}). The tensored data are not shown to be Wilson data.</p>
<div class="chart"><h4>The model block of the sliders above, tensored with diag(1, t)</h4><div class="cap">Left: the spectrum of the block
(the vacuum at 1), before and after; at <code>t &lt; 1</code> the block acquires the eigenvalue <code>t·λ₀</code>. Right: both sides of the rung at the
period <code>N</code> and the rate of the sliders above, before and after.</div>
<div class="controls"><div class="ctl"><label>t <b id="ttv"></b></label><input type="range" id="tt" min="0" max="1" step="0.01" value="0.8"></div></div>
<div id="tw"></div><div class="stats" id="st-tw"></div></div>
{V.lean_card([CS + 'A1gRungAt', CS + 'ratio_of_traces', CS + 'rung_pointwise', CS + 'rung_of_enumerator', CS + 'rung_fails_dbl'],
             'The rung, the ratio from it, the pointwise rung, the count, and the counterexample to ratios')}
</section>''')

    # ------------------------------------------------------------------------------------------- 6 · ProofPath
    body.append(f'''<section id="path">
<h2>6 · ProofPath's Part II gives the cube route's S6</h2>
<p class="lede"><code>ProofPath</code> imports <code>CubeSkeleton</code>. Its Part II names {V.stmt('ProofPath.weakAboveCusp_connected')}: at all large
lattices some period <code>N</code> has the cube-fixed ratio <code>sA(N) ≥ 4 + 5 B_k²/N</code>, <code>k</code> linear in the physical period. It is
<code>E8Touch.A1gReadsE8At</code> word for word ({V.stmt('ProofPath.weakAboveCusp_iff_readsE8')}), gives the rung
({V.stmt(CS + 'a1gRungAt_of_readsE8')}), and with the cube route's S5 the cube-adapted input
({V.stmt('ProofPath.cubeTransferGapAt_of_weak')}). ProofPath is drawn on <a href="path.html">path.html</a>; here only the link.</p>
</section>''')

    # ------------------------------------------------------------------------------------------- 7 · plan rows
    rows = ''.join(f'<h3>Row {k}</h3>' + row_html(*plan_row('Routes to the terminal', k)) for k in ('R1', 'R1ᵉ', 'R1ᵉ³', 'R1ᶜ', 'R1ᵐᶜ'))
    a4h, a4 = plan_row('The attack', 'A4ᵒʰ')
    body.append(f'''<section id="plan">
<h2>7 · The plan's rows, as written</h2>
<p class="lede">The rows of "Routes to the terminal" for the sectors (PLAN.md), and row A4ᵒʰ of line A ("The attack"), which carries the
skeleton, the A₁g block and the reductions tried.</p>
{rows}
<h3>Row A4ᵒʰ</h3>{row_html(a4h, a4)}
</section>''')

    # ------------------------------------------------------------------------------------------- 8 · modules
    body.append(f'''<section id="modules">
<h2>8 · Every module on this page</h2>
<p class="lede">The first heading of each module's docstring, as written, the section that draws it, and its counts in the Lean reading.</p>
{module_index()}
</section>''')

    # ------------------------------------------------------------------------------------------- what is not here
    nots, none = [], []
    for _, mods in MODULES:
        for m in mods:
            ps = limits_of(m)
            if not ps:
                none.append(m)
            for d in ps:
                nots.append(f'<details class="wr"><summary><code>YMGap/{m}.lean</code>: {d["h"]}</summary>{d["html"]}</details>')
    body.append(f'''<section id="not">
<h2>What is not here</h2>
<div class="open-note"><b>The two steps are open.</b> <code>periodDefect_connected</code> (the time defect at the torus's own period vanishing
along every family of every simple connected group: line A's thermal input) and <code>a1gRung_connected</code> (one rate <code>n</code> for the rung,
uniform along the family) are proved by <code>sorry</code>. The end of the route is the terminal at connected groups only. Every other door here
has an open input, and none of those inputs is shown weaker than the <code>sorry</code> of R1, except where the map says so. That <code>twistZ</code>
is real, nonnegative, constant on the cube's conjugacy classes, or a Wilson partition function on the lattice glued through the move is not
proved; that any code counts <code>ZA</code> of their kernel is not proved.</div>
<div class="written">{"".join(nots)}</div>
<p class="note">Modules whose docstring has no such passage: {", ".join("<code>" + m + "</code>" for m in none) or "none"}.</p>
</section>''')

    blob = {'mapA': {'nodes': nodesA, 'edges': edgesA}, 'mapB': {'nodes': nodesB, 'edges': edgesB},
            'skel': {'groups': groups, 'edges': gedges}, 'fcc': fcc, 'lean': lean_nums}
    anchors = [('top', 'The route'), ('mirrors', '1 · Mirrors'), ('chess', '2 · The 48 and the chessboard'),
               ('door', '3 · The door'), ('skeleton', '4 · Skeleton'), ('a1g', '5 · A₁g and the rung'),
               ('path', '6 · ProofPath'), ('plan', '7 · Plan rows'), ('modules', '8 · Modules'), ('not', 'What is not here')]
    foot = footer_here('The pictures are computed in the browser (float64) from the formulas of the Lean statements named beside them, or '
                       'are models chosen with sliders and called that: pictures, not receipts and not statuses. The two maps take their '
                       'arrows from the theorems of the reading, the skeleton from their dependencies. The FCC numbers are read from '
                       'LMFDB\'s rows and from the Lean conclusions when the script runs.')
    V.write('cube.html', V.page('cube.html', 'ym_gap · the cube route', anchors, '\n'.join(body), foot, blob, SCRIPT))
    print(f'map A: {len(nodesA)} nodes, {len(edgesA)} arrows; map B: {len(nodesB)} nodes, {len(edgesB)} arrows; '
          f'skeleton: {len(groups)} steps, {len(gedges)} arrows; LMFDB FCC row {"read" if fcc else "missing"}; '
          f'Lean numbers: ' + ', '.join(f'{k} {"read" if v else "MISSING"}' for k, v in lean_nums.items()))


# the drawing code shared with sevenview.py: the helpers, the canvas renderer and the routes map
COMMON_JS = r'''
const C = k => 'var(--c' + k + ')';
const PHI = (1 + Math.sqrt(5)) / 2, LPHI = Math.log(PHI);
const lfmt = v => { const e = Math.round(Math.log10(v)); return Math.abs(e) <= 2 ? fmt(v) : '1e' + e; };
const lticks = (lo, hi) => { const a = Math.ceil(Math.log10(lo) - 1e-9), b = Math.floor(Math.log10(hi) + 1e-9), st = b - a > 16 ? 4 : b - a > 8 ? 2 : 1, t = []; for (let e = b; e >= a; e -= st) t.push(Math.pow(10, e)); return t; };
const stat = (v, l) => `<div class="stat"><b>${esc(v)}</b><span>${esc(l)}</span></div>`;
const stCol = s => s === 'proved' ? 'var(--sealed)' : s === 'hypothesis' ? 'var(--equiv)' : s === 'from the sorry' ? 'var(--live)' : s === 'the sorry' || s === 'open: the sorry' ? 'var(--open)' : 'var(--muted)';
const stBg = s => s === 'proved' ? 'var(--sealed-bg)' : s === 'hypothesis' ? 'var(--equiv-bg)' : s === 'from the sorry' ? 'var(--live-bg)' : s === 'the sorry' || s === 'open: the sorry' ? 'var(--open-bg)' : 'var(--soft)';
const sh = n => n.replace('YangMills.', '');
function btns(id, vals, cur, cb, lab){ $(id).innerHTML = vals.map((v, i) => `<button class="btn${v === cur ? ' on' : ''}" data-i="${i}">${esc(lab ? lab(v) : v)}</button>`).join(' ');
  $(id).querySelectorAll('button').forEach(b => b.addEventListener('click', () => cb(vals[+b.dataset.i]))); }
const DEFS = `<defs><marker id="ah" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M1 1L9 5L1 9" fill="none" stroke="context-stroke" stroke-width="1.6"/></marker></defs>`;

// a small canvas renderer in the manner of modelview.py: flat triangles shaded by their tilt, lines, points and labels, in
// painter's order, turned by dragging; a click (no drag) on a face with an id calls onpick
const cssRGB = name => { const v = getComputedStyle(document.documentElement).getPropertyValue(name).trim(), m = /^#([0-9a-f]{6})$/i.exec(v); if (!m) return [128, 128, 128]; const n = parseInt(m[1], 16); return [n >> 16, (n >> 8) & 255, n & 255]; };
const mix = (a, b, t) => a.map((x, i) => x + (b[i] - x) * t);
const rgba = (c, a) => `rgba(${Math.round(c[0])},${Math.round(c[1])},${Math.round(c[2])},${a})`;
const inTri = (x, y, s) => { const [a, b, c] = s, d = (b[1] - c[1]) * (a[0] - c[0]) + (c[0] - b[0]) * (a[1] - c[1]); if (Math.abs(d) < 1e-9) return false;
  const l1 = ((b[1] - c[1]) * (x - c[0]) + (c[0] - b[0]) * (y - c[1])) / d, l2 = ((c[1] - a[1]) * (x - c[0]) + (a[0] - c[0]) * (y - c[1])) / d; return l1 >= 0 && l2 >= 0 && l1 + l2 <= 1; };
const SCENES = [];
function scene(canvas, o){
  const S = {az: o.az, el: o.el, scale: o.scale, aspect: o.aspect || 0.8, fit: o.fit || 0, hits: []};
  let drag = null, moved = 0;
  canvas.addEventListener('pointerdown', e => { drag = [e.clientX, e.clientY, S.az, S.el]; moved = 0; try { canvas.setPointerCapture(e.pointerId); } catch (x) {} canvas.style.cursor = 'grabbing'; });
  canvas.addEventListener('pointermove', e => { if (!drag) return; moved = Math.max(moved, Math.abs(e.clientX - drag[0]) + Math.abs(e.clientY - drag[1]));
    S.az = drag[2] + (e.clientX - drag[0]) * 0.01; S.el = Math.max(-1.55, Math.min(1.55, drag[3] + (e.clientY - drag[1]) * 0.01)); if (S.redraw) S.redraw(); });
  canvas.addEventListener('pointerup', e => { const was = drag; drag = null; canvas.style.cursor = 'grab';
    if (was && moved < 5 && S.onpick){ const r = canvas.getBoundingClientRect(), id = S.pick(e.clientX - r.left, e.clientY - r.top); if (id !== null) S.onpick(id); } });
  ['pointercancel', 'pointerleave'].forEach(n => canvas.addEventListener(n, () => { drag = null; canvas.style.cursor = 'grab'; }));
  S.pick = (x, y) => { for (let k = S.hits.length - 1; k >= 0; k--) if (inTri(x, y, S.hits[k].s)) return S.hits[k].id; return null; };
  S.render = items => {
    const dpr = window.devicePixelRatio || 1, W = canvas.clientWidth || 600, Hh = Math.round(W * S.aspect);
    if (canvas.width !== Math.round(W * dpr) || canvas.height !== Math.round(Hh * dpr)){ canvas.width = Math.round(W * dpr); canvas.height = Math.round(Hh * dpr); canvas.style.height = Hh + 'px'; }
    const g = canvas.getContext('2d'); g.setTransform(dpr, 0, 0, dpr, 0, 0); g.clearRect(0, 0, W, Hh);
    // with `fit`, the picture is centred on the middle of its points and scaled so that their bounding sphere fills the
    // canvas (times `fit`), whatever the turn; without it, the origin is the centre and `scale` the half-width
    let o3 = [0, 0, 0], half = S.scale;
    if (S.fit){ const pts = []; items.forEach(it => { if (it.t === 'p' || it.t === 's') pts.push(it.p); else it.p.forEach(v => pts.push(v)); });
      if (pts.length){ const lo = [0, 1, 2].map(i => Math.min(...pts.map(v => v[i]))), hi = [0, 1, 2].map(i => Math.max(...pts.map(v => v[i])));
        o3 = lo.map((v, i) => (v + hi[i]) / 2); half = S.fit * Math.max(1e-9, ...pts.map(v => Math.hypot(v[0] - o3[0], v[1] - o3[1], v[2] - o3[2]))); } }
    const ca = Math.cos(S.az), sa = Math.sin(S.az), ce = Math.cos(S.el), se = Math.sin(S.el), k = Math.min(W, Hh) / 2 / half, cx = W / 2, cy = Hh / 2;
    // the model's axis 2 is up: turn about it by az, then tilt by el; [right, up, depth], a larger depth farther away
    const tr = p0 => { const p = [p0[0] - o3[0], p0[1] - o3[1], p0[2] - o3[2]], x = p[0] * ca - p[1] * sa, y = p[0] * sa + p[1] * ca; return [x, p[2] * ce + y * se, y * ce - p[2] * se]; };
    const px = q => [cx + q[0] * k, cy - q[1] * k];
    const Lx = -0.42, Ly = 0.68, Lz = -0.6, edge = cssRGB('--ink'), panel = cssRGB('--panel');
    const list = items.map(it => { const q = (it.t === 'p' || it.t === 's') ? [tr(it.p)] : it.p.map(tr); return {it, q, d: q.reduce((s, v) => s + v[2], 0) / q.length - (it.lift || 0)}; });
    list.sort((a, b) => b.d - a.d); S.hits = [];
    for (const {it, q} of list){
      if (it.t === 'f'){
        const a = q[0], b = q[1], c = q[2], ux = b[0] - a[0], uy = b[1] - a[1], uz = b[2] - a[2], vx = c[0] - a[0], vy = c[1] - a[1], vz = c[2] - a[2];
        const nx = uy * vz - uz * vy, ny = uz * vx - ux * vz, nz = ux * vy - uy * vx, nn = Math.hypot(nx, ny, nz) || 1;
        const shd = 0.42 + 0.58 * Math.abs((nx * Lx + ny * Ly + nz * Lz) / nn), col = it.flat ? it.c : mix(panel, it.c, 0.25 + 0.75 * shd), sc = q.map(px);
        g.beginPath(); sc.forEach((s, i) => { if (i) g.lineTo(s[0], s[1]); else g.moveTo(s[0], s[1]); }); g.closePath();
        g.fillStyle = rgba(col, it.a === undefined ? 1 : it.a); g.fill();
        if (it.e !== 0){ g.strokeStyle = rgba(mix(it.c, edge, 0.45), (it.e === undefined ? 0.35 : it.e) * (it.a === undefined ? 1 : Math.min(1, it.a + 0.3))); g.lineWidth = it.w || 0.6; g.stroke(); }
        if (it.id !== undefined && sc.length === 3) S.hits.push({id: it.id, s: sc});
      } else if (it.t === 'l'){
        const s0 = px(q[0]), s1 = px(q[1]); g.beginPath(); g.moveTo(s0[0], s0[1]); g.lineTo(s1[0], s1[1]); g.setLineDash(it.dash || []); g.strokeStyle = rgba(it.c, it.a === undefined ? 1 : it.a); g.lineWidth = it.w || 1; g.stroke(); g.setLineDash([]);
      } else if (it.t === 's'){
        const s0 = px(q[0]); g.font = (it.size || 12) + 'px ' + getComputedStyle(document.body).fontFamily; g.fillStyle = rgba(it.c, it.a === undefined ? 1 : it.a); g.fillText(it.s, s0[0] + 6, s0[1] - 6);
      } else { const s0 = px(q[0]); g.beginPath(); g.arc(s0[0], s0[1], it.r || 4, 0, 6.2832);
        if (it.hollow){ g.fillStyle = rgba(panel, 1); g.fill(); g.strokeStyle = rgba(it.c, 1); g.lineWidth = 2; g.stroke(); }
        else { g.fillStyle = rgba(it.c, it.a === undefined ? 1 : it.a); g.fill(); g.strokeStyle = rgba(panel, 0.9); g.lineWidth = 1; g.stroke(); } }
    }
  };
  SCENES.push(S); return S;
}
addEventListener('resize', () => SCENES.forEach(S => S.redraw && S.redraw()));
const add3 = (a, b, t = 1) => a.map((v, i) => v + t * b[i]), sub3 = (a, b) => a.map((v, i) => v - b[i]), cross3 = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const nrm3 = a => { const n = Math.hypot(...a) || 1; return a.map(v => v / n); };
// an arrow head on the segment a → b, in the plane with normal nv (3D lines)
function arrowHead(items, a, b, nv, col, at = 0.62, w = 2){ const d = nrm3(sub3(b, a)), p = nrm3(cross3(nv, d)), m = add3(a, sub3(b, a), at), L = Math.hypot(...sub3(b, a)) * 0.16;
  items.push({t: 'l', p: [m, add3(add3(m, d, -L), p, 0.55 * L)], c: col, w, lift: 0.05}, {t: 'l', p: [m, add3(add3(m, d, -L), p, -0.55 * L)], c: col, w, lift: 0.05}); }

// ------------------------------------------------------------------------------------------------ the two maps
function drawMap(id, M, W, H, BW, BH){
  const pos = {}; M.nodes.forEach(n => { pos[n.n] = n; });
  let s = DEFS;
  M.edges.forEach(e => { const a = pos[e.a], b = pos[e.b]; if (!a || !b) return;
    let x1, y1, x2, y2, d;
    if (Math.abs(a.x - b.x) < 5){ x1 = a.x; x2 = b.x; y1 = a.y + (b.y > a.y ? BH / 2 : -BH / 2); y2 = b.y + (b.y > a.y ? -BH / 2 : BH / 2); d = `M${x1},${y1}L${x2},${y2 - Math.sign(y2 - y1) * 2}`; }
    else { x1 = a.x + (b.x > a.x ? BW / 2 : -BW / 2); x2 = b.x + (b.x > a.x ? -BW / 2 : BW / 2); y1 = a.y; y2 = b.y; const mx = (x1 + x2) / 2; d = `M${x1},${y1}C${mx},${y1} ${mx},${y2} ${x2 - Math.sign(x2 - x1) * 2},${y2}`; }
    const col = e.kind === 'in' ? 'var(--muted)' : e.kind === 'iff' ? 'var(--equiv)' : e.kind === 'sorry' ? 'var(--open)' : e.door ? 'var(--door)' : stCol(e.st);
    const tipT = e.kind === 'in' ? `the statement <code>${esc(sh(e.b))}</code> names <code>${esc(sh(e.a))}</code>` : `${e.kind === 'iff' ? 'iff' : e.kind === 'sorry' ? 'the sorry, concluding' : e.door ? 'door' : 'theorem'} (${esc(e.st)}): ` + e.by.map(x => '<code>' + esc(x) + '</code>').join(', ');
    s += `<path d="${d}" fill="none" stroke="${col}" stroke-width="${e.door ? 2.2 : 1.6}"${e.kind === 'in' ? ' stroke-dasharray="5 4"' : ''} marker-end="url(#ah)"${e.kind === 'iff' ? ' marker-start="url(#ah)"' : ''}/>`;
    s += `<path d="${d}" fill="none" stroke="transparent" stroke-width="12" data-tip="${esc(tipT)}"/>`; });
  M.nodes.forEach(n => { const c = stCol(n.st), nm = n.s.split('.').pop(), md = n.s.split('.').slice(0, -1).join('.');
    const tipT = `<b>${esc(n.s)}</b><br>${esc(n.thm ? 'theorem: ' : '')}${esc(n.st)}${n.doc ? '<br>' + esc(n.doc) : ''}`;
    s += `<a href="${esc(n.href)}"><g data-tip="${esc(tipT)}"><rect x="${n.x - BW / 2}" y="${n.y - BH / 2}" width="${BW}" height="${BH}" rx="${n.thm ? 3 : 9}" fill="${stBg(n.st)}" stroke="${n.thm ? 'var(--ink)' : c}" stroke-width="${n.n.endsWith('JointExistenceWithGap') || n.thm ? 2 : 1.2}"/>`;
    s += `<text class="ink" x="${n.x}" y="${n.y - 12}" text-anchor="middle" style="font-size:${Math.min(11.5, (BW - 10) / (0.62 * nm.length)).toFixed(1)}px;font-weight:650">${esc(nm)}</text>`;
    s += `<text x="${n.x}" y="${n.y + 2}" text-anchor="middle" style="font-size:10px">${esc(md || ' ')}</text>`;
    s += `<text x="${n.x}" y="${n.y + 15}" text-anchor="middle" style="font-size:10.5px">${esc(n.sub)}</text>`;
    s += `<text x="${n.x}" y="${n.y + 27}" text-anchor="middle" style="font-size:10px;fill:${c}">${esc(n.st)}</text></g></a>`; });
  $(id).innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}" role="img" aria-label="Routes among the statements">${s}</svg>`;
}

'''

SCRIPT = COMMON_JS + r'''// ------------------------------------------------------------------------------------------------ the skeleton
function drawSkel(){
  const G = D.skel.groups, BW = 222, pos = {}; let s = DEFS;
  G.forEach(g => { g.h = 38 + 14 * g.items.length; pos[g.id] = g; });
  D.skel.edges.forEach(([a, b]) => { const A = pos[a], B = pos[b]; if (!A || !B) return;
    const x1 = A.x + BW / 2, y1 = A.y + A.h / 2, x2 = B.x - BW / 2, y2 = B.y + B.h / 2, mx = (x1 + x2) / 2;
    const d = x2 > x1 + 5 ? `M${x1},${y1}C${mx},${y1} ${mx},${y2} ${x2 - 2},${y2}` : `M${A.x},${A.y + A.h}L${B.x},${B.y - 2}`;
    s += `<path d="${d}" fill="none" stroke="var(--muted)" stroke-width="1.5" marker-end="url(#ah)"/>`; });
  G.forEach(g => { const open = g.items.some(i => i.st === 'the sorry');
    s += `<rect x="${g.x - BW / 2}" y="${g.y}" width="${BW}" height="${g.h}" rx="9" fill="var(--panel)" stroke="${open ? 'var(--open)' : 'var(--line)'}" stroke-width="${open ? 2 : 1.2}"/>`;
    s += `<text class="ink" x="${g.x - BW / 2 + 8}" y="${g.y + 15}" style="font-size:12px;font-weight:650">${esc(g.id + ' · ' + g.title)}</text>`;
    s += `<text x="${g.x - BW / 2 + 8}" y="${g.y + 28}" style="font-size:10px">${esc(g.mods)}</text>`;
    g.items.forEach((it, k) => { const y = g.y + 42 + 14 * k, c = stCol(it.st);
      s += `<a href="index.html#/node/${esc(it.n)}"><g data-tip="<b>${esc(sh(it.n))}</b><br>${esc(it.st)}${it.mod ? '<br>module ' + esc(it.mod) : ''}"><circle cx="${g.x - BW / 2 + 12}" cy="${y - 4}" r="4" fill="${c}"/>`;
      s += `<text x="${g.x - BW / 2 + 21}" y="${y}" style="font-size:${Math.min(10.5, (BW - 30) / (0.6 * it.s.length)).toFixed(1)}px;fill:${it.st === 'the sorry' ? 'var(--open)' : 'var(--ink)'}">${esc(it.s)}</text></g></a>`; }); });
  s += `<g transform="translate(20,640)"><circle cx="6" cy="-4" r="4" fill="var(--sealed)"/><text x="14" y="0">proved</text><circle cx="76" cy="-4" r="4" fill="var(--live)"/><text x="84" y="0">from a sorry</text><circle cx="176" cy="-4" r="4" fill="var(--open)"/><text x="184" y="0">the sorry (a named open step)</text></g>`;
  $('skel').innerHTML = `<svg class="pic" viewBox="0 0 980 650" role="img" aria-label="The steps of the cube skeleton">${s}</svg>`;
}

// ------------------------------------------------------------------------------------------ 1 · doubling, sectors
function drawDbl(){
  const a = +$('da').value; $('dav').textContent = fmt(a, 3);
  const W = 520, H = 280, ox = 260, oy = 250, u = 30, X = c => ox + c * u, Yt = t => oy - t * u;
  let g = `<line class="axis" x1="${X(-8)}" y1="${oy}" x2="${X(8)}" y2="${oy}"/><line x1="${ox}" y1="${Yt(0)}" x2="${ox}" y2="${Yt(7.5)}" stroke="var(--open)" stroke-dasharray="5 4"/>`;
  g += `<text x="${X(8) - 4}" y="${oy - 6}" text-anchor="end">axis c</text><text x="${ox + 6}" y="${Yt(7.4)}">the mirror c = 0</text><text x="${X(-8) + 2}" y="${Yt(7.4)}">time ↑</text>`;
  const w = [[1.0, 1.2], [1.8, 2.4], [1.3, 3.6], [2.4, 4.4]];
  const pts = w.map(p => [p[0] + a, p[1]]);
  pts.forEach((p, i) => { g += `<circle cx="${X(p[0])}" cy="${Yt(p[1])}" r="6" fill="${C(1)}"/><circle cx="${X(-p[0])}" cy="${Yt(p[1])}" r="6" fill="var(--panel)" stroke="${C(2)}" stroke-width="2"/>`;
    g += `<line x1="${X(-p[0])}" y1="${Yt(p[1])}" x2="${X(p[0])}" y2="${Yt(p[1])}" class="gridl"/>`; });
  g += `<text x="${X(a + 2.6)}" y="${Yt(2)}" fill="${C(1)}">u: the word w</text><text x="${X(-a - 2.6)}" y="${Yt(2)}" text-anchor="end" fill="${C(2)}">θ_c w̄: reflected, conjugated</text>`;
  g += `<text x="${ox}" y="${Yt(5.6)}" text-anchor="middle" class="ink">the double v = Σ f̄ᵢ fⱼ (θ_c wᵢ, wⱼ)</text>`;
  g += `<text x="${ox}" y="${Yt(6.2)}" text-anchor="middle">the two copies are ${fmt(2 * (1 + a), 3)} apart along c</text>`;
  $('dbl').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}" role="img" aria-label="Doubling across a mirror">${g}</svg>`;
}
const PIECES = [
  {k: 'Z3', name: 'Z₃ = P₁⁺P₂⁺P₀⁺ z', how: 'fully even: the gap of the fully even sector applies directly (FullEvenGap)', col: 3},
  {k: 'U', name: 'P₀⁺U,  U = P₁⁻P₂⁺ z', how: 'U is split by the mirrors 1 and 2 only and is doubled across the mirror 0 (piece_bound0); ‖P₀⁺ x‖ ≤ ‖x‖', col: 4},
  {k: 'a', name: 'P₂⁻P₀⁺ z', how: 'split by the mirrors 0 and 2 only, doubled across the mirror 1 (piece_bound1)', col: 1},
  {k: 'b', name: 'P₂⁺P₀⁻ z', how: 'split by the mirrors 0 and 2 only, doubled across the mirror 1 (piece_bound1)', col: 2},
  {k: 'c', name: 'P₂⁻P₀⁻ z', how: 'split by the mirrors 0 and 2 only, doubled across the mirror 1 (piece_bound1)', col: 5}];
const pieceOf = (e0, e1, e2) => e0 > 0 && e1 > 0 && e2 > 0 ? 0 : e0 > 0 && e1 < 0 && e2 > 0 ? 1 : e0 > 0 && e2 < 0 ? 2 : e0 < 0 && e2 > 0 ? 3 : 4;
let octSel = [1, -1, 1];
function drawOct(){
  const W = 520, H = 250; let g = '';
  [1, -1].forEach((e2, L) => { const x0 = 30 + L * 255;
    g += `<text x="${x0 + 100}" y="18" text-anchor="middle" class="ink">mirror 2: ${e2 > 0 ? 'even (+)' : 'odd (−)'}</text>`;
    [1, -1].forEach((e1, r) => [1, -1].forEach((e0, c) => { const p = pieceOf(e0, e1, e2), x = x0 + 20 + c * 92, y = 34 + r * 92, sel = octSel[0] === e0 && octSel[1] === e1 && octSel[2] === e2;
      g += `<g data-s="${e0},${e1},${e2}" style="cursor:pointer"><rect x="${x}" y="${y}" width="84" height="84" rx="8" fill="${C(PIECES[p].col)}" fill-opacity="${sel ? 0.55 : 0.22}" stroke="${C(PIECES[p].col)}" stroke-width="${sel ? 2.5 : 1}"/>`;
      g += `<text x="${x + 42}" y="${y + 38}" text-anchor="middle" class="ink" style="font-size:13px">(${e0 > 0 ? '+' : '−'} ${e1 > 0 ? '+' : '−'} ${e2 > 0 ? '+' : '−'})</text><text x="${x + 42}" y="${y + 58}" text-anchor="middle">${esc(PIECES[p].k)}</text></g>`; }));
    g += `<text x="${x0 + 108}" y="230" text-anchor="middle">mirror 0: + | −   (rows: mirror 1 + / −)</text>`; });
  $('oct').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}" role="img" aria-label="The eight sectors of three mirrors">${g}</svg>`;
  $('oct').querySelectorAll('[data-s]').forEach(el => el.addEventListener('click', () => { octSel = el.getAttribute('data-s').split(',').map(Number); drawOct(); }));
  const p = PIECES[pieceOf(...octSel)];
  $('oct-text').textContent = `sector (${octSel.map(e => e > 0 ? '+' : '−').join(' ')}): in the piece ${p.name}\n${p.how}\nevery piece but Z₃ is odd under some mirror, so the vacuum misses its turned vector, and double_bound gives it √κ per step`;
}

// ---------------------------------------------------------------------------------------- 2 · the 48 chambers
const PERMS = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];
const CUBE = []; PERMS.forEach(p => [0, 1, 2, 3, 4, 5, 6, 7].forEach(f => CUBE.push({p, f: [f & 1 ? -1 : 1, f & 2 ? -1 : 1, f & 4 ? -1 : 1]})));
// the signed permutation sends axis j to axis p[j], reversing it when flipped: act(x)_{p[j]} = f_j x_j
const act = (g, x) => { const y = [0, 0, 0]; for (let j = 0; j < 3; j++) y[g.p[j]] = g.f[j] * x[j]; return y; };
const P0 = [3, 2, 1];
const POSROOT = [x => x[0], x => x[1], x => x[2], x => x[0] - x[1], x => x[0] - x[2], x => x[1] - x[2], x => x[0] + x[1], x => x[0] + x[2], x => x[1] + x[2]];
const parityOf = y => POSROOT.filter(f => f(y) < 0).length % 2;
const LAM = [x => x[2], x => x[0] - x[1], x => x[1] - x[2]];
const REFL = [x => [x[0], x[1], -x[2]], x => [x[1], x[0], x[2]], x => [x[0], x[2], x[1]]];
const FOLDS = [2, 1, 0, 2, 1, 0, 2, 1, 0];   // comp walls = w0.foldP ∘ w1.foldP ∘ … ∘ w2.foldP: the last wall of the list acts first
const foldP = (i, y) => LAM[i](y) > 0 ? y : REFL[i](y);
const key = y => y.join(',');
function drawHz(){
  const hs = CUBE.map(g => { const y = act(g, P0); return {h: 2 * y[0] + 14 * y[1] + 23 * y[2], par: parityOf(y), y}; }).sort((a, b) => a.h - b.h);
  const lo = hs[0].h, hi = hs[47].h, W = 540, H = 120, X = v => 20 + (v - lo) / (hi - lo) * (W - 40);
  let g = `<line class="axis" x1="20" y1="60" x2="${W - 20}" y2="60"/>`;
  hs.forEach((t, k) => { g += `<line x1="${X(t.h)}" y1="${t.par ? 40 : 60}" x2="${X(t.h)}" y2="${t.par ? 60 : 80}" stroke="${t.par ? C(2) : C(1)}" stroke-width="2" data-tip="hZ = ${t.h} for the copy (${t.y.join(', ')})"/>`; });
  g += `<text x="20" y="104">${lo}</text><text x="${W - 20}" y="104" text-anchor="end">${hi}</text><text x="${W / 2}" y="104" text-anchor="middle">hZ(g) = 2x + 14y + 23z at the copy (x, y, z); up: odd, down: even</text>`;
  $('hz').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}" role="img" aria-label="The 48 heights">${g}</svg>`;
  let mg = Infinity; for (let k = 1; k < 48; k++) mg = Math.min(mg, hs[k].h - hs[k - 1].h);
  $('st-hz').innerHTML = stat(String(new Set(hs.map(t => t.h)).size), 'distinct heights of 48') + stat(String(mg), 'smallest gap between heights') + stat('2² + 14² + 23² = ' + (4 + 196 + 529), '= 27² = ' + 27 * 27);
}
function drawKt(){
  const ang = +$('kta').value * Math.PI / 180; $('ktv').textContent = $('kta').value + '°';
  const W = 540, H = 230, F = frame(W, H, -3.2, 3.2, -2.6, 2.6, 14), p = [2.2 * Math.cos(ang), 2.2 * Math.sin(ang)], t = (p[0] - p[1]) / Math.SQRT2, q = [p[1], p[0]];
  let g = `<line class="axis" x1="${F.X(-3.2)}" y1="${F.Y(0)}" x2="${F.X(3.2)}" y2="${F.Y(0)}"/><line class="axis" x1="${F.X(0)}" y1="${F.Y(-2.6)}" x2="${F.X(0)}" y2="${F.Y(2.6)}"/>`;
  g += `<polygon points="${F.X(-2.6)},${F.Y(-2.6)} ${F.X(2.6)},${F.Y(2.6)} ${F.X(3.2)},${F.Y(2.6)} ${F.X(3.2)},${F.Y(-2.6)}" fill="${C(3)}" fill-opacity="0.08"/>`;
  g += `<line x1="${F.X(-2.6)}" y1="${F.Y(-2.6)}" x2="${F.X(2.6)}" y2="${F.Y(2.6)}" stroke="${C(2)}" stroke-width="1.6" stroke-dasharray="6 4"/><text x="${F.X(2.3)}" y="${F.Y(2.45)}" fill="${C(2)}" text-anchor="end">x₀ = x₁</text>`;
  g += `<line x1="${F.X(0)}" y1="${F.Y(0)}" x2="${F.X(1.5)}" y2="${F.Y(-1.5)}" stroke="${C(3)}" stroke-width="2" marker-end="url(#ah)"/><text x="${F.X(1.6)}" y="${F.Y(-1.7)}" fill="${C(3)}">new time (1, −1)/√2</text>`;
  g += `<line x1="${F.X(p[0])}" y1="${F.Y(p[1])}" x2="${F.X(q[0])}" y2="${F.Y(q[1])}" class="gridl"/><circle cx="${F.X(p[0])}" cy="${F.Y(p[1])}" r="6" fill="${C(1)}"/><circle cx="${F.X(q[0])}" cy="${F.Y(q[1])}" r="6" fill="var(--panel)" stroke="${C(1)}" stroke-width="2"/>`;
  g += `<text x="${F.X(3.1)}" y="${F.Y(0) - 6}" text-anchor="end">x₀</text><text x="${F.X(0) + 6}" y="${F.Y(2.45)}">x₁</text>`;
  g += `<text x="14" y="${H - 8}" class="ink">the point (${fmt(p[0], 3)}, ${fmt(p[1], 3)}): turned time (x₀ − x₁)/√2 = ${fmt(t, 3)}${t > 0 ? '  (positive: the side x₀ > x₁)' : t < 0 ? '  (negative)' : ''}; its mirror: ${fmt(-t, 3)}</text>`;
  $('kt').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}" role="img" aria-label="The half-step turn">${DEFS}${g}</svg>`;
}

// ------------------------------------------------- 1 · the cube group on one time slice (ParitySwap, DiagonalPositivity, CubeAction, CubePlaquettes)
const WORD = [[1.6, 1.3, 0.5], [1.9, 1.0, 0.8], [2.05, 1.35, 0.45]];   // a word near a·(3, 2, 1), a = 0.6: each coordinate within a/2 (NearPt)
const wrap5 = x => { const y = ((Math.round(x) % 5) + 5) % 5; return y > 2 ? y - 5 : y; };   // the symmetric lift on ZMod 5 (valMinAbs; odd, as 5 is odd)
const detOf = g => { let inv = 0; for (let i = 0; i < 3; i++) for (let j = i + 1; j < 3; j++) if (g.p[i] > g.p[j]) inv++; return (inv % 2 ? -1 : 1) * g.f[0] * g.f[1] * g.f[2]; };
let gPerm = PERMS[0], gFlip = [1, 1, 1], gObj = 'word', gDir = 0, gTog = {mir: true, diag: true, diag6: false, all: false}, SG = null;
function gObject(g){
  if (gObj === 'word') return {pts: WORD, img: WORD.map(x => act(g, x))};
  if (gObj === 'link'){ const v = [1, 1, -1], e = [0, 0, 0]; e[gDir] = 1; const gv = act(g, v).map(wrap5); return {pts: [v, add3(v, e)], img: [gv, add3(gv, act(g, e))], v, e}; }
  const i = gDir, j = (gDir + 1) % 3, v = [0, 1, -1], ei = [0, 0, 0], ej = [0, 0, 0]; ei[i] = 1; ej[j] = 1;
  const P = [v, add3(v, ei), add3(add3(v, ei), ej), add3(v, ej)], gv = act(g, v), shift = gv.map(x => wrap5(x) - x);
  return {pts: P, img: P.map(x => add3(act(g, x), shift)), i, j};
}
function objItems(items, o, pts, col, alpha, big){
  if (gObj === 'word'){ pts.forEach((p, k) => { items.push({t: 'p', p, r: big ? (k ? 4 : 6.5) : 2.4, c: col, a: alpha, lift: 0.05}); if (k) items.push({t: 'l', p: [pts[k - 1], p], c: col, w: big ? 2 : 1, a: alpha}); }); return; }
  if (gObj === 'link'){ items.push({t: 'l', p: pts, c: col, w: big ? 4 : 1.2, a: alpha, lift: 0.05}); if (big){ items.push({t: 'p', p: pts[0], r: 5, c: col}); arrowHead(items, pts[0], pts[1], [0.3, 0.5, 0.8], col, 0.7, 3); } return; }
  const nv = nrm3(cross3(sub3(pts[1], pts[0]), sub3(pts[3], pts[0])));
  items.push({t: 'f', p: [pts[0], pts[1], pts[2]], c: col, a: big ? 0.55 : 0.12, e: 0}, {t: 'f', p: [pts[0], pts[2], pts[3]], c: col, a: big ? 0.55 : 0.12, e: 0});
  if (big) for (let k = 0; k < 4; k++){ const a = pts[k], b = pts[(k + 1) % 4]; items.push({t: 'l', p: [a, b], c: col, w: 2.4, lift: 0.04}); arrowHead(items, a, b, nv, col); }
}
function drawG(){
  btns('permb', PERMS, gPerm, v => { gPerm = v; drawG(); }, p => '(' + p.join(', ') + ')');
  $('flipb').innerHTML = [0, 1, 2].map(j => `<button class="btn${gFlip[j] < 0 ? ' on' : ''}" data-j="${j}">axis ${j}</button>`).join(' ');
  $('flipb').querySelectorAll('button').forEach(b => b.addEventListener('click', () => { const j = +b.dataset.j; gFlip[j] = -gFlip[j]; drawG(); }));
  btns('objb', ['word', 'link', 'plaquette'], gObj, v => { gObj = v; drawG(); });
  btns('dirb', [0, 1, 2], gDir, v => { gDir = v; drawG(); }, v => gObj === 'plaquette' ? 'plane (' + v + ', ' + ((v + 1) % 3) + ')' : 'axis ' + v);
  [['tg-mir', 'mir'], ['tg-diag', 'diag'], ['tg-diag6', 'diag6'], ['tg-all', 'all']].forEach(([id, k]) => $(id).classList.toggle('on', gTog[k]));
  const g = {p: gPerm, f: gFlip}, items = [], ink = cssRGB('--ink'), muted = cssRGB('--muted'), cs = [cssRGB('--c1'), cssRGB('--c3'), cssRGB('--c4')], c2 = cssRGB('--c2'), c6 = cssRGB('--c6'), c5 = cssRGB('--c5');
  const B = 2.5, box = [[-B, -B, -B], [B, -B, -B], [B, B, -B], [-B, B, -B], [-B, -B, B], [B, -B, B], [B, B, B], [-B, B, B]];
  [[0, 1], [1, 2], [2, 3], [3, 0], [4, 5], [5, 6], [6, 7], [7, 4], [0, 4], [1, 5], [2, 6], [3, 7]].forEach(([a, b]) => items.push({t: 'l', p: [box[a], box[b]], c: muted, a: 0.5}));
  for (let x = -2; x <= 2; x++) for (let y = -2; y <= 2; y++) for (let z = -2; z <= 2; z++) items.push({t: 'p', p: [x, y, z], r: 1.4, c: muted, a: 0.45});
  const quad = (P, col, a) => { items.push({t: 'f', p: [P[0], P[1], P[2]], c: col, a, e: 0}, {t: 'f', p: [P[0], P[2], P[3]], c: col, a, e: 0}); };
  if (gTog.mir) [0, 1, 2].forEach(j => { const P = [[-B, -B], [B, -B], [B, B], [-B, B]].map(([u, w]) => { const x = [0, 0, 0], o = [0, 1, 2].filter(k => k !== j); x[o[0]] = u; x[o[1]] = w; return x; }); quad(P, cs[j], 0.13);
    const lab = [0, 0, 0]; lab[j] = 0; lab[(j + 1) % 3] = B; lab[(j + 2) % 3] = B; items.push({t: 's', p: lab, s: 'x' + '₀₁₂'[j] + ' = 0', c: cs[j]}); });
  const diag = (a, b, s, al) => { const P = [[-B, -B], [B, -B], [B, B], [-B, B]].map(([t, u]) => { const x = [0, 0, 0], c = 3 - a - b; x[a] = t; x[b] = s * t; x[c] = u; return x; }); quad(P, c2, al); };
  if (gTog.diag6) [[0, 1], [0, 2], [1, 2]].forEach(([a, b]) => [1, -1].forEach(s => { if (!(a === 0 && b === 1 && s === 1)) diag(a, b, s, 0.07); }));
  if (gTog.diag){ diag(0, 1, 1, 0.16); items.push({t: 's', p: [B, B, B], s: 'x₀ = x₁', c: c2});
    const nv = act({p: gPerm, f: gFlip}, [1, -1, 0]), ab = [0, 1, 2].filter(k => nv[k] !== 0);
    if (!(ab[0] === 0 && ab[1] === 1 && nv[0] === -nv[1])){ diag(ab[0], ab[1], -nv[ab[0]] / nv[ab[1]], 0.2); const lp = [0, 0, 0]; lp[ab[0]] = -B; lp[ab[1]] = -B * (-nv[ab[0]] / nv[ab[1]]); lp[3 - ab[0] - ab[1]] = B; items.push({t: 's', p: lp, s: 'g(x₀ = x₁)', c: c2}); } }
  [0, 1, 2].forEach(j => { const e = [0, 0, 0]; e[j] = B + 0.4; items.push({t: 'l', p: [[0, 0, 0], e], c: ink, a: 0.6, w: 1.2}, {t: 's', p: e, s: 'axis ' + j, c: ink}); });
  const o = gObject(g);
  if (gTog.all) CUBE.forEach(h => objItems(items, o, gObject(h).img, c5, 0.5, false));
  objItems(items, o, o.pts, cssRGB('--c1'), 1, true); objItems(items, o, o.img, c2, 1, true);
  SG.render(items);
  const d = detOf(g), names = [0, 1, 2].map(j => 'axis ' + j + ' → ' + (gFlip[j] < 0 ? '−' : '') + 'axis ' + gPerm[j]);
  let txt = `g: ${names.join(', ')};  det g = ${d > 0 ? '+1' : '−1'} (the parity of its chamber: ${d > 0 ? 'even' : 'odd'})`;
  const isMirror = gPerm.every((q, j) => q === j) && gFlip.filter(f => f < 0).length === 1;
  if (isMirror) txt += `\nthis is the mirror of the axis ${gFlip.findIndex(f => f < 0)} (ParitySwap.swap)`;
  if (gObj === 'word') txt += `\nthe word (blue) and its image (orange): tokens ${o.img.map(x => '(' + x.map(v => fmt(v, 3)).join(', ') + ')').join(', ')}`;
  if (gObj === 'link'){ const pi = gPerm[gDir], fl = gFlip[gDir] < 0, site = act(g, o.v).map(wrap5); if (fl) site[pi] = wrap5(site[pi] - 1);
    txt += `\nthe link (v, i) = ((${o.v.join(', ')}), ${gDir}) and its image from g·v = (${o.img[0].join(', ')})\nleafMove g X at (v, i) = X(sliceSite, π(i))${fl ? '⁻¹' : ''}, sliceSite = (${site.join(', ')}), π(i) = ${pi}${fl ? ': the direction is flipped, the link is read backwards' : ''}  (pull_slice)`; }
  if (gObj === 'plaquette'){ const orient = P => { const nv = cross3(sub3(P[1], P[0]), sub3(P[3], P[0])), c = [0, 1, 2].find(k => Math.abs(nv[k]) > 1e-9), ab = [0, 1, 2].filter(k => k !== c);
      return {ab, s: nv[c] * (c === 1 ? -1 : 1) > 0 ? '+' : '−'}; }, A0 = orient(o.pts), A1 = orient(o.img);
    txt += `\nthe plaquette at (${o.pts[0].join(', ')}) in the plane (${A0.ab.join(', ')}), loop orientation ${A0.s}, goes to the face at (${o.img[0].join(', ')}) in the plane (${A1.ab.join(', ')}), loop orientation ${A1.s} (orientation: the sign against e_a × e_b, a < b)\nthe moved face carries the original's holonomy, conjugated and inverted, which their price ignores (price_connect_move, potential_cubeSmul)`; }
  $('g-text').textContent = txt;
}

// ---------------------------------------------------------------------- 2 · the chessboard: chambers and copies
let SC = null, chSel = 47, foldStep = 0;
const copyOf = g => { const w = WORD.map(x => act(g, x)); return parityOf(act(g, P0)) ? w.slice().reverse() : w; };   // CubeChessboard.copy: odd g, act g (conjugate X.reverse)
const onSurf = (x, R = 2.04) => { const m = Math.max(...x.map(Math.abs)); return x.map(v => v * R / m); };
function foldPath(){ let z = act(CUBE[chSel], P0); const path = [z]; for (let k = 0; k < foldStep; k++){ z = foldP(FOLDS[k], z); path.push(z); } return path; }
function drawC(){
  const items = [], odd = cssRGB('--c4'), even = cssRGB('--soft'), c1 = cssRGB('--c1'), c2 = cssRGB('--c2'), ink = cssRGB('--ink');
  CUBE.forEach((g, i) => { const A = act(g, [2, 0, 0]), Bv = act(g, [2, 2, 0]), Cv = act(g, [2, 2, 2]), par = parityOf(act(g, P0));
    items.push({t: 'f', p: [A, Bv, Cv], c: par ? odd : even, a: 1, e: 0.6, w: 0.7, id: i});
    if (i === 0 || i === chSel) [[A, Bv], [Bv, Cv], [Cv, A]].forEach(([a, b]) => items.push({t: 'l', p: [a.map(v => v * 1.01), b.map(v => v * 1.01)], c: i === 0 ? c2 : c1, w: 3, lift: 0.2}));
    const w = copyOf(g).map(x => onSurf(x)); w.forEach((p, k) => { items.push({t: 'p', p, r: k ? 2.6 : 4.2, c: ink, hollow: !!par, lift: 0.25}); if (k) items.push({t: 'l', p: [w[k - 1], p], c: ink, w: 1.3, lift: 0.22}); }); });
  const path = foldPath(); if (path.length > 1) for (let k = 1; k < path.length; k++) items.push({t: 'l', p: [onSurf(path[k - 1], 2.1), onSurf(path[k], 2.1)], c: c2, w: 3, lift: 0.3});
  if (foldStep) items.push({t: 'p', p: onSurf(path[path.length - 1], 2.1), r: 7, c: c2, lift: 0.35});
  SC.render(items);
  const ys = CUBE.map(g => act(g, P0)), distinct = new Set(ys.map(key)).size, nodd = ys.filter(y => parityOf(y)).length;
  let all = 0, most = 0; ys.forEach(y => { let z = y, k = 0; FOLDS.forEach(i => { const z2 = foldP(i, z); if (key(z2) !== key(z)) k++; z = z2; }); if (key(z) === key(P0)) all++; most = Math.max(most, k); });
  const nb = CUBE.map((g, i) => [0, 1, 2].map(w => { const y = REFL[w](act(g, P0)); return CUBE.findIndex(h => key(act(h, P0)) === key(y)); }));
  const chess = nb.every((ns, i) => ns.every(j => parityOf(act(CUBE[j], P0)) !== parityOf(act(CUBE[i], P0))));
  $('st48').innerHTML = stat(String(CUBE.length), 'signed permutations of the three axes') + stat(String(distinct), 'distinct copies g·(3,2,1)') + stat(nodd + ' / ' + (48 - nodd), 'odd / even chambers')
    + stat(chess ? 'yes' : 'NO', 'a wall reflection changes the parity (parity_reflC)') + stat(all + ' of 48', 'folded to the fundamental chamber') + stat(String(most), 'most reflections any chamber needs');
}
function foldText(){ const y0 = act(CUBE[chSel], P0); let z = y0, lines = [`chamber with copy g·(3,2,1) = (${y0.join(', ')}), parity ${parityOf(y0) ? 'odd: the copy is reversed and conjugated' : 'even'}`];
  const names = ['x₂ = 0', 'x₀ = x₁', 'x₁ = x₂'];
  for (let k = 0; k < foldStep; k++){ const i = FOLDS[k], z2 = foldP(i, z); lines.push(`fold ${k + 1} across ${names[i]}: ${key(z2) === key(z) ? 'already on the positive side' : 'reflected to (' + z2.join(', ') + ')'}`); z = z2; }
  if (foldStep >= 9) lines.push(key(z) === key(P0) ? 'the fundamental chamber x₀ > x₁ > x₂ > 0 (comp_walls)' : 'NOT the fundamental chamber');
  $('foldtxt').textContent = lines.join('\n'); }

// ---------------------------------------------------------------------------------------- 3 · the exponent chain
function drawChain(){
  const n = +$('nr').value; $('nrv').textContent = fmt(n, 3);
  const steps = [
    ['ratio on the labelled states, per lattice step', `φ^(−n·a) = φ^(−${fmt(n, 3)}·a)`, 'CubeTransferGapFamily C o (n log φ)'],
    ['LatticeCubeGapAbove at the time ½ + ½', `κ = φ^(−${fmt(n, 3)}) = ${fmt(Math.pow(PHI, -n))}`, 'latticeCubeGapAbove_golden'],
    ['GapAboveOn, mixed cube-fixed vectors, step ½', `κ = φ^(−${fmt(n, 3)}) = ${fmt(Math.pow(PHI, -n))}`, 'gapAboveOn_golden'],
    ['CubeGap, selected phase, step ½ (√κ)', `φ^(−${fmt(n / 2, 3)}) = ${fmt(Math.pow(PHI, -n / 2))}`, 'cubeGap_golden'],
    ['every word: square norm off the vacuum, per half unit', `φ^(−${fmt(n / 48, 3)}) = ${fmt(Math.pow(PHI, -n / 48))}`, 'word_golden'],
    ['DiagonalDecay of the selected phase at the rate', `n log φ / 48 = ${fmt(n * LPHI / 48)}`, 'diagonalDecay_golden']];
  let g = ''; const W = 540, H = 66 * steps.length + 10;
  steps.forEach((st, k) => { const y = 8 + 66 * k;
    g += `<rect x="10" y="${y}" width="${W - 20}" height="50" rx="8" fill="var(--soft)" stroke="var(--line)"/><text class="ink" x="22" y="${y + 19}" style="font-weight:650">${esc(st[0])}</text>`;
    g += `<text x="22" y="${y + 38}" style="font-family:var(--mono)">${esc(st[1])}</text><text x="${W - 22}" y="${y + 38}" text-anchor="end" fill="var(--sealed)">${esc(st[2])}</text>`;
    if (k < steps.length - 1) g += `<line x1="${W / 2}" y1="${y + 50}" x2="${W / 2}" y2="${y + 64}" stroke="var(--muted)" stroke-width="1.5" marker-end="url(#ah)"/>`; });
  $('chain').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}" role="img" aria-label="The exponent chain">${DEFS}${g}</svg>`;
  const s1 = [], s2 = [], s3 = []; for (let k = 0; k <= 200; k++){ const t = k * 0.25; s1.push([t, Math.exp(-n * LPHI * t)]); s2.push([t, Math.exp(-n / 24 * LPHI * t)]); s3.push([t, Math.exp(-n / 48 * LPHI * t)]); }
  const ymin = Math.max(1e-30, Math.exp(-n * LPHI * 50) * 0.1);
  plot($('expo'), {w: 560, h: 290, x: {min: 0, max: 50, label: 'physical time t'}, y: {min: Math.max(ymin, 1e-30), max: 2, log: true, label: 'contraction', fmt: lfmt, ticks: lticks(Math.max(ymin, 1e-30), 2)},
    series: [{pts: s1, line: true, color: C(2)}, {pts: s2, line: true, color: C(1)}, {pts: s3, line: true, color: C(1), dash: true}]});
  $('expo').insertAdjacentHTML('beforeend', `<div class="legend"><span style="color:${C(2)}"><i class="ln"></i>A₁g ratio φ^(−nt)</span><span style="color:${C(1)}"><i class="ln"></i>word, square norm φ^(−nt/24)</span><span style="color:${C(1)}"><i class="ln"></i>dashed: word, norm φ^(−nt/48)</span></div>`);
  $('st-expo').innerHTML = stat(fmt(n * LPHI), 'A₁g rate n log φ per unit time') + stat(fmt(n * LPHI / 48), 'word decay rate n log φ / 48') + stat('48', 'the chessboard\'s copies: the ratio of the two rates');
}

// -------------------------------------------------------------------------------------- 4 · slice, blocks, seam
// -------------------------------------------- 4 · the split by a commuting projection, on a model of the symmetrised quadrature
function heat2d(id, M, mark){
  const cv = $(id), n = M.length, W = cv.width || 440, cell = W / n, g = cv.getContext('2d'), ink = cssRGB('--ink'), panel = cssRGB('--panel'), c2 = cssRGB('--c2');
  let mx = 0; M.forEach(r => r.forEach(v => { mx = Math.max(mx, Math.abs(v)); })); const lo = Math.log10(mx) - 6;
  g.fillStyle = rgba(panel, 1); g.fillRect(0, 0, W, W);
  for (let a = 0; a < n; a++) for (let b = 0; b < n; b++){ const v = Math.abs(M[a][b]); if (v < mx * 1e-13) continue; const t = Math.max(0, Math.min(1, (Math.log10(v) - lo) / 6));
    g.fillStyle = rgba(mix(panel, ink, 0.08 + 0.92 * t), 1); g.fillRect(a * cell, b * cell, Math.ceil(cell), Math.ceil(cell)); }
  if (mark){ g.strokeStyle = rgba(c2, 1); g.lineWidth = 3; g.strokeRect(0, 0, mark * cell + 1, mark * cell + 1); g.lineWidth = 1.2; g.strokeRect(mark * cell, mark * cell, W - mark * cell, W - mark * cell);
    g.fillStyle = rgba(c2, 1); g.font = '12px ' + getComputedStyle(document.body).fontFamily; g.fillText('← the cube-fixed block (' + mark + ' × ' + mark + ')', mark * cell + 6, 14); g.fillText('0', W * 0.6, mark * cell * 0.6 + 4); }
}
function topEig(M, idx){ let x = idx.map(() => 1), lam = 0; for (let it = 0; it < 300; it++){ const y = idx.map(a => idx.reduce((s, b, k) => s + M[a][b] * x[k], 0)); lam = Math.hypot(...y); x = y.map(v => v / (lam || 1)); } return lam; }
function drawBlocksM(){
  const T3 = [[1.0, 0.6, 0.2], [0.4, 0.3, 0.9], [0.8, 0.8, 0.1]], m = 1 / 3, G = CUBE.length, n = 3 * G;
  const tag = []; for (let gi = 0; gi < G; gi++) for (let i = 0; i < 3; i++) tag.push(act(CUBE[gi], T3[i]));   // the index (g, i) = 3g + i, tag g·tᵢ
  const S = tag.map(x => tag.map(y => { const d = sub3(x, y); return (m / G) * Math.exp(-(d[0] * d[0] + d[1] * d[1] + d[2] * d[2])); }));
  // the group law, read from the action on (3, 2, 1): f g is the element whose copy is f(g·(3, 2, 1))
  const idOf = {}; CUBE.forEach((g, i) => { idOf[key(act(g, P0))] = i; }); const mul = (f, gi) => idOf[key(act(CUBE[f], act(CUBE[gi], P0)))];
  let inv = 0; for (let f = 0; f < G; f += 5) for (let a = 0; a < n; a++) for (let b = 0; b < n; b += 7){ const fa = 3 * mul(f, Math.floor(a / 3)) + a % 3, fb = 3 * mul(f, Math.floor(b / 3)) + b % 3; inv = Math.max(inv, Math.abs(S[fa][fb] - S[a][b])); }
  // P = avgMat: (P x)(g, i) = mean over g′ of x(g′, i); commutation with S
  let comm = 0; for (let a = 0; a < n; a++) for (let b = 0; b < n; b++){ let ps = 0, sp = 0; for (let h = 0; h < G; h++){ ps += S[3 * h + a % 3][b]; sp += S[a][3 * h + b % 3]; } comm = Math.max(comm, Math.abs(ps / G - sp / G)); }
  // the adapted basis: for each tile the constant vector over the 48 (cube-fixed), then the Helmert vectors orthogonal to it
  const Q = []; for (let i = 0; i < 3; i++){ const q = new Array(n).fill(0); for (let h = 0; h < G; h++) q[3 * h + i] = 1 / Math.sqrt(G); Q.push(q); }
  for (let i = 0; i < 3; i++) for (let k = 1; k < G; k++){ const q = new Array(n).fill(0), c = 1 / Math.sqrt(k * (k + 1)); for (let h = 0; h < k; h++) q[3 * h + i] = c; q[3 * k + i] = -k * c; Q.push(q); }
  const QS = Q.map(q => { const r = new Array(n).fill(0); for (let a = 0; a < n; a++) if (q[a]) for (let b = 0; b < n; b++) r[b] += q[a] * S[a][b]; return r; });
  const Bm = QS.map(r => Q.map(q => { let s = 0; for (let b = 0; b < n; b++) if (q[b]) s += r[b] * q[b]; return s; }));
  let off = 0; for (let a = 0; a < 3; a++) for (let b = 3; b < n; b++) off = Math.max(off, Math.abs(Bm[a][b]), Math.abs(Bm[b][a]));
  const fix = [0, 1, 2], rest = []; for (let a = 3; a < n; a++) rest.push(a);
  const l0 = topEig(Bm, fix), l1 = topEig(Bm, rest);
  heat2d('cvM1', S, 0); heat2d('cvM2', Bm, 3);
  $('st-blocks').innerHTML = stat(fmt(inv, 2), 'max |S((fg,i),(fh,j)) − S((g,i),(h,j))| (symSample_move)') + stat(fmt(comm, 2), 'max |PS − SP| (avgMat_comm)') + stat(fmt(off, 2), 'largest weight between the blocks (reach)')
    + stat(fmt(l0, 5), 'top eigenvalue, cube-fixed block') + stat(fmt(l1, 5), 'top eigenvalue, the other block') + stat(l0 >= l1 ? 'fixed block' : 'NOT the fixed block', 'where the top is (vacuum_fixed)');
}

function drawSeam(){
  const n = +$('sn').value; $('snv').textContent = n;
  const vma = y => (2 * y <= n ? y : y - n), W = 540, H = 170, X = v => 270 + v * (440 / n);
  let g = `<line class="axis" x1="${X(-n / 2) - 10}" y1="70" x2="${X(n / 2) + 10}" y2="70"/>`;
  for (let y = 0; y < n; y++){ const l = vma(y), ln = vma((n - y) % n), odd = ln === -l, seam = 2 * y === n;
    g += `<circle cx="${X(l)}" cy="70" r="${seam ? 8 : 5}" fill="${seam ? C(2) : C(1)}"/><text x="${X(l)}" y="52" text-anchor="middle" class="ink">${y}</text><text x="${X(l)}" y="94" text-anchor="middle">${l}</text>`;
    if (!odd) g += `<text x="${X(l)}" y="118" text-anchor="middle" fill="${C(2)}">−y = y</text>`; }
  g += `<text x="14" y="146">top: the residue y mod ${n}; below: its lift valMinAbs y. The lift is odd (lift(−y) = −lift(y)) at every residue${n % 2 ? ': n is odd, there is no seam' : ' but y = ' + n / 2 + ', the seam 2y = n'}.</text>`;
  $('seam').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}" role="img" aria-label="The seam of the torus">${g}</svg>`;
}
function drawQslab(){
  const w = +$('qw').value; $('qk').max = w; const k = Math.min(+$('qk').value, w); $('qwv').textContent = w; $('qkv').textContent = k;
  const n = 4 * w, R = n - 2 * w - 2 * k, segs = [['slab D', w, C(1)], ['its reflection', w, C(4)], ['shift k', k, C(5)], ['free R', R, C(3)], ['shift k', k, C(5)]];
  const W = 540, H = 250, cx = 140, cy = 125, r = 95; let g = '', a = -Math.PI / 2;
  segs.forEach(([lab, len, col]) => { if (len <= 0) return; const b = a + 2 * Math.PI * len / n, la = (b - a) > Math.PI ? 1 : 0;
    g += `<path d="M${cx + r * Math.cos(a)},${cy + r * Math.sin(a)} A${r},${r} 0 ${la} 1 ${cx + r * Math.cos(b)},${cy + r * Math.sin(b)}" fill="none" stroke="${col}" stroke-width="16"/>`;
    const m = (a + b) / 2; g += `<text x="${cx + (r + 24) * Math.cos(m)}" y="${cy + (r + 24) * Math.sin(m) + 4}" text-anchor="middle" fill="${col}">${esc(lab)}</text>`; a = b; });
  g += `<text x="${cx}" y="${cy + 4}" text-anchor="middle" class="ink">period n = ${n}</text>`;
  g += `<text x="290" y="70" class="ink">4w = n:  4·${w} = ${n}</text><text x="290" y="94">2w + (R + 2k) = n:  ${2 * w} + (${R} + ${2 * k}) = ${n}</text>`;
  g += `<text x="290" y="130" class="ink">so 2·(2w) = ${4 * w} = n and</text><text x="290" y="150" class="ink">2·(R + 2k) = ${2 * (R + 2 * k)} = n</text><text x="290" y="180">the slab and its reflection: half;</text><text x="290" y="198">the free part and the shifts: half</text>`;
  $('qslab').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}" role="img" aria-label="The quarter slab">${g}</svg>`;
}

// ---------------------------------------------------------------------------------------------- 5 · the rung
const braid = m => Math.pow(PHI, 2 * m) + Math.pow(PHI, -2 * m);
function model(){ const r1 = +$('r1').value, m1 = +$('m1').value, r2 = +$('r2').value, m2 = +$('m2').value; return {r1, m1, r2, m2, s: M => 1 + m1 * Math.pow(r1, M) + m2 * Math.pow(r2, M)}; }
function rungParts(s, s2, rho, N){ return {lhs: (s * s - s2) * s * s, rhs: 2 * Math.pow(rho, N) * s2 * s2, q: (s * s - s2) * s * s / (s2 * s2)}; }
function drawRung(){
  const mo = model(), N = +$('Np').value, na = +$('na').value, rho = Math.pow(PHI, -na);
  $('r1v').textContent = fmt(mo.r1, 3); $('m1v').textContent = mo.m1; $('r2v').textContent = fmt(mo.r2, 3); $('m2v').textContent = mo.m2; $('Nv').textContent = N; $('nav').textContent = fmt(na, 3);
  const q = [], rr = []; let first = null;
  for (let M = 1; M <= 60; M++){ const p = rungParts(mo.s(M), mo.s(2 * M), rho, M); q.push([M, p.q]); rr.push([M, 2 * Math.pow(rho, M)]); if (first === null && p.lhs < p.rhs) first = M; }
  const ymin = Math.max(1e-40, Math.min(...q.map(p => p[1]).filter(v => v > 0), ...rr.map(p => p[1])) / 3);
  const P = rungParts(mo.s(N), mo.s(2 * N), rho, N), holds = P.lhs < P.rhs;
  plot($('rung'), {w: 560, h: 290, x: {min: 0, max: 60, label: 'period N'}, y: {min: ymin, max: 40, log: true, label: 'value', fmt: lfmt, ticks: lticks(ymin, 40)},
    series: [{pts: q, line: true, color: C(1), r: 2}, {pts: rr, line: true, color: C(2), dash: true}], marks: [{x: N, y: P.q, label: holds ? 'holds' : 'fails', color: holds ? 'var(--sealed)' : 'var(--open)'}]});
  $('rung').insertAdjacentHTML('beforeend', `<div class="legend"><span style="color:${C(1)}"><i class="ln"></i>(s_N² − s_2N) s_N² / s_2N²</span><span style="color:${C(2)}"><i class="ln"></i>dashed: 2 φ^(−n a N)</span></div>`);
  const top2 = Math.max(mo.r1, mo.m2 > 0 ? mo.r2 : 0), check = !holds || top2 <= rho + 1e-12;
  const s = mo.s(N), s2 = mo.s(2 * N), OA = (s * s - s2) / 2, sA = s * s / OA, uA = Math.sqrt(sA), tA = sA - 2;
  let mmax = 0; while (braid(mmax + 1) <= tA && mmax < 400) mmax++;
  $('st-rung').innerHTML = stat(holds ? 'holds' : 'fails', 'the rung at N = ' + N) + stat(first === null ? 'none ≤ 60' : String(first), 'first period where it holds')
    + stat(fmt(rho, 4), 'ρ = φ^(−n a)') + stat(check ? (holds ? 'yes: ' + fmt(top2, 3) + ' ≤ ' + fmt(rho, 3) : 'not asked') : 'NO', 'ratio_of_traces: every other level ≤ ρ')
    + stat(fmt(uA, 5), 'u_N') + stat(fmt(tA, 5), 't_N = u_N² − 2 = sA − 2') + stat(String(mmax), 'highest braid rung m with braid m ≤ t_N');
  if (mo.m1 === 1 && mo.m2 === 0){ const x = Math.pow(mo.r1, N / 2), s2N = mo.s(4 * N), O2 = (s2 * s2 - s2N) / 2, u2 = Math.sqrt(s2 * s2 / O2);
    $('st-rung').insertAdjacentHTML('beforeend', stat(fmt(x + 1 / x, 6), 'two levels: x + 1/x, x = r₁^(N/2)') + stat(fmt(u2, 6) + ' = ' + fmt(uA * uA - 2, 6), 'u_2N = u_N² − 2 (pair_u_double)')); }
  drawTouch(); drawTw(); drawK();
}
function drawTouch(){
  const mo = model(), N = +$('Np').value, na = +$('na').value, rho = Math.pow(PHI, -na), s = mo.s(N), s2 = mo.s(2 * N), M = s / 2, a2 = (s * s - s2) / 2, a = Math.sqrt(a2), ca = M / a;
  const out = [], inn = [], cmax = Math.max(ca * 1.15, 1.3);
  for (let k = 0; k <= 300; k++){ const c = k * cmax / 300, d = M * M - a2 * c * c; if (d < 0) continue; out.push([c, (M + Math.sqrt(d)) / M]); inn.push([c, (M - Math.sqrt(d)) / M]); }
  const y = Math.acosh(Math.max(1, ca));
  plot($('touch'), {w: 560, h: 290, x: {min: 0, max: cmax, label: 'C = cos θ (to 1), then cosh y (imaginary angle θ = iy)'}, y: {min: 0, max: 2, label: 'r / M'},
    xbands: [{x0: 1, x1: cmax, label: 'imaginary angles'}], vlines: [{x: ca, label: 'touch: cosh y = M/a', color: C(2)}],
    series: [{pts: out, line: true, color: C(1)}, {pts: inn, line: true, color: C(4)}], marks: [{x: ca, y: 1, label: 'r = M', color: C(2)}]});
  const lhs = Math.pow(Math.cosh(y), 2) / Math.pow(Math.cosh(2 * y), 2), rhsT = Math.pow(rho, N);
  $('st-touch').innerHTML = stat(fmt(y, 5), 'touch angle y (sA = 4 cosh² y)') + stat(fmt(y / LPHI, 4), 'y / log φ: golden touches') + stat(fmt(lhs) + (lhs < rhsT ? ' < ' : ' ≥ ') + fmt(rhsT), 'cosh² y / cosh² 2y against ρᴺ')
    + (mo.m1 === 1 && mo.m2 === 0 ? stat(fmt(-N * Math.log(mo.r1) / 2, 5), 'two levels: N(−log r₁)/2 (pair_touch)') + stat(fmt(Math.exp(-2 * y), 5) + ' = ' + fmt(Math.pow(mo.r1, N), 5), 'e^(−2y) = r₁ᴺ (pair_propagator)') : '');
}
function drawTw(){
  const mo = model(), N = +$('Np').value, na = +$('na').value, rho = Math.pow(PHI, -na), t = +$('tt').value; $('ttv').textContent = fmt(t, 3);
  const s = mo.s(N), s2 = mo.s(2 * N), sp = (1 + Math.pow(t, N)) * s, s2p = (1 + Math.pow(t, 2 * N)) * s2, A = rungParts(s, s2, rho, N), B = rungParts(sp, s2p, rho, N);
  const lev = [[1, 1], [mo.r1, mo.m1]].concat(mo.m2 > 0 ? [[mo.r2, mo.m2]] : []), lev2 = []; lev.forEach(([r, m]) => { lev2.push([r, m]); lev2.push([r * t, m]); });
  const W = 560, H = 230; let g = '';
  const X = v => 40 + v * 220, col = (L, x0, lab) => { let o = `<text x="${x0 + 110}" y="18" text-anchor="middle" class="ink">${lab}</text><line class="axis" x1="${x0}" y1="150" x2="${x0 + 220}" y2="150"/>`;
    L.forEach(([r, m]) => { o += `<line x1="${x0 + r * 220}" y1="150" x2="${x0 + r * 220}" y2="${150 - 18 * m}" stroke="${r === 1 ? C(2) : C(1)}" stroke-width="3"/>`; });
    o += `<text x="${x0}" y="168">0</text><text x="${x0 + 220}" y="168" text-anchor="end">1 (the vacuum)</text>`; return o; };
  g += col(lev, 20, 'the block'); g += col(lev2, 300, 'tensored with diag(1, ' + fmt(t, 3) + ')');
  g += `<text x="20" y="200" class="ink">rung at N = ${N}, ρ = ${fmt(rho, 4)}: before ${A.lhs < A.rhs ? 'holds' : 'fails'}, after ${B.lhs < B.rhs ? 'holds' : 'fails'}${rho <= t ? '  (ρ ≤ t: rung_fails_dbl says it must fail)' : ''}</text>`;
  g += `<text x="20" y="220">every twisted ratio is unchanged (ratio_dbl): each trace is multiplied by 1 + tᴺ = ${fmt(1 + Math.pow(t, N), 5)}</text>`;
  $('tw').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}" role="img" aria-label="The tensored block">${g}</svg>`;
  $('st-tw').innerHTML = stat(fmt(A.q) + ' vs ' + fmt(2 * Math.pow(rho, N)), 'before: quantity vs 2ρᴺ') + stat(fmt(B.q) + ' vs ' + fmt(2 * Math.pow(rho, N)), 'after') + stat(rho <= t ? (B.lhs < B.rhs ? 'NO' : 'yes') : 'not asked', 'fails after, as the theorem says, when ρ ≤ t');
}
function drawPw(){
  const b = +$('pb').value; $('pbv').textContent = fmt(b, 3);
  const pts = []; for (let n = 1; n <= 10; n++){ const e = 6 * b * n * n * n, lx = -e / Math.LN10; const x = Math.exp(-e); const lr = x > 1e-300 ? Math.log10(-Math.log1p(-x)) : lx; pts.push([n, lr, 'side ' + n + ': 3n³ = ' + 3 * n * n * n + ' links, log₁₀ rate = ' + fmt(lr, 4)]); }
  const ymin = Math.min(...pts.map(p => p[1])) * 1.05;
  plot($('pw'), {w: 560, h: 280, x: {min: 0.5, max: 10.5, label: 'side n of the slice', ticks: [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]}, y: {min: ymin, max: 1, label: 'log₁₀ (−log ratioR)'}, series: [{pts, line: true, color: C(2), r: 3.4}]});
}
function drawTick(){
  const ld = +$('dA').value, dA = Math.pow(10, ld); $('dav2').textContent = fmt(ld, 3) + ' (DA = ' + fmt(dA, 3) + ')';
  const pts = []; for (let k = 0; k <= 6; k++){ const lb = Math.pow(2, k) * Math.log10(4 * dA) - Math.log10(4); pts.push([k, lb, 'k = ' + k + ': log₁₀ bound = ' + fmt(lb, 4)]); }
  const ymin = Math.min(...pts.map(p => p[1])) - 1;
  plot($('tick'), {w: 560, h: 280, x: {min: -0.3, max: 6.3, label: 'k (the period 2ᵏN)', ticks: [0, 1, 2, 3, 4, 5, 6]}, y: {min: ymin, max: Math.max(1, pts[0][1] + 1), label: 'log₁₀ of the bound on DA(2ᵏN)'}, series: [{pts, line: true, color: C(1), r: 3.4}]});
  $('st-tick').innerHTML = stat(fmt(Math.log(1 / (4 * dA)), 4), 'N·r = log(1/(4 DA(N))): the rate per step times N') + stat(fmt(4 * dA, 4), 'q = 4 DA(N) < 1');
}
let cOn = [true, true];
function drawCarry(){
  const s0 = +$('c0').value; $('c0v').textContent = '(' + s0 + ', ' + s0 + ')';
  ['cc1', 'cc2'].forEach((id, k) => $(id).classList.toggle('on', cOn[k]));
  const W = 540, H = 300, n = 10, u = 24, ox = 50, oy = H - 40, thr = p => Math.max(4, 7 - Math.floor(p / 3));
  let g = '';
  for (let p = 0; p < n; p++) for (let N = 0; N < n; N++){ const late = p >= 4 && N >= thr(p), reach = cOn[0] && cOn[1] ? N >= s0 && p >= s0 : cOn[0] ? p === s0 && N >= s0 : cOn[1] ? N === s0 && p >= s0 : p === s0 && N === s0;
    g += `<rect x="${ox + p * u}" y="${oy - (N + 1) * u}" width="${u - 2}" height="${u - 2}" rx="3" fill="${reach ? C(3) : 'var(--soft)'}" fill-opacity="${reach ? 0.55 : 1}" stroke="${late ? C(2) : 'var(--line)'}" stroke-width="${late ? 1.6 : 0.6}"/>`; }
  g += `<rect x="${ox + s0 * u + 4}" y="${oy - (s0 + 1) * u + 4}" width="${u - 10}" height="${u - 10}" fill="var(--ink)"/>`;
  g += `<text x="${ox + n * u / 2}" y="${oy + 20}" text-anchor="middle">volume p →</text><text transform="translate(${ox - 16},${oy - n * u / 2}) rotate(-90)" text-anchor="middle">cutoff N →</text>`;
  g += `<text x="${ox + n * u + 16}" y="${oy - 8 * u}" fill="${C(3)}">green: reached by the carries</text><text x="${ox + n * u + 16}" y="${oy - 7 * u}" fill="${C(2)}">red border: the late lattices</text><text x="${ox + n * u + 16}" y="${oy - 6 * u}" class="ink">black: the start (N₀, p₀)</text>`;
  const cover = cOn[0] && cOn[1];
  g += `<text x="${ox + n * u + 16}" y="${oy - 4 * u}" class="ink">${cover ? 'the quadrant: every late lattice' : 'a line only: not every late lattice'}</text><text x="${ox + n * u + 16}" y="${oy - 3 * u}">${cover ? 'past the start' : ''}</text>`;
  $('carry').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}" role="img" aria-label="Carries along the family">${g}</svg>`;
}
let code = 'Hamming';
function counts(){ if (code === 'coins'){ const m = +$('cm').value, c = [1]; for (let k = 1; k <= m; k++) c.push(c[k - 1] * (m - k + 1) / k); return c; }
  const src = code === 'Hamming' ? D.lean.hamming : D.lean.fccw; if (!src) return null; const c = []; Object.keys(src).forEach(k => { c[+k] = src[k]; }); for (let k = 0; k < c.length; k++) if (c[k] === undefined) c[k] = 0; return c; }
function drawCnt(){
  btns('codeb', ['coins', 'Hamming', 'FCC orbits'], code, v => { code = v; drawCnt(); });
  $('cmv').textContent = $('cm').value; const a = +$('ca').value, rate = +$('cr').value; $('cav').textContent = fmt(a, 3); $('crv').textContent = fmt(rate, 3);
  const c = counts(); if (!c){ $('cnt').innerHTML = '<p class="note">The Lean counts were not found in the reading.</p>'; return; }
  const yv = Math.pow(PHI, -a), e = N => c.reduce((s, ck, k) => s + ck * Math.pow(yv, k * N), 0), rho = Math.pow(PHI, -rate * a);
  let d = 0; for (let k = 1; k < c.length; k++) if (c[k] > 0){ d = k; break; }
  const tot = c.reduce((s, v) => s + v, 0), q = [], rr = []; let from = null;
  for (let N = 1; N <= 200; N++){ const p = rungParts(e(N), e(2 * N), rho, N); q.push([N, p.q]); rr.push([N, 2 * Math.pow(rho, N)]); if (p.lhs < p.rhs){ if (from === null) from = N; } else from = null; }
  const ymin = Math.max(1e-300, Math.min(...q.map(p => p[1]).filter(v => v > 0), ...rr.map(p => p[1])) / 3);
  plot($('cnt'), {w: 560, h: 290, x: {min: 0, max: 200, label: 'period N'}, y: {min: ymin, max: 40, log: true, label: 'value', fmt: lfmt, ticks: lticks(ymin, 40)},
    series: [{pts: q, line: true, color: C(1)}, {pts: rr, line: true, color: C(2), dash: true}], vlines: from !== null ? [{x: from, label: 'holds from here to 200', color: 'var(--sealed)'}] : []});
  const est = rate < d ? Math.log(6 * tot) / ((d - rate) * a * LPHI) : null;
  $('st-cnt').innerHTML = stat('1 + ' + c.map((v, k) => k && v ? (v > 1 ? v : '') + 'y' + (k > 1 ? '^' + k : '') : '').filter(x => x).join(' + '), 'the enumerator (Lean counts)') + stat(String(d), 'minimum distance d') + stat(String(tot), 'Σ c_k')
    + stat(rate < d ? 'yes' : 'no', 'rate below d (the theorem applies)') + stat(from === null ? 'not by 200' : String(from), 'holds at every period from') + stat(est === null ? '—' : fmt(est, 4), 'log(6Σc)/((d − rate) a log φ)');
}
function drawFcc(){
  const lean = D.lean.shells, lm = D.fcc ? D.fcc.theta : null, cats = [];
  const shell = fccShell;
  const orbits = v => new Set(v.map(orbitKey)).size;
  let agree = true, orb = [];
  for (let n = 2; n <= 18; n += 2){ const v = shell(n), k = (n - 2) / 2, L = lean && k < lean.length ? lean[k] : null, T = lm && n < lm.length ? lm[n] : null; orb.push(orbits(v));
    if ((L !== null && L !== v.length) || (T !== null && T !== v.length)) agree = false;
    cats.push({label: 'norm ' + n + '\n' + orbits(v) + ' orbit' + (orbits(v) > 1 ? 's' : ''), bars: [{v: T, color: C(4), tip: 'LMFDB: ' + T, text: T === null ? '—' : ''}, {v: L, color: C(3), tip: 'Lean: ' + L, text: L === null ? (n === 18 && D.lean.eighteen ? '' : '—') : ''}, {v: v.length, color: C(1), tip: 'counted here: ' + v.length}]}); }
  if (D.lean.eighteen && cats.length){ cats[cats.length - 1].bars[1] = {v: D.lean.eighteen[0], color: C(3), tip: 'Lean (fcc_shell_eighteen): ' + D.lean.eighteen[0]}; if (D.lean.eighteen[0] !== shell(18).length) agree = false; }
  bars($('fcc'), {w: 560, h: 290, y: {max: 54, label: 'vectors in the shell', ticks: [0, 12, 24, 36, 48]}, cats, b: 52});
  $('fcc').insertAdjacentHTML('beforeend', `<div class="legend"><span style="color:${C(4)}"><i></i>LMFDB ${esc(D.fcc ? D.fcc.label : 'row missing')}</span><span style="color:${C(3)}"><i></i>the Lean (fcc_shell_counts, fcc_shell_eighteen)</span><span style="color:${C(1)}"><i></i>counted here</span></div>`);
  const ov = D.lean.orbits; let oAgree = true; if (ov) for (let n = 0; n <= 18; n++){ const mine = n % 2 ? 0 : (n === 0 ? 1 : orbits(shell(n))); if (mine !== ov[n]) oAgree = false; }
  $('st-fcc').innerHTML = stat(agree ? 'agree' : 'DISAGREE', 'the three shell counts') + stat(D.fcc ? String(D.fcc.aut) : '—', 'LMFDB: automorphisms of FCC') + stat(ov ? (oAgree ? 'agree' : 'DISAGREE') : 'missing', 'fccOrbit_values, n = 0…18, against the orbits counted here');
}

// ------------------------------------------------------------- 5 · the hole of the model block (CubeA1gTouch), in 3D
let SK = null, kTog = {ergo: true, hor: true};
function drawK(){
  if (!SK) return; ['tk-ergo', 'tk-hor'].forEach((id, i) => $(id).classList.toggle('on', kTog[['ergo', 'hor'][i]]));
  const mo = model(), N = +$('Np').value, s = mo.s(N), s2 = mo.s(2 * N), M = s / 2, a2 = (s * s - s2) / 2, unit = 2 * M, sq = Math.sqrt(Math.max(0, M * M - a2));
  const pos = (r, th, ph) => { const R = Math.sqrt(r * r + a2) * Math.sin(th); return [R * Math.cos(ph) / unit, R * Math.sin(ph) / unit, r * Math.cos(th) / unit]; };
  const items = [], ink = cssRGB('--ink'), muted = cssRGB('--muted');
  const surf = (rf, col, alpha) => { const nt = 16, np = 21, p1 = 1.5 * Math.PI;
    for (let i = 0; i < nt; i++) for (let j = 0; j < np; j++){ const t0 = i * Math.PI / nt, t1 = (i + 1) * Math.PI / nt, f0 = j * p1 / np, f1 = (j + 1) * p1 / np;
      const A = pos(rf(t0), t0, f0), Bv = pos(rf(t1), t1, f0), Cv = pos(rf(t1), t1, f1), Dv = pos(rf(t0), t0, f1);
      if (i < nt - 1) items.push({t: 'f', p: [A, Bv, Cv], c: col, a: alpha}); if (i > 0) items.push({t: 'f', p: [A, Cv, Dv], c: col, a: alpha}); } };
  if (kTog.ergo){ const ce = cssRGB('--c5'); surf(th => M + Math.sqrt(Math.max(0, M * M - a2 * Math.cos(th) ** 2)), ce, 0.3); surf(th => M - Math.sqrt(Math.max(0, M * M - a2 * Math.cos(th) ** 2)), cssRGB('--c4'), 0.55); }
  if (kTog.hor){ surf(() => M + sq, cssRGB('--c1'), 0.9); surf(() => M - sq, cssRGB('--c2'), 0.97); }
  items.push({t: 'l', p: [[0, 0, -1.2], [0, 0, 1.2]], c: muted, a: 0.7});
  for (let j = 0; j < 48; j++) if (j % 2 === 0){ const f0 = j * Math.PI / 24, f1 = (j + 1) * Math.PI / 24; items.push({t: 'l', p: [pos(M, Math.PI / 2, f0), pos(M, Math.PI / 2, f1)], c: ink, a: 0.85, w: 1.4}); }
  items.push({t: 's', p: pos(M, Math.PI / 2, 1.5 * Math.PI + 0.2), s: 'r = M', c: ink});
  SK.render(items);
}

// ------------------------------------------------------------- 5 · the FCC shells in 3D, coloured by cube orbits (CubeA1gFcc)
const fccShell = n => { const out = [], R = Math.ceil(Math.sqrt(n)); for (let x = -R; x <= R; x++) for (let y = -R; y <= R; y++) for (let z = -R; z <= R; z++) if ((((x + y + z) % 2) + 2) % 2 === 0 && x * x + y * y + z * z === n) out.push([x, y, z]); return out; };
const orbitKey = x => x.map(Math.abs).sort((a, b) => b - a).join(',');
let SF = null, fccOn = {2: true, 4: true, 6: false, 8: false, 10: false, 12: false, 14: false, 16: false, 18: false};
function drawF(){
  if (!SF) return; const norms = [2, 4, 6, 8, 10, 12, 14, 16, 18];
  $('fccb').innerHTML = norms.map(n => `<button class="btn${fccOn[n] ? ' on' : ''}" data-n="${n}">${n}</button>`).join(' ');
  $('fccb').querySelectorAll('button').forEach(b => b.addEventListener('click', () => { const n = +b.dataset.n; fccOn[n] = !fccOn[n]; drawF(); }));
  const cols = ['--c1', '--c3', '--c4', '--c5', '--c6', '--c1', '--c3', '--c4'].map(cssRGB), o18 = {'3,3,0': cssRGB('--c2'), '4,1,1': cssRGB('--c6')}, items = [], muted = cssRGB('--muted');
  let rmax = 1.5, shown = [];
  [0, 1, 2].forEach(j => { const e = [0, 0, 0]; e[j] = 4.6; items.push({t: 'l', p: [e.map(v => -v), e], c: muted, a: 0.35}); });
  norms.forEach((n, k) => { if (!fccOn[n]) return; const pts = fccShell(n), orbs = {}; pts.forEach(x => { orbs[orbitKey(x)] = (orbs[orbitKey(x)] || 0) + 1; }); rmax = Math.max(rmax, Math.sqrt(n));
    pts.forEach(x => items.push({t: 'p', p: x, r: n === 2 ? 5.5 : 4, c: n === 18 ? o18[orbitKey(x)] || muted : cols[k]}));
    if (n === 2) pts.forEach((a, i) => pts.forEach((b, j) => { if (j > i && Math.abs(Math.hypot(...sub3(a, b)) - Math.SQRT2) < 1e-9) items.push({t: 'l', p: [a, b], c: cols[0], a: 0.8, w: 1.4}); }));
    shown.push(stat(pts.length + ' in ' + Object.keys(orbs).length + ' orbit' + (Object.keys(orbs).length > 1 ? 's' : ''), 'norm ' + n + ': ' + Object.keys(orbs).map(k2 => '(' + k2 + ')').join(' and '))); });
  SF.scale = rmax * 1.25; SF.render(items);
  $('st-fcc3').innerHTML = shown.join('') || '<p class="note">No shell chosen.</p>';
}

drawMap('mapA', D.mapA, 1140, 680, 178, 66); drawMap('mapB', D.mapB, 940, 740, 200, 66); drawSkel();
SG = scene($('cvG'), {az: -0.72, el: 0.38, scale: 3.9, aspect: 0.72}); SG.redraw = drawG;
SC = scene($('cvC'), {az: -0.62, el: 0.5, scale: 3.3, aspect: 0.95}); SC.redraw = drawC; SC.onpick = id => { chSel = id; foldStep = 0; foldText(); drawC(); };
SK = scene($('cvK'), {az: -0.62, el: 0.36, scale: 1.25, aspect: 0.72}); SK.redraw = drawK;
SF = scene($('cvF'), {az: -0.55, el: 0.42, scale: 2.4, aspect: 0.72}); SF.redraw = drawF;
slider('da', drawDbl); drawOct(); drawG();
[['tg-mir', 'mir'], ['tg-diag', 'diag'], ['tg-diag6', 'diag6'], ['tg-all', 'all']].forEach(([id, k]) => $(id).addEventListener('click', () => { gTog[k] = !gTog[k]; drawG(); }));
$('g-next').addEventListener('click', () => { const k = CUBE.findIndex(h => h.p === gPerm && h.f.every((f, j) => f === gFlip[j])), h = CUBE[(k + 1) % 48]; gPerm = h.p; gFlip = h.f.slice(); drawG(); });
drawC(); foldText(); drawHz(); slider('kta', drawKt);
$('fold1').addEventListener('click', () => { if (foldStep < 9) foldStep++; foldText(); drawC(); });
$('foldall').addEventListener('click', () => { foldStep = 9; foldText(); drawC(); });
$('foldreset').addEventListener('click', () => { foldStep = 0; foldText(); drawC(); });
slider('nr', drawChain);
drawBlocksM(); slider('sn', drawSeam); ['qw', 'qk'].forEach(id => $(id).addEventListener('input', drawQslab)); drawQslab();
[['tk-ergo', 'ergo'], ['tk-hor', 'hor']].forEach(([id, k]) => $(id).addEventListener('click', () => { kTog[k] = !kTog[k]; drawK(); }));
['r1', 'm1', 'r2', 'm2', 'Np', 'na'].forEach(id => $(id).addEventListener('input', drawRung)); $('tt').addEventListener('input', drawTw); drawRung();
slider('pb', drawPw); slider('dA', drawTick);
$('cc1').addEventListener('click', () => { cOn[0] = !cOn[0]; drawCarry(); }); $('cc2').addEventListener('click', () => { cOn[1] = !cOn[1]; drawCarry(); }); slider('c0', drawCarry);
['cm', 'ca', 'cr'].forEach(id => $(id).addEventListener('input', drawCnt)); drawCnt(); drawFcc(); drawF();
'''

if __name__ == '__main__':
    main()
