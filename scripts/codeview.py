#!/usr/bin/env python3
"""scripts/codeview.py — write dag/viewer/code.html: the code of E₈ (Moxness's two appendices), as the Lean states it.

Tom, 2026-11-18: "so the code has been decoded can we spend some time looking at it in the ym doing some analysis can
you bring it into the ym vissiulization please". Three modules are drawn. `YMGap/E8Names.lean`: appendix B, the 256
words of eight digits with their vectors, roots, heights, the 41 named structures and the octonions; the extended
Hamming code and the thesis's `[7, 4, 3]` (Ch 8 §8.5.3b); the thirty Fano planes and the 480 octonions.
`YMGap/E8Paths.lean`: appendix A, every positive root a word in the eight simple roots, the heights and the exponents.
`YMGap/H4Fold.lean`: the fold of eq. (1), eight integer letters into four golden ones and the decoder that reads them
back, the two shells one icosian step apart, the quarter turn, the letters of the 600-cell. Section 10, the next rung
(Tom, 2026-11-18, on the Golay code "at higher compression or lower"): `YMGap/GolayCode.lean`, `GolayQR.lean`,
`GolayOctads.lean`, with `squareSet`, `qrSet`, `sigma` and `basisK` read from their source, the weight distribution
read from `scratch_golay/weights.out`, and the sixteen chunk counts read from the conclusions of `chunk0` … `chunk15`.

The data of the page is read, when the script runs, from the generated tables of the Lean source (`E8Names.rows`,
`allNames`, `appendixCounts`, `fanoTable`, `thesisFano`, `paperFano`, `srm`; `E8Paths.cartan`, `posRoots`, `paths`;
`ProjectedAreas.supports`): the tables the kernel checked. The paper's spelling of the names is read from
`scratch_e8_appendix/gen_lean.py`. Nothing is typed in. Every picture is computed in the browser from a definition of
those files (float64, or exact integer arithmetic): a picture, not a receipt and not a status. Where the browser
computes what the Lean does not state (decoding by nearest word, the cosets of the code, the Coxeter planes used for
the two projections, the average characters), the page says so beside it. Every status is read from Lean's output
through scripts/viewlib.py. The row of PLAN.md and the passages of the three module docstrings are shown as written.

Helpers this script has that viewlib does not: `lean_list` (a list literal of a `def`, read from a Lean source),
`lean_rows` (the generated `rows` of E8Names), `src_def` and `defbox` (a definition as written; as in plaquetteview),
`plan_row` (a row of a table of PLAN.md), `doc_part` (one `##` part of a module docstring, as written), `concl_ints`
(the integers in the conclusion of a theorem of the reading), `lean_set` and `lean_sets` (the integers of a finset
literal, or of a list of them, in a `def` of a Lean source).
Run from the ym_gap folder with /usr/bin/python3 (standard library only)."""
import html
import json
import re

import viewlib as V

USED = []          # every Lean name this page passes to viewlib, for the check at the end
N, P, F, T = 'E8Names.', 'E8Paths.', 'H4Fold.', 'TriangleLattice.'


def S(name, label=None):
    USED.append(name)
    return V.stmt(name, label)


def CARD(names, title=None, say=None):
    USED.extend(names)
    return V.lean_card(names, title, say)


def src(rel):
    with open(V.P(*rel.split('/')), encoding='utf-8') as f:
        return f.read()


def lean_list(text, name):
    """The list literal of `def name … := [ … ]` in a Lean source, as JSON (integers and lists of them)."""
    m = re.search(r'^(?:noncomputable\s+)?def\s+' + re.escape(name) + r'\b[^\n]*?:=', text, re.M)
    if not m:
        raise SystemExit(f'no def {name}')
    i, depth = text.index('[', m.end()), 0
    for j in range(i, len(text)):
        if text[j] == '[':
            depth += 1
        elif text[j] == ']':
            depth -= 1
            if depth == 0:
                return json.loads(text[i:j + 1])
    raise SystemExit(f'unbalanced def {name}')


def lean_rows(text, names):
    """The generated `rows` of E8Names: [seq, bits, qbits, v, rt, ht, name indices, fpi, mask]."""
    blk = text.split('-- BEGIN GENERATED rows', 1)[1].split('-- END GENERATED rows', 1)[0]
    pat = re.compile(r'⟨(\d+), (\d+), (\d+), \[([^\]]*)\], \[([^\]]*)\], (\d+), \[([^\]]*)\], \[([^\]]*)\], \[([^\]]*)\]⟩')
    ints = lambda s: [int(x) for x in s.split(',') if x.strip()]
    idx = {n: k for k, n in enumerate(names)}
    out = []
    for m in pat.finditer(blk):
        nm = sorted({idx[x.strip()[1:]] for x in m.group(7).split(',') if x.strip()})
        out.append([int(m.group(1)), int(m.group(2)), int(m.group(3)), ints(m.group(4)), ints(m.group(5)),
                    int(m.group(6)), nm, ints(m.group(8)), ints(m.group(9))])
    return out


def src_def(path, name):
    """The definition `def name` as written in the Lean source `path`, with its docstring: up to the next blank line."""
    lines = src(path).split('\n')
    for i, l in enumerate(lines):
        if re.match(r'^(noncomputable\s+)?(def|abbrev)\s+' + re.escape(name) + r'\b', l):
            j = i
            while j < len(lines) and lines[j].strip():
                j += 1
            k = i
            if i > 0 and lines[i - 1].rstrip().endswith('-/'):
                k = i - 1
                while k > 0 and not lines[k].lstrip().startswith('/--'):
                    k -= 1
            return '\n'.join(lines[k:j])
    return f'(no definition {name} in {path})'


def defbox(path, names, title):
    body = '\n\n'.join(src_def(path, n) for n in names)
    return (f'<div class="card"><h4 style="margin:0 0 4px;font-size:12px;color:var(--muted);text-transform:uppercase;'
            f'letter-spacing:.03em">{html.escape(title)} (definitions, as written in <code>{html.escape(path)}</code>; '
            f'a definition has no status)</h4><pre class="cc">{html.escape(body)}</pre></div>')


def plan_row(key):
    s = V.section_of(('PLAN.md',), 'The attack')
    if s is None:
        return None, None
    rows = V.table_of(s['text'], 'Between')
    for r in rows[1:]:
        if r and r[0].startswith(key):
            return rows[0], r
    return (rows[0] if rows else None), None


def row_html(head, row):
    if not row:
        return '<p class="note">The row was not found in PLAN.md.</p>'
    return ('<div class="tbl"><table><tbody>'
            + ''.join(f'<tr><th style="width:160px">{V.inline(h) or "&nbsp;"}</th><td>{V.inline(c)}</td></tr>'
                      for h, c in zip(head, row))
            + '</tbody></table></div>')


def doc_part(module, starts, open_=False):
    for d in V.module_doc(module):
        if d['plain'].startswith(starts):
            op = ' open' if open_ else ''
            return (f'<details class="wr"{op}><summary><code>YMGap/{module}.lean</code>: {d["h"]}</summary>'
                    f'{d["html"]}</details>')
    return f'<p class="note">No part "{starts}" in the docstring of YMGap/{module}.lean.</p>'


def lean_matrix(text, name):
    """The `!![…]` matrix of `def name` in a Lean source, its entries evaluated with φ the golden ratio and ϕ = φ − 1,
    times the scalar `(a / b : ℝ) •` in front of it when there is one."""
    m = re.search(r'def\s+' + re.escape(name) + r'\b[^\n]*:=\s*(?:\((\d+) / (\d+) : ℝ\) •\s*)?!!\[(.*?)\]', text, re.S)
    if not m:
        raise SystemExit(f'no matrix {name}')
    scale = int(m.group(1)) / int(m.group(2)) if m.group(1) else 1.0
    phi = (1 + 5 ** 0.5) / 2
    ev = lambda e: scale * eval(e.strip().replace('φ', 'P').replace('ϕ', '(P - 1)').replace('^', '**'), {'P': phi})
    return [[ev(e) for e in r.split(',')] for r in m.group(3).split(';')]


# The paper's eq. (3) as printed (Moxness 2014, page 3), quoted to compare with foldInv applied to its eq. (2).
EQ3_PRINTED = [[0.0522642, 0.25, 0, -0.404508, -0.221395, 0.25, 0, 0.404508],
               [0, -0.27216, -0.160853, 0.203368, 0.25, 0.27216, 0.497261, 0.203368],
               [-0.154508, 0.0845653, 0, -0.13683, 0.654508, 0.0845653, 0, 0.13683]]


def lean_set(text, name):
    """The integers of the finset literal of `def name … := { … }` in a Lean source (`(1 : ZMod 11)` read as 1)."""
    m = re.search(r'^def\s+' + re.escape(name) + r'\b[^\n]*?:=\s*\{([^}]*)\}', text, re.M | re.S)
    if not m:
        raise SystemExit(f'no finset {name}')
    return [int(x) for x in re.findall(r'\d+', re.sub(r'\((\d+)\s*:\s*ZMod\s+\d+\)', r'\1', m.group(1)))]


def lean_sets(text, name):
    """The finset literals of `def name … := ![{ … }, { … }, …]` in a Lean source, as lists of integers."""
    m = re.search(r'^def\s+' + re.escape(name) + r'\b[^\n]*?:=\s*!\[(.*?)\]\s*$', text, re.M | re.S)
    if not m:
        raise SystemExit(f'no list of finsets {name}')
    return [[int(x) for x in re.findall(r'\d+', b)] for b in re.findall(r'\{([^}]*)\}', m.group(1))]


def concl_ints(name):
    """The integers written in the conclusion of a theorem of the reading (for numbers a statement states)."""
    full = V.resolve(name)
    t = V.lean()['T'].get(full) if full else None
    return [int(x) for x in re.findall(r'(?<![\w.])\d+', t['concl'])] if t else []


def main():
    names_src = src('YMGap/E8Names.lean')
    paths_src = src('YMGap/E8Paths.lean')
    fold_src = src('YMGap/H4Fold.lean')
    ctor = re.findall(r'\.(\w+)', names_src.split('def allNames', 1)[1].split(']', 1)[0])
    counts = lean_list(names_src, 'appendixCounts')
    paper = dict((b, a) for a, b in re.findall(r'\("([^"]+)", "(\w+)"\)', src('scratch_e8_appendix/gen_lean.py')))
    rows = lean_rows(names_src, ctor)
    blob = {
        'names': [[c, paper.get(c, c), counts[k]] for k, c in enumerate(ctor)],
        'rows': rows,
        'fano': lean_list(names_src, 'fanoTable'),
        'thesisFano': lean_list(names_src, 'thesisFano'),
        'paperFano': lean_list(names_src, 'paperFano'),
        'srm': lean_list(names_src, 'srm'),
        'cartan': lean_list(paths_src, 'cartan'),
        'pos': lean_list(paths_src, 'posRoots'),
        'paths': lean_list(paths_src, 'paths'),
        'supports': lean_list(src('YMGap/ProjectedAreas.lean'), 'supports'),
        'fold': lean_matrix(fold_src, 'fold'),
        'foldInv': lean_matrix(fold_src, 'foldInv'),
        'twin': lean_matrix(fold_src, 'twin'),
        'eq3': EQ3_PRINTED,
        # numbers stated by theorems of the reading, read from their conclusions
        'heightCounts': concl_ints(P + 'height_counts')[-29:],
        'exponents': concl_ints(P + 'exponents')[-8:],
        'icoSix': (concl_ints(F + 'ico_spin_six') or [0])[-1],
        'heckeSix': (concl_ints(F + 'tetra_vs_ico') or [0, 0, 0])[2] if len(concl_ints(F + 'tetra_vs_ico')) > 2 else 0,
    }
    assert len(rows) == 256 and len(blob['fano']) == 30 and len(blob['pos']) == 120 and len(blob['paths']) == 120

    # the Golay code: the definitions of GolayCode.lean and GolayQR.lean, the receipt of scratch_golay/, and the
    # numbers the theorems of GolayOctads.lean state (read from their conclusions in the Lean reading)
    golay_src, qr_src = src('YMGap/GolayCode.lean'), src('YMGap/GolayQR.lean')
    wtxt = src('scratch_golay/weights.out')
    wdist = re.search(r'weight distribution \{([^}]*)\}', wtxt)
    rweights = re.search(r'row weights \[([^\]]*)\]', wtxt)
    minw = re.search(r'minimum nonzero weight (\d+)', wtxt)
    ncw = re.search(r'codewords (\d+)', wtxt)
    blob['golay'] = {
        'squares': lean_set(golay_src, 'squareSet'),
        'qr': lean_set(qr_src, 'qrSet'),
        'sigma': lean_list(qr_src, 'sigma'),
        'basisK': lean_sets(qr_src, 'basisK'),
        'receipt': {'dist': {a: int(b) for a, b in re.findall(r'(\d+):\s*(\d+)', wdist.group(1))} if wdist else {},
                    'rowWeights': [int(x) for x in rweights.group(1).split(',')] if rweights else [],
                    'minWeight': int(minw.group(1)) if minw else None, 'words': int(ncw.group(1)) if ncw else None},
        'chunks': [(concl_ints(f'GolayCode.chunk{k}') or [None])[-1] for k in range(16)],
        'total': (concl_ints('GolayCode.count_total') or [None])[-1],
        'w8': (concl_ints('GolayCode.weight8Words_card') or [None])[-1],
        'octads': (concl_ints('GolayCode.octads_card') or [None])[-1],
        'minWeight': (concl_ints('GolayCode.minWeight_eq_eight') or [None])[-1],
    }
    G = blob['golay']
    assert sorted(G['sigma']) == list(range(24)) and len(G['basisK']) == 12 and len(G['squares']) == 5, G
    assert len(G['qr']) == 11 and None not in G['chunks'], G
    golay_readme = V.section_of(('README.md',), 'The Golay code')

    plan_head, plan_r = plan_row('the names and paths of `E₈`')

    claims = [
        ('E₈ in its split real even form: the 112 roots of D₈ and the 128 half-integer roots of BC₈; the 16 vectors ±eᵢ '
         'left out', '§II, p. 6', [N + 'root_count', N + 'root_shapes', N + 'D8_iff', N + 'BC8_iff', N + 'ortho8_iff'],
         'As the paper says, on its own table.'),
        ('256 = 2⁸ words from the ninth row of Pascal\'s triangle, the 16 of the two columns of 8 left out', '§II, Fig. 8',
         [N + 'pascal_row_nine', N + 'kind_of_weight', N + 'pascal_columns'],
         'As the paper says; and the kind of every word is its weight (section 2).'),
        ('H4fold is symmetric; its first four rows fold E₈ to the 600-cell and a copy scaled by Φ', 'eq. (1), §I',
         [F + 'fold_symm', F + 'images_nodup', F + 'shells', F + 'shell_counts', F + 'small_eq_down_big'],
         'As the paper says; the two copies are one step of the icosian ladder apart.'),
        ('Eigenvalues 2·(ST, ϕST) with ST = (−1, 1, 1, 1), the eigenvectors of eq. (6)', 'eqs. (4)–(6)', [F + 'fold_eigen'],
         'As the paper says.'),
        ('Det(H4fold) = (4ϕ)³(Φ² − ϕ⁴) = 37.3499…; "Det(H4fold/37.3499) ≈ 0, suggesting the rows and columns of the '
         'matrices not independent"', '§II, p. 4', [F + 'fold_mul_foldInv', F + 'foldInv_mul_fold'],
         'The value agrees with the eigenvalues, 2⁸ϕ⁴ = 37.35 (arithmetic; the Lean does not compute `Matrix.det`). The '
         'conclusion is wrong: the Lean gives an explicit inverse. Dividing an 8 × 8 matrix by d divides its determinant '
         'by d⁸, so Det(H4fold/37.35) = 37.35⁻⁷: small, not zero.'),
        ('The simple roots (eq. (7)); Cartan = srm · srmᵀ (eq. (8)); every vertex srmᵀ · root (eq. (9))',
         'eqs. (7)–(9)', [P + 'cartan_eq_srm', N + 'root_eq_combo', N + 'height_eq'],
         'As the paper says (the Lean\'s srm is doubled, so its Gram matrix is four times the Cartan).'),
        ('The 120 positive roots and their Hasse diagram', 'appendix A', [P + 'posRoots_norm', P + 'path_word',
         P + 'path_steps', P + 'height_counts', P + 'exponents', P + 'highest', P + 'rows_positive'],
         'As the paper gives them; the heights give the exponents and the Coxeter number 30 (section 5).'),
        ('The projection basis eq. (3) = H4fold⁻¹ · eq. (2), the Van Oss basis of the 600-cell, gives the Petrie '
         'projection of Fig. 1', 'eqs. (2)–(3), Fig. 1',
         [F + 'eq3_X', F + 'eq3_Y', F + 'eq3_Y_fifth', F + 'eq3_orth', F + 'eq3_printed_not_orth', F + 'foldInv_bottom',
          F + 'twin_small', F + 'vanOss_small'],
         '23 of the 24 printed entries agree with `foldInv` · eq. (2). The fifth entry of Y is printed 1/4 and is 0; '
         'with 0 the projection is Fig. 1 (section 7). Since the rows 5–8 of `foldInv` are `twin`/4, Fig. 1 projects '
         'the Galois partner of the fold, on which the small shell is `−φ` times the big. The eight rings of thirty are '
         'the browser\'s count; the rest is stated in the Lean.'),
        ('The 600-cell is the 96 vertices of the snub 24-cell and the 24 of the 24-cell; the 24-cell is the 16 of the '
         'tesseract and the 8 of the 16-cell', '§I, Fig. 3', [N + 'H4_split', N + 'cell24_split', F + 'H4_shells',
         F + 'cell24H4_hurwitz'], 'The appendix\'s names split this way. Its H4 and H4F are not the two shells of the '
         'fold: each has 24 points on one shell and 96 on the other. The 24 rational points are the Hurwitz units.'),
        ('Rows 2–4 of H4fold project the 6-cube to the rhombic triacontahedron', '§I, Fig. 4', [],
         'Not stated here.'),
        ('The octonion of eq. (15) is the one of Baez\'s work', 'eq. (15), Fig. 13', [N + 'paperFano_eq', N + 'paperFano_code'],
         'It is the Fano plane of `PlaquetteCell` (section 4).'),
        ('Thirty Fano planes, sixteen sign masks each: 480 octonions; with the flip bit, 512 = 480 + 32',
         'eq. (16), §V', [N + 'fanoTable_fano', N + 'fanoTable_nodup', N + 'slots_nodup', N + 'slots_per_plane',
         N + 'nine_bits', N + 'no_octonion_iff'], 'As the paper says, on the octonion columns of appendix B.'),
        ('The eight groups of sign masks and their assignment to the thirty planes', 'eqs. (17)–(18)', [],
         'Not carried: the Lean has the two masks of each row only.'),
        ('The rows named Hamming and Idempot', 'appendix B', [N + 'hamming_code', N + 'idempot_code', N + 'hamming_extend'],
         'Both are [8, 4, 4] codes, and Hamming is the thesis\'s [7, 4, 3] with a parity digit (section 3). The body of '
         'the paper does not discuss them.'),
        ('The golden ratio and the Fibonacci numbers at the top of the Pascal triangle, Φⁿ = fₙΦ + fₙ₋₁', 'Fig. 8',
         ['E8Block.Ico.par_up', F + 'small_eq_down_big'], '`Ico.up` is that step on ℤ[φ]⁴ (section 2); the identity '
         'itself is Mathlib\'s `Real.goldenRatio_mul_fib_succ_add_fib`, not in this folder\'s reading.'),
        ('Particles on the 240 roots (Lisi\'s model, modified), the eight quantum bits, the charge formula, the triality '
         'rotations, a Higgs mass of 124.443 GeV', '§§II–IV, eqs. (10)–(14), appendix B', [], 'Not used or tested here.'),
    ]
    PAPER_TABLE = ('<div class="tbl"><table><thead><tr><th>The paper</th><th>Where</th><th>This folder\'s Lean</th>'
                   '<th>Note</th></tr></thead><tbody>'
                   + ''.join(f'<tr><td>{V.inline(c)}</td><td style="white-space:nowrap">{html.escape(w)}</td>'
                             f'<td>{"<br>".join(S(n) for n in ns) or "—"}</td><td>{V.inline(note)}</td></tr>'
                             for c, w, ns, note in claims)
                   + '</tbody></table></div>')

    body = f'''
<style>.grid2>.card,.grid2>.stats{{min-width:0}} .grid2>.card .tbl{{max-width:100%}}</style>
<section id="top">
<h2>The code of E₈: Moxness's two appendices, as the Lean states them</h2>
<p class="lede">J. G. Moxness, <i>The 3D Visualization of E8 using an H4 Folding Matrix</i> (2014), has two appendices.
Appendix B is one row for each of the <span class="mono">2⁸ = 256</span> words of eight binary digits: the word, its
quantum bits, the vector of <span class="mono">E₈</span> it labels, that vector as a root in simple-root coordinates, its
height, the named structures it belongs to, and its two octonions. Appendix A is the 120 positive roots with a path for
each. Three modules of this folder carry both appendices as data and check every statement below with the kernel on
those tables: <code>YMGap/E8Names.lean</code>, <code>YMGap/E8Paths.lean</code>, <code>YMGap/H4Fold.lean</code>. This
page is drawn from the same tables, read from the Lean source when the page is written.</p>
<div class="open-note">Where this stands, in the record's words (PLAN.md, the row of the connections table, shown in
full at the end): "Not on a route; not a step on <code>WordLossContraction</code>; the compression of lattice vectors here
and that of a holonomy (<code>WordHalfStep</code>) are not joined." The terminal {S(V.TERMINAL)} rests on the project's
one <code>sorry</code>, {S(V.OPEN_THEOREM)}. Nothing on this page bears on it.</div>
<p class="note">One word is selected at a time, and every section shows it: click a cell of the grid, a point of a
picture, a row of a table or a node of the Hasse diagram. The panel below follows the selection.</p>
<div class="card" id="selcard"></div>
</section>

<section id="words">
<h2>1 · The 256 words</h2>
<p class="lede">The word of a row is its column <span class="mono">Bn8</span>, the leftmost digit the axis
<span class="mono">0</span>. 240 rows are roots: 112 of <span class="mono">D₈</span> (two entries ±1) and 128
half-integer ones (all entries ±½, an even number of them positive); on a half-integer root the word is its sign word.
The other 16 rows are the vectors <span class="mono">±eᵢ</span>, the rows named <code>8Ortho</code>, which are not roots.
The appendix gives 41 named structures; each row lists the ones it belongs to.</p>
<div class="controls"><div class="ctl"><label>named structure (the appendix's names; the size in <code>appendixCounts</code>)</label><select id="nm" class="btn"></select></div>
<div><button class="btn on" data-pc="name">colour by the structure</button> <button class="btn" data-pc="kind">by kind</button> <button class="btn" data-pc="shell">by the fold's shell</button> <button class="btn" data-pc="height">by height</button></div></div>
<div class="grid2">
<div class="chart"><h4>The words, sixteen to a row</h4><div class="cap">Row: the first four digits; column: the last four.
The selected structure is drawn full, the rest faint. A white dot: a row named Hamming.</div><div id="c1"></div>
<div class="legend" id="lg1"></div></div>
<div class="chart"><h4>The 41 named structures</h4><div class="cap">The paper's spelling, the constructor of
<code>E8Names.Name</code>, and the number of rows (<code>appendixCounts</code>; <code>name_counts</code> states that the
rows give these numbers). Click one.</div><div id="t1" style="max-height:540px;overflow-y:auto"></div></div>
</div>
<div class="stats" id="st1"></div>
{CARD([N + 'rows_length', N + 'seq_eq', N + 'norm_cases', N + 'root_count', N + 'ortho8_iff', N + 'ortho8_axes',
       N + 'vecs_nodup', N + 'bits_all', N + 'qbits_nodup', N + 'root_shapes', N + 'D8_iff', N + 'BC8_iff',
       N + 'half_bits', N + 'name_counts'], 'Lean: the table (E8Names)',
      {N + 'half_bits': 'On a half-integer root the word is the sign word.',
       N + 'name_counts': 'The sizes of the 41 named structures, in the order of `allNames`.'})}
{CARD([N + 'cell24_split', N + 'H4_split', N + 'H4_partition', N + 'D8_norm_two', N + 'D8_split',
       N + 'D8_count_eq_normTwo', N + 'D4_iff', N + 'cube6_half'], 'Lean: the cells and the split of D₈ (E8Names)',
      {N + 'D8_split': '24 in each quaternion half and 64 with one unit in each, the split of `NormTwo.count_oct_two`.'})}
</section>

<section id="pascal">
<h2>2 · Pascal's triangle</h2>
<p class="lede">The paper builds its <span class="mono">E₈</span> from the ninth row of Pascal's triangle (§II, Fig. 8):
<span class="mono">1, 8, 28, 56, 70, 56, 28, 8, 1</span>, the numbers of words of eight digits with
<span class="mono">0, 1, …, 8</span> ones, <span class="mono">2⁸ = 256</span> in all (the paper adds the Clifford algebra
<span class="mono">Cl₈</span>, whose grades have these dimensions). The two columns of 8 are left out, the 16 vectors
<span class="mono">±eᵢ</span>; the columns <span class="mono">1, 28, 70, 28, 1</span> are the 128 half-integer roots of
<span class="mono">BC₈</span> and the columns <span class="mono">56, 56</span> the 112 integer roots of
<span class="mono">D₈</span>. In the table the kind of every word is its weight: even weight, a half-integer root whose
sign word it is; weight 3 or 5, a root of <span class="mono">D₈</span>; weight 1 or 7, a vector
<span class="mono">±eᵢ</span>. <code>pascal_row_nine</code> states the counts by weight, the roots by weight and that the
rows named <code>8Ortho</code> are exactly the words of weight 1 and 7; <code>kind_of_weight</code> states the whole
rule for every row, and <code>pascal_columns</code> the columns <span class="mono">1 + 28 + 70 + 28 + 1</span> and
<span class="mono">56 + 56</span> of Fig. 8.</p>
<p class="lede">Two more things sit in the triangle. The codes are inside two of its rows: the thesis's
<span class="mono">[7, 4, 3]</span> takes 7 of the 35 triples of seven points (the lines of the Fano plane) and 7 of the
35 quadruples (their complements), <span class="mono">1 + 7z³ + 7z⁴ + z⁷</span> (<code>thesisCode_weights</code>); the
<span class="mono">[8, 4, 4]</span> takes 14 of the 70 words of weight four. And the top of Fig. 8: the shallow diagonals
of the triangle add up to the Fibonacci numbers, and <span class="mono">φⁿ = fₙ φ + fₙ₋₁</span>. That is the step of the
icosian ladder: <code>Ico.up</code>, multiplication by <span class="mono">φ</span>, sends
<span class="mono">a + bφ</span> to <span class="mono">b + (a + b)φ</span>, so stepping up from
<span class="mono">1</span> walks the Fibonacci numbers; Mathlib states the identity
(<code>Real.goldenRatio_mul_fib_succ_add_fib</code>: <span class="mono">φ fₙ₊₁ + fₙ = φⁿ⁺¹</span>; Mathlib's, not in this
folder's reading). The two shells of the fold are one such step apart (<code>small_eq_down_big</code>).</p>
<div class="controls"><button class="btn on" data-pv="kind">the ninth row by kind</button><button class="btn" data-pv="codes">the codes in rows 7 and 8</button><button class="btn" data-pv="fib">a Fibonacci diagonal</button>
<div class="ctl" id="fibctl"><label>diagonal <span class="mono">m</span> = <b id="fmv"></b>: <span class="mono">Σₖ C(m − k, k)</span></label><input type="range" id="fm" min="0" max="8" step="1" value="8"></div></div>
<div class="grid2">
<div class="chart"><h4 id="h2a">Pascal's triangle, rows 0 to 8</h4><div class="cap" id="cap2a"></div><div id="c2"></div><div class="legend" id="lg2"></div></div>
<div class="chart"><h4>The ninth row, word by word</h4><div class="cap">Every one of the 256 words of <code>rows</code>, in its
column of weight, coloured by its kind. Click one to select it.</div><div id="c3"></div>
<div class="legend"><span style="color:var(--c1)"><i></i>half-integer root (BC₈)</span><span style="color:var(--c3)"><i></i>root of D₈</span><span style="color:var(--c5)"><i></i>±eᵢ, left out</span></div></div>
</div>
<div class="grid2">
<div class="card" id="upchain"></div>
<div class="stats" id="st2"></div>
</div>
{defbox('YMGap/E8Block.lean', ['up', 'down'], 'The icosian step')}
{CARD([N + 'pascal_row_nine', N + 'kind_of_weight', N + 'pascal_columns', N + 'half_bits', N + 'thesisCode_weights', N + 'thesisKernel',
       'E8Block.Ico.down_up', 'E8Block.Ico.up_down', 'E8Block.Ico.par_up', 'E8Block.Ico.three_term',
       'E8Block.Ico.A_up_mul_A_down', F + 'small_eq_down_big'], "Lean: the ninth row, the codes' weights, the icosian step",
      {N + 'pascal_row_nine': 'By their number of ones the 256 words are `1, 8, 28, 56, 70, 56, 28, 8, 1`; the 16 left out are those of weight 1 and 7.'})}
<h3>The ladder is the golden tree</h3>
<p class="lede">A step down the icosian ladder multiplies <code>par</code>, the square length on the fold's side, by the
golden tree's weight <span class="mono">u = φ⁻² = 3 − φ²</span> (<code>GoldenTree.goldenWeight</code>), and
<span class="mono">n</span> steps by <span class="mono">uⁿ</span>, the factor of <span class="mono">n</span> steps of
the tree's transfer; the fold's two 600-cells are one step of the tree apart, and the tree's
<span class="mono">uⁿ</span> obeys the recursion of <code>Ico.three_term</code>. These join numbers; no map between the
ladder and the tree is built.</p>
{CARD([F + 'goldenWeight_eq_ϕ_sq', F + 'par_down', F + 'perp_down', F + 'par_down_iter', F + 'shell_goldenWeight',
       F + 'tree_three_term', 'GoldenTree.goldenWeight_eq', 'GoldenTree.golden_trace', 'GoldenTree.golden_gap'],
      'Lean: the ladder and the golden tree (H4Fold, GoldenTree)')}
</section>

<section id="code">
<h2>3 · The Hamming code, and the thesis's</h2>
<p class="lede">The 16 rows named <code>Hamming</code> are the extended Hamming code <span class="mono">[8, 4, 4]</span>:
sixteen words containing zero, closed under addition, any two at distance at least four. They are exactly the
half-integer roots whose sign word is in the code. Delete the axis <span class="mono">0</span> and the code is the
thesis's <span class="mono">[7, 4, 3]</span> Hamming code of Ch 8 §8.5.3b, the row span of the incidence matrix of its Fano
plane, with no relabelling: the axes <span class="mono">1, …, 7</span>, in order, are the points
<span class="mono">0, …, 6</span>. The axis <span class="mono">0</span> is a parity digit. Exactly 168 of the 5040
orderings of the seven points carry the one code to the other, the thesis's <span class="mono">168 = |GL(3, 2)|</span>.
The fourteen supports of <code>ProjectedAreas</code>, with the empty set and the whole, are the same code once the axes
3 and 4 are exchanged. The rows named <code>Idempot</code> are a second <span class="mono">[8, 4, 4]</span> code, with
four words in common.</p>
<div class="controls"><button class="btn on" data-cw="Hamming">the rows named Hamming</button><button class="btn" data-cw="Idempot">the rows named Idempot</button></div>
<div class="grid2">
<div class="chart"><h4 id="h4a">The sixteen words</h4><div class="cap">Click a row to select it. The digits are the axes
<span class="mono">0 … 7</span>; the axis 0 is shaded. "On the Fano plane": the other seven digits as a set of points
of the thesis's plane.</div><div id="t4"></div></div>
<div class="chart"><h4>The thesis's Fano plane, and the selected word on it</h4><div class="cap">The lines of
<code>thesisFano</code> (the first of the paper's thirty, <code>thesisFano_eq</code>); point <span class="mono">p</span>
is the axis <span class="mono">p + 1</span>. Filled: the points of the selected word with the axis 0 deleted. A word of
weight 3 there is a line, of weight 4 the complement of a line.</div><div id="c4"></div><div class="stats" id="st4"></div></div>
</div>
<h3>Decoding</h3>
<p class="lede">Set any word of eight digits. The browser finds the nearest words of the code. <code>hamming_code</code>
proves that any two words of the code differ in at least four digits, so a word with one digit changed has exactly one
nearest word of the code and a word with two changed has none at distance one: one change is corrected, two are seen.
That consequence, the syndrome and the cosets below are computed here; they are not statements of this folder's
Lean.</p>
<div class="controls" id="dec"></div>
<div class="controls"><button class="btn" id="dsel">take the selected word</button><button class="btn" id="dflip">change one digit at random</button><button class="btn" id="dflip2">change two digits at random</button></div>
<div class="grid2">
<div class="chart"><h4>Distance to each word of the code</h4><div class="cap">The sixteen words of the rows named Hamming,
in the order of <code>rows</code>.</div><div id="c5"></div></div>
<div class="card" id="decout"></div>
</div>
<div class="chart"><h4>The 128 half-integer roots as eight cosets of the code</h4><div class="cap">A word of even weight
is the sign word of exactly one half-integer root. The 128 split into the code and seven cosets of sixteen, one for
each point of the Fano plane (its syndrome is that point's column). Counted in the browser; not a statement of this
folder's Lean.</div><div id="c6"></div></div>
<div class="grid2">
<div class="card" id="perm168"></div>
<div class="chart"><h4>The supports of ProjectedAreas are the code</h4><div class="cap">Each support (a set of four
axes, and the empty set and the whole), its word, and the word with the axes 3 and 4 exchanged
(<code>swap34</code>), which is a row named Hamming (<code>support_relabel</code>).</div><div id="t7"></div></div>
</div>
{defbox('YMGap/E8Names.lean', ['IsCode', 'puncture0', 'extendParity'], 'The code and the parity digit')}
{CARD([N + 'hamming_code', N + 'hamming_half', N + 'idempot_code', N + 'hamming_idempot', N + 'support_code',
       N + 'support_relabel', N + 'thesisFano_eq', N + 'thesisCode_weights', N + 'thesisKernel', N + 'hamming_puncture',
       N + 'hamming_extend', N + 'mem_codeLabellings', N + 'codeLabellings_nodup', N + 'codeLabellings_length'],
      "Lean: the two codes and the thesis's (E8Names)",
      {N + 'hamming_code': 'The rows named `Hamming` are the extended Hamming code.',
       N + 'hamming_half': 'They are the half-integer roots whose sign word is in the code.',
       N + 'hamming_puncture': "The appendix's Hamming code with the axis `0` deleted is the thesis's code, with no relabelling.",
       N + 'hamming_extend': "The appendix's Hamming code is the thesis's code with one parity digit.",
       N + 'codeLabellings_length': "168 of the 5040 relabellings carry the appendix's code to the thesis's, the identity among them."})}
</section>

<section id="fano">
<h2>4 · Thirty Fano planes and 480 octonions</h2>
<p class="lede">Eq. (16) of the paper lists thirty Fano planes on the points <span class="mono">1, …, 7</span>; each is a
Fano plane and they are different. The eleventh is the octonion of eq. (15) and Fig. 13, which is the Fano plane of
<code>PlaquetteCell</code>; the seventh is <code>ProjectedAreas.supports</code> through the axis 0; the first is the
thesis's. Each root carries two octonions, a Fano plane and a sign mask for each value of the flip bit: the 480 pairs
are all different, sixteen to each plane, and the 16 words left out have none. With the flip bit as a ninth digit,
<span class="mono">2⁹ = 512 = 480 + 32</span>.</p>
<div class="controls"><div class="ctl"><label>Fano plane of eq. (16): <b id="fkv"></b></label><input type="range" id="fk" min="1" max="30" step="1" value="11"></div>
<button class="btn" data-fk="1">1 · the thesis's</button><button class="btn" data-fk="7">7 · ProjectedAreas</button><button class="btn" data-fk="11">11 · eq. (15), PlaquetteCell</button></div>
<div class="grid2">
<div class="chart"><h4 id="h8">The plane</h4><div class="cap">Drawn on the usual figure by a relabelling the browser
finds; the labels are the paper's points 1 … 7.</div><div id="c8"></div><div class="note" id="n8"></div></div>
<div class="chart"><h4>The sixteen octonions on this plane</h4><div class="cap">Root, its word, the flip bit, and the
sign mask (in hexadecimal, as in eq. (17)). Click to select.</div><div id="t8"></div></div>
</div>
<div class="chart"><h4>All 480: thirty planes, sixteen octonions each</h4><div class="cap">Row: the plane; column: its
sixteen sign masks in increasing order. Colour: the flip bit. The two of the selected root are ringed.</div><div id="c9"></div>
<div class="legend"><span style="color:var(--c4)"><i></i>flipped (the first of the row's two)</span><span style="color:var(--c6)"><i></i>not flipped (the second)</span></div></div>
{CARD([N + 'paperFano_eq', N + 'paperFano_code', N + 'fanoTable_fano', N + 'fanoTable_nodup', N + 'fanoTable_eleven',
       N + 'fanoTable_seven', N + 'slots_length', N + 'slots_nodup', N + 'slots_per_plane', N + 'no_octonion_iff',
       N + 'nine_bits'], 'Lean: the Fano planes and the octonion columns (E8Names)',
      {N + 'slots_nodup': 'Each of the 480 octonions is given to exactly one root and one value of the flip bit.'})}
</section>

<section id="paths">
<h2>5 · A root is a word: the paths</h2>
<p class="lede">The letters are the eight simple roots of eq. (7). Every positive root is a word in them whose length is
its height, and every prefix of the word is a root: a path up the Hasse diagram, one letter at a time from a simple
root. The word, compressed to how often each letter is used, is the root; many paths give one root. The numbers of
roots of each height, read across, are the exponents <span class="mono">1, 7, 11, 13, 17, 19, 23, 29</span>; the
highest root has height 29, and <span class="mono">29 + 1 = 30</span> is the Coxeter number.</p>
<div class="chart"><h4>The Hasse diagram of the 120 positive roots</h4><div class="cap">Left to right: the height. An edge
joins a root to the root one letter higher (computed in the browser from <code>posRoots</code>); its colour is the
letter. Thick: the path of <code>paths</code> for the selected root (for a negative root, the path of its
negative).</div><div id="c10"></div><div class="legend" id="lg10"></div></div>
<div class="grid2">
<div class="card" id="pathout"></div>
<div class="chart"><h4>The heights, and the exponents read across</h4><div class="cap">Column: a height
<span class="mono">1 … 29</span>, one square for each root of that height. Row <span class="mono">k</span> is as long as
the <span class="mono">k</span>-th exponent read from the right. The selected root's height is marked.</div><div id="c11"></div></div>
</div>
<div class="grid2">
<div class="chart"><h4>The Dynkin diagram, from the Cartan matrix</h4><div class="cap">Node <span class="mono">i</span>
is the letter <span class="mono">i</span> (counted from zero, as <code>letter i</code>); an edge where
<code>cartan</code> has <span class="mono">−1</span>.</div><div id="c12"></div></div>
<div class="card" id="hamh"></div>
</div>
{CARD([P + 'cartan_eq_srm', P + 'posRoots_length', P + 'posRoots_nodup', P + 'posRoots_nonneg', P + 'posRoots_norm',
       P + 'simple_mem', P + 'paths_length', P + 'path_word', P + 'path_length', P + 'path_steps', P + 'height_counts',
       P + 'exponents', P + 'highest', P + 'rows_on_paths', P + 'rows_positive', P + 'hamming_heights',
       N + 'root_eq_combo', N + 'height_eq'], 'Lean: the paths (E8Paths) and the letters of a row (E8Names)',
      {P + 'path_steps': 'Every prefix is a root: the path climbs the Hasse diagram one letter at a time.',
       N + 'root_eq_combo': 'Every root is the sum of its letters, the simple roots, with the multiplicities of its `Rt8` column.'})}
</section>

<section id="fold">
<h2>6 · The fold: eight letters into four, and read back</h2>
<p class="lede">The fold of eq. (1) sends a vector of <span class="mono">ℤ⁸</span> to four golden coordinates
<span class="mono">aᵢ + bᵢφ</span>, a point of <span class="mono">ℤ[φ]⁴</span>: eight integer letters into four golden
ones. Because <span class="mono">φ</span> is irrational the four determine the eight, and the decoder
<code>unfoldIco</code> reads back twice the vector. The 240 roots go to 240 different points on two shells, 120 of square
length 16 and 120 of square length <span class="mono">16ϕ²</span> (<span class="mono">ϕ = 1/φ</span>); the small shell
is exactly the big one stepped down by <code>Ico.down</code>, multiplication by <span class="mono">φ⁻¹</span>, so the
two 600-cells are two levels of the icosian ladder of <code>E8Block</code>. The quarter turn, a symmetry of
<span class="mono">E₈</span> whose square is <span class="mono">−1</span>, exchanges the two shells. The thesis's
Elser–Sloane <span class="mono">R</span> (Ch 4 §4.5.2b) is <span class="mono">φ</span> times the same fold after a signed
permutation of the coordinates.</p>
<div class="grid2">
<div class="card" id="foldout"></div>
<div class="chart"><h4>The 240 images in a plane of four-space</h4><div class="cap">The four golden coordinates of each
root, projected on the plane where a rotation <span class="mono">x ↦ a x b</span> of four-space, for two of the 120 unit
icosians (real parts cos 72° and cos 60°), turns by 2π/30. The rotation and the plane are found in the browser; the
picture is not a statement of this folder's Lean.</div><div id="c13"></div>
<div class="controls" style="margin-top:6px"><button class="btn on" data-fv="plain">the images</button><button class="btn" data-fv="down">with the step down</button><button class="btn" data-fv="quarter">after the quarter turn</button></div>
<div class="legend"><span style="color:var(--c1)"><i></i>big shell, square length 16</span><span style="color:var(--c2)"><i></i>small shell, square length 16ϕ²</span><span style="color:var(--muted)"><i class="ln"></i>a line: the step or the turn</span></div></div>
</div>
<div class="stats" id="st13"></div>
{defbox('YMGap/H4Fold.lean', ['foldIco', 'unfoldIco', 'quarter'], 'The fold, the decoder and the quarter turn')}
{CARD([F + 'fold_symm', F + 'fold_mul_foldInv', F + 'foldInv_mul_fold', F + 'fold_eigen', F + 'top_bottom', F + 'top_twin',
       F + 'fold_top', F + 'twin_coord', F + 'par_foldIco', F + 'perp_foldIco', F + 'unfold_fold', F + 'foldIco_injective',
       F + 'golden_int_eq', F + 'fold_top_injective'], 'Lean: the matrix and nothing lost (H4Fold)',
      {F + 'fold_mul_foldInv': "The fold is invertible (against the paper's remark that its rows are not independent).",
       F + 'unfold_fold': 'The decoder reads back twice the vector.',
       F + 'fold_top_injective': 'The four real coordinates of the fold determine the vector of `ℤ⁸`.'})}
{CARD([F + 'images_nodup', F + 'shells', F + 'shell_counts', F + 'small_eq_down_big', F + 'shell_ratio', F + 'par_big',
       F + 'par_small', F + 'big_halves', F + 'cell24H4_hurwitz', F + 'H4_shells'], 'Lean: the 240 roots, the two shells, the units (H4Fold)',
      {F + 'small_eq_down_big': 'The small shell is the big shell stepped down by `φ⁻¹`.',
       F + 'cell24H4_hurwitz': "The appendix's `24cellH4` is the Hurwitz units of `HurwitzOrder`."})}
{CARD([F + 'esR_eq_fold', F + 'esRbar_eq_twin', F + 'esR_mulVec', F + 'esR_sq', F + 'esPerm_roots', F + 'quarter_quarter',
       F + 'quarter_roots', F + 'U3_orth', F + 'twin_quarter', F + 'quarter_AB', F + 'quarter_par', F + 'quarter_shells'],
      "Lean: the thesis's fold and the quarter turn (H4Fold)",
      {F + 'esR_eq_fold': "The thesis's `R` is `φ` times Moxness's fold, its rows and columns permuted and signed.",
       F + 'quarter_shells': 'The quarter turn exchanges the two shells on the 240 roots.'})}
<h3>The golden unit: the fold's step and the Hecke step at 167</h3>
<p class="lede"><code>Ico.down</code>, the step from the big shell to the small, multiplies the golden coordinates by
<span class="mono">ϕ = 1/φ</span> and the conjugate ones by <span class="mono">−φ</span>, the two roots of
<span class="mono">t² + t = 1</span>, so <span class="mono">D² + D = 1</span>. At level 167 the half-steps
<span class="mono">B₂</span>, <span class="mono">B₃</span> on the flip-odd observables satisfy the same
<span class="mono">B² + B = 1</span> (<code>Flip167</code>), and the two Frobenius traces at 2 of the genus-two curve of
<code>GoldenCurve</code> are the same two numbers: the Hecke eigenvalues of <code>167.2.a.a</code> at 2 are the fold's
two factors, one on each side of the Galois pair. The statements join the numbers; no map between the fold and the
classes at 167 is built.</p>
{CARD([F + 'golden_unit_roots', F + 'icoCoord_down', F + 'icoConj_down', F + 'down_golden', F + 'down_golden_int',
       F + 'hecke167_golden', F + 'frobenius167_golden', 'Flip167.golden_two', 'GoldenCurve.sumTwo_eq',
       'GoldenCurve.prodTwo_eq'], 'Lean: the golden unit (H4Fold, Flip167, GoldenCurve)')}
<h3>The letters of the 600-cell</h3>
<p class="lede">The sum over the 120 unit icosians (the big shell, halved) of the character of spin
<span class="mono">n/2</span> is zero for <span class="mono">n = 1, …, 11</span>, and the first nonzero one is at spin 6;
the 24 Hurwitz units see spin 3. The chart computes the average of the character over each set in the browser with the
recursion of <code>HalfStepLetters.symTr</code> (trace twice the real part, determinant 1); the Lean statements, in
<code>icoTr</code>'s scaling, are named below. That the averages are the letters of an operator needs the 120 to be a
group, which is not proved here.</p>
<div class="chart"><h4>Average character by spin</h4><div class="cap">Bars: computed in the browser (float64). A ring: a
value stated in Lean, read from the conclusion of the statement and rescaled.</div><div id="c14"></div>
<div class="legend"><span style="color:var(--c1)"><i></i>the 120 unit icosians</span><span style="color:var(--c3)"><i></i>the 24 Hurwitz units (rows named 24cellH4)</span><span style="color:var(--ink)"><i></i>a Lean value</span></div></div>
{CARD([F + 'ico_count', F + 'ico_design', F + 'ico_spin_six', F + 'ico_after', F + 'tetra_vs_ico'], 'Lean: the letters of the 600-cell (H4Fold)')}
</section>

<section id="e8">
<h2>7 · E₈ in the paper's projection</h2>
<p class="lede">The paper's <span class="mono">E₈</span> is the split real even form: the 112 roots of
<span class="mono">D₈</span> and the 128 half-integer roots, from the simple roots of its eq. (7), with Cartan matrix
<span class="mono">srm · srmᵀ</span> (eq. (8)) and every vertex <span class="mono">srmᵀ · root</span> (eq. (9)). Its
Fig. 1 is the Petrie projection. To draw it the paper takes the Van Oss basis of the 600-cell, three vectors
<span class="mono">x, y, z</span> with zeros in the first four coordinates (eq. (2)), and projects
<span class="mono">E₈</span> on <span class="mono">X, Y, Z = H4fold⁻¹ · (x, y, z)</span> (eq. (3)). Here
<span class="mono">H4fold⁻¹</span> is <code>H4Fold.foldInv</code>, the inverse the Lean proves
(<code>fold_mul_foldInv</code>), applied in the browser to eq. (2). It gives 23 of the 24 printed entries of eq. (3). The
fifth entry of <span class="mono">Y</span> is printed <span class="mono">1/4</span>; <code>foldInv · y</code> gives
<span class="mono">0</span>. With <span class="mono">0</span>, <span class="mono">X</span> and <span class="mono">Y</span> are
orthogonal and of equal length and the 240 roots fall on eight rings of thirty, the picture of Fig. 1; with the printed
<span class="mono">1/4</span> they are not. So the printed entry is a misprint, and the paper's projection is the
fold's inverse on the 600-cell's basis. The Lean states this: <code>eq3_X</code>, <code>eq3_Y</code>,
<code>eq3_Z</code> give eq. (3) in closed form, <code>eq3_Y_fifth</code> the zero, <code>eq3_orth</code> the
orthogonality, <code>eq3_printed_not_orth</code> its failure with the printed entry. Which side of the fold it shows can be read off the definitions: the vectors of
eq. (2) live on the coordinates 5–8, and the rows 5–8 of <code>foldInv</code> are the rows of <code>twin</code> divided
by four, so <span class="mono">v · X</span> is the Van Oss projection of the twin of <span class="mono">v</span>, the
Galois partner (<code>top_twin</code>), where the two shells change places (<code>Ico.perp</code> is 16 on the big shell
and <span class="mono">16φ²</span> on the small). The Lean states it too: <code>foldInv_bottom</code>, <code>vanOss_twin</code>,
<code>perp_big</code>, <code>perp_small</code>, and <code>twin_small</code>: on the twin the small shell is the big one
times <span class="mono">−φ</span>, so (<code>vanOss_small</code>) every point of the small shell projects to
<span class="mono">−φ</span> times a point of the big. Coloured by the fold's shell (section 1), each of the eight rings
of Fig. 1 is one shell, and the four rings of the small shell are φ times the four of the big. That the roots fall on
eight rings of thirty is the browser's count, not a statement of this folder's Lean.</p>
<div class="controls"><button class="btn on" data-bs="paper">the paper's basis, foldInv · eq. (2)</button><button class="btn" data-bs="printed">eq. (3) as printed</button><button class="btn" data-bs="cox">the Coxeter element of srm</button>
<button class="btn" id="edges">the 6720 edges</button>
<div class="ctl"><label>turn the three-dimensional projection about its vertical axis: <b id="tnv"></b></label><input type="range" id="tn" min="0" max="180" step="1" value="0"></div></div>
<div class="grid2">
<div class="chart"><h4 id="h7">The 240 roots</h4><div class="cap" id="cap7"></div><div id="c7"></div><div class="legend" id="lg7"></div></div>
<div class="card" id="eq3"></div>
</div>
<div class="stats" id="st7"></div>
{defbox('YMGap/H4Fold.lean', ['fold', 'foldInv'], 'The fold of eq. (1) and its inverse')}
{CARD([F + 'eq3_X', F + 'eq3_Y', F + 'eq3_Z', F + 'eq3_Y_fifth', F + 'eq3_orth', F + 'eq3_printed_not_orth'],
      "Lean: the paper's eq. (3) (H4Fold)",
      {F + 'eq3_Y_fifth': 'The fifth entry of `Y` is zero, not the `1/4` printed in eq. (3).',
       F + 'eq3_printed_not_orth': 'With the printed `1/4`, `X` and `Y` are not orthogonal: their product is `−φ³ sin(2π/60)/8`.'})}
{CARD([F + 'foldInv_bottom', F + 'foldInv_mulVec_bottom', F + 'vanOss_twin', F + 'perp_big', F + 'perp_small',
       F + 'twin_small', F + 'vanOss_small'], 'Lean: the projection reads the twin, where the shells change places (H4Fold)',
      {F + 'foldInv_bottom': 'The rows 5–8 of `foldInv` are the twin rows divided by four.',
       F + 'twin_small': 'On the twin the small shell is the big one times `−φ`, both ways.',
       F + 'vanOss_small': "In the paper's projection every point of the small shell is `−φ` times a point of the big one."})}
{CARD([F + 'fold_mul_foldInv', F + 'foldInv_mul_fold', F + 'fold_symm', P + 'cartan_eq_srm', N + 'root_eq_combo',
       N + 'root_shapes', N + 'root_count'], 'Lean: the inverse, and the roots from the simple roots',
      {P + 'cartan_eq_srm': 'The Cartan matrix is the Gram matrix of the simple roots of eq. (7) (doubled, so four times).'})}
<h3>The 240 roots are Shioda's: rh-lean's Hodge model</h3>
<p class="lede">rh-lean's <code>E8Hodge.lean</code> is copied to this folder (<code>ym_gap/E8Hodge.lean</code>, adapted in
<code>E8Hodge.pin.diff</code>; its statements are in the library <code>RHVendor</code>, outside the reading of
<code>YMGap/</code>, so they appear here by name only). It is the Néron–Severi lattice
<span class="mono">U ⊕ E₈(−1)</span> of a rational elliptic surface: signature <span class="mono">(1, 9)</span>
(<code>lattice_signature_1_9</code>), the ample-type class <span class="mono">H = e + f</span>, the Hodge index
(<code>hodge_perp_negDef</code>), and Shioda's Mordell–Weil lattice <span class="mono">E₈</span> on the complement of
<span class="mono">U</span>, with the Cartan form as height (<code>shioda_e8</code>) and 240 classes of height two
(<code>e8_height_two_card</code>). The paper's Cartan matrix is Mathlib's <span class="mono">E₈</span> with its nodes
relabelled, and the 240 roots of the table are exactly those 240 classes. The model's own audit: its Hodge hypothesis is
checked from the definiteness of <span class="mono">E₈</span>, not derived from geometry; for the Wilson spectra the
Hodge index (<code>HodgeIndex.FamilyHodge</code>) is open.</p>
{CARD([P + 'paperNode_bijective', P + 'cartan_eq_E8', P + 'rows_eq_rootList', P + 'rows_shioda_height',
       'HodgeIndex.hasIndex_iff_gap', 'YangMills.FamilyHodge'], 'Lean: the roots in the Hodge model (E8Paths), and the Hodge index of the transfer form (HodgeIndex)',
      {P + 'rows_eq_rootList': "In Mathlib's coordinates the 240 roots of the table are exactly rh-lean's `rootList`, the integer vectors of `E₈` form two.",
       P + 'rows_shioda_height': 'Every root of the table is a section of Shioda height two in `U ⊕ E₈(−1)`.'})}
</section>

<section id="paper">
<h2>8 · The paper, claim by claim</h2>
<p class="lede">J. G. Moxness, <i>The 3D Visualization of E8 using an H4 Folding Matrix</i> (TheoryOfEverything.org,
December 2014), rh-lean <code>literature/papers/E8toH4fold.pdf</code>, read in full: fourteen pages and the two appendices.
Its mathematical claims, where the Lean of this folder stands on each, and what it does not use. The physics of the
paper (Lisi's E₈ GraviGUT particle assignments, the quantum bits, the charge formula, the triality rotations of eqs.
(11)–(13), the Higgs mass of §IV) is not used or tested here; its own bibliography includes Distler and Garibaldi,
"There is No 'Theory of Everything' Inside E₈".</p>
{PAPER_TABLE}
</section>


<section id="triangle">
<h2>9 · The triangle makes the lattice: the ladders merged</h2>
<p class="lede">The Dynkin diagram of the code's <span class="mono">E₈</span> is a star: from the branch node its arms have
1, 2 and 4 vertices (section 5). Counting the branch node, that is the triangle <span class="mono">(2, 3, 5)</span>.
For every triangle <span class="mono">(p, q, r)</span> the form of the star <span class="mono">T_{{p,q,r}}</span>,
eliminated along its arms from their free ends, is a sum of positive squares plus
<span class="mono">(1/p + 1/q + 1/r − 1) c²</span> on the branch node: the triangle's angle excess over
<span class="mono">π</span>. For <span class="mono">(2, 3, n)</span> that weight is <code>LadderGap.excess n / π</code>, the
curvature of the triangle ladder. So the triangle gives the lattice its dimension (the star has
<span class="mono">n + 3</span> vertices) and its geometry: positive definite on the sphere
(<span class="mono">n &lt; 6</span>: <span class="mono">A₄, D₅, E₆, E₇, E₈</span>), a null vector when flat
(<span class="mono">n = 6</span>: affine <span class="mono">E₈</span>, whose marks are the null vector), one negative
direction when hyperbolic (<span class="mono">n &gt; 6</span>: <span class="mono">E₁₀, E₁₁, …</span>, the shape of the Hodge
index). The code's 168 is Hurwitz's count for the <span class="mono">(2, 3, 7)</span> triangle at genus 3.</p>
<p class="lede">The <span class="mono">(2, 3, 7)</span> rung is rh-lean's Hodge model. An integer change of variables
with an integer inverse (<code>toStar</code>, <code>fromStar</code>) puts the <span class="mono">E₈</span> coordinates on
the <span class="mono">(2, 3, 5)</span> sub-star and the hyperbolic plane <span class="mono">U</span> on
<span class="mono">δ</span>, the marks of the flat <span class="mono">(2, 3, 6)</span> sub-star, and
<span class="mono">α + δ</span>, <span class="mono">α</span> the last vertex. The star's form there is minus the
Néron–Severi form <span class="mono">U ⊕ E₈(−1)</span> of <code>E8Hodge</code> (<code>e10_hodge</code>):
<span class="mono">E₁₀ = T_{{2,3,7}} ≅ U ⊕ E₈</span>. The model's ample class <span class="mono">H = e + f</span> is
<span class="mono">2δ + α</span>, of square <span class="mono">−2</span> on the star (<code>e10_ample</code>): the one
negative direction of the hyperbolic rung is the Hodge index's ample class.</p>
<p class="lede">And the transfer form. The Hodge index of the transfer form, line A's open input
(<code>HodgeIndex.HasIndex</code>, which is the gap), is rh-lean's Hodge hypothesis with the top state of the transfer
step as the class (<code>hasIndex_iff_hodgeHyp</code>): the photon stands where the ample class stands. An isometry of the
transfer form into a Hodge lattice, for instance minus the <span class="mono">(2, 3, 7)</span> star, sending the top state
to the ample class gives the index and so the gap (<code>hasIndex_of_isometry</code>, <code>hasIndex_of_star7</code>), and
along the family it is a door to the terminal (<code>jointExistenceWithGap_of_isometry</code>). Over the reals the
isometry is the index and no more (<code>hasIndex_iff_isometry</code>, <code>familyIsometry_iff_familyHodge</code>): the
door restates <code>FamilyHodge</code>, which stays open.</p>
<p class="lede">The targets grow with the spectra. For every <span class="mono">n</span> the star has a bilinear form
(<code>starBilN</code>); for <span class="mono">n &gt; 6</span> every class of negative square is an ample class
(<code>starN_hodgeHyp</code>, from <code>hodgeHyp_of_oneNeg</code>: nonnegative on the hyperplane of the centre, negative on
one class), and a class of negative square exists exactly when the triangle is hyperbolic (<code>starN_neg_iff</code>).
An isometry of the transfer form into minus the star of <span class="mono">(2, 3, m)</span>, the photon on such a class,
gives the index (<code>hasIndex_of_starN</code>); along the family, a door to the terminal
(<code>jointExistenceWithGap_of_starIsometry</code>). And conversely the index gives such an isometry into the star of
<span class="mono">(2, 3, 2N + 7)</span>, <span class="mono">N</span> the number of states: the top state to a multiple
of the marks, which pair to zero with every vertex of the long arm, and the other states to multiples of its even
vertices (<code>starIsometry_of_hasIndex</code>). So the star door is exactly the index
(<code>familyStarIsometry_iff_familyHodge</code>), with a target of every size, and <code>FamilyHodge</code> stays open.</p>
<div class="controls"><div class="ctl"><label>the triangle <span class="mono">(2, 3, n)</span>: <b id="tnn"></b></label><input type="range" id="tn3" min="1" max="12" step="1" value="5"></div>
<button class="btn" data-tn="5">n = 5, the code's E₈</button><button class="btn" data-tn="6">n = 6, flat</button><button class="btn" data-tn="7">n = 7, Klein's</button></div>
<div class="grid2">
<div class="chart"><h4 id="h9a">The star</h4><div class="cap">The branch node <span class="mono">c</span> and the three arms;
each vertex carries its mark <span class="mono">(k + 1)/(m + 1)</span> on an arm of <span class="mono">m</span> vertices
(scaled to integers). On the marks the squares vanish and the form is the weight on the centre
(<code>star_23n_marks</code>).</div><div id="c9a"></div></div>
<div class="chart"><h4>The weight on the centre, rung by rung</h4><div class="cap"><span class="mono">1/n − 1/6</span>
(<code>star_23n</code>; <code>LadderGap.excess n / π</code>), computed in the browser for each rung.</div><div id="c9b"></div></div>
</div>
<div class="stats" id="st9"></div>
{CARD([T + 'pathForm_eq', T + 'starForm_eq', T + 'star_23n', T + 'star_23n_marks', T + 'star_posDef',
       T + 'star_affine_null', T + 'star_lorentzian', T + 'star_dimension', T + 'e8_star', T + 'code_klein',
       'LadderGap.excess_pos_iff', 'LadderGap.excess_eq_zero_iff', 'LadderGap.excess_neg_iff',
       T + 'toStar_fromStar', T + 'fromStar_toStar', T + 'toStar_cast', T + 'e10_hodge', T + 'toStar_ample',
       T + 'e10_ample', T + 'e10_shioda', 'TriangleHodge.hasIndex_iff_hodgeHyp', 'TriangleHodge.star7_hodgeHyp',
       'TriangleHodge.hasIndex_of_isometry', 'TriangleHodge.hasIndex_iff_isometry', 'familyIsometry_iff_familyHodge',
       'jointExistenceWithGap_of_isometry', 'HodgeIndex.hasIndex_iff_gap', 'TriangleHodge.starBilN_self',
       'TriangleHodge.hodgeHyp_of_oneNeg', 'TriangleHodge.starN_hodgeHyp', 'TriangleHodge.starN_neg_iff',
       'TriangleHodge.hasIndex_of_starN', 'familyHodge_of_familyStarIsometry', 'jointExistenceWithGap_of_starIsometry',
       'TriangleHodge.starBilN_eArm', 'TriangleHodge.starBilN_marks_eArm', 'TriangleHodge.starIsometry_of_hasIndex',
       'TriangleHodge.hasIndex_iff_starIsometry', 'familyStarIsometry_iff_familyHodge'],
      'Lean: the star of the triangle (TriangleLattice) and the curvature (LadderGap)',
      {T + 'starForm_eq': "For every triangle, the star's form is the squares plus `(1/p + 1/q + 1/r − 1) c²`.",
       T + 'star_23n': 'For `(2, 3, n)` the weight on the centre is the excess of the triangle over `π`.',
       T + 'star_lorentzian': 'For `n > 6`: one negative direction, positive definite on `c = 0`.',
       T + 'code_klein': "The code's 168 is `2(g − 1)/|excess(7)/π|` at genus 3."})}
{doc_part('TriangleLattice', 'What this settles')}
</section>

<section id="golay">
<h2>10 · The next rung: the Golay code</h2>
<p class="lede">The extended binary Golay code <span class="mono">[24, 12, 8]</span> keeps the rate of the code of
<span class="mono">E₈</span> (half the letters carry the message) at three times the length, and has minimum distance
<span class="mono">8</span> against <span class="mono">4</span>: it corrects three errors where the code of
<span class="mono">E₈</span> corrects one. It is the next rung of the ladder <span class="mono">[7, 4, 3]</span>,
<span class="mono">[8, 4, 4]</span> (<span class="mono">E₈</span>), <span class="mono">[24, 12, 8]</span> (Leech), not a
different compression (README, "The Golay code: the rung after E₈"). Three modules carry it.
<code>GolayCode.lean</code> is the sphere-packing project's construction, ported from rh-lean: the systematic encoder
<span class="mono">m ↦ (m | m X)</span>, with <span class="mono">X</span> the <span class="mono">12 × 12</span> matrix of the
Paley biplane <span class="mono">2-(11, 5, 2)</span> on <span class="mono">ℤ/11</span>, whose blocks are the translates
of the nonzero squares mod 11; the minimum distance <span class="mono">8</span> is a kernel check over the 4095 nonzero
messages in sixteen chunks. <code>GolayQR.lean</code> proves that the code built from the squares mod 23, extended by a
parity digit and relabelled by <code>sigma</code>, is the same code. <code>GolayOctads.lean</code> counts its 759 words of
weight 8 with the kernel, chunk by chunk. Nothing in the three joins the code to the gauge field or to the classes at 23
of <code>Level23</code>; the section is not on a route.</p>
<h3>The ladder</h3>
<p class="lede">Each rung's length, number of words, minimum distance and weights are counted here in the browser from
the words: the <span class="mono">[7, 4, 3]</span> from the row span of <code>thesisFano</code> (section 3), the
<span class="mono">[8, 4, 4]</span> from the rows named <code>Hamming</code>, the <span class="mono">[24, 12, 8]</span>
from the matrix <span class="mono">X</span> below. The Lean states each code (right). The rate
<span class="mono">k/n</span> and the number of errors corrected, <span class="mono">⌊(d − 1)/2⌋</span>, are arithmetic
on those numbers.</p>
<div class="tbl"><table><thead><tr><th>rung</th><th>length n</th><th>words 2^k</th><th>minimum distance d</th><th>rate k/n</th>
<th>errors corrected</th><th>weights (browser)</th><th>Lean</th></tr></thead><tbody>
<tr><td>the thesis's Hamming code (Ch 8 §8.5.3b)</td><td class="n" id="gl0n"></td><td class="n" id="gl0k"></td><td class="n" id="gl0d"></td><td class="n" id="gl0r"></td><td class="n" id="gl0e"></td><td class="n" id="gl0w"></td><td>{S(N + 'thesisCode_weights')}</td></tr>
<tr><td>the code of <span class="mono">E₈</span> (the rows named Hamming)</td><td class="n" id="gl1n"></td><td class="n" id="gl1k"></td><td class="n" id="gl1d"></td><td class="n" id="gl1r"></td><td class="n" id="gl1e"></td><td class="n" id="gl1w"></td><td>{S(N + 'hamming_code')}<br>{S(N + 'hamming_extend')}</td></tr>
<tr><td>the extended binary Golay code (Leech)</td><td class="n" id="gl2n"></td><td class="n" id="gl2k"></td><td class="n" id="gl2d"></td><td class="n" id="gl2r"></td><td class="n" id="gl2e"></td><td class="n" id="gl2w"></td><td>{S('GolayCode.isExtendedBinaryGolayCode_extendedBinaryGolayConcrete')}</td></tr>
</tbody></table></div>
<div class="chart"><h4>The weight enumerators of the three rungs</h4><div class="cap">The number of words of each
weight, against the weight as a share of the length. Counted in the browser from the words; a picture, not a
statement. Each enumerator is symmetric: the all-ones word is in each code.</div><div id="c10a"></div>
<div class="legend"><span style="color:var(--c4)"><i></i>[7, 4, 3]</span><span style="color:var(--c1)"><i></i>[8, 4, 4]</span><span style="color:var(--c2)"><i></i>[24, 12, 8]</span></div></div>
<h3>The matrix X, from the squares mod 11</h3>
<p class="lede"><code>squareSet</code> is <span class="mono">{{{', '.join(str(x) for x in G['squares'])}}}</span> in
<code>ZMod 11</code>, read from <code>GolayCode.lean</code>; <code>squareSet_eq_squares</code> proves it is the set of
nonzero squares mod 11. The block <span class="mono">i</span> of the biplane is <span class="mono">squareSet + i</span>
(<code>biplaneIncidence</code>), and <span class="mono">X = (0 1ᵀ ; 1 (J − B))</span>: a zero and eleven ones on top,
and below a leading one and the complement of the block. The browser computes <span class="mono">X</span> from those
definitions; select a row to see its block.</p>
<div class="controls"><div class="ctl"><label>row of <span class="mono">X</span>: <b id="gxv"></b></label><input type="range" id="gx" min="0" max="11" step="1" value="1"></div></div>
<div class="grid2">
<div class="chart"><h4>X (12 × 12, over 𝔽₂)</h4><div class="cap">Filled: 1. The first row and column are the
border <span class="mono">(0 1ᵀ ; 1 ·)</span>; the selected row is ringed and its block of the biplane (the zeros of
its last eleven letters) marked below it.</div><div id="c10b"></div></div>
<div><div class="stats" id="st10b"></div>
{defbox('YMGap/GolayCode.lean', ['squareSet', 'biplaneIncidence', 'X', 'parity', 'encode'], 'The biplane, X and the encoder')}</div>
</div>
<h3>The encoder</h3>
<p class="lede">Set the twelve letters of a message; the browser applies <code>encode</code>: the message, then its twelve
parities <span class="mono">Σᵢ mᵢ X i j</span>. That every nonzero message gives a word of weight at least 8 is
<code>minWeight_eq_eight</code>, checked by the kernel; here it is only recounted.</p>
<div class="controls" id="gm"></div>
<div class="controls"><button class="btn" id="gmr">a random message</button><button class="btn" id="gm0">the unit message e₀</button><button class="btn" id="gmz">clear</button></div>
<div class="card" id="gmo"></div>
<h3>The weights and the 759 octads</h3>
<div class="grid2">
<div class="chart"><h4>The weight distribution</h4><div class="cap">The script's count in
<code>scratch_golay/weights.out</code> (read when this page was written) and the browser's count of the 4096 encoded
messages. The Lean states the 759 of weight 8 (<code>weight8Words_card</code>, <code>octads_card</code>) and the minimum
8; the weights 12, 16 and 24 are the script's and the browser's only.</div><div id="c10c"></div>
<div class="legend"><span style="color:var(--c1)"><i></i>scratch_golay/weights.out</span><span style="color:var(--c3)"><i></i>the browser</span></div></div>
<div class="chart"><h4>The sixteen chunks of the 759</h4><div class="cap">The messages numbered by <span class="mono">ℕ</span>
(bit <span class="mono">i</span> of <span class="mono">n</span> is letter <span class="mono">i</span>, <code>msgOfNat</code>),
in chunks of 256: the counts the theorems <code>chunk0</code> … <code>chunk15</code> state, read from their conclusions,
and the browser's recount.</div><div id="c10d"></div>
<div class="legend"><span style="color:var(--c2)"><i></i>Lean (chunk0 … chunk15)</span><span style="color:var(--c3)"><i></i>the browser</span></div></div>
</div>
<div class="stats" id="st10c"></div>
<h3>From the prime 23: the quadratic-residue code and the relabelling</h3>
<p class="lede"><code>qrSet</code>, read from <code>GolayQR.lean</code>, is the set of nonzero squares mod 23
(<code>qrSet_eq_squares</code>). <code>qrShift k</code> is the indicator of <span class="mono">qrSet + k</span>; the
twenty-three shifts span the quadratic-residue code of length 23. <code>extendL</code> adds the parity digit at index 23,
and <code>sigma</code>, a bijection of the 24 coordinates found by Sage (<code>scratch_golay/qr23.sage</code>), relabels
them: <code>phiFun w k = extendFun w (sigma k)</code>. <code>shift_mem</code>: each relabelled shift is
<code>encode</code> of its own first twelve letters, so it is a Golay word; <code>basis_eq</code>: each Golay generator is
the relabelled sum of the shifts in <code>basisK i</code>. The kernel checked both (23 and 12 cases); the browser repeats
them on the definitions read from the source. So the prime 23 gives the code of length <span class="mono">23 + 1</span>
directly.</p>
<div class="controls"><div class="ctl"><label>the shift <span class="mono">k</span> = <b id="gqv"></b></label><input type="range" id="gq" min="0" max="22" step="1" value="0"></div></div>
<div class="chart"><h4>sigma, read from the Lean source</h4><div class="cap">Top: the 24 letters of the extended shift
(index 23 the parity digit). Bottom: the 24 coordinates of the Golay code. A line joins the letter
<span class="mono">sigma k</span> above to the coordinate <span class="mono">k</span> below. Filled: the letters equal to
1 of the selected shift, before and after the relabelling; the bottom twelve on the left are the message.</div><div id="c10e"></div></div>
<div class="stats" id="st10e"></div>
{CARD(['GolayCode.squareSet_eq_squares', 'GolayCode.extendedBinaryGolayConcrete_linear',
       'GolayCode.extendedBinaryGolayConcrete_card', 'GolayCode.minWeight_eq_eight', 'GolayCode.minDist_eq_minWeight',
       'GolayCode.isExtendedBinaryGolayCode_extendedBinaryGolayConcrete', 'GolayQR.qrSet_eq_squares',
       'GolayQR.sigma_bijective', 'GolayQR.shift_mem', 'GolayQR.basis_eq', 'GolayQR.extQRCode_eq_golay',
       'GolayQR.golay_eq_extendedQR', 'GolayQR.isExtendedBinaryGolayCode_extQR', 'GolayCode.chunk0',
       'GolayCode.chunk15', 'GolayCode.count_total', 'GolayCode.weight8Words_card', 'GolayCode.support_injective',
       'GolayCode.octads_card', 'GolayCode.IsExtendedBinaryGolayCode'],
      'Lean: the Golay code (GolayCode, GolayQR, GolayOctads)',
      {'GolayCode.isExtendedBinaryGolayCode_extendedBinaryGolayConcrete':
           'The concrete code is linear, has `2¹²` words and minimum distance `8`.',
       'GolayQR.golay_eq_extendedQR': 'The Golay code of `GolayCode` is the extended quadratic-residue code mod `23`, '
                                      'with the coordinates relabelled by `sigma`.',
       'GolayCode.weight8Words_card': 'The concrete Golay code has exactly `759` words of weight `8`.',
       'GolayCode.octads_card': 'They have `759` different supports, the octads.'})}
{V.written([golay_readme]) if golay_readme else '<p class="note">No README section "The Golay code".</p>'}
</section>
<section id="not">
<h2>What is not here</h2>
<p class="lede">The modules' own words on what they settle and what they do not, and the row of the plan, as
written.</p>
{doc_part('E8Names', 'What this settles', True)}
{doc_part('E8Paths', 'What it means here', True)}
{doc_part('H4Fold', 'What this settles', True)}
{doc_part('GolayCode', 'What is not here', True)}
{doc_part('GolayQR', 'What is not here', True)}
{doc_part('GolayOctads', 'What is not here', True)}
<h3>The row of the plan (PLAN.md, "The connections that are theorems", as written)</h3>
{row_html(plan_head, plan_r)}
</section>
'''

    script = r'''
const C = k => 'var(--c' + k + ')';
const stat = (b, s) => `<div class="stat"><b>${b}</b><span>${s}</span></div>`;
const PHI = (1 + Math.sqrt(5)) / 2, PSI = (1 - Math.sqrt(5)) / 2;
const R = D.rows, NM = D.names;           // R[i] = [seq, bits, qbits, v (doubled), rt, ht, names, fpi, mask]
const sq = v => v.reduce((s, x) => s + x * x, 0);
const pop = b => { let c = 0; for (; b; b >>>= 1) c += b & 1; return c; };
const bin = (b, n = 8) => b.toString(2).padStart(n, '0');
const minus = s => String(s).replace(/-/g, '−');
const isRoot = r => sq(r[3]) === 8;
const isHalf = r => r[3].every(x => x === 1 || x === -1);
const kindOf = r => !isRoot(r) ? 'ortho' : isHalf(r) ? 'half' : 'd8';
const KIND = {half: ['half-integer root', C(1)], d8: ['root of D₈', C(3)], ortho: ['±eᵢ, not a root (8Ortho)', C(5)]};
const has = (r, k) => r[6].includes(k);
const nmIdx = s => NM.findIndex(n => n[0] === s);
const HAM = nmIdx('Hamming'), IDE = nmIdx('Idempot'), C24H = nmIdx('cell24H4');
const BYBITS = []; R.forEach((r, i) => { BYBITS[r[1]] = i; });
const vkey = v => v.join(',');
const BYV = new Map(R.map((r, i) => [vkey(r[3]), i]));
const halfS = x => minus(x % 2 === 0 ? String(x / 2) : (x < 0 ? '-' : '') + '½');
const vecS = v => '(' + v.map(halfS).join(', ') + ')';
const listS = v => '(' + v.map(minus).join(', ') + ')';
let SEL = 0, NAME = HAM, PC = 'name', CW = 'Hamming', DEC = 0, FK = 11, FV = 'plain';

// ---- the fold (H4Fold's definitions, on the doubled vectors)
const foldIco = v => [2 * v[4], v[2] + v[6] - (v[1] - v[5]), v[1] + v[5] - (v[3] - v[7]), v[3] + v[7] - (v[2] - v[6]),
  v[0] - v[4], v[1] - v[5], v[3] - v[7], v[2] - v[6]];
const unfoldIco = x => { const [a0, a1, a2, a3, b0, b1, b2, b3] = x;
  return [(a0 + b0) + b0, (a2 + b2) + b1, (a1 + b1) + b3, (a3 + b3) + b2, (a0 + b0) - b0, (a2 + b2) - b1, (a1 + b1) - b3, (a3 + b3) - b2]; };
const icoA = x => x.reduce((s, c) => s + c * c, 0);
const icoB = x => { let s = 0; for (let i = 0; i < 4; i++) s += 2 * x[i] * x[4 + i] + x[4 + i] * x[4 + i]; return s; };
const down = x => [x[4] - x[0], x[5] - x[1], x[6] - x[2], x[7] - x[3], x[0], x[1], x[2], x[3]];
const up = x => [x[4], x[5], x[6], x[7], x[0] + x[4], x[1] + x[5], x[2] + x[6], x[3] + x[7]];
const quarter = v => [-v[4], -v[2], v[1], -v[5], v[0], v[3], v[7], -v[6]];
const gold = x => [0, 1, 2, 3].map(i => x[i] + x[4 + i] * PHI);
const twinc = x => [0, 1, 2, 3].map(i => x[i] + x[4 + i] * PSI);
const IMG = R.map(r => isRoot(r) ? foldIco(r[3]) : null);
const BYIMG = new Map(); IMG.forEach((x, i) => { if (x) BYIMG.set(vkey(x), i); });
const shellOf = i => !IMG[i] ? null : icoA(IMG[i]) === 16 ? 'big' : icoA(IMG[i]) === 32 ? 'small' : '?';

// ---- linear algebra for the two projection planes (pictures only)
const dot = (a, b) => a.reduce((s, x, i) => s + x * b[i], 0);
const matMul = (A, B) => A.map(r => B[0].map((_, j) => r.reduce((s, x, k) => s + x * B[k][j], 0)));
const eye = n => [...Array(n)].map((_, i) => [...Array(n)].map((_, j) => +(i === j)));
function nullPlane(A){ const n = A.length, M = A.map(r => r.slice()), cp = [...Array(n).keys()];
  for (let k = 0; k < n - 2; k++){ let bi = k, bj = k, bv = -1;
    for (let i = k; i < n; i++) for (let j = k; j < n; j++){ const a = Math.abs(M[i][cp[j]]); if (a > bv){ bv = a; bi = i; bj = j; } }
    [M[k], M[bi]] = [M[bi], M[k]]; [cp[k], cp[bj]] = [cp[bj], cp[k]]; const pc = cp[k];
    for (let i = k + 1; i < n; i++){ const f = M[i][pc] / M[k][pc]; for (let j = 0; j < n; j++) M[i][j] -= f * M[k][j]; } }
  const vs = [0, 1].map(t => { const x = Array(n).fill(0); x[cp[n - 2 + t]] = 1;
    for (let k = n - 3; k >= 0; k--){ const pc = cp[k]; let s = 0; for (let j = k + 1; j < n; j++) s += M[k][cp[j]] * x[cp[j]]; x[pc] = -s / M[k][pc]; }
    return x; });
  const e1 = vs[0].map(x => x / Math.hypot(...vs[0])); let e2 = vs[1].map((x, i) => x - dot(vs[1], e1) * e1[i]); e2 = e2.map(x => x / Math.hypot(...e2));
  return [e1, e2]; }
const planeOf = (M, ang) => { const n = M.length, M2 = matMul(M, M), c = 2 * Math.cos(ang);
  return nullPlane(M2.map((r, i) => r.map((x, j) => x - c * M[i][j] + (i === j ? 1 : 0)))); };
// the Coxeter element of the simple roots srm (a product of their reflections)
const COX = D.srm.reduce((acc, a) => { const aa = dot(a, a); return matMul(acc, a.map((x, i) => a.map((y, j) => (i === j ? 1 : 0) - 2 * x * y / aa))); }, eye(8));
const PL8 = planeOf(COX, 2 * Math.PI / 30);
const proj8 = v => [dot(v, PL8[0]), dot(v, PL8[1])];
// a rotation x -> a x b of four-space by two unit icosians, and its plane of angle 2π/30
const qmul = (p, q) => [p[0] * q[0] - p[1] * q[1] - p[2] * q[2] - p[3] * q[3], p[0] * q[1] + p[1] * q[0] + p[2] * q[3] - p[3] * q[2],
  p[0] * q[2] - p[1] * q[3] + p[2] * q[0] + p[3] * q[1], p[0] * q[3] + p[1] * q[2] - p[2] * q[1] + p[3] * q[0]];
const UNITS = R.map((r, i) => shellOf(i) === 'big' ? gold(IMG[i]).map(x => x / 4) : null).filter(Boolean);
const UA = UNITS.find(u => Math.abs(u[0] - Math.cos(2 * Math.PI / 5)) < 1e-9), UB = UNITS.find(u => Math.abs(u[0] - 0.5) < 1e-9);
const ROT4 = [0, 1, 2, 3].map(i => [0, 1, 2, 3].map(j => qmul(qmul(UA, [0, 1, 2, 3].map(k => +(k === j))), UB)[i]));
const PL4 = planeOf(ROT4, 2 * Math.PI / 30);
const proj4 = g => [dot(g, PL4[0]), dot(g, PL4[1])];

// ---- the selection panel
function setSel(i){ SEL = i; drawAll(); }
document.addEventListener('click', ev => { const el = ev.target.closest && ev.target.closest('[data-row]'); if (el) setSel(+el.getAttribute('data-row')); });
function rowTip(i){ const r = R[i]; return `row ${r[0]} · word ${bin(r[1])} · ${KIND[kindOf(r)][0]}<br>vector ${vecS(r[3])}` + (isRoot(r) ? `<br>root ${listS(r[4])}, height ${r[5]}` : '') + `<br>${r[6].length} names`; }
function drawSel(){ const r = R[SEL], k = kindOf(r), oct = r[7].map((f, j) => `plane ${f}, mask ${r[8][j].toString(16).toUpperCase().padStart(2, '0')} (${j ? 'not flipped' : 'flipped'})`).join('; ');
  $('selcard').innerHTML = `<h4 style="margin:0 0 6px">Selected: row ${r[0]} of appendix B</h4><div class="tbl"><table><tbody>
<tr><th style="width:180px">word (Bn8), axes 0 … 7</th><td class="n">${bin(r[1])} &nbsp;(weight ${pop(r[1])})</td></tr>
<tr><th>quantum bits</th><td class="n">${bin(r[2], 9)}</td></tr>
<tr><th>vector of E₈</th><td class="n">${vecS(r[3])} &nbsp;— ${KIND[k][0]}</td></tr>
<tr><th>root, simple-root coordinates</th><td class="n">${isRoot(r) ? listS(r[4]) + ' &nbsp;height ' + r[5] + (r[4].every(x => x >= 0) ? ', positive' : ', negative') : 'none (not a root)'}</td></tr>
<tr><th>octonions</th><td>${oct || 'none (no_octonion_iff)'}</td></tr>
<tr><th>fold</th><td>${IMG[SEL] ? 'the ' + shellOf(SEL) + ' shell' : 'not a root'}</td></tr>
<tr><th>names (${r[6].length})</th><td>${r[6].map(k => `<span class="badge v-inc" style="cursor:pointer" data-nm="${k}">${esc(NM[k][1])}</span>`).join(' ')}</td></tr>
</tbody></table></div><p class="note">Click a name to colour the grid by it.</p>`; }
document.addEventListener('click', ev => { const el = ev.target.closest && ev.target.closest('[data-nm]'); if (el){ NAME = +el.getAttribute('data-nm'); $('nm').value = NAME; PC = 'name'; drawWords(); } });

// ---- 1 · the words
function colourOf(i){ const r = R[i];
  if (PC === 'kind') return [KIND[kindOf(r)][1], 1];
  if (PC === 'shell') return [!IMG[i] ? 'var(--line)' : shellOf(i) === 'big' ? C(1) : C(2), 1];
  if (PC === 'height') return isRoot(r) ? [`hsl(${210 - 200 * r[5] / 29},70%,50%)`, 1] : ['var(--line)', 1];
  return has(r, NAME) ? [C(2), 1] : [KIND[kindOf(r)][1], 0.16]; }
function legend(){ if (PC === 'kind') return Object.values(KIND).map(([t, c]) => `<span style="color:${c}"><i></i>${t}</span>`).join('');
  if (PC === 'shell') return `<span style="color:var(--c1)"><i></i>big shell</span><span style="color:var(--c2)"><i></i>small shell</span><span style="color:var(--muted)"><i></i>not a root</span>`;
  if (PC === 'height') return `<span>colour: the height, 1 (blue) to 29 (red)</span>`;
  return `<span style="color:var(--c2)"><i></i>${esc(NM[NAME][1])}: ${R.filter(r => has(r, NAME)).length} rows</span><span>faint: the rest, by kind</span>`; }
function drawWords(){
  const cs = 30, W = 40 + 16 * cs, H = 30 + 16 * cs; let s = '';
  for (let c = 0; c < 16; c++) s += `<text x="${40 + c * cs + cs / 2}" y="20" text-anchor="middle">${bin(c, 4)}</text>`;
  for (let rr = 0; rr < 16; rr++) s += `<text x="34" y="${30 + rr * cs + cs / 2 + 4}" text-anchor="end">${bin(rr, 4)}</text>`;
  for (let b = 0; b < 256; b++){ const i = BYBITS[b], [col, op] = colourOf(i), x = 40 + (b & 15) * cs, y = 30 + (b >> 4) * cs;
    s += `<rect x="${x + 1}" y="${y + 1}" width="${cs - 2}" height="${cs - 2}" rx="3" fill="${col}" fill-opacity="${op}" stroke="${i === SEL ? 'var(--ink)' : 'none'}" stroke-width="2.5" data-row="${i}" data-tip="${esc(rowTip(i))}" style="cursor:pointer"/>`;
    if (has(R[i], HAM)) s += `<circle cx="${x + cs / 2}" cy="${y + cs / 2}" r="3" fill="var(--panel)" pointer-events="none"/>`; }
  $('c1').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}">${s}</svg>`;
  $('lg1').innerHTML = legend();
  $('t1').innerHTML = '<div class="tbl" style="margin:0"><table><thead><tr><th>the paper</th><th>Lean</th><th>rows</th><th>the selected row</th></tr></thead><tbody>'
    + NM.map((n, k) => `<tr data-nm="${k}" style="cursor:pointer${k === NAME ? ';background:var(--soft)' : ''}"><td>${esc(n[1])}</td><td class="n">.${esc(n[0])}</td><td class="n">${R.filter(r => has(r, k)).length}${R.filter(r => has(r, k)).length === n[2] ? '' : ' ≠ ' + n[2]}</td><td>${has(R[SEL], k) ? '●' : ''}</td></tr>`).join('') + '</tbody></table></div>';
  $('st1').innerHTML = stat(R.length, 'rows') + stat(R.filter(isRoot).length, 'roots') + stat(R.filter(r => kindOf(r) === 'd8').length + ' + ' + R.filter(r => kindOf(r) === 'half').length, 'D₈ + half-integer')
    + stat(R.filter(r => has(r, NAME)).length, esc(NM[NAME][1]) + ': rows') + stat(R.filter(r => has(r, NAME) && isRoot(r)).length, 'of them roots')
    + stat([...new Set(R.filter(r => has(r, NAME)).map(r => pop(r[1])))].sort((x, y) => x - y).join(', '), 'their weights');
  document.querySelectorAll('[data-pc]').forEach(b => b.classList.toggle('on', b.dataset.pc === PC));
  if (typeof drawE8 === 'function') drawE8();
}
// ---- 2 · Pascal's triangle
let PV = 'kind', FM = 8;
const binom = (n, k) => { let r = 1; for (let i = 1; i <= k; i++) r = r * (n - k + i) / i; return Math.round(r); };
const fib = n => { let a = 0, b = 1; for (let i = 0; i < n; i++) [a, b] = [b, a + b]; return a; };
function drawPascal(){ const cw = 74, chh = 34, W = 9 * cw + 20, H = 9 * (chh + 8) + 16; let s = '';
  const kindAt = k => kindOf(R.find(r => pop(r[1]) === k)), HWt = k => HW.filter(c => pop(c) === k).length, TWt = k => TCODE.filter(c => pop(c) === k).length, KWt = k => KER.filter(c => pop(c) === k).length;
  const onDiag = (n, k) => PV === 'fib' && n + k === FM;
  for (let n = 0; n <= 8; n++) for (let k = 0; k <= n; k++){ const x = W / 2 + (k - n / 2) * cw - cw / 2 + 2, y = 8 + n * (chh + 8), v = binom(n, k);
    let fill = 'var(--soft)', op = 1, txt = String(v), sub = '', tipT = `row ${n}, column ${k}: C(${n}, ${k}) = ${v}`;
    if (PV === 'kind' && n === 8){ const kd = kindAt(k); fill = KIND[kd][1]; tipT += '<br>the words of weight ' + k + ': ' + KIND[kd][0]; }
    if (PV === 'codes' && n === 8){ const h = HWt(k); fill = h ? C(2) : 'var(--soft)'; sub = h ? h + ' in the code' : ''; tipT += '<br>[8, 4, 4]: ' + h + ' words of weight ' + k; }
    if (PV === 'codes' && n === 7){ const h = TWt(k), q = KWt(k); fill = h ? C(4) : 'var(--soft)'; sub = (h ? h + ' in [7,4,3]' : '') + (q && k ? (h ? '; ' : '') + q + ' kernel' : ''); tipT += '<br>[7, 4, 3]: ' + h + ' words; the kernel (simplex code): ' + q; }
    if (onDiag(n, k)){ fill = C(5); tipT += '<br>on the diagonal m = ' + FM; }
    const dark = fill !== 'var(--soft)';
    s += `<rect x="${x}" y="${y}" width="${cw - 4}" height="${chh}" rx="5" fill="${fill}" fill-opacity="${op}" data-tip="${esc(tipT)}"/><text x="${x + (cw - 4) / 2}" y="${y + (sub ? 15 : 21)}" text-anchor="middle" style="fill:${dark ? 'var(--bg)' : 'var(--ink)'};font-weight:650;font-size:13px" pointer-events="none">${txt}</text>`;
    if (sub) s += `<text x="${x + (cw - 4) / 2}" y="${y + 28}" text-anchor="middle" style="fill:var(--bg);font-size:9.5px" pointer-events="none">${esc(sub)}</text>`; }
  $('c2').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}">${s}</svg>`;
  $('fibctl').style.display = PV === 'fib' ? '' : 'none'; $('fmv').textContent = FM;
  const diag = [...Array(FM + 1).keys()].filter(k => FM - k >= k && FM - k <= 8).map(k => binom(FM - k, k));
  $('h2a').textContent = PV === 'kind' ? 'Pascal\'s triangle: the ninth row by kind' : PV === 'codes' ? 'Pascal\'s triangle: the codes inside rows 7 and 8' : 'Pascal\'s triangle: the diagonal m = ' + FM;
  $('cap2a').innerHTML = PV === 'kind' ? 'Row 8 (the ninth) coloured by the kind of its words, read from <code>rows</code>: 1 + 28 + 70 + 28 + 1 = 128 half-integer, 56 + 56 = 112 of D₈, 8 + 8 = 16 left out.'
    : PV === 'codes' ? 'Row 7: the thesis\'s [7, 4, 3] (the row span of the Fano plane) and its kernel, the simplex code, counted from <code>thesisFano</code>. Row 8: the rows named Hamming. Counted in the browser.'
    : 'The cells C(m − k, k). Their sum is a Fibonacci number: ' + diag.join(' + ') + ' = ' + diag.reduce((a, b) => a + b, 0) + ' = f' + (FM + 1) + '.';
  $('lg2').innerHTML = PV === 'kind' ? Object.values(KIND).map(([tt, c]) => `<span style="color:${c}"><i></i>${tt}</span>`).join('') : PV === 'codes' ? `<span style="color:var(--c4)"><i></i>words of the [7, 4, 3]</span><span style="color:var(--c2)"><i></i>words of the [8, 4, 4]</span>` : `<span style="color:var(--c5)"><i></i>the diagonal</span>`;
  document.querySelectorAll('[data-pv]').forEach(b => b.classList.toggle('on', b.dataset.pv === PV));
  // the ninth row, word by word
  const cs = 13, cols = 9, colW = 104, W3 = cols * colW, H3 = 30 + 7 * (cs + 2) + 26; let g = '';
  for (let k = 0; k <= 8; k++){ const ws = R.map((r, i) => [i, r]).filter(([i, r]) => pop(r[1]) === k).sort((a, b) => a[1][1] - b[1][1]), per = 7;
    g += `<text x="${k * colW + colW / 2}" y="14" text-anchor="middle" style="fill:var(--ink);font-weight:650">${ws.length}</text><text x="${k * colW + colW / 2}" y="${H3 - 4}" text-anchor="middle">weight ${k}</text>`;
    const ncol = Math.ceil(ws.length / per), x0 = k * colW + colW / 2 - ncol * (cs + 1) / 2;
    ws.forEach(([i, r], j) => { const cx = x0 + Math.floor(j / per) * (cs + 1), cy = 22 + (j % per) * (cs + 2);
      g += `<rect x="${cx}" y="${cy}" width="${cs - 1}" height="${cs}" rx="2" fill="${KIND[kindOf(r)][1]}" stroke="${i === SEL ? 'var(--ink)' : 'none'}" stroke-width="2" data-row="${i}" data-tip="${esc(rowTip(i))}" style="cursor:pointer"/>`; }); }
  $('c3').innerHTML = `<svg class="pic" viewBox="0 0 ${W3} ${H3}">${g}</svg>`;
  // the up-chain from 1: the Fibonacci numbers
  let x = [1, 0, 0, 0, 0, 0, 0, 0], rows = '';
  for (let n = 0; n <= 10; n++){ rows += `<tr><td class="n">${n}</td><td class="n">${x[0]} + ${x[4]}φ</td><td class="n">${fmt(x[0] + x[4] * PHI, 7)}</td><td class="n">${fmt(Math.pow(PHI, n), 7)}</td><td class="n">f${n} = ${fib(n)}</td><td class="n">${icoA(x)}</td></tr>`; x = up(x); }
  $('upchain').innerHTML = `<h4 style="margin:0 0 6px">Stepping up from 1 with <code>Ico.up</code></h4><p>The real part of <span class="mono">upⁿ(1)</span>, computed with the definition of <code>up</code> shown below, is <span class="mono">fₙ₋₁ + fₙ φ = φⁿ</span>: the Fibonacci numbers of Fig. 8. The last column is the E₈ form <code>A</code>, which along the levels satisfies <code>three_term</code>: <span class="mono">A(up x) + A(down x) = 3 A(x)</span>.</p>
<div class="tbl"><table><thead><tr><th>n</th><th>upⁿ(1)</th><th>its value</th><th>φⁿ</th><th>Fibonacci</th><th>A</th></tr></thead><tbody>${rows}</tbody></table></div>`;
  const byw = [...Array(9).keys()].map(k => R.filter(r => pop(r[1]) === k));
  const kindIsWeight = byw.every(L => new Set(L.map(kindOf)).size <= 1);
  $('st2').innerHTML = stat(byw.map(L => L.length).join(', '), 'words by weight (pascal_row_nine)') + stat(kindIsWeight ? 'yes' : 'no', 'the kind of a word is its weight (kind_of_weight; recounted here)')
    + stat(byw.filter((L, k) => k % 2 === 0).reduce((a, L) => a + L.length, 0), 'even weight: half-integer roots') + stat(byw[3].length + byw[5].length, 'weight 3 or 5: D₈') + stat(byw[1].length + byw[7].length, 'weight 1 or 7: left out')
    + stat('1 + ' + HW.filter(c => pop(c) === 4).length + 'z⁴ + z⁸', 'weights of the [8, 4, 4] (browser)');
}
document.querySelectorAll('[data-pv]').forEach(b => b.addEventListener('click', () => { PV = b.dataset.pv; drawPascal(); }));
$('fm').addEventListener('input', () => { FM = +$('fm').value; drawPascal(); });
// ---- 7 · E₈ in the paper's projection
let BS = 'paper', EDG = false, TN = 0;
const TWO = 2 * Math.PI, mv = (M, v) => M.map(r => dot(r, v));
const EQ2 = [[0, 0, 0, 0, -PHI * 2 * Math.sin(TWO / 60), 0, 1, 0], [0, 0, 0, 0, 0, PHI * 2 * Math.sin(TWO / 30), 0, 2 * Math.sin(TWO / 15)], [0, 0, 0, 0, 1, 0, PHI * 2 * Math.sin(TWO / 60), 0]];
const XYZ = EQ2.map(v => mv(D.foldInv, v));
const ROOTS = R.map((r, i) => [i, r]).filter(([i, r]) => isRoot(r));
const E8EDGES = []; for (let a = 0; a < ROOTS.length; a++) for (let b = a + 1; b < ROOTS.length; b++) if (dot(ROOTS[a][1][3], ROOTS[b][1][3]) === 4) E8EDGES.push([a, b]);
const TWIN_EQ = D.foldInv.slice(4).every((r, i) => r.every((x, j) => Math.abs(x - D.twin[i][j] / 4) < 1e-12));
function basis(){ if (BS === 'cox') return [PL8[0], PL8[1], null]; if (BS === 'printed') return D.eq3; return XYZ; }
function drawE8(){ const [X, Y, Z] = basis(), th = TN * Math.PI / 180, c = Math.cos(th), s0 = Math.sin(th);
  const pr = v => { const h = v.map(x => x / 2); return [Z ? c * dot(h, X) + s0 * dot(h, Z) : dot(h, X), dot(h, Y)]; };
  const pts = ROOTS.map(([i, r]) => [i, pr(r[3])]), M = Math.max(...pts.map(p => Math.hypot(...p[1]))) * 1.05, F2 = frame(540, 540, -M, M, -M, M, 10); let t = '';
  const radii = [...new Set(pts.map(p => Math.hypot(...p[1]).toFixed(4)))];
  if (radii.length <= 12) radii.forEach(rad => { t += `<circle cx="${F2.X(0)}" cy="${F2.Y(0)}" r="${(F2.X(+rad) - F2.X(0)).toFixed(1)}" fill="none" stroke="var(--grid)"/>`; });
  if (EDG) { let d = ''; E8EDGES.forEach(([a, b]) => { const p = pts[a][1], q = pts[b][1]; d += `M${F2.X(p[0]).toFixed(1)},${F2.Y(p[1]).toFixed(1)}L${F2.X(q[0]).toFixed(1)},${F2.Y(q[1]).toFixed(1)}`; }); t += `<path d="${d}" stroke="var(--muted)" stroke-opacity="0.12" stroke-width="0.6" fill="none"/>`; }
  pts.slice().sort((a, b) => colourOf(a[0])[1] - colourOf(b[0])[1]).forEach(([i, p]) => { const [col, op] = colourOf(i);
    t += `<circle cx="${F2.X(p[0]).toFixed(1)}" cy="${F2.Y(p[1]).toFixed(1)}" r="${i === SEL ? 7 : 4.2}" fill="${col}" fill-opacity="${op === 1 ? 0.95 : 0.25}" stroke="${i === SEL ? 'var(--ink)' : 'none'}" stroke-width="2" data-row="${i}" data-tip="${esc(rowTip(i))}" style="cursor:pointer"/>`; });
  $('c7').innerHTML = `<svg class="pic" viewBox="0 0 540 540">${t}</svg>`;
  $('lg7').innerHTML = legend() + `<span>colours as chosen in section 1</span>`;
  $('h7').textContent = BS === 'cox' ? 'The 240 roots on the plane of the Coxeter element' : BS === 'printed' ? 'The 240 roots on eq. (3) as printed' : 'The 240 roots on the paper\'s basis, foldInv · eq. (2)';
  $('cap7').innerHTML = BS === 'cox' ? 'The plane where the product of the reflections in the simple roots <code>srm</code> turns by 2π/30, found in the browser. The turn does not apply.'
    : 'Each root v projected to (v · X, v · Y)' + (TN ? ', the view turned by ' + TN + '° toward Z' : '') + '. ' + (BS === 'printed' ? 'With the printed fifth entry of Y.' : 'X, Y, Z computed from <code>foldInv</code> and eq. (2).');
  const perRing = radii.map(rad => pts.filter(p => Math.abs(Math.hypot(...p[1]) - rad) < 1e-3).length);
  $('st7').innerHTML = stat(radii.length <= 12 ? radii.length + ' × ' + (new Set(perRing).size === 1 ? perRing[0] : perRing.join('/')) : radii.length + ' radii', 'rings (browser)')
    + stat(fmt(Math.hypot(...X), 6) + ', ' + fmt(Math.hypot(...Y), 6), '|X|, |Y|') + stat(fmt(dot(X, Y), 4), 'X · Y') + stat(E8EDGES.length, 'edges: pairs at inner product 1')
    + stat(ROOTS.filter(([i]) => has(R[i], NAME)).length, esc(NM[NAME][1]) + ': roots drawn full');
  if (radii.length <= 12){ const sh = radii.map(rad => new Set(pts.filter(p => Math.abs(Math.hypot(...p[1]) - rad) < 1e-3).map(p => shellOf(p[0]))));
    const one = sh.every(S2 => S2.size === 1), mean = rad => { const L = pts.filter(p => Math.abs(Math.hypot(...p[1]) - rad) < 1e-3).map(p => Math.hypot(...p[1])); return L.reduce((a, b) => a + b, 0) / L.length; },
      rb = radii.filter((rad, k) => sh[k].has('big')).map(mean).sort((a, b) => a - b), rs = radii.filter((rad, k) => sh[k].has('small')).map(mean).sort((a, b) => a - b);
    const ratio = one && rb.length === rs.length ? rs.map((x, k) => x / rb[k]) : [];
    $('st7').innerHTML += stat(one ? 'yes' : 'no', 'each ring one shell of the fold (browser)') + (ratio.length ? stat(ratio.map(x => fmt(x, 6)).join(', '), 'small-shell rings ÷ big-shell rings') : ''); }
  $('tnv').textContent = TN + '°';
  document.querySelectorAll('[data-bs]').forEach(b => b.classList.toggle('on', b.dataset.bs === BS)); $('edges').classList.toggle('on', EDG);
  const cell = (a, b) => { const bad = Math.abs(a - b) > 5e-6; return `<td class="n"${bad ? ' style="color:var(--open);font-weight:700"' : ''}>${minus(fmt(a, 6))}${bad ? ' (printed ' + minus(fmt(b, 6)) + ')' : ''}</td>`; };
  $('eq3').innerHTML = `<h4 style="margin:0 0 6px">Eq. (3) recomputed: <code>foldInv</code> · eq. (2)</h4><p>Eq. (2): x = (0, 0, 0, 0, −2Φ sin(2π/60), 0, 1, 0), y = (0, 0, 0, 0, 0, 2Φ sin(2π/30), 0, 2 sin(2π/15)), z = (0, 0, 0, 0, 1, 0, 2Φ sin(2π/60), 0).</p>
<div class="tbl"><table><tbody>${['X', 'Y', 'Z'].map((nm, k) => `<tr><th>${nm}</th>${XYZ[k].map((a, j) => cell(a, D.eq3[k][j])).join('')}</tr>`).join('')}</tbody></table></div>
<p>${XYZ.flat().filter((a, j) => Math.abs(a - D.eq3.flat()[j]) <= 5e-6).length} of 24 entries agree with the printed eq. (3) to its digits. In red: the one that does not.</p>
<p>Rows 5–8 of <code>foldInv</code> equal the rows of <code>twin</code> divided by 4: <b>${TWIN_EQ ? 'yes' : 'no'}</b>. So v · X = x′ · (twin v)/4, with x′ the last four entries of x: the projection reads the Galois partner of the fold.</p>
<p class="note">foldInv and twin are the definitions of <code>H4Fold.lean</code>, read from the source; the arithmetic here is the browser's (float64). The Lean statements are <code>eq3_X</code>, <code>eq3_Y</code>, <code>eq3_Z</code>, <code>eq3_Y_fifth</code>, <code>eq3_orth</code>, <code>eq3_printed_not_orth</code>, <code>foldInv_bottom</code> (cards below).</p>`;
}
document.querySelectorAll('[data-bs]').forEach(b => b.addEventListener('click', () => { BS = b.dataset.bs; drawE8(); }));
$('edges').addEventListener('click', () => { EDG = !EDG; drawE8(); });
$('tn').addEventListener('input', () => { TN = +$('tn').value; drawE8(); });
$('nm').innerHTML = NM.map((n, k) => `<option value="${k}">${esc(n[1])} (${n[2]})</option>`).join('');
$('nm').value = NAME;
$('nm').addEventListener('change', () => { NAME = +$('nm').value; PC = 'name'; drawWords(); });
document.querySelectorAll('[data-pc]').forEach(b => b.addEventListener('click', () => { PC = b.dataset.pc; drawWords(); }));

// ---- 2 · the code
const pointWord = t => t.reduce((s, p) => s + (1 << p), 0);
const puncture0 = w => { let x = 0; for (let p = 0; p < 7; p++) if ((w >> (6 - p)) & 1) x |= 1 << p; return x; };
const rowSpan = L => L.map(pointWord).reduce((S, r) => [...new Set([...S, ...S.map(s => s ^ r)])], [0]);
const TCODE = rowSpan(D.thesisFano), TSET = new Set(TCODE);
const KER = [...Array(128).keys()].filter(x => D.thesisFano.every(t => pop(x & pointWord(t)) % 2 === 0));
const KB = []; KER.forEach(k => { const span = rowSpan(KB.map(b => [...Array(7).keys()].filter(p => (b >> p) & 1))); if (k && !span.includes(k)) KB.push(k); });
const COL = [...Array(7).keys()].map(q => KB.map(b => (b >> q) & 1).reduce((s, x, j) => s | (x << j), 0));
const syn = w => { const x = puncture0(w); return KB.map(b => pop(x & b) % 2).reduce((s, x2, j) => s | (x2 << j), 0); };
const codeWords = which => R.map((r, i) => [i, r]).filter(([i, r]) => has(r, which === 'Hamming' ? HAM : IDE));
const HW = codeWords('Hamming').map(([i, r]) => r[1]), HSET = new Set(HW);
function fanoLayout(L){ const STD = [[0, 3, 1], [1, 4, 2], [2, 5, 0], [0, 6, 4], [1, 6, 5], [2, 6, 3], [3, 4, 5]];
  const key = t => t.slice().sort((a, b) => a - b).join(','), LS = new Set(L.map(key)), p = [], used = Array(7).fill(false);
  const ok = () => STD.every(t => t.some(s => p[s] === undefined) || LS.has(key(t.map(s => p[s]))));
  const go = s => { if (s === 7) return true; for (let q = 0; q < 7; q++) if (!used[q]){ used[q] = true; p[s] = q; if (ok() && go(s + 1)) return true; used[q] = false; p[s] = undefined; } return false; };
  go(0); return {p, STD}; }
const STDPOS = [[0, 1], [-0.866, -0.5], [0.866, -0.5], [-0.433, 0.25], [0, -0.5], [0.433, 0.25], [0, 0]];
function drawFano(el, L, lab, on, cap){ const {p, STD} = fanoLayout(L), F2 = frame(360, 330, -1.15, 1.15, -0.75, 1.2, 10); let s = '';
  STD.forEach((t, k) => { const col = C(k % 6 + 1); const line = L.findIndex(u => u.slice().sort().join() === t.map(x => p[x]).sort().join());
    const tipL = 'line {' + t.map(x => lab(p[x])).sort().join(', ') + '}';
    if (k === 6) s += `<circle cx="${F2.X(0)}" cy="${F2.Y(0)}" r="${(F2.X(0.5) - F2.X(0)).toFixed(1)}" fill="none" stroke="${col}" stroke-width="2.2" data-tip="${esc(tipL)}"/>`;
    else { const a = STDPOS[t[0]], b = STDPOS[t[2]]; s += `<line x1="${F2.X(a[0])}" y1="${F2.Y(a[1])}" x2="${F2.X(b[0])}" y2="${F2.Y(b[1])}" stroke="${col}" stroke-width="2.2" data-tip="${esc(tipL)}"/>`; } });
  STDPOS.forEach((xy, sidx) => { const q = p[sidx], f = on && on.has(q);
    s += `<circle cx="${F2.X(xy[0])}" cy="${F2.Y(xy[1])}" r="13" fill="${f ? 'var(--ink)' : 'var(--panel)'}" stroke="var(--ink)" stroke-width="1.5"/><text x="${F2.X(xy[0])}" y="${F2.Y(xy[1]) + 4}" text-anchor="middle" style="fill:${f ? 'var(--bg)' : 'var(--ink)'};font-size:12px;font-weight:600">${esc(lab(q))}</text>`; });
  el.innerHTML = `<svg class="pic" viewBox="0 0 360 330">${s}</svg>`; }
function fanoRead(x){ const w = pop(x), lines = D.thesisFano.map(pointWord);
  if (w === 0) return 'no point'; if (w === 7) return 'every point';
  if (w === 3 && lines.includes(x)) return 'a line'; if (w === 4 && lines.includes(127 ^ x)) return 'the complement of a line';
  return w + ' points, not a line nor the complement of one'; }
function drawCode(){ const list = codeWords(CW), other = new Set(codeWords(CW === 'Hamming' ? 'Idempot' : 'Hamming').map(([i, r]) => r[1]));
  $('h4a').textContent = 'The sixteen words of the rows named ' + CW;
  $('t4').innerHTML = '<div class="tbl"><table><thead><tr><th>row</th><th>axes 0 … 7</th><th>weight</th><th>on the Fano plane</th><th>height</th><th>also ' + (CW === 'Hamming' ? 'Idempot' : 'Hamming') + '</th></tr></thead><tbody>'
    + list.map(([i, r]) => `<tr data-row="${i}" style="cursor:pointer${i === SEL ? ';background:var(--soft)' : ''}"><td class="n">${r[0]}</td><td class="n"><span style="background:var(--soft);padding:0 2px">${bin(r[1])[0]}</span>${bin(r[1]).slice(1)}</td><td class="n">${pop(r[1])}</td><td>${fanoRead(puncture0(r[1]))}</td><td class="n">${r[5]}</td><td>${other.has(r[1]) ? 'yes' : ''}</td></tr>`).join('') + '</tbody></table></div>';
  const x = puncture0(R[SEL][1]), on = new Set([...Array(7).keys()].filter(p => (x >> p) & 1));
  drawFano($('c4'), D.thesisFano, q => String(q), on);
  $('st4').innerHTML = stat(bin(R[SEL][1]), 'the selected word') + stat(fanoRead(x), 'its last seven digits') + stat(TSET.has(x) ? 'yes' : 'no', 'in the thesis\'s [7, 4, 3]')
    + stat(HSET.has(R[SEL][1]) ? 'yes' : 'no', 'in the [8, 4, 4]');
  document.querySelectorAll('[data-cw]').forEach(b => b.classList.toggle('on', b.dataset.cw === CW));
}
document.querySelectorAll('[data-cw]').forEach(b => b.addEventListener('click', () => { CW = b.dataset.cw; drawCode(); }));
function drawDecoder(){
  $('dec').innerHTML = [...Array(8).keys()].map(a => { const on = (DEC >> (7 - a)) & 1; return `<button class="btn${on ? ' on' : ''}" data-ax="${a}" title="axis ${a}">axis ${a}: ${on}</button>`; }).join('');
  const ds = HW.map(c => pop(DEC ^ c)), m = Math.min(...ds), near = HW.filter((c, j) => ds[j] === m), s = syn(DEC), par = pop(DEC) % 2;
  bars($('c5'), {w: 560, h: 230, b: 54, y: {max: 8, label: 'digits changed', ticks: [0, 2, 4, 6, 8]}, cats: codeWords('Hamming').map(([i, r], j) => ({label: String(r[0]) + '\n' + bin(r[1]).slice(0, 4) + '…', bars: [{v: ds[j], color: ds[j] === m ? C(2) : C(1), tip: 'row ' + r[0] + ', word ' + bin(r[1]) + ': ' + ds[j] + ' digits differ'}]}))});
  let verdict;
  if (m === 0) verdict = 'a word of the code';
  else if (m === 1) { const a = 7 - Math.log2(DEC ^ near[0]); verdict = `one digit from exactly one word of the code: corrected to <span class="mono">${bin(near[0])}</span>, the digit of the axis ${a}`; }
  else verdict = `${m} digits from ${near.length} words of the code: seen, not corrected`;
  const pos = par ? (s === 0 ? 'the axis 0 (the parity digit)' : 'the axis ' + (COL.indexOf(s) + 1) + ' (the point ' + COL.indexOf(s) + ')') : null;
  const ri = BYBITS[DEC], rr = R[ri];
  $('decout').innerHTML = `<h4 style="margin:0 0 6px">The word <span class="mono">${bin(DEC)}</span></h4>
<p>${verdict}.</p>
<p>Syndrome against the three checks (a basis of the thesis's kernel, <code>thesisKernel</code>, on the last seven digits): <span class="mono">${bin(s, 3)}</span>; parity of all eight: <span class="mono">${par}</span>.
${par ? 'Odd parity: one digit changed, at ' + pos + '.' : s ? 'Even parity and a nonzero syndrome: two digits changed (or more).' : 'Even parity and zero syndrome: a word of the code (or four digits changed).'}</p>
<p>As a row of appendix B it is row <a href="#" data-row="${ri}">${rr[0]}</a>: ${KIND[kindOf(rr)][0]}${isHalf(rr) ? ', whose sign word it is' : ''}${HSET.has(DEC) ? ', named Hamming' : ''}.</p>
<p class="note">Decoding by nearest word and the syndrome are the browser's; the Lean states the code (<code>hamming_code</code>) and the kernel (<code>thesisKernel</code>).</p>`;
  // cosets
  const halfs = R.map((r, i) => [i, r]).filter(([i, r]) => isHalf(r)), cos = [...Array(8).keys()].map(t => halfs.filter(([i, r]) => syn(r[1]) === t));
  bars($('c6'), {w: 900, h: 230, b: 54, y: {max: 20, label: 'half-integer roots'}, cats: cos.map((cs, t) => ({label: (t ? 'point ' + COL.indexOf(t) : 'the code') + '\nsyndrome ' + bin(t, 3), bars: [{v: cs.length, color: t === syn(R[SEL][1]) && isHalf(R[SEL]) ? C(2) : C(1), tip: (t ? 'the coset of the point ' + COL.indexOf(t) + ': ' : 'the code: ') + cs.map(([i, r]) => r[0]).join(', ')}]}))});
}
document.addEventListener('click', ev => { const el = ev.target.closest && ev.target.closest('[data-ax]'); if (el){ DEC ^= 1 << (7 - +el.dataset.ax); drawDecoder(); } });
$('dsel').addEventListener('click', () => { DEC = R[SEL][1]; drawDecoder(); });
let SEED = 7; const rnd = n => { SEED = (SEED * 1103515245 + 12345) % 2147483648; return SEED % n; };
$('dflip').addEventListener('click', () => { DEC ^= 1 << rnd(8); drawDecoder(); });
$('dflip2').addEventListener('click', () => { const a = rnd(8); let b = rnd(7); if (b >= a) b++; DEC ^= (1 << a) | (1 << b); drawDecoder(); });
function perms(n){ const out = [], p = [], u = Array(n).fill(false); (function go(k){ if (k === n){ out.push(p.slice()); return; } for (let q = 0; q < n; q++) if (!u[q]){ u[q] = true; p[k] = q; go(k + 1); u[q] = false; } })(0); return out; }
function drawStatic(){
  const PH = HW.map(puncture0), relabel7 = (s, x) => { let y = 0; for (let p = 0; p < 7; p++) if ((x >> p) & 1) y |= 1 << s[p]; return y; };
  const all = perms(7), good = all.filter(s => { const im = new Set(PH.map(x => relabel7(s, x))); return im.size === 16 && [...im].every(y => TSET.has(y)); });
  const wts = [0, 3, 4, 7].map(k => TCODE.filter(x => pop(x) === k).length);
  $('perm168').innerHTML = `<h4 style="margin:0 0 6px">The thesis's numbers, recounted in the browser</h4><div class="stats">${stat(good.length + ' of ' + all.length, 'orderings of the 7 points carrying the code to the thesis\'s')}
${stat(good.some(s => s.every((q, p) => q === p)) ? 'yes' : 'no', 'the identity among them')}${stat('1 + ' + wts[1] + 'z³ + ' + wts[2] + 'z⁴ + z⁷', 'weights of the row span')}${stat('1 + ' + (KER.length - 1) + 'z⁴', 'weights of the kernel')}</div>
<p class="note">The Lean statements are <code>codeLabellings_length</code>, <code>thesisCode_weights</code> and <code>thesisKernel</code> (cards below); these counts are the browser's, from the same definitions.</p>`;
  const swap = [0, 1, 2, 4, 3, 5, 6, 7], sword = s => s.reduce((t, i) => t + (1 << (7 - i)), 0), relabel = w => [...Array(8).keys()].reduce((t, i) => t + (((w >> (7 - i)) & 1) << (7 - swap[i])), 0);
  const sups = [[], ...D.supports, [0, 1, 2, 3, 4, 5, 6, 7]];
  $('t7').innerHTML = '<div class="tbl"><table><thead><tr><th>support (axes)</th><th>word</th><th>axes 3, 4 exchanged</th><th>row named Hamming</th></tr></thead><tbody>'
    + sups.map(s => { const w = sword(s), u = relabel(w), i = BYBITS[u]; return `<tr data-row="${i}" style="cursor:pointer"><td class="n">{${s.join(', ')}}</td><td class="n">${bin(w)}</td><td class="n">${bin(u)}</td><td class="n">${HSET.has(u) ? R[i][0] : '—'}</td></tr>`; }).join('') + '</tbody></table></div>';
}

// ---- 3 · the Fano planes and the octonions
const SLOTS = []; R.forEach((r, i) => r[7].forEach((f, j) => SLOTS.push({i, f, m: r[8][j], flip: j})));
function drawFanoPlanes(){ const L = D.fano[FK - 1]; $('fkv').textContent = FK; $('fk').value = FK;
  const special = {1: 'the thesis\'s (thesisFano_eq)', 7: 'ProjectedAreas.supports through the axis 0 (fanoTable_seven)', 11: 'the octonion of eq. (15) and Fig. 13, PlaquetteCell\'s (fanoTable_eleven, paperFano_eq)'};
  $('h8').textContent = 'Plane ' + FK + ' of eq. (16)' + (special[FK] ? ': ' + special[FK].split(' (')[0] : '');
  const on = new Set(); const mine = SLOTS.filter(s => s.i === SEL && s.f === FK);
  drawFano($('c8'), L, q => String(q + 1), on);
  $('n8').innerHTML = 'Lines: ' + L.map(t => '{' + t.map(q => q + 1).join(', ') + '}').join(' ') + (special[FK] ? '<br>' + esc(special[FK]) + '.' : '') + (mine.length ? '<br>The selected root has an octonion on this plane.' : '');
  const here = SLOTS.filter(s => s.f === FK).sort((a, b) => a.m - b.m);
  $('t8').innerHTML = '<div class="tbl"><table><thead><tr><th>row</th><th>word</th><th>flip</th><th>mask</th><th>kind</th></tr></thead><tbody>' + here.map(s => `<tr data-row="${s.i}" style="cursor:pointer${s.i === SEL ? ';background:var(--soft)' : ''}"><td class="n">${R[s.i][0]}</td><td class="n">${bin(R[s.i][1])}</td><td>${s.flip ? 'not flipped' : 'flipped'}</td><td class="n">${s.m.toString(16).toUpperCase().padStart(2, '0')}</td><td>${KIND[kindOf(R[s.i])][0]}</td></tr>`).join('') + '</tbody></table></div>';
  const cw = 32, ch = 15, W = 60 + 16 * cw, H = 24 + 30 * ch; let g = '';
  for (let k = 1; k <= 30; k++){ const row = SLOTS.filter(s => s.f === k).sort((a, b) => a.m - b.m);
    g += `<text x="52" y="${24 + (k - 1) * ch + 11}" text-anchor="end" style="${k === FK ? 'fill:var(--ink);font-weight:650' : ''}">${k}</text>`;
    row.forEach((s, j) => { const sel = s.i === SEL; g += `<rect x="${60 + j * cw + 1}" y="${24 + (k - 1) * ch + 1}" width="${cw - 2}" height="${ch - 2}" rx="2" fill="${s.flip ? C(6) : C(4)}" fill-opacity="${k === FK || sel ? 1 : 0.55}" stroke="${sel ? 'var(--ink)' : 'none'}" stroke-width="2" data-row="${s.i}" data-tip="${esc('plane ' + k + ', mask ' + s.m.toString(16).toUpperCase().padStart(2, '0') + ', ' + (s.flip ? 'not flipped' : 'flipped') + '<br>' + rowTip(s.i))}" style="cursor:pointer"/>`; }); }
  g += `<text x="${60 + 8 * cw}" y="14" text-anchor="middle">the sixteen sign masks of each plane, in increasing order</text>`;
  $('c9').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}">${g}</svg>`;
  document.querySelectorAll('[data-fk]').forEach(b => b.classList.toggle('on', +b.dataset.fk === FK));
}
$('fk').addEventListener('input', () => { FK = +$('fk').value; drawFanoPlanes(); });
document.querySelectorAll('[data-fk]').forEach(b => b.addEventListener('click', () => { FK = +b.dataset.fk; drawFanoPlanes(); }));

// ---- 4 · the paths
const PR = D.pos, PRK = new Map(PR.map((r, i) => [vkey(r), i])), HT = PR.map(r => r.reduce((s, x) => s + x, 0));
const LETC = ['var(--c1)', 'var(--c2)', 'var(--c3)', 'var(--c4)', 'var(--c5)', 'var(--c6)', 'var(--ink)', 'var(--muted)'];
const EDGES = []; PR.forEach((r, i) => { for (let a = 0; a < 8; a++){ const s2 = r.slice(); s2[a]++; const j = PRK.get(vkey(s2)); if (j !== undefined) EDGES.push([i, j, a]); } });
const BYH = {}; PR.forEach((r, i) => { (BYH[HT[i]] = BYH[HT[i]] || []).push(i); });
const POSXY = PR.map((r, i) => { const L = BYH[HT[i]], k = L.indexOf(i); return [HT[i], (k + 1) / (L.length + 1)]; });
const ROWOFPOS = PR.map(r => R.findIndex(x => isRoot(x) && vkey(x[4]) === vkey(r)));
function selPos(){ const r = R[SEL]; if (!isRoot(r)) return [null, false]; const k = PRK.get(vkey(r[4])); if (k !== undefined) return [k, false]; return [PRK.get(vkey(r[4].map(x => -x))), true]; }
function drawPaths(){ const [k, neg] = selPos(), W = 1120, H = 430, F2 = frame(W, H, 0.3, 29.7, 0, 1, 12); let s = '';
  for (let h = 1; h <= 29; h++) s += `<text x="${F2.X(h)}" y="${H - 1}" text-anchor="middle">${h}</text>`;
  EDGES.forEach(([i, j, a]) => { s += `<line x1="${F2.X(POSXY[i][0]).toFixed(1)}" y1="${F2.Y(POSXY[i][1]).toFixed(1)}" x2="${F2.X(POSXY[j][0]).toFixed(1)}" y2="${F2.Y(POSXY[j][1]).toFixed(1)}" stroke="${LETC[a]}" stroke-opacity="0.28" stroke-width="1"/>`; });
  let pathNodes = [];
  if (k !== null && k !== undefined){ const w = D.paths[k], acc = Array(8).fill(0); pathNodes = w.map(a => { acc[a]++; return PRK.get(vkey(acc)); });
    for (let t = 1; t < pathNodes.length; t++){ const i = pathNodes[t - 1], j = pathNodes[t]; s += `<line x1="${F2.X(POSXY[i][0]).toFixed(1)}" y1="${F2.Y(POSXY[i][1]).toFixed(1)}" x2="${F2.X(POSXY[j][0]).toFixed(1)}" y2="${F2.Y(POSXY[j][1]).toFixed(1)}" stroke="${LETC[w[t]]}" stroke-width="4" stroke-linecap="round"/>`; } }
  PR.forEach((r, i) => { const on = pathNodes.includes(i), me = i === k;
    s += `<circle cx="${F2.X(POSXY[i][0]).toFixed(1)}" cy="${F2.Y(POSXY[i][1]).toFixed(1)}" r="${me ? 7 : on ? 4.5 : 3.2}" fill="${me ? 'var(--ink)' : on ? 'var(--panel)' : 'var(--muted)'}" stroke="var(--ink)" stroke-width="${on || me ? 1.5 : 0}" data-row="${ROWOFPOS[i]}" data-tip="${esc('root ' + listS(r) + ', height ' + HT[i] + '<br>row ' + R[ROWOFPOS[i]][0] + ' of appendix B')}" style="cursor:pointer"/>`; });
  $('c10').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}">${s}</svg>`;
  $('lg10').innerHTML = LETC.map((c, a) => `<span style="color:${c}"><i class="ln"></i>letter ${a}</span>`).join('') + `<span>${EDGES.length} edges (browser)</span>`;
  if (k === null || k === undefined){ $('pathout').innerHTML = '<h4 style="margin:0 0 6px">The path of the selected word</h4><p>The selected row is not a root (one of the 16 vectors ±eᵢ): it has no path.</p>'; }
  else { const w = D.paths[k], acc = Array(8).fill(0), pre = w.map(a => { acc[a]++; return acc.slice(); }), okAll = pre.every(v => PRK.has(vkey(v)));
    $('pathout').innerHTML = `<h4 style="margin:0 0 6px">The path of ${neg ? 'the negative of ' : ''}the selected root</h4>
<p>Root ${listS(PR[k])}, height ${HT[k]}. The word of <code>paths</code>, ${w.length} letters (letter <span class="mono">i</span> is the simple root <span class="mono">i</span>, counted from zero):</p>
<p class="mono" style="font-size:15px;line-height:1.9">${w.map(a => `<span style="color:${LETC[a]};font-weight:700">${a}</span>`).join(' ')}</p>
<p>Compressed to how often each letter is used: ${listS([...Array(8).keys()].map(a => w.filter(x => x === a).length))}${vkey([...Array(8).keys()].map(a => w.filter(x => x === a).length)) === vkey(PR[k]) ? ', the root (path_word)' : ''}. Every prefix a root: ${okAll ? 'yes' : 'no'} (path_steps).</p>
<p>The vector of the row is the sum of its letters, the simple roots of eq. (7) with these multiplicities${neg ? ', negated' : ''} (root_eq_combo).</p>`; }
  // the Young diagram of the heights
  const cnt = [...Array(29).keys()].map(h => (BYH[h + 1] || []).length), cs = 22, W2 = 40 + 29 * cs, H2 = 30 + 8 * cs + 24; let y = '';
  for (let h = 0; h < 29; h++){ for (let j = 0; j < cnt[h]; j++) y += `<rect x="${40 + h * cs + 1}" y="${10 + j * cs + 1}" width="${cs - 2}" height="${cs - 2}" rx="2" fill="${k !== null && k !== undefined && HT[k] === h + 1 ? C(2) : C(1)}" fill-opacity="${0.35 + 0.65 * (j % 2 === 0)}" data-tip="height ${h + 1}: ${cnt[h]} roots"/>`;
    y += `<text x="${40 + h * cs + cs / 2}" y="${10 + 8 * cs + 16}" text-anchor="middle">${h + 1}</text>`; }
  const ex = [...Array(8).keys()].map(j => cnt.filter(c => c > j).length);
  ex.forEach((e, j) => { y += `<text x="34" y="${10 + j * cs + cs / 2 + 4}" text-anchor="end" style="fill:var(--ink)">${e}</text>`; });
  $('c11').innerHTML = `<svg class="pic" viewBox="0 0 ${W2} ${H2}">${y}</svg><p class="note">Row lengths, read in the browser: ${ex.join(', ')}; <code>exponents</code> states ${D.exponents.join(', ')}. Counts by height: ${vkey(cnt) === vkey(D.heightCounts) ? 'as' : 'not as'} <code>height_counts</code> states.</p>`;
}
function drawDynkin(){ const n = 8, nb = [...Array(n).keys()].map(i => [...Array(n).keys()].filter(j => j !== i && D.cartan[i][j] === -1));
  const br = nb.findIndex(x => x.length === 3), arm = s => { const out = [s]; let prev = br, cur = s; for (;;){ const nx = nb[cur].filter(j => j !== prev); if (!nx.length) break; prev = cur; cur = nx[0]; out.push(cur); } return out; };
  const arms = nb[br].map(arm).sort((a, b) => b.length - a.length), pos = {}; pos[br] = [0, 0];
  arms[0].forEach((q, t) => { pos[q] = [-(t + 1), 0]; }); arms[1].forEach((q, t) => { pos[q] = [t + 1, 0]; }); arms[2].forEach((q, t) => { pos[q] = [0, -(t + 1)]; });
  const F2 = frame(520, 170, -arms[0].length - 0.6, arms[1].length + 0.6, -1.7, 0.7, 10); let s = '';
  for (let i = 0; i < n; i++) nb[i].forEach(j => { if (j > i) s += `<line x1="${F2.X(pos[i][0])}" y1="${F2.Y(pos[i][1])}" x2="${F2.X(pos[j][0])}" y2="${F2.Y(pos[j][1])}" stroke="var(--ink)" stroke-width="1.6"/>`; });
  for (let i = 0; i < n; i++) s += `<circle cx="${F2.X(pos[i][0])}" cy="${F2.Y(pos[i][1])}" r="13" fill="${LETC[i]}" stroke="var(--panel)" stroke-width="2"/><text x="${F2.X(pos[i][0])}" y="${F2.Y(pos[i][1]) + 4}" text-anchor="middle" style="fill:var(--bg);font-weight:700;font-size:12px">${i}</text>`;
  $('c12').innerHTML = `<svg class="pic" viewBox="0 0 520 170">${s}</svg>`;
  const hr = codeWords('Hamming');
  $('hamh').innerHTML = `<h4 style="margin:0 0 6px">The sixteen words of the code as roots</h4><p>Heights of the rows named Hamming, in the order of <code>rows</code> (<code>hamming_heights</code>): <span class="mono">${hr.map(([i, r]) => r[5]).join(', ')}</span>.</p>
<p>Shells of their folds: ${hr.filter(([i]) => shellOf(i) === 'big').length} on the big shell, ${hr.filter(([i]) => shellOf(i) === 'small').length} on the small (computed in the browser from <code>foldIco</code>).</p>
<p>Positive: ${hr.filter(([i, r]) => r[4].every(x => x >= 0)).length}; negative: ${hr.filter(([i, r]) => !r[4].every(x => x >= 0)).length}.</p>`;
}

// ---- 5 · the fold
function drawFold(){ const r = R[SEL], x = IMG[SEL];
  if (!x){ $('foldout').innerHTML = '<h4 style="margin:0 0 6px">The fold of the selected word</h4><p>The selected row is not a root; the fold is drawn on the 240 roots. Its vector is ' + vecS(r[3]) + '.</p>'; }
  else { const g = gold(x), t = twinc(x), A = icoA(x), B = icoB(x), back = unfoldIco(x), okb = back.every((y, j) => y === 2 * r[3][j]);
    const dn = BYIMG.get(vkey(down(x))), upi = BYIMG.get(vkey(up(x))), qi = BYV.get(vkey(quarter(r[3])));
    const link = (i, txt) => i === undefined ? 'not a root image' : `<a href="#" data-row="${i}">row ${R[i][0]}</a> (${txt || shellOf(i) + ' shell'})`;
    $('foldout').innerHTML = `<h4 style="margin:0 0 6px">Row ${r[0]}: eight letters into four, and back</h4><div class="tbl"><table><tbody>
<tr><th style="width:150px">v, doubled (eight integers)</th><td class="n">${listS(r[3])}</td></tr>
<tr><th>foldIco v: a₀ … a₃ | b₀ … b₃</th><td class="n">${listS(x.slice(0, 4))} | ${listS(x.slice(4))}</td></tr>
<tr><th>the four golden letters aᵢ + bᵢφ</th><td class="n">${g.map(z => minus(fmt(z, 6))).join(', ')}</td></tr>
<tr><th>the twin, aᵢ + bᵢψ</th><td class="n">${t.map(z => minus(fmt(z, 6))).join(', ')}</td></tr>
<tr><th>A, B; par = A + Bφ; perp = A + Bψ</th><td class="n">${A}, ${minus(B)}; ${fmt(A + B * PHI, 6)}; ${fmt(A + B * PSI, 6)}</td></tr>
<tr><th>shell</th><td>${shellOf(SEL) === 'big' ? 'big: square length 16' : 'small: square length 16ϕ²'}</td></tr>
<tr><th>unfoldIco (the decoder)</th><td class="n">${listS(back)} ${okb ? '= 2v' : '≠ 2v'}</td></tr>
<tr><th>Ico.down (× φ⁻¹)</th><td>${link(dn)}</td></tr>
<tr><th>Ico.up (× φ)</th><td>${link(upi)}</td></tr>
<tr><th>the quarter turn of v</th><td>${link(qi, qi === undefined ? '' : 'its fold on the ' + shellOf(qi) + ' shell')}</td></tr>
</tbody></table></div><p class="note">Integer arithmetic on the definitions shown below; the golden letters in float64.</p>`; }
  const roots = R.map((rr, i) => [i, rr]).filter(([i, rr]) => IMG[i]), F2 = frame(520, 520, -4.5, 4.5, -4.5, 4.5, 10); let s = '';
  const pt = i => proj4(gold(FV === 'quarter' ? foldIco(quarter(R[i][3])) : IMG[i]));
  if (FV === 'down') roots.filter(([i]) => shellOf(i) === 'big').forEach(([i]) => { const j = BYIMG.get(vkey(down(IMG[i]))); if (j === undefined) return; const a = pt(i), b = pt(j);
    s += `<line x1="${F2.X(a[0]).toFixed(1)}" y1="${F2.Y(a[1]).toFixed(1)}" x2="${F2.X(b[0]).toFixed(1)}" y2="${F2.Y(b[1]).toFixed(1)}" stroke="var(--muted)" stroke-opacity="${i === SEL || j === SEL ? 1 : 0.35}" stroke-width="${i === SEL || j === SEL ? 2.2 : 1}"/>`; });
  roots.forEach(([i]) => { const p = pt(i), col = shellOf(i) === 'big' ? C(1) : C(2);
    s += `<circle cx="${F2.X(p[0]).toFixed(1)}" cy="${F2.Y(p[1]).toFixed(1)}" r="${i === SEL ? 7 : 3.6}" fill="${col}" stroke="${i === SEL ? 'var(--ink)' : 'none'}" stroke-width="2" data-row="${i}" data-tip="${esc(rowTip(i) + '<br>' + shellOf(i) + ' shell' + (FV === 'quarter' ? '; drawn at the fold of its quarter turn' : ''))}" style="cursor:pointer"/>`; });
  $('c13').innerHTML = `<svg class="pic" viewBox="0 0 520 520">${s}</svg>`;
  const big = roots.filter(([i]) => shellOf(i) === 'big'), small = roots.filter(([i]) => shellOf(i) === 'small');
  const ringsOf = L => [...new Set(L.map(([i]) => Math.hypot(...proj4(gold(IMG[i]))).toFixed(5)))].length;
  const dOk = big.every(([i]) => { const j = BYIMG.get(vkey(down(IMG[i]))); return j !== undefined && shellOf(j) === 'small'; });
  const qOk = roots.every(([i]) => { const j = BYV.get(vkey(quarter(R[i][3]))); return j !== undefined && shellOf(j) !== shellOf(i); });
  const dec = roots.every(([i]) => unfoldIco(IMG[i]).every((y, j) => y === 2 * R[i][3][j]));
  $('st13').innerHTML = stat(new Set(roots.map(([i]) => vkey(IMG[i]))).size, 'different images of the 240 roots') + stat(big.length + ' + ' + small.length, 'big + small shell')
    + stat(fmt(Math.sqrt(16) / Math.sqrt(16 / PHI / PHI), 6), 'ratio of the radii (φ = ' + fmt(PHI, 6) + ')') + stat(dOk ? 'all 120' : 'no', 'big shell stepped down lands on the small')
    + stat(qOk ? 'all 240' : 'no', 'quarter turn changes the shell') + stat(dec ? 'all 240' : 'no', 'read back by unfoldIco')
    + stat(ringsOf(big) + ' and ' + ringsOf(small), 'rings of the plane, big and small (browser)');
  document.querySelectorAll('[data-fv]').forEach(b => b.classList.toggle('on', b.dataset.fv === FV));
}
document.querySelectorAll('[data-fv]').forEach(b => b.addEventListener('click', () => { FV = b.dataset.fv; drawFold(); }));
function drawLetters(){ const chi = (n, c) => { let a = 1, b = 2 * c; if (n === 0) return 1; for (let k = 2; k <= n; k++){ const t = 2 * c * b - a; a = b; b = t; } return b; };
  const ico = UNITS, hur = R.map((r, i) => [i, r]).filter(([i, r]) => has(r, C24H)).map(([i]) => gold(IMG[i]).map(x => x / 4));
  const avg = (U, n) => U.reduce((s, u) => s + chi(n, u[0]), 0) / U.length;
  const lean = {0: 1}; for (let n = 1; n <= 11; n++) lean[n] = 0; lean[12] = D.icoSix / Math.pow(2, 12) / 120; for (let n = 13; n <= 15; n++) lean[n] = 0;
  bars($('c14'), {w: 1100, h: 270, b: 46, y: {max: 2.2, label: 'average character', ticks: [0, 0.5, 1, 1.5, 2]}, cats: [...Array(16).keys()].map(n => ({label: 'spin ' + (n % 2 ? n + '/2' : n / 2), bars: [
    {v: Math.max(0, +avg(ico, n).toFixed(9)), color: C(1), text: fmt(+avg(ico, n).toFixed(9), 3), tip: 'the 120 unit icosians, n = ' + n + ': ' + fmt(+avg(ico, n).toFixed(9), 6) + (n in lean ? '; Lean: ' + lean[n] : '')},
    {v: Math.max(0, +avg(hur, n).toFixed(9)), color: C(3), text: fmt(+avg(hur, n).toFixed(9), 3), tip: 'the 24 Hurwitz units, n = ' + n + ': ' + fmt(+avg(hur, n).toFixed(9), 6) + (n === 6 ? '; Lean (tetra_vs_ico): ' + D.heckeSix + ' / 24' : '')}]}))});
}

// ---- 9 · the star of the triangle
let TRI = 5;
const starName = n => ({1: 'A₄', 2: 'D₅', 3: 'E₆', 4: 'E₇', 5: 'E₈', 6: 'affine E₈'})[n] || ('E' + String(n + 3).split('').map(ch => '₀₁₂₃₄₅₆₇₈₉'[+ch]).join(''));
const gcd = (a, b) => b ? gcd(b, a % b) : Math.abs(a), lcm = (a, b) => a / gcd(a, b) * b;
function drawTriangle(){ const n = TRI, arms = [1, 2, n - 1], L = arms.reduce((x, m) => lcm(x, m + 1), 1);
  const W = 640, H = 300, cx = 250, cy = 210, st = 48; let s = '';
  const pts = [{x: cx, y: cy, mark: L, lab: 'c'}];
  const dirs = [[0, -1], [-1, 0], [1, 0]];
  arms.forEach((m, a) => { let prev = [cx, cy]; for (let j = m - 1; j >= 0; j--){ const step = m - j; const x = cx + dirs[a][0] * st * step, y = cy + dirs[a][1] * st * step;
      s += `<line x1="${prev[0]}" y1="${prev[1]}" x2="${x}" y2="${y}" stroke="var(--ink)" stroke-width="1.6"/>`; prev = [x, y];
      pts.push({x, y, mark: (j + 1) * L / (m + 1), lab: ''}); } });
  pts.forEach((p, i) => { s += `<circle cx="${p.x}" cy="${p.y}" r="15" fill="${i === 0 ? C(2) : C(1)}" stroke="var(--panel)" stroke-width="2"/><text x="${p.x}" y="${p.y + 4}" text-anchor="middle" style="fill:var(--bg);font-weight:700;font-size:11px">${p.mark}</text>`; });
  $('c9a').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}">${s}</svg>`;
  const w = 1 / n - 1 / 6, kind = n < 6 ? 'sphere: positive definite' : n === 6 ? 'flat: a null vector (the marks)' : 'hyperbolic: one negative direction';
  $('h9a').textContent = 'The star of (2, 3, ' + n + '): ' + starName(n);
  $('tnn').textContent = n; $('tn3').value = n;
  const pv = [...Array(12).keys()].map(k => k + 1);
  plot($('c9b'), {w: 560, h: 280, x: {min: 0.5, max: 12.5, label: 'n (the triangle (2, 3, n)); dimension n + 3', ticks: pv}, y: {min: -0.2, max: 0.9, label: '1/n − 1/6'},
    hlines: [{y: 0, label: 'flat', color: 'var(--muted)'}], bands: [{y0: -0.2, y1: 0, label: 'hyperbolic'}],
    series: [{pts: pv.map(k => [k, 1 / k - 1 / 6, starName(k) + ': rank ' + (k + 3) + ', weight ' + fmt(1 / k - 1 / 6, 4)]), color: C(1), line: true}],
    marks: [{x: n, y: w, label: starName(n), color: C(2)}]});
  $('st9').innerHTML = stat(n + 3, 'dimension (vertices of the star)') + stat(fmt(w, 5), 'weight on the centre, 1/n − 1/6') + stat(kind, 'geometry')
    + stat(n === 5 ? '240 rows' : n === 7 ? '168' : '—', n === 5 ? 'the code: the roots of this rung' : n === 7 ? 'the code: Hurwitz count 2(g−1)·42 at g = 3' : 'the code at this rung')
    + stat(L, 'the marks, scaled by');
  document.querySelectorAll('[data-tn]').forEach(b => b.classList.toggle('on', +b.dataset.tn === n));
}
$('tn3').addEventListener('input', () => { TRI = +$('tn3').value; drawTriangle(); });
document.querySelectorAll('[data-tn]').forEach(b => b.addEventListener('click', () => { TRI = +b.dataset.tn; drawTriangle(); }));
// ---- 10 · the Golay code: GolayCode's definitions (squareSet, biplaneIncidence, X, parity, encode), GolayQR's
// (qrSet, qrShift, extendFun, sigma, phiFun, basisK) and GolayOctads' msgOfNat, applied in the browser
const GD = D.golay, SQ11 = new Set(GD.squares), QR23 = new Set(GD.qr);
const gmod = (a, n) => ((a % n) + n) % n;
const bip = (i, j) => SQ11.has(gmod(j - i, 11)) ? 1 : 0;
const GX = [...Array(12).keys()].map(i => [...Array(12).keys()].map(j => i === 0 ? (j === 0 ? 0 : 1) : (j === 0 ? 1 : (1 + bip(i - 1, j - 1)) % 2)));
const gEncode = m => { const w = m.slice(0, 12); for (let j = 0; j < 12; j++){ let s = 0; for (let i = 0; i < 12; i++) s += m[i] * GX[i][j]; w.push(s % 2); } return w; };
const msgOfNat = n => [...Array(12).keys()].map(i => Math.floor(n / Math.pow(2, i)) % 2);
const wsum = w => w.reduce((s, x) => s + x, 0);
const GWT = [...Array(4096).keys()].map(n => wsum(gEncode(msgOfNat(n))));
const qrShift = k => [...Array(23).keys()].map(j => QR23.has(gmod(j - k, 23)) ? 1 : 0);
const extendFun = w => [...w, wsum(w) % 2];
const phiFun = w => { const e = extendFun(w); return GD.sigma.map(s => e[s]); };
const sameW = (a, b) => a.length === b.length && a.every((x, i) => x === b[i]);
const enumOf = ws => { const c = {}; ws.forEach(w => { c[w] = (c[w] || 0) + 1; }); return c; };
const ratS = (k, n) => { const g = gcd(k, n); return (k / g) + '/' + (n / g) + ' = ' + fmt(k / n, 3); };
let GROW = 1, GMSG = msgOfNat(1), GK = 0;
function drawGolayStatic(){
  const rungs = [{n: 7, ws: TCODE.map(pop), col: C(4)}, {n: 8, ws: HW.map(pop), col: C(1)}, {n: 24, ws: GWT, col: C(2)}];
  rungs.forEach((r, j) => { const N = r.ws.length, k = Math.round(Math.log2(N)), d = Math.min(...r.ws.filter(w => w > 0)), en = enumOf(r.ws);
    $('gl' + j + 'n').textContent = r.n; $('gl' + j + 'k').textContent = N + ' = 2^' + k; $('gl' + j + 'd').textContent = d;
    $('gl' + j + 'r').textContent = ratS(k, r.n); $('gl' + j + 'e').textContent = Math.floor((d - 1) / 2);
    $('gl' + j + 'w').textContent = Object.keys(en).map(Number).sort((a, b) => a - b).map(w => w + ': ' + en[w]).join(', '); r.en = en; });
  plot($('c10a'), {w: 1100, h: 300, x: {min: -0.02, max: 1.02, label: 'weight / length'}, y: {min: 0.7, max: 5000, log: true, label: 'words of that weight'},
    series: rungs.map(r => ({pts: Object.keys(r.en).map(Number).map(w => [w / r.n, r.en[w], 'length ' + r.n + ', weight ' + w + ': ' + r.en[w] + ' words']), color: r.col, line: true, r: 4}))});
  // the weights against the receipt, and the chunks against the Lean
  const en = rungs[2].en, ks = [...new Set([...Object.keys(en), ...Object.keys(GD.receipt.dist)].map(Number))].sort((a, b) => a - b);
  bars($('c10c'), {w: 560, h: 270, y: {log: true, min: 0.7, max: 5000, label: 'words'}, cats: ks.map(w => ({label: 'weight ' + w, bars: [
    {v: GD.receipt.dist[w] ?? null, color: C(1), tip: 'weights.out: ' + (GD.receipt.dist[w] ?? 'none')}, {v: en[w] ?? null, color: C(3), tip: 'browser: ' + (en[w] ?? 'none')}]}))});
  const chunkB = [...Array(16).keys()].map(c => { let s = 0; for (let n = 256 * c; n < 256 * c + 256; n++) if (GWT[n] === 8) s++; return s; });
  bars($('c10d'), {w: 560, h: 270, b: 40, y: {max: 140, label: 'words of weight 8', ticks: [0, 40, 80, 120]}, cats: chunkB.map((v, c) => ({label: String(c), bars: [
    {v: GD.chunks[c], color: C(2), text: '', tip: 'chunk' + c + ' (Lean): ' + GD.chunks[c]}, {v, color: C(3), text: '', tip: 'browser: ' + v}]}))});
  const agree = chunkB.every((v, c) => v === GD.chunks[c]), sumL = GD.chunks.reduce((a, b) => a + b, 0);
  $('st10c').innerHTML = stat(GD.w8, 'words of weight 8 (weight8Words_card)') + stat(GD.octads, 'octads (octads_card)') + stat(GD.total + ' = ' + sumL, 'count_total, and the sum of the sixteen chunks')
    + stat(agree ? 'all 16 agree' : 'they differ', 'chunks: the Lean and the browser') + stat(GD.minWeight, 'minimum nonzero weight (minWeight_eq_eight)')
    + stat(Math.min(...GWT.filter((w, n) => n > 0)) + ' and ' + GD.receipt.minWeight, 'the same, the browser and weights.out') + stat('759 = 3·11·23', 'arithmetic (the README)');
  // the relabelling: every shift systematic, every generator a sum of shifts
  const sys = [...Array(23).keys()].filter(k => { const w = phiFun(qrShift(k)); return sameW(gEncode(w.slice(0, 12)), w); }).length;
  const bas = GD.basisK.filter((K, i) => { const s = [...Array(23)].map(() => 0); K.forEach(k => qrShift(k).forEach((x, j) => { s[j] = (s[j] + x) % 2; }));
    const e = [...Array(12)].map((_, j) => j === i ? 1 : 0); return sameW(phiFun(s), gEncode(e)); }).length;
  const sq23 = new Set([...Array(22).keys()].map(x => (x + 1) * (x + 1) % 23)), sqOk = sq23.size === QR23.size && [...sq23].every(x => QR23.has(x));
  GD.checks = {sys, bas, sqOk};
}
function drawGolayX(){ const r0 = GROW, cs = 26, ox = 30, oy = 22, W = ox + 12 * cs + 10, H = oy + 12 * cs + 44; let s = '';
  for (let j = 0; j < 12; j++) s += `<text x="${ox + j * cs + cs / 2}" y="${oy - 7}" text-anchor="middle">${j}</text>`;
  GX.forEach((row, i) => { s += `<text x="${ox - 8}" y="${oy + i * cs + cs / 2 + 4}" text-anchor="end">${i}</text>`;
    row.forEach((v, j) => { const edge = i === 0 || j === 0;
      s += `<rect x="${ox + j * cs + 1}" y="${oy + i * cs + 1}" width="${cs - 2}" height="${cs - 2}" rx="3" fill="${v ? (edge ? C(5) : C(1)) : 'var(--soft)'}" stroke="${i === r0 ? 'var(--ink)' : 'none'}" stroke-width="1.6" data-tip="X ${i} ${j} = ${v}${i && j ? '; biplaneIncidence ' + (i - 1) + ' ' + (j - 1) + ' = ' + bip(i - 1, j - 1) : ''}"/>`; }); });
  if (r0 > 0) { const blk = [...Array(11).keys()].filter(j => bip(r0 - 1, j)); blk.forEach(j => { s += `<circle cx="${ox + (j + 1) * cs + cs / 2}" cy="${oy + 12 * cs + 12}" r="5" fill="${C(2)}"/>`; });
    s += `<text x="${ox}" y="${oy + 12 * cs + 34}">block ${r0 - 1} of the biplane: {${blk.map(j => j).join(', ')}} = squareSet + ${r0 - 1} (mod 11); in row ${r0} these are the zeros after the leading 1</text>`; }
  else s += `<text x="${ox}" y="${oy + 12 * cs + 34}">row 0: a zero and eleven ones</text>`;
  $('c10b').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}">${s}</svg>`;
  $('gxv').textContent = r0;
  const rw = GX.map(wsum), blocks = [...Array(11).keys()].map(i => new Set([...Array(11).keys()].filter(j => bip(i, j))));
  let meet = new Set(); for (let a = 0; a < 11; a++) for (let b = a + 1; b < 11; b++) meet.add([...blocks[a]].filter(x => blocks[b].has(x)).length);
  const per = [...Array(11).keys()].map(p => blocks.filter(B => B.has(p)).length), sq11 = new Set([...Array(10).keys()].map(x => (x + 1) * (x + 1) % 11));
  $('st10b').innerHTML = stat('{' + GD.squares.join(', ') + '}', 'squareSet, read from the Lean') + stat(sq11.size === SQ11.size && [...sq11].every(x => SQ11.has(x)) ? 'yes' : 'no', 'the nonzero squares mod 11 (browser)')
    + stat([...meet].join(', '), 'points shared by two blocks (browser): a biplane') + stat([...new Set(per)].join(', '), 'blocks through each point')
    + stat(rw.join(' '), 'row weights of X (browser)') + stat(GD.receipt.rowWeights.join(' ') || '—', 'row weights in weights.out');
}
function drawGolayMsg(){ const w = gEncode(GMSG), wt = wsum(w);
  $('gm').innerHTML = GMSG.map((b, i) => `<button class="btn${b ? ' on' : ''}" data-gm="${i}">m${i}: ${b}</button>`).join('');
  const n = GMSG.reduce((s, b, i) => s + b * Math.pow(2, i), 0);
  $('gmo').innerHTML = `<p class="mono" style="font-size:15px;margin:0 0 6px">${w.slice(0, 12).join('')} <span style="color:var(--muted)">|</span> ${w.slice(12).join('')}</p>
<p style="margin:0">The message (left) and its parities (right): a word of weight <b>${wt}</b>. It is message number ${n} of <code>msgOfNat</code>, in chunk ${Math.floor(n / 256)}.
${wt === 8 ? 'Its support is an octad.' : wt === 0 ? 'The zero word.' : ''} Over all 4095 nonzero messages the browser finds the least weight ${Math.min(...GWT.filter((x, k) => k > 0))}.</p>`;
}
function drawGolayQR(){ const k = GK, e = extendFun(qrShift(k)), w = phiFun(qrShift(k)), W = 1100, H = 190, x0 = 26, dx = (W - 52) / 23, yt = 42, yb = 150; let s = '';
  GD.sigma.forEach((src, kk) => { s += `<line x1="${x0 + src * dx}" y1="${yt}" x2="${x0 + kk * dx}" y2="${yb}" stroke="${e[src] ? C(2) : 'var(--line)'}" stroke-width="${e[src] ? 1.8 : 1}"/>`; });
  for (let j = 0; j < 24; j++){ s += `<circle cx="${x0 + j * dx}" cy="${yt}" r="7" fill="${e[j] ? C(2) : 'var(--panel)'}" stroke="${j === 23 ? C(5) : C(2)}" stroke-width="1.4" data-tip="letter ${j}${j === 23 ? ' (the parity digit)' : ''} of the extended shift ${k}: ${e[j]}"/><text x="${x0 + j * dx}" y="${yt - 12}" text-anchor="middle">${j}</text>`;
    s += `<circle cx="${x0 + j * dx}" cy="${yb}" r="7" fill="${w[j] ? C(1) : 'var(--panel)'}" stroke="${C(1)}" stroke-width="1.4" data-tip="coordinate ${j} = letter sigma ${j} = ${GD.sigma[j]}: ${w[j]}${j < 12 ? ' (message)' : ' (parity)'}"/><text x="${x0 + j * dx}" y="${yb + 22}" text-anchor="middle">${j}</text>`; }
  s += `<text x="${x0 + 11.5 * dx}" y="${H - 2}" text-anchor="middle">← message | parity →</text><line x1="${x0 + 11.5 * dx}" y1="${yb - 12}" x2="${x0 + 11.5 * dx}" y2="${yb + 12}" stroke="var(--muted)" stroke-dasharray="3 3"/>`;
  $('c10e').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}">${s}</svg>`;
  $('gqv').textContent = k;
  const ok = sameW(gEncode(w.slice(0, 12)), w), c = GD.checks;
  $('st10e').innerHTML = stat('{' + GD.qr.join(', ') + '}', 'qrSet, read from the Lean') + stat(c.sqOk ? 'yes' : 'no', 'the nonzero squares mod 23 (browser)')
    + stat(wsum(w), 'weight of the relabelled shift ' + k) + stat(ok ? 'yes' : 'no', 'it is encode of its first twelve letters (browser)')
    + stat(c.sys + ' of 23', 'shifts that are Golay words (shift_mem; browser)') + stat(c.bas + ' of 12', 'generators that are sums of shifts (basis_eq; browser)');
}
$('gx').addEventListener('input', () => { GROW = +$('gx').value; drawGolayX(); });
$('gq').addEventListener('input', () => { GK = +$('gq').value; drawGolayQR(); });
$('gm').addEventListener('click', ev => { const b = ev.target.closest('[data-gm]'); if (!b) return; GMSG[+b.dataset.gm] ^= 1; drawGolayMsg(); });
$('gmr').addEventListener('click', () => { GMSG = msgOfNat(1 + Math.floor(Math.random() * 4095)); drawGolayMsg(); });
$('gm0').addEventListener('click', () => { GMSG = msgOfNat(1); drawGolayMsg(); });
$('gmz').addEventListener('click', () => { GMSG = msgOfNat(0); drawGolayMsg(); });
function drawGolay(){ drawGolayStatic(); drawGolayX(); drawGolayMsg(); drawGolayQR(); }
function drawAll(){ drawSel(); drawWords(); drawPascal(); drawCode(); drawDecoder(); drawFanoPlanes(); drawPaths(); drawFold(); }
DEC = R[SEL][1] ^ 4; drawStatic(); drawDynkin(); drawLetters(); drawTriangle(); drawAll(); drawGolay();
'''
    anchors = [('top', 'The selection'), ('words', '1 · 256 words'), ('pascal', '2 · Pascal'), ('code', '3 · The code'),
               ('fano', '4 · Fano planes'), ('paths', '5 · Paths'), ('fold', '6 · The fold'), ('e8', '7 · E₈'),
               ('paper', '8 · The paper'), ('triangle', '9 · The triangle'), ('golay', '10 · Golay'),
               ('not', 'What is not here')]
    foot = V.footer('The data is the generated tables of <code>E8Names.lean</code>, <code>E8Paths.lean</code> and '
                    '<code>ProjectedAreas.lean</code>, the definitions <code>squareSet</code> of <code>GolayCode.lean</code> '
                    'and <code>qrSet</code>, <code>sigma</code>, <code>basisK</code> of <code>GolayQR.lean</code>, and the '
                    'receipt <code>scratch_golay/weights.out</code>, read when the page was written. The pictures are computed in the '
                    'browser from the definitions named beside them: pictures, not receipts and not statuses. Where the '
                    'browser computes what this folder\'s Lean does not state (nearest-word decoding, cosets, the two '
                    'projection planes, the average characters), the page says so beside it.')
    V.write('code.html', V.page('code.html', 'ym_gap · the code of E₈', anchors, body, foot, blob, script))
    bad = sorted({n for n in USED if V.resolve(n) is None})
    print(f'{len(set(USED))} Lean names on the page; not in the reading: {", ".join(bad) or "none"}')
    print(f'read: {len(rows)} rows, {len(ctor)} names, {len(blob["fano"])} Fano planes, {len(blob["pos"])} positive roots; '
          f'height_counts {blob["heightCounts"]}, exponents {blob["exponents"]}, icoTr 12 = {blob["icoSix"]}, '
          f'heckeTr 6 1 = {blob["heckeSix"]}')


if __name__ == '__main__':
    main()
