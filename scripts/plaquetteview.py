#!/usr/bin/env python3
"""scripts/plaquetteview.py — write dag/viewer/plaquette.html: Wilson's plaquette action and the E₈ side, as the Lean
states them.

Tom, 2026-11-17: "plaquette action and e8 series". The page draws what this folder has proved about the submission's
lattice law (`wilsonLaw`, `wilsonEnergy` of `PublicWilson.lean`, theirs), the letter of one link and of a plaquette
(`LatticeLetter`, `PlaquetteLetter`, `PlaquetteDecay`, `LetterFlip`, `LetterCoupling`, `RepLetter`, `KineticSlice`),
the Bessel coefficients (`WilsonBessel`), the strong-coupling cluster recursion and its tree (`PlaquetteCount`,
`ClusterBound`, `Clustering`, `TimeClustering`, `PlaquetteActivity`, `PlaquetteWeightClustering`, `PlaquetteTree`,
`GoldenTree`, `InfiniteVolume`, `LimitGap`), the counts of a plaquette as a cell (`PlaquetteCell`), the quaternion,
octonion and icosian half-steps (`HalfBlock`, `NormTwo`, `E8Block`, `HalfBlockKernel`, `HalfStep`), the shells of
`HorizonFlip`, and the rung `D` of `HorizonFlip`.

Every picture is computed in the browser (float64, or exact integer counts) from the formula of a named Lean statement
or from a definition read from the source: a picture, not a receipt and not a status. Where the browser computes
something the Lean does not state (the shells of E₈, Jacobi's formulas, the Bessel ratio as the letter of U(1) and
SU(2)), the page says so beside it. Every status is read from Lean's output through scripts/viewlib.py. Definitions are
shown as written in the source. The rows of PLAN.md and the passages of the module docstrings are shown as written.

Helpers of this script that viewlib does not have: `plan_row_any` (a row of any table of a section of PLAN.md),
`src_def` (a definition as written in a Lean source file), `plan_paragraph` (a paragraph of PLAN.md by its opening
words), `rh_header` (the header of a file of rh-lean, read-only), `page_link` (a link to a page of the viewer only when
its file is on disk).
Run from the ym_gap folder with /usr/bin/python3 (standard library only)."""
import html
import os
import re

import viewlib as V

USED = []          # every Lean name this page passes to viewlib, for the check at the end


def S(name, label=None):
    USED.append(name)
    return V.stmt(name, label)


def CARD(names, title=None, say=None):
    USED.extend(names)
    return V.lean_card(names, title, say)


def plan_text():
    with open(V.P('PLAN.md'), encoding='utf-8') as f:
        return f.read()


def plan_row_any(section, key):
    """The header and the row, as written, of the first table row in the section of PLAN.md whose first cell starts
    with `key` (any table of the section)."""
    s = V.section_of(('PLAN.md',), section)
    if s is None:
        return None, None
    head = None
    lines = s['text'].split('\n')
    for i, line in enumerate(lines):
        if not line.strip().startswith('|'):
            head = None
            continue
        c = V.cells(line)
        if head is None:
            head = c
            continue
        if all(re.fullmatch(r':?-+:?', x) for x in c):
            continue
        if c and c[0].startswith(key):
            return head, c
    return None, None


def row_html(head, row):
    if not row:
        return '<p class="note">The row was not found in PLAN.md.</p>'
    return ('<div class="tbl"><table><tbody>'
            + ''.join(f'<tr><th style="width:190px">{V.inline(h) or "&nbsp;"}</th><td>{V.inline(c)}</td></tr>'
                      for h, c in zip(head, row))
            + '</tbody></table></div>')


def plan_paragraph(starts):
    """The paragraph of PLAN.md that begins with `starts`, as raw markdown ('' when there is none)."""
    for par in re.split(r'\n\s*\n', plan_text()):
        if par.strip().startswith(starts):
            return par.strip()
    return ''


def src_def(path, name):
    """The definition `def name` as written in the Lean source `path` (relative to the ym_gap folder), with its
    docstring when it has one directly above: the lines up to the next blank line."""
    try:
        with open(V.P(*path.split('/')), encoding='utf-8') as f:
            lines = f.read().split('\n')
    except OSError:
        return f'(not found: {path})'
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


def rh_header(rel, kind='doc'):
    """The header of a file of rh-lean (read-only from here): the module docstring, or the leading comment lines."""
    path = os.path.join(os.path.expanduser('~'), 'Developer', 'rh-lean', 'intake', 'raw', rel)
    try:
        with open(path, encoding='utf-8') as f:
            t = f.read()
    except OSError:
        return None
    if kind == 'doc':
        m = re.search(r'/-!\s*\n(.*?)\n-/', t, re.S)
        return m.group(1) if m else None
    out = []
    for l in t.split('\n'):
        if l.startswith('--'):
            out.append(l[2:].strip())
        elif out:
            break
    return '\n'.join(out) or None


def page_link(href, text):
    if os.path.exists(V.P('dag', 'viewer', href.split('#')[0])):
        return f'<a href="{html.escape(href)}">{html.escape(text)}</a>'
    return f'{html.escape(text)} (<code>{html.escape(href.split("#")[0])}</code>, not on disk when this page was written)'


def doc_section(module, starts, open_=False):
    for d in V.module_doc(module):
        if d['plain'].startswith(starts):
            op = ' open' if open_ else ''
            return (f'<details class="wr"{op}><summary><code>YMGap/{module}.lean</code>: {d["h"]}</summary>'
                    f'{d["html"]}</details>')
    return f'<p class="note">No section "{html.escape(starts)}" in the docstring of YMGap/{module}.lean.</p>'


def doc_head(module, open_=False):
    for d in V.module_doc(module):
        if d['plain'] == '':
            op = ' open' if open_ else ''
            return (f'<details class="wr"{op}><summary><code>YMGap/{module}.lean</code>: '
                    f'{html.escape(V.module_title(module))}</summary>{d["html"]}</details>')
    return ''


SUP = str.maketrans('⁰¹²³⁴⁵⁶⁷⁸⁹⁻', '0123456789-')


def main():
    # ------------------------------------------------------------------ numbers read from PLAN.md's own sentences
    ref_par = plan_paragraph('**On the reference coupling.**')
    m_win = re.search(r'The\s+strong-coupling\s+theorems\s+here\s+need\s+`\|β\| < ([0-9.]+)`\.', ref_par)
    m_bar = re.search(r'`bar > ([0-9.]+)·10([⁰¹²³⁴⁵⁶⁷⁸⁹]+)`', ref_par)
    plan_text_all = plan_text()
    m_sharp = re.search(r'sharp threshold `([0-9.]+)`', plan_text_all)
    window = float(m_win.group(1)) if m_win else None
    bar = float(m_bar.group(1)) * 10 ** int(m_bar.group(2).translate(SUP)) if m_bar else None
    sharp = float(m_sharp.group(1)) if m_sharp else None
    sentence_win = re.sub(r'\s+', ' ', m_win.group(0)) if m_win else '(the sentence was not found in PLAN.md)'

    p1h, p1 = plan_row_any('The OpenAI proof, point by point', 'P1')
    g7h, g7 = plan_row_any('What the record says the gap is', 'Γ7')
    g3h, g3 = plan_row_any('What the record says the gap is', 'Γ3')
    b4h, b4 = plan_row_any('The attack', 'B4')
    if b4 and b4[0] != 'B4':
        b4h, b4 = None, None

    # ------------------------------------------------------------------ rh-lean headers, read-only
    rh = {'oct': rh_header('plans_2026-11-01/connect_groups/Octavians.lean'),
          'fold': rh_header('plans_2026-11-01/e8fold/E8Fold.lean'),
          'ico': rh_header('plans_2026-10-31/golden_icosian/IcosianGroup.lean', kind='comment')}

    def rh_fold(key, rel):
        t = rh[key]
        if not t:
            return f'<p class="note"><code>{rel}</code>: not found on this machine; nothing is said of it here.</p>'
        t = re.sub(r'^# .*\n', '', t, count=1) if key != 'ico' else t
        return (f'<details class="wr"><summary>rh-lean <code>intake/raw/{html.escape(rel)}</code>: its header, as '
                f'written</summary>{V.block(t)}</details>')

    LL, PLt, PD, LF, LC, RL, KS, WB = ('LatticeLetter.', 'PlaquetteLetter.', 'PlaquetteDecay.', 'LetterFlip.',
                                       'LetterCoupling.', 'RepLetter.', 'KineticSlice.', 'WilsonBessel.')
    PC, NT, E8, HB, HF = 'PlaquetteCell.', 'NormTwo.', 'E8Block.', 'HalfBlock.', 'HorizonFlip.'

    body = f'''
<section id="top">
<h2>Wilson's plaquette action, and the E₈ side next to it</h2>
<p class="lede">The submission's lattice measure is Wilson's: every elementary square of the four-dimensional periodic
lattice (a plaquette) carries the product of its four link variables, and the weight of a configuration is
<span class="mono">exp(−β · wilsonEnergy)</span>, a product over the plaquettes. This page draws what this folder has
proved about that measure: that it is a probability measure; that one unit of flux on one link, and one plaquette,
decay under the kinetic step by a fixed weight, the letter; the Bessel coefficients of the one-link weight; and the
strong-coupling clustering, whose recursion is the recursion of a tree. Next to it stands the quaternion, octonion and
icosian structure the folder has: a plaquette's counts as a cell with the Fano plane, the half-steps of norm
<span class="mono">q</span> on <span class="mono">ℤ⁴</span> and in eight dimensions, and the shells of the lattices
involved. The pages {page_link('kerr.html', 'Kerr')}, {page_link('lab.html', 'the lab')},
{page_link('gap.html', 'the gap, geometrically')}, {page_link('trace.html', 'the trace route')} and
{page_link('holonomy.html', 'holonomy')} draw the rest.</p>
<div class="open-note"><b>What is and is not proved.</b> Every statement in the cards below is read from Lean, with its
status. None of them is a mass gap of the Wilson theory along the submission's family: the letter statements are at
zero spatial coupling, the clustering statements at <span class="mono">|β|</span> below a few thousandths, and the
E₈ statements are about lattices and rings, not gauge fields. The project's one <code>sorry</code> is
{S('wordLossContraction')}; the terminal {S('JointExistenceWithGap')} is proved from it.</div>
<h3>The row of the plan on the lattice law (PLAN.md, P1, as written)</h3>
{row_html(p1h, p1)}
</section>

<section id="law">
<h2>1 · Wilson's plaquette action</h2>
<p class="lede">A configuration puts a group element on every link <span class="mono">(x, i)</span> of the periodic
lattice. The plaquette at <span class="mono">x</span> in the plane <span class="mono">(i, j)</span> is the product of
the four links round the square, <span class="mono">U(x,i) · U(x+eᵢ,j) · U(x+eⱼ,i)⁻¹ · U(x,j)⁻¹</span>: its holonomy.
The energy is the sum over sites and the six planes <span class="mono">i &lt; j</span> of
<span class="mono">1 − Re tr(plaquette)/(n + 1)</span>, where <span class="mono">n + 1</span> is the dimension of the
matrices; so each term lies in <span class="mono">[0, 2]</span> and vanishes at the identity. The law is the product of
Haar measure over the links with density <span class="mono">exp(−β · wilsonEnergy)</span>, divided by its integral.
This is in the submission's file, which this folder reads and never edits.</p>
{defbox('PublicWilson.lean', ['plaquette', 'wilsonEnergy', 'wilsonLaw'], 'The submission')}
<div class="controls"><div class="ctl"><label>coupling <span class="mono">β</span> = <b id="b1v"></b></label><input type="range" id="b1" min="0" max="30" step="0.05" value="2"></div>
<button class="btn on" data-g1="u1">U(1): weight e^(β cos θ) on the circle</button><button class="btn" data-g1="su2">SU(2): with the Haar factor sin² θ</button></div>
<div class="stats" id="st1"></div>
<div class="grid2">
<div class="chart"><h4>One plaquette and the weight of its holonomy angle</h4><div class="cap">The four links of the
plaquette, in the order of the definition, and round the circle of holonomy angles the normalised weight of one plaquette
factor: the radius is one plus the density.</div><div id="c1a"></div></div>
<div class="chart"><h4>The weight concentrates at the identity as β grows</h4><div class="cap">The density of the
holonomy angle θ under the weight of one plaquette, normalised by quadrature in the browser.</div><div id="c1b"></div></div>
</div>
<p class="pic-note">A picture for one plaquette alone, of the formula of <code>wilsonEnergy</code>: for U(1) the factor
of one plaquette is <span class="mono">e^{{−β(1 − cos θ)}}</span>, for SU(2) (trace <span class="mono">2 cos θ</span>,
dimension 2) the same with Haar measure on the class angle, <span class="mono">(2/π) sin² θ dθ</span> (Weyl's formula,
classical, not a statement of this folder's Lean). In the lattice the plaquettes share links and the marginal of one
plaquette is not this. U(1) is the abelian picture; the submission's statement asks a gauge group whose Lie algebra is simple (<code>G.Simple</code>).</p>
{CARD(['isProbabilityMeasure_wilsonLaw', 'wilsonLaw_zero', 'norm_integral_wilsonLoop_le_one', 'holonomy_square',
       'wilsonEnergy_eq_sum_wilsonLoop', 'YangMills.wilsonEnergy_nonneg', 'wilsonEnergy_le', 'wilsonLoop_gaugeAct',
       'norm_wilsonLoop_le_one'], 'Lean: YMGap/WilsonLaw.lean and WilsonLoop.lean',
      {'isProbabilityMeasure_wilsonLaw': 'The law is a probability measure, at every real `β`.',
       'wilsonLaw_zero': 'At `β = 0` it is the product of Haar measure over the links.',
       'norm_integral_wilsonLoop_le_one': 'The expectation of every Wilson loop has norm at most one, at every `β`.',
       'holonomy_square': 'The holonomy of the elementary square is the submission’s `plaquette`.',
       'wilsonEnergy_eq_sum_wilsonLoop': 'The energy is `Σ (1 − Re W(square))`.',
       'wilsonEnergy_le': '`wilsonEnergy ≤ 2 · (number of plaquettes)`.'})}
{doc_section('WilsonLaw', 'What is not here')}
</section>

<section id="letter">
<h2>2 · The letter, and a plaquette as letter⁴</h2>
<p class="lede">In the transfer kernel every spatial link of a slice carries one kinetic factor
<span class="mono">exp(−β · price g)</span>, <span class="mono">price g = 1 − Re tr g / d</span>. Its integral over the
group is the vacuum weight <span class="mono">linkZ β</span>; the mean of the normalised trace in that one-link measure is
the <b>letter</b>. Under the one-link kinetic step every matrix entry of a link is an eigenfunction, with eigenvalue
<span class="mono">letter β</span> relative to the vacuum: one unit of fundamental flux on one link survives one time
step with weight <span class="mono">letter β</span>. The trace of a spatial plaquette (four links) is an eigenfunction of
the kinetic part of the kernel with eigenvalue <span class="mono">linkZ^{{#links}} · letter⁴</span>, so
<span class="mono">t</span> steps give <span class="mono">letter^{{4t}}</span> relative to the vacuum, in every volume.
The letter is the partial flip <span class="mono">1 − 2t₀</span>, <span class="mono">t₀ = ⟨price⟩/2</span>.</p>
{defbox('YMGap/LatticeLetter.lean', ['linkWeight', 'linkZ', 'letter'], 'The letter')}
<div class="controls"><div class="ctl"><label>coupling <span class="mono">β</span> = <b id="b2v"></b></label><input type="range" id="b2" min="0" max="40" step="0.05" value="4"></div>
<div class="ctl"><label>SU(2) representation, spin <span class="mono">j</span> = <b id="jv"></b></label><input type="range" id="j" min="0.5" max="3" step="0.5" value="0.5"></div>
<div class="ctl"><label>Born weight <span class="mono">1/q</span> per step, <span class="mono">q</span> = <b id="qv"></b></label><input type="range" id="q" min="1.1" max="12" step="0.1" value="3"></div></div>
<div class="stats" id="st2"></div>
<div class="grid2">
<div class="chart"><h4>The letter against the coupling</h4><div class="cap">U(1): I₁(β)/I₀(β). SU(2), spin j:
I₂ⱼ₊₁(β)/I₁(β) (j = ½ is the defining representation, I₂/I₁). Dots: the coupling β_q at which letter⁴ = 1/q, found by
bisection in the browser.</div><div id="c2a"></div>
<div class="legend"><span style="color:var(--c1)"><i class="ln"></i>U(1) letter</span><span style="color:var(--c2)"><i class="ln"></i>SU(2) spin ½ letter</span><span style="color:var(--c4)"><i class="ln"></i>SU(2) spin j</span><span style="color:var(--c3)"><i class="ln"></i>letter⁴ (SU(2), ½)</span></div></div>
<div class="chart"><h4>The energy per time step, −4 log letter</h4><div class="cap">The plaquette's decay rate relative
to the vacuum at zero spatial coupling. It goes to zero as β → ∞: the gap in lattice units closes.</div><div id="c2b"></div>
<div class="legend"><span style="color:var(--c1)"><i class="ln"></i>U(1)</span><span style="color:var(--c2)"><i class="ln"></i>SU(2), spin ½</span><span style="color:var(--c5)"><i class="ln"></i>log q at β_q</span></div></div>
</div>
<p class="pic-note">Two normalisations, both the Lean's own <span class="mono">β</span>: for U(1), <span class="mono">d = 1</span>
and <span class="mono">price = 1 − cos θ</span>, so the one-link weight is <span class="mono">e^{{−β}} e^{{β cos θ}}</span>
and the letter is <span class="mono">I₁(β)/I₀(β)</span>; for SU(2), <span class="mono">d = 2</span>,
<span class="mono">Re tr g/2 = cos θ</span>, the weight is <span class="mono">e^{{−β}} e^{{(β/2) tr g}}</span>, which is
<code>WilsonBessel</code>'s weight <span class="mono">e^{{(β/2) tr U}}</span> with the same <span class="mono">β</span>; the
constant <span class="mono">e^{{−β}}</span> cancels in the ratio. The identification of <code>letter</code> with these
Bessel ratios is not proved in Lean (<code>LatticeLetter</code> and <code>WilsonBessel</code> say so); the tiles also give
the letter by quadrature of its definition, in the browser, against the Bessel ratio. The couplings β_q are found here;
the Lean proves that they exist and does not compute them.</p>
<div class="open-note">Limits, in the files' words: "The spatial coupling. With <code>βs &gt; 0</code> the plaquette is
not an exact eigenfunction; <code>letter⁴</code> is the leading term of its decay rate. No bound on the correction is
proved." The statements are at zero spatial coupling, in the kinetic kernel. The letter tends to one as β grows; the
row Γ7 of the plan, as written:</div>
{row_html(g7h, g7)}
{CARD([LL + 'letter_mem', LL + 'kinetic_one', LL + 'kinetic_entry', LL + 'linkMatrix_eq', LL + 'trace_linkMatrix',
       LL + 'exp_le_linkZ', LL + 'abs_letter_sub_le'], 'Lean: YMGap/LatticeLetter.lean (one link)',
      {LL + 'kinetic_entry': 'Every matrix entry of a link is an eigenfunction of the one-link step, eigenvalue `linkZ · letter`.',
       LL + 'abs_letter_sub_le': '`|letter β − letter 0| ≤ 2(e^{2β} − 1)` for `β ≥ 0`.'})}
{CARD([PLt + 'kinetic_monomial', PLt + 'kinetic_loop', PLt + 'kinetic_plaquette', PLt + 'kin_plaquette',
       PD + 'kinStep_iterate_plaq', PD + 'plaquette_decay', PD + 'plaquette_decay_flip', PD + 'plaquette_decay_su'],
      'Lean: YMGap/PlaquetteLetter.lean and PlaquetteDecay.lean (the plaquette)',
      {PD + 'plaquette_decay': 'After `t` kinetic steps the plaquette is `letter^{4t}` times what the vacuum is, times itself; the rate does not depend on the size of the slice.',
       PD + 'plaquette_decay_flip': 'Conditional on `letter β ^ 4 = 1/q`: `t` steps give `q^{−t}`.'})}
{CARD([LF + 'letter_eq_flip', LF + 'flipFraction_mem', LF + 'letter_scales_flipAt', LF + 'flipFraction_anti',
       LF + 'abs_letter_lt_one_iff', LF + 'plaquette_decay_flip_fraction', LF + 'flip_fraction_real_angle',
       LF + 'letter_imaginary_angle', LF + 'heat_eq_evenPart_mul_kin'], 'Lean: YMGap/LetterFlip.lean (the letter as a flip)')}
{CARD([LC + 'letter_mono', LC + 'exists_letter_ge', LC + 'letter_zero_su', LC + 'letter_zero_unitary',
       LC + 'exists_letter_eq', LC + 'exists_letter_pow_four_eq_inv', LC + 'plaquette_decay_flip_su',
       LC + 'plaquette_decay_flip_unitary', LC + 'plaqLoss_succ', LC + 'plaqLoss_su'],
      'Lean: YMGap/LetterCoupling.lean (the coupling of the flip; the condition of plaquette_decay_flip removed)',
      {LC + 'exists_letter_pow_four_eq_inv': 'If `letter 0 = 0`, for every `q > 1` some `β_q ≥ 0` has `letter β_q ^ 4 = 1/q`.',
       LC + 'plaqLoss_su': 'For `SU(d)`, `d ≥ 2`, and every `q > 1`: a coupling at which the loss of the plaquette word contracts by exactly `1/q` at every step.'})}
{CARD([RL + 'repMatrix_eq', RL + 'kinetic_rep_entry', RL + 'numC_defining', RL + 'kinetic_rep_monomial',
       RL + 'abs_num_le_doeblin', KS + 'kineticContraction', KS + 'heat_form_le'],
      'Lean: YMGap/RepLetter.lean (every irreducible representation) and KineticSlice.lean (the Doeblin constant)',
      {RL + 'abs_num_le_doeblin': 'Every nontrivial irreducible numerator is at most `linkZ − e^{−2β}`: the Doeblin constant `1 − e^{−2β}/linkZ` bounds every letter.',
       KS + 'heat_form_le': 'The letter bound on the submission’s kernel with no hypothesis left, in units of the kinetic vacuum; not a ratio to the first eigenvalue.'})}
</section>

<section id="bessel">
<h2>3 · Bessel coefficients and the half-step in spin</h2>
<p class="lede">In the expansion <span class="mono">e^{{(x/2)(z + 1/z)}} = Σ Iₙ(x) zⁿ</span> the coefficient is the
modified Bessel function, defined in the file by its series. Term by term <span class="mono">I_{{n+1}}</span> is
<span class="mono">Iₙ</span> times <span class="mono">(x/2)/(k + n + 1)</span>, so going up one half-step in spin
multiplies by at most <span class="mono">x/(2(n + 1))</span>. At the first half-step of SU(2), for
<span class="mono">0 ≤ x ≤ 2√3</span>, the ratio <span class="mono">I₂/I₁</span> is within the Hecke factor at
<span class="mono">q = 3</span>, <span class="mono">√3/2</span>.</p>
{defbox('YMGap/WilsonBessel.lean', ['term', 'besselI'], 'The series')}
<div class="controls"><div class="ctl"><label><span class="mono">x</span> = <b id="xv"></b></label><input type="range" id="x" min="0" max="14" step="0.02" value="2"></div></div>
<div class="stats" id="st3"></div>
<div class="chart"><h4>The ratios I_{{n+1}}(x)/Iₙ(x), n = 0 … 5, and the bound x/(2(n + 1))</h4><div class="cap">Solid:
the ratio, the series summed in the browser. Dashed, same colour: the bound of <code>besselI_succ_le</code>. Horizontal:
the Hecke factor √3/2; vertical: x = 2√3, the end of the range of <code>besselI_two_le_hecke</code>.</div><div id="c3"></div>
<div class="legend" id="lg3"></div></div>
{CARD([WB + 'term_succ', WB + 'besselI_succ_le', WB + 'besselI_pos', WB + 'besselI_le', WB + 'besselI_two_le_hecke'],
      'Lean: YMGap/WilsonBessel.lean')}
{doc_section('WilsonBessel', 'What this is and is not', open_=True)}
</section>

<section id="cluster">
<h2>4 · Strong coupling: the cluster recursion is a tree</h2>
<p class="lede">The Wilson weight is a product over plaquettes. Dividing each factor by its minimum gives an activity in
<span class="mono">[1, e^{{2|β|}}]</span>, and in two copies a weight in <span class="mono">[1, e^{{4|β|}}]</span>. The
cluster induction removes one plaquette touching the observable at a time: the term <span class="mono">dw − 1 ≤
e^{{4|β|}} − 1</span> enlarges the set by four links and brings it at most one step closer. Through a link pass at most 6
plaquettes; at most 21 share a link with a given plaquette. The recursion closes with weight per lattice step
<span class="mono">63 (e^{{4|β|}} − 1)</span>, <span class="mono">63 = 3 · 21</span>: plaquette activity times the
branching of the plaquette adjacency, the recursion of a tree. Where the weight is below one, connected correlations in
the time direction decay exponentially at a rate that does not depend on the size of the lattice, and the infinite-volume
limit exists. At and below the coupling where the weight is the golden weight <span class="mono">φ⁻²</span>, the
transfer operator of the limit has norm at most <span class="mono">φ⁻²</span> in every channel.</p>
<div class="grid2">
<div class="chart"><h4>The plaquettes of ℤ⁴ that share a link with one plaquette</h4><div class="cap">The plaquette at
the origin in the plane (0, 1) (dark) and every plaquette of ℤ⁴ with a link in common, found in the browser from the four
links of a plaquette as Lean lists them (<code>plaqLinks</code>). Drawn by a projection of ℤ⁴ to the page, so planes
overlap: a schematic of the count <span class="mono">21 = 1 + 4 · 5</span>. Hover a plaquette for its plane.</div><div id="c4a"></div></div>
<div class="chart"><h4>The weight per lattice step, 63 (e^{{4β}} − 1)</h4><div class="cap">Shaded: where it is below one
and the bounds decay. Marked: the coupling where it is one, and <code>goldenCoupling</code>, where it is φ⁻², each
computed in the browser from the formula.</div><div id="c4b"></div></div>
</div>
<div class="controls"><div class="ctl"><label><span class="mono">β</span> = <b id="b4v"></b></label><input type="range" id="b4" min="0" max="0.0045" step="0.00001" value="0.001"></div></div>
<div class="stats" id="st4"></div>
<div class="chart"><h4>The decay rate of the bound, −log(63 (e^{{4β}} − 1)) per lattice step</h4><div class="cap">The rate
in <code>time_clustering</code>'s bound, <span class="mono">(63δ)ᵐ</span>. At <code>goldenCoupling</code> it is
2 log φ, twice the regulator of ℚ(√5) (<code>golden_plaquette_gap_regulator</code>).</div><div id="c4c"></div></div>
{CARD(['card_through_le', 'card_meeting_le', 'card_touch_univ_le', 'YangMills.cluster_bound',
       'YangMills.covariance_bound', 'YangMills.time_clustering', 'timeCorrelator_connected_bound'],
      'Lean: PlaquetteCount, ClusterBound, Clustering, TimeClustering')}
{CARD(['PlaqActivity.time_clustering', 'PlaquetteWeight.time_clustering', 'time_clustering_of_activity'],
      'Lean: PlaquetteActivity and PlaquetteWeightClustering (any plaquette weight)',
      {'PlaquetteWeight.time_clustering': 'For any plaquette weight with `0 < lower ≤ w ≤ upper`, weight per step `63((upper/lower)² − 1)`: it decays when `upper/lower < √(64/63)`.'})}
{defbox('YMGap/PlaquetteTree.lean', ['plaquetteWeight', 'goldenCoupling'], 'The weight and the golden coupling')}
{CARD(['time_clustering_tree', 'time_clustering_golden', 'golden_plaquette_gap', 'golden_plaquette_gap_regulator',
       'GoldenTree.greens_function', 'GoldenTree.golden_gap', 'exists_infiniteVolume_limit', 'torusMean_sub_limit_le',
       'limit_has_gap'], 'Lean: PlaquetteTree, GoldenTree, InfiniteVolume, LimitGap',
      {'golden_plaquette_gap': 'For `|β| ≤ goldenCoupling`: the connected time correlators of a box observable converge along the even sides, and are the moments of a self-adjoint `T` with `‖T‖ ≤ φ⁻²`.',
       'limit_has_gap': 'For `63(e^{4|β|} − 1) < 1`: the limit correlators satisfy the Hankel gap inequality with that number.'})}
{doc_section('PlaquetteTree', 'What this is and is not', open_=True)}
<h3>The distance to the reference level</h3>
<p class="lede">The plan's sentence on the distance between the window of these theorems and the coupling at which
the submission's renormalisation group starts, read from PLAN.md when this page was written:</p>
<p class="quote">{V.inline(sentence_win)}</p>
<p class="lede">and the paragraph it closes, as written:</p>
<div class="card">{V.block(ref_par) if ref_par else '<p class="note">The paragraph was not found.</p>'}</div>
<div class="chart"><h4>One logarithmic axis of β</h4><div class="cap">The window of the strong-coupling theorems and the
golden coupling at the left; the reference coupling of every family their theorem delivers at the right (the two numbers
of PLAN.md's text, and its sharp threshold); nothing proved in this folder covers the band between.</div><div id="c4d"></div></div>
<div class="stats" id="st4d"></div>
{CARD(['ReferenceCoupling.final_bar_gt'], 'Lean: the reference coupling')}
{row_html(b4h, b4)}
</section>

<section id="cell">
<h2>5 · A plaquette as a cell: quaternion, octonion, Fano</h2>
<p class="lede">On the slice of the transfer kernel (time axis <span class="mono">a</span>) there are four axes, three of
them transverse, and three pairs of transverse axes: the three orientations of a spatial plaquette. That three is the
spin count <span class="mono">⌊7/2⌋</span> of the eight-dimensional cell of the thesis, and the axes are those three
planes and one line. Two plaquettes glued along a link have seven links. On seven points the Fano plane is
<span class="mono">fanoLine i = {{i, i+1, i+3}}</span> in <span class="mono">Fin 7</span>; with the shared link as the
centre <span class="mono">0</span>, the three lines through it pair the links of one plaquette with those of the other
(the mirror pairs), and of the two plaquettes' own triples exactly one is a line, for every choice. In the doubling
<span class="mono">𝕆 = ℍ ⊕ ℍℓ</span> three points are on a line exactly when their indices add to zero.</p>
<div class="open-note">In the file's words: "The counts are proved; the identification is Tom's proposal and is not a
theorem here." That a plaquette is the eight-dimensional cell is the proposal; the counts are below.</div>
{defbox('YMGap/PlaquetteCell.lean', ['fanoLine', 'mirror', 'choice', 'code'], 'The Fano plane and the doubling')}
<div class="controls"><span class="mono" style="font-size:13px;color:var(--muted)">choose from each mirror pair the link of the first plaquette:</span>
<button class="btn on" data-ch="0">1 (else 3)</button><button class="btn on" data-ch="1">2 (else 6)</button><button class="btn on" data-ch="2">4 (else 5)</button></div>
<div class="grid2">
<div class="chart"><h4>The Fano plane of fanoLine</h4><div class="cap">Laid out from the definition: the centre 0, the
mirror pairs on the three lines through it, and the triple <code>choice true true true</code> on the circle. Every line is
drawn from <code>fanoLine i</code>. Highlighted: the two triples of the chosen split; labels: the octonion unit of
<code>code</code>.</div><div id="c5a"></div></div>
<div class="chart"><h4>Two plaquettes glued on a link</h4><div class="cap">Seven links: the shared one (0) and the three
own links of each plaquette, in the split chosen above. The plaquette whose triple is a Fano line is marked.</div><div id="c5b"></div>
<div class="stats" id="st5"></div></div>
</div>
<div class="tbl" id="t5"></div>
{CARD([PC + 'card_pair_eq_spinCount', PC + 'card_axis_eq', PC + 'mpSpinCount_eight', PC + 'spatial_split',
       PC + 'card_union_two_plaquettes', PC + 'fanoLine_card', PC + 'lines_through', PC + 'two_points_one_line',
       PC + 'flags', PC + 'lines_through_centre', PC + 'lines_off_centre', PC + 'mirror_line_through',
       PC + 'one_of_two_plaquettes_is_a_line', PC + 'line_iff_sum', PC + 'code_centre', PC + 'code_mirror',
       PC + 'quaternion_is_line', PC + 'doubled_is_not_line', PC + 'doubled_product'], 'Lean: YMGap/PlaquetteCell.lean')}
{doc_section('PlaquetteCell', 'What the last statement says')}
</section>

<section id="e8">
<h2>6 · The E₈ side: quaternions, octonions, icosians</h2>
<p class="lede">Read <span class="mono">ℤ⁴</span> as the integer quaternions. Multiplying by <span class="mono">α</span>
of norm <span class="mono">q</span> multiplies every squared length by <span class="mono">q</span>, a similarity of scale
<span class="mono">√q</span>, and multiplying again by the conjugate gives the integer <span class="mono">q</span>: the
submission's scalar block <span class="mono">q · ℤ⁴</span> is two half-steps. There are
<span class="mono">8(q + 1)</span> integer quaternions of norm <span class="mono">q = 3, 5, 7</span>, the three
smallest block sides the submission allows. At norm two there are 24, the roots of <span class="mono">D₄</span>, in three
classes of eight, one for each way to split the four coordinates into two planes. The octonion product (eight squares)
has the same two identities in eight dimensions, and its seven imaginary units multiply along the Fano lines of
the plaquette cell. Norm two in the integer octonions is <span class="mono">24 + 24 + 8 · 8 = 112</span>. The icosian
step on <span class="mono">ℤ[φ]⁴</span> stretches one four-dimensional space by φ and shrinks the other by 1/φ, keeps
their product, and makes the <span class="mono">E₈</span> form satisfy a three-term recursion along the levels.</p>
<div class="open-note">What is not here, in <code>NormTwo.lean</code>'s own words: "<code>E₈</code> itself and its
<code>240 = 48 + 192</code>: the other <code>128</code> roots have half-integer coordinates, and <code>E8Block.lean</code>
has only the ambient rings. Barnes–Wall and any theta series." The series drawn below are counted in the browser; only
the bars marked as Lean are statements of this folder.</div>
<h3>The series: shell counts by norm</h3>
<div class="controls"><button class="btn on" data-ser="z4">ℤ⁴, the integer quaternions</button><button class="btn" data-ser="fcc">face-centred cubic (D₃)</button><button class="btn" data-ser="d4">D₄</button><button class="btn" data-ser="z8">ℤ⁸, the integer octonions</button><button class="btn" data-ser="e8">E₈ = D₈ ∪ (D₈ + ½)</button>
<div class="ctl"><label>shells shown: <b id="nsv"></b></label><input type="range" id="ns" min="3" max="10" step="1" value="8"></div></div>
<div class="chart"><h4 id="h6a"></h4><div class="cap" id="cap6a"></div><div id="c6a"></div>
<div class="legend"><span style="color:var(--c3)"><i></i>a statement of this folder's Lean (named in the tooltip)</span><span style="color:var(--c1)"><i></i>counted here in the browser; not a statement of this folder's Lean</span><span style="color:var(--c5)"><i></i>a classical formula, computed here; not a statement of this folder's Lean</span></div></div>
<p class="pic-note" id="note6a"></p>
{CARD(['NormTwo.count_zero', 'NormTwo.count_one', 'NormTwo.count_two', HB + 'count_three', HB + 'count_five',
       HB + 'count_seven', NT + 'three_classes', NT + 'class_planes', HF + 'shell_counts', HF + 'shell_quartic_sums',
       HF + 'cubic_hexagonal_cancel', NT + 'normSq_join', NT + 'norm_two_split', NT + 'count_oct_two'],
      'Lean: the counts (HalfBlock, NormTwo, HorizonFlip)',
      {HF + 'shell_counts': 'The face-centred cubic lattice (integer points of even coordinate sum, in three dimensions) has `12, 6, 24, 12` points at norms `2, 4, 6, 8`.',
       NT + 'count_oct_two': 'Stated as `24·1 + 1·24 + 8·8 = 48 + 64`, the count that `norm_two_split` makes of the norm-two integer octonions.',
       HF + 'cubic_hexagonal_cancel': 'The degree-four moments of the shells of 12, 6 and 12, on the unit sphere, add to zero.'})}
<h3>The half-step of norm two, drawn</h3>
<p class="lede">Multiplication by a quaternion of norm two maps the plane of <span class="mono">1</span> and its imaginary
unit to itself (<code>class_planes</code>). On that plane <span class="mono">1 + i</span> is a rotation by 45° and a
scaling by √2. Each image is computed with the quaternion product of <code>HalfBlock.mul</code>, coordinate by
coordinate, on the points of a window of the plane.</p>
<div class="controls"><button class="btn on" data-al="1">α = 1 + i</button><button class="btn" data-al="2">α = 1 + j</button><button class="btn" data-al="3">α = 1 + k</button>
<div class="ctl"><label>half-steps applied, <span class="mono">k</span> = <b id="kv"></b></label><input type="range" id="k" min="0" max="4" step="1" value="1"></div>
<button class="btn" id="back">then multiply by ᾱ</button></div>
<div class="grid2">
<div class="chart"><h4>The fine lattice and its image αᵏ ℤ²</h4><div class="cap">Small dots: the plane's points of
<span class="mono">ℤ⁴</span>. Large dots: their images. Arrows: the images of 1 and of the unit of α.</div><div id="c6b"></div></div>
<div class="chart"><h4>The icosian step along the levels</h4><div class="cap">For a point x of ℤ[φ]⁴ (buttons), the
<span class="mono">E₈</span> form <span class="mono">A(φⁿx)</span> and the two squared lengths <code>par</code>,
<code>perp</code> along the levels n, computed from <code>Ico.up</code> and <code>Ico.down</code>; logarithmic axis.</div><div id="c6c"></div>
<div class="controls" style="margin-top:6px"><button class="btn on" data-ico="0">x = (1, 0, 0, 0)</button><button class="btn" data-ico="1">x = (1 + φ, 1, 0, 0)</button><button class="btn" data-ico="2">x = (2, −φ, 1, φ)</button></div>
<div class="legend"><span style="color:var(--c1)"><i class="ln"></i>A(φⁿx)</span><span style="color:var(--c2)"><i class="ln"></i>par</span><span style="color:var(--c3)"><i class="ln"></i>perp</span></div></div>
</div>
<div class="stats" id="st6"></div>
{defbox('YMGap/HalfBlock.lean', ['mul', 'conj', 'normSq'], 'The quaternion product on ℤ⁴')}
{CARD([HB + 'normSq_mul', HB + 'conj_mul_mul', HB + 'halfBlock_transporter', HB + 'halfBlock_gauge',
       HB + 'two_halfBlocks', HB + 'two_halfBlocks_loop', HB + 'halfStep_transporter', HB + 'coarsePeriod_not_cubic',
       HB + 'straight_not_determined_two'], 'Lean: HalfBlock, HalfBlockKernel, HalfStep (the quaternion half-step)',
      {HB + 'straight_not_determined_two': 'The submission’s straight coarse link is not a function of two staircase half-steps: the staircase half-step cannot be composed into the submission’s step.'})}
{CARD([NT + 'unit_product', NT + 'unit_sq', NT + 'mul_ell', NT + 'first_plaquette_ofQ4', E8 + 'Oct.normSq_mul',
       E8 + 'Oct.conj_mul_mul', E8 + 'Oct.mul_conj_mul', E8 + 'ofQ4_mul', E8 + 'normSq_ofQ4', E8 + 'Ico.par_up',
       E8 + 'Ico.perp_up', E8 + 'Ico.N_up', E8 + 'Ico.N_eq_sq', E8 + 'Ico.three_term', E8 + 'Ico.A_up_mul_A_down',
       E8 + 'Ico.A_sq_le', E8 + 'Ico.conj_mul_mul'], 'Lean: NormTwo and E8Block (the octonion and the icosian steps)')}
{defbox('YMGap/E8Block.lean', ['A', 'up', 'down'], 'The icosian step')}
<h3>Where the E₈ Lean is</h3>
<p class="lede">Not in this folder. <code>E8Block.lean</code> names three files of rh-lean as its sources; they are
intake files there, read-only from here and not built in this folder. Their headers say what they prove:</p>
{rh_fold('oct', 'plans_2026-11-01/connect_groups/Octavians.lean')}
{rh_fold('fold', 'plans_2026-11-01/e8fold/E8Fold.lean')}
{rh_fold('ico', 'plans_2026-10-31/golden_icosian/IcosianGroup.lean')}
<p class="note">None of these names is in this folder's Lean reading, so none carries a status here.</p>
</section>

<section id="rung">
<h2>7 · The rung D = 8</h2>
<p class="lede">For the fold rung <span class="mono">D</span> the hole has <span class="mono">M = D/4</span>,
<span class="mono">a² = (D − 1)/4</span>, horizons <span class="mono">½</span> and <span class="mono">(D − 1)/2</span>. Its
outer ergosurface <span class="mono">M + √(M² − a² cos² θ)</span> reaches <span class="mono">(D − 1)/2</span> at the poles
and <span class="mono">D/2</span> at the equator: the ratio is <span class="mono">1 − 1/D</span>, the flattening
<span class="mono">1/D</span>. The square of the spin is <span class="mono">a²/M² = 4(D − 1)/D²</span>:
<span class="mono">7/16</span> at <span class="mono">D = 8</span>, <span class="mono">31/256</span> at
<span class="mono">D = 32</span>. The rest of the Kerr reading is on {page_link('kerr.html#rung', 'the Kerr page')}.</p>
<div class="controls"><div class="ctl"><label>rung <span class="mono">D</span> = <b id="dv"></b></label><input type="range" id="D" min="2" max="40" step="1" value="8"></div>
<button class="btn" data-d="8">D = 8</button><button class="btn" data-d="32">D = 32</button></div>
<div class="stats" id="st7"></div>
<div class="grid2">
<div class="chart"><h4>The outer ergosurface and the horizons, in units of the equator D/2</h4><div class="cap">Plain
polar coordinates, radius r(θ) at angle θ from the axis (not the Kerr page's coordinates). Dashed: D = 8 and D = 32.</div><div id="c7a"></div></div>
<div class="chart"><h4>Flattening and spin against the rung</h4><div class="cap">1/D and a²/M² = 4(D − 1)/D², the formulas
of <code>fold_flattening</code> and of <code>foldASq</code>/<code>foldMass</code>.</div><div id="c7b"></div>
<div class="legend"><span style="color:var(--c1)"><i class="ln"></i>flattening 1/D</span><span style="color:var(--c2)"><i class="ln"></i>a²/M²</span></div></div>
</div>
{defbox('YMGap/HorizonFlip.lean', ['foldMass', 'foldASq', 'foldErgoP'], 'The rung')}
{CARD([HF + 'foldErgoP_pole', HF + 'foldErgoP_equator', HF + 'fold_flattening', HF + 'flattening_values',
       HF + 'spin_values', HF + 'touch_lower', HF + 'fold_horizon'], 'Lean: YMGap/HorizonFlip.lean (the rung D)')}
</section>

<section id="not">
<h2>What is not here</h2>
<p class="lede">The modules drawn on this page say what they do not prove. Their words, as written.</p>
{doc_section('WilsonLoop', 'What is not here')}
{doc_section('LatticeLetter', 'What is not here')}
{doc_section('PlaquetteLetter', 'What is not here')}
{doc_section('PlaquetteDecay', 'What is not here')}
{doc_section('LetterFlip', 'What is not here')}
{doc_section('LetterCoupling', 'What is not here')}
{doc_section('RepLetter', 'What is not here')}
{doc_section('KineticSlice', 'What is not here')}
{doc_section('PlaquetteWeightClustering', 'What is not here')}
{doc_section('GoldenTree', 'What is not here')}
{doc_section('InfiniteVolume', 'What is not here')}
{doc_section('PlaquetteCell', 'What is not here')}
{doc_section('NormTwo', 'What is not here')}
{doc_section('HalfBlockKernel', 'What is not here')}
{doc_section('HalfStep', 'What is not here')}
{doc_section('E8Block', 'What is not here')}
<h3>The row Γ3 of the plan (as written): why flat ℤ⁴ is the difficulty</h3>
{row_html(g3h, g3)}
</section>
'''

    blob = {'window': window, 'bar': bar, 'sharp': sharp}

    script = r'''
const C = k => 'var(--c' + k + ')';
const stat = (b, s) => `<div class="stat"><b>${b}</b><span>${s}</span></div>`;
const PHI = (1 + Math.sqrt(5)) / 2;
function eqFrame(W, x0, x1, y0, y1, pad = 12){ const s = (W - 2 * pad) / (x1 - x0), Hh = s * (y1 - y0) + 2 * pad;
  return {W, H: Hh, s, X: v => pad + (v - x0) * s, Y: v => Hh - pad - (v - y0) * s}; }
const svgWrap = (F, s, aria) => `<svg class="pic" viewBox="0 0 ${F.W} ${F.H.toFixed(0)}" role="img" aria-label="${esc(aria)}">${s}</svg>`;
// the series of WilsonBessel.besselI: I_n(x) = Σ_k (x/2)^{2k+n} / (k! (k+n)!), summed term by term (term_succ)
function besselI(n, x){ let t = 1; for (let i = 1; i <= n; i++) t *= (x / 2) / i; let s = t;
  for (let k = 0; k < 2000; k++){ t *= (x / 2) * (x / 2) / ((k + 1) * (k + 1 + n)); s += t; if (t < s * 1e-17 && k > x) break; } return s; }
const ratioI = (m, n, x) => x === 0 ? (m === n ? 1 : 0) : besselI(m, x) / besselI(n, x);
// quadrature of the definition of the letter: ∫ ret · w / ∫ w, Haar on the class angle
function letterQuad(group, beta){ const N = 2000; let num = 0, den = 0;
  for (let k = 0; k <= N; k++){ const th = Math.PI * k / N, wq = (k === 0 || k === N) ? 0.5 : 1;
    const haar = group === 'u1' ? 1 : Math.sin(th) ** 2, w = Math.exp(-beta * (1 - Math.cos(th)));
    num += wq * haar * w * Math.cos(th); den += wq * haar * w; } return num / den; }
const letterU1 = b => ratioI(1, 0, b), letterSU2 = (b, j = 0.5) => ratioI(Math.round(2 * j + 1), 1, b);
function bisect(f, lo, hi){ for (let i = 0; i < 100; i++){ const m = (lo + hi) / 2; if (f(m) > 0) hi = m; else lo = m; } return (lo + hi) / 2; }

// ---------------------------------------------------------------- 1 · the law
let G1 = 'u1';
function drawLaw(){
  const b = +$('b1').value; $('b1v').textContent = fmt(b);
  const N = 720, dens = [], th0 = G1 === 'u1' ? -Math.PI : 0;
  let Z = 0; const f = th => (G1 === 'u1' ? 1 : Math.sin(th) ** 2) * Math.exp(-b * (1 - Math.cos(th)));
  for (let k = 0; k <= N; k++){ const th = th0 + (Math.PI - th0) * k / N; dens.push([th, f(th)]); Z += f(th) * (Math.PI - th0) / N * ((k === 0 || k === N) ? 0.5 : 1); }
  dens.forEach(p => p[1] /= Z);
  const pmax = Math.max(...dens.map(p => p[1]));
  // the plaquette, its four links, and the polar weight
  const F = eqFrame(560, -2.6, 2.6, -1.55, 1.55);
  let s = '';
  const sq = [[-2.35, -1.05], [-0.95, -1.05], [-0.95, 0.35], [-2.35, 0.35]];
  const lab = ['U(x,i)', 'U(x+eᵢ,j)', 'U(x+eⱼ,i)⁻¹', 'U(x,j)⁻¹'];
  for (let k = 0; k < 4; k++){ const a = sq[k], c = sq[(k + 1) % 4], mx = (a[0] + c[0]) / 2, my = (a[1] + c[1]) / 2;
    s += `<line x1="${F.X(a[0])}" y1="${F.Y(a[1])}" x2="${F.X(c[0])}" y2="${F.Y(c[1])}" stroke="${C(1)}" stroke-width="2.4"/>`;
    const dx = c[0] - a[0], dy = c[1] - a[1], L = Math.hypot(dx, dy), ux = dx / L, uy = dy / L, hx = mx + 0.08 * ux, hy = my + 0.08 * uy;
    s += `<path d="M${F.X(hx)},${F.Y(hy)}L${F.X(hx - 0.14 * ux + 0.07 * uy)},${F.Y(hy - 0.14 * uy - 0.07 * ux)}L${F.X(hx - 0.14 * ux - 0.07 * uy)},${F.Y(hy - 0.14 * uy + 0.07 * ux)}Z" fill="${C(1)}"/>`;
    const ox = k === 1 ? 0.12 : k === 3 ? -0.12 : 0, oy = k === 0 ? -0.2 : k === 2 ? 0.14 : 0;
    s += `<text x="${F.X(mx + ox)}" y="${F.Y(my + oy)}" text-anchor="${k === 1 ? 'start' : k === 3 ? 'end' : 'middle'}" class="ink">${lab[k]}</text>`; }
  s += `<text x="${F.X(-1.65)}" y="${F.Y(-0.38)}" text-anchor="middle">plaquette U x i j</text><text x="${F.X(-2.35)}" y="${F.Y(-1.05) + 14}" text-anchor="middle">x</text>`;
  const cx = 1.25, R0 = 0.62;
  s += `<circle cx="${F.X(cx)}" cy="${F.Y(0)}" r="${(R0 * F.s).toFixed(1)}" fill="none" stroke="var(--line)" stroke-width="1"/>`;
  const pts = []; const full = G1 === 'u1' ? dens : dens.concat(dens.slice().reverse().map(p => [-p[0], p[1]]));
  full.forEach(p => { const r = R0 * (1 + 0.85 * p[1] / pmax); pts.push([cx + r * Math.cos(p[0]), r * Math.sin(p[0])]); });
  s += `<path d="${pathOf(pts, F)}Z" fill="none" stroke="${C(2)}" stroke-width="2"/>`;
  s += `<circle cx="${F.X(cx + R0)}" cy="${F.Y(0)}" r="4" fill="${C(3)}"/><text x="${F.X(cx + R0) + 6}" y="${F.Y(0) + 14}">θ = 0, the identity</text><text x="${F.X(cx - R0) - 4}" y="${F.Y(0) + 4}" text-anchor="end">θ = π</text>`;
  $('c1a').innerHTML = svgWrap(F, s, 'A plaquette and the weight of its holonomy angle');
  plot($('c1b'), {x: {min: th0, max: Math.PI, label: 'holonomy angle θ' + (G1 === 'u1' ? '' : ' (class angle)')}, y: {min: 0, max: pmax * 1.08, label: 'density'},
    series: [{pts: dens, line: true, color: C(2)}], vlines: [{x: 0, label: 'identity', color: C(3)}]});
  let m1 = 0, m2 = 0; for (let k = 0; k <= N; k++){ const p = dens[k], wq = ((k === 0 || k === N) ? 0.5 : 1) * (Math.PI - th0) / N; m1 += wq * p[1] * Math.cos(p[0]); m2 += wq * p[1] * (1 - Math.cos(p[0])); }
  $('st1').innerHTML = stat(fmt(m1), '⟨cos θ⟩ of one plaquette factor') + stat(fmt(m2), '⟨1 − cos θ⟩: the mean energy of the term')
    + stat(fmt(G1 === 'u1' ? letterU1(b) : letterSU2(b)), G1 === 'u1' ? 'I₁(β)/I₀(β)' : 'I₂(β)/I₁(β)') + stat(b > 0 ? fmt(1 / Math.sqrt(b)) : '∞', '1/√β, the width at large β');
}

// ---------------------------------------------------------------- 2 · the letter
function drawLetter(){
  const b = +$('b2').value, j = +$('j').value, q = +$('q').value; $('b2v').textContent = fmt(b); $('jv').textContent = j === 0.5 ? '½' : (Number.isInteger(j) ? j : (2 * j) + '/2'); $('qv').textContent = fmt(q);
  const U = [], S = [], Sj = [], S4 = [], EU = [], ES = [];
  for (let x = 0; x <= 40.0001; x += 0.2){ const u = letterU1(x), s = letterSU2(x), sj = letterSU2(x, j); U.push([x, u]); S.push([x, s]); Sj.push([x, sj]); S4.push([x, s ** 4]);
    if (x > 0){ EU.push([x, -4 * Math.log(u)]); ES.push([x, -4 * Math.log(s)]); } }
  const target = Math.pow(q, -0.25), bqU = bisect(x => letterU1(x) - target, 0, 400), bqS = bisect(x => letterSU2(x) - target, 0, 400);
  plot($('c2a'), {x: {min: 0, max: 40, label: 'β (the Lean\'s normalisation: price = 1 − Re tr g / d)'}, y: {min: 0, max: 1.02, label: 'letter'},
    hlines: [{y: 1, label: 'letter → 1 as β → ∞', color: 'var(--muted)'}, {y: target, label: 'q^(−1/4)', color: C(5)}], vlines: [{x: b, label: 'β', color: 'var(--muted)'}],
    series: [{pts: U, line: true, color: C(1)}, {pts: S, line: true, color: C(2)}, {pts: Sj, line: true, color: C(4), dash: true}, {pts: S4, line: true, color: C(3)}],
    marks: [{x: bqU, y: target, label: 'β_q U(1)', color: C(1)}, {x: bqS, y: target, label: 'β_q SU(2)', color: C(2)}]});
  plot($('c2b'), {x: {min: 0.2, max: 40, log: true, label: 'β'}, y: {min: 0.02, max: 40, log: true, label: '−4 log letter, per time step'},
    series: [{pts: EU, line: true, color: C(1)}, {pts: ES, line: true, color: C(2)}], vlines: [{x: Math.max(0.2, b), label: 'β', color: 'var(--muted)'}],
    marks: [{x: bqS, y: Math.log(q), label: 'log q', color: C(5)}, {x: bqU, y: Math.log(q), label: '', color: C(5)}]});
  const lu = letterU1(b), ls = letterSU2(b), lj = letterSU2(b, j);
  $('st2').innerHTML = stat(fmt(lu, 6), 'U(1): I₁/I₀') + stat(fmt(letterQuad('u1', b), 6), 'U(1): the definition by quadrature')
    + stat(fmt(ls, 6), 'SU(2): I₂/I₁') + stat(fmt(letterQuad('su2', b), 6), 'SU(2): the definition by quadrature')
    + stat(fmt(lj, 5), 'SU(2) spin j: I₂ⱼ₊₁/I₁') + stat(fmt(ls ** 4, 5), 'letter⁴, one plaquette step (SU(2))')
    + stat(fmt((1 - ls) / 2, 5), 'flip fraction t₀ = (1 − letter)/2') + stat(b > 0 ? fmt(-4 * Math.log(ls), 5) : '∞', 'energy −4 log letter (SU(2))')
    + stat(fmt(bqU, 5) + ' , ' + fmt(bqS, 5), 'β_q for U(1), SU(2): letter⁴ = 1/q') + stat(fmt(1 - Math.exp(-2 * b) / (b === 0 ? 1 : Math.exp(-b) * besselI(1, b) * 2 / b), 5), 'Doeblin constant 1 − e^(−2β)/linkZ (SU(2), linkZ = 2e^(−β)I₁(β)/β by the Bessel formula)');
}

// ---------------------------------------------------------------- 3 · Bessel ratios
function drawBessel(){
  const x0 = +$('x').value; $('xv').textContent = fmt(x0);
  const series = [], cols = [1, 2, 3, 4, 5, 6];
  for (let n = 0; n <= 5; n++){ const r = [], bd = []; for (let x = 0; x <= 14.0001; x += 0.05){ r.push([x, ratioI(n + 1, n, x)]); bd.push([x, x / (2 * (n + 1))]); }
    series.push({pts: r, line: true, color: C(cols[n])}, {pts: bd, line: true, dash: true, w: 1.1, color: C(cols[n])}); }
  plot($('c3'), {w: 1100, h: 340, x: {min: 0, max: 14, label: 'x'}, y: {min: 0, max: 1.05, label: 'I_{n+1}(x) / I_n(x)'}, series,
    hlines: [{y: Math.sqrt(3) / 2, label: '√3/2: the Hecke factor at q = 3', color: 'var(--ink)'}], vlines: [{x: 2 * Math.sqrt(3), label: 'x = 2√3', color: 'var(--ink)'}, {x: x0, label: 'x', color: 'var(--muted)'}],
    marks: [{x: x0, y: ratioI(2, 1, x0), label: 'I₂/I₁', color: C(2)}]});
  $('lg3').innerHTML = [0, 1, 2, 3, 4, 5].map(n => `<span style="color:${C(cols[n])}"><i class="ln"></i>n = ${n}</span>`).join('');
  const r21 = ratioI(2, 1, x0);
  $('st3').innerHTML = stat(fmt(r21, 6), 'I₂(x)/I₁(x)') + stat(fmt(x0 / 4, 6), 'the bound x/4') + stat(fmt(Math.sqrt(3) / 2, 6), '√3/2')
    + stat(r21 <= Math.sqrt(3) / 2 ? 'within' : 'above', 'I₂/I₁ against √3/2 at this x') + stat(fmt(2 * Math.sqrt(3), 6), '2√3')
    + stat(fmt(besselI(3, x0) / besselI(0, x0), 5) + ' ≤ ' + fmt((x0 / 2) ** 3 / 6, 5), 'I₃/I₀ ≤ (x/2)³/3! (besselI_le)');
}

// ---------------------------------------------------------------- 4 · the cluster recursion
function plaqLinks(x, i, j){ const e = k => [0, 1, 2, 3].map(t => t === k ? 1 : 0), add = (a, b) => a.map((v, t) => v + b[t]);
  return [[x, i], [add(x, e(i)), j], [add(x, e(j)), i], [x, j]].map(l => l[0].join(',') + '|' + l[1]); }
const MEET = (() => { const c = plaqLinks([0, 0, 0, 0], 0, 1), out = [];
  for (let a = -1; a <= 1; a++) for (let b = -1; b <= 1; b++) for (let c2 = -1; c2 <= 1; c2++) for (let d = -1; d <= 1; d++)
    for (let i = 0; i < 4; i++) for (let j = i + 1; j < 4; j++){ const L = plaqLinks([a, b, c2, d], i, j); if (L.some(l => c.includes(l))) out.push({x: [a, b, c2, d], i, j}); }
  const through = []; for (let a = -1; a <= 1; a++) for (let b = -1; b <= 1; b++) for (let c2 = -1; c2 <= 1; c2++) for (let d = -1; d <= 1; d++)
    for (let i = 0; i < 4; i++) for (let j = i + 1; j < 4; j++){ if (plaqLinks([a, b, c2, d], i, j).includes('0,0,0,0|0')) through.push(1); }
  return {out, through: through.length}; })();
function drawPlaquettes(){
  const P = [[1, 0], [0, 1], [0.42, 0.3], [-0.36, 0.42]], pr = v => [v[0] * P[0][0] + v[1] * P[1][0] + v[2] * P[2][0] + v[3] * P[3][0], v[0] * P[0][1] + v[1] * P[1][1] + v[2] * P[2][1] + v[3] * P[3][1]];
  const F = eqFrame(560, -1.9, 2.5, -1.6, 2.3); let s = '';
  const items = MEET.out.map(p => { const e = k => [0, 1, 2, 3].map(t => t === k ? 1 : 0), add = (a, b) => a.map((v, t) => v + b[t]);
    const cs = [p.x, add(p.x, e(p.i)), add(add(p.x, e(p.i)), e(p.j)), add(p.x, e(p.j))].map(pr); const centre = p.x.every(v => v === 0) && p.i === 0 && p.j === 1;
    return {cs, centre, tip: `plaquette at (${p.x.join(', ')}), plane (${p.i}, ${p.j})`, depth: p.x[2] * 0.3 + p.x[3] * 0.4}; }).sort((a, b) => a.depth - b.depth);
  items.forEach(t => { if (t.centre) return; s += `<path d="${pathOf(t.cs, F)}Z" fill="${C(1)}" fill-opacity="0.07" stroke="${C(1)}" stroke-width="1.1" data-tip="${esc(t.tip)}"/>`; });
  items.filter(t => t.centre).forEach(t => { s += `<path d="${pathOf(t.cs, F)}Z" fill="var(--ink)" fill-opacity="0.35" stroke="var(--ink)" stroke-width="2.2" data-tip="${esc(t.tip + ': the given plaquette')}"/>`; });
  const ax = ['0', '1', '2', '3']; P.forEach((v, k) => { s += `<line x1="${F.X(-1.75)}" y1="${F.Y(-1.45)}" x2="${F.X(-1.75 + 0.35 * v[0])}" y2="${F.Y(-1.45 + 0.35 * v[1])}" stroke="var(--muted)" stroke-width="1.2"/><text x="${F.X(-1.75 + 0.42 * v[0])}" y="${F.Y(-1.45 + 0.42 * v[1]) + 4}" text-anchor="middle">${ax[k]}</text>`; });
  $('c4a').innerHTML = svgWrap(F, s, 'Plaquettes sharing a link with one plaquette');
  return MEET;
}
const W = b => 63 * (Math.exp(4 * Math.abs(b)) - 1);
const BSTAR = Math.log(1 + 1 / 63) / 4, GOLDW = 1 / (PHI * PHI), GOLDC = Math.log(1 + GOLDW / 63) / 4;
function drawCluster(){
  const b = +$('b4').value; $('b4v').textContent = fmt(b, 3);
  const pts = [], rate = []; for (let x = 0; x <= 0.0045; x += 0.00002){ pts.push([x, W(x)]); if (x > 0 && W(x) < 1) rate.push([x, -Math.log(W(x))]); }
  plot($('c4b'), {x: {min: 0, max: 0.0045, label: '|β|', fmt: v => v === 0 ? '0' : v.toExponential(0)}, y: {min: 0, max: 1.3, label: 'weight per step'}, xbands: [{x0: 0, x1: BSTAR, label: 'weight < 1'}],
    hlines: [{y: 1, label: '1', color: 'var(--open)'}, {y: GOLDW, label: 'φ⁻²', color: C(5)}], vlines: [{x: b, label: 'β', color: 'var(--muted)'}],
    series: [{pts, line: true, color: C(1)}], marks: [{x: BSTAR, y: 1, label: 'log(1 + 1/63)/4', color: 'var(--open)'}, {x: GOLDC, y: GOLDW, label: 'goldenCoupling', color: C(5)}, {x: b, y: W(b), label: '', color: C(1)}]});
  plot($('c4c'), {w: 1100, h: 300, x: {min: 0.00002, max: 0.0045, log: true, label: '|β|'}, y: {min: 0, max: 12, label: 'rate per lattice step'},
    series: [{pts: rate.filter(p => p[0] >= 0.00002), line: true, color: C(1)}], hlines: [{y: 2 * Math.log(PHI), label: '2 log φ', color: C(5)}],
    vlines: [{x: GOLDC, label: 'goldenCoupling', color: C(5)}, {x: BSTAR, label: 'weight = 1', color: 'var(--open)'}, {x: Math.max(b, 0.00002), label: 'β', color: 'var(--muted)'}]});
  const w = W(b), M = drawPlaquettes();
  $('st4').innerHTML = stat(M.through, 'plaquettes of ℤ⁴ through a link (counted here; card_through_le: ≤ 6)') + stat(M.out.length, 'plaquettes meeting the given one, itself included (counted here; card_meeting_le: ≤ 21)')
    + stat(fmt(w, 5), 'weight 63(e^(4β) − 1) at this β') + stat(w < 1 ? fmt(-Math.log(w), 5) : 'none', 'decay rate −log weight per step')
    + stat(fmt(BSTAR, 4), 'β where the weight is 1') + stat(fmt(GOLDC, 4), 'goldenCoupling = log(1 + φ⁻²/63)/4') + stat(fmt(2 * Math.log(PHI), 6), '2 log φ');
  // the distance
  const lo = 1e-4, hi = 1e7, vl = [{x: GOLDC, label: 'golden', color: C(5)}];
  if (D.window) vl.push({x: D.window, label: '|β| < ' + D.window + ' (PLAN.md)', color: C(3)});
  if (D.bar) vl.push({x: D.bar, label: 'bar > ' + fmt(D.bar) + ' (PLAN.md)', color: 'var(--open)'});
  if (D.sharp) vl.push({x: D.sharp, label: '', color: 'var(--open)'});
  plot($('c4d'), {w: 1100, h: 170, x: {min: lo, max: hi, log: true, label: 'β (logarithmic)'}, y: {min: 0, max: 1, label: '', ticks: []},
    xbands: D.window && D.bar ? [{x0: D.window, x1: D.bar, label: 'no theorem of this folder covers this band'}] : [], vlines: vl});
  $('st4d').innerHTML = (D.window ? stat(D.window, 'the window, read from PLAN.md') + stat(fmt(BSTAR, 4), 'log(1 + 1/63)/4, from the formula') : '')
    + (D.bar ? stat(fmt(D.bar), 'the reference coupling, read from PLAN.md') : '') + (D.sharp ? stat(fmt(D.sharp, 7), 'the sharp threshold, read from PLAN.md') : '')
    + (D.window && D.bar ? stat(fmt(D.bar / D.window, 3), 'their ratio') : '');
}

// ---------------------------------------------------------------- 5 · the cell
const fanoLine = i => [i % 7, (i + 1) % 7, (i + 3) % 7];
const mirror = [0, 3, 6, 1, 5, 4, 2];
const choice = (x, y, z) => [x ? 1 : 3, y ? 2 : 6, z ? 4 : 5];
const code = [[0, 0, 1], [1, 0, 0], [0, 1, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1], [0, 1, 1]];
const unitName = p => { const c = code[p], q = ['', 'i', 'j', 'k'][c[0] + 2 * c[1]]; return q === '' ? 'ℓ' : q + (c[2] ? 'ℓ' : ''); };
const isLine = T => [0, 1, 2, 3, 4, 5, 6].some(i => { const L = fanoLine(i); return T.every(t => L.includes(t)); });
let CH = [true, true, true];
function drawCell(){
  const circ = choice(true, true, true), verts = circ.map(m => mirror[m]);
  const Vp = {}; [[0, 1.0], [-0.866, -0.5], [0.866, -0.5]].forEach((p, k) => { Vp[verts[k]] = p; });
  circ.forEach((m, k) => { const others = verts.filter((_, t) => t !== k); Vp[m] = [(Vp[others[0]][0] + Vp[others[1]][0]) / 2, (Vp[others[0]][1] + Vp[others[1]][1]) / 2]; });
  Vp[0] = [0, 0];
  const F = eqFrame(560, -1.25, 1.25, -0.95, 1.25); let s = '';
  const A = choice(...CH), B = choice(...CH.map(v => !v)), lineA = isLine(A), lineB = isLine(B);
  for (let i = 0; i < 7; i++){ const L = fanoLine(i), p = L.map(t => Vp[t]);
    const col = (a, b, c) => Math.abs((b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])) < 1e-9;
    const hiA = L.every(t => A.includes(t)), hiB = L.every(t => B.includes(t)), st = hiA ? C(2) : hiB ? C(4) : 'var(--muted)', sw = hiA || hiB ? 3 : 1.3;
    const tipL = `fanoLine ${i} = {${L.join(', ')}}`;
    if (col(...p)){ const xs = p.slice().sort((a, b) => a[0] - b[0] || a[1] - b[1]); s += `<line x1="${F.X(xs[0][0])}" y1="${F.Y(xs[0][1])}" x2="${F.X(xs[2][0])}" y2="${F.Y(xs[2][1])}" stroke="${st}" stroke-width="${sw}" data-tip="${esc(tipL)}"/>`; }
    else s += `<circle cx="${F.X(0)}" cy="${F.Y(0)}" r="${(0.5 * F.s).toFixed(1)}" fill="none" stroke="${st}" stroke-width="${sw}" data-tip="${esc(tipL)}"/>`; }
  for (let pnt = 0; pnt < 7; pnt++){ const p = Vp[pnt], inA = A.includes(pnt), inB = B.includes(pnt), c = pnt === 0 ? 'var(--ink)' : inA ? C(2) : C(4);
    s += `<circle cx="${F.X(p[0])}" cy="${F.Y(p[1])}" r="9" fill="${c}" stroke="var(--panel)" stroke-width="1.5" data-tip="${esc('point ' + pnt + ', code ' + code[pnt].join('') + ': ' + unitName(pnt))}"/><text x="${F.X(p[0])}" y="${F.Y(p[1]) + 4}" text-anchor="middle" style="fill:var(--panel);font-weight:650">${pnt}</text>`;
    s += `<text x="${F.X(p[0]) + 12}" y="${F.Y(p[1]) - 9}" class="ink">${unitName(pnt)}</text>`; }
  $('c5a').innerHTML = svgWrap(F, s, 'The Fano plane');
  // two plaquettes glued along a link
  const G = eqFrame(560, -2.3, 2.3, -1.25, 1.35); let t = '';
  const sqA = [[0, -1], [0, 1], [-2, 1], [-2, -1]], sqB = [[0, -1], [0, 1], [2, 1], [2, -1]];
  const seg = (a, b, c, lab, tip) => { t += `<line x1="${G.X(a[0])}" y1="${G.Y(a[1])}" x2="${G.X(b[0])}" y2="${G.Y(b[1])}" stroke="${c}" stroke-width="3" data-tip="${esc(tip)}"/>`;
    const mx = (a[0] + b[0]) / 2, my = (a[1] + b[1]) / 2; t += `<circle cx="${G.X(mx)}" cy="${G.Y(my)}" r="11" fill="var(--panel)" stroke="${c}" stroke-width="1.5"/><text x="${G.X(mx)}" y="${G.Y(my) + 4}" text-anchor="middle" class="ink">${lab}</text>`; };
  seg(sqA[0], sqA[1], 'var(--ink)', '0', 'the shared link: ℓ');
  [[sqA[1], sqA[2]], [sqA[2], sqA[3]], [sqA[3], sqA[0]]].forEach((e, k) => seg(e[0], e[1], C(2), A[k], 'first plaquette: link ' + A[k] + ' = ' + unitName(A[k])));
  [[sqB[1], sqB[2]], [sqB[2], sqB[3]], [sqB[3], sqB[0]]].forEach((e, k) => seg(e[0], e[1], C(4), B[k], 'second plaquette: link ' + B[k] + ' = ' + unitName(B[k])));
  t += `<text x="${G.X(-1)}" y="${G.Y(0) + 4}" text-anchor="middle" style="fill:${C(2)}">{${A.join(', ')}}${lineA ? ': a Fano line' : ''}</text><text x="${G.X(1)}" y="${G.Y(0) + 4}" text-anchor="middle" style="fill:${C(4)}">{${B.join(', ')}}${lineB ? ': a Fano line' : ''}</text>`;
  $('c5b').innerHTML = svgWrap(G, t, 'Two plaquettes glued on a link');
  const xorZero = T => T.reduce((acc, p) => acc.map((v, k) => v ^ code[p][k]), [0, 0, 0]).every(v => v === 0);
  $('st5').innerHTML = stat(new Set([0].concat(A, B)).size, 'links of the two plaquettes') + stat((lineA ? 1 : 0) + (lineB ? 1 : 0), 'of the two triples, Fano lines')
    + stat(A.map(unitName).join(' ') + ' | ' + B.map(unitName).join(' '), 'the units of the two triples');
  let rows = '<table><thead><tr><th>line i</th><th>fanoLine i</th><th>units (code)</th><th>through the centre 0</th><th>codes add to zero</th></tr></thead><tbody>';
  for (let i = 0; i < 7; i++){ const L = fanoLine(i); rows += `<tr><td class="n">${i}</td><td class="n">{${L.join(', ')}}</td><td class="n">${L.map(unitName).join(', ')}</td><td>${L.includes(0) ? 'yes: a mirror pair' : 'no'}</td><td>${xorZero(L) ? 'yes' : 'no'}</td></tr>`; }
  let triples = 0, sums = 0; for (let p = 0; p < 7; p++) for (let q = p + 1; q < 7; q++) for (let r = q + 1; r < 7; r++){ if (isLine([p, q, r])) triples++; if (xorZero([p, q, r])) sums++; }
  rows += `</tbody></table><p class="note" style="padding:0 12px 8px">Computed here from the definitions: of the 35 triples of points, ${triples} are lines and ${sums} have codes adding to zero; the two sets agree (line_iff_sum states it).</p>`;
  $('t5').innerHTML = rows;
}

// ---------------------------------------------------------------- 6 · the series
// counts of integer vectors by squared length, by dynamic programming over the coordinates
function countDP(dim, vals, scale, mod, maxN){ const top = maxN * scale; let dp = new Map(); dp.set('0|0', 1);
  for (let c = 0; c < dim; c++){ const nd = new Map(); dp.forEach((cnt, key) => { const [n, r] = key.split('|').map(Number);
      vals.forEach(v => { const n2 = n + v * v; if (n2 > top) return; const k2 = n2 + '|' + (((r + v) % mod) + mod) % mod; nd.set(k2, (nd.get(k2) || 0) + cnt); }); }); dp = nd; }
  const out = new Array(maxN + 1).fill(0); dp.forEach((cnt, key) => { const [n, r] = key.split('|').map(Number); if (r === 0 && n % scale === 0) out[n / scale] += cnt; }); return out; }
const rng = k => { const a = []; for (let v = -k; v <= k; v++) a.push(v); return a; };
const sigma = (n, k) => { let s = 0; for (let d = 1; d <= n; d++) if (n % d === 0) s += Math.pow(d, k); return s; };
let SER = 'z4';
function drawSeries(){
  const ns = +$('ns').value; $('nsv').textContent = ns;
  const cats = [], lean = {}; let head = '', cap = '', note = '';
  if (SER === 'z4'){
    const r = countDP(4, rng(Math.ceil(Math.sqrt(ns))), 1, 1, ns);
    Object.assign(lean, {0: 'NormTwo.count_zero: 1', 1: 'NormTwo.count_one: 8', 2: 'NormTwo.count_two: 24', 3: 'HalfBlock.count_three: 32', 5: 'HalfBlock.count_five: 48', 7: 'HalfBlock.count_seven: 64'});
    for (let n = 1; n <= ns; n++){ const odd = n % 2 === 1, m = n; let o = m; while (o % 2 === 0) o /= 2; const jac = odd ? 8 * sigma(n, 1) : 24 * sigma(o, 1);
      cats.push({label: 'n = ' + n, bars: [{v: r[n], color: lean[n] ? C(3) : C(1), tip: lean[n] ? 'a statement of this folder: ' + lean[n] : 'counted in the browser: ' + r[n]}, {v: jac, color: C(5), tip: odd ? '8σ(n), Jacobi (classical)' : '24σ(odd part of n), Jacobi (classical)'}]}); }
    head = 'ℤ⁴: integer quaternions of norm n'; cap = 'Left bar of each pair: the count (green where this folder\'s Lean states it); right bar: Jacobi\'s four-square formula, 8σ(n) for odd n and 24σ(odd part) for even n.';
    note = 'At n = 3, 5, 7 the Lean states 8(q + 1) = 32, 48, 64: the degree q + 1 of T_q times the eight units. At n = 2 the 24 are the roots of D₄ (three classes of eight, three_classes). The formula is classical and not a statement of this folder.';
  } else if (SER === 'fcc'){
    const r = countDP(3, rng(Math.ceil(Math.sqrt(2 * ns))), 1, 2, 2 * ns);
    Object.assign(lean, {2: 'HorizonFlip.shell_counts: 12', 4: 'HorizonFlip.shell_counts: 6', 6: 'HorizonFlip.shell_counts: 24', 8: 'HorizonFlip.shell_counts: 12'});
    for (let n = 2; n <= 2 * ns; n += 2) cats.push({label: 'N = ' + n + '\nr = √' + (n / 2), bars: [{v: r[n], color: lean[n] ? C(3) : C(1), tip: lean[n] ? 'a statement of this folder: ' + lean[n] : 'counted in the browser: ' + r[n]}]});
    head = 'The face-centred cubic lattice D₃: points of even coordinate sum, by norm N'; cap = 'The Lean\'s norm N = x² + y² + z², radius √(N/2) in units of the nearest neighbour.';
    note = 'The first four shells, 12, 6, 24, 12, are HorizonFlip.shell_counts (a kernel decision). The further shells are counted here.';
  } else if (SER === 'd4'){
    const r = countDP(4, rng(Math.ceil(Math.sqrt(2 * ns))), 1, 2, 2 * ns);
    for (let n = 2; n <= 2 * ns; n += 2) cats.push({label: 'N = ' + n, bars: [{v: r[n], color: n === 2 ? C(3) : C(1), tip: n === 2 ? 'a statement of this folder: NormTwo.count_two: 24 (every quaternion of norm 2 has even coordinate sum)' : 'counted in the browser: ' + r[n]}]});
    head = 'D₄: integer quaternions of even coordinate sum, by norm N'; cap = 'The 24 of norm 2 are the roots of D₄, the integer quaternions of norm two.';
    note = 'Only the first shell is a statement of this folder (count_two counts all integer quaternions of norm two; all of them have even coordinate sum). The rest is counted here.';
  } else if (SER === 'z8'){
    const r = countDP(8, rng(Math.ceil(Math.sqrt(ns))), 1, 1, ns), r4 = countDP(4, rng(Math.ceil(Math.sqrt(ns))), 1, 1, ns);
    for (let n = 1; n <= ns; n++){ let jac = 0; for (let d = 1; d <= n; d++) if (n % d === 0) jac += ((n + d) % 2 === 0 ? 1 : -1) * d * d * d; jac *= 16;
      const bars = [{v: r[n], color: C(1), tip: 'counted in the browser: ' + r[n]}, {v: jac, color: C(5), tip: '16 Σ (−1)^(n+d) d³, Jacobi (classical)'}];
      if (n === 2){ const inHalf = 2 * r4[2] * r4[0], each = r4[1] * r4[1]; bars.push({v: inHalf, color: C(3), tip: 'NormTwo.count_oct_two: 24 + 24 = 48 inside one quaternion half'}, {v: each, color: C(3), tip: 'NormTwo.count_oct_two: 8 · 8 = 64 with a unit in each half'}); }
      cats.push({label: 'n = ' + n, bars}); }
    head = 'ℤ⁸: integer octonions of norm n'; cap = 'Count; Jacobi\'s eight-square formula; at n = 2 the split of count_oct_two, 48 + 64.';
    note = 'The Lean states the norm-two split 24 + 24 + 8 · 8 = 48 + 64 (count_oct_two, with norm_two_split); the enumeration of ℤ⁸ and the formula are the browser\'s.';
  } else {
    const kk = Math.floor(Math.sqrt(4 * 2 * ns)), ev = [], od = []; for (let v = -kk; v <= kk; v++) (Math.abs(v) % 2 === 0 ? ev : od).push(v);
    const a = countDP(8, ev, 4, 4, 2 * ns), b = countDP(8, od, 4, 4, 2 * ns);
    for (let n = 1; n <= ns; n++){ const N = 2 * n; cats.push({label: 'N = ' + N, bars: [{v: a[N] + b[N], color: C(1), tip: 'counted in the browser: ' + a[N] + ' integer + ' + b[N] + ' half-integer'}, {v: 240 * sigma(n, 3), color: C(5), tip: '240 σ₃(n), classical'}]}); }
    head = 'E₈ = D₈ ∪ (D₈ + ½(1, …, 1)), by norm N = 2n'; cap = 'Count (integer and half-integer points of even coordinate sum); 240 σ₃(n).';
    note = 'Not a statement of this folder\'s Lean: NormTwo.lean says that E₈ itself, its 240 = 48 + 192 and any theta series are not here. Computed here in the browser. The rh-lean file Octavians.lean states 240 unit octavians (its header, below).';
  }
  const vmax = Math.max(...cats.flatMap(c => c.bars.map(b => b.v)));
  $('h6a').textContent = head; $('cap6a').textContent = cap; $('note6a').textContent = note;
  bars($('c6a'), {w: 1100, h: 330, y: {log: true, min: 1, max: vmax * 3, label: 'points on the shell'}, cats, b: 58});
}
let AL = 1, KK = 1, BACK = false;
// HalfBlock.mul, as written
const qmul = (a, x) => [a[0] * x[0] - a[1] * x[1] - a[2] * x[2] - a[3] * x[3], a[0] * x[1] + a[1] * x[0] + a[2] * x[3] - a[3] * x[2],
  a[0] * x[2] - a[1] * x[3] + a[2] * x[0] + a[3] * x[1], a[0] * x[3] + a[1] * x[2] - a[2] * x[1] + a[3] * x[0]];
const qconj = a => [a[0], -a[1], -a[2], -a[3]], qn = a => a.reduce((s, v) => s + v * v, 0);
let ICO = 0;
const ICOS = [[[1, 0], [0, 0], [0, 0], [0, 0]], [[1, 1], [1, 0], [0, 0], [0, 0]], [[2, 0], [0, -1], [1, 0], [0, 1]]];
function drawHalf(){
  $('kv').textContent = KK;
  const alpha = [1, 0, 0, 0]; alpha[AL] = 1; const plane = p => [p[0], p[AL]];
  const R = 4, F = eqFrame(560, -6.2, 6.2, -6.2, 6.2); let s = '';
  for (let v = -6; v <= 6; v++){ s += `<line class="gridl" x1="${F.X(v)}" y1="${F.Y(-6.2)}" x2="${F.X(v)}" y2="${F.Y(6.2)}"/><line class="gridl" x1="${F.X(-6.2)}" y1="${F.Y(v)}" x2="${F.X(6.2)}" y2="${F.Y(v)}"/>`; }
  const img = x => { let y = x; for (let t = 0; t < KK; t++) y = qmul(alpha, y); if (BACK) y = qmul(qconj(alpha), y); return y; };
  let off = 0;
  for (let a = -6; a <= 6; a++) for (let b = -6; b <= 6; b++){ s += `<circle cx="${F.X(a)}" cy="${F.Y(b)}" r="1.6" fill="var(--muted)"/>`; }
  for (let a = -R; a <= R; a++) for (let b = -R; b <= R; b++){ const x = [0, 0, 0, 0]; x[0] = a; x[AL] = b; const y = img(x);
    off += y.reduce((acc, v, t) => acc + ((t === 0 || t === AL) ? 0 : Math.abs(v)), 0); const p = plane(y);
    if (Math.abs(p[0]) <= 6.2 && Math.abs(p[1]) <= 6.2) s += `<circle cx="${F.X(p[0])}" cy="${F.Y(p[1])}" r="4.2" fill="${C(1)}" fill-opacity="0.75" data-tip="${esc('image of (' + a + ', ' + b + ') = (' + p[0] + ', ' + p[1] + ')')}"/>`; }
  const e0 = [1, 0, 0, 0], eu = [0, 0, 0, 0]; eu[AL] = 1;
  [[e0, C(2)], [eu, C(3)]].forEach(([e, c]) => { const p = plane(img(e)); s += `<line x1="${F.X(0)}" y1="${F.Y(0)}" x2="${F.X(p[0])}" y2="${F.Y(p[1])}" stroke="${c}" stroke-width="2.6"/><circle cx="${F.X(p[0])}" cy="${F.Y(p[1])}" r="5" fill="${c}"/>`; });
  const un = ['1', 'i', 'j', 'k'][AL];
  s += `<text x="${F.X(6.0)}" y="${F.Y(0) - 6}" text-anchor="end">1</text><text x="${F.X(0) + 6}" y="${F.Y(6.0)}">${un}</text>`;
  $('c6b').innerHTML = svgWrap(F, s, 'The half-step of norm two');
  const p0 = plane(img(e0)), ang = Math.atan2(p0[1], p0[0]) * 180 / Math.PI, len = Math.hypot(p0[0], p0[1]);
  // the icosian step along the levels: up (a, b) ↦ (b, a + b), down (a, b) ↦ (b − a, a), per coordinate
  const up = x => x.map(([a, b]) => [b, a + b]), down = x => x.map(([a, b]) => [b - a, a]);
  const Af = x => x.reduce((s2, [a, b]) => s2 + a * a + b * b, 0), par = x => x.reduce((s2, [a, b]) => s2 + (a + b * PHI) ** 2, 0), perp = x => x.reduce((s2, [a, b]) => s2 + (a + b * (1 - PHI)) ** 2, 0);
  const x0 = ICOS[ICO], As = [], Ps = [], Qs = []; let tt = '';
  const lev = n => { let y = x0; if (n > 0) for (let t = 0; t < n; t++) y = up(y); else for (let t = 0; t < -n; t++) y = down(y); return y; };
  let maxdef = 0, minN = Infinity, maxN = -Infinity;
  for (let n = -6; n <= 6; n++){ const y = lev(n); As.push([n, Af(y)]); Ps.push([n, par(y)]); Qs.push([n, perp(y)]);
    const t3 = Af(up(y)) + Af(down(y)) - 3 * Af(y); maxdef = Math.max(maxdef, Math.abs(t3));
    const Nn = Af(up(y)) * Af(down(y)) - Af(y) ** 2; minN = Math.min(minN, Nn); maxN = Math.max(maxN, Nn); }
  const ymax = Math.max(...As.map(p => p[1]), ...Ps.map(p => p[1]), ...Qs.map(p => p[1])), ymin = Math.min(...As.map(p => p[1]), ...Ps.map(p => p[1]), ...Qs.map(p => p[1]));
  plot($('c6c'), {x: {min: -6, max: 6, label: 'level n'}, y: {min: Math.max(1e-8, ymin / 2), max: ymax * 2, log: true, label: 'squared length'},
    series: [{pts: As, line: true, color: C(1), r: 3}, {pts: Ps, line: true, color: C(2), r: 0}, {pts: Qs, line: true, color: C(3), r: 0}]});
  $('st6').innerHTML = stat(fmt(ang, 4) + '°', 'angle of the image of 1') + stat(fmt(len, 5), 'its length (√2)ᵏ') + stat(qn(alpha), 'N(α)')
    + stat(off, 'off-plane coordinates of the images (class_planes: 0)') + stat(BACK ? 'ᾱ αᵏ' : 'αᵏ', 'the map drawn')
    + stat(maxdef, 'max |A(φx) + A(φ⁻¹x) − 3A(x)| over the levels (three_term: 0)') + stat(minN === maxN ? String(minN) : minN + ' … ' + maxN, 'A(φx)A(φ⁻¹x) − A(x)² (A_up_mul_A_down: N(x), the same at every level)');
}

// ---------------------------------------------------------------- 7 · the rung
function drawRung(){
  const Dd = +$('D').value; $('dv').textContent = Dd;
  const shape = D => { const M = D / 4, a2 = (D - 1) / 4, pts = []; for (let k = 0; k <= 360; k++){ const th = 2 * Math.PI * k / 360, r = (M + Math.sqrt(Math.max(0, M * M - a2 * Math.cos(th) ** 2))) / (D / 2); pts.push([r * Math.sin(th), r * Math.cos(th)]); } return pts; };
  const circ = r => { const p = []; for (let k = 0; k <= 120; k++){ const th = 2 * Math.PI * k / 120; p.push([r * Math.sin(th), r * Math.cos(th)]); } return p; };
  const F = eqFrame(560, -1.15, 1.15, -1.15, 1.15); let s = `<line class="axis" x1="${F.X(-1.15)}" y1="${F.Y(0)}" x2="${F.X(1.15)}" y2="${F.Y(0)}"/><line class="axis" x1="${F.X(0)}" y1="${F.Y(-1.15)}" x2="${F.X(0)}" y2="${F.Y(1.15)}"/>`;
  [8, 32].forEach((D, k) => { s += `<path d="${pathOf(shape(D), F)}Z" fill="none" stroke="${C(k ? 6 : 4)}" stroke-width="1.2" stroke-dasharray="5 4"/>`; });
  s += `<path d="${pathOf(shape(Dd), F)}Z" fill="none" stroke="${C(5)}" stroke-width="2.4"/>`;
  s += `<path d="${pathOf(circ((Dd - 1) / Dd), F)}Z" fill="none" stroke="${C(1)}" stroke-width="2"/><path d="${pathOf(circ(1 / Dd), F)}Z" fill="none" stroke="${C(2)}" stroke-width="2"/>`;
  s += `<text x="${F.X(0) + 6}" y="${F.Y(1.08)}">pole</text><text x="${F.X(1.1)}" y="${F.Y(0) - 6}" text-anchor="end">equator</text><text x="${F.X(0.05)}" y="${F.Y(-0.45)}" style="fill:${C(4)}">D = 8</text><text x="${F.X(0.05)}" y="${F.Y(-0.6)}" style="fill:${C(6)}">D = 32</text>`;
  $('c7a').innerHTML = svgWrap(F, s, 'The outer ergosurface of the rung');
  const fl = [], sp = []; for (let D = 2; D <= 40.001; D += 0.25){ fl.push([D, 1 / D]); sp.push([D, 4 * (D - 1) / (D * D)]); }
  plot($('c7b'), {x: {min: 2, max: 40, label: 'rung D'}, y: {min: 0, max: 1.02, label: ''}, series: [{pts: fl, line: true, color: C(1)}, {pts: sp, line: true, color: C(2)}],
    vlines: [{x: 8, label: 'D = 8', color: 'var(--muted)'}, {x: 32, label: 'D = 32', color: 'var(--muted)'}],
    marks: [{x: Dd, y: 1 / Dd, label: fmt(1 / Dd, 3), color: C(1)}, {x: Dd, y: 4 * (Dd - 1) / (Dd * Dd), label: fmt(4 * (Dd - 1) / (Dd * Dd), 3), color: C(2)}]});
  const M = Dd / 4, a2 = (Dd - 1) / 4, pole = M + Math.sqrt(M * M - a2), eq = 2 * M;
  $('st7').innerHTML = stat(fmt(M), 'M = D/4') + stat(fmt(a2), 'a² = (D − 1)/4') + stat(fmt(pole) + ' / ' + fmt(eq), 'ergosurface at pole / equator')
    + stat(fmt(pole / eq, 6), 'ratio, 1 − 1/D = ' + fmt(1 - 1 / Dd, 6)) + stat(fmt(1 / Dd, 6), 'flattening 1/D') + stat(fmt(a2 / (M * M), 6), 'a²/M² = 4(D − 1)/D²')
    + stat(fmt(Math.log(Dd - 1) / 2, 5), 'touching angle ½ log(D − 1)');
}

// ---------------------------------------------------------------- wiring
const pick = (attr, cb) => document.querySelectorAll('[data-' + attr + ']').forEach(b => b.addEventListener('click', () => {
  document.querySelectorAll('[data-' + attr + ']').forEach(o => o.classList.remove('on')); b.classList.add('on'); cb(b.dataset[attr]); }));
pick('g1', v => { G1 = v; drawLaw(); });
$('b1').addEventListener('input', drawLaw);
['b2', 'j', 'q'].forEach(id => $(id).addEventListener('input', drawLetter));
$('x').addEventListener('input', drawBessel);
$('b4').addEventListener('input', drawCluster);
document.querySelectorAll('[data-ch]').forEach(b => b.addEventListener('click', () => { const k = +b.dataset.ch; CH[k] = !CH[k]; b.classList.toggle('on', CH[k]); drawCell(); }));
pick('ser', v => { SER = v; drawSeries(); });
$('ns').addEventListener('input', drawSeries);
pick('al', v => { AL = +v; drawHalf(); });
$('k').addEventListener('input', () => { KK = +$('k').value; drawHalf(); });
$('back').addEventListener('click', () => { BACK = !BACK; $('back').classList.toggle('on', BACK); drawHalf(); });
pick('ico', v => { ICO = +v; drawHalf(); });
$('D').addEventListener('input', drawRung);
document.querySelectorAll('[data-d]').forEach(b => b.addEventListener('click', () => { $('D').value = b.dataset.d; drawRung(); }));
drawLaw(); drawLetter(); drawBessel(); drawCluster(); drawCell(); drawSeries(); drawHalf(); drawRung();
'''
    anchors = [('law', '1 · The law'), ('letter', '2 · The letter'), ('bessel', '3 · Bessel'), ('cluster', '4 · Strong coupling'),
               ('cell', '5 · The cell'), ('e8', '6 · E₈ side'), ('rung', '7 · The rung D'), ('not', 'What is not here')]
    foot = V.footer('The pictures are computed in the browser (float64, or exact integer counts) from the formulas of the '
                    'Lean statements and definitions named beside them: pictures, not receipts and not statuses. Where '
                    'the browser computes what this folder\'s Lean does not state, the page says so beside it.')
    V.write('plaquette.html', V.page('plaquette.html', 'ym_gap · plaquette action and E₈', anchors, body, foot, blob, script))
    bad = sorted({n for n in USED if V.resolve(n) is None})
    print(f'{len(set(USED))} Lean names on the page; not in the reading: {", ".join(bad) or "none"}')
    print(f'read from PLAN.md: window {window}, reference coupling {bar}, sharp threshold {sharp}')


if __name__ == '__main__':
    main()
