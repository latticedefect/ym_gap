#!/usr/bin/env python3
"""scripts/sheetview.py — write dag/viewer/sheet.html: the area law in three dimensions.

Tom, 2026-11-22: "and we have the surface area?", then "can I get a 3d model of this". The page draws, as solid
models that turn under the mouse, the objects the area-law work of 2026-11-18 and 2026-11-19 is about, each from the
definition or the statement that names it:

1. The torus, the 't Hooft sheet and a Wilson loop: the twisted plaquettes of `FluxSectors.sheetTwist` (the plane
   (i, time), the time step from −1 to 0, the corner at xᵢ = s), the vortex they carry, and the rectangle `R × T` of
   `TomboulisYaffe.wilsonRect` at the corner 0, with `n = 2^p R = 2^{q'} T` as `KanazawaEndgame.tomboulis_yaffe` asks.
2. The chessboard: the doublings of `WilsonDoubling.chessboard` (time first, then space, the order of its proof),
   copy by copy, until the rectangle fills the plane; then the bound of `tomboulis_yaffe` and the join
   `WilsonAreaLaw.familyWilsonArea_of_vortexArea`, on model numbers chosen with sliders.
3. The start: the torus of side `2n₀` as sixteen tori of side `n₀` (`StiffnessDoor.doublingDefect`,
   `FamilyOwnStart`), the cube form of their positivity (`Z2Gauge.defect_nonneg`), and the start's bound on the vortex
   (`FluxCost.vortexDeficit_le`).
4. Where it fails: at `SO(3) × ℤ/2` the defect stays above `(29/16) log 2` (`TwoComponent.doublingDefect₂_ge`), so
   `FamilyOwnStart` is false (`TwoComponent.not_ownStart`); the count of flat `ℤ/2` fields (`Z2Torus.card_flat`) read
   as the constant the record names.

Three of the four axes are drawn; the fourth (`k`) is not, and the page says so wherever it matters. Every picture is
computed in the browser (float64) from the formula of a named Lean statement, or is a model with slider values and
is called that: a picture, not a receipt and not a status. Every status is read from Lean's output through
scripts/viewlib.py. A definition that is not a statement (`sheetTwist`, `vortexDeficit`, `doublingDefect`,
`card_flat`'s set) is shown as its source text, read from the file when this script runs.
Run from the ym_gap folder with /usr/bin/python3 (standard library only)."""
import html
import re

import viewlib as V

MODS = ['FluxSectors', 'TomboulisYaffe', 'WilsonDoubling', 'KanazawaEndgame', 'WilsonAreaLaw', 'VortexDecay',
        'FluxCost', 'SplitDoor', 'StiffnessDoor', 'Z2Gauge', 'FlatCode', 'TwoComponent', 'SO3Defect']

CANVAS = ('<canvas id="{id}" style="display:block;width:100%;touch-action:none;cursor:grab;border-radius:8px" '
          'role="img" aria-label="{label}"></canvas>')


def src_def(module, name):
    """The docstring and the definition of `name` in YMGap/<module>.lean, as written (up to the next blank line)."""
    with open(V.P('YMGap', module + '.lean'), encoding='utf-8') as f:
        text = f.read()
    m = re.search(r'(/--(?:(?!-/).)*?-/\s*\n)?((?:noncomputable )?def ' + re.escape(name) + r'\b.*?)(?:\n\s*\n)',
                  text, re.S)
    if not m:
        return f'<p class="note">No definition <code>{html.escape(name)}</code> in YMGap/{module}.lean.</p>'
    return (f'<div class="card lean"><div class="ctx"><code>{html.escape(name)}</code> '
            f'<span class="note">a definition of <code>YMGap/{module}.lean</code>, as written there</span>'
            f'<pre class="cc">{html.escape((m.group(1) or "") + m.group(2))}</pre></div></div>')


def doc_part(module, starts):
    for d in V.module_doc(module):
        if d['plain'].startswith(starts):
            return f'<details class="wr"><summary><code>YMGap/{module}.lean</code>: {d["h"]}</summary>{d["html"]}</details>'
    return f'<p class="note">No section "{V.inline(starts)}" in the docstring of YMGap/{module}.lean.</p>'


def stmt_list(items):
    return ('<div class="card lean">' + ''.join(
        f'<div class="ctx">{V.stmt(n)}' + (f'<div class="say">{V.inline(s)}</div>' if s else '') + '</div>'
        for n, s in items) + '</div>')


def main():
    L = V.lean()
    thms = [n for m in MODS for n in L['by_module'].get('YMGap.' + m, [])]
    n_proved = sum(1 for n in thms if V.status_of(n)[1] == 'proved')
    n_sorry = sum(1 for n in thms if V.status_of(n)[1] in ('the sorry', 'from the sorry'))
    absent = [m for m in MODS if not L['by_module'].get('YMGap.' + m)]
    names = []          # every Lean name put on the page, for the check below

    def S(n, label=None):
        names.append(n)
        return V.stmt(n, label)

    def card(ns, title=None, say=None):
        names.extend(ns)
        return V.lean_card(ns, title, say)

    def slist(items):
        names.extend(n for n, _ in items)
        return stmt_list(items)

    body = []
    # ------------------------------------------------------------------------------------------------ 0 · the chain
    body.append(f'''<section id="top">
<h2>The area law, in three dimensions</h2>
<p class="lede">The area-law work of 2026-11-18 is about one quantity, the <b>mean vortex deficit</b>
<code>Φ = (1/q) Σ_k (1 − Z_twisted(z^k)/Z)</code>: how much it costs to push a centre twist through a sheet of the torus. If
<code>Φ</code> falls like <code>e^(−ρL²)</code> with the cross-section (the vortex area law, {S('VortexDecay.VortexArea')}), every Wilson loop
falls like <code>e^(−ρ·area)</code> ({S('WilsonAreaLaw.familyWilsonArea_of_vortexArea')}). That is proved. The vortex area law itself is not
proved. The doors from this side to the terminal ask a start, and at <code>SO(3) × ℤ/2</code> the start is false. The four models below
are the objects of those statements, drawn from their definitions: drag a model to turn it. Nothing here proves the gap.</p>
<div class="stats"><div class="stat"><b>{len(MODS)}</b><span>modules drawn on this page</span></div>
<div class="stat"><b>{len(thms)}</b><span>their theorems in the reading</span></div>
<div class="stat"><b>{n_proved}</b><span>of them proved</span></div>
<div class="stat"><b>{n_sorry}</b><span>of them the sorry or from it</span></div>
<div class="stat"><b>{len(absent)}</b><span>modules with no theorem in the reading</span></div></div>
<div class="chart"><h4>The chain, with each status as Lean's output has it</h4>
<div class="cap">The open inputs, what they give, and the theorems whose conclusion is the negation of an input.</div>
{slist([
    ('VortexDecay.VortexArea', 'open: `Φ ≤ K e^(−ρL²)` along the family, on its own torus and its double, every sheet.'),
    ('WilsonAreaLaw.familyWilsonArea_of_vortexArea', 'proved: the vortex area law gives the area law for Wilson loops, the same `ρ`.'),
    ('WilsonAreaLaw.FamilyWilsonArea', 'what it gives: `|⟨W(R × T)⟩| ≤ K′ e^(−σ (aR)(aT))` eventually.'),
    ('VortexDecay.FamilyCentreHalves', 'the input of the door through the vortex: `VortexArea` and `NoFluxDecay` for every simple group.'),
    ('VortexDecay.jointExistenceWithGap_of_halves', 'the door.'),
    ('VortexDecay.splitStart_of_halves', 'the halves give the split start.'),
    ('SO3Defect.not_familySplitStart', 'the split start is false.'),
    ('ownStart_iff_splitStart', 'the split start is the start.'),
    ('TwoComponent.not_ownStart', 'the start is false: at `SO(3) × ℤ/2`.'),
    ('jointExistenceWithGap_of_ownStart', 'the door through the start.'),
])}
<p class="note">By the two theorems <code>splitStart_of_halves</code> and <code>not_familySplitStart</code>, <code>FamilyCentreHalves</code> is false as
well. The reading has no theorem whose conclusion is that negation, so this page does not mark it; the one-line composition was checked
with Lean on 2026-11-22 (standard axioms only). The routes map of these statements is on <a href="area.html">the area page</a>; the
sectors that take the start's constant out are on <a href="sectors.html">line A's start</a>.</p></div>
</section>''')

    # --------------------------------------------------------------------------------- 1 · the torus and its sheet
    body.append(f'''<section id="sheet">
<h2>1 · The torus, the 't Hooft sheet, and a loop</h2>
<p class="lede">The lattice is a torus of side <code>n</code> in four axes: the box below has its opposite faces glued, and the fourth axis
<code>k</code> is not drawn (every picture is repeated along it). The <b>'t Hooft sheet</b> is a set of plaquettes: those of the plane (i, time)
at the time step from <code>−1</code> to <code>0</code> whose corner has <code>xᵢ = s</code>. They carry the central element <code>z</code>
(<code>z⁻¹</code> the other way round). There is one at each value of <code>xⱼ</code> and of <code>x_k</code>, so <code>n²</code> of them,
a column of <code>n</code> here: the cross-section. The line drawn through their centres is the vortex they carry (in four axes it runs along
<code>j</code> and <code>k</code>). The criterion asks <code>Φ ≤ K e^(−ρL²)</code>, "decay with the cross-section" in the words of
<code>VortexDecay</code>: "the vortex free energy grows like <code>ρL²</code>". A Wilson loop is the rectangle
<code>R × T</code> in the plane (i, time) at the corner <code>0</code>; <code>tomboulis_yaffe</code> asks <code>n = 2^p R = 2^q′ T</code>
with <code>q′ ≥ 1</code>.</p>
<div class="controls"><div class="ctl"><label>side n <b id="an-v"></b></label><input type="range" id="an" min="0" max="2" step="1" value="1"></div>
<div class="ctl"><label>sheet at xᵢ = s <b id="as-v"></b></label><input type="range" id="as" min="0" max="7" step="1" value="3"></div>
<div class="ctl"><label>R = n / 2^p, p <b id="ap-v"></b></label><input type="range" id="ap" min="0" max="2" step="1" value="1"></div>
<div class="ctl"><label>T = n / 2^q′, q′ <b id="aq-v"></b></label><input type="range" id="aq" min="1" max="3" step="1" value="1"></div>
<button class="btn on" id="a-vort">vortex</button><button class="btn on" id="a-loop">loop</button><button class="btn" id="a-grid">lattice</button></div>
<div class="chart"><h4>The model</h4><div class="cap">Orange: the twisted plaquettes (one at each xⱼ). Purple: the vortex through their centres, closing round
the torus. Blue: the loop <code>R × T</code> and the plaquettes it encloses. The torus's time step from <code>−1</code> to <code>0</code> is drawn as the
top layer of the box, from <code>n − 1</code> to <code>n</code>. Drag to turn.</div>
{CANVAS.format(id='cv-sheet', label='The torus with the twisted plaquettes, the vortex and a Wilson loop, in three of its four axes')}
<div class="stats" id="st-sheet"></div></div>
<div class="grid2">{src_def('FluxSectors', 'sheetTwist')}{src_def('TomboulisYaffe', 'vortexDeficit')}</div>
{card(['VortexDecay.VortexArea'], 'The open input on this sheet')}
{doc_part('VortexDecay', 'What is here')}
</section>''')

    # ------------------------------------------------------------------------------------------- 2 · the chessboard
    body.append(f'''<section id="chess">
<h2>2 · The chessboard: reflections fill the plane</h2>
<p class="lede">Reflection positivity in a plane of the lattice gives a Schwarz inequality, and it doubles a loop: the loop and its mirror
image together are bounded by the loop of twice the size, <code>|⟨W(R × T)⟩|² ≤ |⟨W(R × 2T)⟩|</code>. Doubling in time <code>q</code> times and then
in space <code>p</code> times (the order of the proof of {S('WilsonDoubling.chessboard')}) fills the plane with <code>2^(p+q)</code> copies, each
the mirror image of its neighbour. Taking the root gives "the chessboard estimate as an area law", {S('WilsonDoubling.chessboard_rpow')},
<code>|⟨W(R × T)⟩| ≤ |⟨W(n × n)⟩|^(RT/n²)</code>. The Tomboulis–Yaffe chain stops one time step short, at the half-filled plane
<code>n × n/2</code>, where the vortex enters: {S('KanazawaEndgame.tomboulis_yaffe')} bounds the loop by the vortex deficit to the same power.</p>
<div class="controls"><div class="ctl"><label>side n <b id="bn-v"></b></label><input type="range" id="bn" min="0" max="2" step="1" value="1"></div>
<div class="ctl"><label>p (R = n/2^p) <b id="bp-v"></b></label><input type="range" id="bp" min="0" max="3" step="1" value="2"></div>
<div class="ctl"><label>q (T = n/2^q) <b id="bq-v"></b></label><input type="range" id="bq" min="0" max="3" step="1" value="2"></div>
<div class="ctl"><label>doublings done <b id="bk-v"></b></label><input type="range" id="bk" min="0" max="6" step="1" value="0"></div></div>
<div class="chart"><h4>The model</h4><div class="cap">The plane (i, time) of the torus, standing up. Dark blue: the loop. Each copy is shaded by the parity of
its reflections (a mirror image runs the other way round). The pale wall is the mirror of the last doubling. Drag to turn.</div>
{CANVAS.format(id='cv-chess', label='The doublings of a Wilson rectangle by reflections, in the plane of the loop')}
<div class="stats" id="st-chess"></div></div>
<h3>The bound, on model numbers</h3>
<p class="lede">With the vortex deficit <code>Φ</code> a number chosen below, <code>tomboulis_yaffe</code> gives
<code>|⟨W(R × T)⟩| ≤ ((d²)^e + 1) Φ^e</code>, <code>e = RT/n²</code>. If <code>Φ ≤ K e^(−ρ(an)²)</code> (the vortex area law, a model here), then
<code>Φ^e ≤ K^e e^(−ρ(aR)(aT))</code>: an area law for the loop in physical units with the same <code>ρ</code>, and
{S('WilsonAreaLaw.familyWilsonArea_of_vortexArea')} takes <code>K′ = (d + 1) max(1, K)</code> using <code>e ≤ 1/2</code>. The chart shows the
bound for every rectangle the theorem allows at this side, against its physical area.</p>
<div class="controls"><div class="ctl"><label>dimension d of the representation <b id="cd-v"></b></label><input type="range" id="cd" min="2" max="5" step="1" value="2"></div>
<div class="ctl"><label>physical side L = a n <b id="cL-v"></b></label><input type="range" id="cL" min="0.5" max="4" step="0.05" value="2"></div>
<div class="ctl"><label>ρ (model) <b id="cr-v"></b></label><input type="range" id="cr" min="0.1" max="3" step="0.05" value="1"></div>
<div class="ctl"><label>K (model) <b id="cK-v"></b></label><input type="range" id="cK" min="0.1" max="10" step="0.1" value="1"></div></div>
<div class="chart"><h4>The Tomboulis–Yaffe bound against the area</h4><div class="cap">Points: <code>((d²)^e + 1)(K e^(−ρL²))^e</code> for each
<code>R = n/2^p</code>, <code>T = n/2^q′</code>, <code>q′ ≥ 1</code>, at the side <code>n</code> above. Line: <code>K′ e^(−ρ·area)</code>,
<code>K′ = (d + 1) max(1, K)</code>. A straight line on this log scale is an area law. A picture of the formulas, not a run.</div>
<div id="pl-area"></div><div class="stats" id="st-area"></div></div>
{card(['WilsonDoubling.chessboard_rpow', 'KanazawaEndgame.tomboulis_yaffe', 'WilsonAreaLaw.familyWilsonArea_of_vortexArea'], 'The statements drawn')}
{doc_part('WilsonAreaLaw', 'What it does not do')}
</section>''')

    # ------------------------------------------------------------------------------------------------- 3 · the start
    body.append(f'''<section id="start">
<h2>3 · The start: a torus and its double</h2>
<p class="lede">The torus of side <code>2n₀</code> is sixteen tori of side <code>n₀</code> glued face to face: two along each of the four axes,
<code>2⁴ = 16</code>. Drawn in three axes that is two blocks of eight, one for each half of the fourth axis <code>k</code>. The <b>doubling
defect</b> is <code>D = log Z(n₀) − log Z(2n₀)/16</code>; it is <code>0</code> exactly when <code>Z(2n₀) = Z(n₀)¹⁶</code>, the value for sixteen
tori that do not touch. Their positivity, in cube form, gives <code>D ≥ 0</code> for every gauge group ({S('Z2Gauge.defect_nonneg')}). Line A's
start, {S('FamilyOwnStart')}, asks <code>D ≤ c e^(−Δ a n₀)</code> along the family for every <code>c > 0</code>. The start bounds the vortex:
{S('FluxCost.vortexDeficit_le')}, <code>Φ(n) ≤ 2 D(n)</code> on every torus and every sheet, so the start gives the vortex deficit at the start
cubes ({S('familyVortexStart_of_ownStart')}) with a linear rate, and with it the decay of the loops there ({S('wilson_le_doublingDefect')}, {S('wilson_at_start_of_ownStart')}).</p>
<div class="controls"><div class="ctl"><label>pull the sixteen apart <b id="dx-v"></b></label><input type="range" id="dx" min="0" max="1" step="0.01" value="0.35"></div>
<div class="ctl"><label>n₀ <b id="dn-v"></b></label><input type="range" id="dn" min="1" max="4" step="1" value="2"></div></div>
<div class="chart"><h4>The model</h4><div class="cap">Orange: the torus of side <code>n₀</code>. Blue: the other fifteen. Left block: <code>x_k ∈ [0, n₀)</code>;
right block: <code>x_k ∈ [n₀, 2n₀)</code>; in the lattice they are glued along <code>k</code> too. At <code>0</code> the sixteen form the torus of side
<code>2n₀</code>. Drag to turn.</div>
{CANVAS.format(id='cv-start', label='The torus of side 2n0 as sixteen tori of side n0, in two blocks of eight')}
<div class="stats" id="st-start"></div></div>
{src_def('StiffnessDoor', 'doublingDefect')}
{card(['FamilyOwnStart', 'FluxCost.vortexDeficit_le'], 'The start and what it gives')}
</section>''')

    # --------------------------------------------------------------------------------------- 4 · where it fails
    body.append(f'''<section id="fails">
<h2>4 · Where the start fails: <code>SO(3) × ℤ/2</code></h2>
<p class="lede">Their <code>GaugeGroup</code> asks simplicity of the Lie algebra only, so it admits <code>SO(3) × ℤ/2</code>, a group with two
components. Its partition function is that of <code>SO(3) ⊕ 1₄</code> times that of <code>ℤ/2</code> ({S('TwoComponent.partition_eq₂')}), and
the <code>ℤ/2</code> part is deconfined at their couplings. For <code>β ≥ 30</code> the doubling defect stays above <code>(29/16) log 2</code> on
every torus ({S('TwoComponent.doublingDefect₂_ge')}, through {S('Z2Gauge.z2_defect_ge')}). Their family's coupling is above
<code>3.25·10⁵</code>, so the start, which asks the defect to go to <code>0</code>, is false: {S('TwoComponent.not_ownStart')}. The constant
counts flat fields: there are exactly <code>2^(n⁴+3)</code> flat <code>ℤ/2</code> fields on the torus of side <code>n</code>
({S('Z2Torus.card_flat')}), and <code>log</code> of that count at <code>n</code>, minus <code>1/16</code> of it at <code>2n</code>, is
<code>(45/16) log 2 = (15/16) log 8</code> whatever <code>n</code> is: the record's "the doubling defect keeps the constant (15/16) log 8".
That is a reading of the count, not the proof's bound, which is the smaller <code>(29/16) log 2</code>.</p>
<div class="controls"><div class="ctl"><label>c (the start's prefactor) <b id="ec-v"></b></label><input type="range" id="ec" min="0.5" max="20" step="0.1" value="5"></div>
<div class="ctl"><label>Δ (the start's rate) <b id="ed-v"></b></label><input type="range" id="ed" min="0.05" max="3" step="0.01" value="0.6"></div>
<div class="ctl"><label>side n for the count <b id="en-v"></b></label><input type="range" id="en" min="1" max="12" step="1" value="4"></div></div>
<div class="chart"><h4>What the start asks, against what the defect is</h4><div class="cap">Curve: the start's demand <code>c e^(−ΔL)</code>
(model <code>c</code>, <code>Δ</code>), <code>L = a n₀</code> the physical side. Red: the proved floor <code>(29/16) log 2</code>. Dashed: the count's
constant <code>(15/16) log 8</code>. Past the crossing the demand is below the floor, and the physical side grows without bound along the family.</div>
<div id="pl-fail"></div><div class="stats" id="st-fail"></div></div>
{card(['TwoComponent.doublingDefect₂_ge', 'Z2Torus.card_flat', 'TwoComponent.not_ownStart'], 'The statements drawn')}
{doc_part('TwoComponent', 'What it means')}
</section>''')

    # -------------------------------------------------------------------------------------------- what is not here
    nots = ''.join(doc_part(m, s) for m, s in [('VortexDecay', 'What it does not do'),
                                                 ('TomboulisYaffe', 'What is not here'),
                                                 ('WilsonDoubling', 'What is not here'),
                                                 ('FluxSectors', 'What is not here'),
                                                 ('FluxCost', 'What is not here')])
    body.append(f'''<section id="not">
<h2>What is not here</h2>
<p class="lede">The vortex area law <code>VortexArea</code> is not proved, here or (by the record's search) in the literature at the family's
coupling. Neither is <code>NoFluxDecay</code>. The pictures are in three of four axes. The loops of the area law have sides <code>n/2^p</code>,
<code>n/2^q′</code> in the plane of the vortex, not every rectangle. The terminal <code>JointExistenceWithGap</code> is proved only from a
<code>sorry</code>. The modules' own words:</p>
{nots}
</section>''')

    unresolved = sorted({n for n in names if V.resolve(n) is None})
    print(f'{len(set(names))} Lean names on the page; not in the reading: {", ".join(unresolved) or "none"}')
    anchors = [('top', 'The chain'), ('sheet', '1 · Sheet'), ('chess', '2 · Chessboard'), ('start', '3 · Start'),
               ('fails', '4 · Where it fails'), ('not', 'Not here')]
    foot = V.footer('The models and charts are computed in the browser (float64) from the definitions and formulas of the '
                    'Lean statements named beside them, with model numbers chosen by sliders where a statement has '
                    'none: pictures, not receipts and not statuses.')
    V.write('sheet.html', V.page('sheet.html', 'ym_gap · the area law in 3D', anchors, '\n'.join(body), foot, {}, SCRIPT))


SCRIPT = r'''
const stat = (v, l) => `<div class="stat"><b>${esc(v)}</b><span>${esc(l)}</span></div>`;
// ------------------------------------------------------------------ a small canvas renderer (as scripts/sectorsview.py): flat faces, lines, points, labels, in painter's order
const cssRGB = name => { const v = getComputedStyle(document.documentElement).getPropertyValue(name).trim(), m = /^#([0-9a-f]{6})$/i.exec(v); if (!m) return [128, 128, 128]; const n = parseInt(m[1], 16); return [n >> 16, (n >> 8) & 255, n & 255]; };
const mix = (a, b, t) => a.map((x, i) => x + (b[i] - x) * t);
const rgba = (c, a) => `rgba(${Math.round(c[0])},${Math.round(c[1])},${Math.round(c[2])},${a})`;
const RGB = k => cssRGB('--c' + k);
function scene(canvas, o){
  const S = {az: o.az, el: o.el, scale: o.scale, ratio: o.ratio || 0.8};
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
    const list = items.map(it => { const q = it.p.length && typeof it.p[0] === 'number' ? [tr(it.p)] : it.p.map(tr); return {it, q, d: q.reduce((s, v) => s + v[2], 0) / q.length + (it.t === 'x' ? -9 : 0) + (it.z || 0)}; });
    list.sort((a, b) => b.d - a.d);
    for (const {it, q} of list){
      if (it.t === 'f'){
        const a = q[0], b = q[1], c = q[2], ux = b[0] - a[0], uy = b[1] - a[1], uz = b[2] - a[2], vx = c[0] - a[0], vy = c[1] - a[1], vz = c[2] - a[2];
        const nx = uy * vz - uz * vy, ny = uz * vx - ux * vz, nz = ux * vy - uy * vx, nn = Math.hypot(nx, ny, nz) || 1;
        const sh = 0.42 + 0.58 * Math.abs((nx * Lx + ny * Ly + nz * Lz) / nn), col = mix(panel, it.c, 0.25 + 0.75 * sh);
        g.beginPath(); q.forEach((v, i) => { const s = px(v); if (i) g.lineTo(s[0], s[1]); else g.moveTo(s[0], s[1]); }); g.closePath();
        g.fillStyle = rgba(col, it.a === undefined ? 1 : it.a); g.fill();
        if (it.e){ g.strokeStyle = rgba(mix(it.c, edge, 0.45), it.e); g.lineWidth = it.w || 0.8; g.stroke(); }
      } else if (it.t === 'l'){
        const s0 = px(q[0]), s1 = px(q[1]); g.beginPath(); g.moveTo(s0[0], s0[1]); g.lineTo(s1[0], s1[1]); g.setLineDash(it.dash || []); g.strokeStyle = rgba(it.c, it.a === undefined ? 1 : it.a); g.lineWidth = it.w || 1; g.lineCap = 'round'; g.stroke(); g.setLineDash([]);
      } else if (it.t === 'x'){ const s0 = px(q[0]); g.font = (it.size || 12) + 'px ' + getComputedStyle(document.body).fontFamily; g.fillStyle = rgba(it.c, 1); g.textAlign = 'center'; g.fillText(it.s, s0[0], s0[1]);
      } else { const s0 = px(q[0]); g.beginPath(); g.arc(s0[0], s0[1], it.r || 4, 0, 6.2832); g.fillStyle = rgba(it.c, 1); g.fill(); g.strokeStyle = rgba(panel, 0.9); g.lineWidth = 1; g.stroke(); }
    }
  };
  return S;
}
// a square or any planar quadrilateral as two flat triangles
const quad = (P, c, a, e) => [{t: 'f', p: [P[0], P[1], P[2]], c, a}, {t: 'f', p: [P[0], P[2], P[3]], c, a}].concat(e ? [0, 1, 2, 3].map(i => ({t: 'l', p: [P[i], P[(i + 1) % 4]], c: mix(c, cssRGB('--ink'), 0.4), a: e, w: 0.8})) : []);
// a box [x0,x1]×[y0,y1]×[z0,z1] as six faces
const box = (lo, hi, c, a, e) => { const [x0, y0, z0] = lo, [x1, y1, z1] = hi, V = (x, y, z) => [x, y, z]; let out = [];
  [[V(x0, y0, z0), V(x1, y0, z0), V(x1, y1, z0), V(x0, y1, z0)], [V(x0, y0, z1), V(x1, y0, z1), V(x1, y1, z1), V(x0, y1, z1)],
   [V(x0, y0, z0), V(x1, y0, z0), V(x1, y0, z1), V(x0, y0, z1)], [V(x0, y1, z0), V(x1, y1, z0), V(x1, y1, z1), V(x0, y1, z1)],
   [V(x0, y0, z0), V(x0, y1, z0), V(x0, y1, z1), V(x0, y0, z1)], [V(x1, y0, z0), V(x1, y1, z0), V(x1, y1, z1), V(x1, y0, z1)]].forEach(f => { out = out.concat(quad(f, c, a, e)); });
  return out; };
const wire = (lo, hi, c, a, w, dash) => { const [x0, y0, z0] = lo, [x1, y1, z1] = hi, P = [[x0, y0, z0], [x1, y0, z0], [x1, y1, z0], [x0, y1, z0], [x0, y0, z1], [x1, y0, z1], [x1, y1, z1], [x0, y1, z1]];
  return [[0, 1], [1, 2], [2, 3], [3, 0], [4, 5], [5, 6], [6, 7], [7, 4], [0, 4], [1, 5], [2, 6], [3, 7]].map(([i, j]) => ({t: 'l', p: [P[i], P[j]], c, a, w: w || 1, dash})); };
const SIDES = [4, 8, 16], lg2 = n => Math.round(Math.log2(n));
// the three drawn axes, as extensions of the box's edges from its corner 0, each labelled at its tip, so the labels stay on their edges as the model turns
const axes3 = (n, P, ink) => { const e = n * 0.16, out = [];
  [['i', [1, 0, 0]], ['j', [0, 1, 0]], ['time', [0, 0, 1]]].forEach(([nm, d]) => {
    out.push({t: 'l', p: [P(d.map(x => x * n)), P(d.map(x => x * (n + e)))], c: ink, w: 1.4});
    out.push({t: 'x', p: P(d.map(x => x * (n + e * 1.5))), s: nm, c: ink, size: 13}); });
  return out; };
const toggle = (id, cb) => { const b = $(id); b.addEventListener('click', () => { b.classList.toggle('on'); cb(); }); return () => b.classList.contains('on'); };

// ---------------------------------------------------------------------------------------------- 1 · the torus and its sheet
const S_A = scene($('cv-sheet'), {az: -0.75, el: 0.42, scale: 1.95});
const A_vort = toggle('a-vort', () => drawSheet()), A_loop = toggle('a-loop', () => drawSheet()), A_grid = toggle('a-grid', () => drawSheet());
function drawSheet(){
  const n = SIDES[+$('an').value], sEl = $('as'); sEl.max = n - 1; if (+sEl.value > n - 1) sEl.value = n - 1;
  const s = +sEl.value, pEl = $('ap'), qEl = $('aq'); pEl.max = lg2(n); qEl.max = lg2(n); if (+pEl.value > lg2(n)) pEl.value = lg2(n); if (+qEl.value > lg2(n)) qEl.value = lg2(n);
  const p = +pEl.value, q = +qEl.value, R = n / 2 ** p, T = n / 2 ** q;
  $('an-v').textContent = n; $('as-v').textContent = s; $('ap-v').textContent = p + '  (R = ' + R + ')'; $('aq-v').textContent = q + '  (T = ' + T + ')';
  const u = 2 / n, P = v => [v[0] * u - 1, v[1] * u - 1, v[2] * u - 1];   // lattice point -> drawing, the box is [-1, 1]^3; axes (i, j, time)
  const ink = cssRGB('--ink'), mut = cssRGB('--muted'), items = [];
  wire([0, 0, 0], [n, n, n], mut, 0.7, 1).forEach(l => { l.p = l.p.map(P); items.push(l); });
  if (A_grid()){ for (let a = 0; a <= n; a++){ items.push({t: 'l', p: [P([a, 0, 0]), P([a, 0, n])], c: mut, a: 0.28, w: 0.7}); items.push({t: 'l', p: [P([0, 0, a]), P([n, 0, a])], c: mut, a: 0.28, w: 0.7}); }
    for (let a = 0; a <= n; a += Math.max(1, n / 4)) for (let b = 0; b <= n; b += Math.max(1, n / 4)) items.push({t: 'l', p: [P([a, 0, b]), P([a, n, b])], c: mut, a: 0.18, w: 0.6}); }
  // the twisted plaquettes: plane (i, time), time step from -1 to 0 (drawn n-1 .. n), corner x_i = s, one at each x_j
  const orange = RGB(2), purple = RGB(4), blue = RGB(1);
  for (let j = 0; j < n; j++) quad([P([s, j, n - 1]), P([s + 1, j, n - 1]), P([s + 1, j, n]), P([s, j, n])], orange, 0.88, 0.9).forEach(x => items.push(x));
  if (A_vort()){ for (let j = 0; j < n; j++) items.push({t: 'l', p: [P([s + 0.5, j - 0.5 < 0 ? 0 : j - 0.5, n - 0.5]), P([s + 0.5, j + 0.5 > n ? n : j + 0.5, n - 0.5])], c: purple, w: 3.2, z: -0.02});
    for (let j = 0; j < n; j++) items.push({t: 'p', p: P([s + 0.5, j, n - 0.5]), c: purple, r: 3});
    items.push({t: 'x', p: P([s + 0.5, n + 0.9, n - 0.5]), s: 'vortex', c: purple, size: 12}); }
  if (A_loop()){ quad([P([0, 0, 0]), P([R, 0, 0]), P([R, 0, T]), P([0, 0, T])], blue, 0.22).forEach(x => items.push(x));
    if (R * T <= 64) for (let a = 0; a < R; a++) for (let b = 0; b < T; b++) quad([P([a, 0, b]), P([a + 1, 0, b]), P([a + 1, 0, b + 1]), P([a, 0, b + 1])], blue, 0.0, 0.35).forEach(x => items.push(x));
    [[0, 0], [R, 0], [R, T], [0, T]].forEach((c0, k) => { const c1 = [[R, 0], [R, T], [0, T], [0, 0]][k]; items.push({t: 'l', p: [P([c0[0], 0, c0[1]]), P([c1[0], 0, c1[1]])], c: blue, w: 3.4, z: -0.03}); });
    items.push({t: 'p', p: P([0, 0, 0]), c: blue, r: 4}); items.push({t: 'x', p: P([R / 2, -0.9, T + 0.7]), s: 'W(' + R + ' × ' + T + ')', c: blue, size: 12}); }
  axes3(n, P, ink).forEach(x => items.push(x));
  S_A.render(items);
  const e = R * T / (n * n);
  $('st-sheet').innerHTML = stat(n + ' × ' + n + ' × ' + n + ' × ' + n, 'the torus (k not drawn)') + stat(String(n * n), 'twisted plaquettes, n per column × n along k') + stat(R + ' × ' + T, 'the loop R × T')
    + stat(String(R * T), 'plaquettes it encloses') + stat('2^−' + (p + q) + ' = ' + fmt(e), 'e = RT/n², the power in the bound') + stat(q >= 1 ? 'yes' : 'no', 'q′ ≥ 1, as tomboulis_yaffe asks');
}
S_A.redraw = drawSheet;
['an', 'as', 'ap', 'aq'].forEach(id => $(id).addEventListener('input', drawSheet));

// ---------------------------------------------------------------------------------------------- 2 · the chessboard
const S_B = scene($('cv-chess'), {az: -0.35, el: 0.22, scale: 1.75});
function chessState(){
  const n = SIDES[+$('bn').value], m = lg2(n), pEl = $('bp'), qEl = $('bq'), kEl = $('bk');
  pEl.max = m; qEl.max = m; if (+pEl.value > m) pEl.value = m; if (+qEl.value > m) qEl.value = m;
  let p = +pEl.value, q = +qEl.value; if (p + q === 0){ q = 1; qEl.value = 1; }
  kEl.max = p + q; if (+kEl.value > p + q) kEl.value = p + q;
  return {n, p, q, k: +kEl.value, R: n / 2 ** p, T: n / 2 ** q};
}
function drawChess(){
  const {n, p, q, k, R, T} = chessState();
  $('bn-v').textContent = n; $('bp-v').textContent = p + '  (R = ' + R + ')'; $('bq-v').textContent = q + '  (T = ' + T + ')'; $('bk-v').textContent = k + ' of ' + (p + q);
  // after k doublings, time first (q of them), then space: the block is (R·2^ks) × (T·2^kt)
  const kt = Math.min(k, q), ks = Math.max(0, k - q), BR = R * 2 ** ks, BT = T * 2 ** kt;
  const u = 2 / n, P = (a, y, b) => [a * u - 1, y * u, b * u - 1];
  const mut = cssRGB('--muted'), ink = cssRGB('--ink'), blue = RGB(1), teal = RGB(6), items = [];
  // the plane's grid
  const step = n <= 8 ? 1 : 2;
  for (let a = 0; a <= n; a += step){ items.push({t: 'l', p: [P(a, 0, 0), P(a, 0, n)], c: mut, a: 0.25, w: 0.6}); items.push({t: 'l', p: [P(0, 0, a), P(n, 0, a)], c: mut, a: 0.25, w: 0.6}); }
  wire([-1, -0.04, -1], [1, 0.04, 1], mut, 0.6, 1).forEach(l => items.push(l));
  // the copies: a copy at (ia, ib) is reflected ia times in space and ib times in time; its parity shades it
  for (let ia = 0; ia < 2 ** ks; ia++) for (let ib = 0; ib < 2 ** kt; ib++){
    const par = (ia + ib) % 2, c = par ? teal : blue, x0 = ia * R, z0 = ib * T, a = ia === 0 && ib === 0 ? 0.9 : 0.55;
    quad([P(x0, 0, z0), P(x0 + R, 0, z0), P(x0 + R, 0, z0 + T), P(x0, 0, z0 + T)], c, a, 0.0).forEach(x => items.push(x));
    const ym = -0.001;
    [[x0, z0, x0 + R, z0], [x0 + R, z0, x0 + R, z0 + T], [x0 + R, z0 + T, x0, z0 + T], [x0, z0 + T, x0, z0]].forEach(([a1, b1, a2, b2]) => items.push({t: 'l', p: [P(a1, ym, b1), P(a2, ym, b2)], c: mix(c, ink, 0.35), a: 0.9, w: ia === 0 && ib === 0 ? 3 : 1.2}));
  }
  // the mirror of the last doubling
  if (k > 0){ const wall = (k <= q) ? [P(0, -n / 4, BT / 2), P(BR, -n / 4, BT / 2), P(BR, n / 4, BT / 2), P(0, n / 4, BT / 2)] : [P(BR / 2, -n / 4, 0), P(BR / 2, n / 4, 0), P(BR / 2, n / 4, BT), P(BR / 2, -n / 4, BT)];
    quad(wall, RGB(5), 0.28, 0.6).forEach(x => items.push(x)); }
  const ext = n * 0.16;
  items.push({t: 'l', p: [P(n, 0, 0), P(n + ext, 0, 0)], c: ink, w: 1.4}); items.push({t: 'x', p: P(n + ext * 1.45, 0, 0), s: 'i', c: ink, size: 13});
  items.push({t: 'l', p: [P(0, 0, n), P(0, 0, n + ext)], c: ink, w: 1.4}); items.push({t: 'x', p: P(0, 0, n + ext * 1.45), s: 'time', c: ink, size: 13});
  S_B.render(items);
  const N = 2 ** k, last = k === p + q;
  $('st-chess').innerHTML = stat(String(N), 'copies of the loop') + stat(BR + ' × ' + BT, 'the block they fill')
    + stat('|W(' + R + '×' + T + ')|^' + N + ' ≤ |W(' + BR + '×' + BT + ')|', k === 0 ? 'nothing doubled yet' : k <= q ? 'after ' + k + ' doubling' + (k > 1 ? 's' : '') + ' in time' : 'after ' + q + ' in time and ' + (k - q) + ' in space')
    + stat(last ? '|W(' + R + '×' + T + ')| ≤ |W(' + n + '×' + n + ')|^(1/' + N + ')' : '—', last ? 'chessboard_rpow, e = RT/n² = 1/' + N : 'the plane is full at ' + (p + q) + ' doublings');
}
S_B.redraw = drawChess;
['bn', 'bp', 'bq', 'bk'].forEach(id => $(id).addEventListener('input', drawChess));

function drawArea(){
  const n = SIDES[+$('bn').value], m = lg2(n), d = +$('cd').value, Lp = +$('cL').value, rho = +$('cr').value, K = +$('cK').value;
  $('cd-v').textContent = d; $('cL-v').textContent = fmt(Lp, 3); $('cr-v').textContent = fmt(rho, 3); $('cK-v').textContent = fmt(K, 3);
  const Phi = Math.min(1, K * Math.exp(-rho * Lp * Lp)), Kp = (d + 1) * Math.max(1, K), pts = [], ok = [];
  for (let p = 0; p <= m; p++) for (let q = 1; q <= m; q++){ const e = 2 ** -(p + q), area = (Lp / 2 ** p) * (Lp / 2 ** q);
    const ty = ((d * d) ** e + 1) * Math.pow(K * Math.exp(-rho * Lp * Lp), e), lin = Kp * Math.exp(-rho * area);
    pts.push([area, ty, 'R = n/2^' + p + ', T = n/2^' + q + ': e = 1/' + 2 ** (p + q) + ', bound ' + fmt(ty)]); ok.push(ty <= lin * (1 + 1e-12)); }
  const amax = Lp * Lp / 2, line = []; for (let t = 0; t <= 80; t++){ const a = amax * t / 80; line.push([a, Kp * Math.exp(-rho * a)]); }
  const ys = pts.map(p => p[1]).concat(line.map(p => p[1])), ymin = Math.max(1e-12, Math.min(...ys) / 2), ymax = Math.max(...ys) * 2;
  plot($('pl-area'), {w: 760, h: 300, x: {min: 0, max: amax * 1.02, label: 'physical area (aR)(aT)'}, y: {min: ymin, max: ymax, log: true, label: 'bound on |⟨W(R × T)⟩|'},
    series: [{pts: line, line: true, r: 0, color: 'var(--c4)'}, {pts, color: 'var(--c1)'}], aria: 'The Tomboulis–Yaffe bound against the physical area of the loop'});
  $('st-area').innerHTML = stat(fmt(Phi), 'the model Φ = K e^(−ρL²)') + stat(fmt(Kp), 'K′ = (d + 1) max(1, K)') + stat(ok.every(Boolean) ? 'yes, all ' + ok.length : 'no', 'every point under the line')
    + stat(String(pts.length), 'rectangles allowed at n = ' + n + ' (q′ ≥ 1)');
}
['bn', 'cd', 'cL', 'cr', 'cK'].forEach(id => $(id).addEventListener('input', drawArea));

// ---------------------------------------------------------------------------------------------- 3 · the start
const S_C = scene($('cv-start'), {az: -0.5, el: 0.36, scale: 3.4, ratio: 0.62});
function drawStart(){
  const ex = +$('dx').value, n0 = +$('dn').value; $('dx-v').textContent = fmt(ex, 2); $('dn-v').textContent = n0;
  const orange = RGB(2), blue = RGB(1), mut = cssRGB('--muted'), ink = cssRGB('--ink'), items = [];
  // block b = 0, 1 is the half of the fourth axis k; each block is 2 × 2 × 2 tori of side n0 (one drawing unit), pulled apart by g
  const g = 0.5 * ex, w = 2 + g, gapB = 0.9 + 1.1 * ex;
  for (let b = 0; b < 2; b++){ const X = (b - 0.5) * (w + gapB) - w / 2;
    for (let a = 0; a < 2; a++) for (let c = 0; c < 2; c++) for (let t = 0; t < 2; t++){
      const lo = [X + a * (1 + g), c * (1 + g) - w / 2, t * (1 + g) - w / 2], hi = [lo[0] + 1, lo[1] + 1, lo[2] + 1], first = b === 0 && a === 0 && c === 0 && t === 0;
      box(lo, hi, first ? orange : blue, first ? 0.92 : 0.38, first ? 0.9 : 0.45).forEach(x => items.push(x));
      if (first) for (let s = 1; s < n0; s++){ const f = s / n0;   // the lattice of the first torus, on its top face
        items.push({t: 'l', p: [[lo[0] + f, lo[1], hi[2]], [lo[0] + f, hi[1], hi[2]]], c: ink, a: 0.4, w: 0.7}); items.push({t: 'l', p: [[lo[0], lo[1] + f, hi[2]], [hi[0], lo[1] + f, hi[2]]], c: ink, a: 0.4, w: 0.7}); } }
    items.push({t: 'x', p: [X + w / 2, -w / 2 - 0.5, -w / 2 - 0.45], s: b ? 'x_k ∈ [n₀, 2n₀)' : 'x_k ∈ [0, n₀)', c: mut, size: 12}); }
  S_C.render(items);
  $('st-start').innerHTML = stat(n0 + '⁴ = ' + n0 ** 4, 'sites of the torus of side n₀') + stat('(2·' + n0 + ')⁴ = ' + (2 * n0) ** 4, 'sites of its double, sixteen times as many')
    + stat('log Z(n₀) − log Z(2n₀)/16', 'the doubling defect D') + stat('D ≥ 0', 'defect_nonneg: Z(2n₀) ≤ Z(n₀)¹⁶') + stat('Φ ≤ 2D', 'vortexDeficit_le, every torus and sheet');
}
S_C.redraw = drawStart;
['dx', 'dn'].forEach(id => $(id).addEventListener('input', drawStart));

// ---------------------------------------------------------------------------------------------- 4 · where it fails
function drawFail(){
  const c = +$('ec').value, Dl = +$('ed').value, n = +$('en').value; $('ec-v').textContent = fmt(c, 3); $('ed-v').textContent = fmt(Dl, 3); $('en-v').textContent = n;
  const floor = 29 / 16 * Math.log(2), count = 15 / 16 * Math.log(8), Lmax = Math.max(6, 1.6 * Math.log(c / floor) / Dl), pts = [];
  for (let t = 0; t <= 200; t++){ const L = Lmax * t / 200; pts.push([L, c * Math.exp(-Dl * L)]); }
  const Lx = c > floor ? Math.log(c / floor) / Dl : 0;
  plot($('pl-fail'), {w: 760, h: 290, x: {min: 0, max: Lmax, label: 'physical side L = a n₀'}, y: {min: 0, max: Math.max(c, count) * 1.15, label: 'doubling defect'},
    series: [{pts, line: true, r: 0, color: 'var(--c1)'}], hlines: [{y: floor, label: '(29/16) log 2, proved floor (β ≥ 30)', color: 'var(--open)'}, {y: count, label: '(15/16) log 8, the count', color: 'var(--c4)'}],
    vlines: Lx > 0 ? [{x: Lx, label: 'the demand falls below the floor', color: 'var(--muted)'}] : [], aria: 'The start demand against the floor of the defect at SO(3) × Z/2'});
  // the count of flat Z/2 fields, 2^(n^4 + 3), at n and 2n: (n^4 + 3) log 2 - (16 n^4 + 3) log 2 / 16, computed in exact integers over 16
  const num = 16 * (n ** 4 + 3) - (16 * n ** 4 + 3);   // sixteenths of log 2
  $('st-fail').innerHTML = stat(fmt(floor), '(29/16) log 2') + stat(Lx > 0 ? fmt(Lx, 3) : '0', 'L past which the start is false (model c, Δ)')
    + stat('2^(' + n + '⁴ + 3)', 'flat ℤ/2 fields at side ' + n + ' (card_flat)') + stat(num + '/16 · log 2 = ' + fmt(num / 16 * Math.log(2)), 'log count(n) − log count(2n)/16') + stat(fmt(count), '(15/16) log 8');
}
['ec', 'ed', 'en'].forEach(id => $(id).addEventListener('input', drawFail));

function drawAll(){ drawSheet(); drawChess(); drawArea(); drawStart(); drawFail(); }
drawAll();
addEventListener('resize', drawAll);
if (window.matchMedia) window.matchMedia('(prefers-color-scheme: dark)').addEventListener('change', drawAll);
'''

if __name__ == '__main__':
    main()
