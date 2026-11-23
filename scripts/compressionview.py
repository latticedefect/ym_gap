#!/usr/bin/env python3
"""scripts/compressionview.py — write dag/viewer/compression.html: the geometry of the compression door.

Tom, 2026-11-23: "its the wick rotation, spatical blocking its compressing dimensions and going down the e8
lattders"; "can you show me the gemoetry please"; "in the view please".

Five pictures, each computed in the browser (float64) from the formula of a named Lean statement:
1. **The half-step rotation** (`HalfStepClock`): multiplication by `α = 1 + i` on a plane of the integer quaternions,
   the coarse lattice `αᵏ ℤ[i]` and its basis; two half-steps are the doubling and a quarter turn (`two_halfSteps`),
   and the quarter turn is a relabelling of the axes, which their torus does not see (`TorusSymmetry.torusL_perm`).
2. **The Wick rotation** (`LadderGap`): the rotation energy `q + 1 − 2√q cos θ` for a real angle, and
   `q + 1 − 2√q cosh u` for the imaginary angle `θ = iu`; the gap at the fold `θ = 0`, the vacuum at `u = ½ log q`.
3. **The `E₈` ladder** (`E8Block`, `H4Fold`, `CubeSkeleton` (the `E8Touch` statements), `ProofPath` Part V): a point of
   the icosians with `par = perp = A` stepped `k` levels: `par φ^{2k}`, `perp φ^{−2k}`, `N = par · perp` kept;
   down is the squeeze.
4. **The flip at the base** (`FlipContraction`, `WilsonFlip`): the influence `tanh β` of one link on a neighbour, the
   row sum `18 tanh β` against one, and the three proved edges.
5. **Down the ladder to the base** (`CompressionDoor`): the coupling axis with the proved base, the SU(2) crossover
   that `scratch_halfturn` compares with, and their reference coupling (read from PLAN.md); the Migdal–Kadanoff
   counts of `scratch_mkflow/mk_steps.out` (a laboratory, read from the run's file).

Every status is read from Lean's output through scripts/viewlib.py; the PLAN row is shown as written through
scripts/attackview.py's lookup. Run from the ym_gap folder with /usr/bin/python3 (standard library only)."""
import re

import viewlib as V
import attackview as A

PLAN = ('PLAN.md',)


def mk_steps():
    out = []
    with open(V.P('scratch_mkflow', 'mk_steps.out'), encoding='utf-8') as f:
        for line in f:
            m = re.match(r'\s*beta=\s*([0-9.]+)\s+steps to a_1/2 < 0\.1:\s*([0-9]+)', line)
            if m:
                out.append([float(m.group(1)), int(m.group(2))])
    return out


def crossover():
    with open(V.P('scratch_halfturn', 'RESULTS.md'), encoding='utf-8') as f:
        for line in f:
            if line.startswith('| literature'):
                return float(re.findall(r'`([0-9.]+)`', line)[-1])
    return None


def reference_coupling():
    """Their reference coupling, as PLAN.md's table "Where each route stands" writes it (`6.5·10⁵`)."""
    s = A.sub3('Where each route stands')
    m = re.search(r'above `([0-9.]+)·10([⁰¹²³⁴⁵⁶⁷⁸⁹]+)`', s['text'])
    if not m:
        return None
    sup = str.maketrans('⁰¹²³⁴⁵⁶⁷⁸⁹', '0123456789')
    return float(m.group(1)) * 10 ** int(m.group(2).translate(sup))


def r10_row():
    s = A.sub3('Where each route stands')
    rows = V.table_of(s['text'], '#')
    return A.table_html([rows[0]] + [r for r in rows[1:] if r[0] == 'R10'])


JS = r'''
const PHI = (1 + Math.sqrt(5)) / 2;
const stat = (v, l) => `<div class="stat"><b>${v}</b><span>${l}</span></div>`;

// 1. the half-step rotation on a plane of the integer quaternions
function divisible(a, b, k){ for (let j = 0; j < k; j++){ if (((a + b) % 2 + 2) % 2) return false; const na = (a + b) / 2, nb = (b - a) / 2; a = na; b = nb; } return true; }
function alphaPow(k){ let re = 1, im = 0; for (let j = 0; j < k; j++){ const r = re - im, i = re + im; re = r; im = i; } return [re, im]; }
function drawHalf(k){
  const W = 620, H = 380, S = 22, cx = W / 2, cy = H / 2;
  let s = '';
  for (let x = -13; x <= 13; x++) for (let y = -8; y <= 8; y++){
    const px = cx + x * S, py = cy - y * S; if (px < 8 || px > W - 8 || py < 8 || py > H - 8) continue;
    s += divisible(x, y, k) ? `<circle cx="${px}" cy="${py}" r="5" fill="var(--c4)" data-tip="${x} + ${y}i, a point of α^${k} ℤ[i]"/>`
                            : `<circle cx="${px}" cy="${py}" r="1.8" fill="var(--muted)"/>`;
  }
  const [a, b] = alphaPow(k), ok = Math.abs(a) <= 13 && Math.abs(b) <= 8;
  if (ok){
    s += `<line x1="${cx}" y1="${cy}" x2="${cx + a * S}" y2="${cy - b * S}" stroke="var(--c2)" stroke-width="2.4"/>`;
    s += `<line x1="${cx}" y1="${cy}" x2="${cx - b * S}" y2="${cy - a * S}" stroke="var(--c3)" stroke-width="2.4"/>`;
  }
  $('halfpic').innerHTML = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="The coarse lattice after k half-steps">${s}</svg>`;
  const fac = ['1', '1 + i', '2i', '−2 + 2i', '−4', '−4 − 4i', '−8i', '8 − 8i', '16'][k];
  $('kv').textContent = k;
  $('st1').innerHTML = stat(fmt(Math.pow(Math.SQRT2, k), 4), 'scale √2^k') + stat((45 * k) + '°', 'turn 45° · k') + stat(fac, 'αᵏ, α = 1 + i')
    + stat(k % 2 === 0 ? 'the doubling ' + (k / 2) + '×' : 'between two', 'up to the turn');
  $('halfnote').textContent = k === 0 ? 'The fine lattice.'
    : k % 2 ? 'An odd number of half-steps: the coarse lattice is turned by an odd multiple of 45°, not a cubic sublattice (HalfStep.coarsePeriod_not_cubic).'
    : 'An even number: αᵏ = (2i)^(k/2), the doubling taken k/2 times with k/2 quarter turns (two_halfSteps, four_halfSteps). Their torus does not see the turns (TorusSymmetry.torusL_perm), so this is the compression of CompressionAt taken k/2 times.';
}

// 2. the Wick rotation on the (q+1)-regular tree
function drawWick(q){
  const s = Math.sqrt(q), g = (s - 1) * (s - 1), us = 0.5 * Math.log(q), umax = 1.7;
  const rot = [], wick = [];
  for (let i = 0; i <= 160; i++){ const t = Math.PI * i / 160; rot.push([t, q + 1 - 2 * s * Math.cos(t)]); }
  for (let i = 0; i <= 160; i++){ const u = umax * i / 160; wick.push([-u, q + 1 - 2 * s * Math.cosh(u)]); }
  const ymin = Math.min(-1, q + 1 - 2 * s * Math.cosh(umax)), ymax = (s + 1) * (s + 1) * 1.05;
  plot($('wickpic'), {w: 620, h: 330, aria: 'Rotation and Wick rotation',
    x: {min: -umax, max: Math.PI, label: 'imaginary angle θ = iu  ←  0  →  real angle θ', fmt: v => v < 0 ? 'iu=' + fmt(-v, 2) : fmt(v, 2)},
    y: {min: ymin, max: ymax, label: 'energy q + 1 − 2√q cos θ'},
    hlines: [{y: 0, label: 'zero', color: 'var(--muted)'}],
    series: [{pts: rot, color: 'var(--c2)', line: true, r: 0}, {pts: wick, color: 'var(--c1)', line: true, r: 0}],
    marks: [{x: 0, y: g, label: 'the gap (√q − 1)²', color: 'var(--c3)'}, {x: -us, y: 0, label: 'the vacuum, u = ½ log q', color: 'var(--c1)'}]});
  $('qv').textContent = q + (q === 3 ? ' (strong)' : q === 5 ? ' (weak)' : '');
  $('st2').innerHTML = stat(fmt(g, 4), 'gap (√q − 1)² = q + 1 − 2√q') + stat(fmt(us, 4), 'vacuum at u = ½ log q')
    + stat(fmt(2 * s / (q + 1), 4), 'contraction 2√q/(q+1) = sech(½ log q)') + stat(fmt((s + 1) * (s + 1), 4), 'top of the rotation (√q + 1)²');
}

// 3. the E8 ladder: a point of the icosians with par = perp = A, stepped k levels
function drawLadder(){
  const A = +$('A').value, k = +$('lev').value, N = A * A;
  const lo = 1e-4 * N, hi = 1e4 * N, hyp = [], orbit = [];
  for (let i = 0; i <= 120; i++){ const p = Math.pow(10, Math.log10(lo) + (Math.log10(hi) - Math.log10(lo)) * i / 120); hyp.push([p, N / p]); }
  for (let j = -6; j <= 6; j++){ const p = A * Math.pow(PHI, 2 * j); orbit.push([p, N / p, `level ${j}: par = ${fmt(p, 4)}, perp = ${fmt(N / p, 4)}`]); }
  const par = A * Math.pow(PHI, 2 * k), perp = A * Math.pow(PHI, -2 * k);
  plot($('ladpic'), {w: 620, h: 360, aria: 'The E8 ladder',
    x: {min: lo, max: hi, log: true, label: 'par (the reduced norm at φ)'}, y: {min: lo, max: hi, log: true, label: 'perp (at its conjugate)'},
    series: [{pts: [[lo, lo], [hi, hi]], color: 'var(--muted)', line: true, r: 0, dash: true},
             {pts: hyp, color: 'var(--c4)', line: true, r: 0}, {pts: orbit, color: 'var(--c4)', r: 3.2}],
    marks: [{x: par, y: perp, label: k === 0 ? 'the perfect lattice, touch 0' : (k > 0 ? 'up ' + k : 'down ' + (-k) + ': the squeeze'), color: 'var(--c2)'}]});
  $('Av').textContent = A; $('levv').textContent = k;
  $('st3').innerHTML = stat(fmt(par, 4), 'par = A φ^{2k}') + stat(fmt(perp, 4), 'perp = A φ^{−2k}') + stat(String(N), 'N = par · perp, kept')
    + stat(fmt(2 * k * Math.log(PHI), 4), 'touch ½ log(par/perp) = 2k log φ') + stat(fmt(Math.pow(PHI, -4 * k), 4), 'propagator perp/par = φ^{−4k}')
    + stat(fmt(Math.sqrt(5) / 3, 4), 'one level: a boost of speed √5/3');
}

// 4. the flip at the base
function drawFlip(b){
  const t = Math.tanh(b), pts = [];
  for (let i = 0; i <= 200; i++){ const x = 0.1 * i / 200; pts.push([x, 18 * Math.tanh(x)]); }
  const e1 = Math.exp(-4) / 252, e2 = Math.log(64 / 63) / 4, e3 = Math.log(19 / 17) / 2;
  plot($('flippic'), {w: 620, h: 300, aria: 'The row sum of the influences',
    x: {min: 0, max: 0.1, label: 'their coupling β'}, y: {min: 0, max: 2, label: 'Σ over the 18 neighbours of tanh β'},
    hlines: [{y: 1, label: 'one: Dobrushin’s condition', color: 'var(--open)'}],
    vlines: [{x: e2, label: 'StrongRange', color: 'var(--muted)'}, {x: e3, label: 'the flip’s edge', color: 'var(--c3)'}],
    xbands: [{x0: 0, x1: e3, label: 'the base'}],
    series: [{pts, color: 'var(--c1)', line: true, r: 0}], marks: [{x: b, y: 18 * t, label: 'β = ' + fmt(b, 3), color: 'var(--c2)'}]});
  $('bv').textContent = fmt(b, 3);
  const ok = 18 * t < 1;
  $('st4').innerHTML = stat(fmt(t, 4), 'one neighbour’s influence tanh β') + stat(fmt(18 * t, 4), 'the row sum 18 tanh β')
    + stat(ok ? 'yes' : 'no', 'in the base: the defects decay') + stat(fmt(e3, 4), 'the edge log(19/17)/2')
    + stat(fmt(e1, 3), 'StrongDefect’s edge e^{−4}/252');
}

// 5. down the ladder to the base
function drawDescent(){
  const e3 = Math.log(19 / 17) / 2, bc = D.bc, ref = D.ref, xmax = 1e9;
  const vl = [{x: e3, label: 'flip edge', color: 'var(--c3)'}], mk = [];
  if (bc){ vl.push({x: bc, label: '', color: 'var(--open)'}); mk.push({x: bc, y: 0.55, label: 'SU(2) crossover, β ≈ ' + bc + ' (lab)', color: 'var(--open)'}); }
  if (ref){ vl.push({x: ref, label: '', color: 'var(--c1)'}); mk.push({x: ref, y: 0.25, label: 'their reference coupling', color: 'var(--c1)'}); }
  plot($('axpic'), {w: 620, h: 210, aria: 'The coupling axis',
    x: {min: 1e-5, max: xmax, log: true, label: 'their coupling β (log)', ticks: [1e-4, 1e-2, 1, 1e2, 1e4, 1e6, 1e8], fmt: v => '10^' + Math.round(Math.log10(v))}, y: {min: 0, max: 1, label: '', ticks: []},
    xbands: [{x0: 1e-5, x1: e3, label: 'proved: the base'}].concat(ref ? [{x0: ref, x1: xmax, label: ''}] : []),
    vlines: vl, marks: mk, series: []});
  plot($('mkpic'), {w: 620, h: 300, aria: 'Blockings to Haar',
    x: {min: 0, max: Math.max(...D.mk.map(p => p[0])) * 1.08, label: 'their coupling β (SU(2))'},
    y: {min: 0, max: Math.max(...D.mk.map(p => p[1])) * 1.12, label: 'blockings to a₁/₂ < 0.1'},
    series: [{pts: D.mk.map(p => [p[0], p[1], `β = ${p[0]}: ${p[1]} blockings`]), color: 'var(--c2)', r: 4.5}]});
}

slider('k', drawHalf); slider('q', drawWick);
$('A').addEventListener('input', drawLadder); $('lev').addEventListener('input', drawLadder); drawLadder();
slider('beta', drawFlip); drawDescent();
'''


def main():
    mk = mk_steps()
    bc = crossover()
    ref = reference_coupling()
    card = V.lean_card
    body = f'''
<section id="half"><h2>1. The half-step rotation</h2>
<p class="lede">A half-step of a block is multiplication by a quaternion of norm two, <span class="mono">α = 1 + i</span>: a
rotation with a dilation by √2. Drawn on one plane of the integer quaternions (the Gaussian integers): the filled points
are the coarse lattice <span class="mono">αᵏ ℤ[i]</span>, the arrows its basis. Two half-steps are the doubling and a
quarter turn; on their four-period torus the quarter turn is a relabelling of the axes, which the partition functions do
not see. So two half-step rotations are one compression of the own-period torus. A picture of the formula
<span class="mono">α x</span>, not a status.</p>
<div class="controls"><div class="ctl"><label>half-steps <span class="mono">k</span> = <b id="kv"></b></label>
<input type="range" id="k" min="0" max="8" step="1" value="2"></div></div>
<div class="chart" id="halfpic"></div>
<div class="stats" id="st1"></div>
<p class="note" id="halfnote"></p>
{card(['HalfStepClock.halfStep_eq', 'HalfStepClock.mem_halfStep_iff', 'HalfStepClock.two_halfSteps',
       'HalfStepClock.four_halfSteps', 'TorusSymmetry.torusL_perm', 'CompressionDoor.compression_iterate'])}
</section>
<section id="wick"><h2>2. The Wick rotation</h2>
<p class="lede">On the <span class="mono">(q+1)</span>-regular tree a rotation by <span class="mono">θ</span> costs
<span class="mono">q + 1 − 2√q cos θ</span>, never below <span class="mono">(√q − 1)²</span>. Turned to the imaginary
angle <span class="mono">θ = iu</span>, cos becomes cosh and the energy falls to zero at <span class="mono">u = ½ log q</span>:
the vacuum. The gap is the drop between the two branches where they meet, at the fold <span class="mono">θ = 0</span>.
On the class walks of level 167 it is the degree minus the bound of Ramanujan: strong <span class="mono">q = 3</span>, weak
<span class="mono">q = 5</span>. Drawn from the formulas of the statements below.</p>
<div class="controls"><div class="ctl"><label><span class="mono">q</span> = <b id="qv"></b></label>
<input type="range" id="q" min="2" max="13" step="1" value="3"></div></div>
<div class="chart" id="wickpic"></div>
<div class="stats" id="st2"></div>
{card(['LadderGap.rotEnergy_wick', 'LadderGap.wickEnergy_photon', 'LadderGap.gap_le_rotEnergy',
       'LadderGap.gap_eq_rot_sub_wick', 'LadderGap.contraction_eq_sech', 'ClassCount.gap_eq_sq', 'ClassCount.ham_gap'])}
</section>
<section id="ladder"><h2>3. The E₈ ladder: down is the squeeze</h2>
<p class="lede">A point of the icosians has two squared lengths, <span class="mono">par</span> and <span class="mono">perp</span>,
on the two four-dimensional spaces of the fold of E₈. One level up multiplies <span class="mono">par</span> by
<span class="mono">φ²</span> and <span class="mono">perp</span> by <span class="mono">φ⁻²</span>: a boost along the hyperbola
<span class="mono">par · perp = N</span>, which no level changes; one level down is the squeeze. The dashed diagonal is the
perfect lattice (touch zero); the axes are the light cone, which a point off the vacuum never reaches
(<span class="mono">N ≥ 1</span>). The point starts on the diagonal at <span class="mono">par = perp = A</span>. Logarithmic
axes; a picture of the formulas below.</p>
<div class="controls"><div class="ctl"><label><span class="mono">A</span> (so <span class="mono">N = A²</span>) = <b id="Av"></b></label>
<input type="range" id="A" min="1" max="6" step="1" value="1"></div>
<div class="ctl"><label>level <span class="mono">k</span> = <b id="levv"></b> (negative: down, the squeeze)</label>
<input type="range" id="lev" min="-6" max="6" step="1" value="-2"></div></div>
<div class="chart" id="ladpic"></div>
<div class="stats" id="st3"></div>
{card(['E8Block.Ico.par_up', 'E8Block.Ico.perp_up', 'E8Block.Ico.N_up', 'H4Fold.par_down', 'H4Fold.perp_down',
       'CubeSkeleton.touchE_up', 'CubeSkeleton.propagator_up', 'CubeSkeleton.horizons_bound', 'CubeSkeleton.touch_gap',
       'ProofPath.squeeze_boost', 'ProofPath.matter_minus_light', 'PlaquetteLevels.relPlaq_levels'])}
</section>
<section id="flip"><h2>4. The flip at the base</h2>
<p class="lede">Strong is the flip: resample one link from its law given the others. A neighbour that shares a plaquette
tilts that law by a factor in <span class="mono">[e^{{−2β}}, e^{{2β}}]</span>, which moves any mean by at most
<span class="mono">tanh β</span> of its oscillation. In four dimensions a link shares a plaquette with 18 others, so the
influences sum to <span class="mono">18 tanh β</span>; below one, Dobrushin's sweeps contract and every defect decays.
That range is the base the compression goes down to.</p>
<div class="controls"><div class="ctl"><label><span class="mono">β</span> = <b id="bv"></b></label>
<input type="range" id="beta" min="0" max="0.1" step="0.0005" value="0.03"></div></div>
<div class="chart" id="flippic"></div>
<div class="stats" id="st4"></div>
{card(['FlipContraction.tilt_sub_le_tanh', 'FlipContraction.leak', 'WilsonFlip.flip_influence', 'WilsonFlip.sum_kk_le',
       'WilsonFlip.flip_edge_iff', 'WilsonFlip.timeDefect_decays_flip', 'LetterFlip.letter_eq_flip'])}
</section>
<section id="descent"><h2>5. Down the ladder to the base</h2>
<p class="lede">The compression door: block the own-period torus down the ladder until the coupling lies in the flip's
range, where the defect decays. The axis below is their coupling: the proved base on the left, their reference coupling
(read from PLAN.md: {ref:g}) on the right, and between them the SU(2) crossover at time extent 4 that
<code>scratch_halfturn</code> compares with ({bc:g}, read from its <code>RESULTS.md</code>). Nothing proved crosses it.</p>
<div class="chart" id="axpic"></div>
<p class="lede">The descent in an approximation: the Migdal–Kadanoff count of <code>scratch_mkflow/mk_steps.out</code>, the
number of blockings of scale 2 in four dimensions that bring the SU(2) plaquette coefficient below 0.1. Read from the
run's file. It has the shape <span class="mono">DescentAt</span> asks; the approximation bounds the step from one side only,
and the two-sided bound is the open compression. A laboratory, not a proof.</p>
<div class="chart" id="mkpic"></div>
<h3>Route R10, as PLAN.md writes it</h3>
{r10_row()}
{card(['CompressionDoor.CompressionAt', 'CompressionDoor.DescentAt', 'CompressionDoor.compression_iterate',
       'CompressionDoor.timeDefect_le_uniform', 'CompressionDoor.periodRateAt_of_compression',
       'CompressionDoor.jointExistenceWithGapConnected_of_compression', 'CompressionDoor.stiffDecorrelationAt_of_aboveFlip'])}
<h3>With a prime scale and vacuum corrections in powers of φ</h3>
<p class="lede">Blocking by a scale <span class="mono">q</span> (two half-steps of norm <span class="mono">q</span> are the scalar block <span class="mono">q</span>), up to a vacuum correction <span class="mono">C φ^{{−a n}}</span> at each compression. Along the descent the side grows by <span class="mono">q</span> each step, so the corrections fall geometrically and add up to at most twice the last one; the door still closes. The first door is the case <span class="mono">q = 2</span>, <span class="mono">C = 0</span>.</p>
{card(['CompressionDoor.CompressionCorrAt', 'CompressionDoor.DescentQAt', 'CompressionDoor.corr_iterate', 'CompressionDoor.corr_sum_le', 'CompressionDoor.periodRateAt_of_compressionCorr', 'CompressionDoor.jointExistenceWithGapConnected_of_compressionCorr', 'CompressionDoor.familyCompressionCorr_of_compression'])}
</section>
<section id="not"><h2>What is not here</h2>
{A.not_here('CompressionDoor', 'What it does not do')}
{A.not_here('WilsonFlip', 'What it does not do')}
{A.not_here('FlipContraction', 'What is not here')}
{A.not_here('HalfStep', 'What is not here')}
<p class="note">The compression and the descent are open: nothing here crosses the crossover, and the terminal rests on
the project's one <code>sorry</code>.</p>
</section>'''
    anchors = [('half', 'Half-step'), ('wick', 'Wick rotation'), ('ladder', 'E₈ ladder'), ('flip', 'The flip'),
               ('descent', 'Down to the base'), ('not', 'Not here')]
    text = V.page('compression.html', 'The compression door: the geometry', anchors, body,
                  V.footer('Geometry of 2026-11-23.'), {'mk': mk, 'bc': bc, 'ref': ref}, JS)
    V.write('compression.html', text)
    print(f'descent points: {len(mk)}; crossover: {bc}; reference coupling: {ref}')


if __name__ == '__main__':
    main()
