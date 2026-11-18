#!/usr/bin/env python3
"""scripts/labview.py — write dag/viewer/lab.html: where the gap lives, on an exact small torus with sliders.

Tom, 2026-11-17: "show me the mas gap where it lives or where we think it does"; "give me someting that you want to
use to build a vissiuilization that is helpful for you vission and play around with sliders to see".

The page computes, in the browser (float64), the whole spectrum of the transfer step of ℤ₂ lattice gauge theory on a
small two-dimensional torus slice (the three-dimensional theory), in the submission's slice form `T = D K D`
(`LetterFlip.heat_eq_evenPart_mul_kin`). It is the model of the record's laboratory, `scratch_small_torus/`
(`torus_core.py`): `D = e^{−β_s · (frustrated plaquettes)}`, `K` the kinetic step with the temporal gauge field
integrated, diagonal in the cycle characters with eigenvalue `tanh(β_t)^{|cycle|}`, split by electric-flux sector. On
that one spectrum the page shows every reading of the gap the folder has: the ratio of the second eigenvalue to the
first, the plaquette's letter, the doubling defect of the trace, and the Kerr hole of the top two eigenvalues.

It is a model and a picture: ℤ₂, not the gauge groups of the terminal; slices of at most nine plaquettes; float64. Its
numbers are checked on the page against the table of `scratch_small_torus/RESULTS.md`, read from that file when this
script runs. Every status is read from Lean's output through scripts/viewlib.py; the paragraphs of PLAN.md and of
RESULTS.md are shown as written. No library: HTML, CSS and JS inline.
Run from the ym_gap folder with /usr/bin/python3 (standard library only)."""
import re

import viewlib as V


def plan_paragraph(section, starts):
    """One paragraph of a section of PLAN.md, as written: the one that starts with `starts`."""
    s = V.section_of(('PLAN.md',), section)
    if s is None:
        return '<p class="note">The section was not found in PLAN.md.</p>'
    for para in re.split(r'\n\s*\n', s['text']):
        if para.strip().startswith(starts):
            return V.block(para)
    return f'<p class="note">No paragraph starting "{starts}" in PLAN.md, section "{section}".</p>'


def main():
    with open(V.P('scratch_small_torus', 'RESULTS.md'), encoding='utf-8') as f:
        res = f.read()
    table = V.table_of(res, 'β')                                    # the receipt's table of r₀ = λ₂/λ₁
    m = re.search(r'≈ ([0-9.]+), dual to 3D Ising', res)
    blob = {'cols': table[0][1:] if table else [], 'rows': [[r[0]] + r[1:] for r in table[1:]],
            'betac': float(m.group(1)) if m else None}
    secs = V.sections('scratch_small_torus', 'RESULTS.md')
    import json
    with open(V.P('scratch_rapidity', '_out_rapidity_per_link.json'), encoding='utf-8') as f:
        rap = json.load(f)
    blob['rap'] = {'order': rap['order'], 'betas': rap['betas'], 'controls': rap['controls'],
                   'rows': [[o['dims'], o['beta'], o['tau_f_over'], o['tau0_over']] for o in rap['rows']]}
    mech = V.section_of(('PLAN.md',), 'The mechanism the connections give', level=3)
    MECH = (f'<details class="wr"><summary>PLAN.md, "{mech["h"]}", as written</summary>{mech["html"]}</details>'
            if mech else '<p class="note">The section "The mechanism the connections give" was not found in PLAN.md.</p>')
    CARD_MECH = V.lean_card(['LetterFlip.letter_eq_flip', 'SurfaceGravity.fold_share', 'SurfaceGravity.velocity_mul',
                             'SurfaceGravity.velocity_one_pow', 'SurfaceGravity.gap_eq_log_dilation',
                             'WordHolonomy.word_sq_le', 'PlaquetteLetter.kin_plaquette',
                             'SurfaceGravity.velocity_two_state', 'SurfaceGravity.velocity_cayley',
                             'SurfaceGravity.velocitySq_nonpos_iff_ramanujan', 'contractsAt_iff_no_negPlane',
                             'SpectralTriple.slice_gap_iff_poincare', 'TripleRatio.slice_poincare'],
                            'Lean: the links of the mechanism')
    model = next((s for s in secs if s['plain'].startswith('The model')), None)
    shows = next((s for s in secs if s['plain'].startswith('What it shows')), None)

    CARD_TITLE = "Lean: the statements the model is a picture of (they are for the submission's gauge groups, not for ℤ₂)"
    body = f'''
<section id="where">
<h2>Where the gap lives</h2>
<p class="lede">The transfer step of the lattice theory is a positive self-adjoint operator. Its largest eigenvalue
belongs to the vacuum. The gap lives in one place: the interval between the vacuum's eigenvalue and the next one. A
mass gap is the statement that this interval stays open, with a fixed ratio, as the volume grows and the lattice
spacing goes to zero. Every other reading in this folder is the same interval seen through another instrument. The
table gives each reading, and the number it takes on the small torus computed below (move the sliders).</p>
<div class="tbl"><table><thead><tr><th>reading</th><th>where the gap is</th><th>on this torus, now</th><th>Lean</th><th>page</th></tr></thead><tbody>
<tr><td>the transfer step</td><td>between the second eigenvalue and the first: <span class="mono">λ₂/λ₁ &lt; 1</span></td><td class="n" id="w1"></td><td>{V.stmt('FiniteVolumeGap.finite_volume_gap')}</td><td><a href="statement.html">statement</a></td></tr>
<tr><td>the plaquette action</td><td>the plaquette is the first letter: its rate <span class="mono">ℓ⁴</span> per step, exact at zero spatial coupling</td><td class="n" id="w2"></td><td>{V.stmt('PlaquetteLetter.kin_plaquette')}</td><td><a href="plaquette.html">plaquette</a></td></tr>
<tr><td>Kerr</td><td>between the horizons: <span class="mono">r₋/r₊ = (λ₂/λ₁)ᴺ</span>, spin <span class="mono">a/M = 1/cosh(Nm/2)</span></td><td class="n" id="w3"></td><td>{V.stmt('KerrOrbits.spin_param')}</td><td><a href="kerr.html">Kerr</a></td></tr>
<tr><td>the trace</td><td>the odd trace of two copies over the even: <span class="mono">O/E = tanh(p/2)</span></td><td class="n" id="w4"></td><td>{V.stmt('EvenOddTrace.odd_div_even')}</td><td><a href="trace.html">trace route</a></td></tr>
<tr><td>the holonomy</td><td>below the Hagedorn point the trace sits on the vacuum; the gap is the lowest letter energy</td><td class="n" id="w5"></td><td>{V.stmt('HolonomyTrace.ratio_le_max_letter')}</td><td><a href="holonomy.html">holonomy</a></td></tr>
<tr><td>their proof</td><td>the rate of <span class="mono">E t x → orth x</span>, which their proof has without a rate</td><td class="n">not a number of this model</td><td>{V.stmt('hasMassGap_of_contractsAt')}</td><td><a href="attack.html">the attack</a></td></tr>
</tbody></table></div>
<div class="open-note"><b>What is proved and what is not.</b> In every finite volume the ratio is below one
({V.stmt('FiniteVolumeGap.finite_volume_gap')}), with a constant that tends to one as the volume grows. That it stays
below a fixed number is the open statement: {V.stmt('wordLossContraction')} is the project's one <code>sorry</code>,
and the terminal {V.stmt('JointExistenceWithGap')} is proved from it. The torus below is a model in which the whole
spectrum can be seen; it proves nothing about the terminal.</div>
<h3>Where we think it does (PLAN.md, as written)</h3>
{plan_paragraph('What the record says the gap is', '**What these have in common.**')}
{plan_paragraph('The OpenAI proof, point by point', '**In one line.**')}
{plan_paragraph('The OpenAI proof, point by point', '**On the reference coupling.**')}
</section>

<section id="lab">
<h2>The laboratory: an exact small torus</h2>
<p class="lede">ℤ₂ lattice gauge theory on a two-dimensional torus slice, time continuing as the third direction. A
link carries <span class="mono">±1</span>; a plaquette costs <span class="mono">0</span> or <span class="mono">2</span>.
The transfer step is <span class="mono">T = D K D</span>: <span class="mono">D = e^(−β_s · frustrated plaquettes)</span>
is the spatial plaquettes, <span class="mono">K</span> is the temporal plaquettes with the temporal gauge field
integrated (Gauss's law: only gauge-invariant functions propagate). The letter of one link is
<span class="mono">ℓ = tanh β_t</span>. The spectrum splits into four electric-flux sectors (a flux line round each
period of the torus, or none).</p>
<div class="controls">
<div class="ctl"><label>coupling <span class="mono">β</span> = <b id="bv"></b> (letter <span class="mono">ℓ</span> = <b id="lv"></b>)</label><input type="range" id="beta" min="0.05" max="1.5" step="0.005" value="0.5"></div>
<div class="ctl"><label>spatial coupling <span class="mono">β_s/β_t</span> = <b id="sv"></b> (0: the kinetic step alone)</label><input type="range" id="sfrac" min="0" max="1" step="0.01" value="1"></div>
<div class="ctl"><label>time period <span class="mono">N</span> = <b id="nv"></b></label><input type="range" id="per" min="1" max="24" step="1" value="2"></div>
</div>
<div class="controls"><span class="note" style="margin:0">slice:</span>
<button class="btn" data-sl="2,2">2×2 (4 plaquettes)</button><button class="btn" data-sl="2,3">2×3 (6)</button><button class="btn" data-sl="3,3">3×3 (9)</button>
<span class="note" style="margin:0">couplings:</span>
<button class="btn" data-b="0.25">β = 0.25</button><button class="btn" data-b="0.5">0.5</button><button class="btn" data-b="{blob['betac'] or 0.76}">critical</button><button class="btn" data-b="1">1.0</button></div>
<div class="stats" id="st"></div>
<div class="chart"><h4>The spectrum of the transfer step, sector by sector</h4><div class="cap">Every eigenvalue, divided by the vacuum's. The vacuum is the point at 1 in the no-flux sector. Shaded: the empty interval below it. That interval is the gap.</div><div id="c1"></div>
<div class="legend"><span style="color:var(--c1)"><i></i>no flux</span><span style="color:var(--c2)"><i></i>flux round the first period</span><span style="color:var(--c3)"><i></i>flux round the second</span><span style="color:var(--c4)"><i></i>flux round both</span><span style="color:var(--c5)"><i class="ln"></i>ℓ⁴/λ₁: the Haar letter of the plaquette, in units of the vacuum</span></div></div>
<div class="grid2">
<div class="chart"><h4>The ratio against the coupling</h4><div class="cap">This slice, at the spatial coupling chosen. Computed as you wait; the 3×3 slice takes a few seconds.</div><div id="c2"></div>
<div class="legend"><span style="color:var(--c1)"><i class="ln"></i>λ₂/λ₁, no flux</span><span style="color:var(--c2)"><i class="ln"></i>top flux state over the vacuum</span><span style="color:var(--c5)"><i class="ln"></i>ℓ⁴</span></div></div>
<div class="chart"><h4>The doubling defect of the trace against the period</h4><div class="cap">Z(N) is the sum of λᴺ over the whole spectrum, all four sectors; p(N) = 2 log Z(N) − log Z(2N).</div><div id="c3"></div></div>
</div>
<div class="grid2">
<div class="chart"><h4>The Kerr hole of the top two eigenvalues</h4><div class="cap">x = λ₁ᴺ, y = (the next eigenvalue)ᴺ; 2M = x + y, a² = xy. Coordinates as on the Kerr page. When the two eigenvalues meet the horizons meet.</div><div id="c4"></div>
<div class="legend"><span style="color:var(--c1)"><i class="ln"></i>outer horizon: the vacuum</span><span style="color:var(--c2)"><i class="ln"></i>inner horizon: the next state</span><span style="color:var(--c5)"><i class="ln"></i>ergosurfaces</span></div></div>
<div class="chart"><h4>The spin of that hole against the coupling</h4><div class="cap">a/M = 1/cosh(Nm/2) with m = log(λ₁/next), at the period chosen. a/M = 1 is the extremal hole: no gap.</div><div id="c5"></div></div>
</div>
<h3>Things to try</h3>
<p class="li"><span class="mk">1</span> Put the spatial coupling at 0. The second no-flux eigenvalue is then exactly <span class="mono">ℓ⁴</span>: the plaquette is an eigenfunction of the kinetic step ({V.stmt('PlaquetteLetter.kin_plaquette')}). Raise the spatial coupling and watch the eigenvalue leave the letter.</p>
<p class="li"><span class="mk">2</span> At full spatial coupling compare <span class="mono">λ₂/λ₁</span> with <span class="mono">ℓ⁴</span> at β = 0.25 and at β = 0.5 (the receipt's finding 3, below).</p>
<p class="li"><span class="mk">3</span> On the 3×3 slice move β through the critical coupling. Watch the flux sectors rise to the vacuum, the defect of the trace go to the logarithm of the number of sectors, and the hole go extremal.</p>
<p class="li"><span class="mk">4</span> Change the slice at β = 0.5 and at the critical coupling (the receipt's finding 1).</p>
{V.lean_card(['LetterFlip.heat_eq_evenPart_mul_kin', 'SliceGaussLaw.transfer_gaugeAverage', 'KineticSlice.heat_form_le',
              'FiniteVolumeGap.exists_positive_eigenfunction', 'FiniteVolumeGap.finite_volume_gap',
              'PlaquetteDecay.plaquette_decay', 'LetterFlip.letter_eq_flip', 'LetterFlip.gap_is_extremality',
              'TraceConcentration.Spectrum.Z_sq_sub_Z_two_mul', 'EvenOddTrace.odd_div_even', 'KerrOrbits.double_ratio',
              'HorizonFlip.gapAbove_iff_foldHorizon'],
             CARD_TITLE)}
</section>

<section id="mechanism">
<h2>The mechanism: rapidity per link</h2>
<p class="lede">A step is a flip: each link flips with a fraction, and what survives is the letter. Flips compose as
boosts: with <span class="mono">v = tanh τ</span> the velocity of a pair of eigenvalues, the rapidity
<span class="mono">τ = ½ log(λ₁/λ)</span> adds over the steps of time and over the links of a loop. At zero spatial
coupling a loop of <span class="mono">k</span> links has rapidity <span class="mono">k β*</span> per step, with
<span class="mono">β* = −½ log tanh β</span> the rapidity of one link (for ℤ₂ it is the dual coupling). The spatial
plaquettes are the pull on that walk. The numbers below are what is left of <span class="mono">β*</span> per link on
this torus: for the lightest no-flux state, read against a plaquette (4 links), and for the lightest state with one
flux line, read against the shortest loop round that period. Put the spatial coupling at 0 and both are exactly
<span class="mono">β*</span>.</p>
<div class="stats" id="stm"></div>
<div class="chart"><h4>Rapidity per link against the coupling, on this slice</h4><div class="cap">Computed with the sweep above, at the spatial coupling chosen. Dashed: β*, the rapidity of a free link.</div><div id="cm1"></div>
<div class="legend"><span style="color:var(--c5)"><i class="ln"></i>β* = −½ log tanh β</span><span style="color:var(--c1)"><i class="ln"></i>no flux, per link of a plaquette</span><span style="color:var(--c2)"><i class="ln"></i>one flux line, per link of the shortest loop round the period</span></div></div>
<div class="grid2">
<div class="chart"><h4>The flux line: fraction of β* left per link, by slice</h4><div class="cap">From the receipt <code>scratch_rapidity/</code>, derived from the small-torus run (slices up to 4×5, and 2×2×2 for the four-dimensional theory). One line per coupling.</div><div id="cm2"></div><div class="legend" id="lgm"></div></div>
<div class="chart"><h4>The no-flux state: fraction of β* per link of a plaquette, by slice</h4><div class="cap">Same receipt. Above one, the lightest no-flux state is heavier than a plaquette of free links: it is no longer the plaquette. Values above 3.2 are off the chart.</div><div id="cm3"></div></div>
</div>
<div class="open-note"><b>What this is.</b> The rapidity adds over links as a theorem only at zero spatial coupling.
What a gap uniform in the volume needs, in these terms, is a floor on the rapidity per link in the vacuum's law, for
the plaquette and for a loop round a period. That is the open statement, not a consequence of anything here.</div>
{CARD_MECH}
{MECH}
</section>

<section id="check">
<h2>The check against the receipt</h2>
<p class="lede">The record's run <code>scratch_small_torus/</code> computed the same model in Sage with a 40-digit
check. Its table of <span class="mono">r₀ = λ₂/λ₁</span> in the no-flux sector is read from
<code>RESULTS.md</code> when this page is written; the second number in each cell is computed by this page in your
browser when it opens. They should agree to the digits the receipt prints.</p>
<div class="tbl"><table id="chk"><thead><tr><th>β</th><th>slice</th><th>receipt (RESULTS.md)</th><th>this page (float64)</th><th>agree</th></tr></thead><tbody></tbody></table></div>
<h3>The receipt, as written</h3>
{V.written([s for s in (model, shows) if s], keep=['What it shows'])}
</section>

<section id="not">
<h2>What is not here</h2>
<p class="li"><span class="mk">•</span> The gauge group is ℤ₂. The terminal is about the gauge groups of the submission, and no theorem of the folder is about ℤ₂.</p>
<p class="li"><span class="mk">•</span> The slices have 4, 6 and 9 plaquettes and the theory is three-dimensional. The receipt goes to 20 plaquettes and to one four-dimensional slice (2×2×2); nothing here is a limit in the volume.</p>
<p class="li"><span class="mk">•</span> The numbers are float64 eigenvalues of small matrices: a picture, not a receipt and not a status.</p>
<p class="li"><span class="mk">•</span> No continuum limit. In this model the coupling is a slider; along the submission's family it goes to infinity, where the gap in lattice units closes, as a continuum limit requires (PLAN.md, Γ7).</p>
</section>
'''

    script = r'''
// CORE-BEGIN  (the model of scratch_small_torus/torus_core.py, for two-dimensional torus slices)
function popc(v){ v = v - ((v >>> 1) & 0x55555555); v = (v & 0x33333333) + ((v >>> 2) & 0x33333333); return (((v + (v >>> 4)) & 0x0F0F0F0F) * 0x01010101) >>> 24; }
function wht(a){ const n = a.length; for (let h = 1; h < n; h <<= 1) for (let i = 0; i < n; i += h << 1) for (let j = i; j < i + h; j++){ const x = a[j], y = a[j + h]; a[j] = x + y; a[j + h] = x - y; } return a; }
function buildSlice(L1, L2){
  const site = (x, y) => (x % L1) + L1 * (y % L2), lx = (x, y) => 2 * site(x, y), ly = (x, y) => 2 * site(x, y) + 1;
  const plaq = [];
  for (let y = 0; y < L2; y++) for (let x = 0; x < L1; x++){ let m = 0; [lx(x, y), ly(x + 1, y), lx(x, y + 1), ly(x, y)].forEach(b => { m ^= (1 << b); }); plaq.push(m); }
  const P = plaq.length, mlow = P - 1, N = 1 << mlow;                 // the cycle basis: all plaquettes but the last, then one line per direction
  const S = new Int32Array(N); for (let t = 1; t < N; t++){ const low = t & -t, i = 31 - Math.clz32(low); S[t] = S[t ^ low] ^ plaq[i]; }
  let mx = 0, my = 0; for (let x = 0; x < L1; x++) mx ^= (1 << lx(x, 0)); for (let y = 0; y < L2; y++) my ^= (1 << ly(0, y));
  const frus = new Int32Array(N); for (let c = 0; c < N; c++) frus[c] = popc(c) + (popc(c) & 1);   // the last plaquette is the sum of the others
  return {L1, L2, P, links: 2 * L1 * L2, N, S, lines: [mx, my], frus};
}
function sectorMatrix(sl, bt, bs, e){
  const N = sl.N, ell = Math.tanh(bt), lm = (e & 1 ? sl.lines[0] : 0) ^ (e & 2 ? sl.lines[1] : 0);
  const lam = new Float64Array(N); for (let t = 0; t < N; t++) lam[t] = Math.pow(ell, popc(sl.S[t] ^ lm));
  wht(lam);
  const D = new Float64Array(N); for (let c = 0; c < N; c++) D[c] = Math.exp(-bs * sl.frus[c]);
  const a = []; for (let c = 0; c < N; c++){ const row = new Float64Array(N); for (let k = 0; k < N; k++) row[k] = D[c] * D[k] * lam[c ^ k] / N; a.push(row); }
  return {a, D};
}
// eigenvalues of a real symmetric matrix (lower triangle used): Householder to tridiagonal form, then QL with implicit shifts
function eigs(a){
  const n = a.length, d = new Float64Array(n), e = new Float64Array(n);
  for (let i = n - 1; i > 0; i--){
    const l = i - 1; let h = 0, scale = 0;
    if (l > 0){
      for (let k = 0; k < i; k++) scale += Math.abs(a[i][k]);
      if (scale === 0) e[i] = a[i][l];
      else {
        for (let k = 0; k < i; k++){ a[i][k] /= scale; h += a[i][k] * a[i][k]; }
        let f = a[i][l], g = f >= 0 ? -Math.sqrt(h) : Math.sqrt(h);
        e[i] = scale * g; h -= f * g; a[i][l] = f - g; f = 0;
        for (let j = 0; j < i; j++){ g = 0; for (let k = 0; k <= j; k++) g += a[j][k] * a[i][k]; for (let k = j + 1; k < i; k++) g += a[k][j] * a[i][k]; e[j] = g / h; f += e[j] * a[i][j]; }
        const hh = f / (h + h);
        for (let j = 0; j < i; j++){ f = a[i][j]; e[j] = g = e[j] - hh * f; for (let k = 0; k <= j; k++) a[j][k] -= f * e[k] + g * a[i][k]; }
      }
    } else e[i] = a[i][l];
    d[i] = h;
  }
  e[0] = 0; for (let i = 0; i < n; i++) d[i] = a[i][i];
  for (let i = 1; i < n; i++) e[i - 1] = e[i]; e[n - 1] = 0;
  for (let l = 0; l < n; l++){
    let iter = 0, m;
    do {
      for (m = l; m < n - 1; m++){ const dd = Math.abs(d[m]) + Math.abs(d[m + 1]); if (Math.abs(e[m]) <= 2.3e-16 * dd) break; }
      if (m !== l){
        if (iter++ === 80) break;
        let g = (d[l + 1] - d[l]) / (2 * e[l]), r = Math.hypot(g, 1);
        g = d[m] - d[l] + e[l] / (g + (g >= 0 ? Math.abs(r) : -Math.abs(r)));
        let s = 1, c = 1, p = 0, i;
        for (i = m - 1; i >= l; i--){
          let f = s * e[i]; const b = c * e[i];
          e[i + 1] = (r = Math.hypot(f, g));
          if (r === 0){ d[i + 1] -= p; e[m] = 0; break; }
          s = f / r; c = g / r; g = d[i + 1] - p; r = (d[i] - g) * s + 2 * c * b; d[i + 1] = g + (p = s * r); g = c * r - b;
        }
        if (r === 0 && i >= l) continue;
        d[l] -= p; e[l] = g; e[m] = 0;
      }
    } while (m !== l);
  }
  return Array.from(d).map(v => Math.max(0, v)).sort((x, y) => y - x);
}
function spectrum(sl, bt, bs){ const sec = []; let meanD = 0;
  for (let e = 0; e < 4; e++){ const M = sectorMatrix(sl, bt, bs, e); if (e === 0) meanD = M.D.reduce((s, v) => s + v, 0) / M.D.length; sec.push(eigs(M.a)); }
  return {sec, meanD}; }
function read(sp){ const l1 = sp.sec[0][0], l2 = sp.sec[0][1], flux = Math.max(sp.sec[1][0], sp.sec[2][0], sp.sec[3][0]), next = Math.max(l2, flux);
  return {l1, l2, flux, next, r0: l2 / l1, rflux: flux / l1, rnext: next / l1}; }
// CORE-END
// the lightest state with one flux line, as a rapidity per link of the straight loop round that period
const fluxLink = (sp, sl) => Math.min(-0.5 * Math.log(Math.min(1, sp.sec[1][0] / sp.sec[0][0])) / sl.L1, -0.5 * Math.log(Math.min(1, sp.sec[2][0] / sp.sec[0][0])) / sl.L2);
const C = k => 'var(--c' + k + ')';
const stat = (b, s) => `<div class="stat"><b>${b}</b><span>${s}</span></div>`;
function eqFrame(W, x0, x1, y0, y1, pad = 12){ const s = (W - 2 * pad) / (x1 - x0), Hh = s * (y1 - y0) + 2 * pad; return {W, H: Hh, s, X: v => pad + (v - x0) * s, Y: v => Hh - pad - (v - y0) * s}; }
const SL = {}, slice = (a, b) => SL[a + ',' + b] || (SL[a + ',' + b] = buildSlice(a, b));
let L1 = 2, L2 = 2, SWEEP = null, SWKEY = '', SWTOKEN = 0;
const BETAS = []; for (let b = 0.05; b <= 1.5001; b += 0.05) BETAS.push(+b.toFixed(2));

function draw(){
  const beta = +$('beta').value, sf = +$('sfrac').value, N = +$('per').value, sl = slice(L1, L2), ell = Math.tanh(beta);
  $('bv').textContent = fmt(beta, 3); $('lv').textContent = fmt(ell, 4); $('sv').textContent = fmt(sf, 2); $('nv').textContent = N;
  document.querySelectorAll('[data-sl]').forEach(b => b.classList.toggle('on', b.dataset.sl === L1 + ',' + L2));
  const sp = spectrum(sl, beta, sf * beta), R = read(sp), m = -Math.log(R.rnext);
  const all = [].concat(...sp.sec), Z = n => all.reduce((s, l) => s + Math.pow(l / R.l1, n), 0);
  const p = n => 2 * Math.log(Z(n)) - Math.log(Z(2 * n)), pN = p(N), zN = Z(N), O = (zN * zN - Z(2 * N)) / 2, E = zN * zN - O;
  const spin = 1 / Math.cosh(N * m / 2);
  $('st').innerHTML = stat(sl.P + ' / ' + sl.links, 'plaquettes / links of the slice') + stat(4 * sl.N, 'gauge-invariant states (4 sectors of ' + sl.N + ')')
    + stat(fmt(R.l1), 'λ₁, the vacuum') + stat(fmt(R.r0), 'λ₂/λ₁, no flux') + stat(fmt(R.rflux), 'top flux state / λ₁') + stat(fmt(Math.pow(ell, 4)), 'ℓ⁴, the plaquette\'s letter')
    + stat(fmt(R.l2 / Math.pow(ell, 4)), 'λ₂/ℓ⁴ (≤ 1: the Haar-letter bound)') + stat(fmt(R.l1 / (sp.meanD * sp.meanD)), 'λ₁/⟨1, D1⟩² (≥ 1)') + stat(fmt(m), 'gap per step, −log(next/λ₁)') + stat(fmt(Math.tanh(N * m / 2)), 'velocity 2κr of the hole = tanh(Nm/2)') + stat(fmt(Math.exp(N * m)), 'dilation between the horizons, κ₋/κ₊');
  $('w1').textContent = fmt(R.rnext); $('w2').textContent = 'ℓ⁴ = ' + fmt(Math.pow(ell, 4)) + ' ; λ₂ = ' + fmt(R.l2);
  $('w3').textContent = 'r₋/r₊ = ' + fmt(Math.pow(R.rnext, N)) + ' ; a/M = ' + fmt(spin); $('w4').textContent = 'O/E = ' + fmt(O / E) + ' ; tanh(p/2) = ' + fmt(Math.tanh(pN / 2));
  $('w5').textContent = 'lowest letter energy −log ℓ = ' + fmt(-Math.log(ell));
  { const bs = -0.5 * Math.log(ell), t0 = -0.5 * Math.log(R.r0) / 4, tf = fluxLink(sp, sl);
    $('stm').innerHTML = stat(fmt(bs), 'β*, the rapidity of a free link') + stat(fmt(t0), 'no flux, per link of a plaquette') + stat(fmt(t0 / bs, 3), 'as a fraction of β*')
      + stat(fmt(tf), 'one flux line, per link') + stat(fmt(tf / bs, 3), 'as a fraction of β*') + stat(fmt(Math.tanh(4 * bs)), 'velocity of a free plaquette, tanh(4β*)'); }
  // the spectrum, by sector
  const small = Math.min(...all.filter(l => l / R.l1 > 1e-9).map(l => l / R.l1)), lo = Math.min(1e-2, Math.pow(10, Math.floor(Math.log10(small) - 0.2))), ser = sp.sec.map((s, e) => ({pts: s.map(l => [Math.max(lo, l / R.l1), 3 - e, 'sector ' + ['no flux', 'first period', 'second period', 'both'][e] + ': ' + fmt(l / R.l1)]).filter(q => q[0] > lo), color: C(e + 1), r: 3.6}));
  plot($('c1'), {w: 1100, h: 250, x: {min: lo, max: 1.6, log: true, label: 'eigenvalue / vacuum eigenvalue'}, y: {min: -0.6, max: 3.6, label: '', ticks: [0, 1, 2, 3], fmt: v => ['both', 'second', 'first', 'no flux'][v]},
    xbands: [{x0: R.rnext, x1: 1, label: R.rnext < 0.6 ? 'the gap' : ''}], vlines: [{x: Math.min(1.5, Math.pow(ell, 4) / R.l1), label: 'ℓ⁴/λ₁', color: C(5)}], series: ser,
    marks: [{x: 1, y: 3, label: 'vacuum', color: C(1)}]});
  // the doubling defect against the period
  const A = []; for (let n = 1; n <= 24; n++) A.push([n, Math.max(1e-16, p(n))]);
  plot($('c3'), {x: {min: 1, max: 24, label: 'time period N'}, y: {min: 1e-12, max: 10, log: true, label: 'p(N)'}, vlines: [{x: N, label: 'N', color: 'var(--muted)'}],
    hlines: [{y: Math.log(4), label: 'log 4: four sectors with equal tops', color: C(2)}], series: [{pts: A, line: true, color: C(1)}], marks: [{x: N, y: Math.max(1e-12, pN), label: 'p = ' + fmt(pN, 3), color: C(1)}]});
  // the Kerr hole of the top two eigenvalues, in units M = 1
  { const a = spin, rp = 1 + Math.sqrt(1 - a * a), rm = 1 - Math.sqrt(1 - a * a), F = eqFrame(560, -3.2, 3.2, -2.3, 2.3);
    const curve = rf => { const q = []; for (let k = 0; k <= 240; k++){ const th = k * Math.PI / 120, r = rf(th); q.push([Math.sqrt(r * r + a * a) * Math.sin(th), r * Math.cos(th)]); } return q; };
    const path = (q, c, w, dash) => `<path d="${pathOf(q, F)}Z" fill="none" stroke="${c}" stroke-width="${w}"${dash ? ' stroke-dasharray="5 4"' : ''}/>`;
    let s = `<line class="axis" x1="${F.X(-3.2)}" y1="${F.Y(0)}" x2="${F.X(3.2)}" y2="${F.Y(0)}"/><line class="axis" x1="${F.X(0)}" y1="${F.Y(-2.3)}" x2="${F.X(0)}" y2="${F.Y(2.3)}"/>`;
    s += path(curve(th => 1 + Math.sqrt(1 - a * a * Math.cos(th) ** 2)), C(5), 1.3, true) + path(curve(th => 1 - Math.sqrt(1 - a * a * Math.cos(th) ** 2)), C(5), 1.3, true) + path(curve(() => rp), C(1), 2.2) + path(curve(() => rm), C(2), 2.2);
    s += `<text x="${F.X(-3.1)}" y="${F.Y(2.05)}">a/M = ${fmt(a)}</text><text x="${F.X(-3.1)}" y="${F.Y(1.75)}">r₋/r₊ = ${fmt(rm / rp)}</text>`;
    $('c4').innerHTML = `<svg class="pic" viewBox="0 0 ${F.W} ${F.H.toFixed(0)}" role="img" aria-label="The Kerr hole of the top two eigenvalues">${s}</svg>`; }
  sweep(sl, sf, beta, N);
}
// the sweep in the coupling, computed in pieces so the page stays live
function sweep(sl, sf, beta, N){
  const key = L1 + ',' + L2 + ',' + sf;
  if (key !== SWKEY){ SWKEY = key; SWEEP = []; const token = ++SWTOKEN; let i = 0;
    const step = () => { if (token !== SWTOKEN) return; const t0 = Date.now();
      while (i < BETAS.length && Date.now() - t0 < 40){ const sp = spectrum(sl, BETAS[i], sf * BETAS[i]), R = read(sp); R.tf = fluxLink(sp, sl); SWEEP.push([BETAS[i], R]); i++; }
      drawSweep(+$('beta').value, +$('per').value); if (i < BETAS.length) setTimeout(step, 0); };
    step(); }
  else drawSweep(beta, N);
}
function drawSweep(beta, N){
  const A = SWEEP.map(([b, R]) => [b, Math.max(1e-7, R.r0)]), B = SWEEP.map(([b, R]) => [b, Math.max(1e-7, R.rflux)]), E4 = BETAS.map(b => [b, Math.pow(Math.tanh(b), 4)]);
  const vl = [{x: beta, label: 'β', color: 'var(--muted)'}]; if (D.betac) vl.push({x: D.betac, label: 'critical (receipt)', color: 'var(--open)'});
  plot($('c2'), {x: {min: 0, max: 1.55, label: 'coupling β'}, y: {min: 1e-6, max: 1.5, log: true, label: 'ratio to the vacuum'}, vlines: vl, hlines: [{y: 1, label: '', color: 'var(--muted)'}],
    series: [{pts: E4, line: true, color: C(5), dash: true}, {pts: A, line: true, color: C(1)}, {pts: B, line: true, color: C(2)}]});
  plot($('cm1'), {w: 1100, h: 320, x: {min: 0, max: 1.55, label: 'coupling β'}, y: {min: 1e-4, max: 3, log: true, label: 'rapidity per link'}, vlines: vl,
    series: [{pts: BETAS.map(b => [b, -0.5 * Math.log(Math.tanh(b))]), line: true, color: C(5), dash: true}, {pts: SWEEP.map(([b, R]) => [b, Math.max(1e-4, -0.5 * Math.log(R.r0) / 4)]), line: true, color: C(1)},
      {pts: SWEEP.map(([b, R]) => [b, Math.max(1e-4, R.tf)]), line: true, color: C(2)}]});
  const S = SWEEP.map(([b, R]) => [b, 1 / Math.cosh(-N * Math.log(R.rnext) / 2)]);
  plot($('c5'), {x: {min: 0, max: 1.55, label: 'coupling β'}, y: {min: 0, max: 1.05, label: 'a/M'}, vlines: vl, hlines: [{y: 1, label: 'extremal', color: 'var(--open)'}], series: [{pts: S, line: true, color: C(1)}]});
}
// the check against the receipt's table
function check(){
  const tb = document.querySelector('#chk tbody'), jobs = [];
  D.rows.forEach(r => D.cols.forEach((c, j) => { const mm = /^(\d)×(\d)$/.exec(c); if (mm && (+mm[1]) * (+mm[2]) <= 9) jobs.push({beta: parseFloat(r[0]), a: +mm[1], b: +mm[2], col: c, want: r[j + 1]}); }));
  const run = () => { const j = jobs.shift(); if (!j) return; const R = read(spectrum(slice(j.a, j.b), j.beta, j.beta));
    const digits = (j.want.split('.')[1] || '').length, got = R.r0.toFixed(digits), ok = got === (+j.want).toFixed(digits);
    tb.insertAdjacentHTML('beforeend', `<tr><td class="n">${esc(j.beta)}</td><td class="n">${esc(j.col)}</td><td class="n">${esc(j.want)}</td><td class="n">${R.r0.toPrecision(5)}</td><td><span class="badge ${ok ? 'v-pos' : 'v-neg'}">${ok ? 'agrees' : 'differs'}</span></td></tr>`);
    setTimeout(run, 0); };
  run();
}
let TMR = 0; const later = () => { clearTimeout(TMR); TMR = setTimeout(draw, 0); };
['beta', 'sfrac', 'per'].forEach(id => $(id).addEventListener('input', later));
document.querySelectorAll('[data-sl]').forEach(b => b.addEventListener('click', () => { [L1, L2] = b.dataset.sl.split(',').map(Number); draw(); }));
document.querySelectorAll('[data-b]').forEach(b => b.addEventListener('click', () => { $('beta').value = b.dataset.b; draw(); }));
function drawReceipt(){
  const P = D.rap, cols = ['var(--c1)', 'var(--c3)', 'var(--c6)', 'var(--c5)', 'var(--c2)', 'var(--c4)', 'var(--muted)'], idx = d => P.order.indexOf(d);
  const ser = k => P.betas.map((b, j) => ({pts: P.rows.filter(r => r[1] === b).map(r => [idx(r[0]), Math.min(r[k], 3.2), 'β = ' + b + ', ' + r[0] + ': ' + fmt(r[k], 3)]).sort((u, w) => u[0] - w[0]), color: cols[j % cols.length], line: true}));
  // the line joins the two-dimensional slices only; the 2x2x2 slice (another theory) stands as a dot of its own
  const dots = s => s.map(q => ({pts: q.pts.filter(u => P.order[u[0]].split('x').length === 2), color: q.color, line: true})).concat(s.map(q => ({pts: q.pts, color: q.color, r: 3})));
  const ax = {min: -0.3, max: P.order.length - 0.7, label: 'slice', ticks: P.order.map((d, i) => i), fmt: i => P.order[i]};
  plot($('cm2'), {x: ax, y: {min: 0, max: 1.08, label: 'fraction of β*'}, series: dots(ser(2)), hlines: [{y: 1, label: '', color: 'var(--muted)'}]});
  plot($('cm3'), {x: ax, y: {min: 0, max: 3.3, label: 'fraction of β*'}, series: dots(ser(3)), hlines: [{y: 1, label: 'a plaquette of free links', color: 'var(--muted)'}]});
  $('lgm').innerHTML = P.betas.map((b, j) => `<span style="color:${cols[j % cols.length]}"><i class="ln"></i>β = ${b}</span>`).join('');
}
draw(); drawReceipt(); setTimeout(check, 50);
'''
    anchors = [('where', 'Where the gap lives'), ('lab', 'The laboratory'), ('mechanism', 'The mechanism'), ('check', 'Check against the receipt'), ('not', 'What is not here')]
    foot = V.footer('The spectrum is computed in the browser (float64) for ℤ₂ gauge theory on a small torus, the model of '
                    '<code>scratch_small_torus/</code>: a picture and a model, not a receipt and not a status.')
    V.write('lab.html', V.page('lab.html', 'ym_gap · where the gap lives', anchors, body, foot, blob, script))


if __name__ == '__main__':
    main()
