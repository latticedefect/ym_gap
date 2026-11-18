#!/usr/bin/env python3
"""scripts/modelview.py — write dag/viewer/model.html: the hole, the shells, the flip and the jitterbug in three
dimensions, as a model of flat triangles that turns and moves.

Tom, 2026-11-17: "show me the motion andn the flow a 3d model so the triangles and surfaces like balsa surfaces
recreate that in dimensions for us .. can you picture what is giong on".

Two models are drawn on a canvas, each made of flat triangles shaded by their tilt, turned by dragging:

1. The hole of the fold rung `D` of `YMGap/HorizonFlip.lean` (`M = D/4`, `a² = (D − 1)/4`, horizons `½` and
   `(D − 1)/2`): its two horizons and its two ergosurfaces `M ± √(M² − a² cos² θ)`, in the coordinates
   `ρ = √(r² + a²) sin θ`, `z = r cos θ` of that file's "as drawn" statements, turned about the spin axis. At rung 3 the
   four shells of the face-centred cubic lattice (`shell N`, enumerated here from its definition) stand round it. The
   motion is the partial flip `flipAt u r = r + u(2M − 2r)`.
2. The twelve points `(±1, ±t, 0)` and their cyclic permutations with the eight triangles they carry: at `t = 1` the
   first shell (the cuboctahedron), at `t = 1/φ` the icosahedron, at `t = 0` the octahedron. The Lean statement
   `jitterbug_quartic` is the degree-four moment of one such vertex.

Every picture is computed in the browser (float64) from the formula of a named Lean statement: a picture of the
definition, not a receipt and not a status. What is computed here and is not a Lean statement (that the eight
triangles keep their shape, and where the gaps between them close) is said so on the page. Every status is read from
Lean's output through scripts/viewlib.py. No library: HTML, CSS and JS inline.
Run from the ym_gap folder with /usr/bin/python3 (standard library only)."""
import viewlib as V

H = 'HorizonFlip.'


def not_here(module, starts):
    for d in V.module_doc(module):
        if d['plain'].startswith(starts):
            return f'<details class="wr"><summary><code>YMGap/{module}.lean</code>: {d["h"]}</summary>{d["html"]}</details>'
    return f'<p class="note">No section "{starts}" in the docstring of YMGap/{module}.lean.</p>'


def main():
    s = lambda n: V.stmt(H + n)
    card_hole = V.lean_card([H + n for n in (
        'shell_counts', 'flip_one', 'flip_two', 'flip_sqrt_two', 'flip_sqrt_three_neg', 'shell_eight_eq_two_mul',
        'shell_two_neg', 'flipAt_sub_mass', 'flipAt_half', 'flipAt_third', 'flipAt_two_thirds', 'shells_swap',
        'after_flip_order', 'flip_ergoP', 'ergoP_pole', 'ergoM_pole', 'ergoP_equator', 'ergoM_equator',
        'axisRatioSq_rPlus', 'axisRatioSq_rMinus', 'omegaH_sq', 'fold_flattening', 'foldErgoP_pole',
        'foldErgoP_equator', 'fold_axisRatioSq_outer', 'fold_axisRatioSq_inner', 'foldFlipAt_ergo')],
        'Lean: YMGap/HorizonFlip.lean (the surfaces, the shells, the flip)')
    card_jit = V.lean_card([H + n for n in (
        'jitterbug_quartic', 'quartic_factor', 'golden_rung', 'shell_quartic_sums', 'cubic_hexagonal_cancel',
        'cubic_cancel_twentyfour', 'running_before', 'running_after')],
        'Lean: YMGap/HorizonFlip.lean (the degree-four moments)')
    canvas = ('<canvas id="{id}" style="display:block;width:100%;touch-action:none;cursor:grab;border-radius:8px" '
              'role="img" aria-label="{label}"></canvas>')

    body = f'''
<section id="top">
<h2>The model in three dimensions</h2>
<p class="lede">Two models made of flat triangles, shaded by their tilt like a model cut from sheet. Drag a model to
turn it. The first is the hole of the Kerr page with its surfaces and the shells of points round it, and its motion
is the flip. The second is the twelve nearest neighbours carried by eight triangles that keep their shape. What moves
on this page is a drawing of definitions and identities that are proved; what it is a reading of is said at the
end.</p>
<div class="open-note"><b>What is and is not proved.</b> The cards list each statement with its status, read from
Lean. They are identities about one hole and one lattice. None of them proves the gap for the Wilson theory: the
project's one <code>sorry</code> is {V.stmt('wordLossContraction')} and the terminal {V.stmt('JointExistenceWithGap')}
is proved from it.</div>
</section>

<section id="hole">
<h2>1 · The hole, the shells and the flip</h2>
<p class="lede">The fold rung <span class="mono">D</span> has <span class="mono">M = D/4</span>,
<span class="mono">a² = (D − 1)/4</span>, horizons <span class="mono">½</span> and
<span class="mono">(D − 1)/2</span>. The radius is read as an eigenvalue of the transfer step: the outer horizon is
the vacuum, the inner horizon the edge of the excited spectrum, and the empty shell between them is the gap. The two
ergosurfaces meet the horizons at the poles; at the equator the outer one is at <span class="mono">2M</span> and the
inner one at the centre. The flip <span class="mono">r ↦ 2M − r</span> exchanges the horizons and exchanges the
ergosurfaces; a fraction <span class="mono">u</span> of it is a copy scaled by <span class="mono">1 − 2u</span>
about the sphere <span class="mono">r = M</span>, which the flip fixes. At rung 3 the shells of the face-centred
cubic lattice stand at radii <span class="mono">1, √2, √3, 2</span>. Lengths are drawn in units of
<span class="mono">2M</span>.</p>
<div class="controls">
<div class="ctl"><label>fraction of the flip, <span class="mono">u</span> = <b id="uv"></b></label><input type="range" id="u" min="0" max="1" step="0.005" value="0"></div>
<div class="ctl"><label>rung <span class="mono">D</span> = <b id="dv"></b> (level <span class="mono">q = D − 1</span>)</label><input type="range" id="D" min="3" max="32" step="1" value="3"></div>
</div>
<div class="controls">
<button class="btn" id="play">▶ play the flip</button><button class="btn" id="spin">turn about the spin axis</button>
<button class="btn" data-u="0">u = 0</button><button class="btn" data-u="0.3333">⅓</button><button class="btn" data-u="0.5">½: all on r = M</button><button class="btn" data-u="0.6667">⅔</button><button class="btn" data-u="1">1: flipped</button>
<button class="btn on" id="cut">cut a quarter away</button><button class="btn on" id="showH">horizons</button><button class="btn on" id="showE">ergosurfaces</button><button class="btn on" id="showS">shells (rung 3)</button><button class="btn" id="showT">triangles of the first shell</button>
</div>
<div class="grid2">
<div class="chart"><h4>The model</h4><div class="cap">Coordinates ρ = √(r² + a²) sin θ, z = r cos θ, turned about the axis of the spin. The dashed ring is the equator of the fixed sphere r = M. Faint lines: the path of each shell point under the flip so far.</div>{canvas.format(id='cv1', label='The hole, its surfaces and the shells, in three dimensions')}
<div class="legend"><span style="color:var(--c1)"><i></i>outer horizon; shell of 12 at radius 1</span><span style="color:var(--c2)"><i></i>inner horizon</span><span style="color:var(--c5)"><i></i>ergosurfaces</span><span style="color:var(--c3)"><i></i>shell of 6 (√2)</span><span style="color:var(--c4)"><i></i>shell of 24 (√3)</span><span style="color:var(--c6)"><i></i>shell of 12 (2)</span></div></div>
<div class="chart"><h4>Every radius against the fraction of the flip</h4><div class="cap">Straight lines through (½, M). A negative radius is a point carried through the centre to the other side.</div><div id="c1"></div><div class="stats" id="st1" style="margin-top:10px"></div></div>
</div>
{card_hole}
</section>

<section id="jitterbug">
<h2>2 · The twelve nearest neighbours as eight triangles</h2>
<p class="lede">The twelve points <span class="mono">(±1, ±t, 0)</span>, <span class="mono">(0, ±1, ±t)</span>,
<span class="mono">(±t, 0, ±1)</span>. At <span class="mono">t = 1</span> they are the first shell of the
face-centred cubic lattice, the twelve points that sit on the outer horizon and that the flip carries to the inner
one. They carry eight triangles, one in each octant. Here the model is scaled so that the triangles have side one:
they turn and slide and keep their shape while the six square gaps between them close. The Lean statement is about
one vertex: its degree-four moment on the unit sphere is
<span class="mono">(2/5)(t² + t − 1)(t² − t − 1)/(1 + t²)²</span>, which vanishes at the golden value
<span class="mono">t = 1/φ</span>.</p>
<div class="controls">
<div class="ctl"><label><span class="mono">t</span> = <b id="tv"></b> <span id="tname" class="note" style="margin:0"></span></label><input type="range" id="t" min="0" max="1.2" step="0.002" value="1"></div>
<button class="btn" id="jplay">▶ play</button><button class="btn" id="jspin">turn</button>
<button class="btn" data-t="1">t = 1: first shell</button><button class="btn" data-t="0.6180339887">t = 1/φ</button><button class="btn" data-t="0">t = 0</button><button class="btn on" id="gaps">the twelve triangles of the gaps</button>
</div>
<div class="grid2">
<div class="chart"><h4>The model</h4><div class="cap">Solid: the eight triangles. Pale: the two triangles of each of the six gaps. The strut across each gap is drawn dashed until its length is the side of a triangle.</div>{canvas.format(id='cv2', label='Twelve points carried by eight triangles, in three dimensions')}</div>
<div class="chart"><h4>The degree-four moment of a vertex against t</h4><div class="cap">(1 + t⁴)/(1 + t²)² − 3/5, the two sides of the Lean identity. It is zero where t² + t − 1 = 0 and where t² − t − 1 = 0.</div><div id="c2"></div><div class="stats" id="st2" style="margin-top:10px"></div></div>
</div>
<p class="pic-note">Computed here and not a Lean statement: that the eight triangles are equilateral with the same side for every <span class="mono">t</span> (side² = 2 − 2t + 2t² in the coordinates above), and that the strut across a gap has the length of a side exactly when <span class="mono">t² + t − 1 = 0</span>, the same factor as in the moment. The Lean has the moment identity, its factorisation, and the sums over the shells.</p>
{card_jit}
</section>

<section id="picture">
<h2>3 · What is going on, in words</h2>
<p class="li"><span class="mk">1</span> <b>The radius is an eigenvalue.</b> Read the radius of the hole as an eigenvalue of the transfer step. The outer horizon is the vacuum and the inner horizon is the edge of everything else. A gap with ratio <span class="mono">1/q</span> says exactly that no state sits in the shell between them ({s('gapAbove_iff_foldHorizon')}). That is a restatement of the open inequality, not a proof of it.</p>
<p class="li"><span class="mk">2</span> <b>The flip is the reflection through the time slice.</b> On half-integer radii the flip is the same map as the submission's reflection through a link ({s('flip_is_level')}), the reflection of their proof of reflection positivity. The sphere <span class="mono">r = M</span> is what it fixes; halfway through, every surface and every shell is on it ({s('flipAt_half')}).</p>
<p class="li"><span class="mk">3</span> <b>The twelve neighbours go from the vacuum to the edge.</b> The first shell sits on the outer horizon and lands on the inner one ({s('flip_one')}); the fourth shell lands on the same twelve points from the other side ({s('flip_two')}, {s('shell_eight_eq_two_mul')}). Past the midpoint the order of the shells is reversed ({s('shells_swap')}).</p>
<p class="li"><span class="mk">4</span> <b>The cubic and the hexagonal shells cancel.</b> The degree-four moments of the shells have opposite signs, the cubic shell of 6 against the shells of 12 and 24, and after the flip the two innermost shells cancel exactly ({s('cubic_hexagonal_cancel')}, {s('running_after')}).</p>
<p class="li"><span class="mk">5</span> <b>The hole gets rounder up the ladder.</b> The outer ergosurface reaches <span class="mono">(D − 1)/2</span> at the poles and <span class="mono">D/2</span> at the equator, so its flattening is <span class="mono">1/D</span> ({s('fold_flattening')}); the same <span class="mono">1/D</span> is the inner horizon's share of <span class="mono">2M</span> and the fraction of the flip that puts the ergosphere on a horizon ({s('foldFlipAt_ergo')}).</p>
<p class="li"><span class="mk">6</span> <b>What is a reading.</b> That this hole is the transfer step of the Wilson theory for a physical reason is not proved anywhere; the module says so in its own words, below. The pictures show where the gap would sit and how the reflection moves things across it. They do not show why the shell between the horizons is empty for Yang–Mills.</p>
</section>

<section id="not">
<h2>What is not here</h2>
{not_here('HorizonFlip', 'What is not here')}
</section>
'''

    script = r'''
// ------------------------------------------------------------------ a small canvas renderer: flat triangles, painter's order
const cssRGB = name => { const v = getComputedStyle(document.documentElement).getPropertyValue(name).trim(), m = /^#([0-9a-f]{6})$/i.exec(v); if (!m) return [128, 128, 128]; const n = parseInt(m[1], 16); return [n >> 16, (n >> 8) & 255, n & 255]; };
const mix = (a, b, t) => a.map((x, i) => x + (b[i] - x) * t);
const rgba = (c, a) => `rgba(${Math.round(c[0])},${Math.round(c[1])},${Math.round(c[2])},${a})`;
function scene(canvas, o){
  const S = {az: o.az, el: o.el, scale: o.scale, raf: 0, last: 0};
  let drag = null;
  canvas.addEventListener('pointerdown', e => { drag = [e.clientX, e.clientY, S.az, S.el]; try { canvas.setPointerCapture(e.pointerId); } catch (x) {} canvas.style.cursor = 'grabbing'; });
  canvas.addEventListener('pointermove', e => { if (!drag) return; S.az = drag[2] + (e.clientX - drag[0]) * 0.01; S.el = Math.max(-1.55, Math.min(1.55, drag[3] + (e.clientY - drag[1]) * 0.01)); if (S.redraw) S.redraw(); });
  ['pointerup', 'pointercancel', 'pointerleave'].forEach(n => canvas.addEventListener(n, () => { drag = null; canvas.style.cursor = 'grab'; }));
  S.render = items => {
    const dpr = window.devicePixelRatio || 1, W = canvas.clientWidth || 600, Hh = Math.round(W * 0.86);
    if (canvas.width !== Math.round(W * dpr) || canvas.height !== Math.round(Hh * dpr)){ canvas.width = Math.round(W * dpr); canvas.height = Math.round(Hh * dpr); canvas.style.height = Hh + 'px'; }
    const g = canvas.getContext('2d'); g.setTransform(dpr, 0, 0, dpr, 0, 0); g.clearRect(0, 0, W, Hh);
    const ca = Math.cos(S.az), sa = Math.sin(S.az), ce = Math.cos(S.el), se = Math.sin(S.el), k = Math.min(W, Hh) / 2 / S.scale, cx = W / 2, cy = Hh / 2;
    // the model's z axis is up. Turn about it by az, then tilt by el. Returns [right, up, depth]; a larger depth is farther away.
    const tr = p => { const x = p[0] * ca - p[1] * sa, y = p[0] * sa + p[1] * ca; return [x, p[2] * ce + y * se, y * ce - p[2] * se]; };
    const px = q => [cx + q[0] * k, cy - q[1] * k];
    const Lx = -0.42, Ly = 0.68, Lz = -0.6, edge = cssRGB('--ink'), panel = cssRGB('--panel');
    const list = items.map(it => { const q = it.p.length && typeof it.p[0] === 'number' ? [tr(it.p)] : it.p.map(tr); return {it, q, d: q.reduce((s, v) => s + v[2], 0) / q.length}; });
    list.sort((a, b) => b.d - a.d);
    for (const {it, q} of list){
      if (it.t === 'f'){
        const a = q[0], b = q[1], c = q[2], ux = b[0] - a[0], uy = b[1] - a[1], uz = b[2] - a[2], vx = c[0] - a[0], vy = c[1] - a[1], vz = c[2] - a[2];
        let nx = uy * vz - uz * vy, ny = uz * vx - ux * vz, nz = ux * vy - uy * vx; const nn = Math.hypot(nx, ny, nz) || 1;
        const sh = 0.42 + 0.58 * Math.abs((nx * Lx + ny * Ly + nz * Lz) / nn), col = mix(panel, it.c, 0.25 + 0.75 * sh);
        g.beginPath(); q.forEach((v, i) => { const s = px(v); if (i) g.lineTo(s[0], s[1]); else g.moveTo(s[0], s[1]); }); g.closePath();
        g.fillStyle = rgba(col, it.a === undefined ? 1 : it.a); g.fill();
        if (it.e !== 0){ g.strokeStyle = rgba(mix(it.c, edge, 0.45), (it.e === undefined ? 0.35 : it.e) * (it.a === undefined ? 1 : Math.min(1, it.a + 0.3))); g.lineWidth = it.w || 0.6; g.stroke(); }
      } else if (it.t === 'l'){
        const s0 = px(q[0]), s1 = px(q[1]); g.beginPath(); g.moveTo(s0[0], s0[1]); g.lineTo(s1[0], s1[1]); g.setLineDash(it.dash || []); g.strokeStyle = rgba(it.c, it.a === undefined ? 1 : it.a); g.lineWidth = it.w || 1; g.stroke(); g.setLineDash([]);
      } else { const s0 = px(q[0]); g.beginPath(); g.arc(s0[0], s0[1], it.r || 4, 0, 6.2832); g.fillStyle = rgba(it.c, 1); g.fill(); g.strokeStyle = rgba(panel, 0.9); g.lineWidth = 1; g.stroke(); }
    }
  };
  S.run = step => { if (S.raf) return; const tick = ts => { S.raf = 0; const dt = S.last ? Math.min(0.05, (ts - S.last) / 1000) : 0.016; S.last = ts; if (step(dt)) S.raf = requestAnimationFrame(tick); else S.last = 0; }; S.raf = requestAnimationFrame(tick); };
  return S;
}
const stat = (b, s) => `<div class="stat"><b>${b}</b><span>${s}</span></div>`;
const C = k => 'var(--c' + k + ')';

// ------------------------------------------------------------------ 1. the hole, the shells, the flip
// the shells of the face-centred cubic lattice, from the definition of `shell N`: integer triples in [−2, 2]³ of even sum and norm N
const SHELLS = [2, 4, 6, 8].map(N => { const pts = []; for (let a = -2; a <= 2; a++) for (let b = -2; b <= 2; b++) for (let c = -2; c <= 2; c++) if ((((a + b + c) % 2) + 2) % 2 === 0 && a * a + b * b + c * c === N) pts.push([a, b, c]);
  return {N, r: Math.sqrt(N / 2), pts, quartic: pts.reduce((s, v) => s + 5 * (v[0] ** 4 + v[1] ** 4 + v[2] ** 4) - 3 * (v[0] * v[0] + v[1] * v[1] + v[2] * v[2]) ** 2, 0)}; });
const Hs = {u: 0, D: 3, cut: true, hor: true, ergo: true, shells: true, tris: false, play: false, spin: false, dir: 1};
const S1 = scene($('cv1'), {az: -0.62, el: 0.36, scale: 1.55});   // the quarter cut away faces the viewer
function holeItems(){
  const D = Hs.D, M = D / 4, a2 = (D - 1) / 4, unit = 2 * M, sq = Math.sqrt(Math.max(0, M * M - a2)), rp = M + sq, rm = M - sq;
  const pos = (r, th, ph, uu) => { const rr = r + uu * (2 * M - 2 * r), R = Math.sqrt(rr * rr + a2) * Math.sin(th); return [R * Math.cos(ph) / unit, R * Math.sin(ph) / unit, rr * Math.cos(th) / unit]; };
  const items = [], u = Hs.u, ink = cssRGB('--ink'), muted = cssRGB('--muted');
  const surf = (rf, col, alpha) => { const nt = 14, np = Hs.cut ? 21 : 28, p1 = (Hs.cut ? 1.5 : 2) * Math.PI;
    for (let i = 0; i < nt; i++) for (let j = 0; j < np; j++){ const t0 = i * Math.PI / nt, t1 = (i + 1) * Math.PI / nt, f0 = j * p1 / np, f1 = (j + 1) * p1 / np;
      const A = pos(rf(t0), t0, f0, u), B = pos(rf(t1), t1, f0, u), Cc = pos(rf(t1), t1, f1, u), Dd = pos(rf(t0), t0, f1, u);
      if (i < nt - 1) items.push({t: 'f', p: [A, B, Cc], c: col, a: alpha}); if (i > 0) items.push({t: 'f', p: [A, Cc, Dd], c: col, a: alpha}); } };
  if (Hs.ergo){ const ce = cssRGB('--c5'); surf(th => M + Math.sqrt(Math.max(0, M * M - a2 * Math.cos(th) ** 2)), ce, 0.34); surf(th => M - Math.sqrt(Math.max(0, M * M - a2 * Math.cos(th) ** 2)), ce, 0.5); }
  if (Hs.hor){ surf(() => rp, cssRGB('--c1'), Hs.cut ? 0.93 : 0.6); surf(() => rm, cssRGB('--c2'), 0.97); }
  // the spin axis and the equator of the fixed sphere r = M
  items.push({t: 'l', p: [[0, 0, -1.45], [0, 0, 1.45]], c: muted, a: 0.7, w: 1});
  for (let j = 0; j < 48; j++){ const f0 = j * Math.PI / 24, f1 = (j + 1) * Math.PI / 24; if (j % 2 === 0) items.push({t: 'l', p: [pos(M, Math.PI / 2, f0, 0), pos(M, Math.PI / 2, f1, 0)], c: ink, a: 0.75, w: 1.2}); }
  if (D === 3 && (Hs.shells || Hs.tris)){
    const cols = [cssRGB('--c1'), cssRGB('--c3'), cssRGB('--c4'), cssRGB('--c6')];
    const place = (v, uu) => { const n = Math.hypot(v[0], v[1], v[2]); return pos(n / Math.SQRT2, Math.acos(v[2] / n), Math.atan2(v[1], v[0]), uu); };
    if (Hs.shells) SHELLS.forEach((sh, k) => sh.pts.forEach(v => { items.push({t: 'p', p: place(v, u), r: k === 0 ? 5 : 4, c: cols[k]});
      if (u > 0.01){ const n = 6; for (let i = 0; i < n; i++) items.push({t: 'l', p: [place(v, u * i / n), place(v, u * (i + 1) / n)], c: cols[k], a: 0.35, w: 1}); } }));
    if (Hs.tris) for (const sx of [1, -1]) for (const sy of [1, -1]) for (const sz of [1, -1]) items.push({t: 'f', p: [place([sx, sy, 0], u), place([0, sy, sz], u), place([sx, 0, sz], u)], c: cssRGB('--c5'), a: 0.9, e: 0.9, w: 1});
  }
  return items;
}
function drawHole(){
  const D = Hs.D, M = D / 4, u = Hs.u, F = r => r + u * (2 * M - 2 * r);
  $('uv').textContent = fmt(u, 3); $('dv').textContent = D; $('u').value = u;
  S1.scale = D === 3 && Hs.shells ? 1.62 : 1.25;
  S1.render(holeItems());
  const obj = [{r: 0, n: 'centre', c: C(5)}, {r: 0.5, n: 'r₋ = ½', c: C(2)}, {r: (D - 1) / 2, n: 'r₊ = (D − 1)/2', c: C(1)}, {r: 2 * M, n: 'ergosphere at the equator, 2M', c: C(5)}];
  if (D === 3) SHELLS.forEach((sh, k) => obj.push({r: sh.r, n: 'shell of ' + sh.pts.length + ' (radius ' + fmt(sh.r, 4) + ')', c: C([1, 3, 4, 6][k])}));
  const top = Math.max(2 * M, D === 3 ? 2 : 0) * 1.05;
  plot($('c1'), {x: {min: 0, max: 1, label: 'fraction of the flip, u'}, y: {min: Math.min(-0.6, 2 * M - top), max: top, label: 'radius'}, vlines: [{x: u, label: 'u', color: 'var(--muted)'}],
    hlines: [{y: 0, label: 'the centre', color: 'var(--muted)'}], series: obj.map(o => ({pts: [[0, o.r], [1, 2 * M - o.r]], line: true, color: o.c})),
    marks: [{x: 0.5, y: M, label: 'M = D/4', color: 'var(--ink)'}].concat(obj.map(o => ({x: u, y: F(o.r), label: '', color: o.c})))});
  let h = stat(fmt(1 - 2 * u, 3), 'scale about r = M: 1 − 2u') + stat(fmt(F((D - 1) / 2), 4), 'outer horizon now') + stat(fmt(F(0.5), 4), 'inner horizon now') + stat(fmt(1 / D, 4), 'flattening 1/D');
  if (D === 3) h += SHELLS.map(sh => stat(fmt(F(sh.r), 4), sh.pts.length + ' points, from ' + fmt(sh.r, 4))).join('') + stat(SHELLS.map(sh => sh.quartic).join(', '), 'degree-four sums of the shells (shell_quartic_sums)');
  $('st1').innerHTML = h;
  ['cut', 'showH', 'showE', 'showS', 'showT', 'play', 'spin'].forEach((id, i) => $(id).classList.toggle('on', [Hs.cut, Hs.hor, Hs.ergo, Hs.shells, Hs.tris, Hs.play, Hs.spin][i]));
  $('play').textContent = Hs.play ? '❚❚ pause' : '▶ play the flip';
}
S1.redraw = drawHole;
const stepHole = dt => { if (Hs.play){ Hs.u += Hs.dir * dt * 0.28; if (Hs.u >= 1){ Hs.u = 1; Hs.dir = -1; } if (Hs.u <= 0){ Hs.u = 0; Hs.dir = 1; } } if (Hs.spin) S1.az += dt * 0.45; drawHole(); return Hs.play || Hs.spin; };
$('u').addEventListener('input', () => { Hs.u = +$('u').value; drawHole(); });
$('D').addEventListener('input', () => { Hs.D = +$('D').value; drawHole(); });
document.querySelectorAll('[data-u]').forEach(b => b.addEventListener('click', () => { Hs.u = +b.dataset.u; Hs.play = false; drawHole(); }));
[['cut', 'cut'], ['showH', 'hor'], ['showE', 'ergo'], ['showS', 'shells'], ['showT', 'tris']].forEach(([id, k]) => $(id).addEventListener('click', () => { Hs[k] = !Hs[k]; drawHole(); }));
$('play').addEventListener('click', () => { Hs.play = !Hs.play; drawHole(); S1.run(stepHole); });
$('spin').addEventListener('click', () => { Hs.spin = !Hs.spin; drawHole(); S1.run(stepHole); });

// ------------------------------------------------------------------ 2. the twelve points and their eight triangles
const PHI = (1 + Math.sqrt(5)) / 2;
const Js = {t: 1, gaps: true, play: false, spin: false, dir: -1};
const S2 = scene($('cv2'), {az: 0.55, el: 0.38, scale: 1.25});
const side2 = t => 2 - 2 * t + 2 * t * t;
function jitItems(){
  const t = Js.t, L = Math.sqrt(side2(t)), items = [], wood = cssRGB('--c5'), pale = cssRGB('--c1'), V = (x, y, z) => [x / L, y / L, z / L];
  for (const sx of [1, -1]) for (const sy of [1, -1]) for (const sz of [1, -1]) items.push({t: 'f', p: [V(sx, sy * t, 0), V(0, sy, sz * t), V(sx * t, 0, sz)], c: wood, a: 0.97, e: 0.9, w: 1});
  const closed = Math.abs(2 * t - L) < 0.004 * L, strut = closed ? cssRGB('--sealed') : cssRGB('--open');
  const cyc = (p, k) => k === 0 ? p : k === 1 ? [p[2], p[0], p[1]] : [p[1], p[2], p[0]];
  for (let k = 0; k < 3; k++) for (const s of [1, -1]){
    const P1 = cyc([s, t, 0], k), P2 = cyc([s, -t, 0], k), Q1 = cyc([s * t, 0, 1], k), Q2 = cyc([s * t, 0, -1], k), v = p => V(p[0], p[1], p[2]);
    if (Js.gaps){ items.push({t: 'f', p: [v(P1), v(P2), v(Q1)], c: pale, a: 0.3, e: 0.25}); items.push({t: 'f', p: [v(P1), v(P2), v(Q2)], c: pale, a: 0.3, e: 0.25}); }
    items.push({t: 'l', p: [v(P1), v(P2)], c: strut, w: 2, dash: closed ? [] : [5, 4]});
    [P1, P2, Q1, Q2].forEach(p => items.push({t: 'p', p: v(p), r: 3.2, c: cssRGB('--ink')}));
  }
  return items;
}
function drawJit(){
  const t = Js.t, L = Math.sqrt(side2(t)), lhs = (1 + t ** 4) / (1 + t * t) ** 2 - 3 / 5, rhs = 2 / 5 * ((t * t + t - 1) * (t * t - t - 1)) / (1 + t * t) ** 2;
  $('tv').textContent = fmt(t, 4); $('t').value = t;
  $('tname').textContent = Math.abs(t - 1) < 0.004 ? 'the first shell: a cuboctahedron' : Math.abs(t - 1 / PHI) < 0.004 ? 'an icosahedron: twenty equal triangles' : Math.abs(t) < 0.004 ? 'an octahedron: the triangles meet in pairs' : '';
  S2.render(jitItems());
  const p = []; for (let x = 0; x <= 1.2001; x += 0.01) p.push([x, (1 + x ** 4) / (1 + x * x) ** 2 - 3 / 5]);
  plot($('c2'), {x: {min: 0, max: 1.2, label: 't'}, y: {min: -0.12, max: 0.42, label: 'moment'}, hlines: [{y: 0, label: '', color: 'var(--muted)'}], vlines: [{x: 1 / PHI, label: '1/φ', color: C(3)}, {x: 1, label: 't = 1', color: 'var(--muted)'}],
    series: [{pts: p, line: true, color: C(1)}], marks: [{x: t, y: lhs, label: fmt(lhs, 3), color: C(2)}]});
  $('st2').innerHTML = stat(fmt(lhs, 5), '(1 + t⁴)/(1 + t²)² − 3/5') + stat(fmt(rhs, 5), '(2/5)(t² + t − 1)(t² − t − 1)/(1 + t²)²') + stat(fmt(t * t + t - 1, 4), 't² + t − 1')
    + stat(fmt(Math.sqrt(1 + t * t) / L, 4), 'radius of the twelve points, side 1') + stat(fmt(2 * t / L, 4), 'strut across a gap / side') + stat(fmt(2 / L, 4), 'long diagonal of a gap / side');
  ['gaps', 'jplay', 'jspin'].forEach((id, i) => $(id).classList.toggle('on', [Js.gaps, Js.play, Js.spin][i]));
  $('jplay').textContent = Js.play ? '❚❚ pause' : '▶ play';
}
S2.redraw = drawJit;
const stepJit = dt => { if (Js.play){ Js.t += Js.dir * dt * 0.22; if (Js.t >= 1){ Js.t = 1; Js.dir = -1; } if (Js.t <= 0){ Js.t = 0; Js.dir = 1; } } if (Js.spin) S2.az += dt * 0.45; drawJit(); return Js.play || Js.spin; };
$('t').addEventListener('input', () => { Js.t = +$('t').value; drawJit(); });
document.querySelectorAll('[data-t]').forEach(b => b.addEventListener('click', () => { Js.t = +b.dataset.t; Js.play = false; drawJit(); }));
$('gaps').addEventListener('click', () => { Js.gaps = !Js.gaps; drawJit(); });
$('jplay').addEventListener('click', () => { Js.play = !Js.play; drawJit(); S2.run(stepJit); });
$('jspin').addEventListener('click', () => { Js.spin = !Js.spin; drawJit(); S2.run(stepJit); });
addEventListener('resize', () => { drawHole(); drawJit(); });
drawHole(); drawJit();
'''
    anchors = [('hole', '1 · The hole, the shells, the flip'), ('jitterbug', '2 · Eight triangles'), ('picture', '3 · What is going on'), ('not', 'What is not here')]
    foot = V.footer('The models are computed in the browser (float64) from the definitions of <code>YMGap/HorizonFlip.lean</code>: '
                    'pictures of the definitions, not receipts and not statuses.')
    V.write('model.html', V.page('model.html', 'ym_gap · the model in three dimensions', anchors, body, foot, {}, script))


if __name__ == '__main__':
    main()
