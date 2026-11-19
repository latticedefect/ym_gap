#!/usr/bin/env python3
"""scripts/kerrview.py — write dag/viewer/kerr.html: the Kerr reading of the transfer step, as the Lean states it.

Two modules are drawn. `YMGap/KerrOrbits.lean`: two eigenvalues of the transfer step (to the power of the period) are
the two horizons of a hole with `2M = x + y`, `a² = xy`; the doubled and the tripled trace in units of the odd trace;
the photon-orbit cubic at a real angle and the tripled trace as the same cubic at the imaginary angle; for any finite
spectrum the tripling defect against the doubling defect. `YMGap/HorizonFlip.lean`: the gap inequality of the
transfer step as the horizon function of the fold rung, the two constants `1/q` and `4q/(q+1)²`, the flip
`r ↦ 2M − r` with the shells of the face-centred cubic lattice, and the pencil `1 − λt + 2t²` with its real and
complex horizons. Section 10, the Wick half turn and the Frobenius swap: `YMGap/LadderGap.lean` (the rotation energy
and its Wick rotation), `LadderBridge.lean` (the corner `i`), `FrobeniusPoints.lean` and `SupersingularCounts.lean`
(the curves of trace zero), `Level167Curves.lean` and `Flip167.lean` (Frobenius on the fifteen classes at 167), with
`ssJ167`, `isoNbr167` and `flip167` read from their source when the script runs.

Every picture is computed in the browser (float64) from the formula of a named Lean statement: a picture of the
definition, not a receipt and not a status. Every status is read from Lean's output through scripts/viewlib.py. The
row Γ4 and the row "the horizons and the orbits" are PLAN.md's, shown as written; the two "what is not here"
passages are the module docstrings', shown as written. No library: HTML, CSS and JS inline.
Run from the ym_gap folder with /usr/bin/python3 (standard library only)."""
import viewlib as V


def plan_row(section, sub, first_header, key):
    """One row of a table of PLAN.md, as written: the row whose first cell starts with `key`."""
    s = V.section_of(('PLAN.md',), section)
    if s is None:
        return None, None
    rows = V.table_of(s['text'], first_header)
    for r in rows[1:]:
        if r and r[0].startswith(key):
            return rows[0], r
    return (rows[0] if rows else None), None


def row_html(head, row):
    if not row:
        return '<p class="note">The row was not found in PLAN.md.</p>'
    return ('<div class="tbl"><table><tbody>'
            + ''.join(f'<tr><th style="width:190px">{V.inline(h) or "&nbsp;"}</th><td>{V.inline(c)}</td></tr>'
                      for h, c in zip(head, row))
            + '</tbody></table></div>')


def lean_src(rel):
    with open(V.P(*rel.split('/')), encoding='utf-8') as f:
        return f.read()


def lean_bracket(text, name):
    """The `![ … ]` literal of `def name … :=` in a Lean source, as written (brackets balanced)."""
    import re
    m = re.search(r'^def\s+' + re.escape(name) + r'\b[^\n]*?:=', text, re.M)
    if not m:
        raise SystemExit(f'no def {name}')
    i, depth = text.index('![', m.end()) + 1, 0
    for j in range(i, len(text)):
        depth += {'[': 1, ']': -1}.get(text[j], 0)
        if depth == 0:
            return text[i:j + 1]
    raise SystemExit(f'unbalanced def {name}')


def not_here(module, starts):
    for d in V.module_doc(module):
        if d['plain'].startswith(starts):
            return f'<details class="wr"><summary><code>YMGap/{module}.lean</code>: {d["h"]}</summary>{d["html"]}</details>'
    return f'<p class="note">No section "{starts}" in the docstring of YMGap/{module}.lean.</p>'


def main():
    K, H = 'KerrOrbits.', 'HorizonFlip.'
    g4h, g4 = plan_row('What the record says the gap is', None, '', 'Γ4')
    coh, co = plan_row('The attack', None, 'Between', 'the horizons and the orbits')

    SG = 'SurfaceGravity.'
    CARD_DIL = V.lean_card([SG + n for n in (
        'kappa_ratio', 'gap_eq_log_dilation', 'velocity_eq_kappaOut', 'kappa_mul', 'velocity_eq_zero_iff',
        'velocity_sq_add_spin_sq', 'velocity_param', 'velocity_mul', 'velocity_sq', 'one_sub_velocity_sq',
        'defect_double', 'velocity_one_pow', 'ratio_eq_cayley', 'velocity_cayley', 'velocity_two_state',
        'double_ratio_velocity',
        'triple_ratio_velocity', 'ratio_le_iff_velocity', 'velocity_ge_of_ratio_le', 'fold_velocity', 'fold_kappa',
        'fold_share', 'foldFlipAt_scale', 'velocity_walk_angle', 'velocitySq_pencil',
        'velocitySq_nonpos_iff_ramanujan', 'velocitySq_vacuum', 'sliceRatio_iff_sliceVelocity',
        'familySliceGapInput_iff_velocity')] + ['jointExistenceWithGap_of_surfaceGravity'],
        'Lean: YMGap/SurfaceGravity.lean')
    CARD_BOOST = V.lean_card([SG + n for n in ('time_rest', 'along_rest', 'boost_rest', 'boost_lightcone', 'boost_speed',
                                               'boost_shell', 'boost_flip', 'shift_iterate', 'boost_period',
                                               'velocity_boosted', 'velocity_rest_le_boosted')],
                             'Lean: YMGap/SurfaceGravity.lean, part 5 (on the submission\'s YM/Mink/Boost.lean)')
    import json
    with open(V.P('scratch_lmfdb', 'hecke_11_23.json'), encoding='utf-8') as f:
        h1 = json.load(f)
    with open(V.P('scratch_lmfdb', 'hecke_167.json'), encoding='utf-8') as f:
        h2 = json.load(f)
    HECKE = {'11': [h1['charpolys']['11.2.a.a']], '23': [h1['charpolys']['23.2.a.a']],
             '167': [h2['charpolys']['a'], h2['charpolys']['b']]}
    CARD_RAM = V.lean_card(['SurfaceGravity.velocitySq_nonpos_iff_ramanujan', 'SurfaceGravity.velocitySq_vacuum',
                            'level11_two_ramanujan', 'level11_three_ramanujan', 'Level23.level23_two_ramanujan',
                            'level167_two_ramanujan', 'level167_three_ramanujan', 'Ramanujan167.ramanujan_5_to_43',
                            'Ramanujan167.ramanujan_47_to_97'],
                           'Lean: the bound of Ramanujan on the walk of the classes, and the squared velocity')
    # 10 · the fifteen classes at 167: their invariants, their 2-isogeny neighbours and the flip, read from the source
    import re
    lc_src, fl_src = lean_src('YMGap/Level167Curves.lean'), lean_src('YMGap/Flip167.lean')
    WICK = {'j': [[int(a), int(b)] for a, b in re.findall(r'⟨(\d+),\s*(\d+)⟩', lean_bracket(lc_src, 'ssJ167'))],
            'nbr': json.loads(lean_bracket(lc_src, 'isoNbr167').replace('![', '[')),
            'flip': json.loads(lean_bracket(fl_src, 'flip167'))}
    assert len(WICK['j']) == 15 and len(WICK['nbr']) == 15 and sorted(WICK['flip']) == list(range(15)), WICK
    W_ = 'LadderGap.'
    CARD_WICK = V.lean_card([W_ + 'rotEnergy_wick', W_ + 'wickEnergy_photon', W_ + 'gap_eq_rot_sub_wick',
                             W_ + 'contraction_eq_sech', W_ + 'gap_le_rotEnergy', 'QuaternionLadder.rotEnergy_eq_normSq',
                             'LadderBridge.corner_i', 'FrobeniusPoints.points_1728', 'FrobeniusPoints.points_0',
                             'FrobeniusPoints.trace_167', 'FrobeniusPoints.j_1728', 'FrobeniusPoints.j_0',
                             'SupersingularCounts.points_ofJ1728', 'SupersingularCounts.points_ofJ0',
                             'SupersingularCounts.trace_zero', 'Level167.ssJ167_injective', 'Level167.ssJ167_zero',
                             'Level167.ssJ167_eleven', 'Level167.brandt167_eq_card_isoNbr', 'Level167.flip167_is_frobenius',
                             'Level167.flip167_fixed_iff', 'Flip167.flip167_pairs', 'Flip167.flip167_fixed',
                             'Flip167.brandt167_flip'],
                            'Lean: the rotation and its Wick turn (LadderGap, LadderBridge, QuaternionLadder), the curves '
                            'of trace zero (FrobeniusPoints, SupersingularCounts), Frobenius on the fifteen classes '
                            '(Level167Curves, Flip167)',
                            {W_ + 'rotEnergy_wick': 'Turning the angle to `θ = iu` replaces the rotation by its Wick rotation.',
                             W_ + 'wickEnergy_photon': '**The vacuum.** The Wick-rotated energy vanishes at `u = ½ log q`: the photon.',
                             W_ + 'gap_eq_rot_sub_wick': 'The gap is the unrotated value minus the Wick-rotated value, both at the fold\'s fixed point.',
                             'LadderBridge.corner_i': '**The corner `i`** (the rotation by `π/2`, the time corner): the trace vanishes.',
                             'FrobeniusPoints.trace_167': '**The trace `q + 1 − points` is zero for both**: the ladder value of their Frobenius is `0`, the corner `i`.',
                             'Level167.flip167_is_frobenius': "**`Flip167.lean`'s flip is Frobenius `j ↦ j^167`** on the fifteen supersingular `j`'s.",
                             'Level167.flip167_fixed_iff': 'The flip fixes a class exactly when its curve is defined over `𝔽₁₆₇`.'})
    body = f'''
<section id="top">
<h2>The Kerr reading of the transfer step</h2>
<p class="lede">The transfer step of the lattice theory is a positive self-adjoint operator. Its largest eigenvalue is
the vacuum; the mass gap is the distance, on a logarithmic scale, from the vacuum to the next eigenvalue. In this
folder that pair of eigenvalues is read as the two horizons of a Kerr hole: the outer horizon is the vacuum, the inner
horizon is the edge of the excited spectrum, and the spin <span class="mono">a/M</span> is the contraction factor. The
gap is positive exactly when the horizons are distinct. This page draws the statements of that reading that are
proved in Lean, and says which are restatements of the open inequality.</p>
<div class="open-note"><b>What is and is not proved.</b> The identities on this page are theorems (the cards list each
with its status, read from Lean). They restate the gap inequality; none of them proves it for the Wilson theory. The
project's one <code>sorry</code> is {V.stmt('wordLossContraction')}; the terminal {V.stmt('JointExistenceWithGap')} is proved from it.</div>
<h3>The row of the plan (PLAN.md, Γ4, as written)</h3>
{row_html(g4h, g4)}
</section>

<section id="two">
<h2>1 · Two eigenvalues are two horizons</h2>
<p class="lede">Take the two largest eigenvalues of the transfer step to the power of the time period,
<span class="mono">x ≥ y &gt; 0</span>, and put <span class="mono">2M = x + y</span>, <span class="mono">a² = xy</span>.
Then <span class="mono">r² − 2Mr + a² = (r − x)(r − y)</span>: the horizons are the eigenvalues. With
<span class="mono">x/y = e^{{Nm}}</span> (<span class="mono">m</span> the gap of one step, <span class="mono">N</span> the
period) the spin is <span class="mono">a/M = 1/cosh(Nm/2)</span>. Here the vacuum is normalised to
<span class="mono">x = 1</span>.</p>
<div class="controls"><div class="ctl"><label>spin <span class="mono">a/M</span> = <b id="spv"></b>, that is
<span class="mono">Nm</span> = <b id="nmv"></b></label><input type="range" id="sp" min="0.02" max="1" step="0.002" value="0.9428"></div>
<button class="btn" data-sp="0.9428">rung 3 (q = 2): a/M = 2√2/3</button><button class="btn" data-sp="0.8660">rung 4 (q = 3): √3/2</button><button class="btn" data-sp="1">extremal: a = M</button></div>
<div class="stats" id="st1"></div>
<div class="grid2">
<div class="chart"><h4>The horizon function</h4><div class="cap">Its two roots are the eigenvalues. No eigenvalue of the step lies strictly between them: that interval is the gap.</div><div id="c1"></div></div>
<div class="chart"><h4>Doubling and tripling against the gap</h4><div class="cap">The trace over two states, wound twice and three times, over its square and its cube.</div><div id="c2"></div>
<div class="legend"><span style="color:var(--c1)"><i class="ln"></i>a/M = 1/cosh(Nm/2)</span><span style="color:var(--c3)"><i class="ln"></i>Z(2N)/Z(N)² = 1 − ½(a/M)²</span><span style="color:var(--c2)"><i class="ln"></i>Z(3N)/Z(N)³ = 1 − ¾(a/M)²</span></div></div>
</div>
<div class="eq">in units of the odd trace xy, with s = 4M²/a² = (x + y)²/(xy):
  even trace   x² + xy + y² = (s − 1)·xy          hexagonal form, order 3
  doubled      x² + y²      = (s − 2)·xy          square form, the horizon quadratic, order 4
  tripled      x³ + y³      = (s − 3)·xy·(x + y)  the photon-orbit cubic, order 6</div>
{V.lean_card([K + 'horizon_factor', K + 'ladder_ge_four', K + 'ladder_eq_four_iff', K + 'even_form', K + 'square_form',
              K + 'cubic_form', K + 'double_ratio', K + 'triple_ratio', K + 'spin_param'], 'Lean: YMGap/KerrOrbits.lean, part 1')}
</section>

<section id="hole">
<h2>2 · The hole: horizons, ergosurfaces and photon orbits</h2>
<p class="lede">The same hole in units <span class="mono">M = 1</span>, at the spin chosen above. The horizons are
<span class="mono">M ± √(M² − a²)</span>; the two ergosurfaces are <span class="mono">M ± √(M² − a² cos² θ)</span>; a
circular photon orbit in the equatorial plane solves <span class="mono">r (r − 3M)² = 4a²M</span>. At zero spin the
horizon is at <span class="mono">2M</span> and the orbit at <span class="mono">3M</span>. At
<span class="mono">a = M</span> (coinciding eigenvalues, no gap) the horizon and one orbit meet at
<span class="mono">M</span>, and the other orbit is at <span class="mono">4M</span>.</p>
<div class="grid2">
<div class="chart"><h4>Meridian section</h4><div class="cap">Coordinates ρ = √(r² + a²) sin θ, z = r cos θ (those of the horizon file's "as drawn" statements). Dots on the equator: the three roots of the orbit cubic.</div><div id="c3"></div>
<div class="legend"><span style="color:var(--c1)"><i class="ln"></i>outer horizon r₊</span><span style="color:var(--c2)"><i class="ln"></i>inner horizon r₋</span><span style="color:var(--c5)"><i class="ln"></i>ergosurfaces</span><span style="color:var(--c3)"><i></i>photon orbits</span><span style="color:var(--muted)"><i></i>third root of the cubic</span></div></div>
<div class="chart"><h4>Every radius against the spin</h4><div class="cap">The orbit cubic has three real roots for a ≤ M; the smallest stays inside the inner horizon.</div><div id="c4"></div>
<div class="legend"><span style="color:var(--c1)"><i class="ln"></i>r₊</span><span style="color:var(--c2)"><i class="ln"></i>r₋</span><span style="color:var(--c3)"><i class="ln"></i>orbit roots 4M cos² φ</span><span style="color:var(--c5)"><i class="ln"></i>ergosphere at the equator, 2M</span></div></div>
</div>
<div class="stats" id="st2"></div>
<p class="pic-note">The orbit condition is the formula with these symbols. No metric is in the Lean file, and the names "prograde" and "retrograde" are the usual ones for the two outer roots, not statements of it.</p>
{V.lean_card([K + 'photonOrbit_of_angle', K + 'schwarzschild_horizon', K + 'schwarzschild_orbit', K + 'extremal_meet',
              K + 'extremal_retrograde', H + 'flip_ergoP', H + 'ergoP_pole', H + 'ergo_touch', H + 'axisRatioSq_rPlus',
              H + 'axisRatioSq_rMinus'], 'Lean: the orbits (KerrOrbits, part 2) and the ergosurfaces (HorizonFlip, rung 3)')}
</section>

<section id="cubic">
<h2>3 · One cubic, at a real and at an imaginary angle</h2>
<p class="lede">The cubic is <span class="mono">u³ − 3u</span>. At a real angle,
<span class="mono">u = 2cos φ</span>, it is <span class="mono">2cos 3φ</span>, and
<span class="mono">r = 4M cos² φ = M u²</span> is a photon orbit when <span class="mono">cos² 3φ = a²/M²</span>. At an
imaginary angle, <span class="mono">u = 2cosh τ</span>, it is <span class="mono">2cosh 3τ</span>, and the tripled trace
of the pair is <span class="mono">g³ (u³ − 3u)</span>. For the hole of two eigenvalues the two angles are tied by
<span class="mono">cos² 3φ · cosh² τ = 1</span>: the orbit and the tripled trace are the same cubic on the two sides of
<span class="mono">|u| = 2</span>.</p>
<div class="grid2">
<div class="chart"><h4>Real angle: the orbits</h4><div class="cap">u = 2cos φ in [−2, 2]. The cubic meets the two lines ±2a/M at six points; r = M u² takes three values.</div><div id="c5"></div></div>
<div class="chart"><h4>Imaginary angle: the tripled trace</h4><div class="cap">u = 2cosh τ = 2M/a ≥ 2. The dot is this hole: (x³ + y³)/g³ = 2cosh 3τ.</div><div id="c6"></div></div>
</div>
<div class="stats" id="st3"></div>
{V.lean_card([K + 'cheb3_cos', K + 'cheb3_cosh', K + 'triple_param', K + 'orbit_param', K + 'ladder_two', K + 'ladder_three'],
             'Lean: YMGap/KerrOrbits.lean, part 2')}
<h3>The row of the plan (PLAN.md, "The connections that are theorems", as written)</h3>
{row_html(coh, co)}
</section>

<section id="rung">
<h2>4 · The gap inequality is the horizon function of the transfer step</h2>
<p class="lede">The gap above the vacuum, with ratio <span class="mono">κ</span>, says that the spectrum of the transfer
step <span class="mono">T = e^{{−2ℓH}}</span> lies in <span class="mono">[0, κ] ∪ {{1}}</span>, that is
<span class="mono">(1 − T)(κ − T) ≥ 0</span>. For the fold rung <span class="mono">D = q + 1</span>
(<span class="mono">M = D/4</span>, <span class="mono">a² = (D − 1)/4</span>, horizons <span class="mono">½</span> and
<span class="mono">q/2</span>) that polynomial at <span class="mono">κ = 1/q</span> is the horizon function evaluated at
<span class="mono">(q/2)T</span>. Two constants appear and are not the same: <span class="mono">κ = r₋/r₊ = 1/q</span>
(no state between the horizons) and <span class="mono">κ = (a/M)² = 4q/(q + 1)²</span> (what a Hecke step at
<span class="mono">q</span> gives). The first is the stronger.</p>
<div class="controls"><div class="ctl"><label>level <span class="mono">q</span> = <b id="qv"></b>, rung <span class="mono">D = q + 1</span> = <b id="dv"></b></label><input type="range" id="q" min="2" max="12" step="1" value="2"></div>
<div class="ctl"><label>a test eigenvalue of the step, <span class="mono">t</span> = <b id="tv"></b></label><input type="range" id="t" min="0" max="1" step="0.005" value="0.7"></div></div>
<div class="stats" id="st4"></div>
<div class="grid2">
<div class="chart"><h4>The gap polynomial on the eigenvalue of the step</h4><div class="cap">(1 − T)(1/q − T). Shaded: between the horizons, where it is negative. Dashed: the Hecke-step constant (a/M)².</div><div id="c7"></div></div>
<div class="chart"><h4>The two constants against the level</h4><div class="cap">1/q ≤ 4q/(q + 1)², with equality only at q = 1.</div><div id="c8"></div>
<div class="legend"><span style="color:var(--c2)"><i class="ln"></i>r₋/r₊ = 1/q</span><span style="color:var(--c1)"><i class="ln"></i>(a/M)² = 4q/(q + 1)²</span><span style="color:var(--c3)"><i class="ln"></i>a/M = 2√q/(q + 1)</span></div></div>
</div>
<div class="open-note">These are restatements of the open inequality at particular values of <span class="mono">κ</span>,
not proofs of it (the module's own words). {V.stmt('GapAbove')} is the predicate; that the Wilson theory's limit
satisfies it at some <span class="mono">κ &lt; 1</span> is the open statement of the project.</div>
{V.lean_card([H + 'horizon_eq_gap', H + 'gapAbove_half_iff_horizon', H + 'gapAbove_iff_foldHorizon', H + 'heckeFactor_sq',
              H + 'gapAbove_of_heckeStep', H + 'inv_le_spin_sq', H + 'fold_horizon', H + 'fold_spin_sq', H + 'spin_sq',
              'exists_isHeckeStep_iff', 'WilsonPencil.metric_nonneg_iff_contract'],
             'Lean: YMGap/HorizonFlip.lean (the gap as the horizon function), HeckeStep, WilsonPencil')}
</section>

<section id="flip">
<h2>5 · The flip r ↦ 2M − r, and the shells round the rung-3 hole</h2>
<p class="lede">Rung 3 (<span class="mono">q = 2</span>): <span class="mono">2M = 3/2</span>,
<span class="mono">a² = ½</span>, horizons <span class="mono">r₋ = ½</span>, <span class="mono">r₊ = 1</span>. The flip
<span class="mono">r ↦ 2M − r</span> exchanges the horizons, fixes <span class="mono">M</span> and leaves the horizon
function unchanged. On half-integer radii it is <span class="mono">k ↦ 3 − k</span>, the same map as the submission's
time reflection through a link with base 2, the reflection of their proof of reflection positivity. The shells of
the face-centred cubic lattice have <span class="mono">12, 6, 24, 12</span> points at radii
<span class="mono">1, √2, √3, 2</span>. A fraction <span class="mono">u</span> of the flip is
<span class="mono">r + u(2M − 2r)</span>: a copy scaled by <span class="mono">1 − 2u</span> about
<span class="mono">M</span>.</p>
<div class="controls"><div class="ctl"><label>fraction of the flip, <span class="mono">u</span> = <b id="uv"></b></label><input type="range" id="u" min="0" max="1" step="0.005" value="0"></div>
<button class="btn" data-u="0">u = 0</button><button class="btn" data-u="0.3333">u = 1/3</button><button class="btn" data-u="0.5">u = 1/2: all at M</button><button class="btn" data-u="0.6667">u = 2/3</button><button class="btn" data-u="1">u = 1: flipped</button></div>
<div class="grid2">
<div class="chart"><h4>The radii, as circles</h4><div class="cap">Solid: a positive radius. Dashed: a negative radius (through the centre), drawn at its size.</div><div id="c9"></div>
<div class="legend"><span style="color:var(--c1)"><i class="ln"></i>r₊, and the first shell of 12</span><span style="color:var(--c2)"><i class="ln"></i>r₋</span><span style="color:var(--c5)"><i class="ln"></i>ergosphere 2M and the centre</span><span style="color:var(--c3)"><i class="ln"></i>shells of 6, 24, 12</span></div></div>
<div class="chart"><h4>Every radius against the fraction</h4><div class="cap">Straight lines through (½, M). Past the midpoint the order of the radii is reversed.</div><div id="c10"></div></div>
</div>
<div class="stats" id="st5"></div>
{V.lean_card([H + 'horizon_flip', H + 'flip_is_level', H + 'flip_four', H + 'shell_counts', H + 'flipAt_sub_mass',
              H + 'flipAt_third', H + 'flipAt_two_thirds', H + 'shells_swap', H + 'after_flip_order',
              H + 'cubic_hexagonal_cancel', H + 'running_after', H + 'loopTr_rev'],
             'Lean: YMGap/HorizonFlip.lean (the flip, the shells, the reversed Wilson loop)')}
</section>

<section id="spectrum">
<h2>6 · Any finite spectrum: the tripling defect against the doubling defect</h2>
<p class="lede">With more than two eigenvalues the horizon and the orbit are not defined, and these statements still
hold. <span class="mono">Z(N) = Σ λᵢᴺ</span>; the doubling defect is
<span class="mono">p = 2 log Z(N) − log Z(2N)</span>, the tripling defect
<span class="mono">p₃ = 3 log Z(N) − log Z(3N)</span>, and <span class="mono">O = ½(Z(N)² − Z(2N))</span> is the odd
trace of two copies. Then <span class="mono">2·Z·O ≤ Z³ − Z(3N) ≤ 3·Z·O</span>, so
<span class="mono">1 − e^{{−p}} ≤ 1 − e^{{−p₃}} ≤ (3/2)(1 − e^{{−p}})</span>: the two windings measure the same quantity
within the factor 3/2. The submission's blocks are odd and at least 3; the trace route so far uses doublings.</p>
<div class="controls"><div class="ctl"><label>gap of one step, <span class="mono">m</span> = <b id="mv"></b></label><input type="range" id="m" min="0.02" max="1.5" step="0.01" value="0.35"></div>
<div class="ctl"><label>excited states (a tower <span class="mono">e^{{−m j}}</span>, each <span class="mono">j</span> with multiplicity <span class="mono">j</span>): <b id="kv"></b></label><input type="range" id="k" min="1" max="30" step="1" value="6"></div>
<div class="ctl"><label>period <span class="mono">N</span> = <b id="nv"></b></label><input type="range" id="n" min="1" max="40" step="1" value="6"></div></div>
<div class="stats" id="st6"></div>
<div class="chart"><h4>The two defects against the period</h4><div class="cap">A model spectrum chosen with the sliders, not the Wilson theory's. The middle curve stays between the other two at every period.</div><div id="c11"></div>
<div class="legend"><span style="color:var(--c3)"><i class="ln"></i>1 − e^(−p), doubling</span><span style="color:var(--c2)"><i class="ln"></i>1 − e^(−p₃), tripling</span><span style="color:var(--c1)"><i class="ln"></i>(3/2)(1 − e^(−p))</span></div></div>
<div class="open-note">Not obtained (the module's words): a recursion for the tripling defect, the counterpart of
<span class="mono">p_double_le</span>; and nothing on input (a) of the time-defect route.</div>
{V.lean_card([K + 'triple_ge', K + 'triple_le', K + 'defect_between', K + 'p_le_p3', K + 'p3_nonneg',
              'EvenOddTrace.odd_div_even', 'EvenOddTrace.oddTr_nonneg'], 'Lean: YMGap/KerrOrbits.lean, part 3, and EvenOddTrace')}
</section>

<section id="pencil">
<h2>7 · Real and complex horizons at the prime two</h2>
<p class="lede">The Hecke pencil at <span class="mono">q = 2</span> is <span class="mono">1 − λt + 2t²</span>. At the
vacuum's eigenvalue <span class="mono">λ = q + 1 = 3</span> it is twice the horizon function of rung 3, with roots
<span class="mono">½</span> and <span class="mono">1</span>. A real horizon exists exactly when
<span class="mono">λ² ≥ 8</span>. For <span class="mono">λ² &lt; 8</span> the two roots are complex with squared modulus
<span class="mono">½ = a²</span>: they lie on the circle of the spin. The thesis records the reading of the muon and
the tau as real horizons as an identification; that a real horizon makes a particle unstable is not a statement of
the Lean file or of the thesis passage.</p>
<div class="controls"><div class="ctl"><label><span class="mono">λ</span> = <b id="lv"></b></label><input type="range" id="lam" min="0" max="4" step="0.005" value="1"></div>
<button class="btn" data-lam="1">λ = 1</button><button class="btn" data-lam="2.8284">λ = 2√2: the edge</button><button class="btn" data-lam="3">λ = 3: the vacuum</button></div>
<div class="grid2">
<div class="chart"><h4>The roots in the complex plane</h4><div class="cap">The circle has radius 1/√2. Complex roots stay on it; real roots leave it in a pair with product ½.</div><div id="c12"></div></div>
<div class="chart"><h4>The pencil on the real axis</h4><div class="cap">1 − λt + 2t² for real t.</div><div id="c13"></div></div>
</div>
<div class="stats" id="st7"></div>
{V.lean_card([H + 'two_mul_horizon', H + 'pencilTwo_three', H + 'real_horizon_iff', H + 'complex_horizon',
              H + 'electron_no_real_horizon', H + 'muon_horizons', H + 'tau_horizons', H + 'lepton_masses'],
             'Lean: YMGap/HorizonFlip.lean (the pencil at the prime two)')}
</section>

<section id="dilation">
<h2>8 · The dilation between the horizons: the surface gravity</h2>
<p class="lede">The surface gravities of the hole are <span class="mono">κ± = (r₊ − r₋)/(2(r±² + a²))</span>. Time
at a horizon runs as a dilation of the two light-cone coordinates at the rate <span class="mono">κ</span>. For the
hole of two eigenvalues <span class="mono">κ₋/κ₊ = r₊/r₋ = x/y</span>: the dilation between the horizons is the ratio
of the eigenvalues, so <span class="mono">log(κ₋/κ₊) = N·m</span>, the gap times the period. One number,
<span class="mono">v = 2κ₊r₊ = 2κ₋r₋ = (x − y)/(x + y) = tanh(Nm/2)</span>, is the other side of the spin:
<span class="mono">v² + (a/M)² = 1</span>. It is zero exactly at the extremal hole (no gap). The same number is one
minus twice the inner horizon's share <span class="mono">1/D</span>, the scale of the partial flip at the fraction
<span class="mono">1/D</span>, and <span class="mono">−cos 2θ</span> for the walk angle
<span class="mono">cos² θ = 1/(q + 1)</span>: the distance of that angle from <span class="mono">π/4</span>.</p>
<div class="controls"><div class="ctl"><label>spin <span class="mono">a/M</span> = <b id="spv2"></b>, that is
<span class="mono">Nm</span> = <b id="nmv2"></b> (the same hole as in section 1)</label><input type="range" id="sp2" min="0.02" max="1" step="0.002" value="0.9428"></div></div>
<div class="stats" id="st8"></div>
<div class="grid2">
<div class="chart"><h4>The spin and the velocity are the two sides of one angle</h4><div class="cap">The point (a/M, v) on the unit circle. Small dots: the fold rungs D = q + 1, at (2√q/(q + 1), (q − 1)/(q + 1)). The angle from the horizontal axis is 2(θ − π/4).</div><div id="c14"></div></div>
<div class="chart"><h4>Winding the period composes the velocity</h4><div class="cap">k windings of the period give tanh(k·Nm/2): each step composes by (v₁ + v₂)/(1 + v₁v₂). The rapidity Nm/2 is additive. Doubling squares the doubling defect: d ↦ d²/(2(1 − d)²).</div><div id="c15"></div></div>
</div>
<div class="chart"><h4>The squared velocity of the Hecke pencil 1 − λz + qz²</h4><div class="cap">v² = 1 − 4q/λ² at the level q chosen in section 4. Shaded: λ² ≤ 4q, the Ramanujan bound, where the horizons are complex and the boost is a rotation. The vacuum λ = q + 1 has real horizons.</div><div id="c16"></div></div>
<h3>Only the vacuum is a boost: the Hecke eigenvalues from LMFDB</h3>
<p>The eigenvalues of the Hecke step at the prime <span class="mono">p</span> on the classes at levels 11, 23 and 167:
the vacuum <span class="mono">p + 1</span> and the eigenvalues of the weight-2 newforms of that level, read from LMFDB
(the files of <code>scratch_lmfdb/</code>, with their queries). Each is drawn as
<span class="mono">λ/(2√p)</span>. Inside the band <span class="mono">|λ| ≤ 2√p</span> the squared velocity
<span class="mono">1 − 4p/λ²</span> is not positive: the horizons are complex and the step turns the mode. The vacuum
is outside the band at every prime: it is the one mode with a real velocity,
<span class="mono">(p − 1)/(p + 1)</span>. The prime equal to the level is left out.</p>
<div class="controls"><span class="note" style="margin:0">level:</span><button class="btn" data-lv="11">11 (one newform, dimension 1)</button><button class="btn" data-lv="23">23 (dimension 2)</button><button class="btn on" data-lv="167">167 (dimensions 2 and 12)</button></div>
<div class="chart"><h4>λ/(2√p) at the primes below 100</h4><div class="cap">Dots inside the shaded band: the newform eigenvalues (roots of LMFDB's characteristic polynomials, found here in float64). Upper dots: the vacuum, cosh(½ log p). Hover a dot for its angle.</div><div id="c19"></div>
<div class="legend"><span style="color:var(--c1)"><i></i>newform eigenvalues: the step turns them</span><span style="color:var(--c2)"><i></i>the vacuum, p + 1: a boost</span></div></div>
<div class="stats" id="st19"></div>
{CARD_RAM}
<div class="open-note">These are identities between statements already in the folder. The door
{V.stmt('jointExistenceWithGap_of_surfaceGravity')} asks for a floor <span class="mono">tanh(Δ a_N/2)</span> on the
velocity of every pair (vacuum, other eigenvalue) along the family; its input
{V.stmt('SurfaceGravity.FamilySliceVelocityInput')} is equivalent to the input of the slice-gap door and is open. It
does not carry the gap to the Riemann hypothesis: in rh-lean (<code>RH.KerrComplexTime.rh_iff_corner_temperature</code>,
read there, not in this folder's reading) the Riemann hypothesis is a statement about the corner line
<span class="mono">r = M</span> of the rungs <span class="mono">2 &lt; D ≤ 4</span> as the hole is cooled toward
extremal; the gap is that the hole of the transfer step is not extremal.</div>
{CARD_DIL}
</section>

<section id="theirs">
<h2>9 · The same pair in their proof: a boost, and the time reflection</h2>
<p class="lede">The submission's proof has no surface gravity and no thermal statement. It has the boost, in the
reconstruction of the field theory (P8): a boost of rapidity <span class="mono">r</span> sends time to
<span class="mono">cosh r · time + sinh r · along</span>, rapidities add, and the speed of a Lorentz transformation
is <span class="mono">tanh</span> of its rapidity. The pair of eigenvalues <span class="mono">x = a e^τ</span>,
<span class="mono">y = a e^(−τ)</span> is that boost applied to a vector at rest of length
<span class="mono">a</span>. In their Lean the time reflection <span class="mono">Θ</span> reverses a boost: a boost
generator anticommutes with it and a rotation generator commutes with it. The same reflection is the one of
reflection positivity at the start of their proof.</p>
<div class="tbl"><table><thead><tr><th>the hole of two eigenvalues</th><th>their boost</th><th>Lean here</th></tr></thead><tbody>
<tr><td>horizons <span class="mono">x</span>, <span class="mono">y</span></td><td>light-cone components, time ± along, of the boosted vector</td><td>{V.stmt('SurfaceGravity.boost_lightcone')}</td></tr>
<tr><td>mass <span class="mono">M = (x + y)/2</span>; half the distance between the horizons</td><td>time component <span class="mono">a cosh τ</span>; component along the boost <span class="mono">a sinh τ</span></td><td>{V.stmt('SurfaceGravity.boost_rest')}</td></tr>
<tr><td>spin squared <span class="mono">a² = xy</span>; <span class="mono">a/M</span></td><td>the mass shell time² − along² = a²; one over the Lorentz factor</td><td>{V.stmt('SurfaceGravity.boost_shell')}</td></tr>
<tr><td>velocity <span class="mono">2κr</span></td><td>speed, along over time, <span class="mono">tanh τ</span></td><td>{V.stmt('SurfaceGravity.boost_speed')}</td></tr>
<tr><td>the flip <span class="mono">r ↦ 2M − r</span></td><td>the boost of rapidity <span class="mono">−τ</span>: the reversal by <span class="mono">Θ</span></td><td>{V.stmt('SurfaceGravity.boost_flip')}</td></tr>
<tr><td><span class="mono">N</span> steps of the transfer step on the pair</td><td><span class="mono">N</span> applications of the boost of one step</td><td>{V.stmt('SurfaceGravity.boost_period')}</td></tr>
<tr><td>complex horizons, inside the Ramanujan bound</td><td>a rotation: the Euclidean circle time² + along² = a²</td><td>{V.stmt('SurfaceGravity.velocitySq_nonpos_iff_ramanujan')}</td></tr>
</tbody></table></div>
<div class="controls"><div class="ctl"><label>spin <span class="mono">a/M</span> = <b id="spv3"></b>, rapidity <span class="mono">τ = Nm/2</span> = <b id="tauv3"></b> (the same hole as in section 1)</label><input type="range" id="sp3" min="0.02" max="1" step="0.002" value="0.9428"></div></div>
<div class="grid2">
<div class="chart"><h4>The boosted vector on its mass shell</h4><div class="cap">Units a = 1. Solid curve: the mass shell time² − along² = 1, on which the boost moves the vector from rest. Dashed circle: the Euclidean rotation. Dotted lines: the light cone; the two projections on it are the horizons x and y. The hollow point is the flip. Small dots: 2, 3, 4 applications of the boost.</div><div id="c17"></div></div>
<div class="chart"><h4>Their statements, as read</h4><div class="cap">The submission's Lean is not in this folder's reading; these names are theirs and carry no status here.</div>
<div class="tbl" style="margin-top:6px"><table><tbody>
<tr><th>YM/Mink/Boost.lean</th><td><code>Ray.shift</code>, <code>newClock</code>, <code>newProjection</code>: the boost; <code>adds</code>, <code>boost_add</code>: rapidities add; <code>staysM</code>: the Minkowski square is kept</td></tr>
<tr><th>YM/Next/BOUNDARY/Decomposition.lean</th><td><code>speed</code>, <code>rapidity = artanh speed</code>; <code>undo_reduce</code>: a Lorentz transformation is three axis boosts and a spatial rotation</td></tr>
<tr><th>Coordinates.lean</th><td><code>theta</code>: the time reflection; <code>B_star</code>, <code>time_parity</code>: the boost generator is symmetric and anticommutes with it; <code>mat_dual</code></td></tr>
<tr><th>Derived.lean</th><td><code>boostLike</code>, <code>spaceLikeGen</code>, <code>tangent_parts</code>: every generator is a part that commutes with the reflection (a rotation) and a part that anticommutes (a boost)</td></tr>
</tbody></table></div><div class="stats" id="st9" style="margin-top:10px"></div></div>
</div>
<div class="open-note">These are statements about one pair of positive numbers and their boost of a four-vector.
They do not say that the transfer step of the Wilson theory is a Lorentz boost of space-time: in their proof the
boost acts on space-time after the limit, and here it is read on the two eigenvalues before it. The time reflection
is used twice in their proof: for reflection positivity (the transfer step is positive, so the rapidity of the pair is
real) and to separate boosts from rotations. The size of that rapidity, the gap, is supplied by neither.</div>
<h3>Where their proof joins the boost to the time step</h3>
<p>It does join them, through one object. Their <code>YM/Heat/Lift.lean</code> lifts the time semigroup to unitary
translations with a joint spectral measure on energy and momentum (its header says "no spectral gap"). Their
<code>YM/Next/BOUNDARY/Core.lean</code> attaches the field Hilbert space, on which boosts act, isometrically into the
space of the time semigroup, and the momentum measure of a field vector is that joint measure of its image
(<code>Attachment.measures</code>). So on field vectors the spectrum of the time step is carried by a measure that
boosts move covariantly: a state of mass <span class="mono">μ</span> boosted by the rapidity
<span class="mono">η</span> has energy <span class="mono">μ cosh η</span>, and the time step multiplies it by
<span class="mono">e^(−tμ cosh η)</span>.</p>
<p>The two boosts are different and tied. The boost of space-time moves a state along its mass shell. The boost of
this page is the time step on the pair (vacuum, state). Against the vacuum the pair has rapidity
<span class="mono">(tμ/2) cosh η</span>: the boost of space-time multiplies the rapidity of the pair by its Lorentz
factor, and the state at rest is the slowest, so the gap is read at zero momentum
({V.stmt('SurfaceGravity.velocity_boosted')}, {V.stmt('SurfaceGravity.velocity_rest_le_boosted')}).</p>
<div class="chart"><h4>The pair's velocity against the boost of space-time</h4><div class="cap">tanh((tμ/2) cosh η) for the rapidity τ = tμ/2 of the hole chosen above. The minimum is at η = 0, the state at rest.</div><div id="c18"></div></div>
{CARD_BOOST}
</section>

<section id="wick">
<h2>10 · The Wick half turn and the Frobenius swap</h2>
<p class="lede">On the <span class="mono">(q + 1)</span>-regular tree a rotation by <span class="mono">θ</span> has energy
<span class="mono">q + 1 − 2√q cos θ</span> (<code>LadderGap.rotEnergy</code>; for a half-step <span class="mono">α</span>
of norm <span class="mono">q</span> it is <span class="mono">N(α − 1)</span>, {V.stmt('QuaternionLadder.rotEnergy_eq_normSq')}).
Every rotation costs at least <span class="mono">(√q − 1)²</span>, the cusp <span class="mono">θ = 0</span>. Turning the
angle to <span class="mono">θ = iu</span>, a quarter turn of the angle, replaces <span class="mono">cos</span> by
<span class="mono">cosh</span> ({V.stmt('LadderGap.rotEnergy_wick')}); the Wick energy
<span class="mono">q + 1 − 2√q cosh u</span> is zero at <span class="mono">u = ½ log q</span>
({V.stmt('LadderGap.wickEnergy_photon')}): the vacuum, the photon, the one mode with a real velocity in section 8. The
gap <span class="mono">(√q − 1)²</span> is the unrotated value minus the Wick-rotated one, and the contraction factor
<span class="mono">2√q/(q + 1)</span> is <span class="mono">1/cosh(½ log q)</span>. Halfway between the cusp and
<span class="mono">θ = π</span> is the corner <span class="mono">i</span> of <span class="mono">(2, 3, ∞)</span>,
<span class="mono">θ = π/2</span>: the trace <span class="mono">2√q cos θ</span> vanishes ({V.stmt('LadderBridge.corner_i')})
and the energy is <span class="mono">q + 1</span>.</p>
<p class="lede">The curves at that corner. Over <span class="mono">𝔽₁₆₇</span> the curves
<span class="mono">y² = x³ + x</span> and <span class="mono">y² + y = x³</span> have <span class="mono">168 = 167 + 1</span>
points, counted by the kernel, so their trace <span class="mono">q + 1 − points</span> is zero
({V.stmt('FrobeniusPoints.trace_167')}); over every field of <span class="mono">q ≡ 3 (mod 4)</span>, respectively
<span class="mono">q ≡ 2 (mod 3)</span>, elements the same holds with a proof and no enumeration
({V.stmt('SupersingularCounts.trace_zero')}). Their invariants <span class="mono">1728</span> and <span class="mono">0</span>
are those of the classes 0 and 11 of the fifteen at 167. That the number of points is
<span class="mono">N(π − 1) = q + 1 − tr π</span> for the Frobenius <span class="mono">π</span>, so that trace zero is the
corner <span class="mono">i</span> with <span class="mono">π² = −q</span>, is classical and not proved here.</p>
<p class="lede">Frobenius on the fifteen classes. <code>F167</code> is <span class="mono">𝔽₁₆₇[i]</span>,
<span class="mono">i² = −1</span>, a field because <span class="mono">−1</span> is not a square mod 167. <code>ssJ167</code>,
read from <code>Level167Curves.lean</code> when this page was written, lists the fifteen supersingular invariants mod 167
in the order of the classes: eleven lie in <span class="mono">𝔽₁₆₇</span>, and four are the conjugate pairs
<span class="mono">88 ± 22i</span> and <span class="mono">79 ± 27i</span>. {V.stmt('Level167.flip167_is_frobenius')}:
<span class="mono">j_{{flip167 c}} = j_c^167</span> for all fifteen, by the kernel. In
<span class="mono">𝔽₁₆₇[i]</span> the 167-th power is <span class="mono">a + bi ↦ a − bi</span>, because
<span class="mono">167 ≡ 3 (mod 4)</span>: the browser computes it below; it is not a statement of this folder's Lean.
So the Frobenius swap fixes the eleven real invariants, exchanges <span class="mono">4 ↔ 6</span> and
<span class="mono">7 ↔ 8</span> ({V.stmt('Flip167.flip167_pairs')}), and keeps the table of the 2-isogenies
(<code>isoNbr167</code>, whose counts are <code>brandt167</code>, {V.stmt('Flip167.brandt167_flip')}).</p>
<div class="open-note"><b>Which parts are Lean, and which are readings.</b> Lean: the rotation and Wick energies and
their values above (<code>LadderGap</code>, <code>LadderBridge</code>), the point counts and the traces
(<code>FrobeniusPoints</code>, <code>SupersingularCounts</code>), and that the flip of the fifteen classes is
<span class="mono">j ↦ j^167</span> on their invariants (<code>Level167Curves</code>). Readings, not theorems: that the
<span class="mono">i</span> of <span class="mono">𝔽₁₆₇[i]</span> is the <span class="mono">i</span> of the Wick rotation
<span class="mono">θ = iu</span>; that the Frobenius swap <span class="mono">i ↦ −i</span> reverses the Wick quarter turn,
<span class="mono">iu ↦ −iu</span>, so that the two quarter turns together are the half turn
<span class="mono">θ ↦ −θ</span>, under which both energies are unchanged (<span class="mono">cos</span> and
<span class="mono">cosh</span> are even: arithmetic, not a statement here); that the corner <span class="mono">i</span>
is the curve of trace zero (the classical <span class="mono">N(π − 1)</span>). <code>Flip167.lean</code>, written before
<code>Level167Curves.lean</code>, says nothing in Lean makes the flip the Frobenius; <code>flip167_is_frobenius</code>
now states it on the invariants, and that the flip is the Brandt operator <span class="mono">B(167)</span> is still
Sage's. None of this bears on the gap of the Wilson theory.</div>
<div class="controls"><div class="ctl"><label><span class="mono">q</span> = <b id="wqv"></b></label><input type="range" id="wq" min="2" max="200" step="1" value="167"></div>
<div class="ctl"><label>an angle <span class="mono">t</span> = <b id="wtv"></b> (real: <span class="mono">θ = t</span>; Wick: <span class="mono">θ = it</span>)</label><input type="range" id="wt" min="0" max="3.14" step="0.01" value="1.2"></div>
<button class="btn" data-wq="2">q = 2</button><button class="btn" data-wq="3">q = 3</button><button class="btn" data-wq="167">q = 167</button>
<button class="btn" id="wfrob">apply Frobenius i ↦ −i</button></div>
<div class="stats" id="st20"></div>
<div class="grid2">
<div class="chart"><h4>The rotation energy at a real angle</h4><div class="cap"><span class="mono">q + 1 − 2√q cos θ</span>
for <span class="mono">θ</span> from <span class="mono">−π</span> to <span class="mono">π</span>, computed in the browser: a
picture of the definition. The half turn <span class="mono">θ ↦ −θ</span> reflects the curve onto itself.</div><div id="c20"></div></div>
<div class="chart"><h4>The Wick energy at θ = iu</h4><div class="cap"><span class="mono">q + 1 − 2√q cosh u</span>, the
value of the same formula at the imaginary angle (<code>rotEnergy_wick</code>), computed in the browser. It is zero at
<span class="mono">u = ±½ log q</span> (<code>wickEnergy_photon</code> at the plus sign).</div><div id="c21"></div></div>
</div>
<div class="grid2">
<div class="chart"><h4>The angle plane: the quarter turn, the half turn, the swap</h4><div class="cap">The angle
<span class="mono">t</span> on the real axis; <span class="mono">it</span>, its Wick turn; <span class="mono">−t</span>, the
half turn; <span class="mono">−it</span>, the image of <span class="mono">it</span> under <span class="mono">i ↦ −i</span>.
A picture of the reading, not of a Lean statement.</div><div id="c22"></div></div>
<div class="chart"><h4>The fifteen invariants in 𝔽₁₆₇[i]</h4><div class="cap">Each <span class="mono">j = a + bi</span>
of <code>ssJ167</code> at <span class="mono">(a, b)</span>, <span class="mono">b</span> taken in
<span class="mono">(−84, 84)</span>; the label is the class. Frobenius is the reflection in the real axis: after the
button each class sits at <span class="mono">j^167</span> (computed in the browser).</div><div id="c23"></div></div>
</div>
<div class="grid2">
<div class="chart"><h4>The fifteen classes and their 2-isogenies</h4><div class="cap">The classes on a circle and the
three neighbours of each (<code>isoNbr167</code>, read from the source; a thicker edge for a repeated neighbour, a ring
for a half-step back to the same class). After the button each class is drawn where its image under the flip was: the
moved classes are ringed, and every edge lands on an edge.</div><div id="c24"></div></div>
<div class="chart"><h4>The invariants, their 167-th powers and the flip</h4><div class="cap"><span class="mono">j_c</span>
and <span class="mono">j_c^167</span> computed in the browser in <span class="mono">𝔽₁₆₇[i]</span>; <code>flip167</code>
read from <code>Flip167.lean</code>; the last column checks <span class="mono">j_{{flip c}} = j_c^167</span>, the statement of
<code>flip167_is_frobenius</code>, again in the browser.</div><div id="t25"></div></div>
</div>
{CARD_WICK}
</section>

<section id="not">
<h2>What is not here</h2>
<p class="lede">The modules say what they do not prove. Their words, as written.</p>
{not_here('KerrOrbits', 'What this gives and what it does not')}
{not_here('SurfaceGravity', 'What this gives and what it does not')}
{not_here('HorizonFlip', 'What is not here')}
{not_here('LadderGap', 'In the text, not in Lean')}
{not_here('FrobeniusPoints', 'What is and is not established')}
{not_here('SupersingularCounts', 'What this is and is not')}
{not_here('Level167Curves', 'What is not here')}
{not_here('Flip167', 'What is not here')}
</section>
'''

    script = r'''
const C = k => 'var(--c' + k + ')';
const acosh = v => Math.log(v + Math.sqrt(v * v - 1));
let SP = 0.9428;
const stat = (b, s) => `<div class="stat"><b>${b}</b><span>${s}</span></div>`;
// equal-scale frame: data box [x0, x1] × [y0, y1] in a width W
function eqFrame(W, x0, x1, y0, y1, pad = 12){ const s = (W - 2 * pad) / (x1 - x0), Hh = s * (y1 - y0) + 2 * pad;
  return {W, H: Hh, s, X: v => pad + (v - x0) * s, Y: v => Hh - pad - (v - y0) * s}; }
const orbits = sp => { const a = Math.acos(Math.min(1, sp)), b = Math.acos(-Math.min(1, sp));    // 3φ = arccos(±a/M) and the other branches
  const r = t => 4 * Math.cos(t) ** 2;
  return {retro: r(a / 3), pro: r(b / 3), third: r((a + 4 * Math.PI) / 3), phiRetro: a / 3, phiPro: b / 3}; };

function drawTwo(){
  const sp = SP, tau = acosh(1 / sp), y = Math.exp(-2 * tau), x = 1, M = (x + y) / 2, a2 = x * y, s = 4 * M * M / a2;
  $('spv').textContent = fmt(sp); $('nmv').textContent = fmt(2 * tau);
  const d2 = 1 - sp * sp / 2, d3 = 1 - 3 * sp * sp / 4;
  $('st1').innerHTML = stat(fmt(x), 'r₊ = x, the vacuum') + stat(fmt(y), 'r₋ = y = e^(−Nm)') + stat(fmt(M), 'M = (x + y)/2') + stat(fmt(a2), 'a² = xy, the odd trace')
    + stat(fmt(s), 's = 4M²/a² ≥ 4') + stat(fmt(d2), 'Z(2N)/Z(N)²') + stat(fmt(d3), 'Z(3N)/Z(N)³') + stat(fmt(-Math.log(d2)), 'doubling defect p') + stat(fmt(-Math.log(d3)), 'tripling defect p₃');
  const pts = []; for (let r = -0.12; r <= 1.22; r += 0.01) pts.push([r, r * r - 2 * M * r + a2]);
  plot($('c1'), {x: {min: -0.12, max: 1.22, label: 'r, an eigenvalue of the step to the power N (vacuum at 1)'}, y: {min: -0.3, max: 0.3, label: 'r² − 2Mr + a²'},
    xbands: [{x0: y, x1: x, label: sp > 0.999 ? '' : 'between the horizons'}], hlines: [{y: 0, label: '', color: 'var(--muted)'}],
    series: [{pts, line: true, color: C(1)}], marks: [{x: y, y: 0, label: 'r₋', color: C(2)}, {x: x, y: 0, label: 'r₊', color: C(1)}, {x: M, y: -(M * M - a2), label: 'M: −(M² − a²)', color: C(5)}]});
  const A = [], B = [], Cc = []; for (let nm = 0; nm <= 8.001; nm += 0.05){ const q = 1 / Math.cosh(nm / 2); A.push([nm, q]); B.push([nm, 1 - q * q / 2]); Cc.push([nm, 1 - 3 * q * q / 4]); }
  plot($('c2'), {x: {min: 0, max: 8, label: 'Nm: the gap times the period'}, y: {min: 0, max: 1.05, label: ''}, vlines: [{x: Math.min(8, 2 * tau), label: 'this hole', color: 'var(--muted)'}],
    series: [{pts: A, line: true, color: C(1)}, {pts: B, line: true, color: C(3)}, {pts: Cc, line: true, color: C(2)}], hlines: [{y: 0.5, label: '½: two equal eigenvalues, doubled', color: 'var(--muted)'}, {y: 0.25, label: '¼: tripled', color: 'var(--muted)'}]});
}

function drawHole(){
  const sp = SP, a = sp, M = 1, rp = 1 + Math.sqrt(1 - a * a), rm = 1 - Math.sqrt(1 - a * a), o = orbits(sp);
  const F = eqFrame(560, -4.5, 4.5, -2.35, 2.35);
  const curve = rf => { const p = []; for (let k = 0; k <= 240; k++){ const th = k * Math.PI / 120, r = rf(th); p.push([Math.sqrt(r * r + a * a) * Math.sin(th), r * Math.cos(th)]); } return p; };
  const path = (p, c, w, dash) => `<path d="${pathOf(p, F)}Z" fill="none" stroke="${c}" stroke-width="${w}"${dash ? ' stroke-dasharray="5 4"' : ''}/>`;
  let s = `<line class="axis" x1="${F.X(-4.5)}" y1="${F.Y(0)}" x2="${F.X(4.5)}" y2="${F.Y(0)}"/><line class="axis" x1="${F.X(0)}" y1="${F.Y(-2.35)}" x2="${F.X(0)}" y2="${F.Y(2.35)}"/>`;
  s += path(curve(th => M + Math.sqrt(M * M - a * a * Math.cos(th) ** 2)), C(5), 1.4, true) + path(curve(th => M - Math.sqrt(M * M - a * a * Math.cos(th) ** 2)), C(5), 1.4, true);
  s += path(curve(() => rp), C(1), 2.2) + path(curve(() => rm), C(2), 2.2);
  const dot = (r, c, lab, dy) => [-1, 1].map(sg => `<circle cx="${F.X(sg * Math.sqrt(r * r + a * a)).toFixed(1)}" cy="${F.Y(0)}" r="4.2" fill="${c}" stroke="var(--panel)" stroke-width="1.2"/>`).join('')
    + `<text x="${F.X(Math.sqrt(r * r + a * a)).toFixed(1)}" y="${F.Y(0) + dy}" text-anchor="middle">${lab}</text>`;
  s += dot(o.retro, C(3), 'retrograde', -9) + dot(o.pro, C(3), 'prograde', 17) + dot(o.third, 'var(--muted)', '', 0);
  s += `<text x="${F.X(0) + 6}" y="${F.Y(2.2)}">z (the axis of the spin)</text><text x="${F.X(4.45)}" y="${F.Y(0) - 6}" text-anchor="end">ρ</text>`;
  $('c3').innerHTML = `<svg class="pic" viewBox="0 0 ${F.W} ${F.H.toFixed(0)}" role="img" aria-label="Meridian section of the hole">${s}</svg>`;
  const P1 = [], P2 = [], R1 = [], R2 = [], R3 = [];
  for (let v = 0; v <= 1.0001; v += 0.005){ const w = Math.min(1, v), q = orbits(w); P1.push([w, 1 + Math.sqrt(1 - w * w)]); P2.push([w, 1 - Math.sqrt(1 - w * w)]); R1.push([w, q.retro]); R2.push([w, q.pro]); R3.push([w, q.third]); }
  plot($('c4'), {x: {min: 0, max: 1, label: 'spin a/M'}, y: {min: 0, max: 4.2, label: 'radius, in units of M'}, vlines: [{x: sp, label: 'this hole', color: 'var(--muted)'}],
    hlines: [{y: 2, label: '2M', color: C(5)}],
    series: [{pts: P1, line: true, color: C(1)}, {pts: P2, line: true, color: C(2)}, {pts: R1, line: true, color: C(3)}, {pts: R2, line: true, color: C(3)}, {pts: R3, line: true, color: C(3), dash: true}],
    marks: [{x: 0, y: 3, label: '3M: the orbit at zero spin', color: C(3)}, {x: 0, y: 2, label: '', color: C(1)}, {x: 1, y: 1, label: '', color: C(1)}, {x: 1, y: 4, label: '', color: C(3)}]});
  $('st2').innerHTML = stat(fmt(rp), 'r₊ / M') + stat(fmt(rm), 'r₋ / M') + stat(fmt(o.pro), 'prograde orbit / M') + stat(fmt(o.retro), 'retrograde orbit / M') + stat(fmt(o.third), 'third root / M')
    + stat(fmt(rm / rp), 'r₋/r₊ = e^(−Nm)') + stat(fmt(Math.sqrt(1 - a * a)), '√(M² − a²)/M, half the gap between the horizons');
}

function drawCubic(){
  const sp = SP, tau = acosh(1 / sp), o = orbits(sp), cheb = u => u * u * u - 3 * u;
  const p = []; for (let u = -2.2; u <= 2.2001; u += 0.02) p.push([u, cheb(u)]);
  const roots = []; [Math.acos(sp), Math.acos(-sp)].forEach((b, i) => [0, 1, 2].forEach(k => { const ph = (b + 2 * Math.PI * k) / 3, u = 2 * Math.cos(ph); roots.push({x: u, y: cheb(u), label: 'r = ' + fmt(u * u, 3) + 'M', color: C(3)}); }));
  plot($('c5'), {x: {min: -2.2, max: 2.2, label: 'u = 2cos φ'}, y: {min: -2.6, max: 2.6, label: 'u³ − 3u = 2cos 3φ'}, series: [{pts: p, line: true, color: C(1)}],
    hlines: [{y: 2 * sp, label: '+2a/M', color: C(2)}, {y: -2 * sp, label: '−2a/M', color: C(2)}], marks: roots});
  const umax = Math.max(6, 2 / sp * 1.15), q = []; for (let u = 2; u <= umax + 1e-9; u += (umax - 2) / 200) q.push([u, cheb(u)]);
  plot($('c6'), {x: {min: 2, max: umax, label: 'u = 2cosh τ'}, y: {min: 1, max: Math.max(300, cheb(umax)), log: true, label: 'u³ − 3u = 2cosh 3τ'}, series: [{pts: q, line: true, color: C(1)}],
    marks: [{x: 2 / sp, y: Math.max(2, 2 * Math.cosh(3 * tau)), label: 'u = 2M/a', color: C(2)}]});
  $('st3').innerHTML = stat(fmt(tau), 'τ = Nm/2') + stat(fmt(2 * Math.cosh(tau)), 'u = 2cosh τ = 2M/a') + stat(fmt(2 * Math.cosh(3 * tau)), '(x³ + y³)/g³ = 2cosh 3τ')
    + stat(fmt(o.phiPro * 180 / Math.PI) + '°', 'φ of the prograde orbit') + stat(fmt(o.phiRetro * 180 / Math.PI) + '°', 'φ of the retrograde orbit')
    + stat(fmt(Math.cos(3 * o.phiRetro) ** 2 * Math.cosh(tau) ** 2), 'cos² 3φ · cosh² τ');
}

function drawRung(){
  const q = +$('q').value, t = +$('t').value, D = q + 1, M = D / 4, a2 = (D - 1) / 4, kap = 1 / q, spin2 = 4 * q / (q + 1) ** 2, pol = v => (1 - v) * (kap - v);
  $('qv').textContent = q; $('dv').textContent = D; $('tv').textContent = fmt(t);
  const val = pol(t), ok = val >= 0;
  $('st4').innerHTML = stat('½ , ' + fmt(q / 2), 'horizons of the rung') + stat(fmt(M), 'M = D/4') + stat(fmt(a2), 'a² = (D − 1)/4') + stat(fmt(kap), 'κ = r₋/r₊ = 1/q')
    + stat(fmt(spin2), '(a/M)² = 4q/(q + 1)²') + stat(fmt(Math.sqrt(spin2)), 'a/M = 1/cosh(½ log q)') + stat(fmt((Math.sqrt(q) - 1) ** 2), '(√q − 1)² = 4(M − a)')
    + stat(fmt(val), ok ? 'gap polynomial at t: allowed' : 'gap polynomial at t: between the horizons');
  const p = []; for (let v = 0; v <= 1.1001; v += 0.005) p.push([v, pol(v)]);
  plot($('c7'), {x: {min: 0, max: 1.1, label: 'T, an eigenvalue of the transfer step (the vacuum at 1)'}, y: {min: -0.3, max: 0.55, label: '(1 − T)(1/q − T)'},
    xbands: [{x0: kap, x1: 1, label: 'no state here'}], hlines: [{y: 0, label: '', color: 'var(--muted)'}], vlines: [{x: spin2, label: '(a/M)²', color: C(1)}],
    series: [{pts: p, line: true, color: C(2)}], marks: [{x: kap, y: 0, label: 'r₋ → 1/q', color: C(2)}, {x: 1, y: 0, label: 'r₊ → 1', color: C(1)}, {x: t, y: val, label: 't', color: ok ? C(3) : 'var(--open)'}]});
  const A = [], B = [], Cc = []; for (let v = 1; v <= 12.001; v += 0.05){ A.push([v, 1 / v]); B.push([v, 4 * v / (v + 1) ** 2]); Cc.push([v, 2 * Math.sqrt(v) / (v + 1)]); }
  plot($('c8'), {x: {min: 1, max: 12, label: 'level q'}, y: {min: 0, max: 1.05, label: ''}, vlines: [{x: q, label: 'q = ' + q, color: 'var(--muted)'}],
    series: [{pts: A, line: true, color: C(2)}, {pts: B, line: true, color: C(1)}, {pts: Cc, line: true, color: C(3)}],
    marks: [{x: q, y: 1 / q, label: fmt(1 / q, 3), color: C(2)}, {x: q, y: spin2, label: fmt(spin2, 3), color: C(1)}]});
}

function drawFlip(){
  const u = +$('u').value, M = 0.75, f = r => r + u * (2 * M - 2 * r);
  $('uv').textContent = fmt(u, 3);
  const obj = [{r: 0, n: 'centre', c: C(5), w: 1.4}, {r: 0.5, n: 'r₋', c: C(2), w: 2.4}, {r: 1, n: 'r₊ and the shell of 12', c: C(1), w: 2.4}, {r: 1.5, n: 'ergosphere 2M', c: C(5), w: 1.4},
    {r: Math.SQRT2, n: 'shell of 6 (√2)', c: C(3), w: 1.4}, {r: Math.sqrt(3), n: 'shell of 24 (√3)', c: C(3), w: 1.4}, {r: 2, n: 'shell of 12 (2)', c: C(3), w: 1.4}];
  const F = eqFrame(560, -3.0, 3.0, -2.15, 2.15);
  let s = `<line class="axis" x1="${F.X(-3.0)}" y1="${F.Y(0)}" x2="${F.X(3.0)}" y2="${F.Y(0)}"/><line class="axis" x1="${F.X(0)}" y1="${F.Y(-2.15)}" x2="${F.X(0)}" y2="${F.Y(2.15)}"/>`;
  s += `<circle cx="${F.X(0)}" cy="${F.Y(0)}" r="${(M * F.s).toFixed(1)}" fill="none" stroke="var(--line)" stroke-width="1" stroke-dasharray="2 4"/>`;
  obj.forEach(o => { const r = f(o.r); s += `<circle cx="${F.X(0)}" cy="${F.Y(0)}" r="${Math.max(0.8, Math.abs(r) * F.s).toFixed(1)}" fill="none" stroke="${o.c}" stroke-width="${o.w}"${r < 0 ? ' stroke-dasharray="6 4"' : ''} data-tip="${esc(o.n)}: r = ${fmt(o.r, 4)} → ${fmt(r, 4)}"/>`; });
  s += `<text x="${F.X(M) + 4}" y="${F.Y(0) - 6}">M</text>`;
  $('c9').innerHTML = `<svg class="pic" viewBox="0 0 ${F.W} ${F.H.toFixed(0)}" role="img" aria-label="The radii under a fraction of the flip">${s}</svg>`;
  plot($('c10'), {x: {min: 0, max: 1, label: 'fraction of the flip, u'}, y: {min: -0.6, max: 2.1, label: 'radius'}, vlines: [{x: u, label: 'u', color: 'var(--muted)'}, {x: 1 / 3, label: '⅓', color: 'var(--line)'}, {x: 2 / 3, label: '⅔', color: 'var(--line)'}],
    hlines: [{y: 0, label: 'the centre', color: 'var(--muted)'}],
    series: obj.map(o => ({pts: [[0, o.r], [1, 2 * M - o.r]], line: true, color: o.c, w: o.w})), marks: [{x: 0.5, y: M, label: 'M = ¾', color: 'var(--ink)'}].concat(obj.map(o => ({x: u, y: f(o.r), label: '', color: o.c})))});
  $('st5').innerHTML = obj.map(o => stat(fmt(f(o.r), 4), o.n)).join('') + stat(fmt(1 - 2 * u, 3), 'scale about M: 1 − 2u');
}

function drawSpectrum(){
  const m = +$('m').value, k = +$('k').value, N = +$('n').value;
  $('mv').textContent = fmt(m); $('kv').textContent = k; $('nv').textContent = N;
  const lam = [1]; for (let j = 1; j <= k; j++) for (let c = 0; c < j; c++) lam.push(Math.exp(-m * j));
  const Z = n => lam.reduce((s, l) => s + Math.pow(l, n), 0);
  const at = n => { const z = Z(n), z2 = Z(2 * n), z3 = Z(3 * n), O = (z * z - z2) / 2; return {z, O, d2: 1 - z2 / (z * z), d3: 1 - z3 / (z * z * z), lo: 2 * z * O, mid: z * z * z - z3, hi: 3 * z * O}; };
  const A = [], B = [], Cc = []; let ymin = 1;
  for (let n = 1; n <= 40; n++){ const v = at(n); A.push([n, v.d2]); B.push([n, v.d3]); Cc.push([n, 1.5 * v.d2]); ymin = Math.min(ymin, v.d2); }
  const v = at(N), p = -Math.log(1 - v.d2), p3 = -Math.log(1 - v.d3);
  plot($('c11'), {w: 1100, h: 330, x: {min: 1, max: 40, label: 'period N'}, y: {min: Math.max(1e-12, ymin / 2), max: 2, log: true, label: 'defect'}, vlines: [{x: N, label: 'N', color: 'var(--muted)'}],
    series: [{pts: Cc, line: true, color: C(1)}, {pts: B, line: true, color: C(2)}, {pts: A, line: true, color: C(3)}]});
  $('st6').innerHTML = stat(lam.length, 'eigenvalues') + stat(fmt(v.z), 'Z(N)') + stat(fmt(v.O), 'odd trace O') + stat(fmt(p), 'p') + stat(fmt(p3), 'p₃')
    + stat(fmt(v.lo) + ' ≤ ' + fmt(v.mid) + ' ≤ ' + fmt(v.hi), '2ZO ≤ Z³ − Z(3N) ≤ 3ZO') + stat(fmt(v.O / (v.z * v.z - v.O)), 'O/E') + stat(fmt(Math.tanh(p / 2)), 'tanh(p/2)');
}

function drawPencil(){
  const lam = +$('lam').value, disc = lam * lam - 8, F = eqFrame(560, -0.95, 1.45, -0.85, 0.85), R = Math.SQRT1_2;
  $('lv').textContent = fmt(lam, 4);
  let s = `<line class="axis" x1="${F.X(-0.95)}" y1="${F.Y(0)}" x2="${F.X(1.45)}" y2="${F.Y(0)}"/><line class="axis" x1="${F.X(0)}" y1="${F.Y(-0.85)}" x2="${F.X(0)}" y2="${F.Y(0.85)}"/>`;
  s += `<circle cx="${F.X(0)}" cy="${F.Y(0)}" r="${(R * F.s).toFixed(1)}" fill="none" stroke="${C(5)}" stroke-width="1.4" stroke-dasharray="5 4"/>`;
  [0.5, 1].forEach(v => { s += `<line class="axis" x1="${F.X(v)}" y1="${F.Y(-0.03)}" x2="${F.X(v)}" y2="${F.Y(0.03)}"/><text x="${F.X(v)}" y="${F.Y(0) + 16}" text-anchor="middle">${v === 0.5 ? '½' : '1'}</text>`; });
  const roots = disc >= 0 ? [[(lam + Math.sqrt(disc)) / 4, 0], [(lam - Math.sqrt(disc)) / 4, 0]] : [[lam / 4, Math.sqrt(-disc) / 4], [lam / 4, -Math.sqrt(-disc) / 4]];
  roots.forEach((r, i) => { if (r[0] <= 1.45) s += `<circle cx="${F.X(r[0]).toFixed(1)}" cy="${F.Y(r[1]).toFixed(1)}" r="5" fill="${C(i ? 2 : 1)}" stroke="var(--panel)" stroke-width="1.4"/>`; });
  s += `<text x="${F.X(1.44)}" y="${F.Y(0) - 6}" text-anchor="end">Re t</text><text x="${F.X(0) + 6}" y="${F.Y(0.8)}">Im t</text><text x="${F.X(-R * 0.72) - 4}" y="${F.Y(R * 0.72) - 6}" text-anchor="end">|t|² = ½</text>`;
  $('c12').innerHTML = `<svg class="pic" viewBox="0 0 ${F.W} ${F.H.toFixed(0)}" role="img" aria-label="Roots of the pencil">${s}</svg>`;
  const p = []; for (let t = -0.2; t <= 1.5001; t += 0.01) p.push([t, 1 - lam * t + 2 * t * t]);
  plot($('c13'), {x: {min: -0.2, max: 1.5, label: 't'}, y: {min: -0.6, max: 1.6, label: '1 − λt + 2t²'}, hlines: [{y: 0, label: '', color: 'var(--muted)'}], series: [{pts: p, line: true, color: C(1)}],
    marks: disc >= 0 ? roots.map((r, i) => ({x: r[0], y: 0, label: fmt(r[0], 4), color: C(i ? 2 : 1)})) : [{x: lam / 4, y: 1 - lam * lam / 8, label: 'minimum ' + fmt(1 - lam * lam / 8, 3) + ' > 0', color: C(5)}]});
  const mod2 = roots[0][0] ** 2 + roots[0][1] ** 2;
  $('st7').innerHTML = stat(fmt(disc), 'λ² − 8') + stat(disc >= 0 ? 'real' : 'complex', 'the horizons') + stat(disc >= 0 ? fmt(roots[0][0], 5) + ' , ' + fmt(roots[1][0], 5) : fmt(roots[0][0], 4) + ' ± ' + fmt(roots[0][1], 4) + 'i', 'roots')
    + stat(fmt(disc >= 0 ? roots[0][0] * roots[1][0] : mod2, 5), disc >= 0 ? 'product of the roots' : '|t|²');
}

function drawDilation(){
  const sp = SP, tau = acosh(1 / sp), v = Math.tanh(tau), y = Math.exp(-2 * tau), x = 1, kOut = (x - y) / (2 * (x * x + x * y)), kIn = (x - y) / (2 * (y * y + x * y));
  $('sp2').value = sp; $('spv2').textContent = fmt(sp); $('nmv2').textContent = fmt(2 * tau);
  $('st8').innerHTML = stat(fmt(v), 'v = 2κ₊r₊ = 2κ₋r₋ = tanh(Nm/2)') + stat(fmt(kOut), 'κ₊, with the vacuum at r₊ = 1') + stat(fmt(kIn), 'κ₋') + stat(fmt(kIn / kOut), 'κ₋/κ₊ = x/y')
    + stat(fmt(Math.log(kIn / kOut)), 'log(κ₋/κ₊) = N·m') + stat(fmt(v * v + sp * sp), 'v² + (a/M)²') + stat(fmt((1 - v) / 2), 'inner share y/(x + y) = (1 − v)/2')
    + stat(fmt((1 + v * v) / 2), 'Z(2N)/Z(N)² = (1 + v²)/2') + stat(fmt((1 + 3 * v * v) / 4), 'Z(3N)/Z(N)³ = (1 + 3v²)/4');
  const F = eqFrame(560, -0.14, 1.2, -0.14, 1.2, 14), arc = []; for (let k = 0; k <= 90; k++){ const t = k * Math.PI / 180; arc.push([Math.cos(t), Math.sin(t)]); }
  let s = `<line class="axis" x1="${F.X(0)}" y1="${F.Y(0)}" x2="${F.X(1.15)}" y2="${F.Y(0)}"/><line class="axis" x1="${F.X(0)}" y1="${F.Y(0)}" x2="${F.X(0)}" y2="${F.Y(1.15)}"/>`;
  s += `<path d="${pathOf(arc, F)}" fill="none" stroke="var(--line)" stroke-width="1.6"/>`;
  s += `<line x1="${F.X(0)}" y1="${F.Y(0)}" x2="${F.X(Math.SQRT1_2 * 1.1)}" y2="${F.Y(Math.SQRT1_2 * 1.1)}" stroke="var(--muted)" stroke-width="1" stroke-dasharray="4 4"/>`;
  [2, 3, 7, 23, 31].forEach(q => { const px = 2 * Math.sqrt(q) / (q + 1), py = (q - 1) / (q + 1); s += `<circle cx="${F.X(px).toFixed(1)}" cy="${F.Y(py).toFixed(1)}" r="3" fill="${C(3)}"/><text x="${(F.X(px) + 7).toFixed(1)}" y="${(F.Y(py) + 4).toFixed(1)}">D = ${q + 1}</text>`; });
  s += `<line x1="${F.X(0)}" y1="${F.Y(0)}" x2="${F.X(sp).toFixed(1)}" y2="${F.Y(v).toFixed(1)}" stroke="${C(1)}" stroke-width="2"/>`;
  s += `<line x1="${F.X(sp).toFixed(1)}" y1="${F.Y(0)}" x2="${F.X(sp).toFixed(1)}" y2="${F.Y(v).toFixed(1)}" stroke="${C(2)}" stroke-width="1.4" stroke-dasharray="4 3"/><line x1="${F.X(0)}" y1="${F.Y(v).toFixed(1)}" x2="${F.X(sp).toFixed(1)}" y2="${F.Y(v).toFixed(1)}" stroke="${C(5)}" stroke-width="1.4" stroke-dasharray="4 3"/>`;
  s += `<circle cx="${F.X(sp).toFixed(1)}" cy="${F.Y(v).toFixed(1)}" r="5.5" fill="${C(1)}" stroke="var(--panel)" stroke-width="1.5"/>`;
  s += `<text x="${F.X(1.15)}" y="${F.Y(0) + 16}" text-anchor="end">spin a/M</text><text x="${F.X(0) + 6}" y="${F.Y(1.14)}">velocity v = 2κr</text><text x="${F.X(1) - 4}" y="${F.Y(0) - 6}" text-anchor="end">extremal: no gap</text><text x="${F.X(0) + 6}" y="${F.Y(1) + 14}">zero spin</text>`;
  $('c14').innerHTML = `<svg class="pic" viewBox="0 0 ${F.W} ${F.H.toFixed(0)}" role="img" aria-label="The spin and the velocity on the unit circle">${s}</svg>`;
  const W = []; for (let k = 1; k <= 12; k++) W.push([k, Math.tanh(k * tau), 'k = ' + k + ': ' + fmt(Math.tanh(k * tau))]);
  plot($('c15'), {x: {min: 0, max: 12.5, label: 'windings of the period, k'}, y: {min: 0, max: 1.08, label: 'velocity'}, hlines: [{y: 1, label: '', color: 'var(--muted)'}],
    series: [{pts: W, line: true, color: C(1)}, {pts: W, color: C(1), r: 3.4}], marks: [{x: 1, y: v, label: 'v', color: C(2)}, {x: 2, y: 2 * v / (1 + v * v), label: '2v/(1 + v²)', color: C(2)}]});
  const q = +$('q').value, P = []; for (let l = 0.3; l <= q + 2.001; l += 0.02) P.push([l, 1 - 4 * q / (l * l)]);
  plot($('c16'), {w: 1100, h: 300, x: {min: 0, max: q + 2, label: 'λ, at the level q = ' + q}, y: {min: -1.2, max: 1.08, label: 'v² = 1 − 4q/λ²'}, xbands: [{x0: 0, x1: 2 * Math.sqrt(q), label: 'λ² ≤ 4q: complex horizons'}],
    hlines: [{y: 0, label: '', color: 'var(--muted)'}], series: [{pts: P, line: true, color: C(1)}],
    marks: [{x: 2 * Math.sqrt(q), y: 0, label: '2√q', color: C(2)}, {x: q + 1, y: ((q - 1) / (q + 1)) ** 2, label: 'the vacuum, λ = q + 1: ' + fmt(((q - 1) / (q + 1)) ** 2, 3), color: C(3)}]});
}
function drawBoost(){
  const sp = SP, tau = acosh(1 / sp), ch = Math.cosh(tau), sh = Math.sinh(tau);
  $('sp3').value = sp; $('spv3').textContent = fmt(sp); $('tauv3').textContent = fmt(tau);
  const R = Math.max(2.6, Math.min(9, ch * 1.25)), F = eqFrame(560, -R, R, -0.25, R * 1.25, 14);
  let s = `<line class="axis" x1="${F.X(-R)}" y1="${F.Y(0)}" x2="${F.X(R)}" y2="${F.Y(0)}"/><line class="axis" x1="${F.X(0)}" y1="${F.Y(-0.25)}" x2="${F.X(0)}" y2="${F.Y(R * 1.25)}"/>`;
  s += `<line x1="${F.X(0)}" y1="${F.Y(0)}" x2="${F.X(R)}" y2="${F.Y(R)}" stroke="var(--muted)" stroke-width="1" stroke-dasharray="2 4"/><line x1="${F.X(0)}" y1="${F.Y(0)}" x2="${F.X(-R)}" y2="${F.Y(R)}" stroke="var(--muted)" stroke-width="1" stroke-dasharray="2 4"/>`;
  const hyp = []; for (let t = -Math.asinh(R); t <= Math.asinh(R) + 1e-9; t += 0.03) hyp.push([Math.sinh(t), Math.cosh(t)]);
  const circ = []; for (let k = 0; k <= 180; k++){ const t = k * Math.PI / 180; circ.push([Math.cos(t), Math.sin(t)]); }
  s += `<path d="${pathOf(circ, F)}" fill="none" stroke="${C(5)}" stroke-width="1.3" stroke-dasharray="5 4"/><path d="${pathOf(hyp, F)}" fill="none" stroke="${C(1)}" stroke-width="2"/>`;
  // the two light-cone projections: from the point to the two lines of the cone
  const u = (ch + sh) / 2, w = (ch - sh) / 2;
  s += `<line x1="${F.X(sh).toFixed(1)}" y1="${F.Y(ch).toFixed(1)}" x2="${F.X(u).toFixed(1)}" y2="${F.Y(u).toFixed(1)}" stroke="${C(2)}" stroke-width="1.3" stroke-dasharray="4 3"/><line x1="${F.X(sh).toFixed(1)}" y1="${F.Y(ch).toFixed(1)}" x2="${F.X(-w).toFixed(1)}" y2="${F.Y(w).toFixed(1)}" stroke="${C(3)}" stroke-width="1.3" stroke-dasharray="4 3"/>`;
  [2, 3, 4].forEach(k => { const a = Math.sinh(k * tau), b = Math.cosh(k * tau); if (b < R * 1.22 && a < R) s += `<circle cx="${F.X(a).toFixed(1)}" cy="${F.Y(b).toFixed(1)}" r="3" fill="${C(1)}"/><text x="${(F.X(a) + 6).toFixed(1)}" y="${(F.Y(b) + 4).toFixed(1)}">${k}</text>`; });
  s += `<circle cx="${F.X(0)}" cy="${F.Y(1)}" r="4" fill="var(--ink)"/><text x="${F.X(0) + 7}" y="${F.Y(1) + 16}">at rest: x = y, no gap</text>`;
  s += `<circle cx="${F.X(-sh).toFixed(1)}" cy="${F.Y(ch).toFixed(1)}" r="5" fill="var(--panel)" stroke="${C(1)}" stroke-width="1.6"/><circle cx="${F.X(sh).toFixed(1)}" cy="${F.Y(ch).toFixed(1)}" r="5.5" fill="${C(1)}" stroke="var(--panel)" stroke-width="1.5"/>`;
  s += `<text x="${F.X(R) - 4}" y="${F.Y(0) - 6}" text-anchor="end">along the boost</text><text x="${F.X(0) + 6}" y="${F.Y(R * 1.2)}">time</text><text x="${(F.X(u) + 6).toFixed(1)}" y="${(F.Y(u) + 14).toFixed(1)}" fill="${C(2)}">x</text><text x="${(F.X(-w) - 12).toFixed(1)}" y="${(F.Y(w) + 14).toFixed(1)}" fill="${C(3)}">y</text>`;
  $('c17').innerHTML = `<svg class="pic" viewBox="0 0 ${F.W} ${F.H.toFixed(0)}" role="img" aria-label="The boosted vector on its mass shell">${s}</svg>`;
  { const P = []; for (let h = -2.5; h <= 2.5001; h += 0.02) P.push([h, Math.tanh(tau * Math.cosh(h))]);
    plot($('c18'), {w: 1100, h: 280, x: {min: -2.5, max: 2.5, label: 'rapidity η of the boost of space-time'}, y: {min: 0, max: 1.08, label: 'velocity of the pair'}, hlines: [{y: 1, label: '', color: 'var(--muted)'}],
      series: [{pts: P, line: true, color: C(1)}], marks: [{x: 0, y: Math.tanh(tau), label: 'at rest: tanh τ = ' + fmt(Math.tanh(tau), 3), color: C(2)}]}); }
  $('st9').innerHTML = stat(fmt(ch), 'time = M/a = cosh τ') + stat(fmt(sh), 'along = sinh τ') + stat(fmt(ch + sh), 'x/a = time + along') + stat(fmt(ch - sh), 'y/a = time − along')
    + stat(fmt(sh / ch), 'speed = velocity') + stat(fmt(1 / ch), 'a/M = 1/γ') + stat(fmt(ch * ch - sh * sh), 'time² − along²');
}
// the real roots of a polynomial with real roots, in the variable u = λ/s (coefficients from the constant term up)
function scaledRoots(c, s){
  const n = c.length - 1; if (n === 1) return [-c[0] / c[1] / s];
  const a = c.slice(0, n).map((v, j) => v / c[n] / Math.pow(s, n - j)), zr = [], zi = [];
  for (let k = 0; k < n; k++){ const ang = 2 * Math.PI * k / n + 0.4; zr.push(0.9 * Math.cos(ang)); zi.push(0.9 * Math.sin(ang)); }
  for (let it = 0; it < 600; it++){ let move = 0;
    for (let k = 0; k < n; k++){
      let pr = 1, pi = 0; for (let j = n - 1; j >= 0; j--){ const tr = pr * zr[k] - pi * zi[k] + a[j], ti = pr * zi[k] + pi * zr[k]; pr = tr; pi = ti; }
      let dr = 1, di = 0; for (let j = 0; j < n; j++) if (j !== k){ const xr = zr[k] - zr[j], xi = zi[k] - zi[j], tr = dr * xr - di * xi, ti = dr * xi + di * xr; dr = tr; di = ti; }
      const den = dr * dr + di * di || 1e-300, qr = (pr * dr + pi * di) / den, qi = (pi * dr - pr * di) / den; zr[k] -= qr; zi[k] -= qi; move = Math.max(move, Math.abs(qr) + Math.abs(qi)); }
    if (move < 1e-14) break; }
  return zr.sort((x, y) => x - y);
}
let LV = '167';
function drawHecke(){
  const orbits = D.hecke[LV], primes = Object.keys(orbits[0]).map(Number).filter(p => String(p) !== LV).sort((x, y) => x - y);
  const cusp = [], vac = []; let worst = [0, 0, 0], count = 0, inside = 0;
  primes.forEach((p, i) => { const s = 2 * Math.sqrt(p);
    orbits.forEach(o => (o[p] || []).forEach(fac => { scaledRoots(fac[0], s).forEach(u => { count += fac[1]; if (Math.abs(u) <= 1) inside += fac[1]; if (Math.abs(u) > worst[0]) worst = [Math.abs(u), p, u * s];
      cusp.push([i, u, 'p = ' + p + ': λ = ' + fmt(u * s, 5) + ', λ/(2√p) = ' + fmt(u, 4) + ', angle ' + fmt(Math.acos(Math.max(-1, Math.min(1, u))) * 180 / Math.PI, 4) + '°, v² = ' + fmt(1 - 1 / (u * u), 3)]); }); }));
    vac.push([i, (p + 1) / s, 'p = ' + p + ': the vacuum λ = ' + (p + 1) + ', rapidity ½ log p = ' + fmt(Math.log(p) / 2, 4) + ', velocity ' + fmt((p - 1) / (p + 1), 4)]); });
  plot($('c19'), {w: 1100, h: 360, x: {min: -0.6, max: primes.length - 0.4, label: 'prime p', ticks: primes.map((p, i) => i), fmt: i => primes[i]}, y: {min: -1.25, max: 5.3, label: 'λ / (2√p)'},
    bands: [{y0: -1, y1: 1, label: '|λ| ≤ 2√p: complex horizons, a rotation'}], series: [{pts: vac, color: C(2), r: 3.6}, {pts: cusp, color: C(1), r: 2.6}]});
  $('st19').innerHTML = stat(primes.length, 'primes below 100, the level left out') + stat(count / primes.length, 'newform eigenvalues at each prime') + stat(inside + ' of ' + count, 'inside the band, with multiplicity')
    + stat(fmt(worst[0], 4), 'nearest approach to the edge, at p = ' + worst[1] + ' (λ = ' + fmt(worst[2], 6) + ')');
  document.querySelectorAll('[data-lv]').forEach(b => b.classList.toggle('on', b.dataset.lv === LV));
}
document.querySelectorAll('[data-lv]').forEach(b => b.addEventListener('click', () => { LV = b.dataset.lv; drawHecke(); }));
const setSpin = v => { SP = Math.max(0.02, Math.min(1, v)); $('sp').value = SP; drawTwo(); drawHole(); drawCubic(); drawDilation(); drawBoost(); };
$('sp3').addEventListener('input', () => setSpin(+$('sp3').value));
$('sp2').addEventListener('input', () => setSpin(+$('sp2').value));
$('q').addEventListener('input', drawDilation);
$('sp').addEventListener('input', () => setSpin(+$('sp').value));
document.querySelectorAll('[data-sp]').forEach(b => b.addEventListener('click', () => setSpin(+b.dataset.sp)));
['q', 't'].forEach(id => $(id).addEventListener('input', drawRung));
$('u').addEventListener('input', drawFlip);
document.querySelectorAll('[data-u]').forEach(b => b.addEventListener('click', () => { $('u').value = b.dataset.u; drawFlip(); }));
['m', 'k', 'n'].forEach(id => $(id).addEventListener('input', drawSpectrum));
$('lam').addEventListener('input', drawPencil);
document.querySelectorAll('[data-lam]').forEach(b => b.addEventListener('click', () => { $('lam').value = b.dataset.lam; drawPencil(); }));
// ---- 10 · the Wick half turn and the Frobenius swap. The energies are LadderGap's formulas; F167 = 𝔽₁₆₇[i], i² = −1,
// is Level167Curves' field; ssJ167, isoNbr167 and flip167 are read from the Lean source (D.wick)
const WK = D.wick, m167 = a => ((a % 167) + 167) % 167;
const fmul = (x, y) => [m167(x[0] * y[0] - x[1] * y[1]), m167(x[0] * y[1] + x[1] * y[0])];
const fpow = (x, e) => { let r = [1, 0], b = x.slice(); while (e > 0){ if (e & 1) r = fmul(r, b); b = fmul(b, b); e >>= 1; } return r; };
const jS = x => x[1] === 0 ? String(x[0]) : x[0] + ' + ' + x[1] + 'i';
const sgn = b => b > 83 ? b - 167 : b;
const JP = WK.j.map(x => fpow(x, 167));
const rotE = (q, th) => q + 1 - 2 * Math.sqrt(q) * Math.cos(th), wickE = (q, u) => q + 1 - 2 * Math.sqrt(q) * Math.cosh(u);
const isPrime = n => { if (n < 2) return false; for (let d = 2; d * d <= n; d++) if (n % d === 0) return false; return true; };
const countCurve = (q, f) => { let c = 1; for (let x = 0; x < q; x++) for (let y = 0; y < q; y++) if (f(x, y, q)) c++; return c; };   // affine solutions and the point at infinity
let WQ = 167, WF = 0;
function drawWick(){
  const q = WQ, t = +$('wt').value, sq = Math.sqrt(q), hl = Math.log(q) / 2, sgnF = WF ? -1 : 1;
  $('wqv').textContent = q; $('wtv').textContent = fmt(t, 3); $('wq').value = q;
  const th = [], uu = []; for (let k = 0; k <= 400; k++){ const a = -Math.PI + 2 * Math.PI * k / 400; th.push([a, rotE(q, a)]); const u = -Math.log(q) + 2 * Math.log(q) * k / 400; uu.push([u, wickE(q, u)]); }
  const lo = (sq - 1) ** 2, hi = (sq + 1) ** 2;
  plot($('c20'), {w: 560, h: 290, x: {min: -Math.PI, max: Math.PI, label: 'θ (real)', ticks: [-Math.PI, -Math.PI / 2, 0, Math.PI / 2, Math.PI], fmt: v => ({[-Math.PI]: '−π', [-Math.PI / 2]: '−π/2', 0: '0', [Math.PI / 2]: 'π/2', [Math.PI]: 'π'})[v] ?? fmt(v)},
    y: {min: lo - 0.08 * (hi - lo) - 0.3, max: hi + 0.08 * (hi - lo) + 0.3, label: 'q + 1 − 2√q cos θ'},
    hlines: [{y: lo, label: '(√q − 1)², the cusp', color: 'var(--muted)'}, {y: q + 1, label: 'q + 1, the corner i', color: C(5)}],
    series: [{pts: th, color: C(1), line: true, r: 0}],
    marks: [{x: Math.PI / 2, y: q + 1, label: 'corner i: trace 0', color: C(5)}, {x: t, y: rotE(q, t), label: 'θ = t', color: C(1)}, {x: -t, y: rotE(q, -t), label: 'θ = −t (half turn)', color: C(4)}]});
  const wmin = wickE(q, Math.log(q)), wmax = lo;
  plot($('c21'), {w: 560, h: 290, x: {min: -Math.log(q), max: Math.log(q), label: 'u, with θ = iu'}, y: {min: wmin - 0.08 * (wmax - wmin), max: wmax + 0.08 * (wmax - wmin) + 0.3, label: 'q + 1 − 2√q cosh u'},
    hlines: [{y: 0, label: 'zero: the photon', color: C(2)}], vlines: [{x: hl, label: '½ log q', color: C(2)}, {x: -hl, label: '−½ log q', color: 'var(--muted)'}],
    series: [{pts: uu, color: C(3), line: true, r: 0}],
    marks: [{x: sgnF * Math.min(t, Math.log(q)), y: wickE(q, Math.min(t, Math.log(q))), label: WF ? 'θ = −it (after the swap)' : 'θ = it', color: WF ? C(4) : C(3)}]});
  // the angle plane
  const F = frame(560, 300, -3.4, 3.4, -1.9, 1.9, 16); let s = '';
  s += `<line class="axis" x1="${F.X(-3.4)}" y1="${F.Y(0)}" x2="${F.X(3.4)}" y2="${F.Y(0)}"/><line class="axis" x1="${F.X(0)}" y1="${F.Y(-1.9)}" x2="${F.X(0)}" y2="${F.Y(1.9)}"/>`;
  s += `<text x="${F.X(3.3)}" y="${F.Y(0) - 6}" text-anchor="end">real angle</text><text x="${F.X(0) + 6}" y="${F.Y(1.8)}">imaginary angle (Wick)</text>`;
  const r = Math.min(t, 3.1) * 0.55, pts = [[r, 0, 't', C(1)], [0, r, 'it: the quarter turn', C(3)], [-r, 0, '−t: the half turn', C(4)], [0, -r, '−it: i ↦ −i', C(2)]];
  s += `<circle cx="${F.X(0)}" cy="${F.Y(0)}" r="${F.X(r) - F.X(0)}" fill="none" stroke="var(--grid)" stroke-dasharray="4 4"/>`;
  s += `<path d="M${F.X(r)},${F.Y(0)} A${F.X(r) - F.X(0)},${F.X(r) - F.X(0)} 0 0 0 ${F.X(0)},${F.Y(r)}" fill="none" stroke="${C(3)}" stroke-width="2"/>`;
  s += `<path d="M${F.X(0)},${F.Y(r)} L${F.X(0)},${F.Y(-r)}" fill="none" stroke="${C(2)}" stroke-width="${WF ? 2.4 : 1.2}" stroke-dasharray="${WF ? '' : '4 3'}"/>`;
  pts.forEach(([x, y, lab, c]) => { s += `<circle cx="${F.X(x)}" cy="${F.Y(y)}" r="5" fill="${c}"/><text x="${F.X(x) + 8}" y="${F.Y(y) - 7}" style="fill:${c}">${esc(lab)}</text>`; });
  $('c22').innerHTML = `<svg class="pic" viewBox="0 0 560 300">${s}</svg>`;
  // the fifteen invariants in the plane
  const G2 = frame(560, 300, -8, 175, -40, 40, 18); let g = '';
  g += `<line class="axis" x1="${G2.X(-8)}" y1="${G2.Y(0)}" x2="${G2.X(175)}" y2="${G2.Y(0)}"/><text x="${G2.X(170)}" y="${G2.Y(0) + 14}" text-anchor="end">𝔽₁₆₇</text>`;
  WK.j.forEach((x, c) => { const p = WF ? JP[c] : x, moved = WK.flip[c] !== c, X = G2.X(p[0]), Y = G2.Y(sgn(p[1]));
    g += `<circle cx="${X}" cy="${Y}" r="${moved ? 6 : 4}" fill="${moved ? C(2) : C(1)}" data-tip="class ${c}: j = ${jS(x)}; j^167 = ${jS(JP[c])}${WF ? ' (drawn at j^167)' : ''}"/><text x="${X + 7}" y="${Y - 6}" style="fill:${moved ? 'var(--c2)' : 'var(--muted)'};font-size:10.5px">${c}</text>`; });
  $('c23').innerHTML = `<svg class="pic" viewBox="0 0 560 300">${g}</svg>`;
  // the class graph
  const cnt = [...Array(15)].map(() => Array(15).fill(0)); WK.nbr.forEach((row, c) => row.forEach(d => { cnt[c][d]++; }));
  const pos = c => { const a = -Math.PI / 2 + 2 * Math.PI * c / 15; return [280 + 118 * Math.cos(a), 150 + 118 * Math.sin(a)]; };
  const at = c => pos(WF ? WK.flip[c] : c);
  let h = '';
  for (let c = 0; c < 15; c++) for (let d = c + 1; d < 15; d++) if (cnt[c][d] || cnt[d][c]){ const a = at(c), b = at(d), k = Math.max(cnt[c][d], cnt[d][c]);
    h += `<line x1="${a[0].toFixed(1)}" y1="${a[1].toFixed(1)}" x2="${b[0].toFixed(1)}" y2="${b[1].toFixed(1)}" stroke="var(--muted)" stroke-width="${1 + 1.2 * (k - 1)}" data-tip="classes ${c} and ${d}: ${cnt[c][d]} of the 3 neighbours of ${c}, ${cnt[d][c]} of those of ${d}"/>`; }
  for (let c = 0; c < 15; c++) if (cnt[c][c]){ const a = at(c), o = [(a[0] - 280) * 0.13, (a[1] - 150) * 0.13]; h += `<circle cx="${(a[0] + o[0]).toFixed(1)}" cy="${(a[1] + o[1]).toFixed(1)}" r="${9 + 3 * (cnt[c][c] - 1)}" fill="none" stroke="var(--muted)"/>`; }
  for (let c = 0; c < 15; c++){ const a = at(c), moved = WK.flip[c] !== c;
    h += `<circle cx="${a[0].toFixed(1)}" cy="${a[1].toFixed(1)}" r="12" fill="${moved ? C(2) : C(1)}" stroke="${moved && WF ? 'var(--ink)' : 'var(--panel)'}" stroke-width="2" data-tip="class ${c}, j = ${jS(WK.j[c])}; neighbours ${WK.nbr[c].join(', ')}"/><text x="${a[0].toFixed(1)}" y="${(a[1] + 4).toFixed(1)}" text-anchor="middle" style="fill:var(--bg);font-weight:700;font-size:11px">${c}</text>`; }
  $('c24').innerHTML = `<svg class="pic" viewBox="0 0 560 300">${h}</svg>`;
  // the table
  const okF = WK.j.every((x, c) => { const y = WK.j[WK.flip[c]]; return y[0] === JP[c][0] && y[1] === JP[c][1]; });
  const conj = WK.j.every((x, c) => JP[c][0] === x[0] && JP[c][1] === m167(-x[1]));
  const inv = cnt.every((row, c) => row.every((v, d) => cnt[WK.flip[c]][WK.flip[d]] === v));
  $('t25').innerHTML = '<div class="tbl"><table><thead><tr><th>class c</th><th>j_c</th><th>j_c^167 (browser)</th><th>flip167 c</th><th>j_{flip c} = j_c^167</th></tr></thead><tbody>'
    + WK.j.map((x, c) => `<tr${WK.flip[c] !== c ? ' style="background:var(--soft)"' : ''}><td class="n">${c}</td><td class="n">${jS(x)}</td><td class="n">${jS(JP[c])}</td><td class="n">${WK.flip[c]}</td><td>${(WK.j[WK.flip[c]][0] === JP[c][0] && WK.j[WK.flip[c]][1] === JP[c][1]) ? 'yes' : 'no'}</td></tr>`).join('') + '</tbody></table></div>';
  // the stats
  let pts1 = '—', pts0 = '—';
  if (isPrime(q) && q <= 200){ const n1 = countCurve(q, (x, y, p) => (y * y - x * x * x - x) % p === 0), n0 = countCurve(q, (x, y, p) => (y * y + y - x * x * x) % p === 0);
    pts1 = n1 + (q % 4 === 3 ? ' = q + 1' : ''); pts0 = n0 + (q % 3 === 2 ? ' = q + 1' : ''); }
  $('st20').innerHTML = stat(fmt(lo, 5), '(√q − 1)², the least energy: the gap of the tree') + stat(q + 1, 'q + 1, the energy at the corner i') + stat(fmt(hl, 5), '½ log q, where the Wick energy is zero')
    + stat(fmt(2 * sq / (q + 1), 6) + ' = ' + fmt(1 / Math.cosh(hl), 6), '2√q/(q + 1) and 1/cosh(½ log q)')
    + stat(fmt(rotE(q, t), 5) + ' = ' + fmt(rotE(q, -t), 5), 'energy at θ = t and at −t (the half turn)') + stat(fmt(wickE(q, t), 5) + ' = ' + fmt(wickE(q, -t), 5), 'Wick energy at θ = it and at −it (the swap)')
    + stat(isPrime(q) ? pts1 : 'q not prime', 'points of y² = x³ + x over ℤ/q (browser count)') + stat(isPrime(q) ? pts0 : 'q not prime', 'points of y² + y = x³ over ℤ/q (browser count)')
    + stat(okF ? 'all 15' : 'no', 'j_{flip c} = j_c^167 (browser)') + stat(conj ? 'yes' : 'no', 'the 167-th power is a + bi ↦ a − bi (browser)') + stat(inv ? 'yes' : 'no', 'the flip keeps the 2-isogeny table (browser)');
  $('wfrob').classList.toggle('on', WF === 1);
  document.querySelectorAll('[data-wq]').forEach(b => b.classList.toggle('on', +b.dataset.wq === q));
}
$('wq').addEventListener('input', () => { WQ = +$('wq').value; drawWick(); });
$('wt').addEventListener('input', drawWick);
$('wfrob').addEventListener('click', () => { WF = 1 - WF; drawWick(); });
document.querySelectorAll('[data-wq]').forEach(b => b.addEventListener('click', () => { WQ = +b.dataset.wq; drawWick(); }));
setSpin(SP); drawRung(); drawFlip(); drawSpectrum(); drawPencil(); drawHecke(); drawWick();
'''
    anchors = [('two', '1 · Two horizons'), ('hole', '2 · The hole'), ('cubic', '3 · The cubic'), ('rung', '4 · The gap inequality'),
               ('flip', '5 · The flip'), ('spectrum', '6 · Any spectrum'), ('pencil', '7 · The pencil'), ('dilation', '8 · The dilation'), ('theirs', '9 · Their boost'),
               ('wick', '10 · Wick and Frobenius'), ('not', 'What is not here')]
    foot = V.footer('The pictures are computed in the browser (float64) from the formulas of the Lean statements named '
                    'beside them: pictures of the definitions, not receipts and not statuses.')
    V.write('kerr.html', V.page('kerr.html', 'ym_gap · Kerr', anchors, body, foot, {'hecke': HECKE, 'wick': WICK}, script))


if __name__ == '__main__':
    main()
