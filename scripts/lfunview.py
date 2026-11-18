#!/usr/bin/env python3
"""scripts/lfunview.py — write dag/viewer/lfun.html: the primes by character, on LMFDB's Dirichlet L-functions.

Tom, 2026-11-17: "okay chase this lfmbd is a game changer for what is going on it has dicherlt and L can we model ?"

The lab of lab.html has a time step, sectors labelled by characters, a vacuum in the trivial sector only and a
spectrum in every sector. The primes have the same four things, with the Dirichlet characters mod q as the sectors,
`t = log x` as the time, the pole of zeta at `s = 1` as the vacuum and the zeros as the other states. This page
computes both sides in the browser (float64): the prime side from a sieve, the zero side from the zeros LMFDB lists
(`scratch_lmfdb/dirichlet_zeros.json`: zeta and the twelve primitive characters of conductor 3, 4, 5, 7, 8, zeros
below height 62, with the queries). Nothing is fitted. The constants of the explicit formula and the numbers the
page is checked against come from the reference run `scratch_lmfdb/dirichlet_model.py`
(`_out_dirichlet_model.json`, receipt `dirichlet_model_receipt.txt`), read when this script runs.

One degree up, level by level (Tom: "Yes, level 167"; "also see how it changes level to level and then 13"): the
L-functions of the newforms of weight 2 and level 11, 23 and 167 (the eigen-observables off the constants of the walk
on the lattice classes), and the level 13, where there is one class and no L-function. Eigenvalues at the primes up to
20000 and zeros up to height 32 are from `scratch_lmfdb/newform_levels.sage` (Sage and PARI, checked against LMFDB);
the reference run is `scratch_lmfdb/newform_levels_model.py`.

It is a model and a picture. No Lean statement of this folder is about the zeros of an L-function; the Lean names on
the page are the pair of the model as real numbers and the half-step family on the line (`ZeroPair`), the pair of
eigenvalues (`SurfaceGravity`), the bound of Ramanujan at level 167, and the one L-value that is a theorem here
(`GoldenArithmetic`). Every status is read from Lean's output through scripts/viewlib.py; the
paragraph of PLAN.md is shown as written. No library: HTML, CSS and JS inline.
Run from the ym_gap folder with /usr/bin/python3 (standard library only)."""
import html
import json
import re

import viewlib as V


def plan_block(section, starts, stops):
    """The paragraphs of a level-3 section of PLAN.md from the one that starts with `starts` up to the one that
    starts with `stops`, as written."""
    s = V.section_of(('PLAN.md',), section, level=3)
    if s is None:
        return f'<p class="note">The section "{section}" was not found in PLAN.md.</p>'
    paras = re.split(r'\n\s*\n', s['text'])
    i = next((k for k, p in enumerate(paras) if p.strip().startswith(starts)), None)
    if i is None:
        return f'<p class="note">No paragraph starting "{html.escape(starts)}" in PLAN.md, section "{section}".</p>'
    j = next((k for k in range(i + 1, len(paras)) if paras[k].strip().startswith(stops)), len(paras))
    return V.block('\n\n'.join(paras[i:j]))


def cx(v, n=6):
    """A complex number of the run as text."""
    if v is None:
        return 'pole'
    r, i = v
    if abs(i) < 5e-10:
        return f'{r:.{n}f}'
    return f'{r:.{n}f} {"+" if i >= 0 else "−"} {abs(i):.{n}f}i'


def main():
    with open(V.P('scratch_lmfdb', 'dirichlet_zeros.json'), encoding='utf-8') as f:
        Z = json.load(f)
    with open(V.P('scratch_lmfdb', '_out_dirichlet_model.json'), encoding='utf-8') as f:
        R = json.load(f)
    rec = {r['chi']: r for r in R['rows']}
    rows = []
    for r in Z['rows']:
        m = rec[r['chi']]
        rows.append({'chi': r['chi'], 'label': r['label'], 'conductor': r['conductor'], 'conj': r['conj'],
                     'odd': m['odd'], 'values': r['values'], 'zeros': r['zeros'], 'L1': m['L1'], 'b': m['b'],
                     'rms': m['explicit']['rms_diff']})
    proved = {'5.4': V.stmt('GoldenTree.golden_residue_eq_LFunction')}
    blob = {'rows': rows, 'probe': R['probe'], 'height': R['height'], 'grid': R['explicit_grid'],
            'sgrid': R['spectrum_grid'], 'proved': proved}
    # one degree up, level by level (scratch_lmfdb/newform_levels.sage, newform_levels_model.py)
    with open(V.P('scratch_lmfdb', 'newform_levels_ap.json'), encoding='utf-8') as f:
        A7 = json.load(f)
    with open(V.P('scratch_lmfdb', '_out_newform_levels_model.json'), encoding='utf-8') as f:
        R7 = json.load(f)
    with open(V.P('scratch_lmfdb', 'newform_zeros.json'), encoding='utf-8') as f:
        Z7 = json.load(f)
    rec7 = {r['label']: r for lev in R7['levels'] for r in lev['rows']}
    blob['lev'] = {'height': A7['height'], 'grid': R7['grid'],
                   'levels': [{'level': lev['level'], 'classes': lev['classes'], 'primes': lev['primes'],
                               'rows': [{'label': r['label'], 'orbit': r['orbit'], 'a2': r['a2'], 'sign': r['sign'],
                                         'rank': r['rank'], 'lmfdb': r['lmfdb'], 'zeros': r['zeros'], 'x': r['x'],
                                         'rms': rec7[r['label']]['rms_diff']} for r in lev['rows']]}
                              for lev in A7['levels']]}
    # the square of the pair (scratch_lmfdb/golden_square.sage, golden_square_model.py)
    with open(V.P('scratch_lmfdb', 'golden_square.json'), encoding='utf-8') as f:
        SQ = json.load(f)
    with open(V.P('scratch_lmfdb', '_out_golden_square_model.json'), encoding='utf-8') as f:
        RQ = json.load(f)
    recq = {o['name']: o for o in RQ['objects']}
    blob['sq'] = {'grid': RQ['grid'], 'height': SQ['height'],
                  'objects': [{'name': o['name'], 'kind': o['kind'], 'level': o['level'], 'degree': o['degree'],
                               'forms': o['forms'], 'eps_bad': o['eps_bad'], 'centre': o['centre'], 'zeros': o['zeros'],
                               'rms': recq[o['name']]['rms_diff']} for o in SQ['objects']]}
    sq_rows = ''
    for k, o in enumerate(SQ['objects']):
        m = recq[o['name']]
        hodge = '(2,0), (1,1), (1,1), (0,2)' if o['kind'] == 'product' else '(2,0), (1,1), (0,2)'
        sq_rows += (f'<tr><td style="white-space:nowrap">{html.escape(o["name"])}</td><td class="n">{o["degree"]}</td><td class="n">{hodge}</td>'
                    f'<td class="n">{o["level"]}²</td><td class="n">{o["check_bits"]}</td>'
                    f'<td class="n">{", ".join(str(v) for v in o["wrong"].values())}</td>'
                    f'<td class="n">{o["centre"]:.6f}</td><td class="n">{o["zeros"][0]:.6f}</td>'
                    f'<td class="n">{len(o["zeros"])} ({o["formula"]:.1f})</td><td class="n">{m["rms_diff"]:.4f}</td>'
                    f'<td class="n" id="cq{k}">…</td></tr>')
    wrong_names = ', '.join(SQ['objects'][-1]['wrong'].keys())
    q167 = next(o for o in SQ['objects'] if o['level'] == 167 and o['kind'] == 'product')
    q23 = next(o for o in SQ['objects'] if o['level'] == 23 and o['kind'] == 'product')
    s167 = [o for o in SQ['objects'] if o['level'] == 167 and o['kind'] != 'product']
    nqpass, nqctl = sum(c['pass'] for c in RQ['controls']), len(RQ['controls'])
    check7, i7 = '', 0
    for lev in A7['levels']:
        for r in lev['rows']:
            m = rec7[r['label']]
            check7 += (f'<tr><td class="n">{lev["level"]}</td><td class="n">{html.escape(r["label"])}</td>'
                       f'<td class="n">{r["a2"]:+.6f}</td><td class="n">{"+1" if r["sign"] > 0 else "−1"}</td>'
                       f'<td class="n">{len(r["zeros"]) + r["rank"]} ({r["lmfdb"] + r["rank"]})</td>'
                       f'<td class="n">{m["found"]} of {m["below"]}</td><td class="n">{m["nearest"]:.6f}</td>'
                       f'<td class="n">{m["rms_diff"]:.4f}</td><td class="n" id="cl{i7}">…</td></tr>')
            i7 += 1
    P7, RS7 = R7['pairs'], R7['resolved']
    unres = ', '.join(f'{sum(r["below"] - r["found"] for r in lev["rows"])} at level {lev["level"]}'
                      for lev in R7['levels'] if lev['rows'])
    n7pass, n7ctl = sum(c['pass'] for c in R7['controls']), len(R7['controls'])
    lean_at = {11: f'the norms 2 and 3: {V.stmt("level11_two_ramanujan")} {V.stmt("level11_three_ramanujan")}',
               13: f'one class: the bound is empty ({V.stmt("oneClass_ramanujan")}). That the level 13 has one class '
                   'is Sage\'s count, not a Lean statement',
               23: f'the norm 2: {V.stmt("Level23.level23_two_ramanujan")}',
               167: f'every prime norm below 100: {V.stmt("level167_two_ramanujan")} '
                    f'{V.stmt("Ramanujan167.ramanujan_5_to_43")} {V.stmt("Ramanujan167.ramanujan_47_to_97")}'}
    level_rows = ''
    for lev in R7['levels']:
        if lev['rows']:
            cnt = lev['counts']
            level_rows += (f'<tr><td class="n">{lev["level"]}</td><td class="n">{lev["classes"]}</td>'
                           f'<td class="n">{len(lev["rows"])}</td><td class="n">{" ".join("+1" if x > 0 else "−1" for x in lev["signs"])}</td>'
                           f'<td class="n">{lev["lowest"]:.6f}</td>'
                           f'<td class="n">{min(cnt)}{"" if min(cnt) == max(cnt) else " to " + str(max(cnt))} ({lev["formula"]:.1f})</td>'
                           f'<td class="n">{lev["pairs"]}</td><td class="n">{lev["nearest"]:.6f}</td><td>{lean_at[lev["level"]]}</td></tr>')
        else:
            level_rows += (f'<tr><td class="n">{lev["level"]}</td><td class="n">{lev["classes"]}</td><td class="n">0</td>'
                           f'<td colspan="5">no observable off the constants: no eigenvalue, no zero, no L-function. The vacuum only</td>'
                           f'<td>{lean_at[lev["level"]]}</td></tr>')
    CARD_167 = V.lean_card(
        ['oneClass_ramanujan', 'level11_two_ramanujan', 'level11_three_ramanujan', 'Level23.level23_two_ramanujan',
         'level167_two_ramanujan', 'Ramanujan167.ramanujan_5_to_43', 'Ramanujan167.ramanujan_47_to_97',
         'ZeroPair.level167_onLine_5_to_43', 'ZeroPair.level167_onLine_47_to_97', 'HalfStepFamily.vacuum_pair',
         'HalfStepFamily.eigen_velocitySq_nonpos', 'Level167.flip167_is_frobenius',
         'jointExistenceWithGap_of_classTime23', 'jointExistenceWithGap_of_classTime167'],
        'Lean: the walk on the lattice classes, level by level',
        {'oneClass_ramanujan': 'With one class the bound is empty: an observable off the constants is zero.',
         'level11_two_ramanujan': 'Level 11, two classes: the bound at the norm 2.',
         'Level23.level23_two_ramanujan': 'Level 23, three classes: the bound at the norm 2.',
         'level167_two_ramanujan': 'Level 167, fifteen classes: the bound at the norm 2; it is a theorem here at '
         'every prime norm below 100.',
         'HalfStepFamily.vacuum_pair': 'At every level the constants are the pair at `β = 1`: the vacuum.',
         'HalfStepFamily.eigen_velocitySq_nonpos': 'With the bound, the pair of every eigenvalue off the constants '
         'is a rotation.',
         'Level167.flip167_is_frobenius': 'At 167 the flip of the classes is Frobenius `j ↦ j^167`. Its eigenvalue '
         'on an eigen-observable is the sign of the L-function.',
         'jointExistenceWithGap_of_classTime167': 'The terminal from a class model at level 167. The class model is '
         'open.'})
    nz = sum(len(r['zeros']) for r in rows)
    npass, nctl = sum(c['pass'] for c in R['controls']), len(R['controls'])

    # the table of the run, one row per L-function; the last cell is filled by the page's own arithmetic
    check_rows = ''
    for i, r in enumerate(rows):
        m = rec[r['chi']]
        s = m['spectrum']
        check_rows += (f'<tr><td class="n">{r["chi"]}</td><td class="n">{html.escape(r["label"])}</td>'
                       f'<td>{"odd" if m["odd"] else "even"}</td><td class="n">{len(r["zeros"])}</td>'
                       f'<td class="n">{cx(m["L1"])}</td><td class="n">{m["explicit"]["rms_diff"]:.2e}</td>'
                       f'<td class="n">{s["peaks"] if s["peaks"] < s["zeros"] else s["zeros"]} of {s["zeros"]}</td>'
                       f'<td class="n">{s["max_miss"]:.4f}</td><td class="n" id="ck{i}">…</td></tr>')
    controls = ''.join(f'<p class="li"><span class="mk">{"✓" if c["pass"] else "✗"}</span> {html.escape(c["name"])}</p>'
                       for c in R['controls'])
    queries = ''.join(f'<pre class="cc">{html.escape(q)}</pre>' for q in Z['queries'])

    # the other run of this folder on LMFDB: degree 2 at level 167 (another session's; its receipt as written)
    try:
        with open(V.P('scratch_lmfdb', 'model_receipt.txt'), encoding='utf-8') as f:
            line = next((l.strip() for l in f if 'every one of the 14 L-functions' in l), None)
    except OSError:
        line = None
    DEG2 = (f'<p class="quote">{html.escape(line)}</p>' if line else
            '<p class="note">The line was not found in <code>scratch_lmfdb/model_receipt.txt</code>.</p>')

    CARD_L = V.lean_card(
        ['GoldenTree.golden_residue_eq_LFunction', 'GoldenTree.golden_residue_eq_dedekind',
         'GoldenTree.golden_gap_eq_regulator'], 'Lean: the one L-value that is a theorem here',
        {'GoldenTree.golden_residue_eq_LFunction': 'Amplitude times gap of the golden tree kernel is `L(1, χ₅)`, '
         'the sector `5.4` of this page: `2 log φ/√5`.',
         'GoldenTree.golden_residue_eq_dedekind': 'The same number is the residue of the Dedekind zeta function of '
         '`ℚ(√5)` at `s = 1`.',
         'GoldenTree.golden_gap_eq_regulator': 'The gap of that kernel is twice the regulator of `ℚ(√5)`.'})
    CARD_PAIR = V.lean_card(
        ['ZeroPair.velocity_mirror', 'ZeroPair.velocity_mirror_eq_zero_iff', 'ZeroPair.velocity_pole',
         'ZeroPair.velocity_pole_eq_fold', 'ZeroPair.velocity_pole_pow', 'ZeroPair.velocity_vacuum_state',
         'ZeroPair.abs_velocity_mirror_lt_pole', 'ZeroPair.pairSum_sq_le_iff', 'ZeroPair.velocitySq_pairSum',
         'SurfaceGravity.velocitySq_nonpos_iff_ramanujan', 'contractsAt_iff_no_negPlane'],
        'Lean: the pair of a zero and its mirror, and the pole pair',
        {'ZeroPair.velocity_mirror': 'The pair `x^β`, `x^{1−β}` has velocity `tanh((β − ½) log x)`.',
         'ZeroPair.velocity_mirror_eq_zero_iff': 'It is zero exactly on the line: the extremal hole.',
         'ZeroPair.velocity_pole': 'The pole pair `x`, `1`: `tanh(½ log x)`.',
         'ZeroPair.velocity_pole_eq_fold': 'At `x = q` the pole pair is the vacuum of the walk at `q`: the fold '
         'rung with horizons `q/2` and `½`.',
         'ZeroPair.velocity_pole_pow': 'The rapidity adds over the windings: the prime power `p^k` is at the time '
         '`k log p`.',
         'ZeroPair.velocity_vacuum_state': 'The vacuum against a state at `β`: the mass is `1 − β`, one half on '
         'the line.',
         'ZeroPair.abs_velocity_mirror_lt_pole': 'Inside the strip `0 < β < 1`, and only there, a mirror pair is '
         'slower than the pole pair.',
         'ZeroPair.pairSum_sq_le_iff': 'A real pair `q^β + q^{1−β}` meets the bound of Ramanujan only on the line.',
         'ZeroPair.velocitySq_pairSum': 'The squared velocity of the Hecke pencil at a real pair is '
         '`tanh²((β − ½) log q)`.',
         'SurfaceGravity.velocitySq_nonpos_iff_ramanujan': 'For the pair of a Hecke eigenvalue the squared velocity '
         'is nonpositive exactly inside the bound of Ramanujan: a rotation, not a boost.',
         'contractsAt_iff_no_negPlane': 'One negative direction and no more (row M4 of PLAN.md).'})
    CARD_LINE = V.lean_card(
        ['HalfStepFamily.ramanujan_iff_onLine', 'HalfStepFamily.vacuum_pair', 'HalfStepFamily.eigen_half',
         'HalfStepFamily.eigen_velocitySq_nonpos', 'ZeroPair.level167_two_onLine', 'ZeroPair.level167_three_onLine',
         'ZeroPair.level167_onLine_5_to_43', 'ZeroPair.level167_onLine_47_to_97',
         'jointExistenceWithGap_of_classTime_onLine', 'jointExistenceWithGap_of_classBlock_onLine'],
        'Lean: the half-steps of the lattice classes on the line, and the doors',
        {'HalfStepFamily.ramanujan_iff_onLine': 'For `q > 1` the bound of Ramanujan is the statement that off the '
         'constants every real pair is on the line.',
         'HalfStepFamily.vacuum_pair': 'The constants are the pair at `β = 1`: the vacuum is the pole pair.',
         'HalfStepFamily.eigen_half': 'On the line, an eigen-observable off the constants whose eigenvalue is a '
         'real pair has `β = ½`.',
         'HalfStepFamily.eigen_velocitySq_nonpos': 'With the bound, every eigen-observable off the constants is a '
         'rotation.',
         'ZeroPair.level167_onLine_5_to_43': 'At level 167, with no hypothesis, at every prime norm from 5 to 43.',
         'jointExistenceWithGap_of_classTime_onLine': 'The terminal from a class model on a family on the line '
         '(the class door of row B4′ with its hypothesis in this variable). The class model is open.'})
    PLAN = plan_block('The mechanism the connections give', '**On LMFDB', '**Balance and mass')
    PLAN_BAL = plan_block('The mechanism the connections give', '**Balance and mass', '**Readings, not theorems')
    CL = R7['closure']
    q11 = next(c for c in CL['rows'] if c['label'] == '2-11-1.1-c1-0-0')['hits']
    closing = (f'Of the {CL["pairs"]} computed pairs, {CL["closed"]} close: '
               + '; '.join(f'{v} at level {k}' for k, v in sorted(CL['by_level'].items(), key=lambda kv: int(kv[0])))
               + f'. At 11 they are the primes with <span class="mono">a_p = 0</span>, a quarter turn that closes in four windings '
               f'({", ".join(str(x) for x in q11["quarter turn, a_p = 0 (closes in 4)"][:8])}, …), and '
               f'<span class="mono">p = 2</span>, an eighth of a turn; at 23 and at 167 only the golden pair closes; of the twelve of '
               f'orbit b, {CL["orbit_b"]} have a closing prime.')
    CARD_HEAT = V.lean_card(
        ['HalfStepFamily.kappa_eq_spin_sq', 'HalfStepFamily.one_sub_kappa_eq_velocity_sq',
         'HalfStepFamily.ramanujan_iff_heat', 'ZeroPair.level167_two_heat', 'HalfStepFamily.dissipation_ge',
         'ZeroPair.velocity_eq_hawking', 'HalfStepFamily.one_sub_kappa_eq_hawking_sq', 'ZeroPair.hawking_eq_zero_iff',
         'ZeroPair.hawking_boltzmann', 'ZeroPair.velocity_thermal', 'ZeroPair.fold_kappaOut_two_three',
         'ZeroPair.fold_kappaOut_le', 'ZeroPair.fold_kappaOut_eq_iff', 'jointExistenceWithGap_of_classTime_heat'],
        'Lean: the flip, its heat and the temperature',
        {'HalfStepFamily.kappa_eq_spin_sq': 'What a flip keeps is the spin squared of the hole.',
         'HalfStepFamily.one_sub_kappa_eq_velocity_sq': 'What it gives up is the velocity squared.',
         'HalfStepFamily.ramanujan_iff_heat': 'The bound of Ramanujan is exactly: every flip off the constants gives '
         'up at least that share.',
         'ZeroPair.level167_two_heat': 'At level 167, norm 2, at least one ninth, with no hypothesis.',
         'HalfStepFamily.dissipation_ge': 'As entropy: dissipated at least at the rate of the gap.',
         'ZeroPair.velocity_eq_hawking': 'The velocity is `4π r₊ T`, with `T` the surface gravity over `2π`.',
         'HalfStepFamily.one_sub_kappa_eq_hawking_sq': 'So the heat of a flip is the temperature squared, in units of '
         'the horizon.',
         'ZeroPair.hawking_eq_zero_iff': 'Zero temperature is the extremal hole: no gap.',
         'ZeroPair.hawking_boltzmann': 'The temperatures of the two horizons differ by the Boltzmann factor of the '
         'gap; the period is the inverse temperature.',
         'ZeroPair.velocity_thermal': 'The velocity at the period `N` is `tanh(N m/2)`.',
         'ZeroPair.fold_kappaOut_two_three': 'The surface gravity is `1/6` at the norm 2 and at the norm 3.',
         'ZeroPair.fold_kappaOut_le': 'Over all norms it is at most `(√2 − 1)²`, the floor of the gap at the norm 2.',
         'ZeroPair.fold_kappaOut_eq_iff': 'Reached exactly at `q = 1 + √2`.',
         'jointExistenceWithGap_of_classTime_heat': 'The class door with the bound written as the heat of a flip. '
         'The class model is open.'})
    CARD_BAL = V.lean_card(
        ['HalfStepFamily.loss_mul', 'HalfStepFamily.vacuum_pair', 'Walk.var_eq_zero_of_loss_eq_zero',
         'HalfStepFamily.phase_stiffness', 'level167_two_phase_stiffness', 'HalfStepFamily.contracts',
         'Flip167.flip167_pairs', 'Level167.flip167_fixed_iff', 'Flip167.flipOdd_fixed', 'Flip167.flipOdd_step_two',
         'Flip167.golden_two', 'Level23.ssJ23_frobenius'],
        'Lean: the balance, what breaking it costs, and the flip-odd plane',
        {'HalfStepFamily.loss_mul': 'The loss is the imbalance: each class against the sum over its `q + 1` '
         'half-step neighbours.',
         'HalfStepFamily.vacuum_pair': 'The constants are balanced (Ward).',
         'Walk.var_eq_zero_of_loss_eq_zero': 'Nothing else is: zero loss only for the constants.',
         'HalfStepFamily.phase_stiffness': 'Off the constants the loss is at least `(√q − 1)²/(q + 1)` times the '
         'variance, with the bound of Ramanujan.',
         'level167_two_phase_stiffness': 'At level 167, norm 2, with no hypothesis.',
         'HalfStepFamily.contracts': 'One averaged half-step contracts the square norm by `4q/(q + 1)²` off the '
         'constants.',
         'Flip167.flip167_pairs': 'At 167 the flip exchanges two pairs of classes and fixes the other eleven.',
         'Level167.flip167_fixed_iff': 'It fixes a class exactly when its curve is defined over `𝔽₁₆₇`.',
         'Flip167.flipOdd_fixed': 'The observables odd under the flip are a plane.',
         'Flip167.golden_two': 'On that plane `B₂² + B₂ = 1`: the golden pair.',
         'Level23.ssJ23_frobenius': 'At 23 Frobenius fixes every class: the flip is trivial.'})

    body = f'''
<section id="sectors">
<h2>The primes by character</h2>
<p class="lede">The lab of <a href="lab.html">lab.html</a> has a time step, sectors labelled by characters, a vacuum in the trivial sector only, and a spectrum in every sector. The primes have the same four things. This page computes both sides in the browser: the primes from a sieve, the spectrum from the zeros LMFDB lists for the Riemann zeta function and the twelve primitive Dirichlet characters of conductor 3, 4, 5, 7 and 8 ({nz} zeros below height {R["height"]:.0f}). Nothing is fitted.</p>
<div class="eq">ψ(x, χ) = Σ over n ≤ x of Λ(n) χ(n) = [x, if χ is trivial] − Σ over the zeros ρ of x^ρ/ρ − (bounded and log x terms)</div>
<div class="tbl"><table>
<tr><th></th><th>the torus lab</th><th>the primes mod q</th></tr>
<tr><td>time</td><td>the number of steps <span class="mono">N</span></td><td><span class="mono">t = log x</span>. The prime <span class="mono">p</span> is a step of length <span class="mono">log p</span>; its <span class="mono">k</span>-th winding <span class="mono">p^k</span> is at <span class="mono">k log p</span></td></tr>
<tr><td>sectors</td><td>the electric flux: a character of the cycle group</td><td>a Dirichlet character <span class="mono">χ</span> mod <span class="mono">q</span></td></tr>
<tr><td>Gauss's law</td><td>the projection onto a sector is the average over the group</td><td>the primes in the class <span class="mono">a</span> are the average over the characters: <span class="mono">ψ(x; q, a) = (1/φ(q)) Σ_χ χ̄(a) ψ(x, χ)</span></td></tr>
<tr><td>trace</td><td><span class="mono">Z(N) = Σ λᵢ^N</span></td><td><span class="mono">ψ(x, χ)</span>: each prime power <span class="mono">p^k ≤ x</span> counted with <span class="mono">χ(p^k) log p</span>. The letters are the primes with weights <span class="mono">p^(−s)</span>, and <span class="mono">ζ(s) = exp Σ_k z_k/k</span> with the letter function <span class="mono">z_k = Σ_p p^(−ks)</span> (the letters of {V.stmt('HolonomyTrace.Letters.z_mul_le')} are finitely many)</td></tr>
<tr><td>vacuum</td><td>the largest eigenvalue, in the no-flux sector only</td><td>the pole of <span class="mono">ζ</span> at <span class="mono">s = 1</span>: the term <span class="mono">x</span>, in the trivial sector only</td></tr>
<tr><td>other states</td><td><span class="mono">λᵢ &lt; λ₁</span></td><td>the zeros <span class="mono">ρ = β + iγ</span>: each grows like <span class="mono">x^β</span> and turns at the rate <span class="mono">γ</span></td></tr>
<tr><td>gap</td><td><span class="mono">log(λ₁/λ₂)</span></td><td><span class="mono">1 − sup β</span>: one half if every zero is on the line <span class="mono">β = ½</span></td></tr>
<tr><td>top pair</td><td>velocity <span class="mono">tanh(Nm/2)</span> ({V.stmt('SurfaceGravity.velocity_param')})</td><td>the pole at 1 with its mirror at 0: <span class="mono">tanh(t/2)</span>. A zero with its mirror: <span class="mono">tanh((β − ½)t)</span></td></tr>
</table></div>
<div class="controls"><span class="note" style="margin:0">modulus <span class="mono">q</span>:</span>
<button class="btn" data-q="3">3</button><button class="btn" data-q="4">4</button><button class="btn" data-q="5">5</button><button class="btn" data-q="7">7</button><button class="btn" data-q="8">8</button></div>
<div class="stats" id="st-sec"></div>
<div class="chart"><h4>The sectors mod <span id="qv"></span>: the character table</h4><div class="cap">One row per character, one column per class coprime to the modulus. The dot is the value on the unit circle; <span class="mono">e(k/n)</span> is <span class="mono">e^(2πik/n)</span>. The first zero and the label are LMFDB's; <span class="mono">L(1, χ)</span> is from the run. The trivial character mod <span class="mono">q</span> is the Riemann zeta function with the factor of each prime dividing <span class="mono">q</span> removed.</div>
<div class="tbl" style="border:0;margin:0"><div id="ctab"></div></div></div>
{CARD_L}
</section>

<section id="zeros">
<h2>Zeros to primes</h2>
<p class="lede">The primes below <span class="mono">x</span> in one class mod <span class="mono">q</span>, counted with weight <span class="mono">log p</span>, rebuilt from the zeros of the sectors. Both sides are smoothed by the same Gaussian of width <span class="mono">δ</span> in <span class="mono">t = log x</span>; that weights a zero at height <span class="mono">γ</span> by <span class="mono">exp(−γ²δ²/2)</span>, which is why a list cut at height {R["height"]:.0f} is enough.</p>
<div class="controls"><span class="note" style="margin:0">class <span class="mono">a</span> mod <span class="mono" id="qv2"></span>:</span><span id="classes"></span></div>
<div class="controls">
<div class="ctl"><label>zeros used: below height <b id="cutv"></b></label><input type="range" id="cut" min="0" max="62" step="1" value="62"></div>
<div class="ctl"><label>smoothing <span class="mono">δ</span> in <span class="mono">log x</span> = <b id="delv"></b></label><input type="range" id="del" min="0.04" max="0.25" step="0.005" value="0.06"></div>
<div class="ctl"><label>move the zeros off the line: <span class="mono">β = ½ ± ε</span>, <span class="mono">ε</span> = <b id="epsv"></b> (a model; 0 is LMFDB's list)</label><input type="range" id="eps" min="0" max="0.2" step="0.005" value="0"></div>
</div>
<div class="stats" id="st-race"></div>
<div class="grid2">
<div class="chart"><h4>What is left when the vacuum is taken out, in units of √x</h4><div class="cap"><span class="mono">(φ(q) ψ(x; q, a) − x) / √x</span> against <span class="mono">t = log x</span>, for <span class="mono">x</span> from 3 to 2981.</div><div id="c1"></div>
<div class="legend"><span style="color:var(--c1)"><i class="ln"></i>from the sieve</span><span style="color:var(--c2)"><i class="ln"></i>from the zeros</span></div></div>
<div class="chart"><h4>The count itself, for small x</h4><div class="cap"><span class="mono">φ(q) ψ(x; q, a)</span> against <span class="mono">x</span>. The steps are the prime powers in the class.</div><div id="c2"></div>
<div class="legend"><span style="color:var(--muted)"><i class="ln"></i>the steps, unsmoothed</span><span style="color:var(--c1)"><i class="ln"></i>the sieve, smoothed</span><span style="color:var(--c2)"><i class="ln"></i>from the zeros</span><span style="color:var(--c5)"><i class="ln"></i>the vacuum alone: x</span></div></div>
</div>
<div class="chart"><h4>Each sector's share of what is left</h4><div class="cap">The root mean square over the same range of each character's term, in units of √x. For the trivial character the term is the zeros of the zeta function; the pole is the vacuum and is taken out.</div><div id="c3"></div></div>
<p class="li"><span class="mk">1</span> Lower the height to 0: the zero side is the vacuum and the constants, a smooth curve. Raise it and the zeros build the steps.</p>
<p class="li"><span class="mk">2</span> Modulus 4, class 3 against class 1: the two classes share the term of the zeta zeros and differ by twice the term of the one sector <span class="mono">4.3</span> (the bias of Chebyshev).</p>
<p class="li"><span class="mk">3</span> Move the zeros off the line. The zero side leaves the sieve, and the difference grows with <span class="mono">x</span>: the primes below 3000 place these zeros on the line to the resolution of the smoothing.</p>
<p class="pic-note">A picture, computed here in float64. The reference run is <code>scratch_lmfdb/dirichlet_model.py</code>; the page is checked against it below.</p>
</section>

<section id="primes">
<h2>Primes to zeros</h2>
<p class="lede">The other direction. The sum over the prime powers <span class="mono">n ≤ X</span> of <span class="mono">Λ(n) χ(n) n^(−½ − iu) (1 − log n/log X)</span>, computed from the sieve alone, has a peak of height <span class="mono">(log X)/2</span> at every zero <span class="mono">u = γ</span> (Weil's explicit formula with the Fejér kernel). The dots are LMFDB's zeros. They are not used to draw the curve from the sieve.</p>
<div class="controls"><span class="note" style="margin:0">L-function:</span><span id="lfs"></span></div>
<div class="controls">
<div class="ctl"><label>prime powers up to <span class="mono">X</span> = <b id="xv"></b> (time <span class="mono">T = log X</span> = <b id="tv"></b>)</label><input type="range" id="bigx" min="2" max="4.7" step="0.02" value="4.3"></div>
<button class="btn" id="vac">keep the vacuum in (zeta only)</button>
</div>
<div class="stats" id="st-spec"></div>
<div class="chart"><h4>The prime sum on the critical line</h4><div class="cap"><span class="mono">−Re</span> of the sum, with the smooth term of the Γ-factor added back, against <span class="mono">u</span>.</div><div id="c4"></div>
<div class="legend"><span style="color:var(--c1)"><i class="ln"></i>from the sieve</span><span style="color:var(--c3)"><i class="ln"></i>the kernel placed at LMFDB's zeros</span><span style="color:var(--c2)"><i></i>LMFDB's zeros, at the height (log X)/2</span></div></div>
<div class="chart"><h4>How each term grows with the time T = log X</h4><div class="cap">The height of the term of a zero on the line, of a mirror pair at <span class="mono">½ ± ε</span> (the slider above; a model), and of the pole pair. The dot is the first zero's peak measured from the sieve at the current <span class="mono">X</span>.</div><div id="c5"></div>
<div class="legend"><span style="color:var(--c1)"><i class="ln"></i>a zero on the line: T/2</span><span style="color:var(--c2)"><i class="ln"></i>a pair at ½ ± ε</span><span style="color:var(--c5)"><i class="ln"></i>the pole pair (1, 0): the vacuum</span></div></div>
</section>

<section id="pair">
<h2>The pair and the line</h2>
<p>The functional equation pairs a zero <span class="mono">β + iγ</span> with its mirror <span class="mono">1 − β + iγ</span>. In the sum over zeros the two grow like <span class="mono">x^β</span> and <span class="mono">x^(1−β)</span>: two eigenvalues to the power <span class="mono">t = log x</span>, with product <span class="mono">x</span>. Read as the hole of two eigenvalues ({V.stmt('SurfaceGravity.velocity_param')}), the pair has a velocity ({V.stmt('ZeroPair.velocity_mirror')}):</p>
<div class="tbl"><table>
<tr><th>pair</th><th>the two eigenvalues</th><th>velocity</th><th></th></tr>
<tr><td>a zero and its mirror</td><td class="n">x^β, x^(1−β)</td><td class="n">tanh((β − ½) log x)</td><td>zero exactly on the line: the extremal hole ({V.stmt('ZeroPair.velocity_mirror_eq_zero_iff')})</td></tr>
<tr><td>the pole pair (1, 0)</td><td class="n">x, 1</td><td class="n">tanh(½ log x) = (x − 1)/(x + 1)</td><td>at <span class="mono">x = q</span>: the vacuum of the walk at <span class="mono">q</span> ({V.stmt('ZeroPair.velocity_pole_eq_fold')})</td></tr>
</table></div>
<p>The completed zeta function has two poles, at <span class="mono">s = 1</span> and at <span class="mono">s = 0</span>, exchanged by the functional equation; the completed L-function of a non-trivial character has none. So in this model the statement <b>only the vacuum falls</b> (row M4 of PLAN.md) reads: the pole pair is the only pair with a rapidity, and every other pair is a rotation. For one prime and a Hecke eigenvalue that is the bound of Ramanujan ({V.stmt('SurfaceGravity.velocitySq_nonpos_iff_ramanujan')}), a theorem here at level 167 for the primes below 100. For the zeros of an L-function it is its Riemann hypothesis, which is not proved here or anywhere.</p>
<p>In Lean the statement is carried to where the same pair is an eigenvalue in this folder, the half-steps between the lattice classes. A real pair <span class="mono">q^β + q^(1−β)</span> meets the bound of Ramanujan only at <span class="mono">β = ½</span> ({V.stmt('ZeroPair.pairSum_sq_le_iff')}), so for <span class="mono">q &gt; 1</span> the bound is the statement that off the constants every real pair is on the line ({V.stmt('HalfStepFamily.ramanujan_iff_onLine')}), and the class doors are stated on it ({V.stmt('jointExistenceWithGap_of_classTime_onLine')}). The class model those doors ask for is open.</p>
<div class="controls">
<div class="ctl"><label>time <span class="mono">t = log x</span> = <b id="ttv"></b> (<span class="mono">x</span> = <b id="xxv"></b>)</label><input type="range" id="tt" min="0.2" max="12" step="0.01" value="5.118"></div>
</div>
<div class="stats" id="st-pair"></div>
<div class="grid2">
<div class="chart"><h4>Velocity of the pair against the time</h4><div class="cap">The dots are the vacuum of the walk at the primes 2, 3, 5, 7, 11 and 167: <span class="mono">(q − 1)/(q + 1)</span> at <span class="mono">t = log q</span>.</div><div id="c6"></div>
<div class="legend"><span style="color:var(--c5)"><i class="ln"></i>the pole pair: tanh(t/2)</span><span style="color:var(--c2)"><i class="ln"></i>a pair at ½ ± ε: tanh(εt)</span><span style="color:var(--c1)"><i class="ln"></i>a zero on the line: 0</span></div></div>
<div class="chart"><h4>The primes against the model: the mismatch as the zeros leave the line</h4><div class="cap">Root mean square of (sieve − zero side)/√x over <span class="mono">x</span> from 3 to 2981, for the class and smoothing chosen above, with every zero moved to the mirror pair <span class="mono">½ ± ε</span>.</div><div id="c7"></div></div>
</div>
{CARD_PAIR}
{CARD_LINE}
<h3>The record</h3>
<details class="wr" open><summary>PLAN.md, "The mechanism the connections give": on LMFDB's Dirichlet L-functions, as written</summary>{PLAN}</details>
</section>

<section id="levels">
<h2>One degree up, level by level</h2>
<p class="lede">The L-functions of the newforms of weight 2 and prime level <span class="mono">N</span>. Their eigenvalues <span class="mono">a_p</span> are the eigenvalues, off the constants, of the walk on the lattice classes of level <span class="mono">N</span> in this folder, and the sign of each is the eigenvalue of the flip of the classes. Here every prime carries a pair: <span class="mono">a_p = 2√p cos θ_p</span>, the prime power <span class="mono">p^k</span> counts with <span class="mono">2 cos(kθ_p) log p</span>, and the bound of Ramanujan is that the angle is real. From level to level the number of classes changes, and with it everything else: with one class, at 13, there is no L-function at all.</p>
<div class="tbl"><table>
<tr><th>level</th><th>classes</th><th>L-functions</th><th>signs</th><th>lowest zero</th><th>zeros below height {A7["height"]}, each (formula)</th><th>local pairs, all inside the bound</th><th>nearest to the bound</th><th>the bound in Lean</th></tr>
{level_rows}
</table></div>
<p class="note" style="margin:0 0 12px">The formula is <span class="mono">(T/π) log(√N·T/(2πe))</span> at <span class="mono">T</span> = {A7["height"]}: the zeros are denser, and the lowest one lower, as the level goes up. Classes = L-functions + 1: the constants, and the eigen-observables off them.</p>
<div class="chart"><h4>The zeros, level by level</h4><div class="cap">One row per L-function: its zeros up to height {A7["height"]}. Filled: the ones LMFDB lists. Open: above LMFDB's list, from PARI. A dot at 0 is a zero at the centre (sign −1). Level 13 has no row to fill.</div><div id="c11"></div>
<div class="legend"><span style="color:var(--c3)"><i></i>level 11</span><span style="color:var(--c5)"><i></i>level 23</span><span style="color:var(--c1)"><i></i>level 167, sign +1</span><span style="color:var(--c2)"><i></i>level 167, sign −1: a zero at the centre (the plane odd under the flip)</span></div></div>
<p>Where the numbers are from. The eigenvalues at the primes up to {A7["pmax"]} and the zeros up to height {A7["height"]} are computed by <code>scratch_lmfdb/newform_levels.sage</code> (Sage's modular symbols; PARI's <span class="mono">lfunzeros</span>). LMFDB lists the characteristic polynomials at the 25 primes below 100 and ten zeros of each L-function: the polynomials agree exactly ({A7["charpolys_agree"]} of {A7["charpolys_checked"]}), and the {A7["lmfdb_zeros"]} zeros agree to {A7["zero_difference"]:.0e}. The zeros above LMFDB's ten are this computation's, not LMFDB's.</p>
<div class="controls"><span class="note" style="margin:0">level:</span>
<button class="btn" data-lev="11">11</button><button class="btn" data-lev="13">13</button><button class="btn" data-lev="23">23</button><button class="btn" data-lev="167">167</button>
<span class="note" style="margin:0">L-function:</span><span id="lfs7"></span></div>
<div class="controls">
<div class="ctl"><label>prime powers up to <span class="mono">X</span> = <b id="xv7"></b> (time <span class="mono">T = log X</span> = <b id="tv7"></b>)</label><input type="range" id="bigx7" min="2" max="4.301" step="0.02" value="4.301"></div>
</div>
<div class="stats" id="st-l7"></div>
<div class="chart"><h4>The prime sum on the critical line</h4><div class="cap"><span class="mono">−Re</span> of the sum over prime powers of <span class="mono">2 cos(kθ_p) log p · p^(−k(½ + iu)) (1 − k log p/log X)</span>, with the smooth term of the Γ-factor added back, against <span class="mono">u</span>.</div><div id="c8"></div>
<div class="legend"><span style="color:var(--c1)"><i class="ln"></i>from the eigenvalues</span><span style="color:var(--c3)"><i class="ln"></i>the kernel placed at the zeros</span><span style="color:var(--c2)"><i></i>zeros LMFDB lists</span><span style="color:var(--c4)"><i></i>zeros above LMFDB's list (PARI)</span></div></div>
<div class="grid2">
<div class="chart"><h4>The local pairs against the bound</h4><div class="cap"><span class="mono">a_p/(2√p) = cos θ_p</span> at every good prime up to <span class="mono">X</span>. Inside the band the pair is a rotation. The vacuum's <span class="mono">(p + 1)/(2√p)</span> is outside it at every prime.</div><div id="c9"></div>
<div class="legend"><span style="color:var(--c3)"><i></i>p &lt; 100</span><span style="color:var(--c1)"><i></i>p ≥ 100</span><span style="color:var(--c5)"><i class="ln"></i>the vacuum</span></div></div>
<div class="chart"><h4>The angles of the rotations</h4><div class="cap">The density of <span class="mono">θ_p</span> over the primes up to <span class="mono">X</span>, in 24 bins, against <span class="mono">(2/π) sin² θ</span> (the law of Sato and Tate).</div><div id="c10"></div>
<div class="legend"><span style="color:var(--c1)"><i class="ln"></i>this L-function</span><span style="color:var(--muted)"><i class="ln"></i>every L-function of the level</span><span style="color:var(--c5)"><i class="ln"></i>(2/π) sin² θ</span></div></div>
</div>
<p>In the run, at <span class="mono">X</span> = {R7["grid"]["X"]}, over the seventeen L-functions: {RS7["found"]} of the {RS7["below"]} zeros below height 25 have a peak within half the resolution; each of the other {RS7["below"] - RS7["found"]} has another zero within {RS7["largest_gap"]:.3f}, closer than the resolution {RS7["resolution"]:.3f}, so two zeros sit under one peak ({unres}: the zeros are densest at the highest level). Of the {P7["values"]} local pairs, {P7["inside"]} are inside the bound; the nearest is at {P7["nearest"][0]:.6f} of it, at <span class="mono">p</span> = {P7["nearest"][1]}.</p>
{CARD_167}
<p>The L-functions at 167 built from the walk's own tables at the primes up to 131 are the other run of <code>scratch_lmfdb/</code> (<code>model.sage</code>, <code>model_receipt.txt</code>). Its closing line, as written:</p>
{DEG2}
<p>The bound of Ramanujan at the levels 11, 23 and 167 is drawn against LMFDB's polynomials on <a href="kerr.html#dilation">kerr.html §8</a>.</p>
</section>

<section id="balance">
<h2>Balance and mass</h2>
<p class="quote">Tom, 2026-11-17: "when you break symetry you break color balance and you get mass.. that's it"</p>
<p>On the walk of the classes this is one inequality. An observable is balanced when its value on each class is the mean over the <span class="mono">q + 1</span> half-step neighbours of the class. The constants are balanced, and nothing else is. Anything off the constants breaks the balance and pays at least <span class="mono">(√q − 1)²</span> at the norm <span class="mono">q</span> ({V.stmt('HalfStepFamily.phase_stiffness')}). At the norm 2 a class has three half-steps: the balance is over three. From level to level the number of ways to break it is the number of L-functions: none at 13.</p>
<div class="controls"><span class="note" style="margin:0">level:</span>
<button class="btn" data-lev="11">11</button><button class="btn" data-lev="13">13</button><button class="btn" data-lev="23">23</button><button class="btn" data-lev="167">167</button>
<div class="ctl"><label>the norm <span class="mono">q</span> of the half-step = <b id="qv3"></b> (the primes below 100)</label><input type="range" id="qi" min="0" max="24" step="1" value="0"></div></div>
<div class="stats" id="st-bal"></div>
<div class="chart"><h4>What each observable pays</h4><div class="cap"><span class="mono">(q + 1) − a_q</span>: the value on a class against the sum over its <span class="mono">q + 1</span> neighbours, for the constants and for each eigen-observable off them.</div><div id="c12"></div>
<div class="legend"><span style="color:var(--c5)"><i></i>the constants: balanced</span><span style="color:var(--c1)"><i></i>off the constants, sign +1</span><span style="color:var(--c2)"><i></i>off the constants, sign −1: the plane odd under the flip (at 167)</span><span style="color:var(--open)"><i class="ln"></i>the floor (√q − 1)²</span></div></div>
<div class="chart"><h4>The least paid at this level, at every norm below 100</h4><div class="cap">The smallest <span class="mono">(q + 1) − a_q</span> over the eigen-observables of the level, against the floor.</div><div id="c13"></div>
<div class="legend"><span style="color:var(--c1)"><i></i>the least paid</span><span style="color:var(--open)"><i class="ln"></i>the floor (√q − 1)²</span></div></div>
<h3>In and out of phase; the flip and its heat; the temperature</h3>
<p class="quote">Tom, 2026-11-17: "if you can't stay wihtin the ramajan cricle 2sqrt you break symetry"; "and its in phase with the lattice"; "so if you're out you take a walk until you find phase closure"; "or for ym there is a gap and you just flips the little blackholes and disapte heat"; "which should be releated to the tempature as well"</p>
<p>Inside the circle an observable has an angle to the lattice; the constants are in phase with it, and nothing else ever is. A step is a flip of the hole of the half-step (horizons <span class="mono">q/2</span> and <span class="mono">½</span>): off the constants it keeps at most the spin squared and gives up at least the velocity squared, which is the temperature squared in units of the horizon ({V.stmt('HalfStepFamily.one_sub_kappa_eq_hawking_sq')}). The numbers below are at the norm of the slider above.</p>
<div class="stats" id="st-heat"></div>
<div class="grid2">
<div class="chart"><h4>What a flip keeps and gives up</h4><div class="cap">Off the constants, against the norm <span class="mono">q</span>: kept at most <span class="mono">4q/(q + 1)²</span>, given up at least <span class="mono">((q − 1)/(q + 1))²</span>. They add to one.</div><div id="c16"></div>
<div class="legend"><span style="color:var(--c1)"><i class="ln"></i>kept: the spin squared</span><span style="color:var(--c2)"><i class="ln"></i>given up: the velocity squared</span></div></div>
<div class="chart"><h4>The surface gravity of the hole, against the norm</h4><div class="cap"><span class="mono">κ₊ = (q − 1)/(q(q + 1))</span>; the temperature is <span class="mono">κ₊/2π</span>. It is <span class="mono">1/6</span> at the norms 2 and 3 and largest between them, at <span class="mono">q = 1 + √2</span>, where it is <span class="mono">(√2 − 1)²</span>: the floor of the gap at the norm 2.</div><div id="c17"></div>
<div class="legend"><span style="color:var(--c5)"><i class="ln"></i>κ₊</span><span style="color:var(--open)"><i class="ln"></i>(√2 − 1)²</span></div></div>
</div>
<p><b>The angle that closes.</b> The walk removes what is out of phase at the rate of the gap and does not arrive. The angle itself returns only at a rational part of a turn. {closing}</p>
{CARD_HEAT}
<details class="wr" open><summary>PLAN.md, "The mechanism the connections give": balance and mass; the graviton's sector; spin 2; in and out of phase, as written</summary>{PLAN_BAL}</details>
<p class="note" style="margin:0 0 12px">The account in full is <code>README.md</code>, section "The primes as a model: characters, levels, balance and mass, the graviton's sector, spin 2".</p>
{CARD_BAL}
</section>

<section id="square">
<h2>Spin 2: the square of the pair</h2>
<p class="quote">Tom, 2026-11-17: "but lets say this is corect what spin 2"; to building the square as its own L-function and testing it: "Yes, build it"</p>
<p>The pair of an eigen-observable turns once each way at every prime: <span class="mono">(e^(iθ), e^(−iθ))</span>. Its square turns twice. Two squares are built here from the eigenvalues, as L-functions of their own: the symmetric square of one place, <span class="mono">(e^(2iθ), 1, e^(−2iθ))</span>, and the product of the two places of the golden newform, with the angles <span class="mono">±(θ + θ′)</span> and <span class="mono">±(θ − θ′)</span>: two that turn twice and two that do not, the count <span class="mono">(±1) + (±1) = ±2, 0, 0</span>. LMFDB lists neither at 23 or 167. The square of a pair with itself is the symmetric square and the vacuum's own term, since <span class="mono">(2 cos kθ)² = (2 cos 2kθ + 1) + 1</span>.</p>
<div class="tbl"><table>
<tr><th>the square</th><th>degree</th><th>Hodge type of its Γ-factor</th><th>conductor</th><th>functional equation, bits</th><th>one datum wrong, bits</th><th>value at the centre</th><th>lowest zero</th><th>zeros below {SQ["height"]} (formula)</th><th>prime sum: rms difference</th><th>this page</th></tr>
{sq_rows}
</table></div>
<p class="note" style="margin:0 0 12px">The check of the functional equation is PARI's, in bits: about −50 is agreement at the working precision, about 0 is failure. The data made wrong, in order: the sign −1; the conductor <span class="mono">N</span>; the Γ-factor (for a product, that of two 1-forms). Each square has the sign +1. At level 11 the zeros are those of PARI's own symmetric square of the curve 11a1 (largest difference {SQ["sympow_difference"]:.0e}).</p>
<p><b>What the test says.</b> The square is an L-function: with the conductor <span class="mono">N²</span>, the sign +1 and the Γ-factor of the doubled Hodge type it passes its functional equation, and with the Γ-factor of two 1-forms it fails. The part that turns twice has the factor <span class="mono">Γ_ℂ(s + 1)</span> where the pair has <span class="mono">Γ_ℂ(s + ½)</span>. The zero at the centre does not pass to the square: at 167 the two of the pair have the sign −1 and a zero at the centre, and their product has the sign +1 and the value {q167["centre"]:.4f} there, with its lowest zero at {q167["zeros"][0]:.4f}; the two symmetric squares have {s167[0]["zeros"][0]:.4f} and {s167[1]["zeros"][0]:.4f}. At 23 the product's lowest zero is {q23["zeros"][0]:.4f}. So in the model the zero at height 0 belongs to the pair, not to its square.</p>
<div class="controls"><span class="note" style="margin:0">the square:</span><span id="sqs"></span></div>
<div class="stats" id="st-sq"></div>
<div class="chart"><h4>The prime sum of the square on the critical line</h4><div class="cap"><span class="mono">−Re</span> of the sum over prime powers up to 20000 of the square's own coefficients (the doubled angles of the sieve's eigenvalues), with the smooth term of its Γ-factor added back, against <span class="mono">u</span>. The dots are its zeros, from PARI.</div><div id="c14"></div>
<div class="legend"><span style="color:var(--c1)"><i class="ln"></i>from the eigenvalues</span><span style="color:var(--c3)"><i class="ln"></i>the kernel placed at the zeros</span><span style="color:var(--c4)"><i></i>zeros of the square (PARI)</span></div></div>
<div class="chart"><h4>The pair and its square</h4><div class="cap">The zeros up to height {SQ["height"]} of the two L-functions of the golden pair, of their two symmetric squares, and of the product of the two places, at 23 and at 167. A dot at 0 is a zero at the centre.</div><div id="c15"></div>
<div class="legend"><span style="color:var(--c2)"><i></i>the pair</span><span style="color:var(--c1)"><i></i>the symmetric square of one place</span><span style="color:var(--c4)"><i></i>the product of the two places</span></div></div>
<p class="note" style="margin:0 0 12px">Nothing in the Lean is about the square or about spin. The count of turns is a count; no representation of the rotation group of space-time is constructed. The record: PLAN.md, "Spin 2" (shown above under "Balance and mass"), and README.md.</p>
</section>

<section id="check">
<h2>Checked against the run</h2>
<p class="lede">The reference run <code>scratch_lmfdb/dirichlet_model.py</code> (standard-library Python, doubles; receipt <code>dirichlet_model_receipt.txt</code>): {npass} of {nctl} controls pass. The last column is this page's own arithmetic, computed now on the same grid (<span class="mono">x</span> from 3 to 2981, <span class="mono">δ</span> = {R["explicit_grid"]["delta"]}).</p>
<div class="tbl"><table>
<tr><th>χ</th><th>LMFDB label</th><th>parity</th><th>zeros below {R["height"]:.0f}</th><th>L(1, χ)</th><th>zeros → primes: rms difference/√x</th><th>primes → zeros: zeros below 44 found</th><th>largest |peak − zero|</th><th>this page: rms difference/√x</th></tr>
{check_rows}
</table></div>
<p id="probe" class="note" style="margin:0 0 12px"></p>
<h3>Level by level</h3>
<p>The run <code>scratch_lmfdb/newform_levels_model.py</code> on the output of <code>newform_levels.sage</code>: {n7pass} of {n7ctl} controls pass. The last column is this page's own arithmetic, on the run's grid (<span class="mono">X</span> = {R7["grid"]["X"]}, <span class="mono">u</span> up to {R7["grid"]["top"]:.0f}).</p>
<div class="tbl"><table>
<tr><th>level</th><th>L-function</th><th>a₂</th><th>sign</th><th>zeros to height {A7["height"]} (LMFDB lists)</th><th>zeros below 25 with a peak</th><th>largest |a_p|/(2√p)</th><th>rms difference, sum − kernels</th><th>this page</th></tr>
{check7}
</table></div>
<p>The square (<code>scratch_lmfdb/golden_square.sage</code>, <code>golden_square_model.py</code>): {nqpass} of {nqctl} controls pass; its table is in the section "Spin 2", with this page's own arithmetic in the last column.</p>
<details class="wr"><summary>The controls of the run</summary>{controls}</details>
<details class="wr"><summary>The data as pulled from LMFDB</summary><p>{html.escape(Z["source"])}.</p>{queries}<p>{html.escape(Z["note"])}</p><p>The levels 11, 23, 167 (<code>scratch_lmfdb/newform_zeros.json</code>):</p>{"".join('<pre class="cc">' + html.escape(q) + '</pre>' for q in Z7["queries"])}<p>{html.escape(Z7["note"])}</p></details>
</section>

<section id="not">
<h2>What this page is not</h2>
<p class="li"><span class="mk">·</span> A model and a picture. The numbers drawn are float64 in the browser; the receipt is <code>scratch_lmfdb/dirichlet_model_receipt.txt</code>.</p>
<p class="li"><span class="mk">·</span> LMFDB's zeros are taken as listed, not re-derived. The page shows that the listed numbers, placed on the line, reproduce the primes below 3000 at the resolution of the smoothing, and that the primes below 50000 find them. That is not a test of the Riemann hypothesis above height {R["height"]:.0f} or at a finer resolution, and no test of this kind is a proof.</p>
<p class="li"><span class="mk">·</span> The slider that moves the zeros off the line is a model: the points <span class="mono">(½ ± ε) + iγ</span> are not zeros of any L-function.</p>
<p class="li"><span class="mk">·</span> No Lean statement of this folder is about the zeros of an L-function. The pair of the model is in Lean as the real numbers <span class="mono">x^β</span> and <span class="mono">x^(1−β)</span>, and the bound of Ramanujan for the lattice classes is written on it (<code>YMGap/ZeroPair.lean</code>); the other Lean names here are the algebra of a pair of eigenvalues and <span class="mono">L(1, χ₅)</span>.</p>
<p class="li"><span class="mk">·</span> At the levels 11, 23 and 167 the eigenvalues at the primes from 100 to 20000 and the zeros above LMFDB's ten are computed here with Sage and PARI. They are not LMFDB's numbers and not Lean statements. In Lean the bound of Ramanujan is a theorem at 11 for the norms 2 and 3, at 23 for the norm 2, and at 167 for the primes below 100. That the level 13 has one class is Sage's count.</p>
<p class="li"><span class="mk">·</span> The dictionary of the first section is a reading. It is not claimed that the transfer step of the Wilson theory has the structure of this model; the sectors of the lab are the flux sectors of ℤ₂ gauge theory on a small torus.</p>
</section>
'''
    foot = V.footer('LMFDB data: <code>scratch_lmfdb/dirichlet_zeros.json</code>; the run: '
                    '<code>scratch_lmfdb/dirichlet_model.py</code>.')
    anchors = [('sectors', 'The sectors'), ('zeros', 'Zeros to primes'), ('primes', 'Primes to zeros'),
               ('pair', 'The pair and the line'), ('levels', 'Level to level'), ('balance', 'Balance and mass'), ('square', 'Spin 2'), ('check', 'Checked against the run'), ('not', 'What this is not')]
    V.write('lfun.html', V.page('lfun.html', 'Characters and L-functions: a lab', anchors, body, foot, blob, SCRIPT))


SCRIPT = r'''
const ROWS = {}; D.rows.forEach(r => { ROWS[r.chi] = r; });
// CORE-BEGIN  (the arithmetic; the same formulas as scratch_lmfdb/dirichlet_model.py)
const TWO_PI = 2 * Math.PI;
const gcd = (a, b) => b ? gcd(b, a % b) : a;
function erf(x){ const a = Math.abs(x); let r;
  if (a < 4){ let s = a, term = a; for (let n = 1; n < 200; n++){ term *= -a * a / n; s += term / (2 * n + 1); if (Math.abs(term) < 1e-18) break; } r = 2 / Math.sqrt(Math.PI) * s; }
  else { const x2 = a * a; r = 1 - Math.exp(-x2) / (a * Math.sqrt(Math.PI)) * (1 - 1 / (2 * x2) + 3 / (4 * x2 * x2) - 15 / (8 * x2 * x2 * x2)); }
  return x < 0 ? -r : r; }
const Phi = z => z > 8 ? 1 : z < -8 ? 0 : 0.5 * (1 + erf(z / Math.SQRT2));
// the prime powers n = p^k up to limit, in order: n, log p, log n
function primePowers(limit){ const s = new Uint8Array(limit + 1), out = [];
  for (let p = 2; p <= limit; p++){ if (s[p]) continue; for (let m = p * p; m <= limit; m += p) s[m] = 1; const lp = Math.log(p); for (let n = p; n <= limit; n *= p) out.push([n, lp]); }
  out.sort((a, b) => a[0] - b[0]);
  return {n: Int32Array.from(out, v => v[0]), lp: Float64Array.from(out, v => v[1]), ln: Float64Array.from(out, v => Math.log(v[0]))}; }
// a primitive character of the file, induced to the modulus q (its conductor divides q): values on the residues mod q
function chiTable(row, q){ const d = row.conductor, re = new Float64Array(q), im = new Float64Array(q);
  for (let n = 0; n < q; n++){ if (gcd(n, q) !== 1) continue; if (d === 1){ re[n] = 1; continue; } const v = row.values[String(n % d)]; if (v){ re[n] = v[0]; im[n] = v[1]; } }
  return {re, im}; }
// weights w(n mod q) log p on the prime powers, with running sums
function prefixOf(pp, tab, q){ const N = pp.n.length, Pr = new Float64Array(N + 1), Pi = new Float64Array(N + 1), wr = new Float64Array(N), wi = new Float64Array(N);
  for (let i = 0; i < N; i++){ const m = pp.n[i] % q; wr[i] = pp.lp[i] * tab.re[m]; wi[i] = pp.lp[i] * tab.im[m]; Pr[i + 1] = Pr[i] + wr[i]; Pi[i + 1] = Pi[i] + wi[i]; }
  return {Pr, Pi, wr, wi}; }
function lowerBound(arr, v){ let lo = 0, hi = arr.length; while (lo < hi){ const m = (lo + hi) >> 1; if (arr[m] < v) lo = m + 1; else hi = m; } return lo; }
// the prime side: sum of w(n) log p Phi((t - log n)/delta), the weighted count below e^t smoothed in t
function psiPrimes(pp, pf, t, delta){ const lo = lowerBound(pp.ln, t - 8 * delta), hi = lowerBound(pp.ln, t + 8 * delta); let re = pf.Pr[lo], im = pf.Pi[lo];
  for (let i = lo; i < hi; i++){ const w = Phi((t - pp.ln[i]) / delta); re += pf.wr[i] * w; im += pf.wi[i] * w; } return [re, im]; }
// every zero of L(s, chi) in the file as a signed height: its own, and minus those of the conjugate character
function zerosOf(row, cut){ const out = []; row.zeros.forEach(g => { if (g < cut) out.push(g); }); ROWS[row.conj].zeros.forEach(g => { if (g < cut) out.push(-g); }); return out; }
function trivial(t, delta, odd){ let tot = 0, last = Infinity; for (let m = 1; m < 60; m++){ const k = odd ? 2 * m - 1 : 2 * m, term = Math.exp(-k * t + k * k * delta * delta / 2) / k; if (term > last) break; tot += term; last = term; } return tot; }
// the zero side: the explicit formula for psi(e^t, chi), smoothed in t. eps moves each zero to the mirror pair (1/2 +- eps) + i gamma
function psiZeros(row, t, delta, cut, eps){ const d2 = delta * delta / 2; let re = 0, im = 0;
  const add = (be, g, w) => { const mag = w * Math.exp(be * t + (be * be - g * g) * d2), ph = g * t + 2 * be * g * d2, n2 = be * be + g * g, cr = mag * Math.cos(ph), ci = mag * Math.sin(ph);
    re -= (cr * be + ci * g) / n2; im -= (ci * be - cr * g) / n2; };
  zerosOf(row, cut).forEach(g => { if (eps === 0) add(0.5, g, 1); else { add(0.5 + eps, g, 0.5); add(0.5 - eps, g, 0.5); } });
  if (row.conductor === 1) re += Math.exp(t + d2) - row.b[0] + trivial(t, delta, false);
  else if (row.odd){ re += -row.b[0] + trivial(t, delta, true); im -= row.b[1]; }
  else { re += -t - row.b[0] + trivial(t, delta, false); im -= row.b[1]; }
  return [re, im]; }
// what an induced character leaves out: the prime powers of the primes that divide q and not the conductor
function inducedOut(row, q, t, delta){ let re = 0, im = 0; const d = row.conductor;
  for (let p = 2; p <= q; p++){ if (q % p || d % p === 0) continue; let prime = true; for (let k = 2; k * k <= p; k++) if (p % k === 0) prime = false; if (!prime) continue;
    const lp = Math.log(p); for (let n = p, k = 1; k * lp <= t + 8 * delta; n *= p, k++){ const w = lp * Phi((t - k * lp) / delta), v = d === 1 ? [1, 0] : (row.values[String(n % d)] || [0, 0]); re += w * v[0]; im += w * v[1]; } }
  return [re, im]; }
// Re digamma(x + iy), x > 0
function reDigamma(x, y){ let s = 0; while (x < 12){ s -= x / (x * x + y * y); x += 1; }
  const n2 = x * x + y * y, ir = x / n2, ii = -y / n2, zr = ir * ir - ii * ii, zi = 2 * ir * ii;      // 1/z and 1/z^2
  let ar = 1 / 240 - zr / 132, ai = -zi / 132, br, bi;
  br = 1 / 252 - (zr * ar - zi * ai); bi = -(zr * ai + zi * ar); ar = br; ai = bi;
  br = 1 / 120 - (zr * ar - zi * ai); bi = -(zr * ai + zi * ar); ar = br; ai = bi;
  br = 1 / 12 - (zr * ar - zi * ai); bi = -(zr * ai + zi * ar); ar = br; ai = bi;
  return s + 0.5 * Math.log(n2) - 0.5 * ir - (zr * ar - zi * ai); }
const background = (row, u) => 0.5 * Math.log(row.conductor / Math.PI) + 0.5 * reDigamma(0.25 + (row.odd ? 0.5 : 0), u / 2);
const fejer = (w, T) => Math.abs(w) < 1e-6 ? T / 2 : (1 - Math.cos(w * T)) / (w * w * T);
// Re of int_0^T (1 - t/T) e^{zt} dt = Re (e^{zT} - 1 - zT)/(z^2 T), z = zr + i zi
function rampRe(zr, zi, T){ const n2 = zr * zr + zi * zi; if (n2 < 1e-10) return T / 2; const e = Math.exp(zr * T), nr = e * Math.cos(zi * T) - 1 - zr * T, ni = e * Math.sin(zi * T) - zi * T, dr = (zr * zr - zi * zi) * T, di = 2 * zr * zi * T;
  return (nr * dr + ni * di) / (dr * dr + di * di); }
const poleTerm = (T, u) => rampRe(0.5, -u, T) + rampRe(-0.5, -u, T);
// -Re of the sum over prime powers n <= X of Lambda(n) chi(n) n^{-1/2 - iu} (1 - log n / log X), at each u
function specPrimes(row, pp, X, us){ const T = Math.log(X), tab = chiTable(row, row.conductor), q = row.conductor, cr = [], ci = [], ln = [];
  for (let i = 0; i < pp.n.length && pp.n[i] <= X; i++){ const m = pp.n[i] % q, a = tab.re[m], b = tab.im[m]; if (a === 0 && b === 0) continue; const w = pp.lp[i] / Math.sqrt(pp.n[i]) * (1 - pp.ln[i] / T); cr.push(w * a); ci.push(w * b); ln.push(pp.ln[i]); }
  return us.map(u => { let s = 0; for (let j = 0; j < ln.length; j++){ const a = u * ln[j]; s += cr[j] * Math.cos(a) + ci[j] * Math.sin(a); } return -s; }); }
const kernels = (row, T, u) => { let s = 0; zerosOf(row, 1e9).forEach(g => { s += fejer(u - g, T); }); return s; };
const rmsOf = xs => Math.sqrt(xs.reduce((s, x) => s + x * x, 0) / xs.length);
// the height of the term of a mirror pair at 1/2 +- eps (each of weight 1/2) in the prime sum at its own height
const pairHeight = (eps, T) => eps < 1e-5 ? T / 2 : ((Math.exp(eps * T) - 1 - eps * T) + (Math.exp(-eps * T) - 1 + eps * T)) / (2 * eps * eps * T);
// one degree up: the prime powers of one L-function of level N with their weights; x = cos(theta_p) at the good primes, one root at N
function terms7(LV, row, X){ const T = Math.log(X), N = LV.level, c = [], ln = [];
  for (let i = 0; i < LV.primes.length; i++){ const p = LV.primes[i]; if (p > X) break; const lp = Math.log(p), x = row.x[i]; let a = 2, b = 2 * x, n = p, k = 1;
    while (n <= X){ c.push(b * lp / Math.sqrt(n) * (1 - k * lp / T)); ln.push(k * lp); const t = 2 * x * b - a; a = b; b = t; n *= p; k++; } }
  { const lp = Math.log(N); let n = N, k = 1; while (n <= X){ c.push(Math.pow(row.sign / Math.sqrt(N), k) * lp / Math.sqrt(n) * (1 - k * lp / T)); ln.push(k * lp); n *= N; k++; } }
  return {c, ln}; }
const spec7 = (LV, row, X, us) => { const t = terms7(LV, row, X); return us.map(u => { let s = 0; for (let j = 0; j < t.ln.length; j++) s += t.c[j] * Math.cos(u * t.ln[j]); return -s; }); };
const zeros7 = row => row.zeros.concat(row.zeros.map(g => -g), row.rank ? [0] : []);
const background7 = (N, u) => 0.5 * Math.log(N) - Math.log(TWO_PI) + reDigamma(1, u);
const kernels7 = (row, T, u) => { let s = 0; zeros7(row).forEach(g => { s += fejer(u - g, T); }); return s; };
// the square of the pair: the prime powers with the square's own coefficients (the doubled angles), and its Gamma term
function termsSq(LV, obj, X){ const T = Math.log(X), N = LV.level, rows = obj.forms.map(l => LV.rows.find(r => r.label === l)), c = [], ln = [];
  for (let i = 0; i < LV.primes.length; i++){ const p = LV.primes[i]; if (p > X) break; const lp = Math.log(p), th = rows.map(r => Math.acos(Math.max(-1, Math.min(1, r.x[i])))); let n = p, k = 1;
    while (n <= X){ const v = obj.kind === 'product' ? 4 * Math.cos(k * th[0]) * Math.cos(k * th[1]) : 2 * Math.cos(2 * k * th[0]) + 1; c.push(v * lp / Math.sqrt(n) * (1 - k * lp / T)); ln.push(k * lp); n *= p; k++; } }
  { const lp = Math.log(N); let n = N, k = 1; while (n <= X){ const v = obj.kind === 'product' ? Math.pow(obj.eps_bad, k) * (1 + Math.pow(N, -k)) : Math.pow(N, -k); c.push(v * lp / Math.sqrt(n) * (1 - k * lp / T)); ln.push(k * lp); n *= N; k++; } }
  return {c, ln}; }
const specSq = (LV, obj, X, us) => { const t = termsSq(LV, obj, X); return us.map(u => { let s = 0; for (let j = 0; j < t.ln.length; j++) s += t.c[j] * Math.cos(u * t.ln[j]); return -s; }); };
const backgroundSq = (obj, u) => obj.kind === 'product' ? Math.log(obj.level) - 2 * Math.log(TWO_PI) + reDigamma(0.5, u) + reDigamma(1.5, u)
  : Math.log(obj.level) - 0.5 * Math.log(Math.PI) + 0.5 * reDigamma(0.75, u / 2) - Math.log(TWO_PI) + reDigamma(1.5, u);
const kernelsSq = (obj, T, u) => { let s = 0; obj.zeros.forEach(g => { s += fejer(u - g, T) + fejer(u + g, T); }); return s; };
// CORE-END

const PP = primePowers(60000);
const S = {q: 4, a: 3, cut: 62, delta: 0.06, eps: 0, t: Math.log(167), key: '4.3', X: 20000, vac: false, lev: 167, k7: 0, X7: 20000, qi: 0, sq: 6};
const SQ = D.sq;
const LEV = D.lev, levelOf = n => LEV.levels.find(l => l.level === n);
const TG = []; for (let i = 0; i < 346; i++) TG.push(1.1 + 0.02 * i);                 // the grid of the run: x from 3 to 2981
const TGc = TG.filter((t, i) => i % 3 === 0);
const cfmt = (re, im, n = 4) => Math.abs(im) < 5e-7 ? (+re.toFixed(n)).toString() : `${(+re.toFixed(n))} ${im >= 0 ? '+' : '−'} ${(+Math.abs(im).toFixed(n))}i`;
function unit(re, im){ const f = ((Math.atan2(im, re) / TWO_PI) % 1 + 1) % 1; for (const den of [1, 2, 3, 4, 6]){ const k = Math.round(f * den); if (Math.abs(f * den - k) < 1e-6){ const kk = k % den; return kk === 0 ? '1' : den === 2 ? '−1' : den === 4 ? (kk === 1 ? 'i' : '−i') : `e(${kk}/${den})`; } } return cfmt(re, im, 3); }
const glyph = (re, im) => `<svg width="20" height="20" viewBox="-10 -10 20 20" style="vertical-align:-5px"><circle r="7.5" fill="none" stroke="var(--line)"/><circle cx="${(7.5 * re).toFixed(2)}" cy="${(-7.5 * im).toFixed(2)}" r="2.6" fill="var(--c1)"/></svg>`;

// the sectors mod q: every primitive character of the file whose conductor divides q, induced to q
const SEC = {};
function sectorsOf(q){ if (SEC[q]) return SEC[q];
  const out = D.rows.filter(r => q % r.conductor === 0).map(r => { const tab = chiTable(r, q); let name = r.chi, from = '';
    if (r.conductor !== q){ let m = 1; if (r.conductor > 1) for (let n = 2; n < q; n++){ if (gcd(n, q) === 1 && n % r.conductor === +r.chi.split('.')[1] && !ROWS[q + '.' + n]){ m = n; break; } } name = q + '.' + m; from = r.conductor === 1 ? 'the zeta function' : r.chi; }
    return {row: r, tab, name, from, pf: prefixOf(PP, tab, q)}; });
  return (SEC[q] = out); }
const classesOf = q => { const o = []; for (let a = 1; a < q; a++) if (gcd(a, q) === 1) o.push(a); return o; };
const CLS = {};
function classPrefix(q, a){ const k = q + ':' + a; if (!CLS[k]){ const re = new Float64Array(q), im = new Float64Array(q); re[a] = 1; CLS[k] = prefixOf(PP, {re, im}, q); } return CLS[k]; }

function drawSectors(){ const q = S.q, secs = sectorsOf(q), cl = classesOf(q), phi = cl.length;
  $('qv').textContent = q; $('qv2').textContent = q;
  let worst = 0; secs.forEach((s1, i) => secs.forEach((s2, j) => { let re = 0, im = 0; cl.forEach(a => { re += s1.tab.re[a] * s2.tab.re[a] + s1.tab.im[a] * s2.tab.im[a]; im += s1.tab.im[a] * s2.tab.re[a] - s1.tab.re[a] * s2.tab.im[a]; });
    worst = Math.max(worst, Math.hypot(re / phi - (i === j ? 1 : 0), im / phi)); }));
  let h = '<table><tr><th>character</th><th>parity</th>' + cl.map(a => `<th>a = ${a}</th>`).join('') + '<th>L(1, χ)</th><th>first zero γ₁</th><th>zeros below ' + D.height + '</th><th>L-function (LMFDB)</th></tr>';
  secs.forEach(s => { const r = s.row;
    h += `<tr><td class="n">${esc(s.name)}${s.from ? ` <span class="note">from ${esc(s.from)}</span>` : ''}</td><td>${r.conductor === 1 ? 'even' : r.odd ? 'odd' : 'even'}</td>`
      + cl.map(a => `<td class="n">${glyph(s.tab.re[a], s.tab.im[a])} ${unit(s.tab.re[a], s.tab.im[a])}</td>`).join('')
      + `<td class="n">${r.L1 ? cfmt(r.L1[0], r.L1[1], 6) : 'pole: the vacuum'}${D.proved[r.chi] ? '<br>' + D.proved[r.chi] : ''}</td><td class="n">${r.zeros[0].toFixed(6)}</td><td class="n">${r.zeros.length}</td><td class="n">${esc(r.label)}</td></tr>`; });
  $('ctab').innerHTML = h + '</table>';
  $('st-sec').innerHTML = `<div class="stat"><b>${phi}</b><span>sectors: φ(${q})</span></div><div class="stat"><b>1/${phi}</b><span>the vacuum's share of each class</span></div><div class="stat"><b>${fmt(worst, 2)}</b><span>largest defect of orthogonality</span></div><div class="stat"><b>${secs.reduce((n, s) => n + s.row.zeros.length, 0)}</b><span>zeros of these sectors in the file</span></div>`;
  document.querySelectorAll('[data-q]').forEach(b => b.classList.toggle('on', +b.dataset.q === q));
  $('classes').innerHTML = cl.map(a => `<button class="btn${a === S.a ? ' on' : ''}" data-a="${a}">${a}</button>`).join(' ');
}

// both sides of the class a mod q at the time t, with the vacuum taken out, in units of sqrt x. parts: each sector's term
function raceAt(t, eps, cut, parts){ const q = S.q, secs = sectorsOf(q), phi = secs.length, d = S.delta, vacuum = Math.exp(t + d * d / 2), rt = Math.exp(t / 2);
  const prime = (phi * psiPrimes(PP, classPrefix(q, S.a), t, d)[0] - vacuum) / rt; let zero = 0;
  secs.forEach((s, i) => { const z = psiZeros(s.row, t, d, cut, eps), o = inducedOut(s.row, q, t, d), re = z[0] - o[0] - (s.row.conductor === 1 ? vacuum : 0), im = z[1] - o[1], cr = s.tab.re[S.a], ci = -s.tab.im[S.a];
    const pr = (cr * re - ci * im) / rt, pi = (cr * im + ci * re) / rt; zero += pr; if (parts){ parts[i] = parts[i] || []; parts[i].push(Math.hypot(pr, pi)); } });
  return [prime, zero]; }

function drawRace(){ const q = S.q, secs = sectorsOf(q), phi = secs.length, d = S.delta, parts = [];
  $('cutv').textContent = S.cut; $('delv').textContent = d.toFixed(3); $('epsv').textContent = S.eps.toFixed(3);
  const P = [], Zs = []; TG.forEach(t => { const r = raceAt(t, S.eps, S.cut, parts); P.push([t, r[0]]); Zs.push([t, r[1]]); });
  const all = P.concat(Zs).map(p => p[1]), lo = Math.min(...all), hi = Math.max(...all), pad = (hi - lo) * 0.08 + 0.02;
  plot($('c1'), {x: {min: 1, max: 8.1, label: 't = log x'}, y: {min: lo - pad, max: hi + pad, label: '(φ(q)·ψ(x; q, a) − x)/√x'},
    series: [{pts: P, color: 'var(--c1)', line: true, w: 3.2}, {pts: Zs, color: 'var(--c2)', line: true, w: 1.3}], hlines: [{y: 0, label: '', color: 'var(--line)'}], aria: 'the remainder from the sieve and from the zeros'});
  const diff = P.map((p, i) => p[1] - Zs[i][1]), used = secs.reduce((n, s) => n + zerosOf(s.row, S.cut).length, 0);
  $('st-race').innerHTML = `<div class="stat"><b>${used}</b><span>zeros used, in ${phi} sectors</span></div><div class="stat"><b>${fmt(Math.exp(-S.cut * S.cut * d * d / 2), 2)}</b><span>weight of the highest zero used</span></div><div class="stat"><b>${fmt(rmsOf(P.map(p => p[1])), 3)}</b><span>rms of what is left, from the sieve</span></div><div class="stat"><b>${fmt(rmsOf(diff), 2)}</b><span>rms difference, sieve − zeros</span></div>`;
  // the count for small x
  const xs = []; for (let x = 2; x <= 100.001; x += 0.25) xs.push(x);
  const sm = [], zs = [], st = [];
  xs.forEach(x => { const t = Math.log(x), r = raceAt(t, S.eps, S.cut, null), v = Math.exp(t + d * d / 2), rt = Math.exp(t / 2); sm.push([x, r[0] * rt + v]); zs.push([x, r[1] * rt + v]); });
  let run = 0; st.push([2, 0]); for (let i = 0; i < PP.n.length && PP.n[i] <= 100; i++){ if (PP.n[i] % q !== S.a % q) continue; st.push([PP.n[i], run]); run += phi * PP.lp[i]; st.push([PP.n[i], run]); } st.push([100, run]);
  plot($('c2'), {x: {min: 2, max: 100, label: 'x'}, y: {min: -6, max: Math.max(run, 100) * 1.08, label: 'φ(q)·ψ(x; q, a)'},
    series: [{pts: st, color: 'var(--muted)', line: true, w: 1}, {pts: [[2, 2], [100, 100]], color: 'var(--c5)', line: true, dash: true, w: 1.2}, {pts: sm, color: 'var(--c1)', line: true, w: 3.2}, {pts: zs, color: 'var(--c2)', line: true, w: 1.3}], aria: 'the weighted count of primes in the class'});
  bars($('c3'), {w: 1120, h: 240, y: {max: Math.max(0.05, ...parts.map(rmsOf)) * 1.25, label: 'rms of the term / √x'}, cats: secs.map((s, i) => ({label: s.name + (s.row.conductor === 1 ? '\nzeta\'s zeros' : ''), bars: [{v: rmsOf(parts[i]), color: s.row.conductor === 1 ? 'var(--c5)' : 'var(--c1)', tip: `sector ${esc(s.name)}: ${zerosOf(s.row, S.cut).length} zeros used`}]})), aria: 'each sector\'s term'});
}

let SPEC = null;
function drawSpec(){ const row = ROWS[S.key], X = S.X, T = Math.log(X), zeta = row.conductor === 1, us = []; for (let u = 0.25; u <= 50.001; u += 0.05) us.push(u);
  $('xv').textContent = Math.round(X); $('tv').textContent = T.toFixed(3);
  const raw = specPrimes(row, PP, X, us), full = us.map((u, i) => raw[i] + background(row, u) + (zeta ? poleTerm(T, u) : 0));
  const keep = zeta && S.vac, sieve = us.map((u, i) => [u, full[i] - (keep ? poleTerm(T, u) : 0)]), pred = us.map(u => [u, kernels(row, T, u) - (keep ? poleTerm(T, u) : 0)]);
  const peaks = []; for (let i = 1; i < us.length - 1; i++) if (full[i] > full[i - 1] && full[i] >= full[i + 1] && full[i] > T / 4){ const a = full[i - 1], b = full[i], c = full[i + 1]; peaks.push(us[i] + 0.05 * 0.5 * (a - c) / (a - 2 * b + c)); }
  const zs = row.zeros.filter(g => g < 49), miss = zs.map(g => Math.min(...peaks.map(p => Math.abs(p - g)))), res = TWO_PI / T, found = miss.filter(m => m < res / 2).length;
  const ys = sieve.concat(pred).map(p => p[1]), lo = Math.min(...ys, -0.6), hi = Math.max(...ys, T / 2);
  plot($('c4'), {w: 1120, h: 330, x: {min: 0, max: 50, label: 'u: the height on the critical line'}, y: {min: lo - 0.3, max: hi + 0.5, label: '−Re of the prime sum (lifted)'},
    series: [{pts: pred, color: 'var(--c3)', line: true, w: 3.2}, {pts: sieve, color: 'var(--c1)', line: true, w: 1.4}, {pts: zs.map(g => [g, T / 2, `LMFDB: γ = ${g.toFixed(8)}`]), color: 'var(--c2)', r: 3.4}],
    hlines: [{y: 0, label: '', color: 'var(--line)'}], aria: 'the prime sum against the height'});
  $('st-spec').innerHTML = `<div class="stat"><b>${T.toFixed(3)}</b><span>T = log X: the height of a peak is T/2 = ${(T / 2).toFixed(3)}</span></div><div class="stat"><b>${res.toFixed(3)}</b><span>resolution 2π/T</span></div><div class="stat"><b>${found} of ${zs.length}</b><span>LMFDB zeros below 49 with a peak within half the resolution</span></div><div class="stat"><b>${zs.length ? fmt(Math.max(...miss.filter(m => m < res / 2), 0), 2) : '—'}</b><span>largest |peak − zero| among those</span></div><div class="stat"><b>${rmsOf(sieve.map((p, i) => p[1] - pred[i][1])).toFixed(4)}</b><span>rms difference, sieve − kernels</span></div>`;
  document.querySelectorAll('[data-key]').forEach(b => b.classList.toggle('on', b.dataset.key === S.key));
  $('vac').classList.toggle('on', S.vac); $('vac').disabled = !zeta; $('vac').style.opacity = zeta ? 1 : 0.45;
  let i1 = 0; us.forEach((u, i) => { if (Math.abs(u - row.zeros[0]) < Math.abs(us[i1] - row.zeros[0])) i1 = i; });
  SPEC = {T, first: full[i1]}; drawGrowth(); }

function drawGrowth(){ if (!SPEC) return; const a = [], b = [], c = []; for (let T = 3; T <= 11.5; T += 0.1){ a.push([T, T / 2]); b.push([T, pairHeight(S.eps, T)]); c.push([T, 2 * pairHeight(0.5, T)]); }
  plot($('c5'), {w: 1120, h: 280, x: {min: 3, max: 11.5, label: 'T = log X'}, y: {min: 1, max: 300, log: true, label: 'height of the term'},
    series: [{pts: c, color: 'var(--c5)', line: true}, {pts: S.eps > 0 ? b : [], color: 'var(--c2)', line: true}, {pts: a, color: 'var(--c1)', line: true}],
    marks: SPEC.first > 1 ? [{x: SPEC.T, y: SPEC.first, label: 'first zero, from the sieve', color: 'var(--ink)'}] : [], aria: 'growth of the terms with the time'}); }

function drawPair(){ const t = S.t, x = Math.exp(t), e = S.eps;
  $('ttv').textContent = t.toFixed(3); $('xxv').textContent = x < 1e5 ? (+x.toFixed(2)).toString() : x.toExponential(2);
  $('st-pair').innerHTML = `<div class="stat"><b>${Math.tanh(t / 2).toFixed(6)}</b><span>velocity of the pole pair: (x − 1)/(x + 1)</span></div><div class="stat"><b>${(1 / Math.cosh(t / 2)).toFixed(6)}</b><span>its spin a/M = 1/cosh(t/2)</span></div><div class="stat"><b>0</b><span>velocity of a zero on the line with its mirror; spin 1</span></div><div class="stat"><b>${Math.tanh(e * t).toFixed(6)}</b><span>velocity of a pair at ½ ± ${e.toFixed(3)} (a model)</span></div><div class="stat"><b>${(0.5 - e).toFixed(3)}</b><span>the gap 1 − sup β of the model</span></div>`;
  const v = [], w = [], z = []; for (let s = 0; s <= 12.001; s += 0.05){ v.push([s, Math.tanh(s / 2)]); w.push([s, Math.tanh(e * s)]); z.push([s, 0]); }
  plot($('c6'), {x: {min: 0, max: 12, label: 't = log x'}, y: {min: -0.05, max: 1.05, label: 'velocity of the pair'},
    series: [{pts: z, color: 'var(--c1)', line: true}, {pts: e > 0 ? w : [], color: 'var(--c2)', line: true}, {pts: v, color: 'var(--c5)', line: true},
      {pts: [2, 3, 5, 7, 11, 167].map(p => [Math.log(p), (p - 1) / (p + 1), `the walk at q = ${p}: (q − 1)/(q + 1) = ${((p - 1) / (p + 1)).toFixed(6)}`]), color: 'var(--ink)', r: 3.2}],
    vlines: [{x: t, label: 'x = ' + (x < 1e4 ? (+x.toFixed(1)) : x.toExponential(1)), color: 'var(--muted)'}], aria: 'velocity of the pair against the time'}); }

function drawVote(){ const prim = TGc.map(t => raceAt(t, 0, 0, null)[0]), pts = [];
  for (let k = 0; k <= 40; k++){ const e = k * 0.005, dif = TGc.map((t, i) => prim[i] - raceAt(t, e, S.cut, null)[1]); pts.push([e, rmsOf(dif), `ε = ${e.toFixed(3)}: rms difference ${fmt(rmsOf(dif), 3)}`]); }
  const ys = pts.map(p => p[1]), now = pts.reduce((b, p) => Math.abs(p[0] - S.eps) < Math.abs(b[0] - S.eps) ? p : b);
  plot($('c7'), {x: {min: -0.005, max: 0.205, label: 'ε: the distance of the zeros from the line (a model)'}, y: {min: Math.min(...ys) / 2, max: Math.max(...ys) * 2, log: true, label: 'rms (sieve − zeros)/√x'},
    series: [{pts, color: 'var(--c2)', line: true, r: 2.4}], marks: [{x: now[0], y: now[1], label: 'now', color: 'var(--ink)'}], aria: 'the mismatch against the distance from the line'}); }

function drawLevel(){ const LV = levelOf(S.lev), N = LV.level, X = S.X7, T = Math.log(X), us = []; for (let u = 0; u <= 30.001; u += 0.05) us.push(u);
  $('xv7').textContent = Math.round(X); $('tv7').textContent = T.toFixed(3);
  document.querySelectorAll('[data-lev]').forEach(b => b.classList.toggle('on', +b.dataset.lev === S.lev));
  $('lfs7').innerHTML = LV.rows.length ? LV.rows.map((r, i) => `<button class="btn${i === S.k7 ? ' on' : ''}" data-k7="${i}" data-tip="${esc(r.label)}: a₂ = ${r.a2.toFixed(6)}, sign ${r.sign > 0 ? '+1' : '−1'}">${esc(r.label.split('-').pop())}${r.sign < 0 ? ' −' : ''}</button>`).join(' ') : '<span class="note" style="margin:0">none: one class</span>';
  const n = LV.primes.filter(p => p <= X).length, vac = [];
  for (let v = Math.log(2); v <= Math.log(Math.max(X, 100)); v += 0.02){ const p = Math.exp(v); vac.push([p, (p + 1) / (2 * Math.sqrt(p))]); }
  const pairsPlot = (lo, hi) => plot($('c9'), {x: {min: 2, max: Math.max(X, 100), log: true, label: 'p'}, y: {min: -1.25, max: 1.6, label: 'a_p / (2√p)'},
    series: [{pts: hi, color: 'var(--c1)', r: 1.3}, {pts: lo, color: 'var(--c3)', r: 2.8}, {pts: vac, color: 'var(--c5)', line: true}],
    hlines: [{y: 1, label: 'the bound of Ramanujan', color: 'var(--open)'}, {y: -1, label: '', color: 'var(--open)'}], aria: 'the local pairs against the bound'});
  if (!LV.rows.length){
    $('st-l7').innerHTML = `<div class="stat"><b>${LV.classes}</b><span>class at level ${N}</span></div><div class="stat"><b>0</b><span>L-functions: no observable off the constants</span></div><div class="stat"><b>p + 1</b><span>the one eigenvalue at every prime: the vacuum, the pair at β = 1</span></div><div class="stat"><b>${((X + 1) / (2 * Math.sqrt(X))).toFixed(3)}</b><span>(p + 1)/(2√p) at p = X: outside the bound</span></div>`;
    const empty = t => `<p class="note" style="margin:18px 4px 22px">${t}</p>`;
    $('c8').innerHTML = empty(`Level ${N}: one class. There is no observable off the constants, so no eigenvalue, no zero and no L-function: the prime sum is empty. What is left is the vacuum, the half-step sum of the constants, <span class="mono">p + 1</span> at every prime.`);
    $('c10').innerHTML = empty('No rotation: there is no pair off the constants.'); pairsPlot([], []); return; }
  if (S.k7 >= LV.rows.length) S.k7 = 0;
  const row = LV.rows[S.k7], raw = spec7(LV, row, X, us), lift = us.map((u, i) => [u, raw[i] + background7(N, u)]), pred = us.map(u => [u, kernels7(row, T, u)]);
  const peaks = []; for (let i = 1; i < us.length - 1; i++) if (lift[i][1] > lift[i - 1][1] && lift[i][1] >= lift[i + 1][1] && lift[i][1] > T / 4){ const a = lift[i - 1][1], b = lift[i][1], c = lift[i + 1][1]; peaks.push(us[i] + 0.05 * 0.5 * (a - c) / (a - 2 * b + c)); }
  const res = TWO_PI / T, near = g => peaks.length ? Math.min(...peaks.map(p => Math.abs(p - g))) : Infinity;
  const listed = row.zeros.slice(0, row.lmfdb), above = row.zeros.slice(row.lmfdb).filter(g => g < 29), fl = listed.filter(g => near(g) < res / 2).length, fa = above.filter(g => near(g) < res / 2).length;
  const keep = us.map((u, i) => i).filter(i => us[i] <= 26 && us[i] >= 0.25);
  const ys = lift.concat(pred).map(p => p[1]);
  plot($('c8'), {w: 1120, h: 330, x: {min: 0, max: 30, label: 'u: the height on the critical line'}, y: {min: Math.min(...ys, -0.6) - 0.3, max: Math.max(...ys, T / 2) + 0.5, label: '−Re of the prime sum (lifted)'},
    series: [{pts: pred, color: 'var(--c3)', line: true, w: 3.2}, {pts: lift, color: 'var(--c1)', line: true, w: 1.4},
      {pts: (row.rank ? [[0, T / 2, 'the zero at the centre (sign −1)']] : []).concat(listed.map(g => [g, T / 2, `LMFDB: γ = ${g.toFixed(10)}`])), color: 'var(--c2)', r: 3.4},
      {pts: row.zeros.slice(row.lmfdb).filter(g => g <= 30).map(g => [g, T / 2, `PARI (not in LMFDB's list): γ = ${g.toFixed(10)}`]), color: 'var(--c4)', r: 3.4, open: true}],
    hlines: [{y: 0, label: '', color: 'var(--line)'}], aria: 'the prime sum against the height'});
  const xs = row.x.slice(0, n), big = Math.max(...xs.map(Math.abs));
  $('st-l7').innerHTML = `<div class="stat"><b>${LV.classes}</b><span>classes at level ${N}: ${LV.rows.length} L-function${LV.rows.length > 1 ? 's' : ''} and the vacuum</span></div><div class="stat"><b>${row.a2 >= 0 ? '+' : '−'}${Math.abs(row.a2).toFixed(6)}</b><span>a₂ of ${esc(row.label)}; newform ${N}.2.a.${row.orbit}</span></div><div class="stat"><b>${row.sign > 0 ? '+1' : '−1'}</b><span>sign: the eigenvalue of the flip${row.rank ? '; a zero at the centre' : ''}</span></div><div class="stat"><b>${row.zeros[0].toFixed(4)}</b><span>its lowest zero above the centre</span></div><div class="stat"><b>${fl} of ${listed.length}</b><span>zeros LMFDB lists with a peak within half the resolution ${res.toFixed(3)}</span></div><div class="stat"><b>${fa} of ${above.length}</b><span>zeros above LMFDB's list (below 29) with a peak</span></div><div class="stat"><b>${rmsOf(keep.map(i => lift[i][1] - pred[i][1])).toFixed(4)}</b><span>rms difference, sum − kernels, u ≤ 26</span></div><div class="stat"><b>${big.toFixed(6)}</b><span>largest |a_p|/(2√p) over the ${n} primes up to X</span></div>`;
  const lo = [], hi = []; for (let i = 0; i < n; i++){ const p = LV.primes[i], pt = [p, xs[i], `p = ${p}: a_p/(2√p) = ${xs[i].toFixed(6)}`]; (p < 100 ? lo : hi).push(pt); }
  pairsPlot(lo, hi);
  const B = 24, hist = a => { const h = new Array(B).fill(0); a.forEach(x => { h[Math.min(B - 1, Math.floor(Math.acos(Math.max(-1, Math.min(1, x))) / Math.PI * B))]++; }); const out = [[0, 0]]; h.forEach((c, i) => { const d = c / a.length / (Math.PI / B); out.push([i * Math.PI / B, d], [(i + 1) * Math.PI / B, d]); }); out.push([Math.PI, 0]); return out; };
  const all = []; LV.rows.forEach(r => { for (let i = 0; i < n; i++) all.push(r.x[i]); });
  const st = []; for (let t = 0; t <= Math.PI + 1e-9; t += Math.PI / 120) st.push([t, 2 / Math.PI * Math.sin(t) ** 2]);
  plot($('c10'), {x: {min: 0, max: Math.PI, label: 'θ_p', ticks: [0, Math.PI / 4, Math.PI / 2, 3 * Math.PI / 4, Math.PI], fmt: v => ['0', 'π/4', 'π/2', '3π/4', 'π'][Math.round(v / (Math.PI / 4))]}, y: {min: 0, max: 0.9, label: 'density'},
    series: [{pts: st, color: 'var(--c5)', line: true, w: 2.4}, {pts: hist(all), color: 'var(--muted)', line: true, w: 1.2}, {pts: hist(xs), color: 'var(--c1)', line: true, w: 1.6}], aria: 'the angles against the law of Sato and Tate'}); }

// every zero of every L-function, one row each, level by level
function drawStrip(){ const rows = []; LEV.levels.forEach(l => { if (!l.rows.length) rows.push({level: l.level, none: true}); l.rows.forEach(r => rows.push({level: l.level, r})); });
  const n = rows.length, col = {11: 'var(--c3)', 23: 'var(--c5)', 167: 'var(--c1)'}, series = [];
  rows.forEach((q, i) => { if (q.none) return; const y = n - 1 - i, r = q.r;
    const c = r.sign < 0 ? 'var(--c2)' : col[q.level];
    series.push({pts: (r.rank ? [[0, y, `${r.label}: a zero at the centre`]] : []).concat(r.zeros.slice(0, r.lmfdb).map(g => [g, y, `${r.label}: γ = ${g.toFixed(6)} (LMFDB lists it)`])), color: c, r: 2.7});
    series.push({pts: r.zeros.slice(r.lmfdb).map(g => [g, y, `${r.label}: γ = ${g.toFixed(6)} (PARI)`]), color: c, r: 2.7, open: true}); });
  plot($('c11'), {w: 1120, h: 60 + 19 * n, x: {min: -0.5, max: 32.5, label: 'height of the zero'}, y: {min: -0.7, max: n - 0.3, label: 'level · L-function', ticks: rows.map((q, i) => n - 1 - i),
    fmt: v => { const q = rows[n - 1 - Math.round(v)]; return q.none ? `${q.level} · none` : `${q.level} · ${q.r.label.split('-').pop()}`; }}, series, aria: 'the zeros of every L-function, level by level'}); }

// balance and mass: what each observable of the level pays at the norm q, against the floor
function drawBalance(){ const LV = levelOf(S.lev), small = LV.primes.filter(p => p < 100), n = LV.rows.length;
  if (S.qi >= small.length) S.qi = small.length - 1;
  const i = S.qi, q = small[i], sq = Math.sqrt(q), floor = (sq - 1) ** 2, ceil = (sq + 1) ** 2;
  $('qi').max = small.length - 1; $('qi').value = i; $('qv3').textContent = q;
  const pay = LV.rows.map(r => q + 1 - 2 * sq * r.x[i]), ptsE = [], ptsO = [];
  LV.rows.forEach((r, j) => (r.sign < 0 ? ptsO : ptsE).push([j + 1, pay[j], `${r.label}: (q + 1) − a_q = ${pay[j].toFixed(4)}; the floor is ${floor.toFixed(4)}`]));
  plot($('c12'), {w: 1120, h: 300, x: {min: -0.7, max: Math.max(n, 2) + 0.7, label: 'the observable: the constants, then each eigen-observable off them', ticks: Array.from({length: n + 1}, (v, k) => k), fmt: k => k === 0 ? 'constants' : LV.rows[k - 1].label.split('-').pop()},
    y: {min: -0.07 * ceil, max: ceil * 1.1, label: 'what it pays: (q + 1) − a_q'},
    series: [{pts: ptsE, color: 'var(--c1)', r: 4}, {pts: ptsO, color: 'var(--c2)', r: 4}, {pts: [[0, 0, 'the constants: balanced, they pay nothing']], color: 'var(--c5)', r: 5}],
    hlines: [{y: floor, label: `the floor (√q − 1)² = ${floor.toFixed(4)}`, color: 'var(--open)'}, {y: ceil, label: `(√q + 1)² = ${ceil.toFixed(3)}`, color: 'var(--muted)'}], aria: 'what each observable pays at the norm q'});
  const fl = small.map(p => [p, (Math.sqrt(p) - 1) ** 2]), least = n ? small.map((p, k) => { const v = Math.min(...LV.rows.map(r => p + 1 - 2 * Math.sqrt(p) * r.x[k])); return [p, v, `q = ${p}: the least paid is ${v.toFixed(4)}; the floor is ${((Math.sqrt(p) - 1) ** 2).toFixed(4)}`]; }) : [];
  plot($('c13'), {w: 1120, h: 270, x: {min: 1.8, max: 100, log: true, label: 'the norm q', ticks: [2, 3, 5, 10, 20, 50, 100]}, y: {min: 0.1, max: 150, log: true, label: 'paid'},
    series: [{pts: fl, color: 'var(--open)', line: true}, {pts: least, color: 'var(--c1)', r: 3.2}], vlines: [{x: q, label: 'q = ' + q, color: 'var(--muted)'}], aria: 'the least paid against the floor at every norm below 100'});
  // the flip and its heat, at this norm
  { const kept = 4 * q / (q + 1) ** 2, lost = ((q - 1) / (q + 1)) ** 2, kap = (q - 1) / (q * (q + 1)), K = [], G = [], KP = [], top = (Math.SQRT2 - 1) ** 2;
    $('st-heat').innerHTML = `<div class="stat"><b>${kept.toFixed(6)}</b><span>kept by one flip, at most: the spin squared, 4q/(q + 1)²</span></div><div class="stat"><b>${lost.toFixed(6)}</b><span>given up, at least: the velocity squared</span></div><div class="stat"><b>${((q - 1) / (q + 1)).toFixed(6)}</b><span>velocity = 2κ₊r₊ = 4π r₊ T, with r₊ = q/2</span></div><div class="stat"><b>${kap.toFixed(6)}</b><span>surface gravity κ₊</span></div><div class="stat"><b>${(kap / TWO_PI).toFixed(6)}</b><span>temperature κ₊/2π</span></div>`;
    for (let v = 0; v <= Math.log(100) + 1e-9; v += 0.02){ const t = Math.exp(v); K.push([t, 4 * t / (t + 1) ** 2]); G.push([t, ((t - 1) / (t + 1)) ** 2]); }
    plot($('c16'), {x: {min: 1, max: 100, log: true, label: 'the norm q', ticks: [1, 2, 3, 5, 10, 20, 50, 100]}, y: {min: 0, max: 1.05, label: 'share of the square norm'},
      series: [{pts: K, color: 'var(--c1)', line: true}, {pts: G, color: 'var(--c2)', line: true}], marks: [{x: q, y: kept, label: 'kept', color: 'var(--c1)'}, {x: q, y: lost, label: 'given up', color: 'var(--c2)'}], aria: 'what a flip keeps and gives up'});
    for (let t = 1; t <= 12.001; t += 0.05) KP.push([t, (t - 1) / (t * (t + 1))]);
    plot($('c17'), {x: {min: 1, max: 12, label: 'the norm q'}, y: {min: 0, max: 0.2, label: 'κ₊'},
      series: [{pts: KP, color: 'var(--c5)', line: true}, {pts: [[2, 1 / 6, 'q = 2: κ₊ = 1/6'], [3, 1 / 6, 'q = 3: κ₊ = 1/6']], color: 'var(--ink)', r: 3.6}],
      hlines: [{y: top, label: '(√2 − 1)² = ' + top.toFixed(6), color: 'var(--open)'}], vlines: [{x: 1 + Math.SQRT2, label: 'q = 1 + √2', color: 'var(--muted)'}],
      marks: q <= 12 ? [{x: q, y: kap, label: 'q = ' + q, color: 'var(--c5)'}] : [], aria: 'the surface gravity against the norm'}); }
  const mn = n ? Math.min(...pay) : null, ratios = least.map((v, k) => v[1] / fl[k][1]);
  $('st-bal').innerHTML = `<div class="stat"><b>${n}</b><span>way${n === 1 ? '' : 's'} to break the balance at level ${LV.level}${n ? '' : ': one class, nothing to break'}</span></div><div class="stat"><b>${q + 1}</b><span>half-steps of norm ${q} from each class: the balance is over ${q + 1}</span></div><div class="stat"><b>${floor.toFixed(4)}</b><span>the floor (√q − 1)²</span></div>`
    + (n ? `<div class="stat"><b>${mn.toFixed(4)}</b><span>the least paid at this norm: ${(mn / floor).toFixed(3)} of the floor</span></div><div class="stat"><b>${Math.min(...ratios).toFixed(3)}</b><span>the nearest to the floor over the norms below 100 (1 would be on it)</span></div>` : `<div class="stat"><b>0</b><span>paid by the constants; there is nothing else</span></div>`); }

// the square of the pair
function drawSquare(){ const obj = SQ.objects[S.sq], LV = levelOf(obj.level), X = 20000, T = Math.log(X), us = []; for (let u = 0; u <= 16.001; u += 0.05) us.push(u);
  const raw = specSq(LV, obj, X, us), lift = us.map((u, i) => [u, raw[i] + backgroundSq(obj, u)]), pred = us.map(u => [u, kernelsSq(obj, T, u)]);
  const keep = us.map((u, i) => i).filter(i => us[i] >= 0.25 && us[i] <= 14), ys = lift.concat(pred).map(p => p[1]);
  plot($('c14'), {w: 1120, h: 320, x: {min: 0, max: 16, label: 'u: the height on the critical line'}, y: {min: Math.min(...ys, -0.6) - 0.3, max: Math.max(...ys, T / 2) + 0.5, label: '−Re of the prime sum of the square (lifted)'},
    series: [{pts: pred, color: 'var(--c3)', line: true, w: 3.2}, {pts: lift, color: 'var(--c1)', line: true, w: 1.4}, {pts: obj.zeros.filter(g => g <= 16).map(g => [g, T / 2, `γ = ${g.toFixed(10)}`]), color: 'var(--c4)', r: 3.4}],
    hlines: [{y: 0, label: '', color: 'var(--line)'}], aria: 'the prime sum of the square against the height'});
  $('st-sq').innerHTML = `<div class="stat"><b>${obj.degree}</b><span>degree; conductor ${obj.level}²; sign +1</span></div><div class="stat"><b>${obj.centre.toFixed(4)}</b><span>its value at the centre: not zero</span></div><div class="stat"><b>${obj.zeros[0].toFixed(4)}</b><span>its lowest zero</span></div><div class="stat"><b>${obj.zeros.length}</b><span>zeros below ${SQ.height}</span></div><div class="stat"><b>${rmsOf(keep.map(i => lift[i][1] - pred[i][1])).toFixed(4)}</b><span>rms difference, sum − kernels, u ≤ 14</span></div>`;
  document.querySelectorAll('[data-sq]').forEach(b => b.classList.toggle('on', +b.dataset.sq === S.sq)); }

function drawPairSquare(){ const rows = [];
  [23, 167].forEach(N => { const LV = levelOf(N), prod = SQ.objects.find(o => o.level === N && o.kind === 'product');
    prod.forms.forEach(l => { const r = LV.rows.find(x => x.label === l); rows.push({lab: `${N} pair ${l.split('-').pop()}`, zeros: (r.rank ? [0] : []).concat(r.zeros.filter(g => g <= SQ.height)), c: 'var(--c2)', tip: l}); });
    SQ.objects.filter(o => o.level === N && o.kind !== 'product').forEach((o, k) => rows.push({lab: `${N} Sym² ${k + 1}`, zeros: o.zeros, c: 'var(--c1)', tip: o.name}));
    rows.push({lab: `${N} product`, zeros: prod.zeros, c: 'var(--c4)', tip: prod.name}); });
  const n = rows.length;
  plot($('c15'), {w: 1120, h: 60 + 22 * n, x: {min: -0.5, max: SQ.height + 0.5, label: 'height of the zero'}, y: {min: -0.7, max: n - 0.3, label: '', ticks: rows.map((q, i) => n - 1 - i), fmt: v => rows[n - 1 - Math.round(v)].lab},
    series: rows.map((q, i) => ({pts: q.zeros.map(g => [g, n - 1 - i, `${q.tip}: γ = ${g.toFixed(6)}`]), color: q.c, r: 2.8})), aria: 'the zeros of the pair and of its square'}); }

function drawCheckSq(){ const g = SQ.grid, T = Math.log(g.X), us = []; for (let i = 0; g.u0 + g.step * i <= g.top + 1e-9; i++) us.push(g.u0 + g.step * i);
  SQ.objects.forEach((o, k) => { const raw = specSq(levelOf(o.level), o, g.X, us), v = rmsOf(us.map((u, j) => raw[j] - (kernelsSq(o, T, u) - backgroundSq(o, u)))), ok = Math.abs(v - o.rms) <= 0.05 * o.rms;
    $('cq' + k).innerHTML = `${v.toFixed(4)} <span class="badge ${ok ? 'v-pos' : 'v-neg'}">${ok ? 'agrees' : 'differs'}</span>`; }); }

function drawCheck7(){ const g = LEV.grid, T = Math.log(g.X), us = []; for (let i = 0; g.u0 + g.step * i <= g.top + 1e-9; i++) us.push(g.u0 + g.step * i); let k = 0;
  LEV.levels.forEach(LV => LV.rows.forEach(r => { const raw = spec7(LV, r, g.X, us), v = rmsOf(us.map((u, j) => raw[j] - (kernels7(r, T, u) - background7(LV.level, u)))), ok = Math.abs(v - r.rms) <= 0.05 * r.rms;
    $('cl' + k++).innerHTML = `${v.toFixed(4)} <span class="badge ${ok ? 'v-pos' : 'v-neg'}">${ok ? 'agrees' : 'differs'}</span>`; })); }

function drawCheck(){ let worst = 0;
  D.rows.forEach((r, i) => { const q = r.conductor, pf = prefixOf(PP, chiTable(r, q), q), d = D.grid.delta, dif = [];
    TG.forEach(t => { const a = psiPrimes(PP, pf, t, d), z = psiZeros(r, t, d, 1e9, 0), rt = Math.exp(t / 2); dif.push(Math.hypot(a[0] - z[0], a[1] - z[1]) / rt); });
    const v = rmsOf(dif), ok = Math.abs(v - r.rms) <= 0.05 * r.rms; $('ck' + i).innerHTML = `${v.toExponential(2)} <span class="badge ${ok ? 'v-pos' : 'v-neg'}">${ok ? 'agrees' : 'differs'}</span>`; });
  D.probe.forEach(p => { const r = ROWS[p.chi], q = r.conductor, a = psiPrimes(PP, prefixOf(PP, chiTable(r, q), q), p.t, p.delta), z = psiZeros(r, p.t, p.delta, 1e9, 0);
    worst = Math.max(worst, Math.hypot(a[0] - p.primes[0], a[1] - p.primes[1]), Math.hypot(z[0] - p.zeros[0], z[1] - p.zeros[1])); });
  $('probe').textContent = `Five values of each side at single times (χ = ${D.probe.map(p => p.chi).join(', ')}): the largest difference between this page and the run is ${worst.toExponential(1)}.`; }

// controls
$('lfs').innerHTML = D.rows.map(r => `<button class="btn" data-key="${r.chi}">${r.conductor === 1 ? 'zeta' : r.chi}</button>`).join(' ');
const todo = {}; let pending = false;
function ask(...what){ what.forEach(w => { todo[w] = 1; }); if (pending) return; pending = true;
  setTimeout(() => { pending = false; const t = Object.assign({}, todo); Object.keys(todo).forEach(k => delete todo[k]);
    if (t.sectors) drawSectors(); if (t.race) drawRace(); if (t.spec) drawSpec(); else if (t.growth) drawGrowth(); if (t.pair) drawPair(); if (t.vote) drawVote(); if (t.level) drawLevel(); if (t.balance) drawBalance(); if (t.square) drawSquare(); }, 0); }
document.addEventListener('click', ev => { const b = ev.target.closest && ev.target.closest('button'); if (!b) return;
  if (b.dataset.q){ S.q = +b.dataset.q; if (gcd(S.a, S.q) !== 1 || S.a >= S.q) S.a = S.q - 1; ask('sectors', 'race', 'vote'); }
  else if (b.dataset.a){ S.a = +b.dataset.a; ask('sectors', 'race', 'vote'); }
  else if (b.dataset.sq !== undefined){ S.sq = +b.dataset.sq; ask('square'); }
  else if (b.dataset.lev){ S.lev = +b.dataset.lev; S.k7 = 0; ask('level', 'balance'); }
  else if (b.dataset.k7 !== undefined){ S.k7 = +b.dataset.k7; ask('level'); }
  else if (b.dataset.key){ S.key = b.dataset.key; if (ROWS[S.key].conductor !== 1) S.vac = false; ask('spec'); }
  else if (b.id === 'vac'){ S.vac = !S.vac; ask('spec'); } });
$('cut').addEventListener('input', e => { S.cut = +e.target.value; ask('race', 'vote'); });
$('del').addEventListener('input', e => { S.delta = +e.target.value; ask('race', 'vote'); });
$('eps').addEventListener('input', e => { S.eps = +e.target.value; ask('race', 'growth', 'pair', 'vote'); });
$('bigx').addEventListener('input', e => { S.X = Math.pow(10, +e.target.value); ask('spec'); });
$('tt').addEventListener('input', e => { S.t = +e.target.value; ask('pair'); });
$('bigx7').addEventListener('input', e => { S.X7 = Math.min(20000, Math.pow(10, +e.target.value)); ask('level'); });
$('qi').addEventListener('input', e => { S.qi = +e.target.value; ask('balance'); });
$('sqs').innerHTML = SQ.objects.map((o, k) => `<button class="btn" data-sq="${k}">${esc(o.name)}</button>`).join(' ');
drawSectors(); drawRace(); drawSpec(); drawPair(); drawVote(); drawLevel(); drawStrip(); drawBalance(); drawSquare(); drawPairSquare(); drawCheck(); setTimeout(drawCheck7, 30); setTimeout(drawCheckSq, 60);
'''

if __name__ == '__main__':
    main()
