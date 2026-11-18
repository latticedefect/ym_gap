#!/usr/bin/env python3
"""Rapidity per link on the exact Z2 tori (2026-11-17).

Tom: "that's fine but the connections tell us the mechanism"; "Yes, write it".

Question. YMGap/SurfaceGravity.lean: for two eigenvalues x > y of the transfer step the velocity is
(x - y)/(x + y) = tanh(tau), tau = (1/2) log(x/y), and rapidities add when steps are composed. At zero spatial
coupling the kinetic step contracts a loop once for each of its links (WordHolonomy.word_sq_le; the plaquette is
letter^4, PlaquetteLetter.kin_plaquette), so the rapidity of a loop of k links is k times the rapidity of one link,
which for Z2 is beta* = -(1/2) log tanh(beta), the dual coupling. With the spatial plaquettes on, how much of that
rapidity per link is left, for the lightest no-flux state (read against a plaquette, 4 links) and for the lightest
state with one flux line (read against the shortest loop round that period)?

No new computation of spectra. This script reads the receipt of the small-torus run,
scratch_small_torus/_out/small_torus_z2_main.json (small_torus_transfer_2026_11_16.sage: exact transfer step
T = D K D of Z2 gauge theory, isotropic coupling, by flux sector), and derives:

  tau_0   = -(1/2) log(ratio_zero) / 4                 lightest no-flux state over the vacuum, per link of a plaquette
  tau_f   = min over the sectors with one flux line of
            -(1/2) log(flux_top / lam1) / (that period)  lightest one-flux state, per link of the shortest wrapping loop
  beta*   = -(1/2) log(ell),  ell = tanh(beta)          the rapidity of one link at zero spatial coupling

Run from this folder: /usr/bin/python3 rapidity_per_link_2026_11_17.py   (standard library only)
Writes _out_rapidity_per_link.txt and _out_rapidity_per_link.json.

Controls: (C1) ell in the receipt equals tanh(beta) to 1e-12; (C2) every ratio is in (0, 1]; (C3) the receipt's
check (D), flux top <= ell^(shortest period), in this form: tau_f <= beta* whenever... no: flux_top <= ell^L is an
absolute bound, and lam1 <= 1, so it does not bound tau_f; it is reported, not asserted.
"""
import json
import math
import os

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, '..', 'scratch_small_torus', '_out', 'small_torus_z2_main.json')

rows = json.load(open(SRC))
out, lines = [], []
ok1 = ok2 = True
for r in rows:
    dims = [int(x) for x in r['dims'].split('x')]
    beta, ell, lam1 = r['beta'], r['ell'], r['lam1']
    ok1 &= abs(ell - math.tanh(beta)) < 1e-12
    bstar = -0.5 * math.log(ell)
    ok2 &= 0 < r['ratio_zero'] <= 1
    tau0 = -0.5 * math.log(r['ratio_zero']) / 4
    best = None
    for e, top in r['flux_tops'].items():
        bits = [int(c) for c in e]
        if sum(bits) != 1:
            continue                      # one flux line only: its shortest loop is the straight line of that period
        period = dims[bits.index(1)]
        ratio = top / lam1
        ok2 &= 0 < ratio <= 1 + 1e-12
        tau = -0.5 * math.log(min(ratio, 1.0)) / period
        if best is None or tau < best[0]:
            best = (tau, period, e, ratio)
    out.append({'dims': r['dims'], 'P': r['P'], 'beta': beta, 'beta_star': bstar, 'tau0': tau0, 'tau0_over': tau0 / bstar,
                'tau_f': best[0], 'tau_f_over': best[0] / bstar, 'period': best[1], 'sector': best[2],
                'ratio_zero': r['ratio_zero'], 'ratio_flux_sector': best[3]})

order = ['2x2', '2x3', '3x3', '3x4', '4x4', '4x5', '2x2x2']
betas = sorted({o['beta'] for o in out})
get = {(o['dims'], o['beta']): o for o in out}
lines.append('Rapidity per link on the exact Z2 tori, derived from scratch_small_torus/_out/small_torus_z2_main.json')
lines.append('controls: C1 ell = tanh(beta): %s; C2 ratios in (0, 1]: %s; rows: %d' % ('PASS' if ok1 else 'FAIL', 'PASS' if ok2 else 'FAIL', len(out)))
lines.append('')
lines.append('A. Lightest one-flux state over the vacuum, per link of the shortest wrapping loop, as a fraction of beta*')
lines.append('| beta | beta* | ' + ' | '.join(order) + ' |')
lines.append('|---|---|' + '---|' * len(order))
for b in betas:
    lines.append('| %.2f | %.3f | ' % (b, get[(order[0], b)]['beta_star']) + ' | '.join('%.3f' % get[(d, b)]['tau_f_over'] for d in order) + ' |')
lines.append('')
lines.append('B. Lightest no-flux state over the vacuum, per link of a plaquette, as a fraction of beta*')
lines.append('| beta | beta* | ' + ' | '.join(order) + ' |')
lines.append('|---|---|' + '---|' * len(order))
for b in betas:
    lines.append('| %.2f | %.3f | ' % (b, get[(order[0], b)]['beta_star']) + ' | '.join('%.3f' % get[(d, b)]['tau0_over'] for d in order) + ' |')
lines.append('')
lines.append('C. The same two, in absolute value (rapidity per link), and the period of the softest flux line')
lines.append('| beta | slice | beta* | no flux, per plaquette link | one flux line, per link | period |')
lines.append('|---|---|---|---|---|---|')
for b in betas:
    for d in order:
        o = get[(d, b)]
        lines.append('| %.2f | %s | %.4f | %.4f | %.4f | %d |' % (b, d, o['beta_star'], o['tau0'], o['tau_f'], o['period']))
txt = '\n'.join(lines) + '\n'
open(os.path.join(HERE, '_out_rapidity_per_link.txt'), 'w').write(txt)
json.dump({'source': 'scratch_small_torus/_out/small_torus_z2_main.json', 'controls': {'C1': bool(ok1), 'C2': bool(ok2)},
           'order': order, 'betas': betas, 'rows': out}, open(os.path.join(HERE, '_out_rapidity_per_link.json'), 'w'), indent=1)
print(txt)
