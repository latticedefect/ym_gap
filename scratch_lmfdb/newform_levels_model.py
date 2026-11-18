#!/usr/bin/env python3
"""scratch_lmfdb/newform_levels_model.py — the model one degree up, level by level: 11, 13, 23, 167. The reference run.

Tom, 2026-11-17: "Yes, level 167"; "also see how it changes level to level and then 13".

The same reading as `dirichlet_model.py`, for the L-functions of the newforms of weight 2 and prime level `N`: the
eigenvalues off the constants of the walk on the lattice classes of level `N` (ym_gap `LatticeClasses`, `Level23`,
`Level167Curves`). Here each prime carries a pair: `a_p = 2 sqrt(p) cos(theta_p)`, the local factor is
`(1 - e^{i theta} p^{-s})(1 - e^{-i theta} p^{-s})` in the normalisation with the line at `Re s = 1/2`, and the prime
power `p^k` counts with `2 cos(k theta_p) log p`. At level 13 there is one class and no newform: nothing but the
vacuum.

Input: scratch_lmfdb/newform_levels_ap.json, written by `newform_levels.sage` (`a_p / (2 sqrt p)` at the good primes
up to 20000 for every embedding; the zeros up to height 32 from PARI, of which LMFDB lists the first ten).

  1. primes -> zeros: the sum over prime powers n <= X of Lambda_f(n) n^{-1/2 - iu} (1 - log n / log X) against the
     Fejer kernel placed at the zeros (Weil's explicit formula; the Gamma factor's term is
     (1/2) log N - log 2 pi + Re digamma(1 + iu)), and where its peaks are;
  2. the local pairs: every `a_p / (2 sqrt p)` against the bound of Ramanujan, and the vacuum's `(p + 1) / (2 sqrt p)`;
  3. level to level: the classes, the L-functions, the signs, the lowest zero, the number of zeros below height 32
     against (T / pi) log(sqrt(N) T / (2 pi e));
  4. the angle that closes (Tom: "so if you're out you take a walk until you find phase closure"): the primes at
     which the angle `theta_p` of an L-function is a rational part of a turn, so that the pair returns to itself
     after finitely many windings: `a_p = 0` (a quarter turn, four windings), `a_p^2 = p, 2p, 3p` (a sixth, an
     eighth, a twelfth), and the two golden angles; and what one flip keeps and gives up (`4q/(q+1)^2` and
     `((q-1)/(q+1))^2`, the spin and the velocity squared of the hole; ym_gap `ZeroPair.lean`, part 5).

Nothing is fitted. Standard library; doubles. Run from ym_gap (about fifteen seconds):
    /usr/bin/python3 scratch_lmfdb/newform_levels_model.py > scratch_lmfdb/newform_levels_model_receipt.txt
It writes scratch_lmfdb/_out_newform_levels_model.json (read by scripts/lfunview.py)."""
import json
import math
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import dirichlet_model as DM                     # fejer, cdigamma, rms: the same kernels as in degree 1

with open(os.path.join(HERE, 'newform_levels_ap.json'), encoding='utf-8') as f:
    DATA = json.load(f)
TWO_PI = 2 * math.pi


def terms(lev, row, big_x):
    """[(weight, log n)] for the prime powers n = p^k <= X: weight = 2 cos(k theta_p) log p p^{-k/2} (1 - log n / T).
    At the bad prime (the level) the local factor has one root, sign / sqrt(N)."""
    big_t = math.log(big_x)
    out = []
    for p, x in zip(lev['primes'], row['x']):
        if p > big_x:
            break
        lp = math.log(p)
        a, b, n, k = 2.0, 2 * x, p, 1                 # 2 cos(0 theta), 2 cos(theta)
        while n <= big_x:
            out.append((b * lp * n ** -0.5 * (1 - k * lp / big_t), k * lp))
            a, b = b, 2 * x * b - a
            n *= p
            k += 1
    level = lev['level']
    lp, n, k = math.log(level), level, 1
    while n <= big_x:
        out.append(((row['sign'] / math.sqrt(level)) ** k * lp * n ** -0.5 * (1 - k * lp / big_t), k * lp))
        n *= level
        k += 1
    return out


def all_zeros(row):
    """Every zero as a signed height: the positive ones, their mirrors, and the zero at the centre (rank times)."""
    return row['zeros'] + [-g for g in row['zeros']] + [0.0] * row['rank']


def background(level, u):
    return 0.5 * math.log(level) - math.log(TWO_PI) + DM.cdigamma(complex(1, u)).real


def main():
    t0 = time.time()
    print('The model one degree up, level by level: /usr/bin/python3 scratch_lmfdb/newform_levels_model.py')
    print('Data: scratch_lmfdb/newform_levels_ap.json (%s).' % DATA['source'])
    print('Nothing is fitted. Floats are doubles.')
    out = {'source': 'scratch_lmfdb/newform_levels_model.py on scratch_lmfdb/newform_levels_ap.json', 'controls': [],
           'levels': []}

    def control(name, got, want, tol):
        ok = abs(got - want) <= tol
        out['controls'].append({'name': name, 'got': got, 'want': want, 'tol': tol, 'pass': ok})
        print('   %-86s %s' % (name, 'pass' if ok else 'FAIL  got %r want %r' % (got, want)))
        return ok

    print()
    print('== the data ==')
    control('the Sage run: the characteristic polynomials agree with LMFDB at 25 primes, four orbits',
            float(DATA['charpolys_agree']), float(DATA['charpolys_checked']), 0.0)
    control('the Sage run: the zeros from PARI agree with the ones LMFDB lists to 1e-8', DATA['zero_difference'], 0.0, 1e-8)
    control('classes = L-functions + 1 at every level (the constants and the eigen-observables off them)',
            float(sum(abs(lev['classes'] - len(lev['rows']) - 1) for lev in DATA['levels'])), 0.0, 0.0)

    big_x = 20000
    big_t = math.log(big_x)
    us = [0.25 + 0.05 * i for i in range(596)]                     # u from 0.25 to 30
    top = 26.0                                                     # compared up to here: the zeros are known to 32
    res = TWO_PI / big_t
    print()
    print('== 1. primes -> zeros: the prime sum on the critical line against the zeros ==')
    print('   prime powers n <= X = %d (T = log X = %.3f; resolution 2 pi / T = %.3f); u from %.2f to %.0f, step 0.05;' % (
        big_x, big_t, res, us[0], us[-1]))
    print('   compared for u <= %.0f (the zeros are known to height %d). Peak height T/2 = %.3f.' % (top, DATA['height'], big_t / 2))
    print('   L-function            a_2         sign  rms(-Re S)  rms difference  zeros below 25: LMFDB lists / above   with a peak   largest |peak - zero|')
    keep = [i for i, u in enumerate(us) if u <= top]
    for lev in DATA['levels']:
        level = lev['level']
        rows = []
        for row in lev['rows']:
            tm = terms(lev, row, big_x)
            got = [-sum(c * math.cos(u * ln) for c, ln in tm) for u in us]
            zs = all_zeros(row)
            want = [sum(DM.fejer(u - g, big_t) for g in zs) - background(level, u) for u in us]
            lift = [g + background(level, u) for g, u in zip(got, us)]
            peaks = []
            for i in range(1, len(us) - 1):
                if lift[i] > lift[i - 1] and lift[i] >= lift[i + 1] and lift[i] > big_t / 4:
                    a, b, c = lift[i - 1], lift[i], lift[i + 1]
                    peaks.append(us[i] + 0.05 * 0.5 * (a - c) / (a - 2 * b + c))
            below = [g for g in row['zeros'] if g < 25]
            miss = [min(abs(p - g) for p in peaks) for g in below]
            found = sum(1 for m in miss if m < res / 2)
            # a zero with no peak of its own: how far is its nearest neighbour among the zeros?
            allz = sorted(zs)
            lonely = [min(abs(g - h) for h in allz if h != g) for g, m in zip(below, miss) if m >= res / 2]
            r = {'label': row['label'], 'orbit': row['orbit'], 'a2': row['a2'], 'sign': row['sign'], 'rank': row['rank'],
                 'lmfdb': row['lmfdb'], 'zeros_32': len(row['zeros']), 'lowest': row['zeros'][0],
                 'rms_signal': DM.rms([got[i] for i in keep]), 'rms_diff': DM.rms([got[i] - want[i] for i in keep]),
                 'below': len(below), 'found': found, 'max_miss': max(miss), 'moments': row['moments'],
                 'unresolved_gap': max(lonely) if lonely else 0.0, 'nearest': row['nearest'][0]}
            rows.append(r)
            print('   %-20s  %+.6f   %+d    %.4f      %.4f          %2d / %2d                               %2d            %.4f' % (
                row['label'], row['a2'], row['sign'], r['rms_signal'], r['rms_diff'], min(row['lmfdb'], len(below)),
                max(0, len(below) - row['lmfdb']), found, r['max_miss']))
        out['levels'].append({'level': level, 'classes': lev['classes'], 'rows': rows})
    allrows = [r for lev in out['levels'] for r in lev['rows']]
    n_below, n_found = sum(r['below'] for r in allrows), sum(r['found'] for r in allrows)
    gap = max(r['unresolved_gap'] for r in allrows)
    print('   zeros below 25 with a peak within half the resolution: %d of %d. The other %d each have another zero within %.3f,' % (
        n_found, n_below, n_below - n_found, gap))
    print('   closer than the resolution %.3f: two zeros under one peak.' % res)
    out['resolved'] = {'below': n_below, 'found': n_found, 'largest_gap': gap, 'resolution': res}
    control('primes -> zeros: a zero with no peak of its own has a neighbour closer than the resolution', gap, 0.0, res)
    control('primes -> zeros: rms difference at most 5 percent of the rms signal, every L-function',
            max(r['rms_diff'] / r['rms_signal'] for r in allrows), 0.0, 0.05)

    print()
    print('== 2. the local pairs against the bound of Ramanujan ==')
    n_all = sum(len(r['x']) for lev in DATA['levels'] for r in lev['rows'])
    n_in = sum(1 for lev in DATA['levels'] for r in lev['rows'] for x in r['x'] if abs(x) <= 1)
    print('   a_p / (2 sqrt p) at the good primes up to %d, %d L-functions: %d values; inside the bound: %d' % (
        DATA['pmax'], len(allrows), n_all, n_in))
    print('   the nearest approach: %.6f of the bound, at p = %d (%s)' % tuple(DATA['nearest']))
    print('   the vacuum, (p + 1) / (2 sqrt p): %.4f at p = 2, %.4f at p = 97, %.4f at p = 19997' % (
        3 / (2 * math.sqrt(2)), 98 / (2 * math.sqrt(97)), 19998 / (2 * math.sqrt(19997))))
    control('every local pair is inside the bound', float(n_all - n_in), 0.0, 0.0)
    out['pairs'] = {'values': n_all, 'inside': n_in, 'nearest': DATA['nearest'], 'pmax': DATA['pmax']}

    print()
    print('== 3. level to level ==')
    h = DATA['height']
    print('   level  classes  L-functions  signs        lowest zero   zeros below %d, each (centre included)   (T/pi) log(sqrt(N) T / (2 pi e))   local pairs inside   nearest approach' % h)
    worst_count = 0.0
    for lev, src in zip(out['levels'], DATA['levels']):
        level, rows = lev['level'], lev['rows']
        formula = h / math.pi * math.log(math.sqrt(level) * h / (TWO_PI * math.e))
        lev['formula'] = formula
        if not rows:
            lev.update(lowest=None, counts=[], pairs=0, nearest=None, signs=[])
            print('   %-5d  %-7d  %-11d  %-11s  %-12s  %-38s  %-33.1f  %-19s  %s' % (
                level, lev['classes'], 0, '-', '-', 'no L-function: the vacuum only', formula, '-', '-'))
            continue
        counts = [r['zeros_32'] + r['rank'] for r in rows]
        worst_count = max(worst_count, max(abs(c - formula) for c in counts))
        pairs = sum(len(r['x']) for r in src['rows'])
        lev.update(lowest=min(r['lowest'] for r in rows), counts=counts, pairs=pairs,
                   nearest=max(r['nearest'] for r in rows), signs=sorted(set(r['sign'] for r in rows)))
        print('   %-5d  %-7d  %-11d  %-11s  %-12.6f  %-38s  %-33.1f  %-19d  %.6f' % (
            level, lev['classes'], len(rows), ' '.join('%+d' % s for s in lev['signs']), lev['lowest'],
            '%d to %d' % (min(counts), max(counts)), formula, pairs, lev['nearest']))
    control('the number of zeros below height %d is within 2.5 of the formula, every L-function' % h, worst_count, 0.0, 2.5)
    lows = [lev['lowest'] for lev in out['levels'] if lev['lowest'] is not None]
    control('the lowest zero comes down as the level goes up (11, 23, 167)', float(lows == sorted(lows, reverse=True)), 1.0, 0.0)

    print()
    print('== 4. the angle that closes ==')
    print('   a pair returns to itself after k windings when k theta_p is a whole number of turns. To the six places of the file:')
    phi = (1 + math.sqrt(5)) / 2
    named = [('quarter turn, a_p = 0 (closes in 4)', 0.0), ('sixth, a_p^2 = p (closes in 6 or 3)', 0.5),
             ('eighth, a_p^2 = 2p (closes in 8)', math.sqrt(0.5)), ('twelfth, a_p^2 = 3p (closes in 12)', math.sqrt(0.75)),
             ('tenth, cos = phi/2 (closes in 10 or 5)', phi / 2), ('fifth, cos = 1/(2 phi) (closes in 5 or 10)', 1 / (2 * phi))]
    closure, total_pairs, closed_pairs = [], 0, 0
    for lev in DATA['levels']:
        for row in lev['rows']:
            total_pairs += len(row['x'])
            hits = {}
            for prime, x in zip(lev['primes'], row['x']):
                for nm, v in named:
                    if abs(abs(x) - v) < 2e-6:
                        hits.setdefault(nm, []).append(prime)
            closed_pairs += sum(len(v) for v in hits.values())
            if hits:
                closure.append({'level': lev['level'], 'label': row['label'], 'hits': hits})
                for nm, v in hits.items():
                    print('   %-20s %-40s %3d primes: %s%s' % (row['label'], nm, len(v), ', '.join(str(q) for q in v[:14]),
                                                           ', ...' if len(v) > 14 else ''))
    by_level = {}
    for c in closure:
        by_level[c['level']] = by_level.get(c['level'], 0) + sum(len(v) for v in c['hits'].values())
    n_b = sum(1 for c in closure if c['level'] == 167 and c['label'] not in ('2-167-1.1-c1-0-10', '2-167-1.1-c1-0-13'))
    print('   %d of the %d pairs close; by level: %s. Of the twelve of orbit b at 167: %d L-functions with a closing prime.' % (
        closed_pairs, total_pairs, ', '.join('%d at %d' % (v, k) for k, v in sorted(by_level.items())), n_b))
    print('   (a rational integer, or both conjugates of an element of Q(sqrt 5), that is zero to six places is zero.)')
    print('   what one flip keeps and gives up, off the constants (spin^2 and velocity^2 of the hole with horizons q/2, 1/2):')
    flips = []
    for q in (2, 3, 5, 7, 97):
        kept, lost = 4 * q / (q + 1) ** 2, ((q - 1) / (q + 1)) ** 2
        kappa_out = (q - 1) / (q * (q + 1))
        flips.append({'q': q, 'kept': kept, 'lost': lost, 'velocity': (q - 1) / (q + 1), 'kappa_out': kappa_out,
                      'temperature': kappa_out / TWO_PI})
        print('      q = %-3d kept at most %.6f, gives up at least %.6f; velocity %.6f = 2 kappa r, kappa = %.6f, kappa / 2 pi = %.6f' % (
            q, kept, lost, (q - 1) / (q + 1), kappa_out, kappa_out / TWO_PI))
    control('kept + given up = 1 at every norm (spin^2 + velocity^2)', max(abs(f['kept'] + f['lost'] - 1) for f in flips), 0.0, 1e-12)
    out['closure'] = {'pairs': total_pairs, 'closed': closed_pairs, 'by_level': {str(k): v for k, v in by_level.items()},
                      'orbit_b': n_b, 'rows': closure}
    out['flips'] = flips
    out['grid'] = {'X': big_x, 'u0': us[0], 'u1': us[-1], 'step': 0.05, 'top': top}
    out['height'] = h
    out['controls_pass'] = all(c['pass'] for c in out['controls'])
    with open(os.path.join(HERE, '_out_newform_levels_model.json'), 'w', encoding='utf-8') as f:
        json.dump(out, f, indent=1)
    print()
    print('controls: %d of %d pass' % (sum(c['pass'] for c in out['controls']), len(out['controls'])))
    print('wrote scratch_lmfdb/_out_newform_levels_model.json; %.0f s' % (time.time() - t0))


if __name__ == '__main__':
    main()
