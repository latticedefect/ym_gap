#!/usr/bin/env python3
"""scratch_lmfdb/golden_square_model.py — the square of the pair against the primes. The reference run.

Tom, 2026-11-17: "Yes, build it" (the square of the golden pair as its own L-function, and test it).

`golden_square.sage` builds the squares and tests their functional equations. This script puts the same objects to
the primes, as `newform_levels_model.py` does one degree down: the angles `theta_p` of each L-function
(`newform_levels_ap.json`) give the prime sum of its square with nothing fitted,

    symmetric square:            Lambda(p^k) = (2 cos(2k theta) + 1) log p
    product of the two places:   Lambda(p^k) = 4 cos(k theta) cos(k theta') log p

(at the level N: `N^{-k} log N`, and `eps^k (1 + N^{-k}) log N`), and Weil's formula says the sum
`sum Lambda(n) n^{-1/2 - iu} (1 - log n / log X)` is the Fejer kernel at the zeros of the square (from
`golden_square.json`) less the Gamma factor's term:

    symmetric square:  log N - (1/2) log pi + (1/2) Re psi(3/4 + iu/2) - log 2pi + Re psi(3/2 + iu)
    product:           log N - 2 log 2pi + Re psi(1/2 + iu) + Re psi(3/2 + iu)

These are the Gamma factors `Gamma_R(s+1) Gamma_C(s+1)` and `Gamma_C(s) Gamma_C(s+1)` (the line at Re s = 1/2), of
Hodge type (2,0), (1,1), (0,2) and (2,0), (1,1), (1,1), (0,2), with conductor N^2.

Standard library; doubles. Run from ym_gap (about ten seconds):
    /usr/bin/python3 scratch_lmfdb/golden_square_model.py > scratch_lmfdb/golden_square_model_receipt.txt
It writes scratch_lmfdb/_out_golden_square_model.json (read by scripts/lfunview.py)."""
import json
import math
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import dirichlet_model as DM                     # fejer, cdigamma, rms

with open(os.path.join(HERE, 'golden_square.json'), encoding='utf-8') as f:
    SQ = json.load(f)
with open(os.path.join(HERE, 'newform_levels_ap.json'), encoding='utf-8') as f:
    AP = json.load(f)
LEVELS = {lev['level']: lev for lev in AP['levels']}
ROWS = {r['label']: r for lev in AP['levels'] for r in lev['rows']}
TWO_PI = 2 * math.pi


def terms(obj, big_x):
    """[(weight, log n)] for the prime powers n = p^k <= X of the square."""
    level, big_t = obj['level'], math.log(big_x)
    primes = LEVELS[level]['primes']
    xs = [ROWS[lab]['x'] for lab in obj['forms']]
    out = []
    for i, p in enumerate(primes):
        if p > big_x:
            break
        lp, n, k = math.log(p), p, 1
        th = [math.acos(max(-1.0, min(1.0, x[i]))) for x in xs]
        while n <= big_x:
            if obj['kind'] == 'product':
                c = 4 * math.cos(k * th[0]) * math.cos(k * th[1])
            else:
                c = 2 * math.cos(2 * k * th[0]) + 1
            out.append((c * lp * n ** -0.5 * (1 - k * lp / big_t), k * lp))
            n *= p
            k += 1
    lp, n, k = math.log(level), level, 1
    while n <= big_x:
        c = obj['eps_bad'] ** k * (1 + level ** -k) if obj['kind'] == 'product' else level ** -k
        out.append((c * lp * n ** -0.5 * (1 - k * lp / big_t), k * lp))
        n *= level
        k += 1
    return out


def background(obj, u):
    psi = lambda re, im: DM.cdigamma(complex(re, im)).real
    if obj['kind'] == 'product':
        return math.log(obj['level']) - 2 * math.log(TWO_PI) + psi(0.5, u) + psi(1.5, u)
    return math.log(obj['level']) - 0.5 * math.log(math.pi) + 0.5 * psi(0.75, u / 2) - math.log(TWO_PI) + psi(1.5, u)


def main():
    t0 = time.time()
    print('The square of the pair against the primes: /usr/bin/python3 scratch_lmfdb/golden_square_model.py')
    print('Data: scratch_lmfdb/golden_square.json (%s);' % SQ['source'])
    print('      scratch_lmfdb/newform_levels_ap.json (the angles). Nothing is fitted. Floats are doubles.')
    out = {'source': 'scratch_lmfdb/golden_square_model.py', 'controls': [], 'objects': []}

    def control(name, got, want, tol):
        ok = abs(got - want) <= tol
        out['controls'].append({'name': name, 'got': got, 'want': want, 'tol': tol, 'pass': ok})
        print('   %-88s %s' % (name, 'pass' if ok else 'FAIL  got %r want %r' % (got, want)))
        return ok

    print()
    print('== the build (golden_square.sage) ==')
    control('every square passes its functional equation to 40 bits or better',
            float(max(o['check_bits'] for o in SQ['objects'])), -40.0, 100.0 if max(o['check_bits'] for o in SQ['objects']) <= -40 else 0.0)
    control('every wrong datum (sign, conductor, Gamma factor) fails: 8 bits or worse',
            float(min(v for o in SQ['objects'] for v in o['wrong'].values())), 0.0, 8.0)
    control("level 11: the zeros equal those of PARI's own symmetric square", SQ['sympow_difference'], 0.0, 1e-12)
    control('no square vanishes at the centre', min(abs(o['centre']) for o in SQ['objects']), 1.0, 0.95)

    big_x = 20000
    big_t = math.log(big_x)
    us = [0.05 * i for i in range(321)]                            # u from 0 to 16
    top = 14.0                                                     # compared up to here: the zeros are known to 20
    keep = [i for i, u in enumerate(us) if 0.25 <= u <= top]
    print()
    print('== the prime sum of the square on the critical line against its zeros ==')
    print('   prime powers n <= X = %d (T = log X = %.3f; resolution %.3f); compared for u from 0.25 to %.0f (the zeros are known to %d).' % (
        big_x, big_t, TWO_PI / big_t, top, SQ['height']))
    print('   object                               degree  rms(-Re S)  rms difference  value at the centre  lowest zero  zeros below 20 (formula)')
    for obj in SQ['objects']:
        tm = terms(obj, big_x)
        got = [-sum(c * math.cos(u * ln) for c, ln in tm) for u in us]
        zs = obj['zeros'] + [-g for g in obj['zeros']]
        want = [sum(DM.fejer(u - g, big_t) for g in zs) - background(obj, u) for u in us]
        r = {'name': obj['name'], 'kind': obj['kind'], 'level': obj['level'], 'degree': obj['degree'],
             'rms_signal': DM.rms([got[i] for i in keep]), 'rms_diff': DM.rms([got[i] - want[i] for i in keep]),
             'centre': obj['centre'], 'lowest': obj['zeros'][0], 'zeros': len(obj['zeros']), 'formula': obj['formula'],
             'check_bits': obj['check_bits'], 'wrong': obj['wrong'], 'forms': obj['forms']}
        out['objects'].append(r)
        print('   %-36s %d       %.4f      %.4f          %.6f             %.6f     %d (%.1f)' % (
            obj['name'], obj['degree'], r['rms_signal'], r['rms_diff'], obj['centre'], r['lowest'], r['zeros'], obj['formula']))
    control('the prime sum of each square agrees with the kernel at its zeros: rms difference at most 6 percent of the signal',
            max(r['rms_diff'] / r['rms_signal'] for r in out['objects']), 0.0, 0.06)
    control('the number of zeros below 20 is within 2 of the formula, every square',
            max(abs(r['zeros'] - r['formula']) for r in out['objects']), 0.0, 2.0)

    # the pair against its square, at the centre
    print()
    print('== the pair and its square at the centre ==')
    for level in (23, 167):
        pair = [ROWS[lab] for lab in next(o for o in SQ['objects'] if o['level'] == level and o['kind'] == 'product')['forms']]
        prod = next(o for o in SQ['objects'] if o['level'] == level and o['kind'] == 'product')
        print('   level %d: the two of the pair have sign %s and %s at the centre; lowest zeros above it %.4f, %.4f.' % (
            level, ', '.join('%+d' % r['sign'] for r in pair), 'a zero' if pair[0]['rank'] else 'no zero',
            pair[0]['zeros'][0], pair[1]['zeros'][0]))
        print('             the product of the two places has sign +1, the value %.6f at the centre, lowest zero %.4f.' % (
            prod['centre'], prod['zeros'][0]))
    out['grid'] = {'X': big_x, 'u0': 0.25, 'top': top, 'step': 0.05}
    out['controls_pass'] = all(c['pass'] for c in out['controls'])
    with open(os.path.join(HERE, '_out_golden_square_model.json'), 'w', encoding='utf-8') as f:
        json.dump(out, f, indent=1)
    print()
    print('controls: %d of %d pass' % (sum(c['pass'] for c in out['controls']), len(out['controls'])))
    print('wrote scratch_lmfdb/_out_golden_square_model.json; %.0f s' % (time.time() - t0))


if __name__ == '__main__':
    main()
