#!/usr/bin/env python3
"""scratch_lmfdb/dirichlet_model.py — the arithmetic model on LMFDB's Dirichlet L-functions: the reference run.

Tom, 2026-11-17: "okay chase this lfmbd is a game changer for what is going on it has dicherlt and L can we model ?"

What is modelled. The exact small-torus laboratory of this folder (`scratch_small_torus/`, `dag/viewer/lab.html`)
has a transfer step, sectors labelled by characters, a vacuum only in the trivial sector, and a spectrum in every
sector. The primes have the same four things, with the Dirichlet characters mod q as the sectors:

    sum over n <= x of Lambda(n) chi(n)  =  [x, if chi is trivial]  -  sum over the zeros rho of x^rho / rho  -  ...

(the explicit formula; Davenport, Multiplicative Number Theory, ch. 17 and 19). With t = log x as the time, the pole
of zeta at s = 1 is the one state that grows like e^t (the vacuum, in the trivial sector only), and every zero
rho = 1/2 + i gamma is a state that grows like e^{t/2} and turns at the rate gamma. LMFDB lists the gammas.

This script checks that reading on LMFDB's zeros (scratch_lmfdb/dirichlet_zeros.json: zeta and the twelve primitive
characters of conductor 3, 4, 5, 7, 8; zeros below height 62), with nothing fitted:

  1. the constants of the explicit formula, from the character values alone (digamma and the first generalised
     Stieltjes constant), with controls against closed forms;
  2. zeros -> primes: the explicit formula, smoothed by a Gaussian of width delta in t (which weights the zero at
     height gamma by exp(-gamma^2 delta^2 / 2), so the list cut at 62 is enough), against the same smoothing of the
     sum over prime powers from a sieve;
  3. primes -> zeros: the sum over prime powers n <= X of Lambda(n) chi(n) n^{-1/2 - iu} (1 - log n / log X) against
     the Fejer kernel placed at LMFDB's zeros (Weil's explicit formula), and where its peaks are;
  4. the same zeros moved off the line in mirror pairs (1/2 +- eps) + i gamma (a model, not data), against the
     primes: the mismatch as a function of eps.

Standard library only; floats are doubles. Run from ym_gap (about five seconds, one core):
    /usr/bin/python3 scratch_lmfdb/dirichlet_model.py > scratch_lmfdb/dirichlet_model_receipt.txt
It writes scratch_lmfdb/_out_dirichlet_model.json (read by scripts/lfunview.py)."""
import cmath
import json
import math
import os
import time

HERE = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(HERE, 'dirichlet_zeros.json'), encoding='utf-8') as f:
    DATA = json.load(f)
ROWS = {r['chi']: r for r in DATA['rows']}
ORDER = [r['chi'] for r in DATA['rows']]
EULER = 0.57721566490153286
TWO_PI = 2 * math.pi
HEIGHT = 62.0                    # the file holds the zeros below this height


# ------------------------------------------------------------------------------------------------ characters
def character(key):
    """(q, chi) for a row of the file: chi(n) as a complex number, 0 where n shares a factor with q."""
    r = ROWS[key]
    q = r['conductor']
    v = {int(n): complex(*w) for n, w in r['values'].items()}
    if q == 1:
        return 1, (lambda n: 1 + 0j)
    return q, (lambda n: v.get(n % q, 0j))


def is_odd(key):
    q, chi = character(key)
    return q > 1 and chi(q - 1).real < 0


# ------------------------------------------------------------------------------------------------ special functions
def digamma(x):
    s = 0.0
    while x < 12:
        s -= 1 / x
        x += 1
    x2 = 1 / (x * x)
    return s + math.log(x) - 0.5 / x - x2 * (1 / 12 - x2 * (1 / 120 - x2 * (1 / 252 - x2 * (1 / 240 - x2 / 132))))


def cdigamma(z):
    s = 0j
    while z.real < 12:
        s -= 1 / z
        z += 1
    z2 = 1 / (z * z)
    return s + cmath.log(z) - 0.5 / z - z2 * (1 / 12 - z2 * (1 / 120 - z2 * (1 / 252 - z2 * (1 / 240 - z2 / 132))))


def stieltjes1(a, n=4000):
    """The first generalised Stieltjes constant: zeta(s, a) = 1/(s-1) - digamma(a) - gamma_1(a) (s-1) + ...
    gamma_1(a) = lim [ sum_{k<=N} log(k+a)/(k+a) - log(N+a)^2 / 2 ], with the Euler-Maclaurin tail."""
    s = math.fsum(math.log(k + a) / (k + a) for k in range(n + 1))
    y = n + a
    lg = math.log(y)
    return s - 0.5 * lg * lg - 0.5 * lg / y - (1 - lg) / (12 * y * y) + (11 - 6 * lg) / (720 * y ** 4)


def at_one(key):
    """L(1, chi) and L'(1, chi) from L(s, chi) = q^{-s} sum_a chi(a) zeta(s, a/q)."""
    q, chi = character(key)
    val = -sum(chi(a) * digamma(a / q) for a in range(1, q)) / q
    der = -math.log(q) * val - sum(chi(a) * stieltjes1(a / q) for a in range(1, q)) / q
    return val, der


def constant(key):
    """The constant b(chi) of the explicit formula. zeta: log 2 pi. A primitive chi mod q > 1, either parity:
    b = -log(q / 2 pi) + gamma - (L'/L)(1, conj chi), from the functional equation. For odd chi it is (L'/L)(0, chi)."""
    if ROWS[key]['conductor'] == 1:
        return complex(math.log(TWO_PI))
    q = ROWS[key]['conductor']
    val, der = at_one(ROWS[key]['conj'])
    return -math.log(q / TWO_PI) + EULER - der / val


def constant_odd_closed(key):
    """(L'/L)(0, chi) for odd chi from Lerch's formula: zeta(0, a) = 1/2 - a, zeta'(0, a) = log Gamma(a) - log(2 pi)/2."""
    q, chi = character(key)
    l0 = -sum(chi(a) * a for a in range(1, q)) / q
    return -math.log(q) + sum(chi(a) * math.lgamma(a / q) for a in range(1, q)) / l0


# ------------------------------------------------------------------------------------------------ the prime side
def prime_powers(limit):
    """[(n, log p)] for the prime powers n = p^k <= limit, in increasing order."""
    sieve = bytearray([1]) * (limit + 1)
    sieve[0:2] = b'\x00\x00'
    for i in range(2, int(limit ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = bytearray(len(sieve[i * i::i]))
    out = []
    for p in range(2, limit + 1):
        if sieve[p]:
            n, lp = p, math.log(p)
            while n <= limit:
                out.append((n, lp))
                n *= p
    out.sort()
    return out


def norm_cdf(z):
    return 0.5 * (1 + math.erf(z / math.sqrt(2)))


def psi_primes(chi, pp, t, delta):
    """sum over prime powers of Lambda(n) chi(n) Phi((t - log n) / delta): psi(e^t, chi) smoothed in t."""
    tot = 0j
    for n, lp in pp:
        z = (t - math.log(n)) / delta
        if z < -8:
            break
        tot += lp * chi(n) * (1.0 if z > 8 else norm_cdf(z))
    return tot


# ------------------------------------------------------------------------------------------------ the zero side
def zeros_of(key, cut=HEIGHT):
    """Every zero of L(s, chi) in the file as a signed height: the positive ones of chi, and minus the positive
    ones of the conjugate character (the zeros of L(s, chi) below the real axis)."""
    return ([g for g in ROWS[key]['zeros'] if g < cut] + [-g for g in ROWS[ROWS[key]['conj']]['zeros'] if g < cut])


def trivial_terms(t, delta, odd):
    """The trivial zeros, each term e^{-kt} smoothed to e^{-kt + k^2 delta^2 / 2}; an asymptotic series in delta,
    summed to its smallest term. odd: sum x^{1-2m}/(2m-1). even and zeta: sum x^{-2m}/(2m)."""
    tot, last = 0.0, float('inf')
    for m in range(1, 60):
        k = 2 * m - 1 if odd else 2 * m
        term = math.exp(-k * t + k * k * delta * delta / 2) / k
        if term > last:
            break
        tot += term
        last = term
    return tot


def psi_zeros(key, b, t, delta, cut=HEIGHT, eps=0.0):
    """The explicit formula for psi(e^t, chi) smoothed in t by a Gaussian of width delta. eps moves every zero to the
    mirror pair (1/2 +- eps) + i gamma, each with weight 1/2 (a model; eps = 0 is LMFDB's list)."""
    q = ROWS[key]['conductor']
    tot = 0j
    d2 = delta * delta / 2
    for g in zeros_of(key, cut):
        for be, w in (((0.5, 1.0),) if eps == 0 else ((0.5 + eps, 0.5), (0.5 - eps, 0.5))):
            rho = complex(be, g)
            tot -= w * cmath.exp(rho * t + rho * rho * d2) / rho
    if q == 1:
        return math.exp(t + d2) + tot - b + trivial_terms(t, delta, False)
    if is_odd(key):
        return tot - b + trivial_terms(t, delta, True)
    return tot - t - b + trivial_terms(t, delta, False)


# ------------------------------------------------------------------------------------------------ primes -> zeros
def spectrum_primes(chi, pp, big_t, us):
    """S(u) = sum over n <= e^T of Lambda(n) chi(n) n^{-1/2 - iu} (1 - log n / T)."""
    terms = [(lp * chi(n) / math.sqrt(n) * (1 - math.log(n) / big_t), math.log(n)) for n, lp in pp
             if math.log(n) < big_t and chi(n) != 0]
    return [sum(c * cmath.exp(-1j * u * ln) for c, ln in terms) for u in us]


def fejer(w, big_t):
    """Re of int_0^T (1 - t/T) e^{i w t} dt = (1 - cos wT) / (w^2 T); T/2 at w = 0; its integral over w is pi."""
    if abs(w) < 1e-6:
        return big_t / 2
    return (1 - math.cos(w * big_t)) / (w * w * big_t)


def ramp(z, big_t):
    """int_0^T (1 - t/T) e^{z t} dt = (e^{zT} - 1 - zT) / (z^2 T)."""
    return (cmath.exp(z * big_t) - 1 - z * big_t) / (z * z * big_t)


def background(key, u):
    """The Gamma factor's term of Weil's formula, unsmoothed: (1/2) log(q/pi) + (1/2) Re digamma(1/4 + a/2 + iu/2)."""
    q = ROWS[key]['conductor']
    a = 1 if is_odd(key) else 0
    return 0.5 * math.log(q / math.pi) + 0.5 * cdigamma(complex(0.25 + a / 2, u / 2)).real


def spectrum_zeros(key, big_t, u):
    """What Weil's formula gives for -Re S(u): the Fejer kernel at every zero, minus the Gamma factor's term, minus
    (for zeta) the pole at s = 1 and its mirror at s = 0."""
    out = sum(fejer(u - g, big_t) for g in zeros_of(key)) - background(key, u)
    if ROWS[key]['conductor'] == 1:
        out -= (ramp(complex(0.5, -u), big_t) + ramp(complex(-0.5, -u), big_t)).real
    return out


def rms(xs):
    return math.sqrt(sum(abs(x) ** 2 for x in xs) / len(xs))


# ------------------------------------------------------------------------------------------------ the run
def main():
    t0 = time.time()
    print('The arithmetic model on LMFDB\'s Dirichlet L-functions: /usr/bin/python3 scratch_lmfdb/dirichlet_model.py')
    print('Data: scratch_lmfdb/dirichlet_zeros.json (%s).' % DATA['source'])
    print('Nothing is fitted. Floats are doubles.')
    out = {'source': 'scratch_lmfdb/dirichlet_model.py on scratch_lmfdb/dirichlet_zeros.json', 'height': HEIGHT,
           'controls': [], 'rows': []}

    def control(name, got, want, tol):
        ok = abs(got - want) <= tol
        out['controls'].append({'name': name, 'got': got if isinstance(got, float) else [got.real, got.imag],
                                'want': want if isinstance(want, float) else [want.real, want.imag],
                                'tol': tol, 'pass': ok})
        print('   %-66s %s' % (name, 'pass' if ok else 'FAIL  got %r want %r' % (got, want)))
        return ok

    # 1. constants
    print()
    print('== 1. the constants of the explicit formula, from the character values ==')
    phi = (1 + math.sqrt(5)) / 2
    control('gamma_1(1) = the Stieltjes constant -0.0728158454836767', stieltjes1(1.0), -0.0728158454836767, 1e-12)
    control('L(1, 3.2) = pi / (3 sqrt 3)', at_one('3.2')[0].real, math.pi / (3 * math.sqrt(3)), 1e-12)
    control('L(1, 4.3) = pi / 4', at_one('4.3')[0].real, math.pi / 4, 1e-12)
    control('L(1, 5.4) = 2 log(phi) / sqrt 5  (Lean: golden_residue_eq_LFunction)', at_one('5.4')[0].real,
            2 * math.log(phi) / math.sqrt(5), 1e-12)
    control('L(1, 7.6) = pi / sqrt 7', at_one('7.6')[0].real, math.pi / math.sqrt(7), 1e-12)
    control('L(1, 8.3) = pi / (2 sqrt 2)', at_one('8.3')[0].real, math.pi / (2 * math.sqrt(2)), 1e-12)
    control('L(1, 8.5) = log(1 + sqrt 2) / sqrt 2', at_one('8.5')[0].real, math.log(1 + math.sqrt(2)) / math.sqrt(2), 1e-12)
    v4, d4 = at_one('4.3')
    control("(L'/L)(1, 4.3) = gamma + 2 log 2 + 3 log pi - 4 log Gamma(1/4)", (d4 / v4).real,
            EULER + 2 * math.log(2) + 3 * math.log(math.pi) - 4 * math.lgamma(0.25), 1e-10)
    for k in ORDER:
        if is_odd(k):
            control("b(%s) from the functional equation = (L'/L)(0) from Lerch's formula" % k, constant(k),
                    constant_odd_closed(k), 1e-9)
    consts = {k: constant(k) for k in ORDER}
    print()
    print('   chi    parity  L(1, chi)                    b(chi)')
    for k in ORDER:
        if k == '1.1':
            print('   %-6s even    (pole)                       %.10f  (= log 2 pi)' % (k, consts[k].real))
            continue
        v = at_one(k)[0]
        print('   %-6s %-6s  %+.10f %+.10fi   %+.10f %+.10fi' % (k, 'odd' if is_odd(k) else 'even', v.real, v.imag,
                                                                consts[k].real, consts[k].imag))

    # 2. zeros -> primes
    print()
    print('== 2. zeros -> primes: the smoothed explicit formula against the sieve ==')
    delta = 0.06
    ts = [1.1 + 0.02 * i for i in range(346)]                     # x from 3.0 to 2981
    pp = prime_powers(int(math.exp(ts[-1] + 8 * delta)) + 1)
    print('   t = log x from %.2f to %.2f (x from %.1f to %.0f), step 0.02; Gaussian width delta = %.2f in t;' % (
        ts[0], ts[-1], math.exp(ts[0]), math.exp(ts[-1]), delta))
    print('   weight of the last zero kept (height %.0f): %.1e. Differences are divided by sqrt x.' % (
        HEIGHT, math.exp(-HEIGHT ** 2 * delta ** 2 / 2)))
    print('   chi    zeros used   rms |psi/sqrt x| (sieve)   rms difference/sqrt x   largest difference/sqrt x')
    res2 = {}
    for k in ORDER:
        q, chi = character(k)
        b = consts[k]
        sig, dif = [], []
        for t in ts:
            a = psi_primes(chi, pp, t, delta)
            z = psi_zeros(k, b, t, delta)
            main_term = math.exp(t + delta * delta / 2) if q == 1 else 0.0
            sig.append((a - main_term) / math.exp(t / 2))
            dif.append((a - z) / math.exp(t / 2))
        res2[k] = (rms(sig), rms(dif), max(abs(d) for d in dif))
        print('   %-6s %4d         %.4f                     %.2e                %.2e' % (
            k, len(zeros_of(k)), res2[k][0], res2[k][1], res2[k][2]))
    worst = max(v[1] / v[0] for v in res2.values())
    control('zeros -> primes: rms difference at most 2 percent of the rms signal, every character', worst, 0.0, 0.02)

    # 3. primes -> zeros
    print()
    print('== 3. primes -> zeros: the prime sum on the critical line against LMFDB\'s zeros ==')
    big_x = 20000
    big_t = math.log(big_x)
    pp3 = prime_powers(big_x)
    us = [0.5 + 0.05 * i for i in range(891)]                     # u from 0.5 to 45
    print('   prime powers n <= X = %d (T = log X = %.3f; resolution 2 pi / T = %.3f); u from %.1f to %.1f, step 0.05.' % (
        big_x, big_t, TWO_PI / big_t, us[0], us[-1]))
    print('   -Re S(u) against: Fejer kernel at each zero - Gamma term (- pole and mirror for zeta). Peak height T/2 = %.3f.' % (big_t / 2))
    print('   chi    rms(-Re S)   rms difference   zeros below 44   peaks found   largest |peak - zero|   mean |peak - zero|')
    res3 = {}
    for k in ORDER:
        q, chi = character(k)
        s = spectrum_primes(chi, pp3, big_t, us)
        got = [-v.real for v in s]
        want = [spectrum_zeros(k, big_t, u) for u in us]
        # peaks of the prime sum with the Gamma term (and for zeta the pole) put back: what is left is the kernels
        lift = [g - (w - sum(fejer(u - z, big_t) for z in zeros_of(k))) for g, w, u in zip(got, want, us)]
        peaks = []
        for i in range(1, len(us) - 1):
            if lift[i] > lift[i - 1] and lift[i] >= lift[i + 1] and lift[i] > big_t / 4:
                a, bq, c = lift[i - 1], lift[i], lift[i + 1]
                peaks.append(us[i] + 0.05 * 0.5 * (a - c) / (a - 2 * bq + c))
        zs = [g for g in ROWS[k]['zeros'] if g < 44]             # one unit inside the grid, so a peak has both sides
        near = [min(abs(p - z) for p in peaks) for z in zs] if peaks else [float('inf')]
        res3[k] = {'rms_signal': rms(got), 'rms_diff': rms([g - w for g, w in zip(got, want)]), 'zeros': len(zs),
                   'peaks': len(peaks), 'max_miss': max(near), 'mean_miss': sum(near) / len(near),
                   'first_peaks': peaks[:6]}
        print('   %-6s %.4f       %.4f           %3d              %3d           %.4f                  %.4f' % (
            k, res3[k]['rms_signal'], res3[k]['rms_diff'], len(zs), len(peaks), res3[k]['max_miss'], res3[k]['mean_miss']))
    control('primes -> zeros: every zero below 44 has a peak within half the resolution',
            max(v['max_miss'] for v in res3.values()), 0.0, 0.5 * TWO_PI / big_t)
    control('primes -> zeros: rms difference at most 10 percent of the rms signal, every character',
            max(v['rms_diff'] / v['rms_signal'] for v in res3.values()), 0.0, 0.10)

    # 4. the zeros moved off the line
    print()
    print('== 4. the zeros moved to the mirror pairs (1/2 +- eps) + i gamma (a model), against the primes ==')
    epss = [0.0, 0.01, 0.02, 0.03, 0.05, 0.08, 0.12, 0.16, 0.2]
    print('   rms over the same t of |sieve - zero side| / sqrt x, delta = %.2f' % delta)
    print('   chi    ' + '  '.join('eps=%.2f' % e for e in epss))
    res4 = {}
    best_at_zero = True
    for k in ORDER:
        q, chi = character(k)
        b = consts[k]
        prim = [psi_primes(chi, pp, t, delta) for t in ts]
        row = []
        for e in epss:
            row.append(rms([(a - psi_zeros(k, b, t, delta, eps=e)) / math.exp(t / 2) for a, t in zip(prim, ts)]))
        res4[k] = row
        best_at_zero &= row[0] == min(row) and all(row[i] < row[i + 1] for i in range(len(row) - 1))
        print('   %-6s ' % k + '  '.join('%.2e' % v for v in row))
    control('the mismatch is smallest at eps = 0 and grows with eps, every character', 1.0 if best_at_zero else 0.0, 1.0, 0.0)

    # the pair read as the hole of two eigenvalues (SurfaceGravity.velocity_param): numbers for the page
    print()
    print('== the pair of a zero and its mirror as two eigenvalues x^beta, x^(1-beta): velocity tanh((beta - 1/2) log x) ==')
    print('   the pole pair (1, 0) at x = 2981: velocity %.6f; a zero on the line: 0; a pair at eps = 0.05: %.6f' % (
        math.tanh(0.5 * ts[-1]), math.tanh(0.05 * ts[-1])))

    for k in ORDER:
        val = at_one(k)[0] if k != '1.1' else None
        out['rows'].append({
            'chi': k, 'label': ROWS[k]['label'], 'conductor': ROWS[k]['conductor'], 'odd': is_odd(k),
            'conj': ROWS[k]['conj'], 'zeros': len(ROWS[k]['zeros']), 'z1': ROWS[k]['zeros'][0],
            'L1': None if val is None else [val.real, val.imag], 'b': [consts[k].real, consts[k].imag],
            'explicit': {'delta': delta, 'rms_signal': res2[k][0], 'rms_diff': res2[k][1], 'max_diff': res2[k][2]},
            'spectrum': res3[k], 'offline': {'eps': epss, 'rms': res4[k]}})
    out['explicit_grid'] = {'t0': ts[0], 't1': ts[-1], 'step': 0.02, 'delta': delta}
    out['spectrum_grid'] = {'X': big_x, 'u0': us[0], 'u1': us[-1], 'step': 0.05}
    # a few values for the page's check of its own arithmetic against this run
    probe = []
    for k, t in (('1.1', 5.0), ('4.3', 6.0), ('5.2', 7.0), ('7.3', 4.0), ('8.5', 7.5)):
        q, chi = character(k)
        a = psi_primes(chi, pp, t, delta)
        z = psi_zeros(k, consts[k], t, delta)
        probe.append({'chi': k, 't': t, 'delta': delta, 'primes': [a.real, a.imag], 'zeros': [z.real, z.imag]})
    out['probe'] = probe
    out['controls_pass'] = all(c['pass'] for c in out['controls'])
    with open(os.path.join(HERE, '_out_dirichlet_model.json'), 'w', encoding='utf-8') as f:
        json.dump(out, f, indent=1)
    print()
    print('controls: %d of %d pass' % (sum(c['pass'] for c in out['controls']), len(out['controls'])))
    print('wrote scratch_lmfdb/_out_dirichlet_model.json; %.0f s' % (time.time() - t0))


if __name__ == '__main__':
    main()
