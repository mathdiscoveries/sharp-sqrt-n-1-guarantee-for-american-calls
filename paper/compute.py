"""Table of American to European price ratios, and a test of two bounds."""

import math

from ouropen_emit import Emitter

SMALL, LARGE = 0.04, 0.16


def cdf(x):
    return 0.5*math.erfc(-x/math.sqrt(2))


def pdf(x):
    return math.exp(-x*x/2)/math.sqrt(2*math.pi)


def call(var, strike, spot=1.0):
    """Black-Scholes call at zero rate with total variance var."""
    w = math.sqrt(var)
    d = math.log(spot/strike)/w + w/2
    return spot*cdf(d) - strike*cdf(d-w)


def strike_at(var, price):
    lo, hi = -40.0, 40.0
    for _ in range(100):
        mid = (lo+hi)/2
        if call(var, math.exp(mid)) > price:
            lo = mid
        else:
            hi = mid
    return math.exp((lo+hi)/2)


def two_dates(k1, k2, steps):
    """E max((M-k1)^+, call from M to the last date), Simpson's rule."""
    w, a, b = math.sqrt(SMALL), -13.0, 13.0
    h, total = (b-a)/steps, 0.0
    for i in range(steps+1):
        z = a + i*h
        spot = math.exp(w*z - SMALL/2)
        value = max(spot-k1, call(LARGE-SMALL, k2, spot), 0.0)
        weight = 1 if i in (0, steps) else 4 if i % 2 else 2
        total += weight*value*pdf(z)
    return total*h/3


def budget_margin(w, s):
    """Return the grid minimum of (right - left) / max(right, abs(left))."""
    g = s + pdf(s)/cdf(s)
    k = math.exp(-w*s - w*w/2)
    y = k*g/(w+g)
    worst = math.inf
    for i in range(-40, 41):
        x = k*math.exp(w*i/10)
        d2 = (-math.log(x) - w*w/2)/w
        right = pdf(d2+w)/pdf(s+w)
        left = (x-y)/(k-y)
        if x > k:
            left *= cdf(d2)/cdf(s)
        worst = min(worst, (right-left)/max(right, abs(left)))
    return worst


def main():
    out = Emitter()
    out.emit('va', SMALL, fmt='.2f', note='Total variance, first date')
    out.emit('vb', LARGE, fmt='.2f', note='Total variance, maturity')
    rows = []
    for label, price in (('$10^{-1}$', 1e-1), ('$10^{-2}$', 1e-2),
                         ('$10^{-4}$', 1e-4), ('$10^{-8}$', 1e-8)):
        k1, k2 = strike_at(SMALL, price), strike_at(LARGE, price)
        coarse = two_dates(k1, k2, 10000)/price
        ratio = two_dates(k1, k2, 20000)/price
        out.check('quadrature ' + label, abs(ratio-coarse) < 1e-4)
        rows.append(f'{label} & {k1:.3f} & {k2:.3f} & {ratio:.3f}\\\\')
    out.emit_table('ratio', '\n'.join(rows))
    margins = [budget_margin(w/10, s/4)
               for w in range(1, 41) for s in range(-24, 25)]
    out.check('two bounds on a grid', min(margins) > -1e-9)
    out.save()


if __name__ == '__main__':
    main()
