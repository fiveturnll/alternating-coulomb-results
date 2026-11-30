"""Exact integer enclosures for the one-long-gap inverse-cube theorem.

Uses Python's standard library. All intervals are integer multiples of 2^-80.
No floating-point or external transcendental evaluation participates.
"""

from fractions import Fraction
from functools import lru_cache
from pathlib import Path
import argparse
import hashlib
import json

if not __debug__:
    raise RuntimeError("Run this verifier with Python assertions enabled.")

SCALE = 1 << 80
COUNT = 1280
STEP = 64
HCELLS = 40
UPPER_Y = COUNT // STEP
TAIL_TERMS = 160


def ceildiv(a, b):
    return -((-a) // b)


class I:
    """Closed interval [lo, hi] in fixed-point units; each operation rounds outward."""
    __slots__ = ('lo', 'hi')

    def __init__(self, lo, hi):
        assert lo <= hi
        self.lo, self.hi = lo, hi

    def __add__(a, b):
        return I(a.lo + b.lo, a.hi + b.hi)

    def __sub__(a, b):
        return I(a.lo - b.hi, a.hi - b.lo)

    def __mul__(a, b):
        if a.lo >= 0 and b.lo >= 0:
            return I((a.lo*b.lo)//SCALE, ceildiv(a.hi*b.hi, SCALE))
        products = (a.lo*b.lo, a.lo*b.hi, a.hi*b.lo, a.hi*b.hi)
        return I(min(products)//SCALE, ceildiv(max(products), SCALE))

    def __truediv__(a, b):
        assert b.lo > 0
        return a * I(SCALE*SCALE//b.hi, ceildiv(SCALE*SCALE, b.lo))


def rat(a, b=1):
    x = Fraction(a, b)
    return I(x.numerator*SCALE//x.denominator, ceildiv(x.numerator*SCALE, x.denominator))


ZERO, ONE, TWO, THREE, SIX = (rat(i) for i in (0, 1, 2, 3, 6))


def exp_negative(x):
    """Rational alternating Taylor series on [0,1], followed by squaring."""
    assert x >= 0
    n = 0
    while x > 1:
        n += 1
        x /= 2
    term = total = Fraction(1)
    for j in range(1, 34):
        term *= -x/j
        total += term
    val = I(rat(total).lo, rat(total - term*x/34).hi)
    for _ in range(n):
        val = val*val
    return val


def log1p(q):
    """2 atanh(q/(2+q)); the positive geometric tail is included explicitly."""
    w = q/(TWO+q)
    v = w*w
    a = w
    total = ZERO
    for j in range(32):
        total = total + a*rat(1, 2*j+1)
        a = a*v
    remainder = a/(rat(65)*(ONE-v))
    return TWO*(total + I(0, remainder.hi))


LOG2 = log1p(ONE)
ZETA_HEAD = sum((rat(1, n**3) for n in range(1, 2001)), ZERO)
ZETA3 = ZETA_HEAD + I(rat(1, 2*2001**2).lo, rat(1, 2*2000**2).hi)
YS = [rat(j, STEP) for j in range(COUNT+1)]


@lru_cache(maxsize=16)
def powers(h):
    """e^(-h*j/64) including j=0, with a fresh recurrence for each argument."""
    q = exp_negative(Fraction(h, STEP))
    vals = [ONE]
    for _ in range(COUNT):
        vals.append(vals[-1]*q)
    return vals


Q1 = powers(Fraction(1))
Q2 = powers(Fraction(2))
MASS = [q/(ONE+q) for q in Q1]
BIN_MASS_UP = [a.hi-b.lo for a, b in zip(MASS, MASS[1:])]


def cdf_lower():
    # At each endpoint use the lower part of the positive tail of nu;
    # the tail of mu has the closed expression (y*S0 + log(1+q))/log(2).
    c = []
    inv = [(rat(3,n), rat(6,n*n), rat(6,n**3)) for n in range(1,TAIL_TERMS+1)]
    for j, (y, q) in enumerate(zip(YS, Q1)):
        if j*8 < STEP:
            c.append(0)
            continue
        y2, y3 = y*y, y*y*y
        total = ZERO
        qn = ONE
        for a, b, d in inv:
            qn = qn*q
            total = total + qn*(y3+y2*a+y*b+d)
        cm = total/(SIX*ZETA3) - (y*MASS[j]+log1p(q))/LOG2
        c.append(max(0, cm.lo))
    # C first increases, then decreases. The lesser endpoint bounds the whole bin.
    return [min(a,b) for a,b in zip(c,c[1:])]


def d_value(q, t):
    # d(t/2) = (1-e^(-2t)-2t*e^(-t))/(1-e^(-t))^2.
    if t.lo == 0:
        return 0
    v = ONE-q
    a = (ONE-q*q-TWO*t*q)/(v*v)
    return max(0,a.lo)


@lru_cache(maxsize=12)
def d_lower(h):
    return [d_value(q, rat(h)*y) for y,q in zip(YS, powers(h))]


@lru_cache(maxsize=12)
def w_scaled(h, small):
    """Enclosures of W_N(h,y)/min(h,1), for N=2 and N=infinity."""
    if h == 0:
        assert small
        return YS, YS
    if h is None:
        assert not small
        return [ONE-q for q in Q2], [ONE]*(COUNT+1)
    divisor = rat(h) if small else ONE
    finite, infinite = [ZERO], [ZERO]
    for q, z in zip(powers(h)[1:], Q2[1:]):
        w_infinite = (ONE-q)/divisor
        finite.append(w_infinite*(ONE-z)/(ONE-q*z))
        infinite.append(w_infinite)
    return finite, infinite


def upper_a(values):
    # W/m increases in y. On the tail W/m <= y for h<=1 and <=1 otherwise.
    upper = sum(ceildiv(w.hi*b, SCALE) for w,b in zip(values[1:], BIN_MASS_UP))
    upper += (UPPER_Y+1)*Q1[-1].hi
    return ceildiv(upper*SCALE,LOG2.lo)


def cells():
    values = [Fraction(i, HCELLS) for i in range(HCELLS)]
    for e in range(8):
        values.extend(Fraction((1<<e)*(HCELLS+i),HCELLS) for i in range(HCELLS))
    values.extend([Fraction(256),None])
    return zip(values,values[1:])


def run():
    cdf = cdf_lower()
    dn = d_lower(Fraction(2))
    rows = []
    minima = [None,None]
    for low,high in cells():
        small = high is not None and high <= 1
        lower_h, upper_h = (high,low) if small else (low,high)
        w,_ = w_scaled(lower_h,small)
        dh = d_lower(low)
        cumul = 0
        for j,c in enumerate(cdf):
            # The lower endpoint for d and the upper endpoint for decreasing F.
            f = w[j+1].lo*STEP//(j+1)
            cumul += c*f*f*(dn[j]+dh[j])
        lower = cumul//(2*STEP*SCALE**3)
        w2,wi = w_scaled(upper_h,small)
        a2,ai = upper_a(w2),upper_a(wi)
        assert lower > 0 and a2 > 0 and ai > 0
        # Stronger than required 1/2 and 1/4, respectively.
        assert 100*lower*SCALE > 51*a2*a2, ('N=2',low,high)
        assert 100*lower*SCALE > 31*ai*ai, ('N>=4',low,high)
        ratios=[Fraction(lower*SCALE,a2*a2),Fraction(lower*SCALE,ai*ai)]
        for k, ratio in enumerate(ratios):
            if minima[k] is None or ratio < minima[k][0]:
                minima[k] = (ratio,str(low),str(high))
        rows.append([str(low), 'infinity' if high is None else str(high),lower,a2,ai])
    return rows,minima


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    rows, mins = run()
    serialized = ('\n'.join(','.join(map(str,row)) for row in rows)+'\n').encode()
    if args.output:
        args.output.write_bytes(serialized)
    print(json.dumps({'parameter_cells':len(rows),'integration_bins':COUNT,
        'fixed_point_bits':80,'sha256_csv':hashlib.sha256(serialized).hexdigest(),
        'min_lower_ratio_floor_1e6': [[(r.numerator*10**6)//r.denominator,a,b] for r,a,b in mins]},indent=2))
