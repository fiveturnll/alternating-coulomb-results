"""Outward binary64 array intervals for +, -, *, / and sqrt, with dyadic powers.

Only IEEE 754 basic operations are used. All reductions affecting decisions are
explicit outward additions. The dynamic program in isolated_gaps.py is integer.
"""
from fractions import Fraction as Q

import numpy as np


def down(x):
    return np.nextafter(x, -np.inf)


def up(x):
    return np.nextafter(x, np.inf)


class I:
    __slots__ = ('lo', 'hi')

    def __init__(self, lo, hi=None):
        if hi is not None:
            self.lo, self.hi = lo, hi
        elif isinstance(lo, I):
            self.lo, self.hi = lo.lo, lo.hi
        elif isinstance(lo, Q):
            a = np.float64(lo)
            self.lo, self.hi = down(a), up(a)
        else:
            # Exact integers below 2^53, or intentionally exact binary64 endpoints.
            self.lo = self.hi = np.asarray(lo, dtype=np.float64)

    def __add__(a, b):
        b = I(b)
        return I(down(a.lo+b.lo), up(a.hi+b.hi))

    __radd__ = __add__

    def __sub__(a, b):
        b = I(b)
        return I(down(a.lo-b.hi), up(a.hi-b.lo))

    def __rsub__(a, b):
        return I(b)-a

    def __mul__(a, b):
        b = I(b)
        if np.all(a.lo >= 0) and np.all(b.lo >= 0):
            return I(down(a.lo*b.lo), up(a.hi*b.hi))
        p, q, r, s = a.lo*b.lo, a.lo*b.hi, a.hi*b.lo, a.hi*b.hi
        return I(down(np.minimum(np.minimum(p,q),np.minimum(r,s))),
                 up(np.maximum(np.maximum(p,q),np.maximum(r,s))))

    __rmul__ = __mul__

    def __truediv__(a, b):
        b = I(b)
        assert np.all(b.lo>0)
        return a*I(down(1/b.hi), up(1/b.lo))

    def __rtruediv__(a,b):
        return I(b)/a

    def sqrt(a):
        assert np.all(a.lo>0)
        return I(down(np.sqrt(a.lo)), up(np.sqrt(a.hi)))

    def take(a, key):
        return I(a.lo[key], a.hi[key])


def invpow(x, s):
    """Enclose x^(-s), s positive integer or dyadic rational."""
    s = Q(s)
    assert s > 0 and s.denominator & (s.denominator-1) == 0
    y = 1/I(x)
    n, rem = divmod(s.numerator, s.denominator)
    ans = I(1)
    for _ in range(n):
        ans = ans*y
    for bit in reversed(range(s.denominator.bit_length()-1)):
        y = y.sqrt()
        if rem & (1 << bit):
            ans = ans*y
    return ans


def l_remainder(x, step, e, k):
    """k*H_e(x,D)+L_e(x,D); intervals include both analytic tail errors."""
    e = Q(e)
    common = invpow(x, e)
    h = x/(step*I(e-1))+I(Q(1,2))
    h_err = step*I(e)/(12*x)
    l = (x*x/(step*step*I((e-1)*(e-2)))+x/(step*I(e-1))+I(Q(1,4)))
    l_err = I(Q(1,6))+h_err+step*step*I(e*(e+1))/(144*x*x)
    low = common*(k*h+l)
    high = common*(k*(h+h_err)+l+l_err)
    return I(low.lo, high.hi)


def unsigned(d, step, s, k):
    head = I(0)
    for i in range(k):
        head = head+(i+1)*invpow(d+i*step,s)
    return head+l_remainder(d+k*step,step,s,k)


def signed(d, step, u, v, s, k):
    head = I(0)
    for i in range(k):
        t = d+i*step
        head = head+(i+1)*(invpow(t,s)-invpow(t+u,s)-invpow(t+v,s)+invpow(t+u+v,s))
    x = d+k*step
    low = l_remainder(x+(u+v)/2,step,s+2,k)
    high = (l_remainder(x,step,s+2,k)+l_remainder(x+u,step,s+2,k)
            +l_remainder(x+v,step,s+2,k)+l_remainder(x+u+v,step,s+2,k))/4
    return head+s*(s+1)*u*v*I(low.lo,high.hi)


def platform_check():
    assert np.finfo(np.float64).nmant == 52 and np.finfo(np.float64).iexp == 11
    assert 0 < down(np.float64(1)) < 1 < up(np.float64(1))
    assert down(np.sqrt(np.float64(2)))**2 <= 2 <= up(np.sqrt(np.float64(2)))**2
