"""Rational constants and block-force comparisons for the p=57/20 theorem."""
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'subcubic'))
from certificate import power, ceil, floor

P, S, EPS = Q(57,20), Q(77,20), Q(3,20)
CAP, STOP = Q(9,5), Q(6)
LO, HI = Q(83,100), Q(33,25)
# Width < a implies that both of its neighbors exceed H after relaxation.
MARKS = [(Q(a,1000),Q(h,100)) for a,h in
         [(1002,694),(1006,447),(1012,334),(1020,266),(1030,221),
          (1045,182),(1060,158),(1075,141),(1090,129),(1110,116)]]
SCALE = 10**14


def K(u,l,r):
    return 1/u**2-1/(u+l)**2-1/(u+r)**2+1/(u+l+r)**2


def kernel_square(u,l):
    # This form has no subtractive cancellation.
    return l*l*(4/(u*u*(u+2*l)**2)+2/(u*(u+l)**2*(u+2*l)))


@lru_cache(maxsize=75000)
def power_low(x):
    return power(x,-S)[0]


@lru_cache(maxsize=75000)
def power_high(x):
    return power(x,-S)[1]


def block_low(u,l,r):
    return K(u,l,r)-power_high(u)-power_high(u+l)-power_high(u+r)-power_high(u+l+r)


def chord(a,b,l,r):
    return min(block_low(a,l,r),block_low(b,l,r))-15*l*r*(b-a)**2/a**6


def check_marks():
    assert max(a for a,h in MARKS)<min(h for a,h in MARKS)
    assert all(a<b and h>k for (a,h),(b,k) in zip(MARKS,MARKS[1:]))
    assert power(Q(6,5),S-2)[1]*2 < S
    for a,h in MARKS:
        v=a+h
        assert a**-2-power_low(a)-(v**-2-(v+1)**-2+power_low(v)) < 0


def min_floor_test(a,z,b,n=40):
    # a is the target minimum, b the previous floor, z the cap.
    # For k>=n, (k+1)K <= 6 z^2/(z+b)^4 * (k^-3+k^-4).
    cu=sum(ceil(SCALE*(k+1)*kernel_square(a+k*(z+b),z)) for k in range(n))
    ru=sum(floor(SCALE*(k+1)*power_low(a+k*z)) for k in range(n))
    tail=6*z**2/(z+b)**4*(Q(1,2*(n-1)**2)+Q(1,3*(n-1)**3))
    return Q(cu-ru,SCALE)+tail < 0


def propose_floor(z,b):
    # Search a rational dyadic mesh, then certify the rounded-down witness.
    low, high = Q(1), Q(6,5)
    for _ in range(15):
        mid = (low+high)/2
        if min_floor_test(mid,z,b):
            low=mid
        else:
            high=mid
    target=Q(floor(100000*low),100000)
    if target<=b:
        return b
    assert min_floor_test(target,z,b) and target<Q(6,5)
    return target
