"""Outward integer arithmetic for nonnegative dyadic powers, including inverse powers."""
from fractions import Fraction as Q
from math import isqrt
from functools import lru_cache
UNIT=10**23
PL,PH=Q(183418,65536),Q(183420,65536)

def up(x):
    return -((-x.numerator)//x.denominator)

def out(x,side):
    return Q(up(x*UNIT) if side else (x*UNIT).__floor__(),UNIT)

def mul(a,b):
    return a[0]*b[0]//UNIT, (a[1]*b[1]+UNIT-1)//UNIT

@lru_cache(maxsize=50000)
def powers(x,e):
    x,e=Q(x),Q(e)
    assert x>0 and e.denominator&(e.denominator-1)==0
    if e<0:
        return powers(1/x,-e)
    n,j=divmod(e.numerator,e.denominator)
    y=x*UNIT
    a=(y.__floor__(),up(y))
    v=(UNIT,UNIT)
    for _ in range(n):
        v=mul(v,a)
    for i in reversed(range(e.denominator.bit_length()-1)):
        l,r=isqrt(a[0]*UNIT),isqrt(a[1]*UNIT)
        a=l,r+int(r*r<a[1]*UNIT)
        if j & (1<<i):
            v=mul(v,a)
    return Q(v[0],UNIT),Q(v[1],UNIT)

@lru_cache(maxsize=10)
def zeta_bounds(p,n=512):
    assert p>1
    lo=sum(powers(Q(k),-p)[0] for k in range(1,n+1))+powers(Q(n+1),1-p)[0]/(p-1)
    hi=sum(powers(Q(k),-p)[1] for k in range(1,n+1))+powers(Q(n),1-p)[1]/(p-1)
    return lo,hi

LL=2*sum(Q(1,(2*i+1)*3**(2*i+1)) for i in range(16))
LU=LL+Q(9,8)*Q(2,33*3**33)

def crossing():
    assert 2*zeta_bounds(PL)[0]>powers(2*LU,PL)[1]
    assert 2*zeta_bounds(PH)[1]<powers(2*LL,PH)[0]
    return PL,PH

# For the fixed rational exponent 14/5 the fifth root uses Newton's iteration.
def root5(n):
    if n<2: return n
    a=1<<((n.bit_length()+4)//5)
    while True:
        b=(4*a+n//a**4)//5
        if b>=a: return a
        a=b

@lru_cache(maxsize=200000)
def p14(x):
    x=Q(x)
    assert x>=0
    if x==0: return (Q(0),Q(0))
    n=UNIT**5*x.numerator**14//x.denominator**14
    a=root5(n)
    assert a**5<=n<(a+1)**5
    return Q(a,UNIT),Q(a+1,UNIT)
