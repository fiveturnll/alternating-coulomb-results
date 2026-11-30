"""Positive Taylor coefficients at the fractional endpoint, with directed rational bounds."""
from fractions import Fraction as F
from math import factorial
from functools import lru_cache

P = F(224, 55)
AL = F(3, 10)
D2 = F(6, 5)
PL, PH = F(31415926,10**7), F(31415927,10**7)
LL, LH = F(69314718055994,10**14), F(69314718055995,10**14)
B_CENTER = F(13, 200)


def down(a, bits=120):
    return F((a.numerator<<bits)//a.denominator, 1<<bits)


@lru_cache(maxsize=None)
def power_bounds(base, exponent):
    """Bound base**exponent by consecutive dyadics, comparing integer powers."""
    base, exponent = F(base), F(exponent)
    assert base>0
    target = base**exponent.numerator
    n, scale = exponent.denominator, 1<<50
    lo, hi = 0, scale
    def le(k):
        return k**n*target.denominator <= target.numerator*scale**n
    while le(hi):
        hi *= 2
    while hi-lo>1:
        mid = (lo+hi)//2
        if le(mid):
            lo=mid
        else:
            hi=mid
    return F(lo,scale), F(hi,scale)


def global_constants():
    def atan(x):
        lo=sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(16))
        return lo, lo+x**33/33
    la,ha=atan(F(1,5)); lb,hb=atan(F(1,239))
    assert PL < 16*la-4*hb <= 16*ha-4*lb < PH
    Ls=2*sum(F(1,(2*i+1)*3**(2*i+1)) for i in range(20))
    assert LL < Ls < Ls+F(2,41*3**41)*F(9,8) < LH


def b_bounds(p):
    lo, hi = power_bounds(2,4-p)
    m=2*(p-1)/p
    return 4*(1-m*(1-lo/16)*LH), 4*(1-m*(1-hi/16)*LL)


@lru_cache(maxsize=None)
def zeta_bounds(p, count):
    # Use nearest integer part and a small rational exponent for k^(floor(p)-p).
    n=p.numerator//p.denominator
    lo=F(0);hi=F(0)
    for k in range(1,count+1):
        l,h=power_bounds(k,n-p)
        lo+=l/k**n;hi+=h/k**n
    def tail_term(k, upper):
        return power_bounds(k,n-p)[int(upper)]*F(1,k**(n-1))/(p-1)
    return lo+tail_term(count+1,False),hi+tail_term(count,True)


def coefficients(p, high_n, max_power):
    # beta=p-4; A(pi*s) is expanded at s=0. Only n>=3 survive the tangent subtraction.
    beta=p-4
    zlo,zhi=zeta_bounds(p,24)
    t_lo=LL/(p*zhi)
    gamma_sum=sum((-1)**k*F(16**k,factorial(k))/(k+1-beta) for k in range(80))
    assert gamma_sum>0
    gamma_lo=16*power_bounds(16,-beta)[0]*gamma_sum
    angle=PL*beta/2
    sin_lo=angle-angle**3/6
    assert 0<angle<PH*beta/2<1
    lead=2*t_lo*PL**3*power_bounds(PL,beta)[0]*gamma_lo*sin_lo
    odd = [(k,power_bounds(k,beta)[0]) for k in range(1,32,2)]
    rising=F((1-beta)*(2-beta),factorial(6))
    out=[F(0)]*(max_power+1)
    for n in range(3,high_n+1):
        odsum=sum(val/k**(2*n-3) for k,val in odd)
        zlower=sum(F(1,k**(2*n)) for k in range(1,9))
        pn=2*zlower/((2*n+1)*4**n)
        dn=down(pn+lead*(1-p/(2*n+1))*rising*odsum)
        assert dn>=0
        for j in range(min(n-3,max_power)+1):
            out[j]+=(n-2-j)*dn
        rising=down(rising*(2*n-3-beta)*(2*n-2-beta)/((2*n+1)*(2*n+2)))
    return out


def zeta_midpoint_bounds(s, count=128):
    # Convexity bounds the tail between the trapezoid at n=count+1
    # and the midpoint integral beginning at n=count+1/2.
    n=int(s)
    def pow_interval(k):
        lo,hi=power_bounds(k,n-s)
        return lo/k**n,hi/k**n
    lo=F(0);hi=F(0)
    for k in range(1,count+1):
        l,h=pow_interval(F(k))
        lo+=l;hi+=h
    a=F(count+1)
    left,_=pow_interval(a)
    c=a-F(1,2)
    _,right=pow_interval(c)
    return lo+left*(a/(s-1)+F(1,2)),hi+right*c/(s-1)


def curvature_interval():
    left=4+F(33,460)
    right=4+F(16,223)
    def difference(p):
        lo,hi=zeta_midpoint_bounds(p)
        lo2,hi2=zeta_midpoint_bounds(p-2)
        return p*lo-4*LH*hi2,p*hi-4*LL*lo2
    low= difference(left)
    high= difference(right)
    assert low[1]<0<high[0]
    print('Two-body curvature sign changes between',left,'and',right)
    print('  lower endpoint sign <=',-int(-low[1]*10**8),'/100000000;',
          'upper endpoint sign >=',int(high[0]*10**8),'/100000000')


if __name__=='__main__':
    global_constants()
    curvature_interval()
