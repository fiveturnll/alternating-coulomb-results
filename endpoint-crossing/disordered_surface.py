"""Rational certificate for the surface of long compact open packets.

Both ends can be arbitrarily disordered. See SURFACES.md for the derivation.
The dynamic program uses exact signed integers and outward bounds on a cover
of continuous bond lengths. NumPy is used only for bounded integer maxima.
"""
from functools import lru_cache
from fractions import Fraction as Q

import numpy as np

from rational import PL, PH, LL, LU, powers, out, up
from compact_exact import jet


A, B = Q(11,10), Q(8,5)
C = B
DEPTH, STAGES, BINS = 192, 16, 120
SCALE = 10**12


@lru_cache(maxsize=90000)
def power(x, e, upper):
    if e.denominator==1:
        return x**int(e)
    return powers(x,e)[int(upper)]


def h_tail(d, step, e, upper):
    """Bound sum (d+k*step)^(-e), using 1/(1-exp(-z))."""
    x = power(d,-e,upper)
    factor = d/(step*(e-1)) + Q(1,2)
    if upper:
        factor += step*e/(12*d)
    return x*factor


def l_tail(d, step, e, upper):
    """Bound sum (k+1)*(d+k*step)^(-e) using the square of this kernel."""
    x = power(d,-e,upper)
    factor = d*d/(step*step*(e-1)*(e-2)) + d/(step*(e-1)) + Q(1,4)
    if upper:
        factor += Q(1,6)+step*e/(12*d)+step*step*e*(e+1)/(144*d*d)
    return x*factor


def shifted_tail(d, step, e, terms, upper):
    return terms*h_tail(d,step,e,upper)+l_tail(d,step,e,upper)


def unsig(d,step,e,terms,upper):
    head=sum((k+1)*power(d+k*step,-e,upper) for k in range(terms))
    return out(head+shifted_tail(d+terms*step,step,e,terms,upper),upper)


def signed(d,step,u,v,s,terms,upper):
    """Bound integral with t^(s-1)/Gamma(s) and two dipole factors."""
    def diff(x):
        return x**-s-(x+u)**-s-(x+v)**-s+(x+u+v)**-s
    head=sum((k+1)*diff(d+k*step) for k in range(terms))
    start=d+terms*step
    shifts=[0,u,v,u+v] if upper else [(u+v)/2]
    tail=sum(shifted_tail(start+z,step,Q(s+2),terms,upper) for z in shifts)/len(shifts)
    return out(head+s*(s+1)*u*v*tail,upper)


@lru_cache(maxsize=None)
def derivative_bounds(j,stage):
    t=Q(stage,STAGES)
    lo=lambda x:(1-t)*x+t
    hi=lambda x:(1-t)*x+B*t
    ref_total=(j//2)*(A+B)+(j%2)*A
    tip=B if j%2 else A
    near=C+(1-t)*ref_total+j*t
    far=C+(1-t)*ref_total+j*B*t
    step=lo(A)+hi(B)
    c_lo=signed(far,step,lo(A),lo(tip),2,3,False)
    c_hi=signed(near,step,hi(A),hi(tip),2,3,True)
    def rep(d,fn,e,upper):
        step=fn(A)+fn(B)
        return sum(unsig(d+u+v,step,e,3,upper)
                   for u in (0,fn(A)) for v in (0,fn(tip)))
    r_lo=rep(far,hi,PH+1,False)
    r_hi=rep(near,lo,PL+1,True)
    return c_hi+r_hi,c_lo+r_lo,r_hi-c_lo


@lru_cache(maxsize=None)
def weight_coefficients(j):
    rows=[derivative_bounds(j,i) for i in range(1,STAGES+1)]
    return tuple(sum(v)/STAGES for v in zip(*rows))


def reference_surface():
    step=A+B
    co=signed(C,step,A,A,1,16,False)
    rep=sum(unsig(C+k*A,step,PL,12,True)*m for k,m in [(0,1),(1,2),(2,1)])
    return co-rep/PL


def far_pay():
    x=C+DEPTH
    s=PL+1
    rep=(power(x,1-s,True)/(s-1)
         +2*power(x,2-s,True)/((s-1)*(s-2))
         +power(x,3-s,True)/((s-1)*(s-2)*(s-3)))
    return (A-1)/x + (B-1)*rep


@lru_cache(maxsize=None)
def one_dim(lo,hi,kind):
    a,b=lo/(2*LU),hi/(2*LL)
    x,r=(a+b)/2,(b-a)/2
    value,left,right=jet(x,kind)
    bound=value-r*max(abs(left),abs(right))
    if kind==0:
        bound-=3*r*r/2
    return bound


def pay(x,y):
    u,v=x
    w,z=y
    base=(one_dim(u,v,0)+one_dim(w,z,0))/2+one_dim((u+w)/2,(v+z)/2,1)
    # H is nonnegative by the previously certified compact coercivity estimate.
    return (max(Q(0),base)/(2*LU)*SCALE).__floor__()


@lru_cache(maxsize=1)
def grid_data():
    grid=[1+(B-1)*Q(i,BINS) for i in range(BINS+1)]
    bins=list(zip(grid,grid[1:]))
    lower=np.array([[pay(x,y) for y in bins] for x in bins],dtype=np.int64)
    ends=np.array([pay((C,C),x) for x in bins],dtype=np.int64)
    assert np.max(np.abs(lower))<SCALE and np.max(np.abs(ends))<SCALE
    return bins,lower,ends


def gains_for(j,coeff):
    bins,_,_=grid_data()
    high,low,even=coeff
    def w(x):
        if j%2:
            return (A-x)*(high if x<=A else low)
        return (B-x)*even
    result=[]
    for x,y in bins:
        v=max(w(x),w(y))
        if j%2 and x<=A<=y: v=max(v,Q(0))
        result.append(up(SCALE*v))
    assert max(map(abs,result))<SCALE
    return np.array(result,dtype=np.int64),up(SCALE*w(C))


@lru_cache(maxsize=None)
def full_gains(j):
    return gains_for(j,weight_coefficients(j))


def run():
    _,lower,ends=grid_data()
    dp=-ends.copy()
    for j in range(1,DEPTH+1):
        gains,_=full_gains(j)
        if j>1:
            dp=np.max(dp[:,None]-lower,axis=0)
        dp+=gains
        assert np.max(np.abs(dp))<(2*j+1)*SCALE
    local=Q(int(np.max(dp)),SCALE)
    base=reference_surface()
    tail=far_pay()
    open_loss=1/(C+2*DEPTH+1)
    bound=base-2*(local+tail)-open_loss
    print('Reference, one-sided DP, tail allowance, truncation allowance, final bound:')
    print(*(round(float(x),10) for x in (base,local,tail,open_loss,bound)),flush=True)
    assert bound>Q(1,160)
    assert base-2*(local+tail)>Q(1,125)
    print('Certified open excess > 1/160 for all n >=',2*DEPTH+1,
          'and all internal gaps <= 8/5 at the crossing.')
    print('Odd n in the same range: excess > 1/125.')


if __name__=='__main__':
    run()
