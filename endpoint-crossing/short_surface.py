"""Finite-leg version of the end comparison for the remaining short even packets."""
from functools import lru_cache

from disordered_surface import (Q, A, B, C, PL, PH, SCALE, power, h_tail, signed,
    unsig, out, gains_for)
from finite_surface import cycle_upper


CUTOFF=80
SUBINTERVALS=12
TERMS=3
signed=lru_cache(maxsize=150000)(signed)
unsig=lru_cache(maxsize=150000)(unsig)


@lru_cache(maxsize=100000)
def one(d,step,v,e,charges,upper):
    start=d+TERMS*step
    if charges:
        head=sum((d+k*step)**-2-(d+v+k*step)**-2 for k in range(TERMS))
        offsets=[Q(0),v] if upper else [v/2]
        tail=2*v*sum(h_tail(start+x,step,Q(3),upper) for x in offsets)/len(offsets)
    else:
        head=sum(power(d+k*step+x,-e,upper) for k in range(TERMS) for x in [0,v])
        tail=h_tail(start,step,e,upper)+h_tail(start+v,step,e,upper)
    return out(head+tail,upper)


@lru_cache(maxsize=140000)
def both(d,step,u,v,e,charges,upper):
    if charges: return signed(d,step,u,v,2,TERMS,upper)
    return sum(unsig(d+x+y,step,e,TERMS,upper) for x in [0,u] for y in [0,v])


def finite(d,step,u,v,n,e,charges,upper):
    # The finite end begins with u; the infinite end begins with v.
    if n==1: return one(d,step,v,e,charges,upper)
    other=d+(n//2)*step
    result=both(d,step,u,v,e,charges,upper)-both(other,step,u,v,e,charges,not upper)
    if n%2: result+=one(other,step,v,e,charges,upper)
    return result


def coef(j,n,reverse):
    count=n-j if reverse else n
    total=[Q(0)]*3
    prefix=(j//2)*(A+B)+(j%2)*A
    tip=B if j%2 else A
    u,v=(tip,A) if reverse else (A,tip)
    for index in range(1,SUBINTERVALS+1):
        t=Q(index,SUBINTERVALS)
        lo=lambda x:(1-t)*x+t
        hi=lambda x:(1-t)*x+B*t
        near=C+(1-t)*prefix+j*t
        far=C+(1-t)*prefix+j*B*t
        step=lo(A)+hi(B)
        clo=finite(far,step,lo(u),lo(v),count,Q(2),True,False)
        chi=finite(near,step,hi(u),hi(v),count,Q(2),True,True)
        rlo=finite(far,hi(A)+hi(B),hi(u),hi(v),count,PH+1,False,False)
        rhi=finite(near,lo(A)+lo(B),lo(u),lo(v),count,PL+1,False,True)
        for k,w in enumerate((chi+rhi,clo+rlo,rhi-clo)): total[k]+=w
    return [w/SUBINTERVALS for w in total]


def base(n):
    step=A+B
    end=C+n*step/2
    co=signed(C,step,A,A,1,16,False)-signed(end,step,A,A,1,16,True)
    r=sum(k*(unsig(C+x,step,PL,12,True)-unsig(end+x,step,PL,12,False))
          for k,x in [(1,0),(2,A),(1,2*A)])
    return co-r/PL


def bound(n):
    assert n%2==0 and 2<=n<=CUTOFF
    left=[gains_for(j,coef(j,n,True)) for j in range(1,n)]
    right=[gains_for(j,coef(j,n,False)) for j in range(1,CUTOFF+1)]
    x=C+CUTOFF
    s=PL+1
    tail=(A-1)/x+(B-1)*n*(power(x,1-s,True)/(s-1)+power(x,2-s,True)/((s-1)*(s-2)))
    return base(n)-cycle_upper(n,left,right)-tail


if __name__=='__main__':
    import sys
    for n in map(int,sys.argv[1:] or range(4,26,2)):
        v=bound(n)
        print(n,round(float(v),9),flush=True)
