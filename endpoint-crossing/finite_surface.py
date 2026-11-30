"""Combine both ends of a finite compact packet and its repeated coordinates."""
from disordered_surface import (Q, np, A, B, C, PH, DEPTH, SCALE, BINS,
    grid_data, full_gains, reference_surface, far_pay, signed, unsig)


def cycle_upper(n, left, right):
    _,cost,ends=grid_data()
    weights=np.zeros((n,BINS),dtype=np.int64)
    fixed=0
    for sign,table in [(-1,left),(1,right)]:
        for j,(g,at_c) in enumerate(table,1):
            i=(sign*j)%n
            if i==0:
                fixed+=at_c
            else:
                weights[i]+=g
    limit=int((len(left)+len(right)+2+n)*SCALE)
    assert limit<2**61 and max(abs(fixed),int(np.max(np.abs(weights))))<limit
    dp=weights[1]-ends
    for i in range(2,n):
        dp=weights[i]+np.max(dp[:,None]-cost,axis=0)
    return Q(fixed+int(np.max(dp-ends)),SCALE)


def omitted_cross(n):
    if n%2: return Q(0)
    cuts=[C+n+i*n*(B-1)/8 for i in range(9)]
    return min(unsig(b,B,PH,4,False)/PH-signed(a,1+B,B,B,1,4,True)
               for a,b in zip(cuts,cuts[1:]))


def coarse():
    table=[full_gains(j) for j in range(1,DEPTH+1)]
    base=reference_surface()-2*far_pay()
    return {n:base-cycle_upper(n,table,table)+omitted_cross(n)
            for n in range(3,2*DEPTH+1)}


if __name__=='__main__':
    q=coarse()
    print('Unresolved by the two infinite ends bound:',[(n,round(float(v),5))
          for n,v in q.items() if v<=Q(1,1000)])
    print('Infimum for odd n:',round(float(min(v for n,v in q.items() if n%2)),8))
