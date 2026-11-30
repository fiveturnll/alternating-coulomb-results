"""Strict open-chain shape comparison for short odd particle counts at the crossing."""
from functools import lru_cache
from itertools import product
from rational import Q,p14
D=2**17
@lru_cache(maxsize=250000)
def harmonic(values):
    if 0 in values: return Q(0)
    return 1/(D*sum(Q(1,v) for v in values))

@lru_cache(maxsize=80000)
def both(y):
    b=Q(0); r=Q(0)
    for i in range(len(y)):
        for j in range(i+1,len(y)+1):
            t=harmonic(tuple(sorted(y[i:j])))
            b+=(-1)**(j-i+1)*t
            r+=p14(t)[0]
    return b,r

def check(n):
    # 16/25 < 1 - 1/r2. The base 2/n is less than one.
    assert n>=3 and Q(16,25) < 1-Q(100,279)
    a,b=0,100000
    while b-a>1:
        k=(a+b)//2
        if Q(k,100000)**25 >= Q(2,n)**16: b=k
        else: a=k
    c=Q(b,100000)
    assert c**25>=Q(2,n)**16
    count=dep=0
    for fixed in range((n-1+1)//2):
        low=[0]*(n-1);high=[D]*(n-1)
        low[fixed]=D
        stack=[(tuple(low),tuple(high),0)]
        while stack:
            lo,hi,d=stack.pop()
            if both(lo)[1]>p14(c*both(hi)[0])[1]:
                count+=1;dep=max(dep,d)
                continue
            widths=[v-u for u,v in zip(lo,hi)]
            i=max(range(n-1),key=widths.__getitem__)
            assert widths[i]>=2,(lo,hi)
            mid=(lo[i]+hi[i])//2
            stack.extend([(lo,hi[:i]+(mid,)+hi[i+1:],d+1),(lo[:i]+(mid,)+lo[i+1:],hi,d+1)])
    print('Odd open chain',n,'continuous cover',count,'boxes, maximum depth',dep,flush=True)
if __name__=='__main__':
    import sys
    for n in map(int,sys.argv[1:] or [3,5]):check(n)
