"""All scales for the two-site cell at the dimer crossing. Independent of particle count."""
from functools import lru_cache
from rational import Q,UNIT,PL,PH,powers,LL,LU,crossing,out,up

def odd_upper(s):
    # The tail of the odd-integer sum after 21 is at most half the integral from 21.
    return sum(Q(1,k**s) for k in range(1,22,2))+Q(1,2*(s-1)*21**(s-1))

def run():
    crossing()
    zlo=powers(2*LL,PL)[0]/2
    zhi=powers(2*LU,PH)[1]/2
    z3=Q(1203,1000)
    assert sum(Q(1,k**3) for k in range(1,21))+Q(1,800)<z3
    z=Q(1,8)
    delta=2*z3*z**3/(1-z*z)
    assert 2*z3*PH*(1+delta)**2*powers(z,3-PH)[1]/(1-z*z)<4*zlo
    N=48; coef=Q(1); rep=[]; co=[]
    oddfirst=powers(Q(3),-PH)[0]
    for m in range(1,N+1):
        coef=out(coef*(PL+2*m-2)*(PL+2*m-1)/((2*m-1)*2*m),False)
        rep.append(out(coef*(1+oddfirst/3**(2*m))/zhi,False))
        co.append(out(odd_upper(2*m+1)/LL,True))
    def horner(coeff,x):
        val=Q(0)
        for c in reversed(coeff): val=c+x*val
        return val
    @lru_cache(maxsize=None)
    def left(w): return horner(rep,w)
    @lru_cache(maxsize=None)
    def right(w):
        d=horner(co,w)+co[0]*w**N/(1-w)
        return (powers(1+w*d,PH)[1]-1)/w
    queue=[(Q(0),Q(9,16),0)];n=depth=0;min_margin=Q(1000)
    while queue:
        a,b,k=queue.pop()
        diff=left(a)-right(b)
        if diff>0:
            n+=1;depth=max(k,depth);min_margin=min(min_margin,diff)
            continue
        assert k<26,(a,b,float(diff))
        mid=(a+b)/2
        queue.extend([(a,mid,k+1),(mid,b,k+1)])
    print('Crossing enclosure',PL,PH)
    print('Dilute analytic range 0<z<=1/8, reflection covers the other endpoint')
    print('Normalized shape margin away from dilution and uniform equality: positive on',n,'closed intervals, max depth',depth)
    print('Smallest certified (P/Z - (B/L)^p)/w bound in the compact cover exceeds',int(min_margin*10**12),'/ 10^12')

if __name__=='__main__':run()
