"""Endpoint coercivity for arbitrary even periods when the physical gaps are at most 8d_p/5."""
from functools import lru_cache
from rational import Q,PL,PH,LL,LU,powers,crossing,zeta_bounds,up
LO,HI=Q(18,25),Q(231,200)
T,A,T2,C2=Q(19854,100000),Q(104945,100000),Q(2852,100000),Q(3717,10000)
RES=Q(1,10000)
SMALL=Q(1006,1000)
def h(x):return (x-1)**2/x
def jet(x,kind):
    t,c=[(T,-A),(T2,C2)][kind]
    lo,hi=powers(x,-PL)
    return (t*(lo+PL*(x-1)-1)+c*h(x),
            c*(1-x**-2)+t*PL*(1-hi/x),
            c*(1-x**-2)+t*PL*(1-lo/x))
jet=lru_cache(maxsize=None)(jet)

def run():
    crossing();zu=powers(2*LU,PH)[1]/2
    assert 1/(2*LU)>LO and Q(8,5)/(2*LL)<HI
    assert LL/(PH*zu)>T and T*powers(Q(2),-PH)[0]>T2
    c=Q(4898,1000);alpha={3:Q(1347,10000),5:Q(536,10000)}
    assert powers(HI,-PL)[0]-1+PL*(HI-1)>c*h(HI)
    for k,ak in alpha.items():assert T*c*powers(Q(k),1-PH)[0]>ak
    d=((HI-LO)/(HI+LO))**2/4;n=201
    w=lambda k:Q(1,k**3)+d/k**2
    cost=1+sum(w(k) for k in range(3,n+1,2))+Q(1,4*n*n)+d/(2*n)-sum(w(k)*v for k,v in alpha.items())
    assert cost<A-RES
    assert (1-(1-alpha[3])*Q(8,27))/2>C2
    assert T*PL*(PL+1)>2*A and 2*A<3 and jet(SMALL,0)[0]>0
    stack=[((LO,HI),(LO,HI),0)];counts=[0,0];depth=0
    while stack:
        (a,b),(c,d),k=stack.pop();depth=max(depth,k)
        if max(b,d)<=SMALL:
            counts[0]+=1;continue
        x,y=(a+b)/2,(c+d)/2
        s,t=(b-a)/2,(d-c)/2
        f,g,j=jet(x,0),jet(y,0),jet((x+y)/2,1)
        total=(f[0]+g[0])/2+j[0]
        loss=sum(rad*max(abs(v[i]+j[i]) for i in (1,2))/2 for rad,v in [(s,f),(t,g)])+3*(s*s+t*t)/4
        if total>=loss:
            counts[1]+=1;continue
        assert k<40
        if s>=t: stack.extend([((a,x),(c,d),k+1),((x,b),(c,d),k+1)])
        else:stack.extend([((a,b),(c,y),k+1),((a,b),(y,d),k+1)])
    print('Uniform small-gap endpoint bound: physical cap 8/5 of dimer optimum; compact cover',counts,'max depth',depth)
    print('Odd shell cost <',up(cost*10**8),'/10^8, coercive reserve >=1/10000')
if __name__=='__main__':run()
