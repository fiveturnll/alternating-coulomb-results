"""Direct coordinate comparisons, independent of periodic extrapolation and max recursion."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import cycle, islice
from random import Random

from rational import PL,PH,UNIT,powers


@lru_cache(maxsize=None)
def inverse_bounds(r):
    q=powers(Q(r,100),-PH)[0]
    return (q*UNIT).__floor__()


@lru_cache(maxsize=None)
def signed_bounds(r,sgn):
    return (Q(sgn*100*UNIT,r)).__floor__()


def energy(gaps,margin):
    # Coordinates are integer hundredths. Bound p times the claimed excess from below.
    x=[0]
    for g in gaps:x.append(x[-1]+g)
    n=len(x)
    rep=coul=0
    for i in range(n):
        for j in range(i+1,n):
            d=x[j]-x[i]
            rep+=inverse_bounds(d)
            coul+=signed_bounds(d,(-1)**(j-i))
    half=Q(n,2)
    slope=half+Q(coul,UNIT)-margin
    return Q(rep,UNIT)-half+min(PL*slope,PH*slope)


def cross(left,right,g):
    c=Q(8,5)
    p0=Q(179,64)
    result=Q(0)
    for i,S in enumerate(left):
        for j,T in enumerate(right):
            x=S+T
            co=(-1)**(i+j)*(1/(c+x)-1/(g+x))
            rep=(powers(c+x,-p0)[1]-powers(g+x,-p0)[0])/p0
            result+=co-rep
    return result


def coordinates(gaps):
    p=[Q(0)]
    for g in gaps:p.append(p[-1]+Q(g,100))
    return p


def main():
    rng=Random(300112)
    total=0
    for n in (3,4,6,9,16,24,63,80,191,192,384,385,386,511):
        for mode in range(3):
            if mode==0:g=list(islice(cycle((100,160)),n-1))
            elif mode==1:g=[rng.randrange(100,161) for _ in range(n-1)]
            else:g=[int(round(139+20*((-1)**i)/(1+min(i,n-2-i)/5))) for i in range(n-1)]
            assert energy(g,Q(1,125 if n%2 else 160))>0
            total+=1
    for _ in range(10):
        g=[]
        for length in (7,1,2,4,3,9,2,1,6):
            if g:g.append(rng.choice([20000,21001,40000]))
            g.extend(rng.randrange(100,161) for _ in range(length-1))
        assert energy(g,Q(0))>0
        total+=1
    bridges=0
    for gap in (Q(161,100),Q(19,10),Q(3),Q(16),Q(201),Q(2000)):
        for _ in range(3):
            l=coordinates([rng.randrange(130,151) for _ in range(11)]
                          +[rng.choice([100,450,2330]) for _ in range(9)])
            r=coordinates([rng.randrange(130,151) for _ in range(11)]
                          +[rng.choice([105,180,230,3333]) for _ in range(11)])
            required=(gap-Q(8,5))/1000 if gap<2 else Q(1,1000)
            assert cross(l,r,gap)>=required
            bridges+=1
    print('Original-coordinate interval audit:',total,'open energies and',bridges,'long-gap moves.')


if __name__=='__main__':
    main()
