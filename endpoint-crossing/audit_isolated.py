"""Independent rational kernel, allocation, and coordinate checks for ISOLATED.md."""
from fractions import Fraction as Q
from itertools import product
from random import Random

import disordered_surface as old
import isolated_gaps as proof
from opening_intervals import I, signed, unsigned
from rational import PL, PH, LL, LU, powers, crossing

C = Q(8,5)


def check_kernel():
    rng = Random(23831)
    total = 0
    for k in range(60):
        d = Q(rng.randrange(16,230),10)
        step = Q(rng.randrange(20,33),10)
        u,v = [Q(rng.randrange(10,17),10) for _ in range(2)]
        e = (PL,PH+1,PL+2)[k%3]
        K = (3,4,6,10)[k%4]
        for s in (1,2):
            q = signed(I(d),I(step),I(u),I(v),s,K)
            assert proof.scalar(q.lo)<=old.signed(d,step,u,v,s,K,False)
            assert proof.scalar(q.hi)>=old.signed(d,step,u,v,s,K,True)
            total += 1
        z = unsigned(I(d),I(step),e,K)
        assert proof.scalar(z.lo)<=old.unsig(d,step,e,K,False)
        assert proof.scalar(z.hi)>=old.unsig(d,step,e,K,True)
        total += 1
    print(total,'array-vs-rational positive and signed kernel enclosures')


def check_coefficients():
    a,g = Q(6,5),Q(7,4)
    co = proof.coefficients(g,a)
    for j in (1,2,5,14,27):
        bounds = [Q(0)]*3
        for m in range(1,proof.STAGES+1):
            t = Q(m,proof.STAGES)
            lo = lambda v:(1-t)*v+t
            hi = lambda v:(1-t)*v+C*t
            first = j//2*(a+C)+(j%2)*a
            tip = C if j%2 else a
            near,far = (1-t)*first+j*t,(1-t)*first+j*C*t
            def ch(x,fn,upper):
                f = lambda z,up:old.signed(z+x,lo(a)+hi(C),fn(a),fn(tip),2,6,up)
                return max(0,f(C,upper)-f(g,not upper))
            def rp(x,fn,e,upper):
                def f(z,up):
                    return sum(old.unsig(z+x+v+w,fn(a)+fn(C),e,4,up)
                               for v in (0,fn(a)) for w in (0,fn(tip)))
                return max(0,f(C,upper)-f(g,not upper))
            cl,chigh = ch(far,lo,False),ch(near,hi,True)
            rl,rh = rp(far,hi,PH+1,False),rp(near,lo,PL+1,True)
            for k,v in enumerate((chigh+rh,cl+rl,rh-cl)):
                bounds[k] += v/proof.STAGES
        tested = [proof.scalar(col[j-1]) for col in co]
        assert tested[0]>=bounds[0] and tested[1]<=bounds[1] and tested[2]>=bounds[2]
    print('Five integrated coefficient triples, 32 exact rational panels each')


def check_allocation():
    RAD = proof.HDEPTH
    def units(z,cuts):
        cov = [i for i in cuts if abs(2*i-z)<2*RAD]
        assert 1<=len(cov)<=2
        if len(cov)==1: return 32
        x,y = [3+abs(2*i-z) for i in cov]
        return 32*x*x//(x*x+y*y)+32*y*y//(x*x+y*y)
    for d in range(1,2*RAD):
        for z in range(-2*RAD+1,2*(d+RAD),2):
            assert units(z,[0,d])<=32
    print('Every overlapping collar midpoint in both directions has total payment at most one')


def check_taylor_grid():
    rng = Random(69037)
    bins,mat,_=proof.geometry()
    bins = list(bins)+[(C,C)]
    cases = 0
    for _ in range(90):
        i,j=[rng.choice([len(bins)-1,rng.randrange(len(bins)-1)]) for _ in range(2)]
        for t in (Q(0),Q(1,2),Q(1)):
            x=bins[i][0]*(1-t)+bins[i][1]*t
            y=bins[j][1]*(1-t)+bins[j][0]*t
            # Independent rational midpoint jet on the tiny log(2) interval.
            pieces=[old.one_dim(x,x,0),old.one_dim(y,y,0),old.one_dim((x+y)/2,(x+y)/2,1)]
            v=(pieces[0]+pieces[1])/2+pieces[2]
            actual=max(0,v)/(2*LU)
            assert Q(int(mat[i,j]),proof.SCALE)<=actual
            cases+=1
    print(cases,'independent rational point energies above their charged bin bounds')


def check_mixed_openings():
    rng=Random(733)
    cases=0
    for n in (5,8,12,17,24):
        for k in range(1,min(11,n-2)):
            for _ in range(3):
                i=rng.randrange(n-k-1)
                j=i+k
                gaps=[rng.choice((Q(1),Q(11,10),Q(3,2),Q(2),Q(9),Q(53))) for _ in range(n-1)]
                gaps[i]=gaps[j]=C
                ds=rng.choice((Q(1,100),Q(2,5),Q(9),Q(115)))
                dt=rng.choice((Q(1,50),Q(1,4),Q(6),Q(37)))
                points=[Q(0)]
                for gap in gaps: points.append(points[-1]+gap)
                def mixed(z):return 1/z-1/(z+ds)-1/(z+dt)+1/(z+ds+dt)
                v=sum((-1)**(v-u)*mixed(points[v]-points[u])
                      for u in range(i+1) for v in range(j+1,n))
                if k%2: assert v>=0
                else: assert v>=-mixed(2*C+k-1)
                cases+=1
    print(cases,'exact arbitrary-background Coulomb mixed differences obey the parity and debit bounds')


def coordinates():
    a=Q(6,5)
    g=Q(17,10)
    s=(0,a,a+C,2*a+C)
    def finite_enclosure():
        cl=Q(0)
        rl=rh=Q(0)
        for i,j in product(range(4),repeat=2):
            x,y=C+s[i]+s[j],g+s[i]+s[j]
            cl+=(-1)**(i+j)*(1/x-1/y)
            rl+=(powers(x,-PH)[0]-powers(y,-PH)[1])/PH
            rh+=(powers(x,-PL)[1]-powers(y,-PL)[0])/PL
        return cl-rh,cl-rl
    def infinite_enclosure():
        step=a+C
        def co(d,upper):
            return old.signed(d,step,a,a,1,64,upper)
        def re(d,p,upper):
            return sum(n*old.unsig(d+i*a,step,p,48,upper) for i,n in ((0,1),(1,2),(2,1)))
        low=co(C,False)-co(g,True)-(re(C,PL,True)-re(g,PL,False))/PL
        high=co(C,True)-co(g,False)-(re(C,PH,False)-re(g,PH,True))/PH
        return low,high
    for tag,box,target in [('8 particles',finite_enclosure(),Q(-1,2500)),
                           ('two infinite period-two ends',infinite_enclosure(),Q(-1,4000))]:
        low,high=box
        assert low<=high<target
        print(tag,'uncompensated U(17/10)-U(8/5) bounded above by',target)
    # Absolute energy at the finite witness, independently of the opening comparison.
    points=[Q(0)]
    for gap in (a,C,a,g,a,C,a):
        points.append(points[-1]+gap)
    lower=4*(1-1/PL)
    for i,x in enumerate(points):
        for j in range(i+1,len(points)):
            v=points[j]-x
            lower+=powers(v,-PH)[0]/PH+(-1)**(j-i)/v
    assert lower>Q(1,100)
    print('8-particle witness still lies more than 1/100 above the crystal benchmark')


if __name__=='__main__':
    crossing()
    check_kernel()
    check_coefficients()
    check_allocation()
    check_taylor_grid()
    check_mixed_openings()
    coordinates()
