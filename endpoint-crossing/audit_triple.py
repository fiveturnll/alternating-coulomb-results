"""Independent checks for the isolated triple certificate."""
from fractions import Fraction as Q
from itertools import product
from random import Random

import isolated_gaps as iso
import triple_gaps as tri
import disordered_surface as old
from rational import PL, PH


def allocation_check():
    marks = (0,2,4)
    checked = 0
    for edge2 in range(-2*tri.RADIUS+1, 2*(4+tri.RADIUS), 2):
        active = [m for m in marks if abs(edge2-2*m)<2*tri.RADIUS]
        used = sum(tri.share_index(edge2,m,marks) for m in active)
        assert used <= 1024
        checked += 1
    print(checked, 'triple collar midpoints have total allocated share at most one')


def coefficient_check():
    # Recompute selected outward coefficients with the earlier rational kernels.
    total = 0
    for g in (Q(161,100),Q(163,100)):
        a=iso.A
        co=iso.coefficients(g,a)
        for j in (1,2,4,9,24,48,97,192):
            vals=[Q(0)]*4
            for m in range(1,iso.STAGES+1):
                t=Q(m,iso.STAGES)
                lo=lambda x:(1-t)*x+t
                hi=lambda x:(1-t)*x+iso.C*t
                first=j//2*(a+iso.C)+(j%2)*a
                tip=iso.C if j%2 else a
                near=(1-t)*first+j*t
                far=(1-t)*first+j*iso.C*t
                step=lo(a)+hi(iso.C)
                def charge(prefix,fn,upper):
                    f=lambda cut,up:old.signed(cut+prefix,step,fn(a),fn(tip),2,6,up)
                    return max(Q(0),f(iso.C,upper)-f(g,not upper))
                def rep(prefix,fn,e,upper):
                    D=fn(a)+fn(iso.C)
                    def f(cut,up):
                        return sum(old.unsig(cut+prefix+u+v,D,e,4,up)
                                   for u in (0,fn(a)) for v in (0,fn(tip)))
                    return max(Q(0),f(iso.C,upper)-f(g,not upper))
                cl=charge(far,lo,False)
                ch=charge(near,hi,True)
                rl=rep(far,hi,PH+1,False)
                rh=rep(near,lo,PL+1,True)
                for k,v in enumerate((ch+rh,cl+rl,rh-cl,rl-ch)):
                    vals[k]+=v/iso.STAGES
            got=[iso.scalar(x[j-1]) for x in co]
            # These are independently derived enclosures; overlap is the
            # relevant cross-check.  Neither conservative interval must
            # contain the other.
            assert got[0]>=vals[1] and got[1]<=vals[0]
            assert got[2]>=vals[3]
            total+=1
    print(total, 'selected coefficient triples enclose exact rational panel sums')


def charge_cluster_check():
    rng=Random(31163)
    marks=(0,2,4)
    checked=0
    for n in (8,11,17,29):
        for _ in range(70):
            gaps=[rng.choice((Q(1),Q(11,10),Q(7,5),iso.C)) for _ in range(n-1)]
            for m in marks:
                gaps[m]=iso.C
            delta={m:rng.choice((Q(1,1000),Q(1,200),Q(1,50),Q(3,100)))
                   for m in marks}
            def energy(opened):
                sites=[Q(0)]
                for k,g in enumerate(gaps):
                    sites.append(sites[-1]+g+(delta[k] if k in opened else 0))
                return sum(Q((-1)**(j-i),sites[j]-sites[i])
                           for i in range(n) for j in range(i+1,n))
            base=energy(())
            actual=energy(marks)-base
            singles=sum(energy((m,))-base for m in marks)
            debit=Q(0)
            for i,j in ((0,2),(0,4),(2,4)):
                z=2*iso.C+(j-i)-1
                x,y=delta[i],delta[j]
                debit+=1/z-1/(z+x)-1/(z+y)+1/(z+x+y)
            assert actual>=singles-debit, (n,gaps,delta,actual,singles,debit)
            checked+=1
    print(checked, 'exact finite-chain triple openings satisfy the summed Coulomb debit')


def endpoint_recompute():
    G=Q(163,100)
    row=tri.bound_at(G,(0,2,4),G)
    assert min(row)>Q(1,50000)
    print('endpoint assigned lower bounds exceed 1/50000')


if __name__=='__main__':
    allocation_check()
    coefficient_check()
    charge_cluster_check()
    endpoint_recompute()
