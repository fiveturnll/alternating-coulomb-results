"""Check allocations, compare against direct Coulomb sums and replay five endpoints."""
from fractions import Fraction as Q
from random import Random

import isolated_gaps as iso
import triple_gaps as clusters
import long_finite_runs as runs


def allocation_check():
    checked=0
    for n in runs.SIZES:
        p=runs.marks(n)
        for edge2 in range(-2*clusters.RADIUS+1,
                           2*(p[-1]+clusters.RADIUS),2):
            active=[m for m in p if abs(edge2-2*m)<2*clusters.RADIUS]
            assert sum(clusters.share_index(edge2,m,p) for m in active)<=1024
            checked+=1
    print(checked,'long-run collar midpoints have total share at most one')


def charge_check():
    rng=Random(92416025)
    checked=0
    for size in runs.SIZES:
        p=runs.marks(size)
        pairs=[(x,y) for k,x in enumerate(p) for y in p[k+1:]]
        n=2*size+5
        for _ in range(8):
            gaps=[rng.choice((Q(1),Q(11,10),Q(7,5),iso.C))
                  for _ in range(n-1)]
            for m in p:
                gaps[m]=iso.C
            delta={m:rng.choice((Q(1,8000),Q(1,3200),Q(1,1600),Q(1,800)))
                   for m in p}
            def charge(opened):
                sites=[Q(0)]
                for k,g in enumerate(gaps):
                    sites.append(sites[-1]+g+(delta[k] if k in opened else 0))
                return sum(Q((-1)**(j-i),sites[j]-sites[i])
                           for i in range(n) for j in range(i+1,n))
            base=charge(())
            actual=charge(p)-base
            singles=sum(charge((m,))-base for m in p)
            debit=sum(clusters.debit(iso.C+delta[i],iso.C+delta[j],j-i)
                      for i,j in pairs)
            assert actual>=singles-debit
            checked+=1
    print(checked,'exact long-run openings satisfy the pairwise debit')


def endpoints():
    for n in (9,12,16,20,24):
        row=clusters.bound_at(runs.CAP,runs.marks(n),runs.CAP)
        assert min(row)>Q(1,100000)
    print('five endpoint sizes exceed 1/100000 on replay with the original bound_at')


if __name__=='__main__':
    allocation_check()
    charge_check()
    endpoints()
