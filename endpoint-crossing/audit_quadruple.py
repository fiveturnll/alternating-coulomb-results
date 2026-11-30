"""Independent arithmetic checks for the four-opening certificate."""
from fractions import Fraction as Q
from random import Random

import isolated_gaps as iso
import triple_gaps as clusters
import quadruple_gaps as quad


def allocation_check():
    checked=0
    for edge2 in range(-2*clusters.RADIUS+1,
                       2*(quad.MARKS[-1]+clusters.RADIUS),2):
        active=[m for m in quad.MARKS
                if abs(edge2-2*m)<2*clusters.RADIUS]
        used=sum(clusters.share_index(edge2,m,quad.MARKS) for m in active)
        assert used<=1024
        checked+=1
    print(checked,'quadruple collar midpoints have total allocated share at most one')


def charge_cluster_check():
    rng=Random(411615)
    checked=0
    pairs=[(x,y) for k,x in enumerate(quad.MARKS)
           for y in quad.MARKS[k+1:]]
    for n in (10,13,19,31):
        for _ in range(70):
            gaps=[rng.choice((Q(1),Q(21,20),Q(7,5),iso.C))
                  for _ in range(n-1)]
            for m in quad.MARKS:
                gaps[m]=iso.C
            delta={m:rng.choice((Q(1,2000),Q(1,400),Q(1,100),Q(3,200)))
                   for m in quad.MARKS}
            def charge(opened):
                sites=[Q(0)]
                for k,g in enumerate(gaps):
                    sites.append(sites[-1]+g+(delta[k] if k in opened else 0))
                return sum(Q((-1)**(j-i),sites[j]-sites[i])
                           for i in range(n) for j in range(i+1,n))
            base=charge(())
            actual=charge(quad.MARKS)-base
            singles=sum(charge((m,))-base for m in quad.MARKS)
            debit=sum(clusters.debit(iso.C+delta[i],iso.C+delta[j],j-i)
                      for i,j in pairs)
            assert actual>=singles-debit
            checked+=1
    print(checked,'exact finite-chain quadruple openings satisfy the pairwise debit')


def endpoint_recompute():
    row=clusters.bound_at(quad.CAP,quad.MARKS,quad.CAP)
    assert min(row)>Q(1,50000)
    print('endpoint assigned lower bounds exceed 1/50000')


if __name__=='__main__':
    allocation_check()
    charge_cluster_check()
    endpoint_recompute()
