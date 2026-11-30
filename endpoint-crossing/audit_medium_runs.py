"""Independent exact checks for five- through eight-mark run certificates."""
from fractions import Fraction as Q
from random import Random

import isolated_gaps as iso
import triple_gaps as clusters
import medium_runs as runs


def allocation_check():
    checked=0
    for n in runs.SIZES:
        pattern=runs.marks(n)
        for edge2 in range(-2*clusters.RADIUS+1,
                           2*(pattern[-1]+clusters.RADIUS),2):
            active=[m for m in pattern
                    if abs(edge2-2*m)<2*clusters.RADIUS]
            used=sum(clusters.share_index(edge2,m,pattern) for m in active)
            assert used<=1024
            checked+=1
    print(checked,'run collar midpoints have total allocated share at most one')


def charge_check():
    rng=Random(58161)
    checked=0
    for size in runs.SIZES:
        pattern=runs.marks(size)
        pairs=[(x,y) for k,x in enumerate(pattern) for y in pattern[k+1:]]
        n=2*size+7
        for _ in range(50):
            gaps=[rng.choice((Q(1),Q(21,20),Q(13,10),Q(3,2),iso.C))
                  for _ in range(n-1)]
            for m in pattern:
                gaps[m]=iso.C
            delta={m:rng.choice((Q(1,4000),Q(1,1000),Q(1,400),Q(1,100)))
                   for m in pattern}
            def charge(opened):
                sites=[Q(0)]
                for k,g in enumerate(gaps):
                    sites.append(sites[-1]+g+(delta[k] if k in opened else 0))
                return sum(Q((-1)**(j-i),sites[j]-sites[i])
                           for i in range(n) for j in range(i+1,n))
            base=charge(())
            actual=charge(pattern)-base
            singles=sum(charge((m,))-base for m in pattern)
            debit=sum(clusters.debit(iso.C+delta[i],iso.C+delta[j],j-i)
                      for i,j in pairs)
            assert actual>=singles-debit
            checked+=1
    print(checked,'exact finite-chain multi-openings satisfy the pairwise debit')


def endpoints():
    for n in runs.SIZES:
        row=clusters.bound_at(runs.CAP,runs.marks(n),runs.CAP)
        assert min(row)>Q(1,100000)
    print('all four endpoint certificates exceed 1/100000')


if __name__=='__main__':
    allocation_check()
    charge_check()
    endpoints()
