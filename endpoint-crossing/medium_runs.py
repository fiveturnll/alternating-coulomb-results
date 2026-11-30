"""Certificates for isolated same-parity runs of five through eight marks."""
from fractions import Fraction as Q
from functools import lru_cache

import isolated_gaps as iso
import triple_gaps as clusters


CAP=Q(321,200)
STEP=Q(1,800)
SIZES=tuple(range(5,9))
# Strict decimal bounds quoted in the proof note, checked before display rounding.
REPORTED_LOWER = {n: Q(k, 100_000_000)
                  for n, k in ((5,2732), (6,2131), (7,1628), (8,1375))}

# Reuse the expensive outward kernel tables across cluster sizes at one node.
iso.coefficients=lru_cache(maxsize=None)(iso.coefficients)
iso.reference=lru_cache(maxsize=None)(iso.reference)
iso.loss=lru_cache(maxsize=None)(iso.loss)


def marks(n):
    return tuple(range(0,2*n,2))


def curvature(g,n):
    raw=iso.curvature(g)-1/(g+iso.C+1)**3
    positions=marks(n)
    debit=max(sum(1/(g+iso.C+abs(x-y)-1)**3
                  for y in positions if y!=x)
              for x in positions)
    return raw+debit


def certificate(n):
    points=[iso.C+i*STEP for i in range(5)]
    values=[]
    for g in points:
        row=clusters.bound_at(g,marks(n),CAP)
        values.append(min(row))
        print('size',n,'node',g,'minimum',f'{float(min(row)):.9f}',
              'binding index',row.index(min(row)),flush=True)
    lower=min(min(values[i],values[i+1])
              -curvature(points[i],n)*STEP*STEP/8
              for i in range(len(points)-1))
    print('size',n,'four-panel lower bound',f'{float(lower):.9f}',flush=True)
    assert lower>Q(1,100000)
    if n in REPORTED_LOWER:
        assert lower > REPORTED_LOWER[n]


def run():
    for n in SIZES:
        certificate(n)


if __name__=='__main__':
    run()
