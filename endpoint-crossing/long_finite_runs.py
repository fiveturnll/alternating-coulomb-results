"""Uniform certificates for isolated same-parity runs of 9 through 24 marks."""
from fractions import Fraction as Q
from functools import lru_cache

import isolated_gaps as iso
import triple_gaps as clusters


CAP=Q(641,400)
STEP=Q(1,1600)
SIZES=tuple(range(9,25))

iso.coefficients=lru_cache(maxsize=None)(iso.coefficients)
iso.reference=lru_cache(maxsize=None)(iso.reference)
iso.loss=lru_cache(maxsize=None)(iso.loss)


def marks(n):
    return tuple(range(0,2*n,2))


def curvature(g,n):
    raw=iso.curvature(g)-1/(g+iso.C+1)**3
    p=marks(n)
    debit=max(sum(1/(g+iso.C+abs(x-y)-1)**3 for y in p if y!=x)
              for x in p)
    return raw+debit


def certificate(n):
    points=[iso.C+i*STEP for i in range(5)]
    values=[]
    for g in points:
        row=clusters.bound_at(g,marks(n),CAP)
        values.append(min(row))
    lower=min(min(values[i],values[i+1])
              -curvature(points[i],n)*STEP*STEP/8
              for i in range(4))
    print('size',n,'nodes',','.join(f'{float(v):.9f}' for v in values),
          'lower',f'{float(lower):.9f}',flush=True)
    assert lower>Q(1,100000)
    if n == 24:
        assert lower > Q(1083, 100_000_000)


def run():
    for n in SIZES:
        certificate(n)


if __name__=='__main__':
    run()
