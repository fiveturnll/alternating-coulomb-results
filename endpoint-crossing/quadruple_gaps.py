"""Certificate for four consecutive same-parity opened bonds."""
from fractions import Fraction as Q

import isolated_gaps as iso
import triple_gaps as clusters


MARKS = (0,2,4,6)
CAP = Q(323,200)
STEP = Q(1,400)


def curvature(g):
    # isolated_gaps.curvature contains the half-debit at distance two.
    # An inner member of the quadruple has two partners at distance two and
    # one at distance four, giving the largest positive second derivative.
    return (iso.curvature(g) + 1/(g+iso.C+1)**3
            + 1/(g+iso.C+3)**3)


def run():
    nodes=[iso.C+i*STEP for i in range(7)]
    values=[]
    for g in nodes:
        row=clusters.bound_at(g,MARKS,CAP)
        values.append(min(row))
        print('node',g,'minimum',f'{float(min(row)):.9f}',
              'assigned',','.join(f'{float(v):.9f}' for v in row),flush=True)
    lower=min(min(values[i],values[i+1])
              -curvature(nodes[i])*STEP*STEP/8
              for i in range(len(nodes)-1))
    print('Six curvature panels cover [8/5,323/200]; lower bound',
          f'{float(lower):.9f}',flush=True)
    assert lower>Q(1,100000)


if __name__=='__main__':
    run()
