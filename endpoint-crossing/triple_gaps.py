"""Certificate for an isolated triple of same-parity opened bonds.

The marked bond indices are 0, 2 and 4.  Their lengths range independently
over (8/5, 163/100].  The outward kernels and integer local-energy matrix are
imported from isolated_gaps.py.
"""
from fractions import Fraction as Q
from math import ceil
import sys

import numpy as np

import isolated_gaps as iso


UNIT = iso.SCALE
RADIUS = iso.HDEPTH


def share_index(edge2, center, marks):
    """Down-rounded share, at scale 1024, for mark center at doubled midpoint."""
    active = [m for m in marks if abs(edge2 - 2*m) < 2*RADIUS]
    weights = [Q(1, (3 + abs(edge2 - 2*m))**2) for m in active]
    total = sum(weights)
    return (1024 * weights[active.index(center)] / total).__floor__()


def one_side(gains, fixed_gain, suffix, marks, center, direction):
    """Maximum score on one side of center with every other marked bond fixed."""
    _, H, end = iso.geometry()
    shares = [H*k//1024 for k in range(1025)]
    end_shares = [m[-1] for m in shares]
    known = {direction*(m-center) for m in marks if direction*(m-center) > 0}
    state = None
    for j in range(1, RADIUS+1):
        edge2 = 2*center + direction*(2*j-1)
        ratio = share_index(edge2, center, marks)
        cost = shares[ratio]
        if j == 1:
            state = -end_shares[ratio] + gains[j]
        elif j-1 in known:
            state = state[-1] - cost[-1] + gains[j]
        else:
            state = np.max(state[:, None]-cost, axis=0) + gains[j]
    score = Q(int(np.max(state)), UNIT) + suffix[RADIUS]
    for d in known:
        if d > RADIUS and d <= iso.J:
            score += fixed_gain[d] - suffix[d-1] + suffix[d]
    return score


def debit(g, other, distance):
    z = 2*iso.C + distance - 1
    dc = g-iso.C
    de = other-iso.C
    return 1/z - 1/(z+dc) - 1/(z+de) + 1/(z+dc+de)


def bound_at(g, marks, G):
    """Lower bound assigned to each mark, returned in mark order."""
    bins, _, _ = iso.geometry()
    a = iso.A if g <= 3 else Q(11,10)
    co = iso.coefficients(g, a)
    base, tail = iso.reference(g, a), iso.loss(g, a)
    top = [Q(0)]*(iso.J+1)
    fixed = [Q(0)]*(iso.J+1)
    gains = [None]
    for j, row in enumerate(zip(*co), 1):
        high, low, even = map(iso.scalar, row)
        if j % 2:
            top[j] = max(0, (a-1)*high, (a-iso.C)*low)
            fixed[j] = (a-iso.C)*low
        else:
            top[j] = max(0, (iso.C-1)*even)
        if j <= RADIUS:
            gains.append(np.append(iso.upper_gains(j, row, a, bins),
                                   ceil(UNIT*fixed[j])))
    suffix = [Q(0)]*(iso.J+1)
    for j in range(iso.J, 0, -1):
        suffix[j-1] = suffix[j] + top[j]
    result = []
    for center in marks:
        score = one_side(gains, fixed, suffix, marks, center, -1)
        score += one_side(gains, fixed, suffix, marks, center, +1)
        pair_pay = sum(debit(g, G, abs(center-m))/2 for m in marks if m != center)
        result.append(base-score-tail-pair_pay)
    return result


def curvature(g):
    # isolated_gaps.curvature already contains one distance-two half-debit.
    # The central mark has two such debits, which is the largest second
    # derivative among the three assigned lower bounds.
    return iso.curvature(g) + 1/(g+iso.C+1)**3


def run():
    marks = (0, 2, 4)
    G = Q(163,100)
    step = Q(1,200)
    nodes = [iso.C+i*step for i in range(7)]
    values = []
    for g in nodes:
        row = bound_at(g, marks, G)
        values.append(min(row))
        print('node', g, 'minimum', f'{float(min(row)):.9f}',
              'assigned', ','.join(f'{float(v):.9f}' for v in row),
              flush=True)
    lower = min(min(values[i],values[i+1])
                -curvature(nodes[i])*step*step/8
                for i in range(len(nodes)-1))
    print('Six curvature panels cover [8/5,163/100]; lower bound',
          f'{float(lower):.9f}', flush=True)
    assert lower > Q(1,100000)


if __name__ == '__main__':
    run()
