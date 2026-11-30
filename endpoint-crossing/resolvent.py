"""Exact finite examples of the periodized exponential kernel identities.

The universal argument is in RESEARCH.md.  All edge weights below are rational;
they correspond to strictly positive gaps through b_i = exp(-t x_i).
"""
from fractions import Fraction as Q
from itertools import product
from math import prod


def matvec(matrix, vector):
    return [sum(a * b for a, b in zip(row, vector)) for row in matrix]


def check(edges):
    n = len(edges)
    circuit = prod(edges)
    m = []
    q = [[Q(0) for _ in edges] for _ in edges]
    k = []
    for i, b in enumerate(edges):
        following = (i + 1) % n
        inv = 1 / (1 - b*b)
        k.append(b * inv)
        q[i][i] += b*b * inv
        q[following][following] += inv
        q[i][following] -= b * inv
        q[following][i] -= b * inv
        row = []
        for j in range(n):
            forward = prod((edges[(i + r) % n] for r in range((j - i) % n)), start=Q(1))
            row.append((forward + circuit / forward) / (1 - circuit))
        m.append(row)
    for j in range(n):
        assert matvec(q, [row[j] for row in m]) == [int(i == j) for i in range(n)]
    ones = [1] * n
    signs = [(-1)**i for i in range(n)]
    w = matvec(q, ones)
    signed_q = [[a * signs[i] * signs[j] for j, a in enumerate(row)] for i, row in enumerate(q)]
    tau = matvec(signed_q, ones)
    f, g = [1/v for v in tau], [1/v for v in w]
    for i, b in enumerate(edges):
        a = edges[i-1]
        assert w[i] == (1-a*b)/((1+a)*(1+b))
        assert tau[i] == (1-a*b)/((1-a)*(1-b))
    variance = sum(m[i][j]*(w[i]-w[j])**2/(w[i]*w[j]) for i in range(n) for j in range(n))
    assert 2 * (sum(g) - sum(matvec(m, ones))) == variance >= 0
    energy = sum(a * b for a, b in zip(signs, matvec(m, signs)))
    residual = [a-1 for a in matvec(signed_q, f)]
    sr = [a*b for a,b in zip(signs, residual)]
    remainder = sum(a*b for a,b in zip(sr, matvec(m, sr)))
    local = sum(v*(f[i]-f[(i+1)%n])**2 for i,v in enumerate(k))
    assert energy - sum(f) == local + remainder
    assert min(local, remainder) >= 0
    assert (local == 0) == all(edges[i] == edges[(i+2)%n] for i in range(n))


if __name__ == '__main__':
    values = (Q(1,9), Q(2,5), Q(7,8))
    count = 0
    for n in (2,4,6):
        for weights in product(values, repeat=n):
            check(weights)
            count += 1
    check((Q(999,1000), Q(2,999), Q(4,9), Q(7,12))*2)
    print('Exact inverse, unsigned variance and signed identity:', count+1, 'cells, periods 2, 4, 6, 8.')
