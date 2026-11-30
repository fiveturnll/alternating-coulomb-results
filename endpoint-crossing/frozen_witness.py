"""Certified obstruction to substituting frozen two-gap Coulomb energies in the shape test."""
from rational import Q, PL, PH, powers, out, crossing


def enclose(gaps, count=4096):
    assert count % 2 == 0 and min(gaps) >= 1
    n = len(gaps)
    bounds = [Q(0) for _ in range(4)]
    for i in range(n):
        s = 0
        for k in range(1, count+1):
            s += gaps[(i+k-1) % n]
            term = Q((-1)**(k+1), s)
            bounds[0] += powers(Q(s), -PH)[0]
            bounds[1] += powers(Q(s), -PL)[1]
            bounds[2] += out(term, False)
            bounds[3] += out(term, True)
        bounds[3] += out(Q(1, s+gaps[(i+count) % n]), True)
    bounds = [v/n for v in bounds]
    bounds[1] += powers(Q(count), 1-PL)[1]/(PL-1)
    return bounds


def run():
    crossing()
    a = enclose((2,1,13,1))
    x, y = enclose((2,1)), enclose((1,13))
    loc = [(u+v)/2 for u,v in zip(x,y)]
    assert 2*a[2] > 1 and 2*loc[2] > 1
    # Original shape inequality holds; the substitution fails in the same cell.
    assert powers(2*a[3],PH)[1] < 2*a[0]
    assert powers(2*loc[2],PL)[0] > 2*a[1]
    # Nor is the physical energy bounded below by its frozen two-gap average.
    assert (loc[0] - a[1])/PH > loc[3] - a[2]
    print('Cell (2,1,13,1): true shape inequality strict, frozen two-gap replacement fails;')
    print('actual energy also lies strictly below the frozen two-gap average. Rational enclosures, 4096 shells.')


if __name__ == '__main__':
    run()
