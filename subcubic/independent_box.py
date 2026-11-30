"""Independent four-variable proof by interpolation from 16 vertices.

Uses only Python's standard library. A floating estimate for an integer tenth
root is corrected by integer comparisons before any inequality uses it.
"""
from functools import lru_cache
from fractions import Fraction as Q
from itertools import product

S = 10**12
GRID = 50*2**14
LEFT, RIGHT = 37*2**14, 93*2**14
WEIGHT = (1,2,2,1)
BITS = tuple(product((0,1),repeat=4))


@lru_cache(maxsize=None)
def local(kind, ticks):
    x = Q(ticks, 4*GRID)
    n,d = x.numerator,x.denominator
    top, bottom = S**10*d**29,n**29
    z = int(S*float(x)**(-2.9))
    while z**10*bottom>top:
        z -= 1
    while (z+1)**10*bottom<=top:
        z += 1
    assert z**10*bottom <= top < (z+1)**10*bottom
    h = (x-1)**2/x
    j = Q(z,S)+Q(29,10)*(x-1)-1
    t,c = [(Q(1954,10000),-Q(10586,10000)),
           (Q(2617,100000),Q(3668,10000)),
           (Q(35,10000),Q(244,10000))][kind]
    exact = S*(t*j+c*h)
    return exact.numerator//exact.denominator


@lru_cache(maxsize=220000)
def value(x):
    return (2*sum(w*local(0,4*v) for w,v in zip(WEIGHT,x))
            +4*sum(local(1,2*(a+b)) for a,b in zip(x,x[1:]))
            +12*local(2,sum(x)))


@lru_cache(maxsize=None)
def curvature(kind, a, b):
    # ceil of 1000*f'' upper bound. a,b are in quarter-tick units.
    l,r = Q(a,4*GRID),Q(b,4*GRID)
    t,c = [(Q(1954,10000),-Q(10586,10000)),
           (Q(2617,100000),Q(3668,10000)),
           (Q(35,10000),Q(244,10000))][kind]
    # x^(-4.9) <= max(l^-4,l^-5) on [l,r].
    upper = t*Q(1131,100)*max(l**-4,l**-5)+2*c/(r if c<0 else l)**3
    return -((-1000*upper).__floor__())


def main():
    stack = [((LEFT,)*4,(RIGHT,)*4,0)]
    leaves = small = depth_record = 0
    while stack:
        lo,hi,level = stack.pop()
        depth_record = max(level,depth_record)
        if max(hi)*50 <= 53*GRID:
            # The monotonic quotient j/h and this exact one-point test give F>=0.
            assert local(0,4*(53*GRID//50)) >= 0
            small += 1
            continue
        sizes = tuple(b-a for a,b in zip(lo,hi))
        bounds = (lo,hi)
        at_vertex = min(value(tuple(bounds[j][i] for i,j in enumerate(bits))) for bits in BITS)
        if at_vertex >= 0:
            fc = [curvature(0,4*a,4*b) for a,b in zip(lo,hi)]
            g2 = [curvature(1,2*(lo[i]+lo[i+1]),2*(hi[i]+hi[i+1])) for i in range(3)]
            g4 = curvature(2,sum(lo),sum(hi))
            # 12E: upper bound on each pure second derivative, times 4000.
            costs = [max(0,8*w*fc[i]+4*sum(g2[max(0,i-1):i+1])+3*g4)
                     for i,w in enumerate(WEIGHT)]
            if 8*4000*GRID**2*at_vertex >= S*sum(c*d*d for c,d in zip(costs,sizes)):
                leaves += 1
                continue
        # A different tie rule changes the covering tree.
        i = max(range(4), key=lambda v:(sizes[v],v))
        assert sizes[i]%2 == 0 and sizes[i] > 0
        mid = (lo[i]+hi[i])//2
        stack.append((lo,hi[:i]+(mid,)+hi[i+1:],level+1))
        stack.append((lo[:i]+(mid,)+lo[i+1:],hi,level+1))
    print(f"Independent vertex interpolation: {leaves} interpolation leaves, "
          f"{small} analytic leaves, maximum depth {depth_record}.")


if __name__ == '__main__':
    main()
