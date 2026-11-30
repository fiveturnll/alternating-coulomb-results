"""Exact certificates at p=29/10. Standard library, integer and rational arithmetic."""
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import sys

P = Q(29, 10)
S = P+1
LO, HI = Q(37, 50), Q(93, 50)
T0, A = Q(977, 5000), Q(5293, 5000)  # A includes a coercivity reserve
C2, T2 = Q(3668, 10000), Q(2617, 100000)
C4, T4 = Q(244, 10000), Q(350, 100000)
SCALE = 10**14


def iroot(n, k):
    """Largest integer r with r**k <= n, by monotone Newton iteration."""
    if n < 2:
        return n
    x = 1 << ((n.bit_length()+k-1)//k)
    while True:
        y = ((k-1)*x+n//x**(k-1))//k
        if y >= x:
            return x
        x = y


@lru_cache(maxsize=64000)
def power(x, exponent):
    """Outward rational enclosure of x**exponent, for positive rational x."""
    x, exponent = Q(x), Q(exponent)
    assert x > 0
    v = x**exponent.numerator
    k = exponent.denominator
    n = (SCALE**k*v.numerator)//v.denominator
    r = iroot(n, k)
    assert r**k <= n < (r+1)**k
    return Q(r, SCALE), Q(r+1, SCALE)


def floor(v):
    return v.numerator//v.denominator


def ceil(v):
    return -floor(-v)


def h(x):
    return (x-1)**2/x


def jlo(x):
    return power(x, -P)[0]+P*(x-1)-1


def rational_inputs():
    n = 256
    zl = sum(power(Q(k), -P)[0] for k in range(1, n+1))+power(Q(n+1), 1-P)[0]/(P-1)
    zu = sum(power(Q(k), -P)[1] for k in range(1, n+1))+power(Q(n), 1-P)[1]/(P-1)
    ll = 2*sum(Q(1, (2*k+1)*3**(2*k+1)) for k in range(12))
    lu = ll+Q(9, 8)*Q(2, 25*3**25)
    assert ll/(P*zu) > T0
    assert power(LO, P-1)[1] < ll/zu and lu/zl < power(HI*Q(2,5), P-1)[0]
    assert T0*power(2, -P)[0] > T2 and T0*power(4, -P)[0] > T4
    c = Q(417, 100)
    assert jlo(HI) > c*h(HI)
    assert T0*jlo(Q(53,50)) > A*h(Q(53,50))
    assert T0*P*(P+1) > 2*A and 2*A < 3
    a3, a5 = Q(101,1000), Q(38,1000)
    assert T0*c*power(3, 1-P)[0] > a3 and T0*c*power(5, 1-P)[0] > a5
    left = lambda k: Q((k+1)*(k-1)**2, 2*k**3)
    right = lambda k: Q((k-1)*(k+1)**2, 2*k**3)
    d = ((HI-LO)/(HI+LO))**2/4
    weight = lambda k: Q(1,k**3) + d/k**2
    # Odd decreasing sum past odd n <= one half its integral from n.
    n = 101
    cost = 1+sum(weight(k) for k in range(3,n+1,2))+Q(1,4*n*n)+d/(2*n)
    cost -= a3*weight(3)+a5*weight(5)
    assert cost < A-Q(1,2000)
    assert (1-(1-a3)*left(3))/2 > C2
    assert (1-(1-a5)*left(5)-(1-a3)*right(3))/4 > C4
    print("Constants: T > 0.1954, 0.74 < m < 0.744, shell cost < 1.0581.")


# Tick coordinates permit exact midpoints of all box, pair, and quartet intervals.
GRID = 50*4096
WEIGHTS = (1, 2, 2, 1)


@lru_cache(maxsize=None)
def jet(kind, tick):
    x = Q(tick, 8*GRID)
    lower, upper = power(x, -P)
    t, e = {'F': (T0,-A), 'G2': (T2,C2), 'G4': (T4,C4)}[kind]
    v = t*(lower+P*(x-1)-1)+e*h(x)
    d = e*(1-1/x**2)
    return floor(SCALE*v), floor(SCALE*(d+t*P*(1-upper/x))), ceil(SCALE*(d+t*P*(1-lower/x)))


def box_lower(low, high):
    centers = [4*(a+b) for a,b in zip(low,high)]
    widths = [b-a for a,b in zip(low,high)]
    f = [jet('F',c) for c in centers]
    g = [jet('G2',(x+y)//2) for x,y in zip(centers,centers[1:])]
    big = jet('G4',sum(centers)//4)
    values = sum(2*w*v[0] for w,v in zip(WEIGHTS,f))+4*sum(v[0] for v in g)+12*big[0]
    slope_cost = 0
    for i,(w,fx,width) in enumerate(zip(WEIGHTS,f,widths)):
        ds = [2*w*fx[j]+2*sum(a[j] for a in g[max(0,i-1):i+1])+3*big[j] for j in (1,2)]
        slope_cost += max(abs(ds[0]),abs(ds[1]))*width
    denom = 2*GRID
    curvature = 3*SCALE*sum(w*width**2 for w,width in zip(WEIGHTS,widths))
    return values*denom**2-slope_cost*denom-curvature


def verify_box():
    low, high = (int(LO*GRID),)*4, (int(HI*GRID),)*4
    stack = [(low, high, 0)]
    leaves = small = max_depth = 0
    while stack:
        low,high,depth = stack.pop()
        max_depth = max(max_depth,depth)
        if max(high)*50 <= 53*GRID:
            small += 1
            continue
        if box_lower(low, high) >= 0:
            leaves += 1
            continue
        widths = [b-a for a,b in zip(low,high)]
        i = max(range(4),key=widths.__getitem__)
        assert widths[i] >= 2 and widths[i]%2 == 0, (low,high)
        m = (low[i]+high[i])//2
        stack.append((low, high[:i]+(m,)+high[i+1:], depth+1))
        stack.append((low[:i]+(m,)+low[i+1:], high, depth+1))
    print(f"Continuous four-gap cover: {leaves} Taylor leaves, {small} analytic leaves; maximum depth {max_depth}.")


def force_certificate(write_lean=False):
    v = Q(70)
    c = 4+S*(S+1)*Q(33,32)**6/33**2
    assert c*power(v,4-S)[1] < 24/S
    moments = [6*v**(j-3)*((4/S-1)/(j+1)+(4/S)/(S-j-1)-Q(1,3-j))
               for j in (0,1,2)]
    height = 6*v**-4*(4/S-1)
    point = height+moments[0]+moments[1]/4
    total = moments[0]+moments[1]+moments[2]/8
    partition = [(Q(5,2),Q(11,4),Q(5,100000)),
                 (Q(11,4),Q(3),Q(75,100000)), (Q(3),Q(4),Q(1,1000)),
                 (Q(4),Q(5),Q(58,100000)), (Q(5),Q(6),Q(32,100000)),
                 (Q(6),Q(32),Q(0))]
    assert point < min(floor_ for l,r,floor_ in partition if r<=6)
    gain = sum((r-l)*floor_ for l,r,floor_ in partition if r<=6)
    assert gain > total
    leaves, families = [], []
    for lower,upper,target in partition:
        family = []
        queue = [(lower,upper)]
        count = 0
        while queue:
            a,b = queue.pop()
            # Both the mixed difference K and each repulsive summand decrease.
            kval = 1/b**2-2/(b+1)**2+1/(b+2)**2
            rep = sum(w*power(a+i,-S)[1] for i,w in enumerate((1,2,1)))
            if kval-rep >= target:
                count += 1
                upper_powers = [power(a+i,-S)[1]*SCALE for i in range(3)]
                ticks = [a*65536, b*65536, *upper_powers]
                assert all(t.denominator == 1 for t in ticks)
                family.append(tuple(int(t) for t in ticks))
            else:
                assert b-a > Q(1,2**30), (a,b)
                m = (a+b)/2
                queue.extend([(a,m),(m,b)])
        leaves.append(count)
        families.append(sorted(family))
    data = ["-- Exact dyadic endpoints and three upward-rounded powers, generated by certificate.py.",
            "namespace Subcubic", "abbrev Row := Nat × Nat × Nat × Nat × Nat"]
    for i,rows in enumerate(families):
        data.append(f"def group{i} : List Row := [")
        data.append(",\n".join("  ("+", ".join(map(str,row))+")" for row in rows)+"]")
    data.append("end Subcubic\n")
    encoded = "\n".join(data)
    path = Path(__file__).with_name("ForceData.lean")
    if write_lean:
        path.write_text(encoded, encoding="utf-8")
    assert path.read_bytes() == encoded.encode()
    print("Long-gap interval leaves:", leaves)
    print("Pointwise tail ceiling:", point, "; integrated tail ceiling:", total)
    print("Retained force integral lower bound:", gain)


if __name__ == '__main__':
    rational_inputs()
    assert sys.argv[1:] in ([], ["--write-lean"])
    force_certificate(sys.argv[1:] == ["--write-lean"])
    verify_box()
