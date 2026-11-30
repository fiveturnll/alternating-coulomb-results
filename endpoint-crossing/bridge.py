"""Local closing of a gap with eleven controlled neighboring bonds on either side."""
from functools import lru_cache

from rational import Q, powers, out


P = Q(179, 64)
CAP = Q(8, 5)
LOW, HIGH = Q(13, 10), Q(3, 2)
PAIRS = 6
BONDS = 2 * PAIRS - 1
TERMS = 128


@lru_cache(maxsize=None)
def charge(gap, exponent):
    total = Q(0)
    for j in range(2*PAIRS-1):
        x = gap + j*(LOW+HIGH)
        count = min(j+1, 2*PAIRS-1-j)
        total += count*(x**-exponent-2*(x+LOW)**-exponent+(x+2*LOW)**-exponent)
    return total


@lru_cache(maxsize=None)
def repulsion(gap, exponent):
    lo = hi = Q(0)
    for k in range(TERMS+1):
        distance = gap+k+(LOW-1)*min(k,BONDS)
        a,b = powers(distance,-exponent)
        lo += (k+1)*a
        hi += (k+1)*b
    shift = gap+BONDS*(LOW-1)
    assert shift>1 and (exponent-1)*TERMS+exponent>=shift
    def tail(start, upper):
        x = start+shift
        a = powers(x,2-exponent)[int(upper)]/(exponent-2)
        b = (1-shift)*powers(x,1-exponent)[int(not upper)]/(exponent-1)
        return a+b
    return lo+tail(TERMS+1,False), hi+tail(TERMS,True)


def cover(interval, bound, target):
    stack=[(*interval,0)]
    count=depth=0
    smallest=None
    while stack:
        a,b,k=stack.pop()
        val=bound(a,b)
        if val>=target:
            count+=1
            depth=max(depth,k)
            smallest=val if smallest is None else min(val,smallest)
            continue
        assert k<24,(a,b,float(val))
        mid=(a+b)/2
        stack.extend([(a,mid,k+1),(mid,b,k+1)])
    return count,depth,out(smallest,False)


def run():
    start = charge(CAP,1) - repulsion(CAP,P)[1]/P
    def force(a,b):
        return charge(b,2)-repulsion(a,P+1)[1]
    def difference(a,b):
        return start-charge(a,1)+repulsion(b,P)[0]/P
    force_cert=cover((CAP,Q(2)), force, Q(1,1000))
    medium=cover((Q(2),Q(48)), difference, Q(1,1000))
    tail=start-charge(Q(48),1)
    assert tail>Q(1,1000)
    assert start>Q(3,250)
    print('Gap reduction with 11 bonds on each side in [13/10,3/2]:')
    print('force on [8/5,2] >= 1/1000;',force_cert[:2],'cells and depth')
    print('energy gain on [2,48] >= 1/1000;',medium[:2],'cells and depth')
    print('gain on [48,infinity) > 1/1000; cross energy at closure < -3/250.')


if __name__=='__main__':
    run()
