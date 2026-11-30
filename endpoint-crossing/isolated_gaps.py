"""Outward certificate for the disordered opening and pair estimates in ISOLATED.md."""
from functools import lru_cache
from fractions import Fraction as Q
from math import ceil
import sys

import numpy as np

from opening_intervals import I, invpow, unsigned, signed, platform_check
from rational import PL, PH, LL, LU

C = Q(8,5)
A = Q(6,5)
J, L, HDEPTH, STAGES, BINS = 192, 256, 48, 32, 300
SCALE = 10**12


def scalar(x):
    return Q.from_float(float(x))


def pair_of_nodes(g):
    # Index 0 is the clamped length and index 1 the opened length.
    x,y = I(C),I(g)
    return I(np.array([x.lo,y.lo])[:,None,None], np.array([x.hi,y.hi])[:,None,None])


def difference(pair, infinite):
    return pair.take(0) if infinite else pair.take(0)-pair.take(1)


def nonnegative(x):
    return I(np.maximum(0,x.lo),np.maximum(0,x.hi))


def coefficients(g, a):
    inf = g is None
    gap = I(C) if inf else pair_of_nodes(g)
    if inf:
        gap = I(np.array([gap.lo])[:,None,None],np.array([gap.hi])[:,None,None])
    j = I(np.arange(1,J+1)[:,None])
    odd = np.arange(1,J+1)[:,None] % 2
    pair = I(np.arange(1,J+1)[:,None]//2)
    t = I(np.arange(1,STAGES+1)[None,:])/STAGES
    lo = lambda x: (1-t)*x+t
    hi = lambda x: (1-t)*x+I(C)*t
    tip = I(np.where(odd,I(C).lo,I(a).lo),np.where(odd,I(C).hi,I(a).hi))
    prefix = pair*I(a+C)+I(odd)*I(a)
    near = gap+(1-t)*prefix+j*t
    far = gap+(1-t)*prefix+j*I(C)*t
    step = lo(I(a))+hi(I(C))
    def cou(dist, fn):
        return nonnegative(difference(signed(dist,step,fn(I(a)),fn(tip),2,6),inf))
    def rep(dist,fn,e):
        d = fn(I(a))+fn(I(C))
        u,v = fn(I(a)),fn(tip)
        return nonnegative(difference(unsigned(dist,d,e,4)+unsigned(dist+u,d,e,4)
                           +unsigned(dist+v,d,e,4)+unsigned(dist+u+v,d,e,4),inf))
    cl, ch = cou(far,lo), cou(near,hi)
    rl, rh = rep(far,hi,PH+1), rep(near,lo,PL+1)
    def avg(arr,upper):
        v = I(0)
        for k in range(STAGES):
            v = v+arr.take((slice(None),k))
        v = v/STAGES
        return v.hi if upper else v.lo
    return avg(ch+rh,True),avg(cl+rl,False),avg(rh-cl,True)


def reference(g,a):
    inf = g is None
    cc = I(C)
    d = I(np.array([cc.lo]),np.array([cc.hi])) if inf else I(
        np.array([cc.lo,I(g).lo]),np.array([cc.hi,I(g).hi]))
    st = I(a+C)
    coul = difference(signed(d,st,I(a),I(a),1,48),inf)
    rep = difference(unsigned(d,st,PL,32)+2*unsigned(d+I(a),st,PL,32)
                     +unsigned(d+I(2*a),st,PL,32),inf)
    return scalar((coul-rep/I(PL)).lo)


def unsigned_tail(x,s,dimension):
    # Factors (1+1/t)^2 and (for dimension 3) one further 1/t.
    if dimension==2:
        return invpow(x,s)+2*invpow(x,s-1)/I(s-1)+invpow(x,s-2)/I((s-1)*(s-2))
    return (invpow(x,s-1)/I(s-1)+2*invpow(x,s-2)/I((s-1)*(s-2))
            +invpow(x,s-3)/I((s-1)*(s-2)*(s-3)))


def loss(g,a):
    def diff(k,fn):
        x = fn(I(C+k))
        return x if g is None else x-fn(I(g+k))
    assert L%2==0
    ct = lambda x:1/x
    alpha = I(C/(1+C))
    ext = 2*(alpha*alpha*diff(L,ct)+2*alpha*I(C)*diff(L,lambda x:invpow(x,2))
             +2*I(C*C)*diff(L,lambda x:invpow(x,3)))
    rest = (I(a-1)*diff(J,ct)
            +I(C-1)*diff(J,lambda x:unsigned_tail(x,PL+1,3)))
    return scalar((ext+2*rest).hi)


def jet(x, kind):
    t,c = ((Q(19854,100000),-Q(104945,100000)),
           (Q(2852,100000),Q(3717,10000)))[kind]
    pw = invpow(x,PL)
    value = I(t)*(pw-1+I(PL)*(x-1))+I(c)*(x-1)*(x-1)/x
    slope = I(t*PL)*(1-pw/x)+I(c)*(1-1/(x*x))
    return value,slope


def abs_upper(y):
    return I(np.maximum(np.abs(y.lo),np.abs(y.hi)))


def local_cost(mid1,r1,mid2,r2,h):
    x,y = mid1/h,mid2/h
    rx,ry = r1/h,r2/h
    f,fx = jet(x,0)
    z,zy = jet(y,0)
    g,gv = jet((x+y)/2,1)
    val = ((f+z)/2+g-(rx*abs_upper(fx+gv)+ry*abs_upper(zy+gv))/2
           -I(Q(3,4))*(rx*rx+ry*ry))/h
    lower = np.floor(np.maximum(0,(val*SCALE).lo)).astype(np.int64)
    assert np.max(lower)<SCALE and np.min(lower)>=0
    return lower


@lru_cache(None)
def geometry():
    grid = [1+(C-1)*Q(i,BINS) for i in range(BINS+1)]
    bins = list(zip(grid,grid[1:]))
    mid = [I((u+v)/2) for u,v in bins]
    left = np.array([v.lo for v in mid])
    right = np.array([v.hi for v in mid])
    row = I(left[:,None],right[:,None])
    col = I(left[None,:],right[None,:])
    r = I((C-1)/(2*BINS))
    h = I(I(2*LL).lo,I(2*LU).hi)
    H = local_cost(row,r,col,r,h)
    end = local_cost(I(C),I(0),col,r,h)[0]
    cc = int(local_cost(I(C),I(0),I(C),I(0),h))
    full = np.block([[H,end[:,None]],[end[None,:],np.array([[cc]],dtype=np.int64)]])
    return bins,full,full[-1]


def upper_gains(j,row,a,bins):
    high,low,even = map(scalar,row)
    def w(x):
        if j%2:
            return (a-x)*(high if x<=a else low)
        return (C-x)*even
    vals = []
    for x,y in bins:
        value = max(w(x),w(y))
        if j%2 and x<a<y:
            value = max(0,value)
        vals.append(ceil(SCALE*value))
    assert max(map(abs,vals)) < SCALE
    return np.array(vals,dtype=np.int64)


@lru_cache(None)
def node(g):
    bins,H,_ = geometry()
    a = A if g is not None and g <= 3 else Q(11,10)
    if g==C:
        co = np.zeros((3,J))
        base = tail = Q(0)
    else:
        co = coefficients(g,a)
        base,tail = reference(g,a),loss(g,a)
    suffix = [Q(0)]*(J+1)
    fixed_gain = [Q(0)]*(J+1)
    top = [Q(0)]*(J+1)
    for j,row in enumerate(zip(*co),1):
        high,low,even = map(scalar,row)
        if j%2:
            top[j] = max(0,(a-1)*high,(a-C)*low)
            fixed_gain[j] = (a-C)*low
        else:
            top[j] = max(0,(C-1)*even)
    for j in range(J,0,-1):
        suffix[j-1] = suffix[j]+top[j]
    gains = [None]
    for j,row in enumerate(zip(*co),1):
        if j>HDEPTH:
            break
        orig = upper_gains(j,row,a,bins)
        gains.append(np.append(orig,ceil(SCALE*fixed_gain[j])))
    shares = [H*k//32 for k in range(33)]
    e_shares = [h[-1] for h in shares]
    def score(dist, inner):
        # dist==0 means the mark has the two complete collars to itself.
        d = None
        for j in range(1,HDEPTH+1):
            x = 2*j-1
            y = abs(x*(1 if inner else -1)-2*dist)
            if dist>0 and y<2*HDEPTH:
                # Inverse squares of midpoint distances, regularized at zero.
                ratio = 32*(3+y)**2//((3+x)**2+(3+y)**2)
            else:
                ratio = 32
            cost = shares[ratio]
            if j==1:
                d = -e_shares[ratio]+gains[j]
            elif inner and j==dist+1:
                d = d[-1]-cost[-1]+gains[j]
            else:
                d = np.max(d[:,None]-cost,axis=0)+gains[j]
            assert max(abs(d))<(2*j+1)*SCALE
        local = d[-1] if inner and dist==HDEPTH else max(d)
        correction = fixed_gain[dist]-top[dist] if inner and dist>HDEPTH else 0
        return Q(int(local),SCALE)+suffix[HDEPTH]+correction
    full = 2*score(0,False)
    scores = [(full,0)]
    for dist in range(1,2*HDEPTH,2):
        scores.append((score(dist,False)+score(dist,True),dist))
    def toll(dist, other):
        z = 2*C+dist-1
        if g==C:
            return Q(0)
        def delta(x):
            return 1/x if g is None else 1/x-1/(x+g-C)
        return delta(z) if other is None else delta(z)-delta(z+other-C)
    worst,dist = max(scores)
    isolated = base-full-tail
    by_type = [('opposite',base-worst-tail),
               ('even>=128',isolated-toll(128,None)/2)]
    if g is not None and g<=2:
        even = [isolated-toll(2*HDEPTH,Q(2))/2]
        for dist_even in range(4,2*HDEPTH,2):
            value = base-score(dist_even,False)-score(dist_even,True)-tail
            even.append(value-toll(dist_even,Q(2))/2)
        by_type.append(('even>=4',min(even)))
    if g is not None and g<=Q(7,4):
        close = base-score(2,False)-score(2,True)-tail
        by_type.append(('even=2',close-toll(2,Q(7,4))/2))
    group,val = min(by_type,key=lambda item:item[1])
    print('node',str(g),'lower',format(float(val),'.9f'),'binding class',group,
          'isolated',format(float(isolated),'.9f'),'worst odd distance',dist,flush=True)
    return val


def curvature(g):
    return scalar((I(PH+1)*unsigned_tail(I(g),PL+2,2)).hi)+1/(g+C+1)**3


def run():
    platform_check()
    assert J>=2*HDEPTH and 4*HDEPTH<=L and 2*HDEPTH<=128
    if len(sys.argv)>1:
        for arg in sys.argv[1:]:
            node(None if arg=='inf' else Q(arg))
        return
    target = Q(1,100000)
    G = Q(1000)
    assert node(None) - 1/G > target
    def cover(l,r):
        v = min(node(l), node(r))-curvature(l)*(r-l)**2/8
        if v>target:
            return 1,v
        assert r-l>Q(1,512),(l,r,v)
        m = (l+r)/2
        n,w = cover(l,m)
        k,z = cover(m,r)
        return n+k,min(z,w)
    breaks = [C,Q(7,4),Q(2),Q(3),Q(4),Q(6),Q(10),Q(20),Q(40),Q(80),G]
    cells = [cover(x,y) for x,y in zip(breaks,breaks[1:])]
    print('Cover',sum(n for n,_ in cells),'curvature panels; panel minimum',
          format(float(min(v for _,v in cells)),'.9f'),flush=True)
    print('Compensated gain after any shared pair cost exceeds 1/100000 throughout its stated range.')


if __name__=='__main__':
    run()
