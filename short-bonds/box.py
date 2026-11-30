"""Two independent rational covers of the continuous two-gap coercivity inequality."""
from functools import lru_cache
from bounds import P, CAP, LO, HI, Q, power, floor, ceil

T = Q(19697,100000)
COST = Q(10505,10000)
T2, C2 = Q(2731,100000), Q(3697,10000)
SMALL = Q(104,100)
SCALE = 10**14


def h(x):
    return (x-1)**2/x


def j(x):
    return power(x,-P)[0]+P*(x-1)-1


def constants():
    n=256
    zsum=[sum(power(Q(i),-P)[side] for i in range(1,n+1)) for side in (0,1)]
    zl=zsum[0]+power(Q(n+1),1-P)[0]/(P-1)
    zu=zsum[1]+power(Q(n),1-P)[1]/(P-1)
    ll=2*sum(Q(1,(2*k+1)*3**(2*k+1)) for k in range(12))
    lu=ll+Q(9,8)*Q(2,25*3**25)
    assert ll/(P*zu)>T and T*power(Q(2),-P)[0]>T2
    assert power(LO/Q(114,100),P-1)[1]<ll/zu and lu/zl<power(HI/CAP,P-1)[0]
    c=Q(4708,1000)
    a3,a5=Q(1214,10000),Q(471,10000)
    assert j(HI)>c*h(HI)
    assert T*c*power(Q(3),1-P)[0]>a3 and T*c*power(Q(5),1-P)[0]>a5
    d=((HI-LO)/(HI+LO))**2/4
    w=lambda k: Q(1,k**3)+d/k**2
    left=lambda k: Q((k+1)*(k-1)**2,2*k**3)
    right=lambda k: Q((k-1)*(k+1)**2,2*k**3)
    n=101
    cost=1+sum(w(k) for k in range(3,n+1,2))+Q(1,4*n*n)+d/(2*n)-a3*w(3)-a5*w(5)
    assert cost < COST-Q(1,2000)
    assert (1-(1-a3)*left(3))/2>C2 and (1-(1-a3)*right(3)-(1-a5)*left(5))>0
    assert T*P*(P+1)>2*COST and 2*COST<3
    assert T*j(SMALL)>COST*h(SMALL)
    return cost


@lru_cache(maxsize=None)
def jet(x,kind):
    t,c=[(T,-COST),(T2,C2)][kind]
    low,up=power(x,-P)
    v=t*(low+P*(x-1)-1)+c*h(x)
    d=c*(1-1/x**2)
    return v, d+t*P*(1-up/x), d+t*P*(1-low/x)


def center_cover(x,y):
    a,b=x; c,d=y
    l,r=(a+b)/2,(c+d)/2
    u,v=(b-a)/2,(d-c)/2
    fl,fr,g=jet(l,0),jet(r,0),jet((l+r)/2,1)
    val=(fl[0]+fr[0])/2+g[0]
    slope=sum(w*max(abs(f[k]+g[k]) for k in (1,2))/2 for w,f in [(u,fl),(v,fr)])
    return val-slope-3*(u*u+v*v)/4>=0


@lru_cache(maxsize=None)
def vertex(x,y):
    # This evaluator independently checks an integer enclosure for each power.
    def value(z,t,c):
        u,v=z.numerator,z.denominator
        rhs=SCALE**20*v**57
        k=int(SCALE*float(z)**(-2.85))
        while k**20*u**57>rhs: k-=1
        while (k+1)**20*u**57<=rhs: k+=1
        assert k**20*u**57<=rhs<(k+1)**20*u**57
        return t*(Q(k,SCALE)+P*(z-1)-1)+c*(z-1)**2/z
    return (value(x,T,-COST)+value(y,T,-COST))/2+value((x+y)/2,T2,C2)


def corner_cover(x,y):
    def upper(a,b,t,c):
        return t*P*(P+1)*max(a**-4,a**-5)+2*c/(b if c<0 else a)**3
    a,b=x; c,d=y
    g=upper((a+c)/2,(b+d)/2,T2,C2)
    mx=max(0,upper(a,b,T,-COST)/2+g/4)
    my=max(0,upper(c,d,T,-COST)/2+g/4)
    return min(vertex(l,r) for l in x for r in y)>=(mx*(b-a)**2+my*(d-c)**2)/8


def cover(test,reverse):
    stack=[((LO,HI),(LO,HI),0)]
    small=leaves=depth=0
    while stack:
        x,y,level=stack.pop()
        depth=max(depth,level)
        if max(x[1],y[1])<=SMALL:
            small+=1
        elif test(x,y):
            leaves+=1
        else:
            assert level<40
            dx,dy=x[1]-x[0],y[1]-y[0]
            if dx>dy or (dx==dy and not reverse):
                m=sum(x)/2
                stack.extend([((x[0],m),y,level+1),((m,x[1]),y,level+1)])
            else:
                m=sum(y)/2
                stack.extend([(x,(y[0],m),level+1),(x,(m,y[1]),level+1)])
    return leaves,small,depth


if __name__=='__main__':
    print('Odd-shell cost ceiling in millionths',ceil(10**6*constants()))
    print('Taylor and analytic leaves, max depth',*cover(center_cover,False))
    print('Vertex and analytic leaves, max depth',*cover(corner_cover,True))
