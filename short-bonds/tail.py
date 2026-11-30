"""Weighted uniform bound for all non-nearest blocks, by exact rational integration."""
from bounds import CAP, MARKS, EPS, S, Q, ceil, power, chord
from functools import lru_cache

UNIT=10**49
SPLIT=64
R=2**20


def rounded_up(x):
    return ceil(x*UNIT)


@lru_cache(maxsize=None)
def small_power(v):
    return power(v,EPS)[1]


def audit():
    # Non-nearest base distance is at least CAP+2. The [6,8] interval
    # also prevents any negative nearest force immediately after STOP.
    for i in range(76,160):
        a,b=Q(i,20),Q(i+1,20)
        assert chord(a,b,Q(1),Q(1))>0
    edges=[CAP]+[Q(2**k*(SPLIT+i),SPLIT) for k in range(3,20) for i in range(SPLIT)]+[Q(R)]
    near=[0]*(len(edges)-1)
    side=near.copy()
    bulk=near.copy()
    types=list(zip([Q(1)]+[a for a,h in MARKS],[1+h for a,h in MARKS]+[Q(2)]))
    for i,(l,w) in enumerate(types):
        for r,w2 in types[i:]:
            d=(l+r)/2
            suffix=rounded_up(4*small_power(Q(R))/R**4)
            for j in range(len(edges)-2,-1,-1):
                a,b=edges[j:j+2]
                if j:
                    v=a+d
                    # Jensen for the Coulomb block and Taylor for the four
                    # powers at their common center. s+2 < 6.
                    coeff=4+S*(S+1)/2*(l*l+r*r)*(v/a)**6/v**2
                    suffix=max(suffix,rounded_up((coeff*small_power(b+d)-6*l*r)/v**4))
                # [CAP,8] carries the envelope from the first possible tail.
                if i==0 and r==1: near[j]=suffix
                if i==0: side[j]=max(side[j],ceil(Q(suffix)/w2))
                bulk[j]=max(bulk[j],ceil(Q(suffix)/(w*w2)))
    instantaneous=Q(0); integrated=Q(0); nearest=Q(0)
    for j,(a,b) in enumerate(zip(edges,edges[1:])):
        h=b-a
        x,y=a-CAP,b-CAP
        one=(y*y-x*x)/2
        two=(y**3-x**3)/3
        instantaneous+=(2*side[j]*h+bulk[j]*one)/UNIT
        integrated+=(2*side[j]*one+bulk[j]*two/2)/UNIT
        nearest+=near[j]*(b-max(a,Q(6)) if b>6 else 0)/UNIT
    # Beyond R: near <= 4 u^-s, side <= 2 u^-s, bulk <= u^-s.
    moments=[small_power(Q(R))*Q(R)**(j-3)/(S-j-1) for j in (0,1,2)]
    instantaneous+=4*moments[0]+moments[1]
    integrated+=4*moments[1]+moments[2]/2
    nearest+=4*moments[0]
    assert instantaneous < Q(256792,10**9)
    assert integrated < Q(5228889,10**9) and nearest < Q(171922,10**9)
    return instantaneous,integrated,nearest


if __name__=='__main__':
    x,y,z=audit()
    for label,v in zip(('Instantaneous other blocks','Integrated other blocks','Nearest beyond six'),(x,y,z)):
        print(label,ceil(10**9*v),'/ 10^9 (upper)')
