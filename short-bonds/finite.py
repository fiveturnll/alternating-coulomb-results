"""Finite part of the simultaneous cap comparison, with outward rational bounds."""
from bounds import CAP, STOP, Q, chord, propose_floor, check_marks, floor, ceil

UNIT = 10**10
BASE, STEP, TOP = Q(15,4), Q(1,20), Q(16)
GRID = [BASE+i*STEP for i in range(int((TOP-BASE)/STEP)+1)]
CUTS = [Q(0),Q(2,100),Q(5,100),Q(10,100)]


def local_band(left, right, a):
    lower = [max(0,floor(UNIT*chord(u,v,a,a))) for u,v in zip(GRID,GRID[1:])]
    def credit(u,v):
        if u<BASE or v>TOP:
            return 0
        first = floor((u-BASE)/STEP)
        end = max(first+1,ceil((v-BASE)/STEP))
        return min(lower[first:end])
    widths = [a+d for d in CUTS]+[right]
    assert widths==sorted(widths)
    best = None
    for i,(l,ul) in enumerate(zip(widths,widths[1:])):
        for r,ur in zip(widths[i:],widths[i+1:]):
            gain = floor(UNIT*chord(left,right,l,r))
            for k in range(1,7):
                u=left+2*k*a
                v=(1+2*k)*right
                gain+=credit(u,v-(right-ul))+credit(u,v-(right-ur))
                if k>1:
                    gain+=(k-1)*credit(u,v-(right-ul)-(right-ur))
            best = gain if best is None else min(best,gain)
    return Q(best,UNIT)


def audit():
    check_marks()
    a=Q(1)
    bands=[]
    for tick in reversed(range(int(100*CAP),int(100*STOP))):
        l,r=Q(tick,100),Q(tick+1,100)
        a=propose_floor(r,a)
        bands.append((l,r,a,local_band(l,r,a)))
    a=propose_floor(CAP,a)
    assert a>=Q(114,100)
    bands.reverse()
    # Round the independent tail ceilings upward before the comparison.
    point=Q(257,10**6)
    total=Q(5230+173,10**6)
    surplus=Q(0)
    cumulative=Q(0)
    for l,r,_,h in bands:
        old=surplus
        surplus+=(r-l)*(h-point)
        assert old>=0 and surplus>0, (l,r,h,surplus)
        cumulative+=(r-l)*h
    assert cumulative>total,(float(cumulative),float(total))
    return a,bands,cumulative,surplus


if __name__=='__main__':
    a,bands,gain,margin=audit()
    print('Number of cap bands',len(bands))
    print('Final normalized floor',a)
    print('Positive force credits integrated (lower)',gain)
    print('Endpoint surplus using the uniform pointwise charge (lower)',margin)
    print('Range of certified credit rates',min(v[-1] for v in bands),max(v[-1] for v in bands))
