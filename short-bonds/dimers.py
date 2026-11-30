"""Uniform two-dimer interaction for variable internal lengths and real p."""
from bounds import Q, power

PL, PH = Q(2), Q(281,100)
A = Q(101,100)


def coul(t):
    return 2/(t*(t+1)*(t+2))


def check():
    factor=PH*power(A,PH-1)[1]
    assert factor<4
    assert 2*(1-Q(1,81))*power(Q(9),3-PH)[0]>factor
    intervals=0
    min_ratio=100
    for i in range(125,4000):
        a,b=Q(i,500),Q(i+1,500)
        def rep(x):
            return power(x,-(PL if x<1 else PH))[0]
        low=rep(b)+2*rep(b+1)+rep(b+2)
        assert low>factor*coul(a),(i, float(low/(factor*coul(a))))
        min_ratio=min(min_ratio,low/(factor*coul(a)))
        intervals+=1
    return intervals,min_ratio


if __name__=='__main__':
    n,r=check()
    print('Uniform dimer range 2 <= p <= 2.81, internal lengths <= 1.01 isolated optimum')
    print('Compact intervals',n,'minimum certified ratio exceeds',int(r*1000000),'/ 10^6')
