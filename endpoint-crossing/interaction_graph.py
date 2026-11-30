"""Scalar charge to each neutral pair on graphs of maximum negative degree two."""
from rational import Q,p14
QMAX=Q(14,5)
def k(x):return 2*x**3/((1+x)*(1+2*x))

def run():
    a=Q(1,32)
    assert 2*QMAX*(1+2*a**3)**2/2 < 1+3/(1+2*a)**3
    assert Q(5,2)**2-2*Q(5,2)-1>0
    stack=[(a,Q(5,2),0)]
    n=maxdepth=0
    while stack:
        x,y,level=stack.pop()
        lower=1+p14(x)[0]+2*p14(x/(1+x))[0]+p14(x/(1+2*x))[0]
        upper=p14(1+k(y))[1]
        if lower>upper:
            n+=1;maxdepth=max(maxdepth,level)
        else:
            assert level<32,(x,y)
            m=(x+y)/2
            stack.extend([(x,m,level+1),(m,y,level+1)])
    print('Strict five-term norm inequality at 14/5. Compact intervals',n,'max depth',maxdepth)
    print('The two exterior ranges are analytic. Implication holds for 1<p<=14/5.')
if __name__=='__main__':run()
