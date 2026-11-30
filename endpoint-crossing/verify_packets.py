"""Complete finite and arbitrary-size surface certificate at the dimer crossing."""
from fractions import Fraction as Q
from disordered_surface import run as long_bound, DEPTH
from finite_surface import coarse
from short_surface import bound
from compact_exact import run as compact_bound


def run():
    compact_bound()
    long_bound()
    lower=coarse()
    target=Q(1,160)
    refined=[n for n in lower if lower[n]<=target]
    assert all(n%2==0 and 4<=n<=80 for n in refined)
    print('Finite-leg recomputation for even particle counts:',refined,flush=True)
    for n in refined:
        lower[n]=bound(n)
    assert set(lower)==set(range(3,2*DEPTH+1))
    assert all(q>target for q in lower.values())
    assert all(q>Q(1,125) for n,q in lower.items() if n%2)
    n=min(lower,key=lower.get)
    print('n=3..384: minimum certified excess',float(lower[n]),'at n=',n)
    print('All n >= 3, all gaps <= 8/5: excess > 1/160.')
    length=Q(8,5)
    separation=Q(200)
    even=2*length/((1+length)*separation)+2*length/separation**2
    odd=Q(3,2)/separation+2*length/separation**2
    assert even<Q(1,160) and odd<Q(1,125)
    print('At buffer 200, total loss per removed even packet <=',even,
          'and per removed odd packet <=',odd)


if __name__=='__main__':
    run()
