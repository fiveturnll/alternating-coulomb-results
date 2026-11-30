"""An open compact packet with controlled ends has a uniform positive surface excess."""
from functools import lru_cache

from rational import Q, out, powers
from bridge import BONDS, CAP, HIGH, LOW, P


JOIN=HIGH
CHARGES=192
REPEL_END=192


def minimum_charge_distances():
    s=[Q(0)]
    for i in range(1,CHARGES):
        lower,upper=(LOW,HIGH) if i<=BONDS else (Q(1),CAP)
        s.append(s[-1]+(lower if i%2 else upper))
    return s


@lru_cache(maxsize=None)
def line_tail(first):
    return (sum(powers(first+k,-P)[1] for k in range(REPEL_END))
            + powers(first+REPEL_END-1,1-P)[1]/(P-1))


def corner(first):
    """Upper sum of (k+1)/(first+k)^P for k>=0."""
    partial=sum((k+1)*powers(first+k,-P)[1] for k in range(REPEL_END))
    last=first+REPEL_END-1
    assert first>=1 and (P-1)*(REPEL_END-1)+P>=first
    integral=powers(last,2-P)[1]/(P-2)+(1-first)*powers(last,1-P)[0]/(P-1)
    return partial+integral


@lru_cache(maxsize=None)
def rep_row(i):
    pos=i+(LOW-1)*min(i,BONDS)
    return (sum(powers(JOIN+pos+LOW*j,-P)[1] for j in range(BONDS))
            + line_tail(JOIN+pos+LOW*BONDS))


def run():
    assert CHARGES%2==0 and CHARGES>=BONDS+1
    s=minimum_charge_distances()
    # Upper bound for two infinite sides, with the positive terms in three pieces.
    core=sum(powers(JOIN+LOW*(i+j),-P)[1] for i in range(BONDS) for j in range(BONDS))
    sides=2*sum(line_tail(JOIN+LOW*(BONDS+i)) for i in range(BONDS))
    tail=corner(JOIN+2*BONDS*LOW)
    infinity_rep=core+sides+tail
    charge=rep=Q(0)
    smallest=Q(1)
    for i,dist in enumerate(s):
        row=sum(Q((-1)**(i+j),JOIN+dist+right) for j,right in enumerate(s))
        charge+=row
        rep+=rep_row(i)
        n=i+1
        if n<2:
            continue
        relevant_rep=infinity_rep if n==CHARGES else rep
        reserve=charge-relevant_rep/P
        assert reserve>Q(1,32),(n,float(reserve))
        smallest=min(smallest,reserve)
    print('Compact packet with controlled ends: surface excess above n times crystal minimum exceeds 1/32 (n>=2).')
    print('Finite n=2..191 and n>=192, including nonuniform interiors; smallest lower enclosure >',
          out(smallest,False))


if __name__=='__main__':
    run()
