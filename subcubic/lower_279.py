"""Finite-density counterexample at p=2.79. Exact rational enclosures."""
from fractions import Fraction as Q
import sys
sys.dont_write_bytecode = True
from certificate import power

p, coupling = Q(279,100), Q(198905,10**6)
b, d = Q(3), Q(723,1000)
u = d/(2*b)
cut = 256


def zeta_top(offset):
    return (sum(power(Q(i)+offset,-p)[1] for i in range(1,cut+1))
            +power(cut+offset,1-p)[1]/(p-1))


def main():
    zu=zeta_top(Q(0))
    zl=sum(power(Q(i),-p)[0] for i in range(1,cut+1)) + power(cut+1,1-p)[0]/(p-1)
    ll=2*sum(Q(1,(2*j+1)*3**(2*j+1)) for j in range(12))
    lu=ll+Q(9,8)*Q(2,25*3**25)
    pp=power(d,-p)[1]/2+power(2*b,-p)[1]*(zu+(zeta_top(u)+zeta_top(-u))/2)
    bb=1/(2*d)+sum(1/(i+u)+1/(i-u)-Q(2,i) for i in range(1,cut+1))/(4*b)
    tangent=coupling*(pp+(p*(b-1)-1)*zu)-(bb+(b-2)*ll)
    assert tangent < -Q(8,10**6)
    assert Q(1988162,10**7) < ll/(p*zu) and lu/(p*zl) < Q(1988164,10**7)

    fraction, K, N = Q(1,10**7), 10**14, 10**29
    a=(1-fraction*b)/(1-fraction)
    assert Q(99,100)<a<1 and (N*fraction).denominator==1
    assert int(N*fraction)%2==0 and int(N*(1-fraction))%2==0
    assert zu<Q(13,10) and coupling<Q(1,5) and p*(p+1)<11 and p+2<5
    assert Q(1,5)*Q(13,10)*11/Q(99,100)**5<4
    phase_upper=fraction*tangent+2*(b-1)**2*fraction**2/(1-fraction)
    delta=Q(7,10)
    assert min(a,d,2*b-d)>delta and delta**-3<3 and 1/delta<Q(3,2)
    assert 2*coupling*delta**-3/(p-1)<1
    finite_upper=phase_upper+Q(10*K,N)+Q(4,K)
    assert finite_upper < -Q(6,10**13)
    rlo,rhi=power(coupling,1/(p-1))
    assert Q(40567846617,10**11) < rlo and rhi < Q(40567846619,10**11)
    print("p=2.79: old single-gap coupling in (0.1988162, 0.1988164).")
    print("Tangent excess < -8e-6. Normalized cell energy excess < -6e-13.")
    print("Explicit N=10^29, epsilon=10^-7, analytic shell cutoff K=10^14.")
    print("rho_c(2.79) > (0.198905)^(100/179); density witness in (0.40567846617, 0.40567846619).")


if __name__ == '__main__':
    main()
