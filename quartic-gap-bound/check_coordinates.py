"""Optional cross-check against periodic image sums; requires NumPy and SciPy."""
from math import log
import numpy as np
from scipy.special import zeta, digamma

T = .1601
CAP = 3.5


def normalized_energy_difference(gaps, p, coupling):
    n = len(gaps)
    assert n % 2 == 0 and min(gaps)>0 and abs(sum(gaps)-n)<1e-10*n
    positions = np.r_[0., np.cumsum(gaps[:-1])]/n
    i,k = np.triu_indices(n,1)
    u = positions[k]-positions[i]
    v = (k-i)/n
    repulsion = lambda x: zeta(p,x)+zeta(p,1-x)
    coulomb = lambda x: -digamma(x)-digamma(1-x)
    return (coupling*np.sum(repulsion(u)-repulsion(v))/n**(p+1)
            + np.sum((-1)**(k-i)*(coulomb(u)-coulomb(v)))/n**2)


def main():
    rng = np.random.default_rng(35002)
    for p in (4,4.05,5):
        lower = 4*zeta(4,1)*T/(p*zeta(p,1))
        ratios = []
        for n in (2,4,10,22,48,80):
            cases = [1+.02*(-1.)**np.arange(n), 1+.9*(-1.)**np.arange(n)]
            if n>=4:
                cases.append(np.r_[CAP,np.full(n-1,(n-CAP)/(n-1))])
            if n>=10:
                # Several consecutive maximal gaps and a non-uniform remainder.
                h = np.exp(.35*rng.normal(size=n-2))
                cases.append(np.r_[CAP,CAP,h*((n-2*CAP)/sum(h))])
                h = np.ones(n); h[0]=.01; h[1]=1.99; cases.append(h)
            for _ in range(15):
                v = rng.lognormal(sigma=.6,size=n)
                v /= v.mean()
                scale = min(1., (CAP-1)/(v.max()-1))
                cases.append(1+scale*(v-1))
            for gap in cases:
                assert gap.max() <= CAP+1e-13
                delta = normalized_energy_difference(gap,p,lower)
                penalty = np.mean((gap-1)**2/gap)
                assert delta >= penalty/2000
                ratios.append(delta/penalty)
        print(f'p={p:g}: {len(ratios)} configurations, min Delta/<h>={min(ratios):.9g}')
    print(f'quartic certified density floor {T**(1/3):.15f}, candidate {(log(2)/(4*zeta(4,1)))**(1/3):.15f}')


if __name__ == '__main__':
    main()
