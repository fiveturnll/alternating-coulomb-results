"""Floating-point tests independent of the certificates. Requires NumPy and SciPy."""
from math import log
from pathlib import Path
import sys
sys.dont_write_bytecode = True
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'cubic-global'))
from check_coordinates import images
import numpy as np
from scipy.special import zeta, digamma

P0 = 2.9
L = log(2)


def one_crack(n, rho, p):
    """O(n) sum over inequivalent offsets, independent of finite-force blocks."""
    z = zeta(p)
    rstar = (L/(p*z))**(1/(p-1))
    gap, length = 1/rstar, n/rho
    k = np.arange(1,n)
    v = k/n
    u = k*gap/length
    w = 1-(n-k)*gap/length
    rep = z*rho**p+np.sum((1-v)*(zeta(p,u)-zeta(p,v))
                           +v*(zeta(p,w)-zeta(p,v)))/length**p
    attraction = L*rho+np.sum((-1.)**k*((1-v)*(digamma(u)-digamma(v))
                                         +v*(digamma(w)-digamma(v))))/length
    # The finite-part harmonic series contributes -digamma in each offset.
    return rep-attraction


def neighbor_sum(x,p,K=3000):
    dist=np.zeros(len(x))
    pp=bb=0.
    for k in range(1,K+1):
        dist += np.roll(x,1-k)
        pp+=np.mean(dist**-p)
        bb+=(-1)**(k+1)*np.mean(1/dist)
    return pp,bb


def main():
    rng=np.random.default_rng(29010)
    z=zeta(P0); t=L/(P0*z); m=(P0*t)**(1/(P0-1)); ref=t*z-L
    count=moves=fixed=raw=0
    minn=float('inf')
    for n in (2,4,6,8,16,32,64):
        cases=[np.ones(n),np.resize([.74,1.86],n),np.r_[np.ones(n-1),100.],
               np.r_[np.ones(n-1),.12],np.resize([m,5*m],n)]
        cases += [rng.uniform(.74,1.86,n) for _ in range(10)]
        cases += [np.clip(rng.lognormal(.1,.95,n),.13,25.) for _ in range(10)]
        for ix,x in enumerate(cases):
            rp,b=images(x,P0)
            e=t*rp-b
            assert e>=ref-1e-10
            if np.ptp(x)>1e-6:
                minn=min(minn,e-ref)
            if ix in (1,2) and n in (2,8,32):
                rp2,b2=neighbor_sum(x,P0)
                assert abs(rp-rp2) <= min(x)**-P0*3000**(1-P0)/(P0-1)+1e-10
                assert abs(b-b2) <= 1/(3001*min(x))+1e-10
                raw+=1
            if ix in (2,3,4,17,20) and n<=32:
                xx=x.copy()
                previous=e
                for bound,mask in [(m,xx<m),(2.5*m,xx>2.5*m)]:
                    for i in np.flatnonzero(mask):
                        xx[i]=bound
                        rr,cc=images(xx,P0)
                        new=t*rr-cc
                        assert new<previous+5e-12
                        previous=new
                        moves+=1
            for p in (2.9,2.91,2.95,3.,3.5):
                rho=(.8,1.,1.15)[ix%3]*(L/(p*zeta(p)))**(1/(p-1))
                shape=x/(np.mean(x)*rho)
                r,bb=images(shape,p)
                R=(r/zeta(p))**(1/p); rstar=(L/(p*zeta(p)))**(1/(p-1))
                assert bb/L <= R+1e-10 and R>=rho-1e-10
                rm=max(rstar,rho)
                assert r-bb >= zeta(p)*rm**p-L*rm-1e-10
                fixed+=1
            count+=1
    print(f"Free-scale cells {count}, fixed-density comparisons {fixed}, single-coordinate changes {moves}, raw-shell/image checks {raw}.")
    print(f"Smallest sampled strict nonuniform free-energy excess {minn:.10g}.")
    rstar=(L/(P0*z))**(1/(P0-1));rho=.8*rstar
    ns=(8,32,128,512,2048,8192)
    delta=[one_crack(n,rho,P0)-(z*rstar**P0-L*rstar) for n in ns]
    for n,dd in zip(ns[:3],delta):
        x=np.r_[np.full(n-1,1/rstar),n/rho-(n-1)/rstar]
        pp,bb=images(x,P0)
        assert abs(pp-bb-(z*rstar**P0-L*rstar)-dd)<1e-10
    assert min(delta)>0 and all(i>j for i,j in zip(delta,delta[1:]))
    print("One growing gap, rho=0.8 rho*, N =", ns)
    print("Excesses above infimum:", " ".join(f"{v:.10g}" for v in delta))


if __name__ == '__main__':
    main()
