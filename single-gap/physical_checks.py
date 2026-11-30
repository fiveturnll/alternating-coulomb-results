"""Independent optional checks of the integral formula in the original positions."""
from math import log
import numpy as np
from scipy.integrate import quad
from scipy.special import zeta, digamma

L = log(2)
Z = zeta(3.,1.)
rho = (L/(3*Z))**.5

def image_energy(n,h):
    # Unit short gap and one gap 1+h, period n+h.
    k=np.arange(1,n+1)
    f=k/n
    a=k/(n+h)
    b=(k+h)/(n+h)
    rep=np.sum((1-f)*zeta(3,a)+f*zeta(3,b))/(n+h)**3
    sign=np.where(k%2,-1.,1.)
    # Subtraction relative to the uniform lattice at the same density.
    difference=np.sum(sign*(digamma(f)-(1-f)*digamma(a)-f*digamma(b)))/(n+h)
    attr=L*n/(n+h)-difference
    return rep,attr

def integral_energy(n,h):
    def common(v):
        q=np.exp(-v)
        w=(-np.expm1(-h*v))*(-np.expm1(-n*v))/(-np.expm1(-(n+h)*v))
        return q,w
    def charge(v):
        q,w=common(v)
        return w*q/(1+q)**2
    def core(v):
        q,w=common(v)
        return w*q*(v/(-np.expm1(-v)))**2
    cr=quad(core,0,np.inf,epsabs=2e-12,epsrel=2e-12,limit=300)[0]
    ch=quad(charge,0,np.inf,epsabs=2e-12,epsrel=2e-12,limit=300)[0]
    return Z-cr/(2*n),L-ch/n

def main():
    errors=[]
    rows=[]
    for n in [2,4,6,12,32,128,2048]:
        for h in [.05,.4,1.,5.,64.,500.]:
            p,b=image_energy(n,h)
            pi,bi=integral_energy(n,h)
            errors.append(max(abs(pi-p),abs(bi-b)))
            assert (b/L)**3 < p/Z
            scale=(n+h)*rho/n
            e=scale**3*p-scale*b
            assert e>rho**3*Z-rho*L
            if h==1 and n<=12:
                rows.append((n,2*(e-(rho**3*Z-rho*L))))
    assert max(errors)<3e-12
    print('verified infinite-image and integral formulas on',len(errors),'configurations')
    print('maximum absolute discrepancy in either coefficient:',max(errors))
    print('double-counted excess energy at the candidate density, h=1:',rows)

    rng=np.random.default_rng(61130)
    comparisons=0
    exponents=(2.,2.125,2.5,3.,4.1,7.,12.)
    for n in (4,6,8,14):
        i,j=np.triu_indices(n,1)
        for _ in range(10):
            gaps=np.exp(rng.normal(0,.55,size=n))
            x=np.r_[0.,np.cumsum(gaps[:-1])]
            length=gaps.sum()
            u=(x[j]-x[i])/length
            last=0.
            for k,s in enumerate(exponents):
                zs=zeta(s,1.)
                raw=(zs+(zeta(s,u)+zeta(s,1-u)).sum()/n)/length**s
                moment=(raw/zs)**(1/s)
                assert moment>last
                comparisons+=int(k>0)
                last=moment
    print('independent arbitrary-cell cross-exponent comparisons:',comparisons)

if __name__=='__main__':
    main()
