"""Independent floating-point checks in real space, Fourier kernels and image sums."""
import numpy as np
from scipy.special import digamma,zeta
from scipy.integrate import quad

rng=np.random.default_rng(20261130)
L,Z=np.log(2.),zeta(3.,1.)
def physical_kernel(n,h,gaps,y,sign):
    marks=np.r_[0,np.cumsum(gaps[:-1])].astype(int)
    bond=np.ones(n);bond[marks]+=h
    lens=np.cumsum(np.stack([np.roll(bond,-j) for j in range(n)]),axis=0)
    exps=np.exp(-y*lens).mean(axis=1)
    sig=sign**np.arange(1,n+1)
    z=sign*np.exp(-y)
    actual=np.sum(exps*sig)/(-np.expm1(-y*sum(bond)))
    return n*(z/(1-z)-actual)/(z/(1-z)**2)

def geometric(h,ns,y,sign):
    w=np.exp(-h*y); a=-np.expm1(-h*y)
    total=a.sum();m=len(h);period=np.sum(h)+sum(ns)
    for j in range(m):
        dist=0; survive=1.
        for step in range(1,m+1):
            i=(j+step)%m
            dist+=ns[(i-1)%m]
            total-=a[j]*a[i]*sign**int(dist)*np.exp(-dist*y)*survive/(-np.expm1(-y*period))
            survive*=w[i]
    return total

def green(h,ns,y):
    lens=np.column_stack((h,ns)).ravel()
    sites=np.r_[0.,np.cumsum(lens)[:-1]]; T=lens.sum()
    signs=(-1.)**np.arange(len(sites))
    def potential(x):
        d=(x-sites)%T
        return np.dot(signs,np.exp(-y*d)+np.exp(-y*(T-d)))/(2*y*(-np.expm1(-y*T)))
    values=np.array([potential(x) for x in sites])
    deriv=2*y*sum(quad(lambda s:potential(s)**2,x,x+t,epsabs=2e-13)[0]
                  for x,t in zip(sites,lens))
    return signs@values,deriv,values

def image_energy(d):
    n=len(d)
    start,end=np.triu_indices(n,1); loc=np.r_[0.,np.cumsum(d[:-1])]
    a=(loc[end]-loc[start])/n; b=(end-start)/n
    rep=(zeta(3.,a)+zeta(3.,1-a)-zeta(3.,b)-zeta(3.,1-b)).sum()/n**4
    coul=-(((-1.)**(end-start))*(digamma(a)+digamma(1-a)-digamma(b)-digamma(1-b))).sum()/n**2
    return 24/125*rep+coul

def shell_check(d,t):
    n=len(d); v=(d-1)/t
    res=0.;M=n*24
    for i in range(n):
        velocity=np.tile(np.roll(v,-i),25).cumsum()[:M]
        k=np.arange(1,M+1); x=k+t*velocity
        co=(24/125*(3/k**2+2/(k*x)+1/x**2)+(-1.)**k)/(k**2*x)
        res+=np.sum(velocity**2*co)/n
    tail=(n**2/(2*M*(M-n)))*(1+24/125*20/(M-n)**2)
    # All shells, both parities, in this independent comparison.
    assert abs(res-image_energy(d)/t**2)<tail+3e-11
    return abs(res-image_energy(d)/t**2)

def main():
    errs=np.zeros(4); worst_shell=0.; cells=0
    for n in (4,6,8,12,20):
        for m in (1,2,3,n-1):
            for duplicate in range(2):
                marked=np.sort(rng.choice(n,size=m,replace=False))
                ns=np.diff(np.r_[marked,marked[0]+n])
                h=np.exp(rng.uniform(-2.,2.,m))
                for y in (.19,.68,1.7):
                    F,der,values=green(h,ns,y)
                    pos,neg=(geometric(h,ns,y,s) for s in (1,-1))
                    a=-np.expm1(-y*h);tmin=-np.expm1(-y*min(ns))
                    assert neg>=pos-2e-12
                    assert np.all(values[::2]-values[1::2] >= tmin*a/y-2e-11)
                    assert np.all(np.roll(values[::2],-1)-values[1::2] >= tmin*(a+np.roll(a,-1))/(2*y)-2e-11)
                    eps=2e-5*y
                    diff=(geometric(h,ns,y-eps,1)/(y-eps)-geometric(h,ns,y+eps,1)/(y+eps))/(2*eps)
                    errs=np.maximum(errs,[abs(pos-physical_kernel(n,h,ns,y,1)),
                                   abs(neg-physical_kernel(n,h,ns,y,-1)),abs(pos-y*F),abs(der-diff)])
                    cells+=1
                d=np.ones(n);d[marked]+=h;d/=d.mean()
                worst_shell=max(worst_shell,shell_check(d,1-min(d)))
    print(f'{cells} geometry/integration cases, 40 direct energy cases')
    print('max absolute errors for positive count, signed count, dipole Green, derivative:',errs)
    print('max absolute error for cutoff 24N (each under its explicit tail bound):',worst_shell)
    assert max(errs[:3])<1e-10 and errs[3]<2e-6
if __name__=='__main__':
    main()
