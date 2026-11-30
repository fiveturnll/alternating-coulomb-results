"""Two stretched gaps at the candidate density. This finite scan is diagnostic."""
from math import log
from itertools import combinations_with_replacement
import numpy as np
from scipy.special import roots_legendre, zeta, digamma

Z, L = zeta(3.,1.), log(2)
RHO = (L/(3*Z))**.5
UNIFORM = 2*(Z*RHO**3-L*RHO)


def grid():
    points, weights = roots_legendre(36)
    edges=[0,1/64,1/16,1/4,1/2,1,2,4,8,16,32,52]
    vs=[];ws=[]
    for a,b in zip(edges,edges[1:]):
        vs.append((a+b)/2+points*(b-a)/2)
        ws.append(weights*(b-a)/2)
    return np.concatenate(vs),np.concatenate(ws)


def integrals(n,d,h1,h2,y,wy):
    r=np.exp(-n*y)
    m1,m2=-np.expm1(-h1*y),-np.expm1(-h2*y)
    w1,w2=np.exp(-h1*y),np.exp(-h2*y)
    denom=-np.expm1(-(n+h1+h2)*y)
    fac=np.exp(-d*y)+np.exp(-(n-d)*y)
    base=(m1+m2)*(-np.expm1(-n*y))+2*m1*m2*r
    wp=(base-m1*m2*fac)/denom
    wm=(base-(-1)**d*m1*m2*fac)/denom
    z=np.exp(-y)
    return (Z-np.dot(wy,wp*z*(y/(-np.expm1(-y)))**2)/(2*n),
            L-np.dot(wy,wm*z/(1+z)**2)/n)


def image_energy(n,d,h1,h2):
    gaps=np.ones(n);gaps[0]+=h1;gaps[d]+=h2
    x=np.r_[0.,np.cumsum(gaps[:-1])]
    period=n+h1+h2
    i,j=np.triu_indices(n,1)
    u=(x[j]-x[i])/period
    v=(j-i)/n
    dp=np.sum(zeta(3,u)+zeta(3,1-u)-zeta(3,v)-zeta(3,1-v))/(n*period**3)
    dq=np.sum((-1.)**(j-i)*(digamma(v)+digamma(1-v)-digamma(u)-digamma(1-u)))/(n*period)
    return Z*(n/period)**3+dp,L*(n/period)-dq


def main():
    y,wy=grid()
    minimum=(np.inf,None); maximum_error=0.; count=checked=dominated=0
    for n in (4,6,8,12,16,24,32,64,128):
        for h1,h2 in combinations_with_replacement((.125,.5,2.,8.,32.),2):
            energies={}
            for d in range(1,n//2+1):
                p,b=integrals(n,d,h1,h2,y,wy)
                if (d in (1,n//2) and (h1,h2) in ((.125,.5),(2.,32.))):
                    pp,bb=image_energy(n,d,h1,h2)
                    maximum_error=max(maximum_error,abs(p-pp),abs(b-bb))
                    checked+=1
                lam=(1+(h1+h2)/n)*RHO
                excess=2*(lam**3*p-lam*b)-UNIFORM
                energies[d]=excess
                count+=1
                assert excess>0
                if excess<minimum[0]:minimum=(excess,(n,d,h1,h2))
            for d in range(1,n//2,2):
                assert energies[d+1]<energies[d]
                dominated+=1
    assert maximum_error < 2e-11
    print('two-gap configurations at the candidate density:', count)
    print('lowest double-counted excess and (N, separation, h1, h2):',minimum)
    print('independent all-image comparisons:',checked,'maximum coefficient error:',maximum_error)
    print('strict odd-to-inward-even comparisons:',dominated)


if __name__=='__main__':
    main()
