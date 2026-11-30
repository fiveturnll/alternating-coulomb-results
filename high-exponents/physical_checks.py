"""Independent coordinate-level spot checks. Floating point, not a proof."""
from math import log, pi
import numpy as np
from scipy.special import digamma

Z=pi**4/90
T_STAR=log(2)/(4*Z)
T_UP=(3907/250)/pi**4

def rep(u):
    return pi**4*(2+np.cos(2*pi*u))/(3*np.sin(pi*u)**4)

def coul(u):
    return -digamma(u)-digamma(1-u)

def differences(gaps):
    g=np.asarray(gaps,dtype=float)
    n=len(g)
    assert n%2==0 and min(g)>0
    pos=np.r_[0.,np.cumsum(g[:-1])]/g.sum()
    i,j=np.triu_indices(n,1)
    u=pos[j]-pos[i]; v=(j-i)/n
    dp=np.sum(rep(u)-rep(v))/n**5
    dc=np.sum(np.where((j-i)%2,-1,1)*(coul(u)-coul(v)))/n**2
    return dp,dc

def long_crack(n, step):
    # All internal positions j*step; multiplicity of positive separation k is n-k.
    k=np.arange(1,n,dtype=float); v=k/n; u=v*step
    dp=np.dot(n-k,rep(u)-rep(v))/n**5
    dc=np.dot((n-k)*np.where(k%2,-1,1),coul(u)-coul(v))/n**2
    return dp,dc

def main():
    rng=np.random.default_rng(20261130)
    rows=[]
    for n in (2,4,8,16,32,64):
        rows+= [(n,differences(np.exp(rng.normal(size=n)*.5))) for _ in range(25)]
        rows.append((n,differences(1+.15*(-1)**np.arange(n))))
    for n in (16,128,1024,8192,65536):
        for step in (.9,.97,.99,.997):
            rows.append((n,long_crack(n,step)))
    for n in (4,8,32):
        explicit=differences([.9]*(n-1)+[n-(n-1)*.9]); closed=long_crack(n,.9)
        assert np.allclose(explicit,closed,atol=2e-11,rtol=1e-10)
    vals=[(n,dp,dc,T_STAR*dp+dc,T_UP*dp+dc,(-dc/dp)**(1/3)) for n,(dp,dc) in rows]
    assert all(dp>0 and a>0 and b>0 for n,dp,dc,a,b,r in vals)
    print('Coordinate checks:',len(rows),'nonuniform configurations. No energy below uniform at either tested density.')
    print('Largest single-shape crossing density in this finite selection: %.12f (N=%d)' % (max(x[-1] for x in vals), max(vals,key=lambda x:x[-1])[0]))
    for n in (1024,8192,65536):
        dp,dc=long_crack(n,.997)
        print('N=%d, interior spacing .997, crossing density %.12f'%(n,(-dc/dp)**(1/3)))
if __name__=='__main__':
    main()
