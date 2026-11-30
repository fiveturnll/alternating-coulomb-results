"""Independent floating-point checks via periodized interactions, polylogarithms and quadrature."""
from fractions import Fraction
from math import log, pi
import mpmath as m
import numpy as np
from scipy.special import zeta, digamma
from verify import polynomials, fractional_polynomials

m.mp.dps=45


def mpq(q):
    q=Fraction(q)
    return m.mpf(q.numerator)/q.denominator


def check_fourier(p,t,endpoint):
    e=1-2*(p-1)*t*(1-2**(-p))*m.zeta(p)
    b=4*e
    def q(u):
        if endpoint:
            a=m.mpf(3)/10
            r=a+(b+3*a)*u+m.mpf(6)/5*u**2
        else:
            a=m.mpf(21)/50
            r=a+(b+3*a)*u+(8*u**2+4*u**3+3*u**4)/5
        return (1-u)**3*r
    pp=(fractional_polynomials()['fractionalDensity'] if endpoint else polynomials()['density'])
    coeffs=[mpq(x) for x in reversed(pp)]
    margins=[]
    for u in map(m.mpf,['0.0001','.002','.02','.08','.12','.35','.5','.82','.99','.9999']):
        w=1-u
        th=m.pi*u
        c=m.exp(1j*th)
        cp=m.re(m.polylog(p,c))
        yy=-m.log(2*m.cos(th/2))
        density=4*(w*((p-1)*t*m.zeta(p)+t*cp+yy)
                   +(p*t*m.im(m.polylog(p+1,c))+m.im(m.polylog(2,-c)))/m.pi)+q(w)/2
        lower=m.polyval(coeffs,w)*(u**2 if endpoint else 1)
        assert density>lower>0
        margins.append(density-lower)
    largest=0
    for z in map(m.mpf,['.5','2.1','4.65','8.5','11.9','12','25','64']):
        integrate=lambda u:q(u)*m.cos(z*u)
        h=b*z*z+z**4*m.quad(integrate,[0,m.mpf(1)/2,1])
        d=lambda j,v:m.diff(q,v,j)
        k=1/z**2
        center=d(3,0)-d(5,0)*k+d(7,0)*k**2
        cosine=-d(3,1)+d(5,1)*k-d(7,1)*k**2
        sine=(d(4,1)-d(6,1)*k)/z
        err=abs(h-(center+cosine*m.cos(z)+sine*m.sin(z)))
        largest=max(largest,err)
    assert largest<m.mpf('1e-34')
    print(m.nstr(p,12),'10 frequencies checked by polylogarithms, 8 direct transform integrals;',
          'largest transform discrepancy',m.nstr(largest,4))


def coordinates(p,t):
    rng=np.random.default_rng(31028)
    vals=[]
    for n in (2,4,10,32,64):
        gaps=[np.exp(.3*rng.normal(size=n)) for _ in range(15)]
        gaps.extend([1+.12*(-1)**np.arange(n),np.r_[np.ones(n-1)*.93,n-.93*(n-1)]])
        i,j=np.triu_indices(n,1)
        v=(j-i)/n
        def rep(u):
            return zeta(p,u)+zeta(p,1-u)
        def coul(u):
            return -digamma(u)-digamma(1-u)
        for g in gaps:
            pos=np.r_[0.,np.cumsum(g[:-1])]/sum(g)
            u=pos[j]-pos[i]
            val=t*np.sum(rep(u)-rep(v))/n**(p+1)+np.sum((-1)**(j-i)*(coul(u)-coul(v)))/n**2
            assert val>0
            vals.append(val)
    print(f'{p:.12g}: {len(vals)} positive coordinate energy differences, minimum {min(vals):.6g}')


if __name__=='__main__':
    for p,t,ep in [(m.mpf(4),m.mpf(15599)/(1000*m.pi**4),False),
                   (m.mpf(224)/55,m.log(2)/(m.mpf(224)/55*m.zeta(m.mpf(224)/55)),True)]:
        check_fourier(p,t,ep)
        coordinates(float(p),float(t))
