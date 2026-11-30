"""Numerical cross-checks of the all-period proof. Python 3, NumPy, SciPy, mpmath.
The analytic proofs and the two Lean files do not depend on floating point.
"""
from math import pi, log
import numpy as np
from mpmath import mp
from scipy.integrate import quad
from scipy.special import digamma, roots_legendre, zeta

L = log(2)
c = pi / 2
mp.dps = 45
root = mp.findroot(lambda p: 2*mp.log(2)*(p-1)*(1-2**(-p))-p, (4, 5))
exponents = (3., 4., 4.125, float(root))

def hermite_t(p):
    return 1/(2*(p-1)*(1-2**(-p))*zeta(p, 1))

def scalar_table():
    assert mp.mpf('4.21093041198') < root < mp.mpf('4.21093041200')
    print('p_switch', mp.nstr(root, 27))
    for p in [mp.mpf(3), mp.mpf(4), root, mp.mpf(5), mp.mpf(6)]:
        low = mp.log(2)/(p*mp.zeta(p))
        upper = low if p >= root else 1/(2*(p-1)*(1-2**(-p))*mp.zeta(p))
        print('p, critical coupling lower and upper, density lower and upper:',
              *(mp.nstr(a, 16) for a in [p, low, upper, low**(1/(p-1)), upper**(1/(p-1))]))

def hermite(x, sites, values, slopes):
    v = x-sites
    return np.sum((values+v*slopes)*np.sinc(v/2)**2)

def power_data(j, p):
    f = np.abs(j)**(-p)
    return f, -p*f/j

def real_space():
    grids = [np.r_[np.arange(-30000+a, 0, 2), np.arange(2-a, 30001, 2)].astype(float)
             for a in (0, 1)]
    points = (.08, .34, .79, 1.15, 1.7, 2.51, 3.75, 8.51, 19.75, 81.4)
    residuals = []
    margins = []
    for a,j in enumerate(grids):
        for s in (.003, .2, 1., 36.):
            f = 1/(j*j+s)
            slope = -2*j*f*f
            u = c*np.sqrt(s)
            for x in points:
                true = 1/(x*x+s)-hermite(x, j, f, slope)
                if a == 0:
                    eta = (u/np.sinh(u))**2
                    predicted = np.sinc(x/2)**2*((1-eta)/s+eta/(x*x+s))
                else:
                    predicted = np.cos(c*x)**2/np.cosh(u)**2/(x*x+s)
                residuals.append(abs(true-predicted))
        cval, cslope = power_data(j, 1.)
        for p in exponents:
            T = hermite_t(p)
            pf, ps = power_data(j, p)
            for x in points:
                phys = T*x**(-p)+(1-2*a)/x
                h = hermite(x, j, T*pf+(1-2*a)*cval, T*ps+(1-2*a)*cslope)
                if a == 0:
                    h += 2*(p-1)*T*zeta(p,1)*np.sinc(x/2)**2
                margins.append(phys-h)
    assert max(residuals) < 3e-11 and min(margins) > 0
    print('resolvent identities:', len(residuals), 'max absolute discrepancy:', max(residuals))
    print('minorant tests:', len(margins), 'smallest positive margin:', min(margins))
    return grids

def modes(p, t, n):
    # Fourier averages computed from an absolutely convergent repulsive series
    # and separate integrations of the Coulomb logarithmic derivatives.
    theta = pi-t
    z = zeta(p, 1)
    Cpi = -(1-2**(1-p))*z
    ns = n**(-p)
    X = np.dot(ns, np.cos(n*theta))
    Xt = np.dot(ns/n, np.sin(n*theta))
    C = np.dot(ns, np.cos(n*t))
    St = np.dot(ns/n, np.sin(n*t))
    P = quad(lambda u: 1-(u/2)/np.tan(u/2), 0, t, epsabs=2e-12)[0]/t
    Q = quad(lambda u: .5*u*np.tan(u/2), 0, t, epsabs=2e-12)[0]/t
    T = hermite_t(p)
    A, barA = X-Cpi, -Xt/t-Cpi
    W, barW = z-C, z-St/t
    return 4*t/pi*np.array((P+T*(A-p*barA), Q+T*(p*barW-W)))

def fourier_space(grids):
    nodes,weights = roots_legendre(230)
    xi,weights = (nodes+1)/4, weights/4
    ns = np.arange(1., 20001.)
    inverse_errors = []
    for p in exponents:
        T = hermite_t(p)
        vals = np.array([modes(p, pi*(1-2*f), ns) for f in xi])
        # The smallest values are O((1-2f)^3); the finite series only
        # resolves these away from the last few quadrature points.
        core = (xi > .002) & (xi < .495)
        assert np.all(vals[core] > 0)
        for a,j in enumerate(grids):
            hf = (vals[:,0]+(1-2*a)*vals[:,1])/2
            pf,ps = power_data(j,p)
            cf,cs = power_data(j,1.)
            for x in (.23,.92,1.,1.74,2.,2.83,5.3,10.25):
                inv = 2*np.dot(weights, hf*np.cos(2*pi*xi*x))
                direct = hermite(x, j, T*pf+(1-2*a)*cf, T*ps+(1-2*a)*cs)
                if a==0:
                    direct += 2*(p-1)*T*zeta(p,1)*np.sinc(x/2)**2
                inverse_errors.append(abs(inv-direct))
    assert max(inverse_errors)<4e-5
    print('spectral mesh:', len(exponents)*len(xi), 'two-channel evaluations')
    print('Fourier inversion vs real-space samples:', len(inverse_errors),
          'max absolute discrepancy:', max(inverse_errors))

def physical_excess(gaps, p, T):
    gaps = np.asarray(gaps, dtype=float)
    gaps = gaps/gaps.mean()
    n = len(gaps)
    x = np.r_[0.,np.cumsum(gaps[:-1])]
    i,j = np.triu_indices(n,1)
    u = (x[j]-x[i])/n
    v = (j-i)/n
    rep = (zeta(p,1)+(zeta(p,u)+zeta(p,1-u)).sum()/n)/n**p
    signed = np.sum((-1.)**(j-i)*(digamma(v)+digamma(1-v)-digamma(u)-digamma(1-u)))/n**2
    return T*(rep-zeta(p,1))+signed

def crack_excess(n, short, p, T):
    k = np.arange(1., n+1.)
    v = k/n
    a,b = short*v, short*v+1-short
    rep = np.dot(1-v,zeta(p,a))+np.dot(v,zeta(p,b))
    signed = np.sum((-1.)**k*(digamma(v)-(1-v)*digamma(a)-v*digamma(b)))/n
    return T*(rep/n**p-zeta(p,1))+signed

def physical_tests():
    rng = np.random.default_rng(821104)
    count=0
    margins=[]
    for n in (2,4,6,8,14,24,64):
        k=np.arange(n)
        shapes=[1+.45*(-1.)**k,1+.19*np.cos(2*pi*k/n),np.r_[np.ones(n-1),1+n/4]]
        for v in (.004,.09,.4,.8):
            shapes.extend([np.exp(rng.normal(0,v,n)) for _ in range(3)])
        for p in (*exponents,5.,6.,9.):
            T = hermite_t(p) if p<float(root) else L/(p*zeta(p,1))
            assert abs(physical_excess(np.ones(n),p,T))<4e-13
            for g in shapes:
                d=physical_excess(g,p,T)
                assert d>0, (p,n,d)
                margins.append(d)
                count+=1
    print('positive nonuniform physical comparisons:',count,'smallest excess:',min(margins))
    # Density just below the sharp p=6 coupling, arbitrary period allowed.
    p=6.
    T=.95*L/(p*zeta(p,1))
    short=.95**(1/(p-1))
    for n in (64,512,4096,65536):
        d=crack_excess(n,short,p,T)
        if n<=512:
            general=physical_excess(np.r_[[short]*(n-1),n-short*(n-1)],p,T)
            assert abs(d-general)<3e-13
        print('p=6, coupling at 95% of critical, single void N, energy excess:',n,d)
    assert d<0

def fractional_cosine_check():
    # The difference of periodized fractional powers is absolutely summable.
    # Its Hurwitz-zeta evaluation agrees with the Fourier polylogarithm.
    errors=[]
    for beta in (mp.mpf(1)/8,root-4,mp.mpf(13)/20):
        coeff=2**(-beta)*mp.sqrt(mp.pi)*mp.gamma((1-beta)/2)/mp.gamma(beta/2)
        h=mp.mpf(1)/2
        for f in (mp.mpf(1)/50,mp.mpf(43)/100,mp.mpf(4)/5,mp.mpf(97)/100):
            value=mp.re(mp.polylog(beta,-mp.exp(-1j*mp.pi*f))-mp.polylog(beta,-1))
            periodized=coeff*(2*mp.pi)**(beta-1)*(
                mp.zeta(1-beta,h-f/2)+mp.zeta(1-beta,h+f/2)-2*mp.zeta(1-beta,h))
            errors.append(abs(value-periodized))
    assert max(errors)<mp.mpf('1e-38')
    print('fractional cosine via spectral and periodized formulas:',len(errors),
          'max absolute discrepancy:',mp.nstr(max(errors),5))


def phase_tests():
    from itertools import product
    cells=0
    for n in (2,4,6):
        for g in product((1,3,5), repeat=n):
            D=sum(g)
            if D==n:
                continue
            occupied=np.zeros(D)
            occupied[np.r_[0,np.cumsum(g[:-1])]]=1
            u=np.fft.rfft(occupied)
            assert abs(u[-1])<1e-12 and max(abs(u[1:-1]))>1e-5
            cells+=1
    print('odd-gap occupation and strict interior Fourier mode:',cells,'finite cells')
    for p in (float(root),5.,6.,9.):
        z=zeta(p,1)
        critical=(L/(p*z))**(1/(p-1))
        rho=.8*critical
        T=rho**(p-1)
        ground=z*critical**p-L*critical
        uniform=z*rho**p-L*rho
        differences=[]
        for n in (64,512,4096,65536):
            excess=crack_excess(n,rho/critical,p,T)
            differences.append(rho*excess+uniform-ground)
        assert all(d>0 for d in differences) and differences[-1] < 2e-5
        print('low-density energy minus predicted infimum at .8 critical density, p:',p,
              'N=64,512,4096,65536:',differences)


if __name__=='__main__':
    scalar_table()
    grids=real_space()
    fourier_space(grids)
    physical_tests()
    phase_tests()
    fractional_cosine_check()
