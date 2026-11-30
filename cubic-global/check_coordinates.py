"""Independent periodic-image and force checks. Requires NumPy and SciPy."""
from math import log, sqrt
import numpy as np
from scipy.integrate import quad
from scipy.special import digamma, zeta

L = log(2)
Z = zeta(3, 1)
T = L/(3*Z)
M_MIN = sqrt(3*T)
M_MAX = 2.1*M_MIN
REF = T*Z-L


def images(gaps, p):
    """One-sided P_p and net attraction B at the actual mean gap."""
    x = np.asarray(gaps)
    n, length = len(x), sum(x)
    assert n % 2 == 0 and min(x) > 0
    i, j = np.triu_indices(n, 1)
    pos = np.r_[0., np.cumsum(x[:-1])]/length
    u, v = pos[j]-pos[i], (j-i)/n
    rp = lambda v: zeta(p, v)+zeta(p, 1-v)
    co = lambda v: -digamma(v)-digamma(1-v)
    rep = zeta(p,1)*(n/length)**p+np.sum(rp(u)-rp(v))/(n*length**p)
    attraction = L*n/length-np.sum((-1.)**(j-i)*(co(u)-co(v)))/(n*length)
    return rep, attraction


def energy(x):
    p, b = images(x,3)
    return T*p-b


def balanced(s):
    return (1/s**2-2/(s+1)**2+1/(s+2)**2
            -1/s**4-2/(s+1)**4-1/(s+2)**4)


def penalty(g):
    c = np.clip(g, M_MIN, M_MAX)
    value = (c-1)**2/(100*c)
    if g < M_MIN:
        prim = lambda u: 1/u-M_MIN**2/(3*u**3)
        value += prim(M_MIN)-prim(g)
    elif g > M_MAX:
        value += quad(balanced, 2.1, g/M_MIN, epsabs=1e-12)[0]/M_MIN
    return value


def force_rectangle(x, bond, extent):
    """Sum complete four-term blocks across a bond. extent counts blocks per side."""
    n = len(x)
    idx = np.arange(1, 2*extent)
    left = np.r_[0., np.cumsum(x[(bond-idx) % n])]
    right = np.r_[0., np.cumsum(x[(bond+idx) % n])]
    s = x[bond]+left[::2,None]+right[None,::2]
    sl = x[bond]+left[1::2,None]+right[None,::2]
    sr = x[bond]+left[::2,None]+right[None,1::2]
    slr = x[bond]+left[1::2,None]+right[None,1::2]
    return np.sum(1/s**2-1/sl**2-1/sr**2+1/slr**2-
                  M_MIN**2*(1/s**4+1/sl**4+1/sr**4+1/slr**4))


def check_free(rng):
    count = moves = 0
    smallest = float('inf')
    for n in (2,4,6,10,24,48,80):
        cases = [np.full(n,g) for g in (.4,.75,M_MIN,1.,M_MAX,1.6,2.2)]
        cases += [np.resize([.75,1.6],n), np.resize([.4,4.],n),
                  np.r_[np.full(n-1,1.),.05], np.r_[np.full(n-1,1.),50.]]
        cases += [rng.uniform(.75,1.6,n) for _ in range(14)]
        cases += [np.clip(rng.lognormal(0,.9,n),.04,30.) for _ in range(15)]
        for num,x in enumerate(cases):
            v = energy(x)
            error = v-REF-np.mean([penalty(g) for g in x])
            assert error >= -1e-9*max(1.,abs(v)), (n,x,error)
            if np.ptp(x)>1e-5:
                smallest = min(smallest,error)
            # Explicitly re-evaluate each moved coordinate in selected non-uniform cells.
            if n<=24 and num in (8,9,10,25,26,27):
                y, before = x.copy(), v
                for predicate, bound in [(lambda g:g<M_MIN,M_MIN),(lambda g:g>M_MAX,M_MAX)]:
                    for i in range(n):
                        g = y[i]
                        if predicate(g):
                            y[i] = bound
                            after = energy(y)
                            assert after < before and abs(g-bound)>1e-12
                            before = after
                            moves += 1
            count += 1
    print(f'Free-scale inequality with the all-gap penalty: {count} cells, N=2,4,6,10,24,48,80.')
    print(f'Minimum surplus among sampled nonuniform cells: {smallest:.9g}.')
    print(f'Successive gap changes independently recomputed: {moves}.')


def check_forces():
    count, err = 0, 0.
    for n in (2,6,10):
        for bond in (0,n-1):
            for g in (.55,.95,1.61,3.2):
                x = .86+.34*(1+np.sin(np.arange(n)*1.7))
                x[bond] = g
                step = 2e-5
                x[bond] += step
                plus = energy(x)
                x[bond] -= 2*step
                minus = energy(x)
                x[bond] = g
                fd = n*(plus-minus)/(2*step)
                f1, f2 = (force_rectangle(x,bond,k) for k in (96,192))
                extrapolated = (4*f2-f1)/3
                error = abs(extrapolated-fd)
                assert error < 2e-7, (n,bond,g,error)
                if g<M_MIN: assert fd<0
                if g>M_MAX: assert fd>0
                err = max(err,error)
                count += 1
    print(f'Cross-bond forces against independent image-energy derivatives: {count}, max absolute difference {err:.3g}.')


def check_pressure(rng):
    count = 0
    for p in (3.,3.05,3.5,4.,5.25):
        star = (L/(p*zeta(p,1)))**(1/(p-1))
        for ratio in (.65,1.,1.25):
            rho = ratio*star
            for n in (2,6,16,40):
                for _ in range(4):
                    g = rng.lognormal(0,.40,n)
                    g /= g.mean()*rho
                    rep,b = images(g,p)
                    r = (rep/zeta(p,1))**(1/p)
                    target = max(rho,star)
                    assert b<L*r and r>=rho and rep-b>zeta(p,1)*target**p-L*target
                    count += 1
        print(f'p={p:g}, rho_*={star:.15f}')
    print(f'Fixed-density and shape inequalities in periodic images: {count} cells.')


def check_cracks():
    for p in (3.,4.):
        zp = zeta(p,1)
        star = (L/(p*zp))**(1/(p-1))
        rho = .8*star
        uniform = zp*rho**p-L*rho
        best = zp*star**p-L*star
        errors = []
        for n in (32,128,512,2048,8192):
            k = np.arange(1,n)
            u, v = .8*k/n, k/n
            rp = lambda x: zeta(p,x)+zeta(p,1-x)
            co = lambda x: -digamma(x)-digamma(1-x)
            length = n/rho
            delta = (np.sum((n-k)*(rp(u)-rp(v)))/(n*length**p)
                     + np.sum((n-k)*(-1.)**k*(co(u)-co(v)))/(n*length))
            errors.append(uniform+delta-best)
        assert all(a>b>0 for a,b in zip(errors,errors[1:]))
        assert errors[-1]<uniform-best
        print(f'One long gap, rho=0.8 rho_*, p={p:g}, N=32,128,512,2048,8192; '
              f'energy above the infimum: '+', '.join(f'{v:.6g}' for v in errors))


def check_reverse_force():
    # One gap varies, the other N-1 stay at unit spacing. Count pairs by index difference.
    for p,g in [(1.5,24),(2.,80),(2.5,10000)]:
        n = 2*g
        zp = zeta(p,1)
        coupling = L/(p*zp)
        bound = 1/g**2-p*coupling*g**2/(3*g)**(p+1)
        assert bound < 0
        k = np.arange(1,n)
        v = k/n
        rp = lambda x: zeta(p,x)+zeta(p,1-x)
        co = lambda x: -digamma(x)-digamma(1-x)
        def one_gap(cell_gap):
            length = n-1+cell_gap
            rho = n/length
            u = k/length
            rep = zp*rho**p+np.sum((n-k)*(rp(u)-rp(v)))/(n*length**p)
            ionic = -L*rho+np.sum((n-k)*(-1.)**k*(co(u)-co(v)))/(n*length)
            return n*(coupling*rep+ionic)
        step = 1e-4*g
        measured = (one_gap(g+step)-one_gap(g-step))/(2*step)
        assert measured < bound
        print(f'Force reversal p={p:g}, N={n}, g={g}: image derivative {measured:.9g}, '
              f'analytic upper bound {bound:.9g}.')


if __name__ == '__main__':
    rng = np.random.default_rng(300110)
    print(f'T*={T:.15f}, clipping interval [{M_MIN:.15f}, {M_MAX:.15f}]')
    check_free(rng)
    check_forces()
    check_pressure(rng)
    check_cracks()
    check_reverse_force()
