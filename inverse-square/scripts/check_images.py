"""Independent numerical check using image sums (NumPy, SciPy and mpmath).
Run from any directory. Energy gaps below use the double-counted energy per particle.
"""
import numpy as np
from scipy.special import digamma, polygamma, zeta
import mpmath as mp

Z3 = 7 * zeta(3, 1) / 8
L = 28 * zeta(3, 1) / np.pi**4
slack = 3/16 - (np.pi**2/8 - 1 - 3*L*(Z3-1))
rng = np.random.default_rng(20261130)

def shell_differences(gaps):
    n = len(gaps)
    k = np.arange(1, n+1)
    pos = np.r_[0., np.cumsum(np.tile(gaps, 2))]
    start = np.arange(n)[:,None]
    spans = (pos[start+k]-pos[start])/n
    core = np.mean(np.sum((polygamma(1, spans)-polygamma(1,k/n))/n**2, axis=1))
    coulomb = np.mean(np.sum((-1.)**k*(digamma(k/n)-digamma(spans))/n, axis=1))
    return core, coulomb

def gap_check():
    count = 0
    min_ratio = float('inf')
    for n in (2,4,6,10,16,32,64,128):
        for scale in (.07,.35,1.,1.8):
            for _ in range(6):
                g = np.exp(rng.normal(0,scale,n))
                g /= g.mean()
                core, coulomb = shell_differences(g)
                phi = np.mean((g-1)**4/(g*(1+g)**2))
                ratio = (L*core+coulomb)/phi
                assert ratio >= slack-1.e-9, (n,scale,ratio)
                min_ratio = min(min_ratio, ratio)
                count += 1
    print(f"{count} seeded gap arrays, periods 2 through 128; minimum observed (L P + Q)/mean(phi) = {min_ratio:.10g}.")

def dimer_check():
    mp.mp.dps = 65
    zeta_odd = lambda s:(1-mp.mpf(2)**(-s))*mp.zeta(s)
    d = mp.mpf('0.002')
    true_L = zeta_odd(3)/(3*zeta_odd(4))
    def gap(rho):
        # Only the odd shells change. The y=d^2 series converges geometrically.
        y = d*d
        return 2*rho*sum(y**j*((2*j+1)*rho*zeta_odd(2*j+2)-zeta_odd(2*j+1))
                          for j in range(1,16))
    values = [gap(true_L+shift) for shift in map(mp.mpf,('-0.001','0','0.001'))]
    assert values[0]<0<values[1]<values[2]
    print("Two-gap competitor with d=0.002 at L-0.001, L, L+0.001:")
    print("  "+", ".join(mp.nstr(x,12) for x in values))
    print("Numerical checks are independent of the kernel proof.")

if __name__ == '__main__':
    gap_check()
    dimer_check()
