"""Independent checks for the p=3 strictly lower competitor (Python, SciPy)."""
from fractions import Fraction as F
from math import log, pi

import numpy as np
from scipy.optimize import brentq
from scipy.special import digamma, zeta


def odd_zeta(s):
    return (1 - 2.0**(-s)) * zeta(s, 1)


def dimer_t(p):
    return 2 * odd_zeta(3) / (p * (p + 1) * odd_zeta(p + 2))


def bulk_t(p):
    return log(2) / (p * zeta(p, 1))


def ordered_blocks(p, rho, sigma, n, blocks):
    """Original finite cutoff at blocks*n neighbors. Use occupied-gap counts."""
    period = n / rho
    excess = period - n / sigma
    i = np.arange(1, n + 1)
    w = i / n
    parity = np.where(i % 2, -1.0, 1.0)
    core = ionic = 0.0
    for j in range(blocks):
        a = j * period + i / sigma
        b = a + excess
        u = j * period + i / rho
        core += np.sum((1-w) * a**(-p) + w * b**(-p) - u**(-p))
        ionic += np.sum(parity * ((1-w)/a + w/b - 1/u))
    return 2 * (core + ionic)


def exact_series_difference(p, rho, sigma, n):
    """All images of each residue. Coulomb differences are absolutely summable."""
    period = n / rho
    excess = period - n / sigma
    i = np.arange(1, n + 1)
    parity = np.where(i % 2, -1.0, 1.0)
    w = i / n
    a = i / (sigma * period)
    b = a + excess / period
    core = np.sum((1-w)*zeta(p, a) + w*zeta(p, b) - zeta(p, w)) / period**p
    ionic = np.sum(parity * (digamma(w) - (1-w)*digamma(a) - w*digamma(b))) / period
    return 2 * (core + ionic)


def main():
    rho, sigma, n = F(21, 50), F(7, 16), 2048
    small_gap = 1/sigma
    large_gap = small_gap + n/rho - n/sigma
    assert (n-1)*small_gap + large_gap == n/rho
    assert F(66,125) <= 3*rho**2 <= F(57,100)
    bound = 2*((sigma**3-rho**3)*F(241,200) - (sigma-rho)*F(693,1000)) + 4*sigma/n
    assert bound < F(-1, 10000)
    result = exact_series_difference(3, float(rho), float(sigma), n)
    direct = ordered_blocks(3, float(rho), float(sigma), n, 500)
    assert result < float(bound) and abs(result-direct) < 1e-10
    cross = brentq(lambda p: dimer_t(p)-bulk_t(p), 2.1, 3.1, xtol=1e-14)
    print(f"2047 gaps = {small_gap}, final gap = {large_gap}")
    print(f"rational upper bound for the double-counted energy difference = {bound}")
    print(f"infinite image sum = {result:.14g}")
    print(f"ordered direct cutoff at {500*n:,} neighbors = {direct:.14g}")
    print(f"p=3: dimer rho = {dimer_t(3)**0.5:.12f}")
    print(f"p=3: bulk necessary rho = {bulk_t(3)**0.5:.12f}")
    print(f"p=3: general sufficient rho = {pi/24**0.5:.12f}")
    print(f"crossing of the two analytic lower bounds at p = {cross:.12f}")


if __name__ == "__main__":
    main()
