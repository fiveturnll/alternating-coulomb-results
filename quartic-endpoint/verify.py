"""Reconstruct and certify the continuous inequalities using exact fractions (Python 3)."""
from fractions import Fraction as F
from math import comb, factorial, lcm
from pathlib import Path
import endpoint as ep
import argparse


class Poly(tuple):
    """Power-basis polynomials ordered by increasing degree."""
    def __new__(cls, values=(0,)):
        if isinstance(values, (int, F)):
            values = [values]
        values = [F(v) for v in values]
        while len(values) > 1 and values[-1] == 0:
            values.pop()
        return super().__new__(cls, values or [F(0)])

    def __add__(self, other):
        other = Poly(other)
        return Poly((self[j] if j < len(self) else 0) + (other[j] if j < len(other) else 0)
                    for j in range(max(len(self), len(other))))
    __radd__ = __add__

    def __neg__(self):
        return Poly(-v for v in self)

    def __sub__(self, other):
        return self + (-Poly(other))

    def __rsub__(self, other):
        return Poly(other) + (-self)

    def __mul__(self, other):
        other = Poly(other)
        out = [F(0)] * (len(self) + len(other) - 1)
        for i, a in enumerate(self):
            for j, b in enumerate(other):
                out[i+j] += a*b
        return Poly(out)
    __rmul__ = __mul__

    def __truediv__(self, scalar):
        return self * (F(1)/scalar)

    def __pow__(self, exponent):
        assert isinstance(exponent, int) and exponent >= 0
        result = Poly(1)
        for _ in range(exponent):
            result = result * self
        return result

    def at(self, value):
        result = 0
        for a in reversed(self):
            result = result*value + a
        return result

    def derivative(self, n):
        result = self
        for _ in range(n):
            result = Poly(j*result[j] for j in range(1, len(result)))
        return result

    def moment(self, k):
        return sum(a / (j+k+1) for j, a in enumerate(self))


X = Poly([0, 1])
K = F(15599, 1000)
M = F(12337, 1250)  # strictly below pi^2
B = 4 - K/4
A = F(21, 50)
R = Poly([A, B+3*A, F(8, 5), F(4, 5), F(3, 5)])
Q = (1-X)**3 * R


def pi_squared_bound():
    def arctan(x):
        lo = sum((-1)**j * x**(2*j+1)/(2*j+1) for j in range(14))
        return lo, lo + x**29/29
    lo5, _ = arctan(F(1, 5))
    _, hi239 = arctan(F(1, 239))
    lower = 16*lo5-4*hi239
    assert lower > 0 and lower**2 > M


def polynomials():
    zeta1 = M/6
    zeta2 = M*M/90
    series = Poly(0)
    for n in range(1, 17):
        z = (zeta1 if n == 1 else zeta2 if n == 2
             else sum(F(1, j**(2*n)) for j in range(1, 9)))
        series += 2*z*X**(2*n)/((2*n+1)*4**n)
    density = 4*X*(-B/4 + series - K*(X**2/72+X**4/240)) + Q/2
    charge = M/3 + 4*K*(F(1, 36)-X**2/240) - R.at(1-X)

    quartic_space=distance_bounds(Q, B, K, K/3, 4*K)
    polynomials = {'density':density,'charge':charge}
    polynomials.update({'quartic'+key:value for key,value in quartic_space.items()})
    return polynomials


def distance_bounds(q, b, odd_const, even_const, even_inv):
    # y=z^2 on z in [0,12]. The integral of Q(u) cos(zu) is
    # enclosed by the degree-44 and degree-46 Taylor polynomials.
    y = 144*X
    def finite_h(order):
        cosine_integral = Poly(0)
        for j in range(order+1):
            cosine_integral += (-1)**j * q.moment(2*j) * y**j / factorial(2*j)
        return b*y + y**2 * cosine_integral
    upper = finite_h(22)
    lower = finite_h(23)
    even_small = ((lower+even_const)*y+even_inv)*(y+4*M/5) + (8*M/3)*y**2
    odd_small = (odd_const-upper)*(y+7*M/5) + (4*M/3)*y

    # t=z^(-2) on z in [12,infinity). The exact transform is
    # center(t)+cc(t)*cos(z)+sqrt(t)*ss(t)*sin(z).
    t = X/144
    d = {j: (q.derivative(j).at(0), q.derivative(j).at(1)) for j in range(3, 8)}
    center = d[3][0] - d[5][0]*t + d[7][0]*t**2
    cc = -d[3][1] + d[5][1]*t - d[7][1]*t**2
    ss = d[4][1] - d[6][1]*t
    amp2 = cc**2 + t*ss**2
    de = 1 + 4*M*t/5
    do = 1 + 7*M*t/5
    ed = (center+even_const+even_inv*t)*de + 8*M/3
    od = (odd_const-center)*do + 4*M/3
    return {'EvenSmall':even_small, 'OddSmall':odd_small, 'EvenTailSign':ed, 'OddTailSign':od,
            'EvenTailSquare':ed**2-amp2*de**2, 'OddTailSquare':od**2-amp2*do**2}



def fractional_polynomials():
    p=ep.P
    delta=(p-4)/2
    lo,hi=ep.b_bounds(p)
    assert 0<lo<hi and max(abs(hi-ep.B_CENTER),abs(lo-ep.B_CENTER))<F(1,1000)
    assert 90*ep.LL/p>15 and 15*(1+delta)>F(31,2)
    assert ep.power_bounds(F(3,8),delta)[0]>F(4,5)
    assert ep.power_bounds(4,-delta)[0]>F(5,6)
    def r_at(b):
        return Poly([ep.AL, b+3*ep.AL, ep.D2])
    assert r_at(hi).at(1)<M/3
    midq=(1-X)**3*r_at(ep.B_CENTER)
    bounds = distance_bounds(midq,ep.B_CENTER,F(31,2)-F(1,20),4-F(1,20),50)
    coeffs=ep.coefficients(p,240,50)
    y=X**2
    # Insert powers s^(2j) directly, avoiding rounding in composition.
    base=Poly(coeffs[i//2] if i%2==0 else 0 for i in range(2*len(coeffs)-1))
    den=4*X*(1+X)**2*(-hi/4+y*base)+(1-X)*r_at(lo)/2
    result={'fractionalDensity':den}
    result.update({'fractional'+key:value for key,value in bounds.items()})
    return result


def bernstein(poly):
    n = len(poly)-1
    return [sum(poly[i]*F(comb(k, i),comb(n, i)) for i in range(k+1)) for k in range(n+1)]


def certify(b, left=F(0), right=F(1), depth=0):
    if min(b)>0:
        return [(left, right, min(b))]
    if depth >= 20 or b[0] <= 0 or b[-1] <= 0:
        raise ValueError(f'positivity failed on [{left}, {right}]')
    l, r = [b[0]], [b[-1]]
    while len(b)>1:
        b = [(x+y)/2 for x,y in zip(b, b[1:])]
        l.append(b[0])
        r.append(b[-1])
    mid = (left+right)/2
    return certify(l, left, mid, depth+1) + certify(r[::-1], mid, right, depth+1)


def int_data(poly):
    den = lcm(*(a.denominator for a in poly))
    return [int(a*den) for a in poly], den


def lean_data(polys):
    rows = ['-- Generated by verify.py from exact rational coefficients.',
            '-- Each list is multiplied by the displayed positive common denominator.',
            'import Init', '', 'namespace QuarticRefinement', '']
    for name, poly in polys.items():
        integers, den = int_data(poly)
        rows.extend([f'-- denominator {den}', f'def {name} : List Int := {integers}', ''])
    rows.append('end QuarticRefinement')
    return '\n'.join(rows)+'\n'


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--emit-lean', action='store_true')
    args = parser.parse_args()
    pi_squared_bound()
    assert R[0]>0 and all(c>=0 for c in R)
    assert Q.at(1)==Q.derivative(1).at(1)==Q.derivative(2).at(1)==0
    assert Q.derivative(1).at(0)==B
    ep.global_constants()
    polys = polynomials() | fractional_polynomials()
    data = Path(__file__).with_name('QuarticData.lean')
    if args.emit_lean:
        data.write_text(lean_data(polys), encoding='utf-8')
    elif data.read_text(encoding='utf-8') != lean_data(polys):
        raise ValueError('Lean coefficients differ from the exact construction')
    for name, p in polys.items():
        intervals = certify(bernstein(p))
        print(f'{name}: degree {len(p)-1}, {len(intervals)} intervals; minimum coefficient >= '
              f'{int(min(v for _,_,v in intervals)*10**8)}/100000000')
        print('  ' + ', '.join(f'[{l},{r}]' for l,r,_ in intervals))
