"""Prove simultaneous scalar bounds using outward-rounded, 80-bit intervals."""
import csv
from fractions import Fraction
from pathlib import Path
import interval_base as b

S = b.SCALE
LENGTHS = (1, 2, 3)

def calculate(directory):
    cdf = b.cdf_lower()
    factors, d = {}, {}
    cross = []
    q3 = b.powers(Fraction(3))
    for length in LENGTHS:
        z = b.powers(Fraction(length))
        d[length] = b.d_lower(Fraction(length))
        factors[length] = [c*(S-q.hi)**2 if q.hi<S else 0
                           for c,q in zip(cdf,z)]
        total = 0
        for j,coef in enumerate(factors[length]):
            psi = min(S, (S-q3[j+1].hi)*4*b.STEP//(3*(j+1)))
            total += coef*d[length][j]*psi**2
        cross.append(total//(2*b.STEP*S**5))
    rows, minima = [], [None]*3
    for low,high in b.cells():
        small = high is not None and high <= 1
        lower_h, upper_h = (high,low) if small else (low,high)
        w = b.w_scaled(lower_h,small)
        f2 = [(v.lo*b.STEP//(j+1))**2 for j,v in enumerate(w[1:])]
        dh = b.d_lower(low)
        upper = b.upper_a(b.w_scaled(upper_h,small))
        lower = []
        for ix,length in enumerate(LENGTHS):
            total = sum(a*f*(2*x+y) for a,f,x,y in zip(factors[length],f2,dh,d[length]))
            bound = total//(4*b.STEP*S**5)
            lower.append(bound)
            ratio = Fraction(bound*S,upper**2)
            if minima[ix] is None or ratio < minima[ix][0]:
                minima[ix] = (ratio,low,high)
        rows.append((str(low),str(high) if high is not None else 'infinity',upper,*lower))
    with (directory/'sparse.csv').open('w',newline='') as f:
        csv.writer(f,lineterminator='\n').writerows(rows)
    with (directory/'cross.csv').open('w',newline='') as f:
        csv.writer(f,lineterminator='\n').writerows(zip(LENGTHS,cross))
    for length,(minimum,lo,hi),k in zip(LENGTHS,minima,cross):
        effective = minimum + Fraction(k,2*S)
        c0,k0 = {1:(168,69),2:(249,116),3:(268,135)}[length]
        assert minimum > Fraction(c0,1000) and Fraction(k,S)>Fraction(k0,1000)
        assert 2*c0>=k0 and effective > {1:Fraction(1,5),2:Fraction(3,10),3:Fraction(1,3)}[length]
        print(f'separation {length}, cells {len(rows)}, diagonal lower {minimum*10**8//1}/1e8 at [{lo},{hi}], cross lower {k*10**8//S}/1e8, effective lower {effective*10**8//1}/1e8')
    assert 125*b.LOG2.lo > 72*b.ZETA3.hi
    assert 3*b.LOG2.lo > 2*S
    print('24/125 < log(2)/(3*zeta(3)); 1/(2*log(2)) < 3/4.')
if __name__ == '__main__':
    calculate(Path(__file__).resolve().parent)
