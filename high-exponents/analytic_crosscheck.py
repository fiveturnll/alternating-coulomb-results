"""Independent real/Fourier formula checks. Numerical, outside the proof."""
import mpmath as m
from verify import endpoint_poly,quartic_poly
m.mp.dps=42
s0=m.mpf(49)/12

def mpfrac(q):
    return m.mpf(q.numerator)/q.denominator

def test(p,t,coeff,endpoint):
    a=m.mpf(1)/4; zeta=m.zeta(p); L=m.log(2)
    e=1-2*(p-1)*t*(1-m.power(2,-p))*zeta; b=4*e
    maxerr=0; margins=[]
    for x in (m.mpf('.16'),m.mpf('.7'),m.mpf('1.17'),m.mpf('2.8'),m.mpf('6.25')):
        z=m.pi*x; sinc=m.sin(z)/z
        f=b/z**2-(b*(18+6*m.cos(z)-24*sinc)+a*(48+24*m.cos(z)-72*sinc))/z**4
        integral=-m.quad(lambda v:(1-v)**3*(a+(b+3*a)*v)*m.cos(z*v),[0,1]); maxerr=max(maxerr,abs(f-integral))
    for u in map(m.mpf,['.0003','.01','.038','.085','.13','.29','.54','.71','.94','.997']):
        th=m.pi*u; w=1-u; ph=m.exp(1j*th); Y=-m.log(2*m.cos(th/2)); cp=m.re(m.polylog(p,ph))
        base=4*(w*((p-1)*t*zeta+t*cp+Y)+(p*t*m.im(m.polylog(p+1,ph))+m.im(m.polylog(2,-ph)))/m.pi)
        hp=base+u**3*(a+(b+3*a)*w)/2
        bound=m.polyval([mpfrac(q) for q in reversed(coeff)],w)*(u**2 if endpoint else 1)
        margins.append(hp-bound)
    assert maxerr<m.mpf('1e-36') and min(margins)>0
    print('p='+m.nstr(p,10)+', 5 real inversions and 10 independent Fourier comparisons passed; max inversion discrepancy '+m.nstr(maxerr,4))
if __name__=='__main__':
    test(m.mpf(4),m.mpf(3907)/(250*m.pi**4),quartic_poly(),False)
    test(s0,m.log(2)/(s0*m.zeta(s0)),endpoint_poly(),True)
