"""Exact rational lower bounds for the two density Fourier integrals.

Run with Python 3. No third-party packages. The proof of the reduction to
these polynomials is in the accompanying mathematical note.
"""
from fractions import Fraction as F
from math import comb, factorial

A = F(1, 4)
P = F(49, 12)
K = F(3907, 250)
PI_LO, PI_HI = F(314159265358979, 10**14), F(314159265358980, 10**14)
L_LO, L_HI = F(69314718055994, 10**14), F(69314718055995, 10**14)
ROOT_LO, ROOT_HI = F(943874, 10**6), F(943875, 10**6)

def atan_bounds(x):
    lower = sum((-1)**k*x**(2*k+1)/(2*k+1) for k in range(16))
    return lower, lower+x**33/33

def constants():
    l5, h5 = atan_bounds(F(1, 5))
    l239, h239 = atan_bounds(F(1, 239))
    assert PI_LO < 16*l5-4*h239 <= 16*h5-4*l239 < PI_HI
    l = 2*sum(F(1, (2*k+1)*3**(2*k+1)) for k in range(20))
    assert L_LO < l < l + F(2,41*3**41)*F(9,8) < L_HI
    assert ROOT_LO**12 < F(1,2) < ROOT_HI**12
    assert F(11,10)**12 < PI_LO

def eps_bounds():
    k = 2*(P-1)/P
    return 1-k*(1-ROOT_LO/16)*L_HI, 1-k*(1-ROOT_HI/16)*L_LO

def down(value, bits=80):
    scale = 2**bits
    return F((value.numerator*scale)//value.denominator, scale)

def pcoef(n, count=256):
    # Sum integrals below the tail of a decreasing positive function.
    h=2*n
    total=sum(down(F(1,k**h)) for k in range(1,count+1))
    total+=F(1,(h-1)*(count+1)**(h-1))
    return down(2*total/((h+1)*4**n))

def fractional_coeff(n):
    beta=P-4
    t_lo=90*L_LO/(P*PI_HI**4)
    x=PI_LO*beta/2
    sin_lo=x-x**3/6
    # Gamma(1-beta) >= 1 by Jensen on a unit exponential variable.
    lead=2*t_lo*PI_LO**3*F(11,10)*sin_lo
    rising=F(1)
    for j in range(2*n-4):
        rising*=1-beta+j
    tail=sum(F(1,k**(2*n-3)) for k in (1,3,5,7,9))
    return down(lead*(1-P/(2*n+1))*rising*tail/factorial(2*n))

def quartic_poly():
    eps=1-K/16
    b=4*eps
    c=[F(0) for _ in range(34)]
    c[1]=-4*eps
    c[3]-=4*K/72
    c[5]-=4*K/240
    for n in range(1,17):
        c[2*n+1]+=4*pcoef(n)
    for j in range(4):
        k=F((-1)**j*comb(3,j),2)
        c[j]+=k*A
        c[j+1]+=k*(b+3*A)
    return c

def endpoint_poly():
    lo,hi=eps_bounds()
    c=[F(0) for _ in range(2*34+1)]
    # Divide H_+ by (1-s)^2 after subtracting the endpoint tangent.
    base=[-hi]+[F(0)]*32
    for n in range(3,35):
        coeff=pcoef(n,24)+fractional_coeff(n)
        for j in range(n-2):
            base[1+j]+=(n-2-j)*coeff
    for j,v in enumerate(base):
        for k,b in enumerate((4,8,4)):
            c[1+2*j+k]+=b*v
    b_lo=4*lo
    c[0]+=A/2
    c[1]+=(b_lo+2*A)/2
    c[2]-=(b_lo+3*A)/2
    while c[-1]==0:
        c.pop()
    return c

def bernstein(c):
    d=len(c)-1
    return [sum(c[k]*F(comb(j,k),comb(d,k)) for k in range(j+1)) for j in range(d+1)]

def certified_leaves(b, lower, left=F(0), right=F(1), depth=0):
    if min(b)>lower:
        return [(left,right,min(b))]
    assert depth<16 and b[0]>lower and b[-1]>lower, (left,right)
    l=[b[0]]; r=[b[-1]]
    while len(b)>1:
        b=[(x+y)/2 for x,y in zip(b,b[1:])]
        l.append(b[0]); r.append(b[-1])
    mid=(left+right)/2
    return (certified_leaves(l,lower,left,mid,depth+1)+
            certified_leaves(r[::-1],lower,mid,right,depth+1))

def real_and_charge():
    elo,ehi=eps_bounds()
    assert 0<elo<ehi<F(1,40) and 0<1-K/16<F(1,40)
    assert min(K,90*L_LO/P*(P/2-1))>F(31,2)
    b=F(1,10)
    assert b+4*A<PI_LO**2/3
    assert 24*A+12*b<F(31,2)
    assert 72*A+26*b < F(31,2)+4*PI_LO**2/3/(1+F(7,5))
    assert 78*A+26*b < F(31,2)+4*PI_LO**2/3/(1+F(7,5)/F(3,2)**2)
    assert 48+72/PI_LO<72 and 18+24/PI_LO<26
    assert 1+9/(F(3,2)*PI_LO)**2 < F(30,24)**2
    assert 1+16/(F(3,2)*PI_LO)**2 < F(8,6)**2
    assert 15*L_LO>PI_HI**2

def obstruction_witness():
    # Rational enclosure for log(2 cos(pi/60)) from the alternating
    # cosine series and log(1-y) = -sum y^k/k.
    u=F(1,30); xl=PI_LO*u/2; xh=PI_HI*u/2
    cl=1-xh**2/2+xh**4/24-xh**6/720
    ch=1-xl**2/2+xl**4/24
    yl,yh=1-ch,1-cl
    loglo=L_LO-sum(yh**j/j for j in range(1,6))-yh**6/(6*(1-yh))
    loghi=L_HI-sum(yl**j/j for j in range(1,6))
    w=F(2,45)-u**2/12+u**3/12-u**4/48
    # Coarse bounds with strict separation from the physical void lower bound.
    assert (F(5430102704,10**10))**3 < loglo/(w*PI_HI**4)
    assert loghi/(w*PI_LO**4) < (F(5430102706,10**10))**3

if __name__=='__main__':
    constants(); real_and_charge(); obstruction_witness()
    for name,poly,lb in [('p=4',quartic_poly(),F(1,100000)),('p=49/12',endpoint_poly(),F(1,1000))]:
        leaves=certified_leaves(bernstein(poly),lb)
        print(f'{name}: degree {len(poly)-1}, lower bound {lb}, {len(leaves)} Bernstein intervals')
        for l,r,v in leaves:
            print(f'  [{l},{r}] minimum coefficient > {int(v*10**7)}/10000000')
    print('All exact rational assertions passed.')
