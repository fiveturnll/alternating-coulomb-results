"""Floating-point coordinate checks and an exploratory search in finite open chains."""
from math import log
from pathlib import Path
import sys
import numpy as np
from scipy.special import zeta
from scipy.optimize import minimize
sys.dont_write_bytecode = True
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'subcubic'))
from check_images import images,neighbor_sum,one_crack

L=log(2)


def periodic():
    p=2.85
    t=L/(p*zeta(p))
    m=(p*t)**(1/(p-1))
    a=m*1.15017
    c=m*1.8
    rng=np.random.default_rng(57020)
    count=moves=raw=fixed=0
    for n in (2,4,6,8,16,32,64):
        cells=[np.ones(n),np.resize([a,c],n),np.resize([m,12*m],n),
               np.r_[np.full(n-1,m),1000.],np.r_[np.ones(n-1),.05]]
        cells.extend(rng.uniform(.7,1.7,n) for _ in range(10))
        cells.extend(np.clip(rng.lognormal(.1,1.5,n),.04,150.) for _ in range(10))
        for ix,x in enumerate(cells):
            pp,bb=images(x,p)
            e=t*pp-bb
            f=np.clip(x,a,c)
            fp,fb=images(f,p)
            assert e>=t*fp-fb-5e-10
            assert t*fp-fb>=t*zeta(p)-L-5e-10
            moves+=int(np.any(f!=x))
            if ix in (1,2) and n in (2,8,32):
                pp2,bb2=neighbor_sum(x,p)
                assert abs(pp2-pp)<=min(x)**-p*3000**(1-p)/(p-1)+1e-10
                assert abs(bb2-bb)<=1/(3001*min(x))+1e-10
                raw+=1
            for q in (2.85,2.86,2.875,2.89,2.9):
                z=zeta(q); rs=(L/(q*z))**(1/(q-1))
                rho=rs*(.8,1.,1.2)[ix%3]
                pp,bb=images(x/(x.mean()*rho),q)
                assert bb/L<=(pp/z)**(1/q)+2e-10
                assert pp-bb>=z*max(rs,rho)**q-L*max(rs,rho)-2e-10
                fixed+=1
            count+=1
    rs=t**(1/(p-1))
    ns=(8,32,128,512,2048,8192)
    excess=[one_crack(n,.8*rs,p)-(zeta(p)*rs**p-L*rs) for n in ns]
    assert min(excess)>0 and all(a>b for a,b in zip(excess,excess[1:]))
    print('Periodic cells, changed cells, fixed-density comparisons, direct shell comparisons:',count,moves,fixed,raw)
    print('One growing gap, periods',ns,'energy excesses',*(f'{v:.9g}' for v in excess))


def open_energy(p,n):
    t=L/(p*zeta(p))
    i,j=np.triu_indices(n,1)
    sign=(-1.)**(j-i)
    def objective(x):
        pos=np.r_[0.,np.cumsum(x)]
        r=pos[j]-pos[i]
        pot=t*r**-p+sign/r
        force=-p*t*r**(-p-1)-sign/r**2
        net=np.bincount(i,force,minlength=n)-np.bincount(j,force,minlength=n)
        return pot.sum()/n-(t*zeta(p)-L),net.cumsum()[:-1]/n
    return objective


def search():
    rng=np.random.default_rng(57021)
    cases=(2,3,4,5,6,8,10,16,24,32,48,64,96,128)
    for p in (2.799,2.8,2.82,2.85):
        best=(float('inf'),0)
        attempts=converged=0
        for n in cases:
            fun=open_energy(p,n)
            seeds=[np.ones(n-1),np.resize([.74,1.45],n-1),
                   np.resize([.74,3.],n-1),rng.uniform(.70,2.1,n-1)]
            for x in seeds:
                res=minimize(fun,x,jac=True,bounds=[(.4,100.)]*(n-1),method='L-BFGS-B',
                             options={'ftol':1e-13,'gtol':2e-10,'maxiter':250})
                attempts+=1
                converged+=int(res.success)
                best=min(best,(res.fun,n))
        print(f'Open-chain search p={p}: {attempts} starts, {converged} optimizer successes, smallest sampled excess {best[0]:.10g} at n={best[1]}',flush=True)


if __name__=='__main__':
    periodic()
    search()
