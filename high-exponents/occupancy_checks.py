"""Calibrated odd-gap lattices: compare the binary Fourier identity to periodic images."""
from math import log,pi
import numpy as np
from scipy.special import zeta
from physical_checks import differences,Z,T_STAR

def main():
    count=0; max_discrepancy=0.; sample_count=0
    for size in range(2,15,2):
        theta=2*pi*np.arange(size)/size
        C4=Z-pi**2*theta**2/12+pi*theta**3/12-theta**4/48
        coulomb=-np.log(np.maximum(abs(np.cos(theta/2)),1e-30));coulomb[size//2]=0.
        weights=coulomb-T_STAR*(Z-C4)
        for mask in range(1,(1<<size)-1):
            if mask.bit_count()%2: continue
            pos=np.array([k for k in range(size) if mask>>k & 1]); gaps=np.diff(np.r_[pos,pos[0]+size]);n=len(pos)
            if np.any(gaps%2==0): continue
            occ=np.zeros(size);occ[pos]=1; ot=np.fft.fft(occ);assert abs(ot[size//2])<1e-12
            boundary=np.sum(abs(occ-np.roll(occ,1)))
            delta=weights.dot(abs(ot)**2)/(size*n)
            bound=boundary*(.25-T_STAR*zeta(3))/(2*n)
            assert delta>bound-1e-11 and bound>0
            if count%11==0:
                dp,dc=differences(gaps);r=n/size
                exact=T_STAR*r**4*(Z+dp)+r*(-log(2)+dc)-(T_STAR*Z-log(2))
                max_discrepancy=max(max_discrepancy,abs(exact-delta));sample_count+=1
            count+=1
    assert max_discrepancy<3e-12
    print(f'{count} nonuniform occupied subsets (even lattice lengths 2 to 14); {sample_count} also compared to direct periodized coordinates.')
    print('Largest discrepancy between both energy calculations: %.3g' % max_discrepancy)
if __name__=='__main__':main()
