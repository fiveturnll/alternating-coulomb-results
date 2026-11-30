"""Recreate the Lean polynomial data, rounding every monomial down."""
from pathlib import Path
from verify import endpoint_poly, quartic_poly
SCALE=10**10

def lean_list(c):
    ns=[(x*SCALE).__floor__() for x in c]
    chunks=[', '.join(str(x) for x in ns[i:i+6]) for i in range(0,len(ns),6)]
    return '['+',\n   '.join(chunks)+']'

if __name__=='__main__':
    root=Path(__file__).resolve().parent
    text='''import Init

/- Coefficients in ascending degree. Divide by 10^10. Each coefficient
   is rounded down from the analytic lower polynomial by verify.py. -/
namespace ChainCertificate
'''
    for name,c in [('quartic',quartic_poly()),('fractional',endpoint_poly())]:
        text+=f'\ndef {name} : List Int :=\n  '+lean_list(c)+'\n'
    text+='\nend ChainCertificate\n'
    (root/'ChainData.lean').write_text(text)
