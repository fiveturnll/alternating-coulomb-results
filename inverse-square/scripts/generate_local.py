"""Generate verified polynomial certificates for two rational inequalities.

The output proofs check every identity with Lean's ring normalizer. SymPy
only proposes coefficients; a bad coefficient makes the Lean build fail.
"""
import argparse
from pathlib import Path
import sympy as S

a,b,u,v=S.symbols("a b u v")
phi=lambda x:(x-1)**4/(x*(x+1)**2)
avg=(phi(a)+phi(b))/2
mean=(1/a+1/b)/2
sq=(mean-1)**2+(mean-1/(a+b)-S.Rational(1,2))**2
even=(a+b-2)**2/(4*(a+b))
expr=[4*avg-mean*((a-b)/(a+b))**4, sq/3+S.Rational(2,5)*even-S.Rational(3,16)*avg]
names=["contrast","margin"]
charts=[(1+u,1,1+u+v,1),(1,1+u+v,1,1+u),
        (1,1+u,1+u+v,1),(1,1+u+v,1+u,1)]
labels=["big","small","crossA","crossB"]

def lean(f):
    return str(f).replace('**','^')

def mon(x,d):
    return '' if d==0 else x if d==1 else f'{x}^{d}'

header='''import CoulombChain.GlobalPairs

/-! Local inequalities for sharp global crystallization. All polynomial
identities are checked in the kernel. The four charts cover all positive
pairs up to reflection. -/
noncomputable section
namespace CoulombChain.GlobalPairs

def phi (a : ℝ) : ℝ := (a-1)^4/(a*(1+a)^2)
def meanPhi (a b : ℝ) : ℝ := (phi a+phi b)/2
def contrastCost (a b : ℝ) : ℝ := ((1/a+1/b)/2)*((a-b)/(a+b))^4
def evenCost (a b : ℝ) : ℝ := (a+b-2)^2/(4*(a+b))

private theorem positiveCharts {P : ℝ → ℝ → Prop} (symm : ∀ a b, P a b → P b a)
    (big : ∀ u v : ℝ, 0≤u → 0≤v → P (1+u) (1+u+v))
    (small : ∀ u v : ℝ, 0≤u → 0≤v → P (1/(1+u+v)) (1/(1+u)))
    (crossA : ∀ u v : ℝ, 0≤u → 0≤v → P (1/(1+u)) (1+u+v))
    (crossB : ∀ u v : ℝ, 0≤u → 0≤v → P (1/(1+u+v)) (1+u))
    {a b : ℝ} (ha : 0<a) (hb : 0<b) : P a b := by
  have ordered (a b : ℝ) (ha : 0<a) (hb : 0<b) (hab : a≤b) : P a b := by
    by_cases above : 1≤a
    · have h := big (a-1) (b-a) (by linarith) (by linarith)
      convert h using 1 <;> ring
    by_cases below : b≤1
    · have hu : 0≤1/b-1 := sub_nonneg.mpr ((one_le_div hb).mpr below)
      have hv : 0≤1/a-1/b := sub_nonneg.mpr (one_div_le_one_div_of_le ha hab)
      have h := small _ _ hu hv
      rw [show 1+(1/b-1)+(1/a-1/b)=1/a by ring,show 1+(1/b-1)=1/b by ring] at h
      simpa using h
    have hu : 0≤1/a-1 := sub_nonneg.mpr ((one_le_div ha).mpr (by linarith))
    have hv : 0≤b-1 := by linarith
    by_cases h : 1/a-1≤b-1
    · have g := crossA _ _ hu (sub_nonneg.mpr h)
      rw [show 1+(1/a-1)+(b-1-(1/a-1))=b by ring,show 1+(1/a-1)=1/a by ring] at g
      simpa using g
    · have g := crossB _ _ hv (sub_nonneg.mpr (le_of_not_ge h))
      rw [show 1+(b-1)+(1/a-1-(b-1))=1/a by ring,show 1+(b-1)=b by ring] at g
      simpa using g
  rcases le_total a b with hab|hba
  · exact ordered a b ha hb hab
  · exact symm _ _ (ordered b a hb ha hba)

set_option maxHeartbeats 5000000
'''
out=[header]
for j,E in enumerate(expr):
    F,den=S.fraction(S.factor(E)); name=names[j];poly=S.Poly(F,a,b)
    da,db=poly.degree(a),poly.degree(b)
    assert da==db
    terms=[]
    for (i,k),coef in poly.terms():
        factors=[mon('a',i),mon('c',da-i),mon('b',k),mon('d',db-k)]
        terms.append(' * '.join([str(abs(coef))]+[z for z in factors if z]))
        if coef<0: terms[-1]='- '+terms[-1]
        elif len(terms)>1: terms[-1]='+ '+terms[-1]
    out.append(f'private def {name}P (a c b d : ℝ) : ℝ :=\n  '+'\n  '.join(terms)+'\n')
    out.append(f'''private theorem {name}Transfer {{a b c d : ℝ}} (hc : 0<c) (hd : 0<d)
    (h : 0≤{name}P a c b d) : 0≤{name}P (a/c) 1 (b/d) 1 := by
  have eq : c^{da}*d^{db}*{name}P (a/c) 1 (b/d) 1={name}P a c b d := by
    unfold {name}P
    field_simp [hc.ne',hd.ne']
    ring
  rw [←eq] at h
  exact nonneg_of_mul_nonneg_right h (by positivity)
''')
    for idx,chart in enumerate(charts):
        A,C,B,D=chart
        P=S.Poly(sum(coef*A**i*C**(da-i)*B**k*D**(db-k) for (i,k),coef in poly.terms()),u,v)
        square = 64*u**2*(u**2-v)**2 if (j,idx)==(0,3) else (2944+6304*u)*(u**2-v)**2 if (j,idx)==(1,2) else 0
        Q=P-S.Poly(square,u,v)
        assert all(c>=0 for c in Q.coeffs())
        # Horner for each v coefficient and the outer variable u, without large expanded proof terms
        rest=lean(S.horner(Q.as_expr(),[u,v]))
        # Keep the ordering of the chart arguments used by the Lean theorem.
        arg=['(1+u) 1 (1+u+v) 1','1 (1+u+v) 1 (1+u)','1 (1+u) (1+u+v) 1','1 (1+u+v) (1+u) 1'][idx]
        out.append(f'''private theorem {name}_{labels[idx]} (u v : ℝ) (hu : 0≤u) (hv : 0≤v) :
    0≤{name}P {arg} := by
  have eq : {name}P {arg} =
    {lean(square)} + ({rest}) := by unfold {name}P; ring
  rw [eq]
  positivity
''')
    out.append(f'''private theorem {name}Nonneg {{a b : ℝ}} (ha : 0<a) (hb : 0<b) :
    0≤{name}P a 1 b 1 := by
  apply positiveCharts (P:=fun r s => 0≤{name}P r 1 s 1) _ _ _ _ _ ha hb
  · intro r s h
    have e : {name}P r 1 s 1={name}P s 1 r 1 := by unfold {name}P; ring
    rwa [←e]
  · exact {name}_big
  · intro u v hu hv
    exact {name}Transfer (by positivity) (by positivity) ({name}_small u v hu hv)
  · intro u v hu hv
    simpa using {name}Transfer (by positivity) (by norm_num) ({name}_crossA u v hu hv)
  · intro u v hu hv
    simpa using {name}Transfer (by positivity) (by norm_num) ({name}_crossB u v hu hv)
''')
    lhs=['contrastCost a b ≤ 4*meanPhi a b','(3/16:ℝ)*meanPhi a b ≤ pairSquare a b/3+(2/5)*evenCost a b'][j]
    diff=['4*meanPhi a b-contrastCost a b','pairSquare a b/3+(2/5)*evenCost a b-(3/16)*meanPhi a b'][j]
    out.append(f'''theorem {name}_bound {{a b : ℝ}} (ha : 0<a) (hb : 0<b) : {lhs} := by
  have hab : 0<a+b := by positivity
  have h1 : 0<1+a := by positivity
  have h2 : 0<1+b := by positivity
  have hc := {name}Nonneg ha hb
  have eq : ({lean(den)})*({diff})={name}P a 1 b 1 := by
    unfold {name}P meanPhi phi {'contrastCost' if j==0 else 'pairSquare evenCost'}
    field_simp [ha.ne',hb.ne',hab.ne',h1.ne',h2.ne']
    ring
  rw [←eq] at hc
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hc (by positivity))
''')
out.append('end CoulombChain.GlobalPairs\n')
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--output', type=Path, default=Path('LocalRemainder.generated.lean'))
parser.parse_args().output.write_text('\n'.join(out), encoding='utf-8')
