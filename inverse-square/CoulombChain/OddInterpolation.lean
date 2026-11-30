import CoulombChain.GlobalPairs

/-! A three-distance interpolation for odd shells, with only a fourth-order
loss in the relative contrast between the two outer gaps. -/
noncomputable section
open Finset Real
namespace CoulombChain.GlobalPairs

def leftW (k : ℝ) : ℝ := (k+1)*(k-1)^2/(2*k^3)
def rightW (k : ℝ) : ℝ := (k-1)*(k+1)^2/(2*k^3)

private theorem product_bound {k x r : ℝ} (hx : 0<x) (hr : 1≤r) (hc : r^2≤k*x) :
    4*(x-r)*(k-x)*(k*x-1) ≤ x*(k*x-r^2)^2 := by
  have hm : 0≤k*x-1 := by nlinarith only [hc,hr,sq_nonneg (r-1)]
  have trivialBound (h : (x-r)*(k-x)≤0) :
      4*(x-r)*(k-x)*(k*x-1) ≤ x*(k*x-r^2)^2 := by
    have t := mul_nonpos_of_nonpos_of_nonneg h hm
    have t' := mul_nonneg hx.le (sq_nonneg (k*x-r^2))
    linarith only [t,t']
  by_cases hxr : x<r
  · have h1 : x*x<r^2 := by nlinarith only [mul_pos (sub_pos.mpr hxr) (show 0<x+r by linarith)]
    have h2 : x<k := (mul_lt_mul_right hx).mp (h1.trans_le hc)
    exact trivialBound (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  by_cases hxk : k<x
  · exact trivialBound (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
  have ht : 0≤k-x := by linarith
  have hs : 0≤x-r := by linarith
  have hv : 0≤x+r-2 := by linarith
  have hr' : 0≤r-1 := by linarith
  have pos : 0≤x*(x-r)^2*(x+r)^2+
        2*(x-r)*(x^2*(x+r-2)+2)*(k-x)+x*((x-2)^2+4*(r-1))*(k-x)^2 := by positivity
  linarith only [pos]

private theorem normalized {k r w : ℝ} (hk : 1≤k) (hr : 1<r) (hw : 0≤w) (hw' : w<1) :
    r/(r^2-w) - 1/(k^3*(1-w)) - leftW k/(r-1) - rightW k/(r+1)
      ≤ w^2/(4*k^2*(1-w)) := by
  let m := (r^2-w)/(1-w)
  let gap := r/(r^2-w) - 1/(k^3*(1-w)) - leftW k/(r-1) - rightW k/(r+1)
  have hk' : 0<k := by linarith
  have hd : 0<1-w := by linarith
  have hr2 : 1<r^2 := by nlinarith only [mul_pos (sub_pos.mpr hr) (show 0<r+1 by linarith)]
  have hrw : 0<r^2-w := by linarith
  have hm : 1<m := by dsimp only [m]; apply (lt_div_iff₀ hd).mpr; linarith
  have he : m*(1-w)=r^2-w := div_mul_cancel₀ _ hd.ne'
  have hre : r^2≤m := by nlinarith only [he,mul_nonneg hw (sub_nonneg.mpr hm.le)]
  have hkx : k*(m/k)=m := by field_simp
  have pb := product_bound (k:=k) (x:=m/k) (r:=r) (by exact div_pos (by linarith) hk') hr.le (by rwa [hkx] : r^2≤k*(m/k))
  rw [hkx] at pb
  have hh := mul_le_mul_of_nonneg_left pb (sq_nonneg k)
  have hkey : 4*(m-k*r)*(k^2-m)*(m-1) ≤ k*m*(m-r^2)^2 := by
    convert hh using 1 <;> field_simp <;> ring
  have hquot : gap*(k^3*m*(m-1)*(1-w))=(m-k*r)*(k^2-m) := by
    dsimp only [gap,m,leftW,rightW]
    have hm₁ : r-1≠0 := by linarith
    have hm₂ : r+1≠0 := by linarith
    field_simp [hk'.ne',hd.ne',hrw.ne',hm₁,hm₂]
    ring
  have hmid : m-r^2=(m-1)*w := by linarith only [he]
  rw [hmid,show 4*(m-k*r)*(k^2-m)=4*((m-k*r)*(k^2-m)) by ring,←hquot] at hkey
  change gap≤_
  apply (le_div_iff₀ (by positivity : 0<4*k^2*(1-w))).mpr
  have pos : 0 < k*m*(m-1)^2 := by
    have hrm : 0<m := by linarith
    exact mul_pos (mul_pos hk' hrm) (sq_pos_of_pos (sub_pos.mpr hm))
  apply (mul_le_mul_left pos).mp
  linarith only [hkey]

/-- Four successive endpoints give two odd distances around an even interior.
The last term is quartic in the relative mismatch of the two outer gaps. -/
theorem three_distances {a b c k : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hk : 1≤k) :
    (1/(c+a)+1/(c+b))/2 ≤
      (1/k^3)*((1/a+1/b)/2)+leftW k/c+rightW k/(a+c+b)+
      (1/(4*k^2))*(((1/a+1/b)/2)*((a-b)/(a+b))^4) := by
  let s := (a+b)/2
  let t := (a-b)/(a+b)
  let r := (c+s)/s
  have hsum : 0<a+b := by positivity
  have hs : 0<s := by dsimp [s]; positivity
  have hta : a=s*(1+t) := by dsimp [s,t]; field_simp; ring
  have htb : b=s*(1-t) := by dsimp [s,t]; field_simp; ring
  have htp : 0<1+t := pos_of_mul_pos_right (hta ▸ ha : 0<s*(1+t)) hs.le
  have htm : 0<1-t := pos_of_mul_pos_right (htb ▸ hb : 0<s*(1-t)) hs.le
  have hw : t^2<1 := by nlinarith only [mul_pos htp htm]
  have hr : 1<r := by dsimp only [r]; apply (lt_div_iff₀ hs).mpr; linarith
  have htc : c=s*(r-1) := by dsimp only [r]; field_simp
  have hca : c+a=s*(r+t) := by linarith only [htc,hta]
  have hcb : c+b=s*(r-t) := by linarith only [htc,htb]
  have habc : a+c+b=s*(r+1) := by linarith only [hta,htb,htc]
  have h1 : 0<r+t := by linarith
  have h2 : 0<r-t := by linarith
  have hrt : 0<r^2-t^2 := by nlinarith only [mul_pos h1 h2]
  have h0 : 0<1-t^2 := by linarith
  have hrp : 0<r+1 := by linarith
  have hrn : 0<r-1 := by linarith
  have hleft : s*((1/(c+a)+1/(c+b))/2)=r/(r^2-t^2) := by
    rw [hca,hcb]; field_simp [hs.ne',h1.ne',h2.ne',hrt.ne']; ring
  have hright : s*((1/a+1/b)/2)=1/(1-t^2) := by
    conv_lhs => rw [hta,htb]
    field_simp [hs.ne',htp.ne',htm.ne',h0.ne']; ring
  have hc' : s*(leftW k/c)=leftW k/(r-1) := by rw [htc]; field_simp; ring
  have he' : s*(rightW k/(a+c+b))=rightW k/(r+1) := by rw [habc]; field_simp; ring
  have hh := normalized hk hr (sq_nonneg t) hw
  apply (mul_le_mul_left hs).mp
  change s*((1/(c+a)+1/(c+b))/2)≤s*(_+_+_+1/(4*k^2)*(((1/a+1/b)/2)*t^4))
  rw [hleft,mul_add,mul_add,mul_add,hc',he']
  have hk' : 0<k := by linarith
  calc _ ≤ 1/k^3*(1/(1-t^2))+leftW k/(r-1)+rightW k/(r+1)+1/(4*k^2)*(1/(1-t^2)*t^4) := by
            simp only [div_eq_mul_inv,mul_inv_rev] at hh ⊢
            linarith only [hh]
       _ = _ := by rw [←hright]; ring
end CoulombChain.GlobalPairs
