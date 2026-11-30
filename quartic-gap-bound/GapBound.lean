import GapCharts
import Mathlib.Tactic.FieldSimp

namespace GapBound
noncomputable section

def h (x : ℝ) : ℝ := (x-1)^2/x
def j (x : ℝ) : ℝ := 1/x^4+4*x-5
def F (x : ℝ) : ℝ := t*j x-d*h x
def G (x : ℝ) : ℝ := e*h x+t*j x/16

private theorem f_small {x : ℝ} (hx : 0<x) (hu : x≤3/2) : 0≤F x := by
  have eq : x^4*F x=(x-1)^2*smallPoly x := by
    unfold F j h smallPoly
    field_simp [hx.ne']; ring
  exact (mul_nonneg_iff_of_pos_left (pow_pos hx 4)).mp
    (eq ▸ mul_nonneg (sq_nonneg _) (small x hx.le hu))

private theorem j_factor {x : ℝ} (hx : 0<x) :
    j x=(x-1)^2*(4*x^3+3*x^2+2*x+1)/x^4 := by
  unfold j
  field_simp [hx.ne']; ring

private theorem g_nonneg {x : ℝ} (hx : 0<x) : 0≤G x := by
  unfold G h e t
  rw [j_factor hx]
  positivity

private theorem tangent {z m : ℝ} (hz : 0<z) (hm : 0<m) :
    G z+slope z*(m-z) ≤ G m := by
  have idh : h m-h z-(1-1/z^2)*(m-z)=(m-z)^2/(m*z^2) := by
    unfold h; field_simp [hm.ne', hz.ne']; ring
  have idj : j m-j z-4*(1-1/z^5)*(m-z)=
      (m-z)^2*(4*m^3+3*m^2*z+2*m*z^2+z^3)/(m^4*z^5) := by
    unfold j; field_simp [hm.ne', hz.ne']; ring
  have res : G m-G z-slope z*(m-z)=
      e*((m-z)^2/(m*z^2))+
      (t/16)*((m-z)^2*(4*m^3+3*m^2*z+2*m*z^2+z^3)/(m^4*z^5)) := by
    rw [←idh,←idj]; unfold G slope; ring
  have pos : 0≤ e*((m-z)^2/(m*z^2))+
      (t/16)*((m-z)^2*(4*m^3+3*m^2*z+2*m*z^2+z^3)/(m^4*z^5)) := by
    unfold e t; positivity
  linarith only [res,pos]

private theorem lower_of_chart (z c : ℝ) {x : ℝ} (hx : 0<x)
    (hc : 0≤poly z c x) : c≤F x+slope z*x := by
  have eq : poly z c x = x^4*(F x+slope z*x-c) := by
    unfold poly F j h; field_simp [hx.ne']; ring
  rw [eq] at hc
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (pow_pos hx 4)).mp hc)

private theorem support_pair {x y z a b : ℝ} (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (ha : 0≤poly z a x) (hb : 0≤poly z b y)
    (hc : 2*(slope z*z-G z)≤a+b) :
    0≤(F x+F y)/2+G ((x+y)/2) := by
  have tg := tangent hz (show 0<(x+y)/2 by positivity)
  have ax := lower_of_chart _ _ hx ha
  have by' := lower_of_chart _ _ hy hb
  linarith only [tg,ax,by',hc]

private theorem ordered_pair {x y : ℝ} (hx : 0<x) (hxy : x≤y) (hu : y≤7/2) :
    0≤(F x+F y)/2+G ((x+y)/2) := by
  have hy := hx.trans_le hxy
  have xu := hxy.trans hu
  by_cases hy1 : y≤3/2
  · have a := f_small hx (hxy.trans hy1)
    have b := f_small hy hy1
    have c := g_nonneg (show 0<(x+y)/2 by positivity)
    linarith only [a,b,c]
  by_cases hy2 : y≤5/2
  · exact support_pair hx hy (by norm_num : (0:ℝ)<3/2)
      (row1Common x hx.le xu) (row1Large y (le_of_not_ge hy1) hy2)
      (by norm_num [slope,G,h,j,t,e])
  · exact support_pair hx hy (by norm_num : (0:ℝ)<35/16)
      (row2Common x hx.le xu) (row2Large y (le_of_not_ge hy2) hu)
      (by norm_num [slope,G,h,j,t,e])

/-- Real-variable estimate for every positive pair, including the closed upper cap. -/
theorem pair_coercive {x y : ℝ} (hx : 0<x) (hy : 0<y) (xu : x≤7/2) (yu : y≤7/2) :
    (1/2000:ℝ)*((h x+h y)/2) ≤
      (t*(j x+j y)-(11103/10000)*(h x+h y))/2+G ((x+y)/2) := by
  have H : 0≤(F x+F y)/2+G ((x+y)/2) := by
    rcases le_total x y with hxy|hyx
    · exact ordered_pair hx hxy yu
    · simpa only [add_comm (F y) (F x),add_comm y x] using ordered_pair hy hyx xu
  unfold F d at H
  linarith only [H]

/-- Upper bound for the raw contrast in the odd-shell interpolation.
Averaging the right-hand side costs at most the first Coulomb deficit. -/
theorem contrast_le {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    ((1/a+1/b)/2)*((a-b)/(a+b))^4 ≤
        (1/a+1/b)/2-2/(a+b) := by
  let q := (a-b)/(a+b)
  have hs : 0<a+b := by positivity
  have sq : q^2≤1 := by
    dsimp [q]; rw [div_pow]; apply (div_le_iff₀ (sq_pos_of_pos hs)).mpr
    nlinarith only [mul_nonneg ha.le hb.le]
  have fourth : q^4≤q^2 := by nlinarith only [mul_nonneg (sq_nonneg q) (sub_nonneg.mpr sq)]
  have eq : ((1/a+1/b)/2)*q^2=(1/a+1/b)/2-2/(a+b) := by
    dsimp [q]; field_simp [ha.ne',hb.ne',hs.ne']; ring
  exact (mul_le_mul_of_nonneg_left fourth (by positivity)).trans_eq eq

theorem contrast_gap {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    ((1/a+1/b)/2)*((a-b)/(a+b))^4 ≤ (h a+h b)/2 := by
  have hs := add_pos ha hb
  have eq : (h a+h b)/2-((1/a+1/b)/2-2/(a+b))=(a+b-2)^2/(2*(a+b)) := by
    unfold h; field_simp [ha.ne',hb.ne',hs.ne']; ring
  have nn : 0≤(a+b-2)^2/(2*(a+b)) := by positivity
  exact (contrast_le ha hb).trans (by linarith only [eq,nn])

#print axioms pair_coercive
#print axioms contrast_le

end
end GapBound
