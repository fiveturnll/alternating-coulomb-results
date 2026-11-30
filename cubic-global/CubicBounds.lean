import CubicCharts
import Mathlib.Tactic.FieldSimp

namespace Cubic
noncomputable section

def h (x : ℝ) : ℝ := (x-1)^2/x
def j (x : ℝ) : ℝ := 1/x^3+3*x-4
def F (x : ℝ) : ℝ := t*j x-d*h x
def G (x : ℝ) : ℝ := e*h x+t*j x/8

private theorem f_small {x : ℝ} (lo : 3/4≤x) (hu : x≤11/10) : 0≤F x := by
  have hx : 0<x := by linarith
  have eq : x^3*F x=(x-1)^2*smallPoly x := by
    unfold F j h smallPoly
    field_simp [hx.ne']; ring
  exact (mul_nonneg_iff_of_pos_left (pow_pos hx 3)).mp
    (eq ▸ mul_nonneg (sq_nonneg _) (small x lo hu))

theorem j_factor {x : ℝ} (hx : 0<x) :
    j x=(x-1)^2*(3*x^2+2*x+1)/x^3 := by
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
  have idj : j m-j z-3*(1-1/z^4)*(m-z)=
      (m-z)^2*(3*m^2+2*m*z+z^2)/(m^3*z^4) := by
    unfold j; field_simp [hm.ne', hz.ne']; ring
  have res : G m-G z-slope z*(m-z)=
      e*((m-z)^2/(m*z^2))+
      (t/8)*((m-z)^2*(3*m^2+2*m*z+z^2)/(m^3*z^4)) := by
    rw [←idh,←idj]; unfold G slope; ring
  have pos : 0≤ e*((m-z)^2/(m*z^2))+
      (t/8)*((m-z)^2*(3*m^2+2*m*z+z^2)/(m^3*z^4)) := by
    unfold e t; positivity
  linarith only [res,pos]

private theorem lower_of_chart (z c : ℝ) {x : ℝ} (hx : 0<x)
    (hc : 0≤poly z c x) : c≤F x+slope z*x := by
  have eq : poly z c x = x^3*(F x+slope z*x-c) := by
    unfold poly F j h; field_simp [hx.ne']; ring
  rw [eq] at hc
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (pow_pos hx 3)).mp hc)

private theorem support_pair {x y z a b : ℝ} (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (ha : 0≤poly z a x) (hb : 0≤poly z b y)
    (hc : 2*(slope z*z-G z)≤a+b) :
    0≤(F x+F y)/2+G ((x+y)/2) := by
  have tg := tangent hz (show 0<(x+y)/2 by positivity)
  have ax := lower_of_chart _ _ hx ha
  have by' := lower_of_chart _ _ hy hb
  linarith only [tg,ax,by',hc]

private theorem ordered_pair {x y : ℝ} (lo : 3/4≤x) (hxy : x≤y) (hu : y≤8/5) :
    0≤(F x+F y)/2+G ((x+y)/2) := by
  have hx : 0<x := by linarith
  have hy := hx.trans_le hxy
  by_cases h1 : y≤11/10
  · have a := f_small lo (hxy.trans h1)
    have b := f_small (lo.trans hxy) h1
    have c := g_nonneg (show 0<(x+y)/2 by positivity)
    linarith only [a,b,c]
  by_cases h2 : y≤6/5
  · exact support_pair hx hy (by norm_num : (0:ℝ)<51/50)
      (row1Common x lo (hxy.trans h2)) (row1Large y (le_of_not_ge h1) h2)
      (by norm_num [slope,G,h,j,t,e])
  by_cases h3 : y≤27/20
  · exact support_pair hx hy (by norm_num : (0:ℝ)<53/50)
      (row2Common x lo (hxy.trans h3)) (row2Large y (le_of_not_ge h2) h3)
      (by norm_num [slope,G,h,j,t,e])
  · exact support_pair hx hy (by norm_num : (0:ℝ)<29/25)
      (row3Common x lo (hxy.trans hu)) (row3Large y (le_of_not_ge h3) hu)
      (by norm_num [slope,G,h,j,t,e])

theorem pair_coercive {x y : ℝ} (xl : 3/4≤x) (yl : 3/4≤y) (xu : x≤8/5) (yu : y≤8/5) :
    (1/100:ℝ)*((h x+h y)/2) ≤
      (t*(j x+j y)-(1061/1000)*(h x+h y))/2+G ((x+y)/2) := by
  have H : 0≤(F x+F y)/2+G ((x+y)/2) := by
    rcases le_total x y with hxy|hyx
    · exact ordered_pair xl hxy yu
    · simpa only [add_comm (F y) (F x),add_comm y x] using ordered_pair yl hyx xu
  unfold F d at H
  linarith only [H]

theorem box_contrast {a b : ℝ} (al : 3/4≤a) (au : a≤8/5) (bl : 3/4≤b) (bu : b≤8/5) :
    7*(a-b)^2≤(a+b)^2 := by
  have l : 0≤17*(a+b)-47*(a-b) := by linarith
  have r : 0≤17*(a+b)+47*(a-b) := by linarith
  nlinarith only [mul_nonneg l r, sq_nonneg (a+b)]

theorem contrast_gap {a b : ℝ} (ha : 0<a) (hb : 0<b) (cap : 7*(a-b)^2≤(a+b)^2) :
    7*(((1/a+1/b)/2)*((a-b)/(a+b))^4) ≤ (h a+h b)/2 := by
  let q := (a-b)/(a+b)
  have hs : 0<a+b := by positivity
  have sq : 7*q^2≤1 := by
    dsimp [q]; rw [div_pow,←mul_div_assoc]; exact (div_le_one (sq_pos_of_pos hs)).mpr cap
  have fourth : 7*q^4≤q^2 := by nlinarith only [mul_nonneg (sq_nonneg q) (sub_nonneg.mpr sq)]
  have eq : ((1/a+1/b)/2)*q^2=(1/a+1/b)/2-2/(a+b) := by
    dsimp [q]; field_simp [ha.ne',hb.ne',hs.ne']; ring
  have eq2 : (h a+h b)/2-((1/a+1/b)/2-2/(a+b))=(a+b-2)^2/(2*(a+b)) := by
    unfold h; field_simp [ha.ne',hb.ne',hs.ne']; ring
  have nn : 0≤(a+b-2)^2/(2*(a+b)) := by positivity
  have pos := mul_le_mul_of_nonneg_left fourth (show 0≤(1/a+1/b)/2 by positivity)
  change 7*(((1/a+1/b)/2)*q^4) ≤ _
  linarith only [eq,eq2,nn,pos]

#print axioms pair_coercive
#print axioms contrast_gap
end
end Cubic
