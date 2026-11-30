import CoulombChain.SharperBound
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! A uniform coercive estimate for all positive four-gap cells and all finite
image cutoffs. Distances and energies are dimensionless. -/
noncomputable section
open Finset Set Real Filter
namespace CoulombChain.Four

def v (ρ s r : ℝ) : ℝ := ρ/r^2 + s/r
def slope (ρ s r : ℝ) : ℝ := -2*ρ/r^3 - s/r^2
def curv (ρ s r : ℝ) : ℝ := 6*ρ/r^4 + 2*s/r^3

private theorem d_v (ρ s : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (v ρ s) (slope ρ s r) r := by
  have h := ((hasDerivAt_const r ρ).div ((hasDerivAt_id r).pow 2) (pow_ne_zero _ hr.ne')).add
    ((hasDerivAt_const r s).div (hasDerivAt_id r) hr.ne')
  convert h using 1
  simp only [slope, id_eq]
  field_simp
  ring

private theorem d_slope (ρ s : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (slope ρ s) (curv ρ s r) r := by
  have h := ((hasDerivAt_const r (-2*ρ)).div ((hasDerivAt_id r).pow 3) (pow_ne_zero _ hr.ne')).sub
    ((hasDerivAt_const r s).div ((hasDerivAt_id r).pow 2) (pow_ne_zero _ hr.ne'))
  convert h using 1
  simp only [curv, id_eq]
  field_simp
  ring

def images (M : ℕ) (ρ s t : ℝ) : ℝ :=
  ∑ m ∈ range M, (v ρ s (4*m+t) + v ρ s (4*m+(4-t)))

private def slopes (M : ℕ) (ρ s t : ℝ) : ℝ :=
  ∑ m ∈ range M, (slope ρ s (4*m+t) - slope ρ s (4*m+(4-t)))

def curvatures (M : ℕ) (ρ s t : ℝ) : ℝ :=
  ∑ m ∈ range M, (curv ρ s (4*m+t) + curv ρ s (4*m+(4-t)))

theorem images_reflect (M : ℕ) (ρ s t : ℝ) : images M ρ s (4-t) = images M ρ s t := by
  simp only [images, sub_sub_cancel, add_comm (v _ _ _) (v _ _ _)]

private theorem images_derivs (M : ℕ) (ρ s : ℝ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 4) :
    HasDerivAt (images M ρ s) (slopes M ρ s t) t ∧
    HasDerivAt (slopes M ρ s) (curvatures M ρ s t) t := by
  have hlin (m : ℕ) : HasDerivAt (fun x : ℝ => 4*(m:ℝ)+x) 1 t := (hasDerivAt_id t).const_add _
  have hneg (m : ℕ) : HasDerivAt (fun x : ℝ => 4*(m:ℝ)+(4-x)) (-1) t := by
    simpa using (((hasDerivAt_id t).const_sub 4).const_add (4*(m:ℝ)))
  have hpos (m : ℕ) : 0 < 4*(m:ℝ)+t ∧ 0 < 4*(m:ℝ)+(4-t) := by
    have hm : 0 ≤ (m:ℝ) := by positivity
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  constructor
  · apply HasDerivAt.sum
    intro m _
    convert (((d_v ρ s (hpos m).1).comp t (hlin m)).add
      ((d_v ρ s (hpos m).2).comp t (hneg m))) using 1
    ring
  · apply HasDerivAt.sum
    intro m _
    convert (((d_slope ρ s (hpos m).1).comp t (hlin m)).sub
      ((d_slope ρ s (hpos m).2).comp t (hneg m))) using 1
    ring

private theorem odd_single {ρ r : ℝ} (hρ : 1/3 ≤ ρ) (hr : 0 < r) :
    -(1/4:ℝ) ≤ curv ρ (-1) r := by
  have hs := mul_nonneg (sq_nonneg (3*r-4)) (show 0 ≤ 3*r^2+8*r+16 by positivity)
  have hid : curv ρ (-1) r = (6*ρ-2*r)/r^4 := by
    unfold curv
    field_simp
    ring
  rw [hid, le_div_iff₀ (pow_pos hr 4)]
  nlinarith only [hs, hρ, sq_nonneg (r^2)]

private theorem invpow_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (n : ℕ) :
    1/y^n ≤ 1/x^n := one_div_le_one_div_of_le (pow_pos hx n) (pow_le_pow_left₀ hx.le hxy n)

private theorem odd_tail {ρ t : ℝ} (hρ : 1/3 ≤ ρ) (ht : t ∈ Ioo (0:ℝ) 4)
    (m : ℕ) (hm : 0 < m) :
    -(1/16:ℝ)*(1/(m:ℝ)^3) ≤ curv ρ (-1) (4*m+t) + curv ρ (-1) (4*m+(4-t)) := by
  have h : 0 < 4*(m:ℝ) := by positivity
  have h₁ := invpow_mono h (show 4*(m:ℝ) ≤ 4*m+t by linarith [ht.1]) 3
  have h₂ := invpow_mono h (show 4*(m:ℝ) ≤ 4*m+(4-t) by linarith [ht.2]) 3
  have e : 1/(4*(m:ℝ))^3 = (1/64:ℝ)*(1/(m:ℝ)^3) := by rw [mul_pow]; ring
  rw [e] at h₁ h₂
  have hρ' : 0 ≤ ρ := by linarith
  have h₃ : 0 ≤ 6*ρ/(4*m+t)^4 := by positivity
  have h₄ : 0 ≤ 6*ρ/(4*m+(4-t))^4 := by positivity
  simp only [curv, div_eq_mul_inv] at *
  linarith only [h₁,h₂,h₃,h₄]

private theorem cube_partial (M : ℕ) :
    ∑ j ∈ range M, 1/((j:ℝ)+1)^3 ≤ 2-1/((M:ℝ)+1) := by
  induction M with
  | zero => norm_num
  | succ M ih =>
    rw [sum_range_succ]
    push_cast
    by_cases hz : M = 0
    · subst M
      norm_num
    · have hp : 0 < (M:ℝ)+1 := by positivity
      have hq : 0 < (M:ℝ)+1+1 := by positivity
      have hm : (1:ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
      have hstep : 1/((M:ℝ)+1)^3 ≤ 1/((M:ℝ)+1)-1/((M:ℝ)+1+1) := by
        rw [show 1/((M:ℝ)+1)-1/((M:ℝ)+1+1) = 1/(((M:ℝ)+1)*((M:ℝ)+1+1)) by
          field_simp]
        apply one_div_le_one_div_of_le (mul_pos hp hq)
        nlinarith [sq_nonneg (M:ℝ), mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg ((M:ℝ)+1))]
      linarith only [ih,hstep]

private theorem odd_images {ρ t : ℝ} (hρ : 1/3 ≤ ρ) (ht : t ∈ Ioo (0:ℝ) 4) (M : ℕ) :
    -(5/8:ℝ) ≤ curvatures (M+1) ρ (-1) t := by
  have h₀ := odd_single hρ ht.1
  have h₁ := odd_single hρ (sub_pos.mpr ht.2)
  have hcmp := sum_le_sum (s := range M) (fun j _ => odd_tail hρ ht (j+1) (Nat.succ_pos j))
  have hsum : (∑ j ∈ range M, 1/((j:ℝ)+1)^3) ≤ 2 :=
    (cube_partial M).trans (sub_le_self _ (by positivity))
  unfold curvatures
  rw [sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, zero_add]
  simp only [Nat.cast_add,Nat.cast_one,← mul_sum] at hcmp ⊢
  linarith only [h₀,h₁,hcmp,hsum]

private theorem centered_inv (n : ℕ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 4) :
    2/(2:ℝ)^n ≤ 1/t^n+1/(4-t)^n := by
  have h := (invPow_convex (s := (n:ℝ)) (by positivity)).2 ht.1 (sub_pos.mpr ht.2)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1/2:ℝ)+1/2=1 by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (1/2:ℝ)*t+1/2*(4-t)=2 by ring] at h
  have he (x : ℝ) (hx : 0 < x) : invPow (n:ℝ) x = 1/x^n := by
    simp [invPow, Real.rpow_neg hx.le]
  rw [he 2 (by norm_num), he t ht.1, he (4-t) (sub_pos.mpr ht.2)] at h
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

private theorem even_images {ρ t : ℝ} (hρ : 1/3 ≤ ρ) (ht : t ∈ Ioo (0:ℝ) 4) (M : ℕ) :
    (3/4:ℝ) ≤ curvatures (M+1) ρ 1 t := by
  have hρ' : 0 ≤ ρ := by linarith
  have h3 := centered_inv 3 ht
  have h4 := mul_le_mul_of_nonneg_left (centered_inv 4 ht) (show 0 ≤ 6*ρ by positivity)
  have htail : 0 ≤ ∑ j ∈ range M, (curv ρ 1 (4*((j+1:ℕ):ℝ)+t) +
    curv ρ 1 (4*((j+1:ℕ):ℝ)+(4-t))) := by
    apply sum_nonneg
    intro j _
    have hpos := ht.1
    have hpos' := sub_pos.mpr ht.2
    unfold curv
    positivity
  unfold curvatures
  rw [sum_range_succ']
  simp only [Nat.cast_zero,mul_zero,zero_add]
  unfold curv at htail ⊢
  norm_num at h3 h4
  simp only [div_eq_mul_inv] at *
  linarith only [h3,h4,htail,hρ]

private theorem centered_cost {M : ℕ} {ρ s k t h : ℝ}
    (hcurv : ∀ x ∈ Ioo (0:ℝ) 4, k ≤ curvatures M ρ s x)
    (h₁ : t+h ∈ Ioo (0:ℝ) 4) (h₂ : t-h ∈ Ioo (0:ℝ) 4) :
    k*h^2 ≤ images M ρ s (t+h)+images M ρ s (t-h)-2*images M ρ s t := by
  let f := fun x : ℝ => images M ρ s x - (k/2)*x^2
  let f' := fun x : ℝ => slopes M ρ s x - k*x
  let f'' := fun x : ℝ => curvatures M ρ s x - k
  have hd {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 4) : HasDerivAt f (f' x) x := by
    convert ((images_derivs M ρ s hx).1.sub (((hasDerivAt_id x).pow 2).const_mul (k/2))) using 1
    simp [f',id_eq]; ring
  have hdd {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 4) : HasDerivAt f' (f'' x) x := by
    convert ((images_derivs M ρ s hx).2.sub ((hasDerivAt_id x).const_mul k)) using 1
    simp [f'',id_eq]
  have hc : ConvexOn ℝ (Ioo (0:ℝ) 4) f := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (f' := f') (f'' := f'') (convex_Ioo _ _)
    · exact fun x hx => (hd hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd (interior_subset hx)).hasDerivWithinAt
    · exact fun x hx => (hdd (interior_subset hx)).hasDerivWithinAt
    · exact fun x hx => sub_nonneg.mpr (hcurv x (interior_subset hx))
  have hm := hc.2 h₁ h₂ (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1/2:ℝ)+1/2=1 by norm_num)
  simp only [smul_eq_mul] at hm
  rw [show (1/2:ℝ)*(t+h)+1/2*(t-h)=t by ring] at hm
  dsimp [f] at hm
  linarith only [hm]

/-- The finite image energy in a cell with successive normalized gaps
a+x,b+y,a-x,b-y, with a+b=2. The self-image terms cancel in comparisons. -/
def imageEnergy (M : ℕ) (ρ a b x y : ℝ) : ℝ :=
  images M ρ (-1) (a+x) + images M ρ (-1) (a-x) +
  images M ρ (-1) (b+y) + images M ρ (-1) (b-y) +
  images M ρ 1 (2+(x+y)) + images M ρ 1 (2+(y-x))

theorem transverse_penalty {ρ a b x y : ℝ} (hρ : 1/3 ≤ ρ) (hab : a+b=2)
    (hp : 0 < a+x ∧ 0 < b+y ∧ 0 < a-x ∧ 0 < b-y) (M : ℕ) :
    (x^2+y^2)/8 ≤ imageEnergy (M+1) ρ a b x y - imageEnergy (M+1) ρ a b 0 0 := by
  obtain ⟨h1,h2,h3,h4⟩ := hp
  have hdom (z : ℝ) (hl : 0 < z) (hu : z < 4) : z ∈ Ioo (0:ℝ) 4 := ⟨hl,hu⟩
  have hodd := fun z hz => odd_images hρ (t := z) hz M
  have heven := fun z hz => even_images hρ (t := z) hz M
  have ha := centered_cost hodd (hdom (a+x) h1 (by linarith)) (hdom (a-x) h3 (by linarith))
  have hb := centered_cost hodd (hdom (b+y) h2 (by linarith)) (hdom (b-y) h4 (by linarith))
  have hev (w : ℝ) (hw₁ : 0 < 2+w) (hw₂ : 0 < 2-w) :
      (3/4)*w^2 ≤ 2*(images (M+1) ρ 1 (2+w)-images (M+1) ρ 1 2) := by
    have h := centered_cost heven (hdom (2+w) hw₁ (by linarith)) (hdom (2-w) hw₂ (by linarith))
    rw [show 2-w=4-(2+w) by ring, images_reflect] at h
    linarith only [h]
  have p := hev (x+y) (by linarith) (by linarith)
  have q := hev (y-x) (by linarith) (by linarith)
  simp only [imageEnergy,add_zero,sub_zero]
  linarith only [ha,hb,p,q]

end CoulombChain.Four
