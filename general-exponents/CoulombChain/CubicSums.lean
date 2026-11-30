import CoulombChain.Bulk

noncomputable section
open Finset Real Filter
namespace CoulombChain.Fracture

theorem ip_one (x : ℝ) : invPow 1 x=1/x := by simp [invPow,Real.rpow_neg_one]
theorem ip_three {x : ℝ} (hx : 0≤x) : invPow 3 x=1/x^3 := by
  change x ^ (-(↑(3:ℕ):ℝ))=1/x^3
  rw [Real.rpow_neg hx,Real.rpow_natCast,one_div]

def oddCube (m : ℕ) : ℝ := 1/(2*(m:ℝ)+1)^3

theorem odd_cube_sum : HasSum oddCube ((7/8)*Z 3) := by
  let f := fun m : ℕ => invPow 3 (m+1:ℕ)
  have hf : Summable f := Zsum (by norm_num)
  have io : Function.Injective (fun m : ℕ => 2*m) := by intro a b h; dsimp at h; omega
  have h0 (m : ℕ) : f (2*m)=oddCube m := by
    dsimp only [f,oddCube]
    rw [ip_three (by positivity)]
    push_cast
    rfl
  have ho : Summable oddCube := (hf.comp_injective io).congr h0
  have h1 (m : ℕ) : f (2*m+1)=(1/8:ℝ)*f m := by
    simp only [f,ip_three (by positivity : (0:ℝ)≤(2*m+1+1:ℕ)),ip_three (by positivity : (0:ℝ)≤(m+1:ℕ))]
    push_cast
    rw [show 2*(m:ℝ)+1+1=2*((m:ℝ)+1) by ring]
    simp [mul_pow,div_eq_mul_inv]
    ring
  have ha : HasSum (fun m : ℕ => f (2*m)) (∑' m,oddCube m) := by simpa only [h0] using ho.hasSum
  have hb : HasSum (fun m : ℕ => f (2*m+1)) ((1/8)*Z 3) := by
    simpa only [h1] using hf.hasSum.mul_left (1/8:ℝ)
  have hh := (HasSum.even_add_odd ha hb).unique hf.hasSum
  change (∑' m,oddCube m)+(1/8)*Z 3=Z 3 at hh
  rw [ho.hasSum_iff]
  linarith only [hh]

theorem zeta_three_bound : Z 3 ≤ 241/200 := by
  let f := fun j : ℕ => 1/((j:ℝ)+1)^3
  have h : HasSum f (Z 3) := by
    apply (Zsum (p:=3) (by norm_num)).hasSum.congr_fun
    intro j
    dsimp only [f]
    rw [ip_three (by positivity)]
    push_cast
    rfl
  have cmp (j : ℕ) : f (j+6) ≤ (1/2:ℝ)*(1/((j:ℝ)+6)^2-1/((j:ℝ)+6+1)^2) := by
    let a := (j:ℝ)+6
    have ha : 0<a := by dsimp [a]; positivity
    have hb : 0<a+1 := by positivity
    change 1/((↑(j+6):ℝ)+1)^3 ≤ _
    push_cast
    change 1/(a+1)^3≤(1/2)*(1/a^2-1/(a+1)^2)
    have id : (1/2:ℝ)*(1/a^2-1/(a+1)^2)-1/(a+1)^3=(3*a+1)/(2*a^2*(a+1)^3) := by
      field_simp
      ring
    exact sub_nonneg.mp (id ▸ (by positivity : 0≤(3*a+1)/(2*a^2*(a+1)^3)))
  have aux (m : ℕ) : ∑ j ∈ range m,f (j+6) ≤ (1/2:ℝ)*(1/6^2-1/((m:ℝ)+6)^2) := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [sum_range_succ]
      push_cast
      rw [show (m:ℝ)+1+6=(m:ℝ)+6+1 by ring]
      linarith only [ih,cmp m]
  have ht := (summable_nat_add_iff (f:=f) 6).mpr h.summable
  have upper := le_of_tendsto' ht.hasSum.tendsto_sum_nat (fun m =>
    show ∑ j ∈ range m,f (j+6) ≤ (1/72:ℝ) by
      linarith only [aux m,show 0≤1/((m:ℝ)+6)^2 by positivity])
  have head : ∑ j ∈ range 6,f j=(28567/24000:ℝ) := by norm_num [f,sum_range_succ]
  have total := h.summable.sum_add_tsum_nat_add 6
  rw [h.tsum_eq,head] at total
  linarith only [total,upper]

end CoulombChain.Fracture
