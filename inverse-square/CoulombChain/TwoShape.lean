import CoulombChain.FourImages

/-! Bounds above and below the sharp two-period threshold, including a
uniform quartic remainder. -/
noncomputable section
open Finset Real Filter
open scoped Topology
namespace CoulombChain.Four

def oddK (n : ℕ) : ℝ := 2*(n:ℝ)+1
def oddA (n : ℕ) : ℝ := 1/(oddK n)^3
def oddB (n : ℕ) : ℝ := 1/(oddK n)^4
def critical : ℝ := 28*CoulombChain.zetaThree/Real.pi^4

private theorem odd_pos (n : ℕ) : 1 ≤ oddK n := by
  unfold oddK
  linarith only [Nat.cast_nonneg (α := ℝ) n]

theorem odd_a_sum : HasSum oddA ((7/8:ℝ)*zetaThree) := by
  rw [← oddConstant_two]
  apply (odd_weight_summable (q := 2) (by norm_num)).hasSum.congr_fun
  intro n
  have h : 0 < ((2*n+1:ℕ):ℝ) := by positivity
  have e : invPow 2 ((2*n+1:ℕ):ℝ) = ((((2*n+1:ℕ):ℝ)^2)⁻¹) := by
    rw [invPow,Real.rpow_neg h.le,Real.rpow_two]
  change oddA n = weight 2 (2*n+1)
  rw [weight,e]
  simp [oddA,oddK,div_eq_mul_inv,mul_inv_rev,pow_succ]
  ring

theorem odd_b_sum : HasSum oddB (Real.pi^4/96) := by
  let f := fun n : ℕ => (1:ℝ)/(n:ℝ)^4
  have h : HasSum f (Real.pi^4/90) := hasSum_zeta_four
  have he : HasSum (fun n : ℕ => f (2*n)) ((1/16:ℝ)*(Real.pi^4/90)) := by
    apply (h.mul_left (1/16:ℝ)).congr_fun
    intro n
    simp [f,mul_pow,div_eq_mul_inv,mul_inv_rev]
    ring
  have hu : Summable oddB := by
    have hinj : Function.Injective (fun n : ℕ => 2*n+1) := by intro n m hh; change 2*n+1=2*m+1 at hh; omega
    apply (h.summable.comp_injective hinj).congr
    intro n
    simp [f,oddB,oddK]
  have ho : HasSum (fun n : ℕ => f (2*n+1)) (∑' n, oddB n) := by
    apply hu.hasSum.congr_fun
    intro n
    simp [f,oddB,oddK]
  have hh := (HasSum.even_add_odd he ho).unique h
  rw [hu.hasSum_iff]
  linarith only [hh]

theorem critical_ge_third : (1/3:ℝ) ≤ critical := by
  have hle : ∀ n, oddB n ≤ oddA n := by
    intro n
    have h := odd_pos n
    have hp : 0 < oddK n := by linarith
    apply one_div_le_one_div_of_le (pow_pos hp 3)
    change (oddK n)^3 ≤ (oddK n)^4
    calc _ = (oddK n)^3*1 := by ring
         _ ≤ (oddK n)^3*oddK n := mul_le_mul_of_nonneg_left h (pow_nonneg hp.le _)
         _ = _ := by ring
  have h := odd_b_sum.summable.tsum_le_tsum hle odd_a_sum.summable
  rw [odd_b_sum.tsum_eq, odd_a_sum.tsum_eq] at h
  unfold critical
  rw [le_div_iff₀ (pow_pos Real.pi_pos 4)]
  linarith only [h]

def dimer (ρ k z : ℝ) : ℝ := (v ρ (-1) (k+z) + v ρ (-1) (k-z))/2 - v ρ (-1) k
def remScale (z : ℝ) : ℝ := z^4/(1-z^2)
def baseTerm (ρ z : ℝ) (n : ℕ) : ℝ := z^2*(3*ρ*oddB n-oddA n)
def lossBound (ρ z : ℝ) (n : ℕ) : ℝ := baseTerm ρ z n - remScale z * oddA n

private theorem remainder_identity {k z ρ : ℝ} (hk : 1 ≤ k) (hz : z^2 < 1) :
    dimer ρ k z - z^2*(3*ρ/k^4-1/k^3) =
    ρ*(z^4*(5*k^2-3*z^2)/(k^4*(k^2-z^2)^2)) - z^4/(k^3*(k^2-z^2)) := by
  have hkpos : 0 < k := by linarith
  have h₁ : 0 < k+z := by nlinarith [sq_nonneg (z+1)]
  have h₂ : 0 < k-z := by nlinarith [sq_nonneg (z-1)]
  have h₃ : 0 < k^2-z^2 := by nlinarith [sq_nonneg (k-1)]
  unfold dimer v
  field_simp [h₁.ne',h₂.ne',h₃.ne',hkpos.ne']
  ring

private theorem single_loss {ρ z : ℝ} (hρ : 0 ≤ ρ) (hz : z^2 < 1) (n : ℕ) :
    lossBound ρ z n ≤ dimer ρ (oddK n) z := by
  let k := oddK n
  have hk : 1 ≤ k := odd_pos n
  have hk0 : 0 < k := by linarith
  have hm : 1-z^2 ≤ k^2-z^2 := by nlinarith [sq_nonneg (k-1)]
  have H := remainder_identity (ρ := ρ) hk hz
  have hr : 0 ≤ ρ*(z^4*(5*k^2-3*z^2)/(k^4*(k^2-z^2)^2)) := by
    have e : 0 ≤ 5*k^2-3*z^2 := by nlinarith [sq_nonneg (k-1)]
    positivity
  have hd := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (sub_pos.mpr hz) hm)
    (show 0 ≤ z^4 / k^3 by positivity)
  have eq : z^4/(k^3*(k^2-z^2)) ≤ remScale z * (1/k^3) := by
    convert hd using 1 <;> simp [remScale,div_eq_mul_inv,mul_inv_rev] <;> ring
  change z^2*(3*ρ*(1/k^4)-1/k^3)-remScale z*(1/k^3) ≤ dimer ρ k z
  simp only [div_eq_mul_inv] at H hr eq ⊢
  linarith only [H,hr,eq]

private theorem first_loss {ρ z : ℝ} (hρ : 0 ≤ ρ) (hz : z^2 < 1) :
    lossBound ρ z 0 + 5*ρ*remScale z ≤ dimer ρ (oddK 0) z := by
  have H := remainder_identity (ρ := ρ) (k := 1) (by norm_num) hz
  norm_num at H
  have hd : 0 < 1-z^2 := sub_pos.mpr hz
  have he : 5*remScale z ≤ z^4*(5-3*z^2)/(1-z^2)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hd)).mpr
    have ei : 5*remScale z*(1-z^2)^2 = 5*z^4*(1-z^2) := by
      unfold remScale
      field_simp
      ring
    rw [ei]
    nlinarith [mul_nonneg (show 0 ≤ z^4 by positivity) (sq_nonneg z)]
  have h := mul_le_mul_of_nonneg_left he hρ
  simp only [lossBound,baseTerm,oddK,oddA,oddB,Nat.cast_zero,mul_zero,zero_add,one_pow,div_one,mul_one]
  dsimp [remScale] at h ⊢
  linarith only [H,h]

private theorem odd_a_partial (M : ℕ) : ∑ n ∈ range M, oddA n ≤ 3/2 := by
  have cmp (j : ℕ) : oddA (j+1) ≤ (1/4:ℝ)*(1/((j:ℝ)+1)-1/((j:ℝ)+1+1)) := by
    have hp : 0 < (j:ℝ)+1 := by positivity
    have hq : 0 < (j:ℝ)+1+1 := by positivity
    have hk : 0 < oddK (j+1) := by unfold oddK; positivity
    rw [show 1/((j:ℝ)+1)-1/((j:ℝ)+1+1)=1/(((j:ℝ)+1)*((j:ℝ)+1+1)) by field_simp]
    rw [show (1/4:ℝ)*(1/(((j:ℝ)+1)*((j:ℝ)+1+1)))=1/(4*(((j:ℝ)+1)*((j:ℝ)+1+1))) by rw [div_mul_div_comm,one_mul]]
    apply one_div_le_one_div_of_le (by positivity)
    unfold oddK
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) j, sq_nonneg (j:ℝ), pow_nonneg (Nat.cast_nonneg (α:=ℝ) j) 3]
  have aux (n : ℕ) : ∑ j ∈ range n, oddA (j+1) ≤ (1/4:ℝ)*(1-1/((n:ℝ)+1)) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ]
      push_cast
      linarith only [ih,cmp n]
  cases M with
  | zero => norm_num
  | succ n =>
    rw [sum_range_succ']
    have h₀ : oddA 0 = 1 := by norm_num [oddA,oddK]
    rw [h₀]
    linarith only [aux n,show (0:ℝ) ≤ 1/((n:ℝ)+1) by positivity]

theorem dimer_lower {ρ z : ℝ} (hρ : 1/3 ≤ ρ) (hz : z^2 < 1) (M : ℕ) :
    (∑ n ∈ range (M+1), baseTerm ρ z n) + remScale z/6 ≤
      ∑ n ∈ range (M+1), dimer ρ (oddK n) z := by
  have hp : 0 ≤ ρ := by linarith
  have hr : 0 ≤ remScale z := div_nonneg (by positivity) (sub_pos.mpr hz).le
  have h := sum_le_sum (s := range M) (fun n _ => single_loss hp hz (n+1))
  have hf := first_loss hp hz
  have hb := mul_le_mul_of_nonneg_right (odd_a_partial (M+1)) hr
  have hρm := mul_le_mul_of_nonneg_right hρ hr
  have ht : (∑ n ∈ range (M+1), lossBound ρ z n)+5*ρ*remScale z ≤
      ∑ n ∈ range (M+1), dimer ρ (oddK n) z := by
    rw [sum_range_succ',sum_range_succ' (f := fun n => dimer ρ (oddK n) z)]
    linarith only [h,hf]
  simp only [lossBound,sum_sub_distrib,← mul_sum] at ht
  linarith only [ht,hb,hρm]

theorem base_limit (ρ z : ℝ) : HasSum (baseTerm ρ z)
    (z^2*(3*ρ*(Real.pi^4/96)-(7/8)*zetaThree)) :=
  ((odd_b_sum.mul_left (3*ρ)).sub odd_a_sum).mul_left (z^2)

private theorem single_upper {ρ z : ℝ} (hρ : 0 ≤ ρ) (hz : z^2 ≤ 1/2) (n : ℕ) :
    dimer ρ (oddK n) z ≤ baseTerm ρ z n+20*ρ*z^4*oddA n := by
  let k := oddK n
  have hk : 1 ≤ k := odd_pos n
  have hk0 : 0 < k := by linarith
  have hden : 0 < k^2/2 := by positivity
  have hmid : k^2/2 ≤ k^2-z^2 := by nlinarith [sq_nonneg (k-1)]
  have hdz : 0 < k^2-z^2 := hden.trans_le hmid
  have h := remainder_identity (ρ:=ρ) hk (show z^2<1 by linarith)
  have hb : (5*k^2-3*z^2)/(k^4*(k^2-z^2)^2) ≤ 20/k^6 := by
    calc _ ≤ 5*k^2/(k^4*(k^2-z^2)^2) := by
              gcongr
              linarith only [sq_nonneg z]
         _ ≤ 5*k^2/(k^4*(k^2/2)^2) := by gcongr
         _ = _ := by field_simp; ring
  have hh : 1 ≤ k^3 := by simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hk 3
  have hh' : k^3 ≤ k^6 := by nlinarith [mul_nonneg (sub_nonneg.mpr hh) (pow_nonneg hk0.le 3)]
  have hc := inv_le_inv₀ (pow_pos hk0 6) (pow_pos hk0 3)
  have hl := hc.mpr hh'
  have hpos : 0 ≤ z^4/(k^3*(k^2-z^2)) := by positivity
  have hbound := mul_le_mul_of_nonneg_left hb (show 0 ≤ ρ*z^4 by positivity)
  have hfinal := mul_le_mul_of_nonneg_left hl (show 0 ≤ 20*ρ*z^4 by positivity)
  change dimer ρ k z ≤ z^2*(3*ρ*(1/k^4)-1/k^3)+20*ρ*z^4*(1/k^3)
  simp only [div_eq_mul_inv] at h hpos hbound ⊢
  linarith only [h,hpos,hbound,hfinal]

theorem dimer_upper {ρ z : ℝ} (hρ : 0 ≤ ρ) (hz : z^2 ≤ 1/2) (M : ℕ) :
    (∑ n ∈ range M, dimer ρ (oddK n) z) ≤
      (∑ n ∈ range M, baseTerm ρ z n) + 30*ρ*z^4 := by
  have h := sum_le_sum (s := range M) (fun n _ => single_upper hρ hz n)
  have h' := mul_le_mul_of_nonneg_left (odd_a_partial M) (show 0 ≤ 20*ρ*z^4 by positivity)
  simp only [sum_add_distrib,← mul_sum] at h
  linarith only [h,h']

theorem image_dimer (ρ z : ℝ) (M : ℕ) :
    imageEnergy M ρ (1+z) (1-z) 0 0-imageEnergy M ρ 1 1 0 0 =
      4*∑ j ∈ range (2*M), dimer ρ (oddK j) z := by
  induction M with
  | zero => simp [imageEnergy,images]
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega,sum_range_succ,sum_range_succ, mul_add,mul_add,← ih]
    have inc (s t : ℝ) : images (m+1) ρ s t = images m ρ s t +
        (v ρ s (4*m+t)+v ρ s (4*m+(4-t))) := by simp [images,sum_range_succ]
    simp only [imageEnergy,inc,add_zero,sub_zero]
    unfold dimer oddK
    push_cast
    ring_nf

end CoulombChain.Four
