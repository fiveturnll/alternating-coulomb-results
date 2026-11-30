import CubicCharge

open Finset Filter
open scoped Topology
open CoulombChain CoulombChain.GlobalPairs

namespace Cubic
noncomputable section
variable {N : ℕ} [NeZero N]

private theorem inv_three (x : ℝ) (hx : 0<x) : invPow 3 x=1/x^3 := by
  unfold invPow; rw [Real.rpow_neg hx.le]; norm_num [one_div]; norm_cast

private theorem sum_h_scaled (c : Cell N) {a : ℝ} (ha : 0<a) {k : ℕ} (hk : 0<k) :
    (∑ i,h (a*scaledSpan c i k))=scaledDeficit c 1 k/a+(N:ℝ)*h a := by
  have eq (i : ZMod N) : h (a*scaledSpan c i k)=invPow 1 (scaledSpan c i k)/a+
      a*scaledSpan c i k-2 := by
    unfold h; rw [ip_one]; field_simp [ha.ne',(scaledSpan_pos c i hk).ne']; ring
  simp only [eq,sum_sub_distrib,sum_add_distrib,←sum_div,←mul_sum,sum_scaledSpan c hk,
    sum_const,card_univ,ZMod.card,nsmul_eq_mul,scaledDeficit]
  unfold h; field_simp [ha.ne']; ring

private theorem sum_j_scaled (c : Cell N) {a : ℝ} (ha : 0<a) {k : ℕ} (hk : 0<k) :
    (∑ i,j (a*scaledSpan c i k))=scaledDeficit c 3 k/a^3+(N:ℝ)*j a := by
  have eq (i : ZMod N) : j (a*scaledSpan c i k)=invPow 3 (scaledSpan c i k)/a^3+
      (3*a)*scaledSpan c i k-4 := by
    unfold j; rw [inv_three _ (scaledSpan_pos c i hk)]; field_simp [ha.ne',(scaledSpan_pos c i hk).ne']; ring
  simp only [eq,sum_sub_distrib,sum_add_distrib,←sum_div,←mul_sum,sum_scaledSpan c hk,
    sum_const,card_univ,ZMod.card,nsmul_eq_mul,scaledDeficit]
  unfold j; field_simp [ha.ne']; ring

private theorem core_two (c : Cell N) :
    deficit c 3 1+deficit c 3 2 ≤ core c 3-core (uniform N) 3 := by
  have he : (1:ℝ)<3 := by norm_num
  have hs := (core_summable c he).sub (core_summable (uniform N) he)
  have hp (n : ℕ) : 0≤shell c 3 (n+1)-shell (uniform N) 3 (n+1) := by
    simpa only [uniform_shell,deficit] using deficit_nonneg c (by norm_num : (0:ℝ)≤3) (Nat.succ_pos n)
  have h1 := hs.sum_le_tsum (range 2) (fun n _ => hp n)
  rw [(core_summable c he).tsum_sub (core_summable (uniform N) he)] at h1
  simpa only [sum_range_succ,sum_range_zero,zero_add,Nat.reduceAdd,uniform_shell,deficit,core] using h1

private theorem contrast_of_box (c : Cell N) {a : ℝ} (ha : 0<a)
    (lo : ∀ i,3/4≤a*c.gap i) (hi : ∀ i,a*c.gap i≤8/5) : Contrast c := by
  intro i j
  have H := box_contrast (lo i) (hi i) (lo j) (hi j)
  apply (mul_le_mul_left (sq_pos_of_pos ha)).mp
  linarith only [H]

/-- On the absolute-gap box, lower bound the repulsive tangent remainder by
the complete first two shell remainders. Each sum is per cell. -/
private theorem raw_rep (c : Cell N) {a Z : ℝ} (ha : 0<a) (hZ : 9/8≤Z) :
    (∑ i,j (a*c.gap i))+(∑ i,j (a*scaledSpan c i 2))/8 ≤
      (core c 3-core (uniform N) 3)/a^3+(N:ℝ)*Z*j a := by
  have h1 := sum_j_scaled c ha (k:=1) (by decide)
  simp only [scaledSpan,span_one,Nat.cast_one,div_one,scaledDeficit_one] at h1
  rw [h1,sum_j_scaled c ha (k:=2) (by decide)]
  have h2 := deficit_eq_scaled c 3 (k:=2) (by decide)
  norm_num [inv_three (2:ℝ) (by norm_num)] at h2
  have hp := div_le_div_of_nonneg_right (core_two c) (pow_pos ha 3).le
  have sj : 0≤j a := by rw [j_factor ha]; positivity
  have budget := mul_le_mul_of_nonneg_right hZ (mul_nonneg (Nat.cast_nonneg N) sj)
  calc _ = (deficit c 3 1+deficit c 3 2)/a^3+(9/8)*((N:ℝ)*j a) := by rw [h2]; ring
       _ ≤ _ := by convert add_le_add hp budget using 1; ring

private theorem raw_charge (c : Cell N) {a L : ℝ} (ha : 0<a) (cap : Contrast c)
    (hL : L≤1061/1000-19/54) :
    e*(∑ i,h (a*scaledSpan c i 2))-(1061/1000)*(∑ i,h (a*c.gap i)) ≤
      (ionic c 1-ionic (uniform N) 1)/a-(N:ℝ)*L*h a := by
  have h1 := sum_h_scaled c ha (k:=1) (by decide)
  simp only [scaledSpan,span_one,Nat.cast_one,div_one,scaledDeficit_one] at h1
  rw [h1,sum_h_scaled c ha (k:=2) (by decide)]
  have h2 := deficit_eq_scaled c 1 (k:=2) (by decide)
  norm_num [ip_one] at h2
  have hp := div_le_div_of_nonneg_right (charge_bound c cap) ha.le
  unfold D at hp
  have sh : 0≤h a := by unfold h; positivity
  have budget := mul_le_mul_of_nonneg_right hL (mul_nonneg (Nat.cast_nonneg N) sh)
  unfold e
  calc _ = ((19/27)*deficit c 1 2-(1061/1000)*deficit c 1 1)/a -
          (1061/1000-19/54)*((N:ℝ)*h a) := by rw [h2]; ring
       _ ≤ _ := by convert sub_le_sub hp budget using 1; ring

/-- Arbitrary mean a. With Z=zeta(3), L=log(2) and 3*T*Z=L the
right side is exactly the total free-scale energy above the unit lattice. -/
theorem box_cell_coercive (c : Cell N) {a T Z L : ℝ} (ha : 0<a) (ht : t≤T)
    (hZ : 9/8≤Z) (hL : L≤1061/1000-19/54)
    (lo : ∀ i,3/4≤a*c.gap i) (hi : ∀ i,a*c.gap i≤8/5) :
    (1/100:ℝ)*(∑ i,h (a*c.gap i)) ≤
      T*((core c 3-core (uniform N) 3)/a^3+(N:ℝ)*Z*j a)+
      (ionic c 1-ionic (uniform N) 1)/a-(N:ℝ)*L*h a := by
  have raw := sum_le_sum (s:=(univ : Finset (ZMod N))) (fun i _ =>
    pair_coercive (lo i) (lo (i+1)) (hi i) (hi (i+1)))
  have ave (f : ℝ → ℝ) : (∑ i : ZMod N,f (a*c.gap (i+1)))=∑ i,f (a*c.gap i) := by
    simpa only [Nat.cast_one] using sum_shift (fun i => f (a*c.gap i)) 1
  have mid (i : ZMod N) : (a*c.gap i+a*c.gap (i+1))/2=a*scaledSpan c i 2 := by
    unfold scaledSpan; rw [span_pair]; norm_num; ring
  simp only [mid,G,sum_add_distrib,sum_sub_distrib,div_eq_mul_inv,←sum_mul,←mul_sum,ave] at raw
  let J := (∑ i,j (a*c.gap i))+(∑ i,j (a*scaledSpan c i 2))/8
  have Jpos : 0≤J := by
    have jp {x : ℝ} (h : 0<x) : 0≤j x := by rw [j_factor h]; positivity
    exact add_nonneg (sum_nonneg fun i _ => jp (mul_pos ha (c.gap_pos i)))
      (div_nonneg (sum_nonneg fun i _ => jp (mul_pos ha (scaledSpan_pos c i (by decide : 0<2)))) (by norm_num))
  have lhs := mul_le_mul_of_nonneg_right ht Jpos
  have tp : 0≤T := (show 0≤t by norm_num [t]).trans ht
  have rep := mul_le_mul_of_nonneg_left (raw_rep c ha hZ) tp
  have ch := raw_charge c ha (contrast_of_box c ha lo hi) hL
  dsimp only [J] at lhs
  linarith only [raw,lhs,rep,ch]

#print axioms box_cell_coercive
end
end Cubic
