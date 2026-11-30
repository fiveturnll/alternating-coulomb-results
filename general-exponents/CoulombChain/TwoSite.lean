import CoulombChain.CubicSums
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! A period-two comparison valid for every real exponent p ≥ 3 and all gap amplitudes. -/
noncomputable section
open Finset Real Filter
namespace CoulombChain.Fracture

private theorem sum_two (f : ZMod 2 → ℝ) : ∑ i,f i=f 0+f 1 := by
  have h := Positions.sum_over_val (N:=2) (fun j => f (j:ZMod 2))
  simpa only [ZMod.natCast_zmod_val,sum_range_succ,range_zero,sum_empty,
    zero_add,Nat.cast_zero,Nat.cast_one] using h

private theorem two_gaps (c : Cell 2) : c.gap 0+c.gap 1=2 := by
  simpa only [sum_two,Nat.cast_ofNat] using c.sum_gap

private theorem even_span (c : Cell 2) (i : ZMod 2) (m : ℕ) :
    span c i (2*m)=2*(m:ℝ) := by
  have pair : c.gap i+c.gap (i+1)=2 := by
    rcases (show ∀ j : ZMod 2,j=0 ∨ j=1 by decide) i with rfl|rfl
    · simpa only [zero_add] using two_gaps c
    · rw [show (1+1:ZMod 2)=0 by decide,add_comm]
      exact two_gaps c
  induction m with
  | zero => simp [span]
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega,span_succ,span_succ,ih]
    have e : ((2*m:ℕ):ZMod 2)=0 := by simp only [Nat.cast_mul,Nat.cast_ofNat,show (2:ZMod 2)=0 by decide,zero_mul]
    simp only [Nat.cast_add,Nat.cast_one,e,add_zero,zero_add]
    linarith only [pair]

private theorem odd_span (c : Cell 2) (i : ZMod 2) (m : ℕ) :
    span c i (2*m+1)=2*(m:ℝ)+c.gap i := by
  rw [span_succ,even_span]
  simp only [Nat.cast_mul,Nat.cast_ofNat,show (2:ZMod 2)=0 by decide,zero_mul,add_zero]

private def form (c : Cell 2) : ℝ := c.gap 0-1
private def A (c : Cell 2) : ℝ := 2*(form c)^2/(1-(form c)^2)
private def G (c : Cell 2) (m : ℕ) : ℝ :=
  shell c 1 (2*m+1)-shell (uniform 2) 1 (2*m+1)

private theorem gaps (c : Cell 2) : c.gap 0=1+form c ∧ c.gap 1=1-form c := by
  unfold form
  constructor <;> linarith only [two_gaps c]

private theorem shape (c : Cell 2) :
    0<1+form c ∧ 0<1-form c ∧ 0<1-(form c)^2 := by
  have ha := c.gap_pos 0
  have hb := c.gap_pos 1
  rw [(gaps c).1] at ha
  rw [(gaps c).2] at hb
  exact ⟨ha,hb,by nlinarith only [mul_pos ha hb]⟩

private theorem odd_value (c : Cell 2) (m : ℕ) :
    G c m=2*(form c)^2/((2*(m:ℝ)+1)*((2*m+1)^2-(form c)^2)) := by
  let K := 2*(m:ℝ)+1
  let d := form c
  have hk : 1≤K := by dsimp [K]; linarith only [Nat.cast_nonneg (α:=ℝ) m]
  have hk0 : 0<K := by linarith
  have h1 : 0<K+d := by linarith only [(shape c).1,hk,show d=form c by rfl]
  have h2 : 0<K-d := by linarith only [(shape c).2.1,hk,show d=form c by rfl]
  have h3 : 0<K^2-d^2 := by nlinarith only [mul_pos h1 h2]
  unfold G
  rw [uniform_shell]
  simp only [shell,sum_two,odd_span,ip_one,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,(gaps c).1,(gaps c).2]
  change 1/(2*(m:ℝ)+(1+d))+1/(2*m+(1-d))-2*(1/K)=2*d^2/(K*(K^2-d^2))
  rw [show 2*(m:ℝ)+(1+d)=K+d by dsimp [K]; ring,
    show 2*(m:ℝ)+(1-d)=K-d by dsimp [K]; ring]
  field_simp
  ring

private theorem odd_comparison (c : Cell 2) (m : ℕ) : 0≤G c m ∧ G c m≤A c*oddCube m := by
  let K := 2*(m:ℝ)+1
  let d := form c
  have hk : 1≤K := by dsimp [K]; linarith only [Nat.cast_nonneg (α:=ℝ) m]
  have hk0 : 0<K := by linarith
  have h3 : 0<1-d^2 := (shape c).2.2
  have h4 : 0≤K^2-1 := by nlinarith only [hk,sq_nonneg (K-1)]
  have h5 : 0<K^2-d^2 := by linarith only [h3,h4]
  rw [odd_value]
  change 0≤2*d^2/(K*(K^2-d^2)) ∧ 2*d^2/(K*(K^2-d^2))≤2*d^2/(1-d^2)*(1/K^3)
  constructor
  · positivity
  · rw [div_mul_div_comm,mul_one]
    apply div_le_div_of_nonneg_left (by positivity) (mul_pos h3 (pow_pos hk0 3))
    nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg d) h4) hk0.le]

private theorem ionic_bound (c : Cell 2) :
    ionic (uniform 2) 1-ionic c 1≤A c*((7/8)*Z 3) := by
  have hg := Summable.of_nonneg_of_le (fun m => (odd_comparison c m).1)
    (fun m => (odd_comparison c m).2) (odd_cube_sum.summable.mul_left (A c))
  have ht := hg.tsum_le_tsum (fun m => (odd_comparison c m).2) (odd_cube_sum.summable.mul_left (A c))
  rw [odd_cube_sum.summable.tsum_mul_left,odd_cube_sum.tsum_eq] at ht
  have evenEq (m : ℕ) : shell c 1 (2*m+2)=shell (uniform 2) 1 (2*m+2) := by
    rw [show 2*m+2=2*(m+1) by omega]
    simp only [shell,even_span]
  have hu := pair_summable (uniform 2) (q:=1) (by norm_num)
  have hc := pair_summable c (q:=1) (by norm_num)
  have pair (m : ℕ) : pairShell (uniform 2) 1 m-pairShell c 1 m=G c (m+1) := by
    simp only [pairShell,evenEq,G,show 2*(m+1)+1=2*m+3 by omega]
    ring
  have hs := hg.sum_add_tsum_nat_add 1
  rw [sum_range_one] at hs
  have id : ionic (uniform 2) 1-ionic c 1=∑' m,G c m := by
    rw [←hs]
    unfold ionic
    have pp := hu.tsum_sub hc
    simp only [pair] at pp
    have first : G c 0=shell c 1 1-shell (uniform 2) 1 1 := by rfl
    rw [first,pp]
    ring
  exact id.trans_le ht

private theorem cubic_nearest (c : Cell 2) : 6*A c≤deficit c 3 1 := by
  let d := form c
  have h1 : 0<1+d := (shape c).1
  have h2 : 0<1-d := (shape c).2.1
  have h3 : 0<1-d^2 := (shape c).2.2
  have id : 1/(1+d)^3+1/(1-d)^3-2-6*(2*d^2/(1-d^2)) =
      2*d^4*(9-5*d^2)/(1-d^2)^3 := by
    field_simp
    ring
  have hn : 0≤9-5*d^2 := by linarith only [h3]
  have rr : 0≤2*d^4*(9-5*d^2)/(1-d^2)^3 := by positivity
  simp only [deficit,shell,sum_two,span_one,Nat.cast_one,invPow_one,mul_one,Nat.cast_ofNat,(gaps c).1,(gaps c).2]
  rw [ip_three (shape c).1.le,ip_three (shape c).2.1.le]
  change 6*(2*d^2/(1-d^2))≤1/(1+d)^3+1/(1-d)^3-2
  linarith only [id,rr]

private theorem tangent_cubic {p x : ℝ} (hp : 3≤p) (hx : 0<x) :
    (p/3)*(invPow 3 x-1) ≤ invPow p x-1 := by
  have h := one_add_mul_self_le_rpow_one_add
    (show (-1 : ℝ) ≤ invPow 3 x - 1 by linarith only [invPow_pos 3 hx]) (show 1≤p/3 by linarith)
  rw [show 1+(invPow 3 x-1)=invPow 3 x by ring] at h
  have eq : (invPow 3 x)^(p/3)=invPow p x := by
    unfold invPow
    rw [←Real.rpow_mul hx.le,show -(3:ℝ)*(p/3)= -p by ring]
  rw [eq] at h
  linarith only [h]

private theorem core_bound (c : Cell 2) {p : ℝ} (hp : 3≤p) :
    2*p*A c ≤ core c p-core (uniform 2) p := by
  have hu := core_gain c (show 1<p by linarith)
  have tt : (p/3)*deficit c 3 1 ≤ deficit c p 1 := by
    simp only [deficit,shell,sum_two,span_one,Nat.cast_one,invPow_one,mul_one,Nat.cast_ofNat]
    linarith only [tangent_cubic hp (c.gap_pos 0),tangent_cubic hp (c.gap_pos 1)]
  have hh := mul_le_mul_of_nonneg_left (cubic_nearest c) (show 0≤p/3 by linarith)
  linarith only [hu,tt,hh]

/-- A nonlinear comparison over the entire admissible two-particle cell. -/
theorem two_site_uniqueness (c : Cell 2) {p ρ : ℝ} (hp : 3≤p) (hr : 0<ρ)
    (h : (7/8)*Z 3<2*p*ρ^(p-1)) :
    energy (uniform 2) p 1 ρ ≤ energy c p 1 ρ ∧
    (energy c p 1 ρ=energy (uniform 2) p 1 ρ ↔ c=uniform 2) := by
  by_cases hu : c=uniform 2
  · simp [hu]
  have hd : form c≠0 := by
    intro e
    obtain ⟨i,hi⟩ := gap_ne_one_of_ne_uniform hu
    rcases (show ∀ j : ZMod 2,j=0 ∨ j=1 by decide) i with rfl|rfl
    · exact hi (by linarith only [(gaps c).1,e])
    · exact hi (by linarith only [(gaps c).2,e])
  have ha : 0<A c := div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hd)) (shape c).2.2
  have ti := ionic_bound c
  have tc := mul_le_mul_of_nonneg_left (core_bound c hp) (Real.rpow_pos_of_pos hr (p-1)).le
  have zz := mul_lt_mul_of_pos_right h ha
  have strict : 0< ρ^(p-1)*(core c p-core (uniform 2) p)+ionic c 1-ionic (uniform 2) 1 := by
    linarith only [ti,tc,zz]
  have pos := mul_pos hr strict
  have mult : ρ*ρ^(p-1)=ρ^p := by rw [Real.rpow_sub hr,Real.rpow_one]; field_simp
  have E : energy (uniform 2) p 1 ρ<energy c p 1 ρ := by
    unfold energy
    norm_num only [Nat.cast_ofNat,div_self (by norm_num : (2:ℝ)≠0),one_mul,Real.rpow_one]
    rw [mul_sub,mul_add,←mul_assoc,mult] at pos
    linarith only [pos]
  exact ⟨E.le,⟨fun e => (E.ne' e).elim,fun e => (hu e).elim⟩⟩

end CoulombChain.Fracture
