import GapBound
import CoulombChain.GlobalGeometry

open Finset Filter
open scoped Topology
open CoulombChain CoulombChain.GlobalPairs

namespace GapBound
noncomputable section
variable {N : ℕ} [NeZero N]

theorem first_deficit (c : Cell N) : ∑ i, h (c.gap i) = D c 1 := by
  have eq (i : ZMod N) : h (c.gap i)=1/c.gap i+c.gap i-2 := by
    unfold h; field_simp [(c.gap_pos i).ne']; ring
  simp only [eq, sum_sub_distrib, sum_add_distrib, c.sum_gap, sum_const, card_univ,
    ZMod.card, nsmul_eq_mul, D, deficit, shell, ip_one, span_one, Nat.cast_one]
  ring

private def weightOdd (k : ℝ) : ℝ := 1/k^3+1/(4*k^2)

private theorem odd_shell (c : Cell N) (m : ℕ) :
    D c (tail m) ≤ weightOdd (tail m)*D c 1 + leftW (tail m)*D c (evenBefore m) +
      rightW (tail m)*D c (evenBefore (m+1)) := by
  let k := tail m
  let v := evenBefore m
  have hk : 1<(k:ℝ) := by exact_mod_cast (by dsimp [k,tail]; omega : 1<k)
  have hv : 0<v := even_pos m
  have inc : 1+v=k := by dsimp [k,v,tail,evenBefore]; omega
  have nxt : k+1=evenBefore (m+1) := by dsimp [k,tail,evenBefore]; omega
  have point (i : ZMod N) :
      (1/(span c i k)+1/(span c (i+1) k))/2 ≤
      (1/(k:ℝ)^3)*((1/c.gap i+1/c.gap (i+(k:ZMod N)))/2) +
      leftW k*(1/span c (i+1) v)+rightW k*(1/span c i (k+1)) +
      (1/(4*(k:ℝ)^2))*((h (c.gap i)+h (c.gap (i+(k:ZMod N))))/2) := by
    let a := c.gap i
    let b := c.gap (i+(k:ZMod N))
    let u := span c (i+1) v
    have ht := three_distances (a:=a) (b:=b) (c:=u) (c.gap_pos _) (c.gap_pos _) (span_pos _ _ hv) hk.le
    have hc := mul_le_mul_of_nonneg_left (contrast_gap (a:=a) (b:=b) (c.gap_pos _) (c.gap_pos _))
      (show 0≤1/(4*(k:ℝ)^2) by positivity)
    have a1 : span c i k=a+u := by rw [←inc,span_add,span_one,Nat.cast_one]
    have a2 : span c (i+1) k=u+b := by
      have kk : v+1=k := by omega
      rw [←kk,span_succ]
      dsimp only [u,b]
      rw [show (i+1)+(v:ZMod N) = i+(k:ZMod N) by rw [←inc]; push_cast; abel]
    have a3 : span c i (k+1)=a+u+b := by rw [span_succ,a1]
    rw [a1,a2,a3,add_comm a u]
    change (1/(u+a)+1/(u+b))/2 ≤ 1/(k:ℝ)^3*((1/a+1/b)/2)+leftW k*(1/u)+
      rightW k*(1/(u+a+b))+1/(4*(k:ℝ)^2)*((h a+h b)/2)
    simp only [div_eq_mul_inv,mul_inv_rev,add_comm a u] at ht hc ⊢
    linarith only [ht,hc]
  have hs := sum_le_sum (s:=(univ : Finset (ZMod N))) (fun i _ => point i)
  have hl := pair_average (fun i => 1/span c i k) 1
  have hone := pair_average (fun i => 1/c.gap i) k
  have hh := pair_average (fun i => h (c.gap i)) k
  have hev := sum_shift (fun i => 1/span c i v) 1
  simp only [Nat.cast_one] at hl hev
  simp only [sum_add_distrib,←mul_sum] at hs
  rw [hl,hone,hh,hev,first_deficit] at hs
  have ker := congrArg (fun f : ℝ => (N:ℝ)*f) (uniform_coeff hk)
  have hreal : (v:ℝ)=(k:ℝ)-1 := by
    have hh : (v:ℝ)+1=k := by exact_mod_cast (by omega : v+1=k)
    linarith only [hh]
  change D c k ≤ weightOdd k*D c 1+leftW k*D c v+rightW k*D c (evenBefore (m+1))
  rw [←nxt]
  simp only [weightOdd,D,deficit,shell,ip_one,span_one,Nat.cast_one,Nat.cast_add,div_one,one_div_one,
    one_mul,mul_one] at hs ⊢
  rw [←hreal] at ker
  simp only [div_eq_mul_inv] at ker hs ⊢
  linarith only [hs,ker]

-- Rational upper bound for the sum of the remaining odd-shell weights.
private def capTail (k : ℝ) : ℝ := 1/(4*(k-1)^2)+1/(8*(k-1))
private def capCost (m : ℕ) : ℝ := match m with
  | 0 => weightOdd 3+weightOdd 5+weightOdd 7+weightOdd 9+capTail 11
  | 1 => weightOdd 5+weightOdd 7+weightOdd 9+capTail 11
  | 2 => weightOdd 7+weightOdd 9+capTail 11
  | 3 => weightOdd 9+capTail 11
  | n+4 => capTail (2*(n:ℝ)+11)

private theorem cap_step (m : ℕ) : weightOdd (tail m)+capCost (m+1)≤capCost m := by
  rcases m with _|m <;> [norm_num [capCost, weightOdd, tail, capTail]; skip]
  rcases m with _|m <;> [norm_num [capCost, weightOdd, tail, capTail]; skip]
  rcases m with _|m <;> [norm_num [capCost, weightOdd, tail, capTail]; skip]
  rcases m with _|m <;> [norm_num [capCost, weightOdd, tail, capTail]; skip]
  let k := 2*(m:ℝ)+11
  have hk : 3≤k := by dsimp [k]; linarith only [Nat.cast_nonneg (α:=ℝ) m]
  have hk1 : 0<k-1 := by linarith
  have hk0 : 0<k := by linarith
  have hk2 : 0<k+1 := by linarith
  have id : capTail k-capTail (k+2)-weightOdd k =
      (k^3+8*k^2-k-4)/(4*k^3*(k-1)^2*(k+1)^2) := by
    unfold capTail weightOdd
    rw [show k+2-1=k+1 by ring]
    field_simp [hk1.ne',hk0.ne',hk2.ne']; ring
  have nn : 0≤k^3+8*k^2-k-4 := by
    nlinarith only [mul_nonneg (sq_nonneg k) (sub_nonneg.mpr hk), sq_nonneg (k-1), hk]
  have hn : 0≤(k^3+8*k^2-k-4)/(4*k^3*(k-1)^2*(k+1)^2) := by positivity
  have he : weightOdd k+capTail (k+2)≤capTail k := by linarith only [id,hn]
  norm_num [k,capCost,tail,Nat.cast_add,Nat.cast_succ, mul_add, add_assoc] at he ⊢
  exact he

private theorem cap_nonneg (m : ℕ) : 0≤capCost m := by
  rcases m with _|m <;> [norm_num [capCost,weightOdd,capTail]; skip]
  rcases m with _|m <;> [norm_num [capCost,weightOdd,capTail]; skip]
  rcases m with _|m <;> [norm_num [capCost,weightOdd,capTail]; skip]
  rcases m with _|m <;> [norm_num [capCost,weightOdd,capTail]; skip]
  change 0≤capTail (2*(m:ℝ)+11)
  unfold capTail
  have hh : 0<2*(m:ℝ)+11-1 := by linarith only [Nat.cast_nonneg (α:=ℝ) m]
  positivity

private def reserveEven (m : ℕ) : ℝ := 1-leftW (tail m)
private theorem reserve_step (m : ℕ) : rightW (tail m) ≤ reserveEven (m+1) := by
  let k : ℝ := tail m
  have hk : 0<k := by dsimp [k]; exact_mod_cast tail_pos m
  have hplus : ((tail (m+1):ℕ):ℝ)=k+2 := by dsimp [k,tail]; push_cast; ring
  have hk2 : 0<k+2 := by positivity
  have eq : 1-leftW (k+2)-rightW k=(5*k^2+10*k+4)/(k^3*(k+2)^3) := by
    unfold leftW rightW; field_simp [hk.ne',hk2.ne']; ring
  have nn : 0≤(5*k^2+10*k+4)/(k^3*(k+2)^3) := by positivity
  unfold reserveEven
  rw [hplus]
  change rightW k≤_
  linarith only [eq,nn]

private theorem reserve_le (m : ℕ) : reserveEven m≤1 := by
  have hk : 0<(tail m:ℝ) := by exact_mod_cast tail_pos m
  have nn : 0≤leftW (tail m) := by unfold leftW; positivity
  unfold reserveEven; linarith only [nn]

private def credit (c : Cell N) (m : ℕ) : ℝ :=
  reserveEven m*D c (evenBefore m)-capCost m*D c 1
private theorem telescopes (c : Cell N) (m : ℕ) :
    credit c m-credit c (m+1)≤D c (evenBefore m)-D c (tail m) := by
  have a := odd_shell c m
  have b := mul_le_mul_of_nonneg_right (cap_step m) (Dnon c (by decide : 0<1))
  have b' := mul_le_mul_of_nonneg_right (reserve_step m) (Dnon c (even_pos (m+1)))
  unfold credit reserveEven at *
  linarith only [a,b,b']

/-- Coulomb deficit bound in the spatial order of the actual cell.
The per-cell convention sums over N particles. -/
theorem charge_bound (c : Cell N) :
    (19/27:ℝ)*D c 2-(11103/10000)*D c 1 ≤ ionic c 1-ionic (uniform N) 1 := by
  let Q := fun m => pairShell c 1 m-pairShell (uniform N) 1 m
  have qeq (m : ℕ) : Q m=D c (evenBefore m)-D c (tail m) := by
    simp only [Q,pairShell,uniform_shell,D,deficit,evenBefore,tail]
    ring
  have partialBound (n : ℕ) : credit c 0-credit c n ≤ ∑ m ∈ range n,Q m := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      rw [qeq n]
      linarith only [ih,telescopes c n]
  have weak (n : ℕ) : credit c 0 ≤ (∑ m ∈ range n,Q m)+D c (evenBefore n) := by
    have a := mul_le_mul_of_nonneg_right (reserve_le n) (Dnon c (even_pos n))
    have b := mul_nonneg (cap_nonneg n) (Dnon c (by decide : 0<1))
    have h := partialBound n
    unfold credit at h ⊢
    linarith only [a,b,h]
  have hp := pair_summable c (by norm_num : (0:ℝ)≤1)
  have hu := pair_summable (uniform N) (by norm_num : (0:ℝ)≤1)
  have hq : Summable Q := hp.sub hu
  have inj : Function.Injective evenBefore := by intro i j; unfold evenBefore; omega
  have he := ((Dsummable c).comp_injective inj).tendsto_atTop_zero
  have lim := hq.hasSum.tendsto_sum_nat.add he
  rw [add_zero] at lim
  have cl := ge_of_tendsto' lim weak
  have z : credit c 0=(19/27)*D c 2-capCost 0*D c 1 := by
    unfold credit reserveEven; norm_num [tail,evenBefore,leftW]
  have cb : 1+capCost 0≤(11103/10000:ℝ) := by norm_num [capCost,weightOdd,capTail]
  have b := mul_le_mul_of_nonneg_right cb (Dnon c (by decide : 0<1))
  have charge : ionic c 1-ionic (uniform N) 1= -D c 1+∑' m,Q m := by
    dsimp only [Q]; rw [hp.tsum_sub hu]
    simp only [ionic,D,deficit,uniform_shell,Nat.cast_one,invPow_one,mul_one]
    ring
  rw [charge]
  linarith only [z,cl,b]

private theorem inv_four (x : ℝ) (hx : 0<x) : invPow 4 x = 1/x^4 := by
  unfold invPow; rw [Real.rpow_neg hx.le]
  norm_num [one_div]
  norm_cast

private theorem sum_j (c : Cell N) {k : ℕ} (hk : 0<k) :
    ∑ i, j (scaledSpan c i k)=scaledDeficit c 4 k := by
  have eq (i : ZMod N) : j (scaledSpan c i k)=
      invPow 4 (scaledSpan c i k)+4*scaledSpan c i k-5 := by
    rw [inv_four _ (scaledSpan_pos c i hk)]; rfl
  simp only [eq,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_scaledSpan c hk,sum_const,card_univ,
    ZMod.card,nsmul_eq_mul,scaledDeficit]
  ring

private theorem sum_h (c : Cell N) {k : ℕ} (hk : 0<k) :
    ∑ i, h (scaledSpan c i k)=scaledDeficit c 1 k := by
  have eq (i : ZMod N) : h (scaledSpan c i k)=
      invPow 1 (scaledSpan c i k)+scaledSpan c i k-2 := by
    unfold h; rw [ip_one]; field_simp [(scaledSpan_pos c i hk).ne']; ring
  simp only [eq,sum_add_distrib,sum_sub_distrib,sum_scaledSpan c hk,sum_const,card_univ,
    ZMod.card,nsmul_eq_mul,scaledDeficit]
  ring

private theorem core_two (c : Cell N) :
    deficit c 4 1+deficit c 4 2 ≤ core c 4-core (uniform N) 4 := by
  have h0 : (1:ℝ)<4 := by norm_num
  have hs := (core_summable c h0).sub (core_summable (uniform N) h0)
  have hpoint (n : ℕ) : 0≤shell c 4 (n+1)-shell (uniform N) 4 (n+1) := by
    simpa only [uniform_shell,deficit] using deficit_nonneg c (by norm_num : (0:ℝ)≤4) (Nat.succ_pos n)
  have hfirst := hs.sum_le_tsum (range 2) (fun n _ => hpoint n)
  rw [(core_summable c h0).tsum_sub (core_summable (uniform N) h0)] at hfirst
  simpa only [sum_range_succ,sum_range_zero,zero_add,Nat.reduceAdd,uniform_shell,deficit,core] using hfirst

/-- Normalized coercivity, per cell, for the full infinite Coulomb and quartic sums. -/
theorem cell_coercive (c : Cell N) (hc : ∀ i, c.gap i≤7/2) {T : ℝ} (hT : t≤T) :
    (1/2000:ℝ)*D c 1 ≤ T*(core c 4-core (uniform N) 4)+ionic c 1-ionic (uniform N) 1 := by
  have loc := sum_le_sum (s:=(univ : Finset (ZMod N)))
    (fun i _ => pair_coercive (c.gap_pos i) (c.gap_pos (i+1)) (hc _) (hc _))
  have ave (f : ℝ → ℝ) : (∑ i : ZMod N,f (c.gap (i+1)))=∑ i,f (c.gap i) := by
    simpa only [Nat.cast_one] using sum_shift (fun i => f (c.gap i)) 1
  have mid (i : ZMod N) : (c.gap i+c.gap (i+1))/2=scaledSpan c i 2 := by
    unfold scaledSpan; rw [span_pair]; norm_num
  have hj := sum_j c (k:=1) (by decide)
  simp only [scaledSpan,span_one,Nat.cast_one,div_one,scaledDeficit_one] at hj
  simp only [mid,G,sum_add_distrib,sum_sub_distrib,div_eq_mul_inv,←sum_mul,←mul_sum,
    ave,hj,first_deficit,sum_j c (by decide : 0<2),sum_h c (by decide : 0<2)] at loc
  have dh := deficit_eq_scaled c 1 (k:=2) (by decide)
  have dj := deficit_eq_scaled c 4 (k:=2) (by decide)
  norm_num [ip_one,inv_four (2:ℝ) (by norm_num)] at dh dj
  have ht : 0≤t := by norm_num [t]
  have ar := core_two c
  have nn : 0≤core c 4-core (uniform N) 4 :=
    (add_nonneg (deficit_nonneg c (by norm_num : (0:ℝ)≤4) (by decide : 0<1))
      (deficit_nonneg c (by norm_num : (0:ℝ)≤4) (by decide : 0<2))).trans ar
  have atT := mul_le_mul_of_nonneg_left ar ht
  have up := mul_le_mul_of_nonneg_right hT nn
  have ch := charge_bound c
  unfold D at loc ch ⊢
  unfold e at loc
  linarith only [loc,dh,congrArg (fun v : ℝ => t*v) dj,atT,up,ch]

/-- Two-sided physical energy gap; divide by two for the one-sided convention. -/
theorem physical_coercivity {ρ : ℝ} (c : Cell N) (hp : 0<ρ) (hρ : t≤ρ^3)
    (cap : ∀ i,c.gap i≤7/2) :
    (2/(N:ℝ))*ρ*(1/2000:ℝ)*(∑ i,h (c.gap i)) ≤ energy c 4 1 ρ-energy (uniform N) 4 1 ρ := by
  have b := cell_coercive c cap hρ
  have npos : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have scaled := mul_le_mul_of_nonneg_left b (show 0≤(2/(N:ℝ))*ρ by positivity)
  rw [first_deficit]
  unfold energy
  rw [Real.rpow_one,show ρ^(4:ℝ)=ρ^(4:ℕ) by norm_cast]
  linarith only [scaled]

/-- The original ordered-coordinate cutoff converges to a gap satisfying the bound. -/
theorem coordinate_coercivity {ρ : ℝ} (X : Positions N ρ) (hp : 0<ρ) (hρ : t≤ρ^3)
    (cap : ∀ i : ℤ,X.gap i≤7/2) :
    ∃ Δ : ℝ,
      Tendsto (fun n => X.cutoff 4 1 n-(Positions.equidistant X.even_period hp).cutoff 4 1 n)
        atTop (𝓝 Δ) ∧
      (2/(N:ℝ))*ρ*(1/2000:ℝ)*(∑ i : ZMod N,h (X.gap i.val))≤Δ := by
  refine ⟨energy (X.toCell hp) 4 1 ρ-energy (uniform N) 4 1 ρ, ?_, ?_⟩
  · have l := (X.cutoff_limit hp (by norm_num : (1:ℝ)<4) (by norm_num : (0:ℝ)<1)).sub
      ((Positions.equidistant X.even_period hp).cutoff_limit hp (by norm_num : (1:ℝ)<4) (by norm_num : (0:ℝ)<1))
    rwa [Positions.equidistant_cell] at l
  · exact physical_coercivity (X.toCell hp) hp hρ (fun i => cap i.val)

/-- A nonuniform cell that ties or beats the uniform energy has a gap strictly over the cap. -/
theorem competing_gap {ρ : ℝ} (X : Positions N ρ) (hp : 0<ρ) (hρ : t≤ρ^3)
    (hu : ∃ i : ℤ,X.x i≠(i:ℝ)/ρ)
    (he : energy (X.toCell hp) 4 1 ρ≤energy (uniform N) 4 1 ρ) :
    ∃ i : ℤ, 7/2<X.gap i := by
  by_contra! cap
  have hc : X.toCell hp≠uniform N := by
    intro eq
    obtain ⟨i,hi⟩ := hu
    exact hi ((X.cell_uniform_iff hp).mp eq i)
  obtain ⟨i,hi⟩ := gap_ne_one_of_ne_uniform hc
  let c := X.toCell hp
  have single : 0<h (c.gap i) := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hi)) (c.gap_pos i)
  have reach := single_le_sum (s:=(univ : Finset (ZMod N))) (f:=fun j => h (c.gap j))
    (fun j _ => div_nonneg (sq_nonneg _) (c.gap_pos j).le) (mem_univ i)
  have positive := single.trans_le reach
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have bound := physical_coercivity c hp hρ (fun i => cap i.val)
  have pos : 0<(2/(N:ℝ))*ρ*(1/2000:ℝ)*(∑ j,h (c.gap j)) :=
    mul_pos (mul_pos (mul_pos (div_pos (by norm_num) np) hp) (by norm_num)) positive
  change energy c 4 1 ρ≤_ at he
  exact (not_lt_of_ge (sub_nonpos.mpr he)) (pos.trans_le bound)

#print axioms competing_gap
#print axioms charge_bound
#print axioms cell_coercive
#print axioms coordinate_coercivity

end
end GapBound
