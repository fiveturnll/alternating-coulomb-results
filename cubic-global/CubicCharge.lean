import CubicBounds
import CoulombChain.GlobalGeometry

open Finset Filter
open scoped Topology
open CoulombChain CoulombChain.GlobalPairs

namespace Cubic
noncomputable section
variable {N : ℕ} [NeZero N]

theorem first_deficit (c : Cell N) : ∑ i, h (c.gap i) = D c 1 := by
  have eq (i : ZMod N) : h (c.gap i)=1/c.gap i+c.gap i-2 := by
    unfold h; field_simp [(c.gap_pos i).ne']; ring
  simp only [eq, sum_sub_distrib, sum_add_distrib, c.sum_gap, sum_const, card_univ,
    ZMod.card, nsmul_eq_mul, D, deficit, shell, ip_one, span_one, Nat.cast_one]
  ring

def Contrast (c : Cell N) : Prop := ∀ i j, 7*(c.gap i-c.gap j)^2≤(c.gap i+c.gap j)^2

private def weightOdd (k : ℝ) : ℝ := 1/k^3+1/(28*k^2)

private theorem odd_shell (c : Cell N) (cap : Contrast c) (m : ℕ) :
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
      (1/(28*(k:ℝ)^2))*((h (c.gap i)+h (c.gap (i+(k:ZMod N))))/2) := by
    let a := c.gap i
    let b := c.gap (i+(k:ZMod N))
    let u := span c (i+1) v
    have ht := three_distances (a:=a) (b:=b) (c:=u) (c.gap_pos _) (c.gap_pos _) (span_pos _ _ hv) hk.le
    have hc := mul_le_mul_of_nonneg_left (contrast_gap (a:=a) (b:=b) (c.gap_pos _) (c.gap_pos _) (cap _ _))
      (show 0≤1/(28*(k:ℝ)^2) by positivity)
    have a1 : span c i k=a+u := by rw [←inc,span_add,span_one,Nat.cast_one]
    have a2 : span c (i+1) k=u+b := by
      have kk : v+1=k := by omega
      rw [←kk,span_succ]
      dsimp only [u,b]
      rw [show (i+1)+(v:ZMod N) = i+(k:ZMod N) by rw [←inc]; push_cast; abel]
    have a3 : span c i (k+1)=a+u+b := by rw [span_succ,a1]
    rw [a1,a2,a3,add_comm a u]
    change (1/(u+a)+1/(u+b))/2 ≤ 1/(k:ℝ)^3*((1/a+1/b)/2)+leftW k*(1/u)+
      rightW k*(1/(u+a+b))+1/(28*(k:ℝ)^2)*((h a+h b)/2)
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
private def capTail (k : ℝ) : ℝ := 1/(4*(k-1)^2)+1/(56*(k-1))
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
      (k^3+56*k^2-k-28)/(28*k^3*(k-1)^2*(k+1)^2) := by
    unfold capTail weightOdd
    rw [show k+2-1=k+1 by ring]
    field_simp [hk1.ne',hk0.ne',hk2.ne']; ring
  have nn : 0≤k^3+56*k^2-k-28 := by
    nlinarith only [mul_nonneg (sq_nonneg k) (sub_nonneg.mpr hk), sq_nonneg (k-1), hk]
  have hn : 0≤(k^3+56*k^2-k-28)/(28*k^3*(k-1)^2*(k+1)^2) := by positivity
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
private theorem telescopes (c : Cell N) (cap : Contrast c) (m : ℕ) :
    credit c m-credit c (m+1)≤D c (evenBefore m)-D c (tail m) := by
  have a := odd_shell c cap m
  have b := mul_le_mul_of_nonneg_right (cap_step m) (Dnon c (by decide : 0<1))
  have b' := mul_le_mul_of_nonneg_right (reserve_step m) (Dnon c (even_pos (m+1)))
  unfold credit reserveEven at *
  linarith only [a,b,b']

/-- Coulomb deficit bound in the spatial order of the actual cell.
The per-cell convention sums over N particles. -/
theorem charge_bound (c : Cell N) (cap : Contrast c) :
    (19/27:ℝ)*D c 2-(1061/1000)*D c 1 ≤ ionic c 1-ionic (uniform N) 1 := by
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
      linarith only [ih,telescopes c cap n]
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
  have cb : 1+capCost 0≤(1061/1000:ℝ) := by norm_num [capCost,weightOdd,capTail]
  have b := mul_le_mul_of_nonneg_right cb (Dnon c (by decide : 0<1))
  have charge : ionic c 1-ionic (uniform N) 1= -D c 1+∑' m,Q m := by
    dsimp only [Q]; rw [hp.tsum_sub hu]
    simp only [ionic,D,deficit,uniform_shell,Nat.cast_one,invPow_one,mul_one]
    ring
  rw [charge]
  linarith only [z,cl,b]


#print axioms charge_bound
end
end Cubic
