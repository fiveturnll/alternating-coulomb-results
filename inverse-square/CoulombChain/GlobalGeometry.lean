import CoulombChain.LocalRemainder
import CoulombChain.OddInterpolation

noncomputable section
open Finset Real Filter
open scoped Topology
namespace CoulombChain.GlobalPairs
variable {N : ℕ} [NeZero N]

def penalty (c : Cell N) : ℝ := ∑ i, phi (c.gap i)

theorem penalty_pos (c : Cell N) (hc : c≠uniform N) : 0<penalty c := by
  obtain ⟨i,hi⟩ := gap_ne_one_of_ne_uniform hc
  have pos : 0<phi (c.gap i) := by
    have sq : 0<(c.gap i-1)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hi)
    have p4 : 0<(c.gap i-1)^4 := by nlinarith only [mul_pos sq sq]
    exact div_pos p4 (mul_pos (c.gap_pos i) (sq_pos_of_pos (by linarith [c.gap_pos i])))
  exact pos.trans_le (single_le_sum (s:=univ) (f:=fun j => phi (c.gap j))
    (fun j _ => div_nonneg (by positivity) (mul_nonneg (c.gap_pos j).le (sq_nonneg _))) (mem_univ i))

theorem span_add (c : Cell N) (i : ZMod N) (k j : ℕ) :
    span c i (k+j)=span c i k+span c (i+(k:ZMod N)) j := by
  unfold span
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro n _
  push_cast
  rw [add_assoc]

theorem span_pair (c : Cell N) (i : ZMod N) :
    span c i 2=c.gap i+c.gap (i+1) := by
  simpa only [span_one,Nat.cast_one] using span_succ c i 1

theorem even_cost_sum (c : Cell N) :
    (∑ i, evenCost (c.gap i) (c.gap (i+1)))=D c 2 := by
  have h (i : ZMod N) : evenCost (c.gap i) (c.gap (i+1)) =
      1/(span c i 2)-1/2+(span c i 2-2)/4 := by
    rw [span_pair]
    have hp := add_pos (c.gap_pos i) (c.gap_pos (i+1))
    unfold evenCost
    field_simp [hp.ne']; ring
  simp only [h,D,deficit,shell,ip_one,Nat.cast_ofNat,div_eq_mul_inv,sum_add_distrib,
    sum_sub_distrib,←sum_mul,sum_const,card_univ,ZMod.card,nsmul_eq_mul,sum_span]
  norm_num
  ring

theorem pair_average (f : ZMod N → ℝ) (j : ℕ) :
    ∑ i,(f i+f (i+(j:ZMod N)))/2 = ∑ i,f i := by
  simp only [div_eq_mul_inv,←sum_mul,sum_add_distrib,sum_shift f j]
  ring

theorem local_square_budget (c : Cell N) :
    (3/16:ℝ)*penalty c ≤ localSquares c/3 + (2/5)*D c 2 := by
  have h := sum_le_sum (s := (univ : Finset (ZMod N)))
    (fun i _ => margin_bound (c.gap_pos i) (c.gap_pos (i+1)))
  have hm := pair_average (fun i => phi (c.gap i)) 1
  simp only [Nat.cast_one] at hm
  simp only [meanPhi,sum_add_distrib,←mul_sum] at h
  rw [hm,even_cost_sum] at h
  simp only [localSquares,penalty]
  simpa only [div_eq_mul_inv,←sum_mul] using h

theorem local_squares_nonneg (c : Cell N) : 0≤localSquares c := by
  unfold localSquares pairSquare
  positivity

theorem uniform_coeff {k : ℝ} (hk : 1<k) :
    1/k^3+leftW k/(k-1)+rightW k/(k+1)=1/k := by
  unfold leftW rightW
  have h : 0<k := by linarith
  have h1 : k-1≠0 := by linarith
  have h2 : k+1≠0 := by linarith
  field_simp [h.ne',h1,h2]; ring

theorem shell_interpolation (c : Cell N) (m : ℕ) :
    D c (tail m) ≤ (1/(tail m:ℝ)^3)*D c 1 + leftW (tail m)*D c (evenBefore m) +
     rightW (tail m)*D c (evenBefore (m+1)) + (1/(tail m:ℝ)^2)*penalty c := by
  let k := tail m
  let e := evenBefore m
  have hk : 1<(k:ℝ) := by exact_mod_cast (by dsimp [k,tail]; omega : 1<k)
  have he : 0<e := even_pos m
  have inc : 1+e=k := by dsimp [k,e,tail,evenBefore]; omega
  have nxt : k+1=evenBefore (m+1) := by dsimp [k,tail,evenBefore]; omega
  have point (i : ZMod N) :
      (1/(span c i k)+1/(span c (i+1) k))/2 ≤
      (1/(k:ℝ)^3)*((1/c.gap i+1/c.gap (i+(k:ZMod N)))/2) +
      leftW k*(1/span c (i+1) e)+rightW k*(1/span c i (k+1)) +
      (1/(k:ℝ)^2)*meanPhi (c.gap i) (c.gap (i+(k:ZMod N))) := by
    let a := c.gap i
    let b := c.gap (i+(k:ZMod N))
    let d := span c (i+1) e
    have ht := three_distances (a:=a) (b:=b) (c:=d) (c.gap_pos _) (c.gap_pos _) (span_pos _ _ he) hk.le
    have cc := contrast_bound (a:=a) (b:=b) (c.gap_pos _) (c.gap_pos _)
    have hc := mul_le_mul_of_nonneg_left cc (show 0≤1/(4*(k:ℝ)^2) by positivity)
    have a1 : span c i k=a+d := by rw [←inc,span_add,span_one,Nat.cast_one]
    have a2 : span c (i+1) k=d+b := by
      have kk : e+1=k := by omega
      rw [←kk,span_succ]
      dsimp only [d,b]
      rw [show (i+1)+(e:ZMod N) = i+(k:ZMod N) by rw [←inc]; push_cast; abel]
    have a3 : span c i (k+1)=a+d+b := by rw [span_succ,a1]
    rw [a1,a2,a3,add_comm a d]
    change (1/(d+a)+1/(d+b))/2 ≤ 1/(k:ℝ)^3*((1/a+1/b)/2)+leftW k*(1/d)+
      rightW k*(1/(d+a+b))+1/(k:ℝ)^2*meanPhi a b
    simp only [contrastCost,div_eq_mul_inv,mul_inv_rev,add_comm a d] at ht hc ⊢
    linarith only [ht,hc]
  have hs := sum_le_sum (s:= (univ : Finset (ZMod N))) (fun i _ => point i)
  have hleft := pair_average (fun i => 1/span c i k) 1
  have hone := pair_average (fun i => 1/c.gap i) k
  have hphi := pair_average (fun i => phi (c.gap i)) k
  have hev := sum_shift (fun i => 1/span c i e) 1
  simp only [Nat.cast_one] at hleft hev
  simp only [meanPhi,sum_add_distrib,←mul_sum] at hs
  rw [hleft,hone,hphi,hev] at hs
  have ker := congrArg (fun f : ℝ => (N:ℝ)*f) (uniform_coeff hk)
  have hreal : (e:ℝ)=(k:ℝ)-1 := by
    have h : (e:ℝ)+1=k := by exact_mod_cast (by omega : e+1=k)
    linarith only [h]
  change D c k ≤ 1/(k:ℝ)^3*D c 1+leftW k*D c e+rightW k*D c (evenBefore (m+1))+
    1/(k:ℝ)^2*penalty c
  rw [←nxt]
  simp only [D,deficit,shell,ip_one,span_one,Nat.cast_one,Nat.cast_add,div_one,one_div_one,penalty]
  rw [←hreal] at ker
  simp only [div_eq_mul_inv] at ker hs ⊢
  linarith only [hs,ker]

private theorem span_N (c : Cell N) (i : ZMod N) : span c i N=N := by
  have h := Positions.sum_over_val (N:=N) (fun n => c.gap (i+(n:ZMod N)))
  simp only [ZMod.natCast_zmod_val] at h
  exact h.symm.trans ((Equiv.sum_comp (Equiv.addLeft i) c.gap).trans c.sum_gap)

private theorem span_lower (c : Cell N) (k : ℕ) :
    ∀ i : ZMod N, (k:ℝ)-N≤span c i k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro i
    by_cases hk : N≤k
    · have hN : 0<N := Nat.pos_of_ne_zero (NeZero.ne N)
      have he : (k-N)+N=k := by omega
      have h := ih (k-N) (by omega) i
      have hs := span_add c i (k-N) N
      rw [he,span_N] at hs
      rw [Nat.cast_sub hk] at h
      linarith only [h,hs]
    · have h : (k:ℝ)≤N := by exact_mod_cast (by omega : k≤N)
      have hn : 0≤span c i k := sum_nonneg (fun j _ => (c.gap_pos _).le)
      linarith only [h,hn]

theorem Dsummable (c : Cell N) : Summable (D c) := by
  have hs := (Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).mul_left (2*(N:ℝ)^2)
  apply Summable.of_norm_bounded_eventually_nat _ hs
  filter_upwards [eventually_ge_atTop (2*N)] with k hk
  have hn : 0<N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hkn : 0<k := by omega
  have hrr : 2*(N:ℝ)≤k := by exact_mod_cast hk
  have hN : 0<(N:ℝ) := by exact_mod_cast hn
  have hK : 0<(k:ℝ) := by exact_mod_cast hkn
  have hd : 0<(k:ℝ)-N := by linarith
  have hloc (i : ZMod N) : 1/span c i k ≤ 1/(k:ℝ)+2*N/(k:ℝ)^2 := by
    apply (one_div_le_one_div_of_le hd (span_lower c k i)).trans
    have e : 1/((k:ℝ)-N)-1/(k:ℝ)=(N:ℝ)/(((k:ℝ)-N)*k) := by field_simp
    have hb : (N:ℝ)/(((k:ℝ)-N)*k) ≤ 2*N/(k:ℝ)^2 := by
      apply (div_le_div_iff₀ (mul_pos hd hK) (pow_pos hK 2)).mpr
      nlinarith only [mul_nonneg (mul_nonneg hN.le hK.le) (sub_nonneg.mpr hrr)]
    linarith only [e,hb]
  have sum := sum_le_sum (s:=(univ : Finset (ZMod N))) (fun i _ => hloc i)
  rw [Real.norm_eq_abs,abs_of_nonneg (Dnon c hkn)]
  simp only [D,deficit,shell,ip_one,sum_const,card_univ,ZMod.card,nsmul_eq_mul,div_eq_mul_inv] at sum ⊢
  linarith only [sum]

end CoulombChain.GlobalPairs
