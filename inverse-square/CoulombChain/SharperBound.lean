import CoulombChain.Positions
import CoulombChain.CoulombConstant

/-! A stronger sufficient density in the case p = 2, q = 1.
Keep the positive core contribution at each odd shell and use weight
t/k, where t is the ratio of the odd sums with exponents two and three. -/
noncomputable section
open Finset Real Filter
open scoped Topology
namespace CoulombChain
variable {N : ℕ} [NeZero N]

private theorem inverse_one (x : ℝ) : invPow 1 x = x⁻¹ := Real.rpow_neg_one x

private theorem inverse_two {x : ℝ} (hx : 0 ≤ x) : invPow 2 x = (x⁻¹)^2 := by
  unfold invPow
  rw [Real.rpow_neg hx, Real.rpow_two]
  simp

private theorem shell_transfer (c : Cell N) {k : ℕ} (hk : 0 < k) :
    (2/(k:ℝ)) * deficit c 1 k ≤ deficit c 2 k := by
  have hR : (0:ℝ) < k := by exact_mod_cast hk
  have hscale : 2 * scaledDeficit c 1 k ≤ scaledDeficit c 2 k := by
    have hi (i : ZMod N) : 2 * invPow 1 (scaledSpan c i k) - 1 ≤
        invPow 2 (scaledSpan c i k) := by
      rw [inverse_one, inverse_two (scaledSpan_pos c i hk).le]
      nlinarith only [sq_nonneg ((scaledSpan c i k)⁻¹-1)]
    have hs := sum_le_sum (s := (univ : Finset (ZMod N))) (fun i _ => hi i)
    simp only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul, mul_one, scaledDeficit] at hs ⊢
    linarith only [hs]
  rw [deficit_eq_scaled c 1 hk, deficit_eq_scaled c 2 hk, inverse_one, inverse_two hR.le]
  have hh := mul_le_mul_of_nonneg_left hscale (sq_nonneg (k:ℝ)⁻¹)
  rw [div_eq_mul_inv]
  linarith only [hh]

private theorem cubic_weight (k : ℕ) (hk : 0 < k) :
    (1/(k:ℝ)) * weight 1 k = weight 2 k := by
  have h : (0:ℝ) < k := by exact_mod_cast hk
  simp only [weight, inverse_one, inverse_two h.le, div_eq_mul_inv, one_mul]
  ring

/-- The estimates for one paired even/odd shell, retaining part of the core. -/
private theorem shell_blend (c : Cell N) {n : ℕ} (hn : 0 < n) (t : ℝ)
    (ht : 0 < t) (htk : t ≤ (n+1:ℕ)) :
    -(weight 1 (n+1) * deficit c 1 1 - t * (weight 2 (n+1) * deficit c 1 1)) ≤
      deficit c 1 n - deficit c 1 (n+1) + (t/2)*deficit c 2 (n+1) := by
  let k := n+1
  have hk : 0 < k := Nat.succ_pos n
  let a : ℝ := t/(k:ℝ)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ 1-a := by
    dsimp [a]
    apply sub_nonneg.mpr
    exact (div_le_one (by positivity)).mpr htk
  have hadj := adjacent_shell_bound c (s := 1) (by norm_num) hn
  change deficit c 1 k ≤ deficit c 1 n + weight 1 k * deficit c 1 1 at hadj
  have h1 := mul_le_mul_of_nonneg_left hadj hb
  have h2 := mul_le_mul_of_nonneg_left (shell_transfer c hk) ht.le
  have h3 := mul_nonneg ha (deficit_nonneg c (s := 1) (by norm_num) hn)
  have hw := cubic_weight k hk
  have hwD := congrArg (fun z : ℝ => t * z * deficit c 1 1) hw
  change -(weight 1 k * deficit c 1 1 - t*(weight 2 k * deficit c 1 1)) ≤
    deficit c 1 n - deficit c 1 k + (t/2) * deficit c 2 k
  dsimp only [a] at h1 h3
  simp only [div_eq_mul_inv,one_mul] at h1 h2 h3 hwD
  linarith only [h1,h2,h3,hwD]

private def combined (c : Cell N) (t : ℝ) (m : ℕ) : ℝ :=
  pairShell c 1 m - pairShell (uniform N) 1 m +
    (t/2) * (shell c 2 (2*m+3) - shell (uniform N) 2 (2*m+3))

private theorem combined_bound (c : Cell N) {t : ℝ} (ht : 0 < t) (h3 : t ≤ 3) (m : ℕ) :
    -(weight 1 (2*m+3) * deficit c 1 1 - t*(weight 2 (2*m+3) * deficit c 1 1)) ≤
      combined c t m := by
  have h := shell_blend c (show 0 < 2*m+2 by omega) t ht (h3.trans (by exact_mod_cast (by omega : 3 ≤ 2*m+2+1)))
  rw [show 2*m+2+1 = 2*m+3 by omega] at h
  simp only [deficit] at h
  simp only [combined, pairShell, uniform_shell, deficit]
  linarith only [h]

private theorem combine_sums {d td tail pairs core first ionic : ℝ}
    (h1 : d-td ≤ tail*(1/2) + pairs) (h2 : tail+first ≤ core)
    (h3 : td*2 < first) (h4 : ionic = -d + pairs) :
    0 < ionic + core*(1/2) := by
  linarith

/-- The improved sufficient constant is attained at equality as well. -/
theorem stronger_energy (c : Cell N) {ρ : ℝ} (hρ : 0 < ρ)
    (hcrit : oddConstant 1 / (2*oddConstant 2) ≤ ρ) (hc : c ≠ uniform N) :
    energy (uniform N) 2 1 ρ < energy c 2 1 ρ := by
  let D := deficit c 1 1
  let P := core c 2 - core (uniform N) 2
  let Q := ionic c 1 - ionic (uniform N) 1
  let t := oddConstant 1 / oddConstant 2
  have hZ := oddConstant_pos (q := 2) (by norm_num)
  have ht : 0 < t := div_pos (oddConstant_pos zero_lt_one) hZ
  have hcone : 1 ≤ oddConstant 2 := by
    rw [← oddConstant_split (q := 2) (by norm_num)]
    apply le_add_of_nonneg_right
    exact tsum_nonneg (fun m => div_nonneg (invPow_pos _ (by positivity)).le (by positivity))
  have hone : oddConstant 1 ≤ 3 := by
    rw [oddConstant_one]
    nlinarith only [mul_nonneg (sub_nonneg.mpr Real.pi_le_four) (show 0 ≤ 4+Real.pi by positivity)]
  have h3 : t ≤ 3 := (div_le_iff₀ hZ).mpr (by linarith only [hone,hcone])
  have htv : t*oddConstant 2 = oddConstant 1 := div_mul_cancel₀ _ hZ.ne'
  let g := fun n : ℕ => shell c 2 (n+1) - shell (uniform N) 2 (n+1)
  have hg : Summable g := (core_summable c (by norm_num : (1:ℝ) < 2)).sub
    (core_summable (uniform N) (by norm_num : (1:ℝ) < 2))
  have hgn (n : ℕ) : 0 ≤ g n := by
    simpa only [g, uniform_shell, deficit] using
      deficit_nonneg c (s := 2) (by norm_num) (Nat.succ_pos n)
  have eodd : Function.Injective (fun m : ℕ => 2*m) := by
    intro n m h
    change 2*n = 2*m at h
    omega
  have hgo : Summable (fun m : ℕ => g (2*m)) := hg.comp_injective eodd
  have hsub := Summable.tsum_le_tsum_of_inj (fun m : ℕ => 2*m) eodd (fun n _ => hgn n)
    (fun m : ℕ => (le_refl (g (2*m)))) hgo hg
  have hPsum : (∑' n, g n) = P :=
    (core_summable c (by norm_num : (1:ℝ) < 2)).tsum_sub
      (core_summable (uniform N) (by norm_num : (1:ℝ) < 2))
  rw [hPsum] at hsub
  let po := fun m : ℕ => shell c 2 (2*m+3) - shell (uniform N) 2 (2*m+3)
  have hxn (m : ℕ) : g (2*(m+1)) = po m := by
    simp only [g,po,show 2*(m+1)+1 = 2*m+3 by omega]
  have hpo : Summable po := by
    simpa only [hxn] using (summable_nat_add_iff (f := fun m : ℕ => g (2*m)) 1).mpr hgo
  have hsplit := hgo.sum_add_tsum_nat_add 1
  simp only [sum_range_one, mul_zero, hxn] at hsplit
  have hfirst : g 0 = deficit c 2 1 := by simp only [g, zero_add, uniform_shell, deficit]
  rw [hfirst] at hsplit
  have htail (q : ℝ) (hq : 0 < q) : Summable (fun m : ℕ => weight q (2*m+3)) := by
    simpa only [show ∀ m : ℕ, 2*(m+1)+1 = 2*m+3 from fun m => by omega] using
      (summable_nat_add_iff (f := fun m : ℕ => weight q (2*m+1)) 1).mpr (odd_weight_summable hq)
  have hw1 := htail 1 zero_lt_one
  have hw2 := htail 2 (by norm_num)
  have hp1 := pair_summable c (by norm_num : (0:ℝ) ≤ 1)
  have hpU := pair_summable (uniform N) (by norm_num : (0:ℝ) ≤ 1)
  have hpair := hp1.sub hpU
  have hdiff := (hw1.mul_right D).sub ((hw2.mul_right D).mul_left t)
  have hall := hpair.add (hpo.mul_left (t/2))
  have hsum := (hdiff.neg).tsum_le_tsum (combined_bound c ht h3) hall
  change (∑' m, -(weight 1 (2*m+3)*D - t*(weight 2 (2*m+3)*D))) ≤
    ∑' m, (pairShell c 1 m-pairShell (uniform N) 1 m+(t/2)*po m) at hsum
  rw [tsum_neg,(hw1.mul_right D).tsum_sub ((hw2.mul_right D).mul_left t),
    (hw2.mul_right D).tsum_mul_left, hw1.tsum_mul_right,
    hw2.tsum_mul_right, hpair.tsum_add (hpo.mul_left (t/2)), hpo.tsum_mul_left,
    hp1.tsum_sub hpU] at hsum
  have hz1 := oddConstant_split (q := 1) (by norm_num)
  have hz2 := oddConstant_split (q := 2) (by norm_num)
  have hd1 := congrArg (fun x : ℝ => x*D) hz1
  have hd2 := congrArg (fun x : ℝ => t*x*D) hz2
  have hstrict : 2*D < deficit c 2 1 := by
    simpa only [div_one] using gap_tangent_strict c (p := 2) (q := 1)
      (by norm_num) (by norm_num) hc
  have hQD : Q = -(D) + ((∑' m, pairShell c 1 m)-(∑' m, pairShell (uniform N) 1 m)) := by
    simp only [Q,D,ionic,deficit,uniform_shell,Nat.cast_one,invPow_one,mul_one]
    ring
  have hodd := mul_le_mul_of_nonneg_left (hsplit.trans_le hsub) ht.le
  have hnearest := mul_lt_mul_of_pos_left hstrict ht
  have hid := congrArg (fun z : ℝ => z*D) htv
  ring_nf at hsum hodd hnearest hQD hd1 hd2 hid
  have hbal : (∑' m : ℕ, weight 1 (3+m*2))*D + D =
      D*t + D*t*(∑' m : ℕ, weight 2 (3+m*2)) := hd1.trans (hid.symm.trans hd2.symm)
  have hpairlow : D-D*t ≤ (t*(∑' i,po i))*(1/2) +
      ((∑' m, pairShell c 1 m)-(∑' m,pairShell (uniform N) 1 m)) := by
    have heq : D-D*t = -((∑' m : ℕ,weight 1 (3+m*2))*D) +
        D*t*(∑' m : ℕ,weight 2 (3+m*2)) := by linarith only [hbal]
    exact heq.trans_le hsum
  have hblend : 0 < Q+(t/2)*P := by
    have he : (t/2)*P = (t*P)*(1/2) := by ring
    rw [he]
    exact combine_sums hpairlow hodd hnearest hQD
  have hcoef : t/2 ≤ ρ := by
    convert hcrit using 1
    dsimp only [t]
    ring
  have hPpos := (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (deficit_nonneg c (s := 1) (by norm_num) (by decide : 0 < 1))).trans hstrict.le
  have hPtot : 0 ≤ P := hPpos.trans (core_gain c (by norm_num))
  have hct := mul_le_mul_of_nonneg_right hcoef hPtot
  have hqsign : Q + ρ*P > 0 := hblend.trans_le (add_le_add_left hct _)
  have hfinal := mul_pos hρ hqsign
  have hN : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  unfold energy
  apply mul_lt_mul_of_pos_left _ (div_pos (by norm_num) hN)
  simp only [Real.rpow_two,Real.rpow_one]
  dsimp only [P,Q] at hfinal
  linarith only [hfinal]

/-- The convergent series giving the real value of zeta at three. -/
def zetaThree : ℝ := ∑' n : ℕ, (1:ℝ)/(n:ℝ)^3

theorem oddConstant_two : oddConstant 2 = (7/8:ℝ)*zetaThree := by
  let f : ℕ → ℝ := fun n => (1:ℝ)/(n:ℝ)^3
  have ht : HasSum f zetaThree := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3)).hasSum
  have evenTerm (n : ℕ) : f (2*n) = (1/8:ℝ)*f n := by
    simp [f,mul_pow,div_eq_mul_inv,mul_inv_rev]
    ring
  have oddTerm (n : ℕ) : f (2*n+1) = weight 2 (2*n+1) := by
    rw [weight, inverse_two (by positivity)]
    change (1:ℝ)/(((2*n+1:ℕ):ℝ)^3) = (((2*n+1:ℕ):ℝ)⁻¹)^2 / ((2*n+1:ℕ):ℝ)
    simp only [div_eq_mul_inv, one_mul, ← inv_pow, ← mul_inv_rev]
    ring
  have he : HasSum (fun n : ℕ => f (2*n)) ((1/8:ℝ)*zetaThree) := by
    simpa only [evenTerm] using ht.mul_left (1/8:ℝ)
  have ho : HasSum (fun n : ℕ => f (2*n+1)) (oddConstant 2) := by
    simpa only [oddTerm,oddConstant] using (odd_weight_summable (q := 2) (by norm_num)).hasSum
  have h := (HasSum.even_add_odd he ho).unique ht
  linarith only [h]

/-- Fixed density, positive even period, ordered integer-indexed positions,
and a comparison of the limits of the spatially ordered physical energies. -/
theorem p2_coulomb_improved {ρ : ℝ} (X : Positions N ρ) (hρ : 0 < ρ)
    (hcrit : Real.pi^2/(14*zetaThree) ≤ ρ) :
    ∃ e u : ℝ, Tendsto (X.cutoff 2 1) atTop (𝓝 e) ∧
      Tendsto ((Positions.equidistant X.even_period hρ).cutoff 2 1) atTop (𝓝 u) ∧
      u ≤ e ∧ (e = u ↔ ∀ i : ℤ, X.x i = (i:ℝ)/ρ) := by
  have bound : oddConstant 1 / (2*oddConstant 2) ≤ ρ := by
    rw [oddConstant_one, oddConstant_two]
    convert hcrit using 1
    ring
  have h (c : Cell N) : energy (uniform N) 2 1 ρ ≤ energy c 2 1 ρ ∧
      (energy c 2 1 ρ = energy (uniform N) 2 1 ρ ↔ c = uniform N) := by
    by_cases hc : c = uniform N
    · simp [hc]
    · have hlt := stronger_energy c hρ bound hc
      exact ⟨hlt.le, ⟨fun he => (hlt.ne' he).elim, fun he => (hc he).elim⟩⟩
  exact ⟨_, _, X.cutoff_limit hρ (by norm_num) zero_lt_one, by
    simpa only [Positions.equidistant_cell] using
      (Positions.equidistant X.even_period hρ).cutoff_limit hρ (by norm_num : (1:ℝ)<2) zero_lt_one,
    (h _).1, (h _).2.trans (X.cell_uniform_iff hρ)⟩

end CoulombChain
