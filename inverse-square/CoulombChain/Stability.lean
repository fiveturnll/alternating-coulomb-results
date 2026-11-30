import CoulombChain.ExactGlobal

/-! A period-independent estimate in mean absolute gap deviation. -/
noncomputable section
open Finset Real Filter
namespace CoulombChain.GlobalPairs
open Four (critical)
variable {N : ℕ} [NeZero N]

def meanGapDeviation (c : Cell N) : ℝ := (∑ i, |c.gap i-1|)/(N:ℝ)

/-- Two weighted Cauchy-Schwarz estimates turn the local quartic penalty
into an observable depending only on the mean absolute gap deviation. -/
theorem penalty_controls_mean (c : Cell N) : (meanGapDeviation c)^4≤4*penalty c/N := by
  let M := ∑ i, |c.gap i-1|
  let T := ∑ i, (c.gap i-1)^2/(1+c.gap i)
  have hn : (0:ℝ)<N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have a := sq_sum_div_le_sum_sq_div univ (fun i : ZMod N => |c.gap i-1|)
    (g:=fun i => 1+c.gap i) (fun i _ => add_pos zero_lt_one (c.gap_pos i))
  have S : (∑ i : ZMod N, (1+c.gap i)) = 2*(N:ℝ) := by
    simp [sum_add_distrib,c.sum_gap,two_mul]
  rw [S] at a
  simp only [sq_abs] at a
  have a1 : M^2≤T*(2*N) := (div_le_iff₀ (by positivity)).mp a
  have b := sq_sum_div_le_sum_sq_div univ (fun i : ZMod N => (c.gap i-1)^2/(1+c.gap i))
    (g:=c.gap) (fun i _ => c.gap_pos i)
  rw [c.sum_gap] at b
  have be (i : ZMod N) : ((c.gap i-1)^2/(1+c.gap i))^2/c.gap i=phi (c.gap i) := by
    unfold phi
    have ha := c.gap_pos i
    have hb : 0<1+c.gap i := by linarith only [ha]
    field_simp
    ring
  simp only [be] at b
  have b1 : T^2≤penalty c*N := (div_le_iff₀ hn).mp b
  have a2 := pow_le_pow_left₀ (sq_nonneg M) a1 2
  have b2 := mul_le_mul_of_nonneg_right b1 (sq_nonneg (2*(N:ℝ)))
  change (M/(N:ℝ))^4≤4*penalty c/N
  rw [div_pow]
  apply (div_le_div_iff₀ (pow_pos hn 4) hn).mpr
  have u : M^4≤4*penalty c*(N:ℝ)^3 := by linarith only [a2,b2]
  nlinarith only [mul_le_mul_of_nonneg_right u hn.le]

/-- A physical energy gap that is uniform in the chosen period. -/
theorem quantitative_energy (c : Cell N) {ρ : ℝ} (hρ : 0<ρ) (h : critical≤ρ) :
    ρ/2*(3/16-loss)*(meanGapDeviation c)^4 ≤
      energy c 2 1 ρ-energy (uniform N) 2 1 ρ := by
  have hn : (0:ℝ)<N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have pc := (Psum c).nonneg (fun n => Pnon c (Nat.succ_pos n))
  have t := mul_le_mul_of_nonneg_right h pc
  have eq := coercivity c
  have h1 : (3/16-loss)*penalty c ≤ ionic c 1-ionic (uniform N) 1+
      ρ*(core c 2-core (uniform N) 2) := by linarith only [t,eq]
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0≤2/(N:ℝ)*ρ by positivity)
  have h3 := mul_le_mul_of_nonneg_left (penalty_controls_mean c)
    (show 0≤ρ/2*(3/16-loss) by exact mul_nonneg (by positivity) (sub_nonneg.mpr loss_lt.le))
  unfold energy
  simp only [Real.rpow_one,Real.rpow_two,div_eq_mul_inv] at h2 h3 ⊢
  linarith only [h2,h3]

end CoulombChain.GlobalPairs
