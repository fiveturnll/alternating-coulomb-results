import CoulombChain.OddInterpolation

/-! Scalar estimates for the sharp all-period shell comparison. -/
noncomputable section
open Finset Real Filter
open scoped Topology
namespace CoulombChain.GlobalPairs
open Four (critical)

def w (k : ℝ) : ℝ := 1-3*critical/k
def cubic (m : ℕ) : ℝ := w (tail m)*(1/(tail m:ℝ)^3)
def quarticCost (m : ℕ) : ℝ := w (tail m)*(1/(tail m:ℝ)^2)
def loss : ℝ := (Real.pi^2/8-1)-3*critical*((7/8)*zetaThree-1)
def leftUse (m : ℕ) : ℝ := w (tail m)*leftW (tail m)
def rightUse (m : ℕ) : ℝ := w (tail m)*rightW (tail m)
def reserve (m : ℕ) : ℝ := 2*critical/(evenBefore m:ℝ)

private def oddI (n : ℕ) : ℝ := 1/(Four.oddK n)^2

private theorem odd_i_sum : HasSum oddI (Real.pi^2/8) := by
  rw [←oddConstant_one]
  apply (odd_weight_summable (q:=1) (by norm_num)).hasSum.congr_fun
  intro n
  simp [oddI,Four.oddK,weight,ip_one,pow_two,div_eq_mul_inv,mul_inv_rev]

private theorem drop_first {f : ℕ → ℝ} {v : ℝ} (h : HasSum f v) :
    HasSum (fun m => f (m+1)) (v-f 0) := by
  have ht := (summable_nat_add_iff (f:=f) 1).mpr h.summable
  rw [ht.hasSum_iff]
  have hh := h.summable.sum_add_tsum_nat_add 1
  rw [sum_range_one,h.tsum_eq] at hh
  linarith only [hh]

private theorem identity_L : 3*critical*(Real.pi^4/96)=(7/8)*zetaThree := by
  unfold Four.critical
  field_simp [Real.pi_ne_zero]
  ring

private theorem ktail (m : ℕ) : Four.oddK (m+1)=(tail m:ℝ) := by
  simp [Four.oddK,tail]
  ring

theorem cubic_sum : HasSum cubic (3*critical-1) := by
  have h := (drop_first Four.odd_a_sum).sub ((drop_first Four.odd_b_sum).mul_left (3*critical))
  have h₀ : Four.oddA 0=1 := by norm_num [Four.oddA,Four.oddK]
  have h₁ : Four.oddB 0=1 := by norm_num [Four.oddB,Four.oddK]
  rw [h₀,h₁,show (7/8:ℝ)*zetaThree-1-3*critical*(Real.pi^4/96-1)=3*critical-1 by linarith only [identity_L]] at h
  apply h.congr_fun
  intro m
  have hp : 0<(tail m:ℝ) := by exact_mod_cast tail_pos m
  simp only [cubic,w,Four.oddA,Four.oddB,ktail]
  field_simp
  ring

theorem loss_sum : HasSum quarticCost loss := by
  have h := (drop_first odd_i_sum).sub ((drop_first Four.odd_a_sum).mul_left (3*critical))
  have h₀ : oddI 0=1 := by norm_num [oddI,Four.oddK]
  have h₁ : Four.oddA 0=1 := by norm_num [Four.oddA,Four.oddK]
  rw [h₀,h₁] at h
  apply h.congr_fun
  intro m
  have hp : 0<(tail m:ℝ) := by exact_mod_cast tail_pos m
  simp only [quarticCost,w,oddI,Four.oddA,ktail]
  field_simp
  ring

/- Use only rational tail bounds for the numerical slack. -/
private theorem ztwo_bound : Real.pi^2/8 ≤ 1+1/9+1/25+1/12 := by
  have cmp (j : ℕ) : oddI (j+3) ≤ (1/4:ℝ)*(1/((j:ℝ)+3)-1/((j:ℝ)+3+1)) := by
    have hp : 0<(j:ℝ)+3 := by positivity
    have hq : 0<(j:ℝ)+3+1 := by positivity
    rw [show 1/((j:ℝ)+3)-1/((j:ℝ)+3+1)=1/(((j:ℝ)+3)*((j:ℝ)+3+1)) by field_simp]
    rw [show (1/4:ℝ)*(1/(((j:ℝ)+3)*((j:ℝ)+3+1)))=1/(4*(((j:ℝ)+3)*((j:ℝ)+3+1))) by rw [div_mul_div_comm,one_mul]]
    apply one_div_le_one_div_of_le (by positivity)
    unfold Four.oddK
    push_cast
    linarith only
  have aux (n : ℕ) : ∑ j ∈ range n, oddI (j+3) ≤ (1/4:ℝ)*(1/3-1/((n:ℝ)+3)) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ]
      push_cast
      rw [show (n:ℝ)+1+3=(n:ℝ)+3+1 by ring]
      linarith only [ih,cmp n]
  have ht := (summable_nat_add_iff (f:=oddI) 3).mpr odd_i_sum.summable
  have upper := le_of_tendsto' ht.hasSum.tendsto_sum_nat (fun n =>
    show ∑ j ∈ range n, oddI (j+3) ≤ (1/12:ℝ) by
      linarith only [aux n,show 0≤1/((n:ℝ)+3) by positivity])
  have total := odd_i_sum.summable.sum_add_tsum_nat_add 3
  rw [odd_i_sum.tsum_eq] at total
  have initial : ∑ j ∈ range 3, oddI j = (259/225:ℝ) := by norm_num [sum_range_succ,oddI,Four.oddK]
  rw [initial] at total
  linarith only [total,upper]

private theorem zthree_lower : 1+1/27+1/125+1/343 ≤ (7/8:ℝ)*zetaThree := by
  have h := Four.odd_a_sum.summable.sum_le_tsum (range 4) (fun n _ => show 0≤Four.oddA n by
    unfold Four.oddA Four.oddK; positivity)
  rw [Four.odd_a_sum.tsum_eq] at h
  norm_num [sum_range_succ,Four.oddA,Four.oddK] at h ⊢
  exact h

private theorem zthree_two : (7/8:ℝ)*zetaThree ≤ Real.pi^2/8 := by
  rw [←Four.odd_a_sum.tsum_eq,←odd_i_sum.tsum_eq]
  apply Four.odd_a_sum.summable.tsum_le_tsum _ odd_i_sum.summable
  intro m
  have h : 1≤Four.oddK m := by unfold Four.oddK; linarith only [Nat.cast_nonneg (α:=ℝ) m]
  have hp : 0<Four.oddK m := by linarith
  exact one_div_le_one_div_of_le (sq_pos_of_pos hp)
    (by nlinarith only [mul_nonneg (sq_nonneg (Four.oddK m)) (sub_nonneg.mpr h)] :
      (Four.oddK m)^2≤(Four.oddK m)^3)

theorem critical_pos : 0<critical := by linarith only [Four.critical_ge_third]

theorem critical_upper : critical≤5/12 := by
  have h₀ := Four.odd_b_sum.summable.sum_le_tsum (range 1) (fun n _ => show 0≤Four.oddB n by
    unfold Four.oddB; positivity)
  rw [Four.odd_b_sum.tsum_eq] at h₀
  norm_num [Four.oddB,Four.oddK] at h₀
  have hb := mul_le_mul_of_nonneg_left h₀ critical_pos.le
  linarith only [hb,identity_L,zthree_two,ztwo_bound]

theorem loss_lt : loss<3/16 := by
  have hb := mul_nonneg (show 0≤3*critical-1 by linarith only [Four.critical_ge_third])
    (show 0≤(7/8:ℝ)*zetaThree-1 by linarith only [zthree_lower])
  unfold loss
  linarith only [hb,ztwo_bound,zthree_lower]

theorem w_range {k : ℝ} (hk : 3≤k) : 0≤w k ∧ w k≤1 := by
  have hp : 0<k := by linarith
  constructor
  · exact sub_nonneg.mpr ((div_le_one hp).mpr (by linarith only [critical_upper,hk]))
  · unfold w
    linarith only [div_nonneg (show 0≤3*critical by linarith only [critical_pos]) hp.le]

private theorem w_mono {a b : ℝ} (ha : 0<a) (hab : a≤b) : w a≤w b := by
  have h := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le ha hab)
    (show 0≤3*critical by linarith only [critical_pos])
  simp only [w,div_eq_mul_inv] at h ⊢
  linarith only [h]

private theorem lr_range {k : ℝ} (hk : 3≤k) :
    (0≤leftW k ∧ leftW k≤1) ∧ (0≤rightW k ∧ rightW k≤1) := by
  have hp : 0<k := by linarith
  have h : 0≤k-1 := by linarith
  have hu : 0≤k^2*(k-1) := mul_nonneg (sq_nonneg _) h
  unfold leftW rightW
  refine ⟨⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩,
    ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩⟩ <;> nlinarith only [hu,h,sq_nonneg k]

theorem tail_three (m : ℕ) : (3:ℝ)≤tail m := by exact_mod_cast (by unfold tail; omega : 3≤tail m)
theorem allocation_range (m : ℕ) :
    (0≤leftUse m ∧ leftUse m≤1) ∧ (0≤rightUse m ∧ rightUse m≤1) := by
  have hw := w_range (tail_three m)
  have hh := lr_range (tail_three m)
  exact ⟨⟨mul_nonneg hw.1 hh.1.1,mul_le_one₀ hw.2 hh.1.1 hh.1.2⟩,
    ⟨mul_nonneg hw.1 hh.2.1,mul_le_one₀ hw.2 hh.2.1 hh.2.2⟩⟩

private theorem adjacent_coeff {e : ℝ} (he : 4≤e) : leftW (e+1)+rightW (e-1) ≤ 1 := by
  have ha : 0<e-1 := by linarith
  have hb : 0<e+1 := by linarith
  have id : 1-(leftW (e+1)+rightW (e-1)) = (5*e^2-1)/((e-1)^3*(e+1)^3) := by
    unfold leftW rightW
    field_simp
    ring
  have pos : 0≤5*e^2-1 := by nlinarith only [he,sq_nonneg (e-1)]
  linarith only [id,div_nonneg pos (mul_nonneg (pow_nonneg ha.le 3) (pow_nonneg hb.le 3))]

theorem first_budget : leftUse 0+reserve 0+2/5≤1 := by
  norm_num [leftUse,reserve,w,tail,evenBefore,leftW]
  linarith only [critical_upper]

theorem next_budget (m : ℕ) : leftUse (m+1)+rightUse m+reserve (m+1)≤1 := by
  let e : ℝ := evenBefore (m+1)
  have he : 4≤e := by dsimp [e,evenBefore]; push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) m]
  have h1 : (tail (m+1):ℝ)=e+1 := by simp [e,evenBefore,tail]; ring
  have h2 : (tail m:ℝ)=e-1 := by simp [e,evenBefore,tail]; ring
  have ha : 0<e-1 := by linarith
  have hb : 0<e+1 := by linarith
  have hp : 0<e := by linarith
  have hw := w_mono ha (show e-1≤e+1 by linarith)
  have hw' := (w_range (show 3≤e+1 by linarith)).1
  have hr := (lr_range (show 3≤e-1 by linarith)).2.1
  have hc := mul_le_mul_of_nonneg_right hw hr
  have hh := mul_le_mul_of_nonneg_left (adjacent_coeff he) hw'
  have hnum : 2*critical/e ≤ 3*critical/(e+1) := by
    apply (div_le_div_iff₀ hp hb).mpr
    nlinarith only [mul_nonneg critical_pos.le (show 0≤e-2 by linarith)]
  change w (tail (m+1))*leftW (tail (m+1))+w (tail m)*rightW (tail m)+2*critical/e≤1
  rw [h1,h2]
  have eq : w (e+1)+3*critical/(e+1) = 1 := by unfold w; ring
  linarith only [hc,hh,hnum,eq]

end CoulombChain.GlobalPairs
