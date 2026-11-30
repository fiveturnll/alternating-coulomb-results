import CoulombChain.GlobalGeometry
import CoulombChain.GlobalWeights

/-! The exact global crystallization density for all finite even periods, in
the original neighbor-cutoff order, including critical-density rigidity. -/
noncomputable section
open Finset Real Filter
open scoped Topology
namespace CoulombChain.GlobalPairs
open Four (critical)
variable {N : ℕ} [NeZero N]

private def evenD (c : Cell N) (m : ℕ) : ℝ := D c (evenBefore m)
private def held (c : Cell N) (m : ℕ) : ℝ := reserve m * evenD c m
private def avail (c : Cell N) (m : ℕ) : ℝ :=
  evenD c m-leftUse m*evenD c m-held c m
private def fromRight (c : Cell N) (m : ℕ) : ℝ := rightUse m*evenD c (m+1)

private theorem compare {f g : ℕ → ℝ} {a b : ℝ} (hf : HasSum f a) (hg : HasSum g b)
    (h : ∀ m,f m≤g m) : a≤b := by
  rw [←hf.tsum_eq,←hg.tsum_eq]
  exact hf.summable.tsum_le_tsum h hg.summable

private theorem bounded_weight {f t : ℕ → ℝ} (hf : Summable f) (hn : ∀ m,0≤f m)
    (hw : ∀ m,0≤t m ∧ t m≤1) : Summable (fun m => t m*f m) :=
  Summable.of_nonneg_of_le (fun m => mul_nonneg (hw m).1 (hn m))
    (fun m => mul_le_of_le_one_left (hn m) (hw m).2) hf

private theorem even_sum (c : Cell N) : Summable (evenD c) := by
  have inj : Function.Injective evenBefore := by intro a b h; unfold evenBefore at h; omega
  exact (Dsummable c).comp_injective inj

private theorem held_sum (c : Cell N) : Summable (held c) := by
  apply bounded_weight (even_sum c) (fun m => Dnon c (even_pos m))
  intro m
  have he : (2:ℝ)≤evenBefore m := by exact_mod_cast (by unfold evenBefore; omega : 2≤evenBefore m)
  have hp : (0:ℝ)<evenBefore m := by linarith
  exact ⟨div_nonneg (by linarith only [critical_pos]) hp.le,
    (div_le_one hp).mpr (by linarith only [he,critical_upper])⟩

private theorem avail_sum (c : Cell N) : Summable (avail c) :=
  ((even_sum c).sub (bounded_weight (even_sum c) (fun m => Dnon c (even_pos m))
    (fun m => (allocation_range m).1))).sub (held_sum c)

private theorem from_right_sum (c : Cell N) : Summable (fromRight c) :=
  bounded_weight ((summable_nat_add_iff 1).mpr (even_sum c)) (fun m => Dnon c (even_pos (m+1)))
    (fun m => (allocation_range m).2)

private theorem even_budget (c : Cell N) :
    (2/5)*D c 2 ≤ (∑' m,avail c m)-(∑' m,fromRight c m) := by
  have hu := avail_sum c
  have hs := hu.sum_add_tsum_nat_add 1
  rw [sum_range_one] at hs
  have h₀ := mul_le_mul_of_nonneg_right first_budget (Dnon c (show 0<2 by decide))
  have h0 : (2/5)*D c 2≤avail c 0 := by
    change _ ≤ D c 2-leftUse 0*D c 2-reserve 0*D c 2
    linarith only [h₀]
  have hnext (m : ℕ) : fromRight c m≤avail c (m+1) := by
    have h := mul_le_mul_of_nonneg_right (next_budget m) (Dnon c (even_pos (m+1)))
    change _ ≤ evenD c (m+1)-leftUse (m+1)*evenD c (m+1)-reserve (m+1)*evenD c (m+1)
    change (leftUse (m+1)+rightUse m+reserve (m+1))*evenD c (m+1)≤1*evenD c (m+1) at h
    unfold fromRight
    linarith only [h]
  have ht := (from_right_sum c).tsum_le_tsum hnext ((summable_nat_add_iff 1).mpr hu)
  linarith only [hs,h0,ht]

private theorem doubled_budget (c : Cell N) :
    critical*(∑' m,H c (odd m)) ≤ ∑' m,held c m := by
  have hs := (hsubsum c).mul_left critical
  rw [←(hsubsum c).tsum_mul_left]
  apply Summable.tsum_le_tsum_of_inj (fun m : ℕ => 2*m) tw_inj _ _ hs (held_sum c)
  · intro m _
    have e : (0:ℝ)<evenBefore m := by exact_mod_cast even_pos m
    exact mul_nonneg (div_nonneg (by linarith only [critical_pos]) e.le) (Dnon c (even_pos m))
  · intro m
    have he : evenBefore (2*m)=2*odd m := by unfold evenBefore odd; omega
    have ho : (0:ℝ)<odd m := by exact_mod_cast odd_pos m
    simp only [held,reserve,evenD,H,he,Nat.cast_mul,Nat.cast_ofNat]
    apply le_of_eq
    field_simp
    ring

private theorem sharp_charge (c : Cell N) :
    (2/5)*D c 2-loss*penalty c ≤ ionic c 1-ionic (uniform N) 1+
      critical*(3*(∑' m,B c (odd m))-(∑' m,H c (odd m))) := by
  let Q := fun m => pairShell c 1 m-pairShell (uniform N) 1 m
  have hp := pair_summable c (by norm_num : (0:ℝ)≤1)
  have hu := pair_summable (uniform N) (by norm_num : (0:ℝ)≤1)
  have hq : Summable Q := hp.sub hu
  have hb : Summable (fun m => B c (tail m)) := (Bsum c).comp_injective tail_inj
  have hpair (m : ℕ) : held c m+avail c m-fromRight c m-cubic m*D c 1-quarticCost m*penalty c ≤
      Q m+3*critical*B c (tail m) := by
    have h := mul_le_mul_of_nonneg_left (shell_interpolation c m) (w_range (tail_three m)).1
    have hi : Q m=evenD c m-D c (tail m) := by
      simp only [Q,pairShell,uniform_shell,D,deficit,evenD,evenBefore,tail]
      ring
    have eq : w (tail m)*D c (tail m)=D c (tail m)-3*critical*B c (tail m) := by
      unfold w B; ring
    rw [eq] at h
    rw [hi]
    simp only [avail,fromRight,leftUse,rightUse,quarticCost,cubic,evenD] at h ⊢
    linarith only [h]
  have hl := (((((held_sum c).hasSum.add (avail_sum c).hasSum).sub (from_right_sum c).hasSum).sub
    (cubic_sum.mul_right (D c 1))).sub (loss_sum.mul_right (penalty c)))
  have hr := hq.hasSum.add (hb.hasSum.mul_left (3*critical))
  have result := compare hl hr hpair
  have hbo : Summable (fun m => B c (odd m)) := (Bsum c).comp_injective Os_inj
  have first : D c 1+(∑' m,B c (tail m))=∑' m,B c (odd m) := by
    have hh (m : ℕ) : odd (m+1)=tail m := by unfold odd tail; omega
    simpa only [sum_range_one,hh,show odd 0=1 by rfl,B,Nat.cast_one,div_one,one_mul] using hbo.sum_add_tsum_nat_add 1
  have charge : ionic c 1-ionic (uniform N) 1= -D c 1+∑' m,Q m := by
    dsimp only [Q]
    rw [hp.tsum_sub hu]
    simp only [ionic,D,deficit,uniform_shell,Nat.cast_one,invPow_one,mul_one]
    ring
  rw [charge,←first]
  linarith only [result,even_budget c,doubled_budget c]

/-- Quantitative energy-gap estimate at the critical density, using the
unnormalized sum of the quartic one-gap penalties over the whole cell. -/
theorem coercivity (c : Cell N) :
    (3/16-loss)*penalty c ≤ ionic c 1-ionic (uniform N) 1+
      critical*(core c 2-core (uniform N) 2) := by
  have H := mul_le_mul_of_nonneg_left (core_with_residual c) critical_pos.le
  have h := mul_le_mul_of_nonneg_right Four.critical_ge_third (local_squares_nonneg c)
  linarith only [H,h,local_square_budget c,sharp_charge c]

theorem unique_cell (c : Cell N) {ρ : ℝ} (hρ : 0<ρ) (h : critical≤ρ) :
    energy (uniform N) 2 1 ρ≤energy c 2 1 ρ ∧
    (energy c 2 1 ρ=energy (uniform N) 2 1 ρ ↔ c=uniform N) := by
  by_cases hc : c=uniform N
  · simp [hc]
  · have pos := mul_pos (sub_pos.mpr loss_lt) (penalty_pos c hc)
    have hh := final_energy c hρ h (pos.trans_le (coercivity c))
    exact ⟨hh.le,⟨fun e => (hh.ne' e).elim,fun e => (hc e).elim⟩⟩

/-- Convergence, sharp global optimality, and rigidity in the original coordinates. -/
theorem positions_global {ρ : ℝ} (hρ : 0<ρ) (h : 28*zetaThree/Real.pi^4≤ρ) (X : Positions N ρ) :
    ∃ e u : ℝ, Tendsto (X.cutoff 2 1) atTop (𝓝 e) ∧
      Tendsto ((Positions.equidistant X.even_period hρ).cutoff 2 1) atTop (𝓝 u) ∧
      u≤e ∧ (e=u ↔ ∀ i : ℤ, X.x i=(i:ℝ)/ρ) := by
  have hh := unique_cell (X.toCell hρ) hρ h
  exact ⟨_,_,X.cutoff_limit hρ (by norm_num) zero_lt_one,by
    simpa only [Positions.equidistant_cell] using
      (Positions.equidistant X.even_period hρ).cutoff_limit hρ (by norm_num : (1:ℝ)<2) zero_lt_one,
    hh.1,hh.2.trans (X.cell_uniform_iff hρ)⟩

/-- A universal quantifier over positive periods, with parity built into Positions.
Below the threshold the alternating two-gap witness can be represented in a four-site cell. -/
theorem all_periods_exact_threshold {ρ : ℝ} (hρ : 0<ρ) :
    (∀ (n : ℕ) [NeZero n] (X : Positions n ρ),
      energy (uniform n) 2 1 ρ≤energy (X.toCell hρ) 2 1 ρ) ↔
    28*zetaThree/Real.pi^4≤ρ := by
  constructor
  · intro h
    apply (Four.exact_threshold hρ).mp
    exact h 4
  · intro h n _ X
    exact (unique_cell (X.toCell hρ) hρ h).1

end CoulombChain.GlobalPairs
