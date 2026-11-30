import CoulombChain.Density
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Identify the paired sum with the limit of actual spatial shell cutoffs. -/
noncomputable section
open Finset Real Filter
open scoped Topology
namespace CoulombChain
variable {N : ℕ} [NeZero N]

theorem shell_tends_to_zero (c : Cell N) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun n : ℕ => shell c q (n+1)) atTop (𝓝 0) := by
  have hnat : Tendsto (fun n : ℕ => invPow q (n+1:ℕ)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop hq).comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
  apply squeeze_zero (fun n => shell_nonneg c _ (Nat.succ_pos n)) (shell_upper_bound c hq.le)
  simpa only [zero_mul] using hnat.mul_const ((N:ℝ) + deficit c q 1)

/-- Ordered tail beginning at the second neighbour, with n successive shells. -/
def orderedRest (c : Cell N) (q : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, (-1:ℝ)^k * shell c q (k+2)

theorem orderedRest_even (c : Cell N) (q : ℝ) (m : ℕ) :
    orderedRest c q (2*m) = ∑ j ∈ range m, pairShell c q j := by
  induction m with
  | zero => simp [orderedRest]
  | succ m ih =>
    rw [show 2*(m+1) = (2*m+1)+1 by omega]
    simp only [orderedRest, sum_range_succ] at ih ⊢
    rw [ih]
    simp [pow_succ, pow_mul, pairShell, show 2*m+1+2 = 2*m+3 by omega]
    ring

theorem orderedRest_odd (c : Cell N) (q : ℝ) (m : ℕ) :
    orderedRest c q (2*m+1) = (∑ j ∈ range m, pairShell c q j) + shell c q (2*m+2) := by
  rw [← orderedRest_even]
  simp [orderedRest, sum_range_succ, pow_mul]

theorem orderedRest_limit (c : Cell N) {q : ℝ} (hq : 0 < q) :
    Tendsto (orderedRest c q) atTop (𝓝 (∑' m, pairShell c q m)) := by
  let P (m : ℕ) := ∑ j ∈ range m, pairShell c q j
  have hhalf : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (2*b)] with n hn
    omega
  have hlim : Tendsto (fun n : ℕ => P (n/2)) atTop (𝓝 (∑' m, pairShell c q m)) :=
    (pair_summable c hq.le).hasSum.tendsto_sum_nat.comp hhalf
  have bounds (n : ℕ) : P (n/2) ≤ orderedRest c q n ∧
      orderedRest c q n ≤ P (n/2) + shell c q (n+1) := by
    generalize hm : n/2 = m
    have hrep : n = 2*m ∨ n = 2*m+1 := by omega
    rcases hrep with he | ho
    · rw [he, orderedRest_even]
      exact ⟨le_rfl, le_add_of_nonneg_right (shell_nonneg c q (by omega))⟩
    · rw [ho, orderedRest_odd, show 2*m+1+1 = 2*m+2 by omega]
      exact ⟨le_add_of_nonneg_right (shell_nonneg c q (by omega)), le_rfl⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim (by
    simpa only [add_zero] using hlim.add (shell_tends_to_zero c hq)) (fun n => (bounds n).1)
    (fun n => (bounds n).2)

/-- Cut off after neighbours 1 through n, in their original order. -/
def energyCutoff (c : Cell N) (p q ρ : ℝ) (n : ℕ) : ℝ :=
  (2/(N:ℝ)) * (∑ j ∈ range n, (ρ^p * shell c p (j+1) +
    ρ^q * ((-1:ℝ)^(j+1) * shell c q (j+1))))

theorem energyCutoff_succ (c : Cell N) (p q ρ : ℝ) (n : ℕ) :
    energyCutoff c p q ρ (n+1) = (2/(N:ℝ)) *
      (ρ^p*(∑ j ∈ range (n+1), shell c p (j+1)) + ρ^q*(-shell c q 1 + orderedRest c q n)) := by
  simp only [energyCutoff, sum_add_distrib, ← mul_sum]
  congr 3
  rw [Finset.sum_range_succ']
  simp [orderedRest, pow_succ, show ∀ k : ℕ, k+1+1 = k+2 from fun _ => rfl]
  ring

theorem energyCutoff_limit (c : Cell N) {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (ρ : ℝ) :
    Tendsto (energyCutoff c p q ρ) atTop (𝓝 (energy c p q ρ)) := by
  have hcore := (core_summable c hp).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hionic := (orderedRest_limit c hq).const_add (-shell c q 1)
  have h := ((hcore.const_mul (ρ^p)).add (hionic.const_mul (ρ^q))).const_mul (2/(N:ℝ))
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [energyCutoff_succ, energy, core, ionic, Function.comp_apply] using h

/-- The negative-direction shell has the same cell sum as the positive-direction shell. -/
theorem backward_shell_eq (c : Cell N) (s : ℝ) (k : ℕ) :
    (∑ i, invPow s (span c (i-(k:ZMod N)) k)) = shell c s k := by
  simpa only [sub_eq_add_neg, shell] using
    (Equiv.sum_comp (Equiv.addRight (-(k:ZMod N))) (fun i => invPow s (span c i k)))

end CoulombChain
