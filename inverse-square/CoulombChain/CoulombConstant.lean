import CoulombChain.Series
import Mathlib.NumberTheory.ZetaValues

/-! The Coulomb constant as the odd part of Euler's real Basel sum. -/
noncomputable section
open Real
namespace CoulombChain

theorem oddConstant_one : oddConstant 1 = Real.pi^2/8 := by
  let f : ℕ → ℝ := fun n => (1:ℝ)/(n:ℝ)^2
  have ht : HasSum f (Real.pi^2/6) := hasSum_zeta_two
  have evenTerm (n : ℕ) : f (2*n) = (1/4:ℝ)*f n := by
    simp [f, mul_pow, div_eq_mul_inv, mul_inv_rev]
    ring
  have oddTerm (n : ℕ) : f (2*n+1) = weight 1 (2*n+1) := by
    simp [f, weight, invPow, Real.rpow_neg_one, pow_two, div_eq_mul_inv, mul_inv_rev]
  have he : HasSum (fun n : ℕ => f (2*n)) ((1/4:ℝ)*(Real.pi^2/6)) := by
    simpa only [evenTerm] using ht.mul_left (1/4:ℝ)
  have ho : HasSum (fun n : ℕ => f (2*n+1)) (oddConstant 1) := by
    simpa only [oddTerm, oddConstant] using (odd_weight_summable (q := 1) (by norm_num)).hasSum
  have h := (HasSum.even_add_odd he ho).unique ht
  linarith only [h]

end CoulombChain
