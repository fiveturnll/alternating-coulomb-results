import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Cubic
noncomputable section

/-- The n by n near pairs alone can outweigh the entire Coulomb force. -/
theorem force_upper_neg {p T g : ℝ} (hg : 0<g)
    (large : (3:ℝ)^(p+1)<p*T*g^(3-p)) :
    1/g^2-p*T*g^2/(3*g)^(p+1)<0 := by
  have h3 : 0<(3:ℝ)^(p+1) := Real.rpow_pos_of_pos (by norm_num) _
  have hp : 0<g^(p+1) := Real.rpow_pos_of_pos hg _
  have heq : g^(3-p)*g^(p+1)=g^4 := by
    rw [←Real.rpow_add hg,show (3-p)+(p+1)=(4:ℝ) by ring]
    norm_cast
  have h := mul_lt_mul_of_pos_right large hp
  rw [mul_assoc,heq] at h
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤3) hg.le]
  apply sub_neg.mpr
  apply (div_lt_div_iff₀ (sq_pos_of_pos hg) (mul_pos h3 hp)).mpr
  linarith only [h]

#print axioms force_upper_neg
end
end Cubic
