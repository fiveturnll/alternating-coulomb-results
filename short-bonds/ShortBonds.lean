import ShortData
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace ShortBonds

private def valid (row : Mark) : Bool :=
  let (i,j,l,h) := row
  let d : Nat := 1000
  let v := i+j
  let k : Nat := 10^14
  decide (l^20*i^77 ≤ k^20*d^77 ∧ h^20*v^77 ≤ k^20*d^77) &&
  decide (k*d^2*v^2*((v+d)^2+i^2) <
    k*d^2*i^2*(v+d)^2 + (l+h)*i^2*v^2*(v+d)^2)

private def checkPrefixes (n total : Nat) : List Nat → Bool
  | [] => decide (n = 420 ∧ 5403000000 < total)
  | r :: rest => decide ((n+1)*2570000 < total+r) && checkPrefixes (n+1) (total+r) rest

set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem shortNeighborChecks : marks.length = 10 ∧ marks.all valid = true := by decide

theorem bandPrimitive : checkPrefixes 0 0 rates = true := by decide

theorem roundTailCeilings :
    (256792/10^9 : ℚ) < 257/10^6 ∧
    (5228889/10^9 : ℚ) + 171922/10^9 < 5403/10^6 := by norm_num

theorem positiveWithinBand {v a b : ℝ} (hv : 0 < v) (hv' : v ≤ 1)
    (ha : 0 ≤ a) (hb : 0 < b) : 0 < (1-v)*a+v*b :=
  add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hv') ha) (mul_pos hv hb)

theorem lowerInversePower {x r : ℝ} (hx : 0 < x)
    (cert : r^20*x^77 ≤ 1) : r ≤ x^(-(77/20 : ℝ)) := by
  have hpow : (x^(-(77/20 : ℝ)))^20 = (x^77)⁻¹ := by
    rw [← Real.rpow_mul_natCast hx.le]
    norm_num [Real.rpow_neg hx.le]
    exact Real.rpow_natCast x 77
  have he : r^20 ≤ (x^(-(77/20 : ℝ)))^20 := by
    rw [hpow, inv_eq_one_div, le_div_iff₀ (pow_pos hx 77)]
    exact cert
  exact le_of_not_gt fun hh => (not_lt_of_ge he)
    (pow_lt_pow_left₀ hh (Real.rpow_nonneg hx.le _) (by norm_num))

theorem dimerKernel {u : ℝ} (hu : 0 < u) :
    1/u - 2/(u+1) + 1/(u+2) = 2/(u*(u+1)*(u+2)) := by
  have h1 : 0 < u+1 := by linarith
  have h2 : 0 < u+2 := by linarith
  field_simp [hu.ne',h1.ne',h2.ne']
  ring

#print axioms shortNeighborChecks
#print axioms bandPrimitive
#print axioms roundTailCeilings
#print axioms positiveWithinBand
#print axioms lowerInversePower
#print axioms dimerKernel
end ShortBonds
