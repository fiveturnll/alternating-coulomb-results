import ForceData
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Kernel checks for the continuous force partition. Endpoints have denominator
65536, and the upper enclosures for negative powers have denominator 10^14. -/
namespace Subcubic
private def D : Nat := 65536
private def scale : Nat := 10^14

private def validRow (floor5 : Nat) (row : Row) : Bool :=
  let (a,b,x,y,z) := row
  let denom := b^2*(b+D)^2*(b+2*D)^2
  let numer := 2*D^4*(3*b^2+6*b*D+2*D^2)
  let upper (t r : Nat) := decide (scale^10*D^39 ≤ r^10*t^39)
  decide (0 < a ∧ a < b) && upper a x && upper (a+D) y && upper (a+2*D) z &&
    decide ((x+2*y+z+floor5*(scale/100000))*denom ≤ numer*scale)

private def covers (last lower floor5 : Nat) : List Row → Bool
  | [] => decide (lower = last)
  | r :: rs => decide (r.1 = lower) && validRow floor5 r && covers last r.2.1 floor5 rs

set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem forcePartition :
    covers (11*D/4) (5*D/2) 5 group0 = true ∧
    covers (3*D) (11*D/4) 75 group1 = true ∧
    covers (4*D) (3*D) 100 group2 = true ∧
    covers (5*D) (4*D) 58 group3 = true ∧
    covers (6*D) (5*D) 32 group4 = true ∧
    covers (32*D) (6*D) 0 group5 = true := by decide

theorem upperPower {x r : ℝ} (hx : 0 < x) (hr : 0 ≤ r)
    (cert : 1 ≤ r^10*x^39) : x^(-(39/10 : ℝ)) ≤ r := by
  have hpow : (x^(-(39/10 : ℝ)))^10 = (x^39)⁻¹ := by
    rw [← Real.rpow_mul_natCast hx.le]
    norm_num [Real.rpow_neg hx.le]
    exact Real.rpow_natCast x 39
  have he : (x^(-(39/10 : ℝ)))^10 ≤ r^10 := by
    rw [hpow, inv_eq_one_div, div_le_iff₀ (pow_pos hx 39)]
    exact cert
  exact le_of_not_gt fun hh => (not_lt_of_ge he) (pow_lt_pow_left₀ hh hr (by norm_num))

noncomputable def kernel (u : ℝ) := 1/u^2-2/(u+1)^2+1/(u+2)^2

theorem kernelForm {u : ℝ} (h : 0 < u) :
    kernel u = 4/(u^2*(u+2)^2)+2/(u*(u+1)^2*(u+2)) := by
  have h1 : 0 < u+1 := by linarith
  have h2 : 0 < u+2 := by linarith
  unfold kernel
  field_simp [h.ne',h1.ne',h2.ne']
  ring

theorem kernelAntitone {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) : kernel v ≤ kernel u := by
  have hv : 0 < v := hu.trans_le huv
  have h1 : u^2*(u+2)^2 ≤ v^2*(v+2)^2 := by gcongr
  have h2 : u*(u+1)^2*(u+2) ≤ v*(v+1)^2*(v+2) := by gcongr
  rw [kernelForm hu,kernelForm hv]
  exact add_le_add (div_le_div_of_nonneg_left (by norm_num) (by positivity) h1)
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) h2)

theorem momentMargins :
    (727593/42995907500 : ℚ) < 5/100000 ∧
    (351361/212617125 : ℚ) < 21/10000 := by norm_num

#print axioms forcePartition
#print axioms upperPower
#print axioms kernelAntitone
#print axioms momentMargins
end Subcubic
