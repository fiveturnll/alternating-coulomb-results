import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace TripleDebit

noncomputable def debit (z x y : ℝ) : ℝ :=
  1/z - 1/(z+x) - 1/(z+y) + 1/(z+x+y)

theorem debit_identity (z x y : ℝ)
    (hz : z ≠ 0) (hzx : z+x ≠ 0) (hzy : z+y ≠ 0)
    (hzxy : z+x+y ≠ 0) :
    debit z x y = x*y*(2*z+x+y)/(z*(z+x)*(z+y)*(z+x+y)) := by
  simp only [debit]
  field_simp
  ring

theorem debit_nonneg (z x y : ℝ) (hz : 0 < z) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ debit z x y := by
  rw [debit_identity z x y (ne_of_gt hz)
      (ne_of_gt (by linarith)) (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]
  positivity

/-- The adverse same-parity debit grows when the partner opening grows. -/
theorem debit_mono_right (z x y Y : ℝ)
    (hz : 0 < z) (hx : 0 ≤ x) (hy : 0 ≤ y) (hY : y ≤ Y) :
    debit z x y ≤ debit z x Y := by
  have hbase : 0 < z+y := by linarith
  have hwidth : 0 ≤ Y-y := by linarith
  have h := debit_nonneg (z+y) x (Y-y) hbase hx hwidth
  have hzy : z+y ≠ 0 := ne_of_gt hbase
  have hzxy : z+y+x ≠ 0 := ne_of_gt (by linarith)
  have hzY : z+Y ≠ 0 := ne_of_gt (by linarith)
  have hzxY : z+x+Y ≠ 0 := ne_of_gt (by linarith)
  have additivity : debit z x Y - debit z x y = debit (z+y) x (Y-y) := by
    simp only [debit]
    field_simp
    ring
  linarith

end TripleDebit

#print axioms TripleDebit.debit_identity
#print axioms TripleDebit.debit_nonneg
#print axioms TripleDebit.debit_mono_right
