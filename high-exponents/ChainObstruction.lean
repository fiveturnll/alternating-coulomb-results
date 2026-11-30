import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ChainCertificate
open Real

/-- Half the sampled Fourier series, at theta=pi*v and T=log(2)/(4*zeta(4)).
The identification with the particle kernel is analytic, in Section 6. -/
noncomputable def quarticContactAtVoid (v : ℝ) : ℝ :=
  (45/2) * log 2 * (2/45-v^2/12+v^3/12-v^4/48) - log (2*cos (π*v/2))

theorem quartic_contact_witness : quarticContactAtVoid (1/30) < 0 := by
  have hsum : 0 < (3.1416:ℝ) + π := by linarith [pi_pos]
  have hp : π^2 < (3.1416:ℝ)^2 := by
    nlinarith [mul_pos (sub_pos.mpr pi_lt_d4) hsum]
  have hc : (99862:ℝ)/100000 ≤ cos (π/60) := by
    have h := one_sub_sq_div_two_le_cos (x := π/60)
    nlinarith
  have hlo : (0:ℝ) < 99862/100000 := by norm_num
  have hlog := (one_sub_inv_le_log_of_pos hlo).trans (log_le_log hlo hc)
  have hn : cos (π/60) ≠ 0 := ne_of_gt (lt_of_lt_of_le hlo hc)
  unfold quarticContactAtVoid
  rw [show π*(1/30)/2 = π/60 by ring, log_mul (by norm_num) hn]
  norm_num at hlog ⊢
  linarith [log_two_gt_d9]

theorem quartic_contact_not_nonnegative :
    ¬ ∀ v : ℝ, 0 < v → v < 1 → 0 ≤ quarticContactAtVoid v := by
  intro hall
  exact (not_le_of_gt quartic_contact_witness) (hall (1/30) (by norm_num) (by norm_num))

/-- On the principal frequency interval the Coulomb cost controls one
lattice mismatch. The binary triangle inequality supplies the other half. -/
theorem binary_coulomb_spectral_bound (x : ℝ) (hc : 0 < cos x) :
    (1 - cos (2*x))/4 ≤ -log (cos x) := by
  have h := log_le_sub_one_of_pos (sq_pos_of_pos hc)
  rw [log_pow] at h
  rw [cos_two_mul]
  norm_num at h
  linarith

#print axioms binary_coulomb_spectral_bound
#print axioms quartic_contact_witness
#print axioms quartic_contact_not_nonnegative
end ChainCertificate
