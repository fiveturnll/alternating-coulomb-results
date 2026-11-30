import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Endpoint

def altEnd (tail : ℝ) : List ℝ → ℝ
  | [] => tail
  | a :: rest => 1 - a * altEnd tail rest

/-- Enclosing transfer weights and the terminal value for an alternating end. -/
def endBox (terminal : ℝ × ℝ) : List (ℝ × ℝ) → ℝ × ℝ
  | [] => terminal
  | r :: rest =>
    let h := endBox terminal rest
    (1 - r.2 * h.2, 1 - r.1 * h.1)

def fits (a : ℝ) (r : ℝ × ℝ) : Prop :=
  0 ≤ r.1 ∧ r.1 ≤ a ∧ a ≤ r.2 ∧ r.2 ≤ 1

theorem endBox_correct {gaps : List ℝ} {ranges : List (ℝ × ℝ)}
    (matchGaps : List.Forall₂ fits gaps ranges) {z : ℝ} {r : ℝ × ℝ}
    (tail : fits z r) : fits (altEnd z gaps) (endBox r ranges) := by
  induction matchGaps with
  | nil => exact tail
  | cons head _ ih =>
    rcases head with ⟨h0, h1, h2, h3⟩
    rcases ih with ⟨k0, k1, k2, k3⟩
    simp only [fits, altEnd, endBox]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have t := mul_le_mul h3 k3 (le_trans k0 (le_trans k1 k2)) (zero_le_one : (0:ℝ) ≤ 1)
      linarith
    · have t := mul_le_mul h2 k2 (le_trans k0 k1) (le_trans h0 (le_trans h1 h2))
      linarith
    · have t := mul_le_mul h1 k1 k0 (le_trans h0 h1)
      linarith
    · have t := mul_nonneg h0 k0
      linarith

/-- Removing an odd piece leaves two like-signed exterior ends. Their joint
    adverse interaction is maximized when both exterior factors are largest. -/
theorem odd_exterior_credit (x y g width left right : ℝ)
    (hx : x ≤ g) (hy : y ≤ g) (hg : g ≤ 1)
    (hw : 0 ≤ width) (hl : width ≤ left) (hr : width ≤ right) :
    x * left + y * right - x*y*width ≤
      g * left + g * right - g*g*width := by
  have h1 : y*width ≤ width := by
    simpa using mul_le_mul_of_nonneg_right (le_trans hy hg) hw
  have h2 : g*width ≤ width := by
    simpa using mul_le_mul_of_nonneg_right hg hw
  have up1 := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr (le_trans h1 hl))
  have up2 := mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr (le_trans h2 hr))
  nlinarith

end Endpoint

#print axioms Endpoint.endBox_correct
#print axioms Endpoint.odd_exterior_credit
