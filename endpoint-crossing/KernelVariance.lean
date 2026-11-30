import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace Endpoint

variable {I : Type*} [Fintype I]

/-- Variance of row weights for a symmetric kernel whose weighted row sums are one. -/
theorem weighted_kernel_variance (M : I → I → ℝ) (w : I → ℝ)
    (hs : ∀ i j, M i j = M j i) (hw : ∀ i, 0 < w i)
    (hrow : ∀ i, ∑ j, M i j * w j = 1) :
    (∑ i, ∑ j, M i j * (w i - w j)^2 / (w i * w j)) =
      2 * ((∑ i, 1 / w i) - ∑ i, ∑ j, M i j) := by
  have normalized : (∑ i, ∑ j, M i j * w j / w i) = ∑ i, 1 / w i := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [div_eq_mul_inv, ← Finset.sum_mul, hrow]
  have swapped : (∑ i, ∑ j, M i j * w i / w j) = ∑ i, 1 / w i := by
    rw [Finset.sum_comm]
    conv_lhs => enter [2, j, 2, i]; rw [hs i j]
    exact normalized
  have pairwise (i j : I) :
      M i j * (w i - w j)^2 / (w i * w j) =
        M i j * w i / w j + M i j * w j / w i - 2 * M i j := by
    field_simp [ne_of_gt (hw i), ne_of_gt (hw j)]
    ring
  simp_rw [pairwise, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  rw [normalized, swapped]
  ring

theorem weighted_kernel_bound (M : I → I → ℝ) (w : I → ℝ)
    (hs : ∀ i j, M i j = M j i) (hw : ∀ i, 0 < w i)
    (hm : ∀ i j, 0 ≤ M i j) (hrow : ∀ i, ∑ j, M i j * w j = 1) :
    (∑ i, ∑ j, M i j) ≤ ∑ i, 1 / w i := by
  have h : 0 ≤ (∑ i, ∑ j, M i j * (w i - w j)^2 / (w i * w j)) := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact div_nonneg (mul_nonneg (hm i j) (sq_nonneg _))
      (mul_nonneg (le_of_lt (hw i)) (le_of_lt (hw j)))
  rw [weighted_kernel_variance M w hs hw hrow] at h
  linarith

/-- Ordered disjoint exterior intervals. -/
def separatedFrom (bound : ℝ) : List (ℝ × ℝ) → Prop
  | [] => True
  | (u, v) :: tail => bound ≤ u ∧ u ≤ v ∧ separatedFrom v tail

def exteriorDrop (F : ℝ → ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 0
  | (u, v) :: tail => F u - F v + exteriorDrop F tail

/-- A half-line charge bound valid for any finite number of disjoint dimers. -/
theorem exterior_drop_le (F : ℝ → ℝ)
    (hpos : ∀ x, 0 < x → 0 ≤ F x)
    (hmono : ∀ x y, 0 < x → x ≤ y → F y ≤ F x)
    (bound : ℝ) (hb : 0 < bound) (rows : List (ℝ × ℝ))
    (hr : separatedFrom bound rows) : exteriorDrop F rows ≤ F bound := by
  induction rows generalizing bound with
  | nil => exact hpos bound hb
  | cons item rows ih =>
    obtain ⟨u, v⟩ := item
    obtain ⟨hbu, huv, ht⟩ := hr
    have hi := ih v (lt_of_lt_of_le hb (le_trans hbu huv)) ht
    have hu := hmono bound u hb hbu
    change F u - F v + exteriorDrop F rows ≤ F bound
    linarith

end Endpoint

#print axioms Endpoint.weighted_kernel_variance
#print axioms Endpoint.weighted_kernel_bound
#print axioms Endpoint.exterior_drop_le
