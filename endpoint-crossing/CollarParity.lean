import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CoulombCollar

/-- Transfer across consecutive pairs of bonds, starting at the cut. -/
def pairedEnd (tail : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => tail
  | (a,b) :: rest => 1-a*(1-b*pairedEnd tail rest)

def pairedWeight : List (ℝ × ℝ) → ℝ
  | [] => 1
  | (a,b) :: rest => a*b*pairedWeight rest

theorem paired_difference (leg : List (ℝ × ℝ)) (x y : ℝ) :
    pairedEnd x leg - pairedEnd y leg = pairedWeight leg*(x-y) := by
  induction leg with
  | nil => simp [pairedEnd, pairedWeight]
  | cons head rest ih =>
    rcases head with ⟨a,b⟩
    simp only [pairedEnd, pairedWeight]
    calc
      _ = a*b*(pairedEnd x rest - pairedEnd y rest) := by ring
      _ = _ := by rw [ih]; ring

/-- Lengthening an odd-indexed bond decreases its exponential factor. -/
theorem odd_opening (leg : List (ℝ × ℝ)) (x y tail : ℝ)
    (hw : 0 ≤ pairedWeight leg) (hxy : y ≤ x) (ht : 0 ≤ tail) :
    pairedEnd (1-x*tail) leg ≤ pairedEnd (1-y*tail) leg := by
  have h := paired_difference leg (1-y*tail) (1-x*tail)
  have h1 := mul_nonneg (sub_nonneg.mpr hxy) ht
  have h2 : 0 ≤ (1-y*tail)-(1-x*tail) := by linarith
  have h3 := mul_nonneg hw h2
  linarith

/-- A one-sided error in either end factor suffices for the product estimate. -/
theorem product_loss (a b x y M e : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ham : a ≤ M) (hbm : b ≤ M) (he : 0 ≤ e)
    (lex : a-e ≤ x) (ley : b-e ≤ y) : a*b-x*y ≤ 2*M*e := by
  let u := min a x
  let v := min b y
  have hu : 0 ≤ u := le_min ha hx
  have hv : 0 ≤ v := le_min hb hy
  have hue : a-u ≤ e := by
    have : a-e ≤ u := le_min (by linarith) lex
    linarith
  have hve : b-v ≤ e := by
    have : b-e ≤ v := le_min (by linarith) ley
    linarith
  have h1 := mul_le_mul hve ham ha he
  have h2 := mul_le_mul hue (le_trans (min_le_left b y) hbm) hv he
  have hp : u*v ≤ x*y := mul_le_mul (min_le_right a x) (min_le_right b y) hv hx
  nlinarith

end CoulombCollar

#print axioms CoulombCollar.paired_difference
#print axioms CoulombCollar.odd_opening
#print axioms CoulombCollar.product_loss
