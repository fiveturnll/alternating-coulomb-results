import ChainArithmetic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace ChainCertificate

def ev : List Int → ℝ → ℝ
  | [], _ => 0
  | a::p, x => (a : ℝ) + x * ev p x

private theorem ev_plus (p q : List Int) (x : ℝ) :
    ev (plus p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => simp [plus, ev]
  | cons a p ih =>
    cases q with
    | nil => simp [plus, ev]
    | cons b q => simp only [plus, ev, Int.cast_add, ih]; ring

private theorem ev_scale (a : Int) (p : List Int) (x : ℝ) :
    ev (scale a p) x = (a : ℝ) * ev p x := by
  induction p with
  | nil => simp [ev, scale]
  | cons b q ih => simp only [scale, ev, Int.cast_mul, ih]; ring

private theorem ev_linear (a b : Int) (p : List Int) (x : ℝ) :
    ev (linear a b p) x = ((a : ℝ) + (b : ℝ)*x) * ev p x := by
  simp only [linear, ev_plus, ev_scale, ev, Int.cast_zero, zero_add]; ring

private theorem transform_correct (l r d : Int) (x t : ℝ)
    (h : (l:ℝ)+(r:ℝ)*t = x*((d:ℝ)+(d:ℝ)*t)) (p : List Int) :
    ev (transform l r d p).1 t = ev p x * ev (transform l r d p).2 t := by
  induction p with
  | nil => simp [transform, ev]
  | cons a p ih =>
    simp only [transform, ev_plus, ev_linear, ev_scale, ev] at *
    rw [h, ih]; ring

private theorem denominator_pos (l r d : Int) (p : List Int) (t : ℝ)
    (h : 0 < (d:ℝ)+(d:ℝ)*t) : 0 < ev (transform l r d p).2 t := by
  induction p with
  | nil => simp [transform, ev]
  | cons a p ih =>
    simpa only [transform, ev_linear] using mul_pos h ih

private theorem all_nonneg (p : List Int) (t : ℝ) (ht : 0 ≤ t)
    (h : p.all (fun a => decide (0 < a)) = true) : 0 ≤ ev p t := by
  induction p with
  | nil => simp [ev]
  | cons a p ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have ha : (0 : ℝ) < a := by exact_mod_cast h.1
    exact add_nonneg ha.le (mul_nonneg ht (ih h.2))

private theorem ev_pos_of_coefficients (p : List Int) (t : ℝ) (ht : 0 ≤ t)
    (h : positiveCoefficients p = true) : 0 < ev p t := by
  cases p with
  | nil => simp [positiveCoefficients] at h
  | cons a p =>
    have h' : 0 < a ∧ p.all (fun b => decide (0 < b)) = true := by
      simpa [positiveCoefficients] using h
    have ha : (0 : ℝ) < a := by exact_mod_cast h'.1
    exact add_pos_of_pos_of_nonneg ha (mul_nonneg ht (all_nonneg p t ht h'.2))

private theorem interval_pos (p : List Int) (l r d : Int) (x : ℝ)
    (hd : 0 < (d:ℝ)) (hl : (l:ℝ) ≤ (d:ℝ)*x) (hr : (d:ℝ)*x < (r:ℝ))
    (hcheck : check p l r d = true) : 0 < ev p x := by
  let t := ((d:ℝ)*x-(l:ℝ))/((r:ℝ)-(d:ℝ)*x)
  have hn : 0 < (r:ℝ)-(d:ℝ)*x := sub_pos.mpr hr
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) hn.le
  have hd' : 0 < (d:ℝ)+(d:ℝ)*t := add_pos_of_pos_of_nonneg hd (mul_nonneg hd.le ht)
  have heq : (l:ℝ)+(r:ℝ)*t = x*((d:ℝ)+(d:ℝ)*t) := by
    dsimp [t]; field_simp [ne_of_gt hn]; ring
  have hu := ev_pos_of_coefficients _ t ht hcheck
  rw [transform_correct l r d x t heq p] at hu
  exact (mul_pos_iff_of_pos_right (denominator_pos l r d p t hd')).mp hu

private theorem ev_one (p : List Int) : ev p 1 = (sumInt p : ℝ) := by
  induction p with
  | nil => simp [sumInt, ev]
  | cons a p ih => simp [sumInt, ev, ih]

theorem quartic_positive_closed (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 < ev quartic x := by
  by_cases h1 : x < 1/2
  · apply interval_pos quartic 0 1 2 x (by norm_num) _ _ quarticFirst <;> norm_num at * <;> linarith
  by_cases h2 : x < 3/4
  · apply interval_pos quartic 2 3 4 x (by norm_num) _ _ quarticSecond <;> norm_num at * <;> linarith
  by_cases h3 : x < 1
  · apply interval_pos quartic 3 4 4 x (by norm_num) _ _ quarticThird <;> norm_num at * <;> linarith
  have h : x=1 := by linarith
  rw [h,ev_one]; exact_mod_cast quarticAtOne

theorem fractional_positive_closed (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 < ev fractional x := by
  by_cases h1 : x < 1/2
  · apply interval_pos fractional 0 1 2 x (by norm_num) _ _ fractionalFirst <;> norm_num at * <;> linarith
  by_cases h2 : x < 1
  · apply interval_pos fractional 1 2 2 x (by norm_num) _ _ fractionalSecond <;> norm_num at * <;> linarith
  have h : x=1 := by linarith
  rw [h,ev_one]; exact_mod_cast fractionalAtOne

#print axioms quartic_positive_closed
#print axioms fractional_positive_closed
end ChainCertificate
