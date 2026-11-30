import QuarticData
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace QuarticRefinement



-- Lists store coefficients from the constant term upwards.
def plus : List Int → List Int → List Int
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a+b) :: plus p q

def scale (a : Int) : List Int → List Int
  | [] => []
  | b :: q => (a*b) :: scale a q

def linear (a b : Int) (q : List Int) : List Int :=
  plus (scale a q) (0 :: scale b q)

-- U/V represents P((l+r*t)/(d+d*t)); V=(d+d*t)^(length P).
def transform (l r d : Int) : List Int → List Int × List Int
  | [] => ([0], [1])
  | a :: p =>
    let z := transform l r d p
    let v := linear d d z.2
    (plus (linear l r z.1) (scale a v), v)

def positiveCoefficients (p : List Int) : Bool :=
  !p.isEmpty && p.all (fun a => decide (0 < a))

def check (p : List Int) (l r d : Int) : Bool :=
  positiveCoefficients (transform l r d p).1

def sumInt : List Int → Int
  | [] => 0
  | a :: p => a + sumInt p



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


inductive Cover where
  | leaf : Cover
  | split : Cover → Cover → Cover

def certified (p : List Int) : Cover → Int → Int → Int → Bool
  | .leaf, l, r, d => check p l r d
  | .split left right, l, r, d =>
    certified p left (2*l) (l+r) (2*d) && certified p right (l+r) (2*r) (2*d)

private theorem certified_sound (p : List Int) (tree : Cover) (l r d : Int) (x : ℝ)
    (hd : 0 < (d:ℝ)) (hl : (l:ℝ) ≤ (d:ℝ)*x) (hr : (d:ℝ)*x < (r:ℝ))
    (hc : certified p tree l r d = true) : 0 < ev p x := by
  induction tree generalizing l r d with
  | leaf => exact interval_pos p l r d x hd hl hr hc
  | split left right ihL ihR =>
    simp only [certified, Bool.and_eq_true] at hc
    by_cases h : 2*((d:ℝ)*x) < (l:ℝ) + (r:ℝ)
    · apply ihL (2*l) (l+r) (2*d) _ _ _ hc.1 <;> push_cast <;> linarith
    · apply ihR (l+r) (2*r) (2*d) _ _ _ hc.2 <;> push_cast <;> linarith

private theorem unit_pos (p : List Int) (tree : Cover)
    (hc : certified p tree 0 1 1 = true) (hOne : 0 < sumInt p)
    (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) : 0 < ev p x := by
  by_cases h : x < 1
  · exact certified_sound p tree 0 1 1 x (by norm_num) (by simpa) (by simpa) hc
  · have hEq : x = 1 := by linarith
    rw [hEq,ev_one]
    exact_mod_cast hOne

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

theorem density_positive (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 < ev density x :=
  unit_pos density (.split .leaf (.split .leaf (.split .leaf .leaf))) (by decide) (by decide) x h0 h1
#print axioms density_positive

theorem charge_positive (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 < ev charge x :=
  unit_pos charge .leaf (by decide) (by decide) x h0 h1
#print axioms charge_positive

theorem quarticEvenSmall_positive (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 < ev quarticEvenSmall x :=
  unit_pos quarticEvenSmall (.split .leaf .leaf) (by decide) (by decide) x h0 h1
#print axioms quarticEvenSmall_positive

theorem quarticOddSmall_positive (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 < ev quarticOddSmall x :=
  unit_pos quarticOddSmall (.split (.split (.split .leaf .leaf) .leaf) .leaf) (by decide) (by decide) x h0 h1
#print axioms quarticOddSmall_positive

theorem quarticEvenTailSign_positive (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 < ev quarticEvenTailSign x :=
  unit_pos quarticEvenTailSign .leaf (by decide) (by decide) x h0 h1
#print axioms quarticEvenTailSign_positive

theorem quarticOddTailSign_positive (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 < ev quarticOddTailSign x :=
  unit_pos quarticOddTailSign .leaf (by decide) (by decide) x h0 h1
#print axioms quarticOddTailSign_positive

theorem quarticEvenTailSquare_positive (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 < ev quarticEvenTailSquare x :=
  unit_pos quarticEvenTailSquare .leaf (by decide) (by decide) x h0 h1
#print axioms quarticEvenTailSquare_positive

theorem quarticOddTailSquare_positive (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 < ev quarticOddTailSquare x :=
  unit_pos quarticOddTailSquare .leaf (by decide) (by decide) x h0 h1
#print axioms quarticOddTailSquare_positive

theorem fractionalDensity_positive (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 < ev fractionalDensity x :=
  unit_pos fractionalDensity .leaf (by decide) (by decide) x h0 h1
#print axioms fractionalDensity_positive

theorem fractionalEvenSmall_positive (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 < ev fractionalEvenSmall x :=
  unit_pos fractionalEvenSmall .leaf (by decide) (by decide) x h0 h1
#print axioms fractionalEvenSmall_positive

theorem fractionalOddSmall_positive (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 < ev fractionalOddSmall x :=
  unit_pos fractionalOddSmall (.split .leaf .leaf) (by decide) (by decide) x h0 h1
#print axioms fractionalOddSmall_positive

theorem fractionalEvenTailSign_positive (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 < ev fractionalEvenTailSign x :=
  unit_pos fractionalEvenTailSign .leaf (by decide) (by decide) x h0 h1
#print axioms fractionalEvenTailSign_positive

theorem fractionalOddTailSign_positive (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 < ev fractionalOddTailSign x :=
  unit_pos fractionalOddTailSign .leaf (by decide) (by decide) x h0 h1
#print axioms fractionalOddTailSign_positive

theorem fractionalEvenTailSquare_positive (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 < ev fractionalEvenTailSquare x :=
  unit_pos fractionalEvenTailSquare .leaf (by decide) (by decide) x h0 h1
#print axioms fractionalEvenTailSquare_positive

theorem fractionalOddTailSquare_positive (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 < ev fractionalOddTailSquare x :=
  unit_pos fractionalOddTailSquare .leaf (by decide) (by decide) x h0 h1
#print axioms fractionalOddTailSquare_positive

end QuarticRefinement
