import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
namespace Cubic
noncomputable section

/-- Mixed difference of the Coulomb force across two disjoint intervals. -/
def chargeBlock (s l r : ℝ) : ℝ :=
  1/s^2-1/(s+l)^2-1/(s+r)^2+1/(s+l+r)^2

def coreBlock (s l r : ℝ) : ℝ :=
  1/s^4+1/(s+l)^4+1/(s+r)^4+1/(s+l+r)^4

theorem chargeBlock_nonneg {s l r : ℝ} (hs : 0<s) (hl : 0≤l) (hr : 0≤r) :
    0≤chargeBlock s l r := by
  have h1 : 0<s+l := by positivity
  have h2 : 0<s+r := by positivity
  have h3 : 0<s+l+r := by positivity
  let p := l^3*r+2*l^3*s+2*l^2*r^2+8*l^2*r*s+8*l^2*s^2+
    l*r^3+8*l*r^2*s+18*l*r*s^2+12*l*s^3+2*r^3*s+8*r^2*s^2+12*r*s^3+6*s^4
  have eq : chargeBlock s l r=l*r*p/(s^2*(s+l)^2*(s+r)^2*(s+l+r)^2) := by
    unfold chargeBlock p; field_simp [hs.ne', h1.ne', h2.ne', h3.ne']; ring
  rw [eq]
  dsimp [p]
  positivity

theorem chargeBlock_add (s l u r : ℝ) :
    chargeBlock s (l+u) r=chargeBlock s l r+chargeBlock (s+l) u r := by
  simp only [chargeBlock,add_assoc]
  ring

private theorem block_comm (s l r : ℝ) : chargeBlock s l r=chargeBlock s r l := by
  unfold chargeBlock
  rw [show s+r+l=s+l+r by ring]
  ring

private theorem block_inc {s l u r : ℝ} (hs : 0<s) (hl : 0≤l) (hu : l≤u) (hr : 0≤r) :
    chargeBlock s l r≤chargeBlock s u r := by
  have h := chargeBlock_nonneg (s:=s+l) (add_pos_of_pos_of_nonneg hs hl) (sub_nonneg.mpr hu) hr
  have id := chargeBlock_add s l (u-l) r
  rw [show l+(u-l)=u by ring] at id
  linarith only [h,id]

/-- Sum the disjoint alternating intervals in one row of the Coulomb force. -/
private theorem selected_row {s r : ℝ} (hs : 0<s) (hr : 0≤r)
    (x : ℕ → ℝ) (hx : Monotone x) (h0 : x 0=0) (n : ℕ) :
    (∑ i ∈ range n,chargeBlock (s+x (2*i)) (x (2*i+1)-x (2*i)) r) ≤
      chargeBlock s (x (2*n)) r := by
  have xn (i : ℕ) : 0≤x i := h0 ▸ hx (Nat.zero_le i)
  induction n with
  | zero => simp [h0,chargeBlock]
  | succ n ih =>
    rw [sum_range_succ]
    apply (add_le_add_right ih _).trans
    rw [←chargeBlock_add,show x (2*n)+(x (2*n+1)-x (2*n))=x (2*n+1) by ring]
    exact block_inc hs (xn _) (hx (by omega)) hr

/-- Finite rectangles of complete four-term blocks have total Coulomb
force at most the nearest inverse square, uniformly in both cutoffs. -/
theorem selected_grid_le {s : ℝ} (hs : 0<s) (x y : ℕ → ℝ) (hx : Monotone x) (hy : Monotone y)
    (x0 : x 0=0) (y0 : y 0=0) (n k : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range k, chargeBlock (s+x (2*i)+y (2*j))
      (x (2*i+1)-x (2*i)) (y (2*j+1)-y (2*j))) ≤ 1/s^2 := by
  have xn (i : ℕ) : 0≤x i := x0 ▸ hx (Nat.zero_le i)
  have yn (i : ℕ) : 0≤y i := y0 ▸ hy (Nat.zero_le i)
  have row (i : ℕ) : (∑ j ∈ range k, chargeBlock (s+x (2*i)+y (2*j))
      (x (2*i+1)-x (2*i)) (y (2*j+1)-y (2*j))) ≤
      chargeBlock (s+x (2*i)) (x (2*i+1)-x (2*i)) (y (2*k)) := by
    let l := x (2*i+1)-x (2*i)
    have hl : 0≤l := sub_nonneg.mpr (hx (Nat.le_succ (2*i)))
    have hrow := selected_row (add_pos_of_pos_of_nonneg hs (xn (2*i))) hl y hy y0 k
    calc _ = ∑ j ∈ range k,chargeBlock (s+x (2*i)+y (2*j)) (y (2*j+1)-y (2*j)) l :=
             sum_congr rfl (fun j _ => block_comm _ _ _)
         _ ≤ chargeBlock (s+x (2*i)) (y (2*k)) l := hrow
         _ = _ := block_comm _ _ _
  apply (sum_le_sum (fun i _ => row i)).trans
  apply (selected_row hs (yn _) x hx x0 n).trans
  have u := xn (2*n)
  have v := yn (2*k)
  have sp : 0<s+x (2*n) := by positivity
  have h := one_div_le_one_div_of_le (sq_pos_of_pos sp)
      (pow_le_pow_left₀ sp.le (le_add_of_nonneg_right v) 2)
  have q : 0≤1/(s+y (2*k))^2 := by positivity
  unfold chargeBlock
  linarith only [h,q]

private def forcePoly (x : ℝ) : ℝ := x^8+8*x^7+19*x^6+2*x^5-67*x^4-132*x^3-116*x^2-48*x-8

theorem balanced_force_pos {s : ℝ} (cap : 21/10≤s) :
    0<chargeBlock s 1 1-coreBlock s 1 1 := by
  let u := s-21/10
  have hu : 0≤u := sub_nonneg.mpr cap
  have p : 0<forcePoly s := by
    have id : forcePoly s=u^8+(124/5)*u^7+(6502/25)*u^6+(187612/125)*u^5+
        (5165297/1000)*u^4+(133064307/12500)*u^3+(383445299/31250)*u^2+
        (3956638593/625000)*u+(38450304541/100000000) := by unfold forcePoly u; ring
    rw [id]; positivity
  have hs : 0<s := by linarith
  have h1 : 0<s+1 := by positivity
  have h2 : 0<s+1+1 := by positivity
  have id : chargeBlock s 1 1-coreBlock s 1 1=2*forcePoly s/(s^4*(s+1)^4*(s+1+1)^4) := by
    unfold chargeBlock coreBlock forcePoly
    field_simp [hs.ne',h1.ne',h2.ne']; ring
  rw [id]
  positivity

private theorem inv_four_le {a b : ℝ} (ha : 0<a) (h : a≤b) : 1/b^4≤1/a^4 :=
  one_div_le_one_div_of_le (pow_pos ha 4) (pow_le_pow_left₀ ha.le h 4)

theorem long_block_force {s l r : ℝ} (hs : 21/10≤s) (hl : 1≤l) (hr : 1≤r) :
    0<chargeBlock s l r-coreBlock s l r := by
  have sp : 0<s := by linarith
  have a := block_inc sp (by norm_num : (0:ℝ)≤1) hl (by norm_num : (0:ℝ)≤1)
  have b := block_inc sp (by norm_num : (0:ℝ)≤1) hr (show 0≤l by linarith)
  rw [block_comm s 1 l,block_comm s r l] at b
  have c := inv_four_le (show 0<s+1 by positivity) (show s+1≤s+l by linarith)
  have d := inv_four_le (show 0<s+1 by positivity) (show s+1≤s+r by linarith)
  have e := inv_four_le (show 0<s+1+1 by positivity) (show s+1+1≤s+l+r by linarith)
  have f := balanced_force_pos hs
  unfold coreBlock at *
  linarith only [a,b,c,d,e,f]

theorem short_force_neg {g m : ℝ} (hg : 0<g) (hm : g<m) :
    1/g^2-m^2/g^4<0 := by
  have id : 1/g^2-m^2/g^4= -(m-g)*(m+g)/g^4 := by field_simp [hg.ne']; ring
  rw [id]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr hm)) (by linarith)) (pow_pos hg 4)

#print axioms selected_grid_le
#print axioms long_block_force
#print axioms short_force_neg
end
end Cubic
