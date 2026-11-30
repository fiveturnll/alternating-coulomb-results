import CoulombChain.Order
import Mathlib.Algebra.Ring.Periodic

/-! Integer-indexed ordered positions, fixed origin, and finite-distance coordinate energies. -/
noncomputable section
open Finset Real Filter
open scoped Topology
namespace CoulombChain
variable {N : ℕ} [NeZero N] {ρ : ℝ}

structure Positions (N : ℕ) (ρ : ℝ) where
  x : ℤ → ℝ
  origin : x 0 = 0
  ordered : ∀ i, x i < x (i+1)
  period : ∀ i, x (i+(N:ℤ)) = x i + (N:ℝ)/ρ
  even_period : Even N

namespace Positions

def gap (X : Positions N ρ) (i : ℤ) : ℝ := ρ*(X.x (i+1)-X.x i)

omit [NeZero N] in
theorem gap_periodic (X : Positions N ρ) : Function.Periodic X.gap (N:ℤ) := by
  intro i
  simp only [gap, show i+(N:ℤ)+1 = (i+1)+(N:ℤ) by ring, X.period]
  ring

theorem gap_val (X : Positions N ρ) (i : ℤ) : X.gap ((i:ZMod N).val:ℤ) = X.gap i := by
  rw [ZMod.val_intCast, Int.emod_def, mul_comm]
  exact X.gap_periodic.sub_int_mul_eq _

theorem sum_over_val (f : ℕ → ℝ) : (∑ i : ZMod N, f i.val) = ∑ n ∈ range N, f n := by
  cases N with
  | zero => exact ((NeZero.ne 0) rfl).elim
  | succ n => exact Fin.sum_univ_eq_sum_range f (n+1)

def toCell (X : Positions N ρ) (hρ : 0 < ρ) : Cell N where
  gap := fun i => X.gap i.val
  gap_pos := fun i => mul_pos hρ (sub_pos.mpr (X.ordered _))
  sum_gap := by
    rw [sum_over_val (fun j : ℕ => X.gap j)]
    simp only [gap, ← mul_sum]
    have ht := Finset.sum_range_sub (fun j : ℕ => X.x (j:ℤ)) N
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] at ht
    rw [ht, show X.x (N:ℤ) = X.x 0 + (N:ℝ)/ρ by simpa using X.period 0]
    field_simp [hρ.ne']
    ring

theorem span_eq (X : Positions N ρ) (hρ : 0 < ρ) (i : ℤ) (k : ℕ) :
    span (X.toCell hρ) (i:ZMod N) k = ρ*(X.x (i+(k:ℤ))-X.x i) := by
  induction k with
  | zero => simp [span]
  | succ k ih =>
    rw [span_succ, ih, show (i:ZMod N)+(k:ZMod N) = ((i+(k:ℤ):ℤ):ZMod N) by simp]
    change _ + X.gap ((↑(i+(k:ℤ)) : ZMod N).val:ℤ) = _
    rw [X.gap_val]
    simp only [gap, Nat.cast_succ, add_assoc]
    ring

theorem cell_uniform_iff (X : Positions N ρ) (hρ : 0 < ρ) :
    X.toCell hρ = uniform N ↔ ∀ i : ℤ, X.x i = (i:ℝ)/ρ := by
  classical
  constructor
  · intro he
    have step (i : ℤ) : X.x (i+1) = X.x i + 1/ρ := by
      have hg := X.span_eq hρ i 1
      rw [he, uniform_span] at hg
      push_cast at hg
      field_simp [hρ.ne']
      linarith only [hg]
    intro i
    induction i using Int.induction_on with
    | hz => simp [X.origin]
    | hp n ih => rw [step, ih]; push_cast; ring
    | hn n ih =>
      have hs := step (-(n:ℤ)-1)
      rw [show -(n:ℤ)-1+1 = -(n:ℤ) by ring, ih] at hs
      push_cast at hs ⊢
      rw [sub_div]
      linarith only [hs]
  · intro hx
    apply Classical.byContradiction
    intro hn
    obtain ⟨i, hi⟩ := gap_ne_one_of_ne_uniform hn
    apply hi
    simp only [toCell, gap, hx, Int.cast_add, Int.cast_one, Int.cast_natCast]
    field_simp [hρ.ne']

def shell (X : Positions N ρ) (s : ℝ) (k : ℕ) : ℝ :=
  ∑ i : ZMod N, invPow s (X.x ((i.val:ℤ)+(k:ℤ)) - X.x i.val)

theorem shell_eq (X : Positions N ρ) (hρ : 0 < ρ) (s : ℝ) {k : ℕ} (hk : 0 < k) :
    X.shell s k = ρ^s * CoulombChain.shell (X.toCell hρ) s k := by
  simp only [shell, CoulombChain.shell, mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hsp := X.span_eq hρ (i.val:ℤ) k
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at hsp
  have hdx : 0 < X.x ((i.val:ℤ)+(k:ℤ)) - X.x i.val := by
    have h := span_pos (X.toCell hρ) i hk
    rw [hsp] at h
    exact pos_of_mul_pos_right h hρ.le
  rw [hsp]
  unfold invPow
  rw [Real.mul_rpow hρ.le hdx.le, Real.rpow_neg hρ.le]
  field_simp [(Real.rpow_pos_of_pos hρ s).ne']

def cutoff (X : Positions N ρ) (p q : ℝ) (n : ℕ) : ℝ :=
  (2/(N:ℝ))*(∑ j ∈ range n, (X.shell p (j+1) + (-1:ℝ)^(j+1)*X.shell q (j+1)))

theorem cutoff_eq (X : Positions N ρ) (hρ : 0 < ρ) (p q : ℝ) (n : ℕ) :
    X.cutoff p q n = energyCutoff (X.toCell hρ) p q ρ n := by
  simp only [cutoff, energyCutoff]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [X.shell_eq hρ _ (Nat.succ_pos i), X.shell_eq hρ _ (Nat.succ_pos i)]
  ring

theorem cutoff_limit (X : Positions N ρ) (hρ : 0 < ρ) {p q : ℝ} (hp : 1 < p) (hq : 0 < q) :
    Tendsto (X.cutoff p q) atTop (𝓝 (energy (X.toCell hρ) p q ρ)) := by
  simpa only [funext (X.cutoff_eq hρ p q)] using energyCutoff_limit (X.toCell hρ) hp hq ρ

omit [NeZero N] in
def equidistant (he : Even N) (hρ : 0 < ρ) : Positions N ρ where
  x := fun i => (i:ℝ)/ρ
  origin := by simp
  ordered := fun i => by
    apply (div_lt_div_iff_of_pos_right hρ).mpr
    push_cast
    linarith
  period := fun i => by push_cast; ring
  even_period := he

theorem equidistant_cell (he : Even N) (hρ : 0 < ρ) :
    (equidistant he hρ).toCell hρ = uniform N :=
  ((equidistant he hρ).cell_uniform_iff hρ).mpr (fun _ => rfl)

end Positions
end CoulombChain
