import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Normalized periodic gaps and the comparison of two successive shells. -/
noncomputable section
open Finset Real Set
namespace CoulombChain

def invPow (s x : ℝ) : ℝ := x ^ (-s)

theorem invPow_pos (s : ℝ) {x : ℝ} (hx : 0 < x) : 0 < invPow s x :=
  Real.rpow_pos_of_pos hx _

@[simp] theorem invPow_one (s : ℝ) : invPow s 1 = 1 := Real.one_rpow _

theorem invPow_antitone {s x y : ℝ} (hs : 0 ≤ s) (hx : 0 < x) (hxy : x ≤ y) :
    invPow s y ≤ invPow s x := Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)

theorem invPow_convex {s : ℝ} (hs : 0 ≤ s) : ConvexOn ℝ (Ioi 0) (invPow s) := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz : a • x + b • y ∈ Ioi (0:ℝ) := (convex_Ioi (𝕜 := ℝ) 0) hx hy ha hb hab
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha hb hab
  have hexp := convexOn_exp.2 (mem_univ (log x * (-s))) (mem_univ (log y * (-s))) ha hb hab
  simp only [smul_eq_mul] at hz hlog hexp ⊢
  change 0 < x at hx
  change 0 < y at hy
  change 0 < a*x+b*y at hz
  unfold invPow
  rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hy, Real.rpow_def_of_pos hz]
  apply le_trans _ hexp
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonpos_right hlog (neg_nonpos.mpr hs)]

theorem invPow_tangent {s x : ℝ} (hs : 0 ≤ s) (hx : 0 < x) :
    1 - s*(x-1) ≤ invPow s x := by
  unfold invPow
  rw [Real.rpow_def_of_pos hx]
  nlinarith [Real.add_one_le_exp (log x * (-s)),
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) hs]

/-- The sum of normalized gaps in one period equals the number of particles. -/
structure Cell (N : ℕ) [NeZero N] where
  gap : ZMod N → ℝ
  gap_pos : ∀ i, 0 < gap i
  sum_gap : ∑ i, gap i = (N : ℝ)

variable {N : ℕ} [NeZero N]

def uniform (N : ℕ) [NeZero N] : Cell N where
  gap := fun _ => 1
  gap_pos := by simp
  sum_gap := by simp [ZMod.card]

def span (c : Cell N) (i : ZMod N) (k : ℕ) : ℝ :=
  ∑ j ∈ range k, c.gap (i + (j : ZMod N))

def scaledSpan (c : Cell N) (i : ZMod N) (k : ℕ) : ℝ := span c i k / k

@[simp] theorem span_one (c : Cell N) (i : ZMod N) : span c i 1 = c.gap i := by
  simp [span]

theorem span_succ (c : Cell N) (i : ZMod N) (k : ℕ) :
    span c i (k+1) = span c i k + c.gap (i+(k : ZMod N)) := by
  simp [span, sum_range_succ]

theorem span_pos (c : Cell N) (i : ZMod N) {k : ℕ} (hk : 0 < k) : 0 < span c i k := by
  apply Finset.sum_pos (fun _ _ => c.gap_pos _) (nonempty_range_iff.mpr hk.ne')

theorem scaledSpan_pos (c : Cell N) (i : ZMod N) {k : ℕ} (hk : 0 < k) :
    0 < scaledSpan c i k := div_pos (span_pos c i hk) (by exact_mod_cast hk)

theorem sum_shift (f : ZMod N → ℝ) (k : ℕ) :
    (∑ i, f (i + (k : ZMod N))) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight (k : ZMod N)) f

theorem sum_span (c : Cell N) (k : ℕ) : ∑ i, span c i k = (k:ℝ)*N := by
  unfold span
  rw [sum_comm]
  simp_rw [sum_shift, c.sum_gap]
  simp

theorem sum_scaledSpan (c : Cell N) {k : ℕ} (hk : 0 < k) :
    ∑ i, scaledSpan c i k = (N:ℝ) := by
  simp only [scaledSpan, div_eq_mul_inv, ← sum_mul, sum_span]
  have hn : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

def scaledDeficit (c : Cell N) (s : ℝ) (k : ℕ) : ℝ :=
  (∑ i, invPow s (scaledSpan c i k)) - N

def shell (c : Cell N) (s : ℝ) (k : ℕ) : ℝ := ∑ i, invPow s (span c i k)

def deficit (c : Cell N) (s : ℝ) (k : ℕ) : ℝ := shell c s k - N*invPow s k

theorem scaledDeficit_nonneg (c : Cell N) {s : ℝ} (hs : 0 ≤ s) {k : ℕ} (hk : 0 < k) :
    0 ≤ scaledDeficit c s k := by
  have h := Finset.sum_le_sum (s := (univ : Finset (ZMod N)))
    (fun i _ => invPow_tangent hs (scaledSpan_pos c i hk))
  simp only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
    mul_one, sum_scaledSpan c hk, sub_self, mul_zero, sub_zero] at h
  exact sub_nonneg.mpr h

theorem deficit_eq_scaled (c : Cell N) (s : ℝ) {k : ℕ} (hk : 0 < k) :
    deficit c s k = invPow s k * scaledDeficit c s k := by
  have hr : (0:ℝ) < k := by exact_mod_cast hk
  have hmul (i : ZMod N) : invPow s (span c i k) =
      invPow s k * invPow s (scaledSpan c i k) := by
    unfold scaledSpan invPow
    rw [Real.div_rpow (span_pos c i hk).le hr.le]
    field_simp [(Real.rpow_pos_of_pos hr (-s)).ne']
  simp only [deficit, shell, scaledDeficit, hmul, ← mul_sum]
  ring

theorem deficit_nonneg (c : Cell N) {s : ℝ} (hs : 0 ≤ s) {k : ℕ} (hk : 0 < k) :
    0 ≤ deficit c s k := by
  rw [deficit_eq_scaled c s hk]
  exact mul_nonneg (invPow_pos s (by exact_mod_cast hk)).le (scaledDeficit_nonneg c hs hk)

@[simp] theorem scaledDeficit_one (c : Cell N) (s : ℝ) :
    scaledDeficit c s 1 = deficit c s 1 := by
  simp [scaledDeficit, deficit, shell, scaledSpan]

theorem scaledDeficit_succ (c : Cell N) {s : ℝ} (hs : 0 ≤ s) {k : ℕ} (hk : 0 < k) :
    scaledDeficit c s (k+1) ≤ ((k:ℝ)/(k+1))*scaledDeficit c s k
      + (1/((k:ℝ)+1))*deficit c s 1 := by
  have hr : (0:ℝ) < k := by exact_mod_cast hk
  have hden : (k:ℝ)+1 ≠ 0 := by positivity
  let a : ℝ := (k:ℝ)/(k+1)
  let b : ℝ := 1/((k:ℝ)+1)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hab : a+b = 1 := by dsimp [a,b]; field_simp
  have h (i : ZMod N) : invPow s (scaledSpan c i (k+1)) ≤
      a * invPow s (scaledSpan c i k) + b * invPow s (c.gap (i+(k:ZMod N))) := by
    have hmix := (invPow_convex hs).2 (scaledSpan_pos c i hk) (c.gap_pos (i+(k:ZMod N))) ha hb hab
    simp only [smul_eq_mul] at hmix
    convert hmix using 2
    simp only [scaledSpan, span_succ, Nat.cast_add, Nat.cast_one, a, b]
    field_simp [hr.ne', hden]
    ring
  have hsum := Finset.sum_le_sum (s := (univ : Finset (ZMod N))) (fun i _ => h i)
  simp only [sum_add_distrib, ← mul_sum] at hsum
  rw [sum_shift (fun i => invPow s (c.gap i))] at hsum
  change scaledDeficit c s (k+1) ≤ a*scaledDeficit c s k+b*deficit c s 1
  simp only [scaledDeficit, deficit, shell, span_one, Nat.cast_one, invPow_one, mul_one]
  nlinarith [congrArg (fun t : ℝ => t*(N:ℝ)) hab]

def weight (s : ℝ) (k : ℕ) : ℝ := invPow s k / k

/-- This estimate is sufficient to pair each odd Coulomb shell with the even shell before it. -/
theorem adjacent_shell_bound (c : Cell N) {s : ℝ} (hs : 0 ≤ s) {k : ℕ} (hk : 0 < k) :
    deficit c s (k+1) ≤ deficit c s k + weight s (k+1)*deficit c s 1 := by
  have hr : (0:ℝ) < k := by exact_mod_cast hk
  have hnr : (0:ℝ) < (k+1:ℕ) := by positivity
  have hmono : invPow s (k+1:ℕ) ≤ invPow s k :=
    invPow_antitone hs hr (by exact_mod_cast Nat.le_succ k)
  have hkfrac : (k:ℝ)/((k:ℝ)+1) ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    linarith
  have hcoef : invPow s (k+1:ℕ)*((k:ℝ)/(k+1)) ≤ invPow s k :=
    (mul_le_of_le_one_right (invPow_pos s hnr).le hkfrac).trans hmono
  have hbound := mul_le_mul_of_nonneg_left (scaledDeficit_succ c hs hk) (invPow_pos s hnr).le
  have hpart := mul_le_mul_of_nonneg_right hcoef (scaledDeficit_nonneg c hs hk)
  rw [deficit_eq_scaled c s (Nat.succ_pos k), deficit_eq_scaled c s hk]
  unfold weight
  push_cast at *
  simp only [div_eq_mul_inv, one_mul, mul_add, ← mul_assoc] at hbound hpart ⊢
  exact hbound.trans (add_le_add_right hpart _)

end CoulombChain
