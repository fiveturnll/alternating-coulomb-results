import CoulombChain.Cell
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! Ordered summation for the signed ionic energy. Adjacent unlike/like shells
are grouped before forming a real infinite sum. -/
noncomputable section
open Finset Real Filter
namespace CoulombChain
variable {N : ℕ} [NeZero N]

@[simp] theorem uniform_span (i : ZMod N) (k : ℕ) :
    span (uniform N) i k = (k:ℝ) := by simp [span, uniform]

@[simp] theorem uniform_shell (s : ℝ) (k : ℕ) :
    shell (uniform N) s k = (N:ℝ)*invPow s k := by simp [shell, ZMod.card]

theorem shell_nonneg (c : Cell N) (s : ℝ) {k : ℕ} (hk : 0 < k) :
    0 ≤ shell c s k :=
  Finset.sum_nonneg (fun i _ => (invPow_pos s (span_pos c i hk)).le)

theorem shell_succ_le (c : Cell N) {s : ℝ} (hs : 0 ≤ s) {k : ℕ} (hk : 0 < k) :
    shell c s (k+1) ≤ shell c s k := by
  apply Finset.sum_le_sum
  intro i _
  apply invPow_antitone hs (span_pos c i hk)
  rw [span_succ]
  linarith [c.gap_pos (i+(k:ZMod N))]

theorem scaledDeficit_le_first (c : Cell N) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    scaledDeficit c s (n+1) ≤ deficit c s 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply (scaledDeficit_succ c hs (Nat.succ_pos n)).trans
    have h := mul_le_mul_of_nonneg_left ih (show (0:ℝ) ≤ (↑(n+1:ℕ):ℝ)/(↑(n+1:ℕ)+1) by positivity)
    calc
      _ ≤ ((n+1:ℕ):ℝ)/((n+1:ℕ)+1:ℝ)*deficit c s 1
          + (1/((n+1:ℕ)+1:ℝ))*deficit c s 1 := add_le_add_right h _
      _ = _ := by push_cast; field_simp; ring

theorem shell_upper_bound (c : Cell N) {p : ℝ} (hs : 0 ≤ p) (n : ℕ) :
    shell c p (n+1) ≤ invPow p (n+1:ℕ) * ((N:ℝ) + deficit c p 1) := by
  have hk : 0 < n+1 := Nat.succ_pos n
  have h := mul_le_mul_of_nonneg_left (scaledDeficit_le_first c hs n)
    (invPow_pos p (by exact_mod_cast hk : (0:ℝ) < (n+1:ℕ))).le
  rw [← deficit_eq_scaled c p hk] at h
  change shell c p (n+1) - N*invPow p (n+1:ℕ) ≤ invPow p (n+1:ℕ) * deficit c p 1 at h
  linarith only [h]

theorem core_summable (c : Cell N) {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℕ => shell c p (n+1)) := by
  have hpseries : Summable (fun n : ℕ => invPow p n) := Real.summable_nat_rpow.mpr (by linarith)
  have hshift := (summable_nat_add_iff (f := fun n : ℕ => invPow p n) 1).mpr hpseries
  exact Summable.of_nonneg_of_le (fun n => shell_nonneg c _ (Nat.succ_pos n))
    (shell_upper_bound c (by linarith)) (hshift.mul_right (N + deficit c p 1 : ℝ))

def core (c : Cell N) (p : ℝ) : ℝ := ∑' n : ℕ, shell c p (n+1)

theorem core_gain (c : Cell N) {p : ℝ} (hp : 1 < p) :
    deficit c p 1 ≤ core c p - core (uniform N) p := by
  have hs := (core_summable c hp).sub (core_summable (uniform N) hp)
  have hpoint (n : ℕ) : 0 ≤ shell c p (n+1) - shell (uniform N) p (n+1) := by
    simpa only [uniform_shell, deficit] using
      (deficit_nonneg c (show 0 ≤ p by linarith) (Nat.succ_pos n))
  have hfirst := hs.sum_le_tsum ({0} : Finset ℕ) (fun n _ => hpoint n)
  rw [(core_summable c hp).tsum_sub (core_summable (uniform N) hp)] at hfirst
  simpa only [sum_singleton, zero_add, uniform_shell, deficit, core] using hfirst

def pairShell (c : Cell N) (q : ℝ) (m : ℕ) : ℝ :=
  shell c q (2*m+2) - shell c q (2*m+3)

theorem pair_summable (c : Cell N) {q : ℝ} (hq : 0 ≤ q) : Summable (pairShell c q) := by
  have sign (m : ℕ) : 0 ≤ pairShell c q m :=
    sub_nonneg.mpr (shell_succ_le c hq (show 0 < 2*m+2 by omega))
  have telesc (n : ℕ) :
      ∑ m ∈ range n, pairShell c q m ≤ shell c q 2 - shell c q (2*n+2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have hnext := shell_succ_le c hq (show 0 < 2*n+3 by omega)
      change (∑ m ∈ range n, pairShell c q m) + (shell c q (2*n+2) - shell c q (2*n+3))
        ≤ shell c q 2 - shell c q (2*(n+1)+2)
      rw [show 2*(n+1)+2 = (2*n+3)+1 by omega]
      linarith only [ih, hnext]
  exact summable_of_sum_range_le sign (fun n =>
    (telesc n).trans (sub_le_self _ (shell_nonneg c _ (by omega))))

def ionic (c : Cell N) (q : ℝ) : ℝ := -shell c q 1 + ∑' m, pairShell c q m

def oddConstant (q : ℝ) : ℝ := ∑' m : ℕ, weight q (2*m+1)

theorem odd_weight_summable {q : ℝ} (hq : 0 < q) :
    Summable (fun m : ℕ => weight q (2*m+1)) := by
  have hs : Summable (fun n : ℕ => (n:ℝ)^(-q-1)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have he : Function.Injective (fun m : ℕ => 2*m+1) := by
    intro m n h
    change 2*m+1 = 2*n+1 at h
    omega
  apply (hs.comp_injective he).congr
  intro m
  exact Real.rpow_sub_one (by positivity : ((2*m+1:ℕ):ℝ) ≠ 0) (-q)

theorem oddConstant_split {q : ℝ} (hq : 0 < q) :
    1 + (∑' m : ℕ, weight q (2*m+3)) = oddConstant q := by
  have h := (odd_weight_summable hq).sum_add_tsum_nat_add 1
  have hidx (m : ℕ) : 2*(m+1)+1 = 2*m+3 := by omega
  simpa only [sum_range_one, mul_zero, zero_add, weight, Nat.cast_one, invPow_one,
    div_one, hidx, oddConstant] using h

theorem oddConstant_pos {q : ℝ} (hq : 0 < q) : 0 < oddConstant q := by
  rw [← oddConstant_split hq]
  have hn : 0 ≤ ∑' m : ℕ, weight q (2*m+3) := by
    apply tsum_nonneg
    intro m
    exact div_nonneg (invPow_pos q (by positivity)).le (by positivity)
  linarith

theorem signed_loss_bound (c : Cell N) {q : ℝ} (hq : 0 < q) :
    -(oddConstant q * deficit c q 1) ≤ ionic c q - ionic (uniform N) q := by
  have hi (m : ℕ) : 2*(m+1)+1 = 2*m+3 := by omega
  have hw : Summable (fun m : ℕ => weight q (2*m+3)) := by
    simpa only [hi] using
      (summable_nat_add_iff (f := fun m : ℕ => weight q (2*m+1)) 1).mpr (odd_weight_summable hq)
  have hp := (pair_summable c hq.le).sub (pair_summable (uniform N) hq.le)
  have hcmp (m : ℕ) : -(weight q (2*m+3) * deficit c q 1) ≤
      pairShell c q m - pairShell (uniform N) q m := by
    have h := adjacent_shell_bound c hq.le (show 0 < 2*m+2 by omega)
    rw [show 2*m+2+1 = 2*m+3 by omega] at h
    unfold deficit at h
    simp only [pairShell, uniform_shell, deficit]
    linarith only [h]
  have hsum := ((hw.mul_right (deficit c q 1)).neg).tsum_le_tsum hcmp hp
  rw [tsum_neg, hw.tsum_mul_right, (pair_summable c hq.le).tsum_sub (pair_summable (uniform N) hq.le)] at hsum
  rw [← oddConstant_split hq]
  simp only [ionic, uniform_shell, deficit, Nat.cast_one, invPow_one, mul_one] at hsum ⊢
  linarith only [hsum]

end CoulombChain
