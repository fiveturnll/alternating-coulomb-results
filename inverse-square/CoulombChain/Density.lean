import CoulombChain.Series

/-! Global minimization at fixed density in the space of normalized positive gaps. -/
noncomputable section
open Finset Real
namespace CoulombChain
variable {N : ℕ} [NeZero N]

theorem gap_ne_one_of_ne_uniform {c : Cell N} (hc : c ≠ uniform N) :
    ∃ i, c.gap i ≠ 1 := by
  by_contra! h
  apply hc
  cases c with
  | mk g hpos hsum =>
    have hg : g = (fun _ => 1) := funext h
    subst g
    rfl

theorem gap_tangent_strict (c : Cell N) {p q : ℝ} (hq : 0 < q) (hpq : q < p)
    (hc : c ≠ uniform N) : (p/q) * deficit c q 1 < deficit c p 1 := by
  have hr : 1 < p/q := (one_lt_div hq).mpr hpq
  have ident (x : ℝ) (hx : 0 < x) :
      (1+(invPow q x-1))^(p/q) = invPow p x := by
    rw [show 1+(invPow q x-1) = invPow q x by ring]
    unfold invPow
    rw [← Real.rpow_mul hx.le, show (-q)*(p/q) = -p by field_simp; ring]
  have le_at (i : ZMod N) : 1+(p/q)*(invPow q (c.gap i)-1) ≤ invPow p (c.gap i) := by
    rw [← ident _ (c.gap_pos i)]
    exact one_add_mul_self_le_rpow_one_add (by linarith [invPow_pos q (c.gap_pos i)]) hr.le
  obtain ⟨j, hj⟩ := gap_ne_one_of_ne_uniform hc
  have hpow : invPow q (c.gap j) ≠ 1 := by
    intro h
    apply hj
    apply (Real.rpow_left_inj (c.gap_pos j).le zero_le_one (neg_ne_zero.mpr hq.ne')).mp
    simpa only [Real.one_rpow] using h
  have lt_at : 1+(p/q)*(invPow q (c.gap j)-1) < invPow p (c.gap j) := by
    rw [← ident _ (c.gap_pos j)]
    exact one_add_mul_self_lt_rpow_one_add (by linarith [invPow_pos q (c.gap_pos j)])
      (sub_ne_zero.mpr hpow) hr
  have hsum := Finset.sum_lt_sum (s := (univ : Finset (ZMod N))) (fun i _ => le_at i)
    ⟨j, mem_univ j, lt_at⟩
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
    ZMod.card, nsmul_eq_mul, mul_one] at hsum
  simp only [deficit, shell, span_one, Nat.cast_one, invPow_one, mul_one]
  linarith only [hsum]

/-- Energy per particle, counting the two directions. The ionic series is spatially ordered. -/
def energy (c : Cell N) (p q ρ : ℝ) : ℝ :=
  (2/(N:ℝ))*(ρ^p * core c p + ρ^q * ionic c q)

theorem energy_strict (c : Cell N) {p q ρ : ℝ} (hp : 1 < p) (hq : 0 < q)
    (hpq : q < p) (hρ : 0 < ρ) (hcrit : (q/p)*oddConstant q ≤ ρ^(p-q))
    (hc : c ≠ uniform N) : energy (uniform N) p q ρ < energy c p q ρ := by
  have hP := Real.rpow_pos_of_pos hρ p
  have hQ := Real.rpow_pos_of_pos hρ q
  rw [Real.rpow_sub hρ] at hcrit
  have hcap := (le_div_iff₀ hQ).mp hcrit
  have hratio : (p/q)*(q/p) = 1 := by field_simp [(lt_trans hq hpq).ne', hq.ne']
  have hcoeff : ρ^q*oddConstant q ≤ ρ^p*(p/q) := by
    have ht := mul_le_mul_of_nonneg_left hcap (div_pos (lt_trans hq hpq) hq).le
    calc
      _ = ((p/q)*(q/p))*(oddConstant q * ρ^q) := by rw [hratio]; ring
      _ ≤ _ := by linarith only [ht]
  have hG := mul_le_mul_of_nonneg_left (core_gain c hp) hP.le
  have hI := mul_le_mul_of_nonneg_left (signed_loss_bound c hq) hQ.le
  have hS := mul_lt_mul_of_pos_left (gap_tangent_strict c hq hpq hc) hP
  have hD := mul_le_mul_of_nonneg_right hcoeff (deficit_nonneg c hq.le (by decide : 0 < 1))
  have hN : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  unfold energy
  apply mul_lt_mul_of_pos_left _ (div_pos (by norm_num) hN)
  linarith only [hG, hI, hS, hD]

theorem energy_min_eq_iff (c : Cell N) {p q ρ : ℝ} (hp : 1 < p) (hq : 0 < q)
    (hpq : q < p) (hρ : 0 < ρ) (hcrit : (q/p)*oddConstant q ≤ ρ^(p-q)) :
    energy (uniform N) p q ρ ≤ energy c p q ρ ∧
    (energy c p q ρ = energy (uniform N) p q ρ ↔ c = uniform N) := by
  by_cases hc : c = uniform N
  · simp [hc]
  · have h := energy_strict c hp hq hpq hρ hcrit hc
    exact ⟨h.le, ⟨fun he => (h.ne' he).elim, fun he => (hc he).elim⟩⟩

end CoulombChain
