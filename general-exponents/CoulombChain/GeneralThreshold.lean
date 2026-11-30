import CoulombChain.CrackEnergy
import CoulombChain.TwoSite

/-! The general necessary and sufficient bounds, a nonempty interval with
different two-site and all-period behavior, and a single explicit finite cell. -/
noncomputable section
open Finset Real Filter
open scoped Topology
namespace CoulombChain.Fracture

/-- The original high-density sufficient condition for arbitrary real p>1. -/
theorem high_density {N : ℕ} [NeZero N] {p ρ : ℝ} (X : Positions N ρ)
    (hp : 1<p) (hr : 0<ρ) (h : Real.pi^2/(8*p)≤ρ^(p-1)) :
    energy (uniform N) p 1 ρ≤energy (X.toCell hr) p 1 ρ ∧
    (energy (X.toCell hr) p 1 ρ=energy (uniform N) p 1 ρ ↔ ∀ i : ℤ,X.x i=(i:ℝ)/ρ) := by
  have crit : (1/p)*oddConstant 1≤ρ^(p-1) := by
    rw [oddConstant_one]
    convert h using 1
    ring
  have hh := energy_min_eq_iff (X.toCell hr) hp zero_lt_one hp hr crit
  exact ⟨hh.1,hh.2.trans (X.cell_uniform_iff hr)⟩

theorem bulk_necessary {p ρ : ℝ} (hp : 1<p) (hr : 0<ρ)
    (h : ∀ (n : ℕ) [NeZero n] (X : Positions n ρ),
      energy (uniform n) p 1 ρ≤energy (X.toCell hr) p 1 ρ) :
    Real.log 2/(p*Z p)≤ρ^(p-1) := by
  by_contra! hneg
  obtain ⟨n,hn,X,hX⟩ := below_bulk_density hp hr hneg
  exact (not_le_of_gt hX) (@h n hn X)

private theorem zeta_mono_three {p : ℝ} (hp : 3≤p) : Z p≤Z 3 := by
  apply (Zsum (show 1<p by linarith)).tsum_le_tsum _ (Zsum (by norm_num : (1:ℝ)<3))
  intro j
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le j)))
  linarith only [hp]

/-- This band in p times density to the (p-1) is uniform over p ≥ 3.
Every two-site chain lies above equal spacing, while a longer finite cell lies below it. -/
theorem period_separation_band {p ρ : ℝ} (hp : 3≤p) (hr : 0<ρ)
    (hl : 66/125≤p*ρ^(p-1)) (hu : p*ρ^(p-1)≤57/100) :
    (∀ c : Cell 2, energy (uniform 2) p 1 ρ≤energy c p 1 ρ ∧
      (energy c p 1 ρ=energy (uniform 2) p 1 ρ ↔ c=uniform 2)) ∧
    ∃ (n : ℕ) (_hn : NeZero n) (X : Positions n ρ),
      energy (X.toCell hr) p 1 ρ < energy (uniform n) p 1 ρ := by
  constructor
  · intro c
    apply two_site_uniqueness c hp hr
    linarith only [hl,zeta_three_bound]
  · have p1 : 1<p := by linarith
    apply below_bulk_density p1 hr
    have hz := Zpos p1
    apply (lt_div_iff₀ (mul_pos (by linarith) hz)).mpr
    have zz := mul_le_mul_of_nonneg_right hu hz.le
    have z3 := (zeta_mono_three hp).trans zeta_three_bound
    linarith only [zz,z3,Real.log_two_gt_d9]

/-- Evenness and the strict two-site comparison force the favorable cell
to contain at least four particles. -/
theorem band_long_period {p ρ : ℝ} (hp : 3 ≤ p) (hr : 0 < ρ)
    (hl : 66/125 ≤ p*ρ^(p-1)) (hu : p*ρ^(p-1) ≤ 57/100) :
    ∃ (n : ℕ) (_hn : NeZero n) (X : Positions n ρ), 4 ≤ n ∧
      energy (X.toCell hr) p 1 ρ < energy (uniform n) p 1 ρ := by
  obtain ⟨small,n,hn,X,hX⟩ := period_separation_band hp hr hl hu
  have other : n ≠ 2 := by
    intro h
    subst n
    exact (not_le_of_gt hX) (small (X.toCell hr)).1
  obtain ⟨j,hj⟩ := X.even_period
  have pos := hn.out
  exact ⟨n,hn,X,by omega,hX⟩

private def density : ℝ := 21/50
private def dense : ℝ := 7/16

/-- Both statements compare the very same physical density. The long cell has
2047 physical gaps of length 16/7 and one of length 4144/21. -/
theorem explicit_cubic :
    (∀ c : Cell 2, energy (uniform 2) 3 1 (21/50)≤energy c 3 1 (21/50) ∧
      (energy c 3 1 (21/50)=energy (uniform 2) 3 1 (21/50) ↔ c=uniform 2)) ∧
    ∃ X : Positions 2048 (21/50:ℝ),
      energy (X.toCell (by norm_num)) 3 1 (21/50) <
        energy (uniform 2048) 3 1 (21/50)-1/10000 := by
  have hr : 0<density := by norm_num [density]
  have hs : density≤dense := by norm_num [density,dense]
  have even : Even 2048 := by decide
  have th : (7/8)*Z 3<2*(3:ℝ)*density^((3:ℝ)-1) := by
    norm_num [density,Real.rpow_two]
    linarith only [zeta_three_bound]
  constructor
  · exact fun c => two_site_uniqueness c (by norm_num) hr th
  · refine ⟨singleGap even hr hs,?_⟩
    have h := single_gap_energy even hr hs (by norm_num : (1:ℝ)<3)
    change energy ((singleGap even hr hs).toCell hr) 3 1 density < energy (uniform 2048) 3 1 density-1/10000
    rw [uniform_energy even hr (by norm_num)]
    apply h.trans_lt
    unfold bulk dense density
    rw [show (7/16:ℝ)^(3:ℝ) = (7/16:ℝ)^3 from Real.rpow_natCast _ 3,
        show (21/50:ℝ)^(3:ℝ) = (21/50:ℝ)^3 from Real.rpow_natCast _ 3]
    norm_num
    linarith only [zeta_three_bound,Real.log_two_gt_d9]

end CoulombChain.Fracture
