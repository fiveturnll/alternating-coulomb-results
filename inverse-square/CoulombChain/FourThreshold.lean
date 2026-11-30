import CoulombChain.TwoShape
import CoulombChain.FourGeometry

/-! The sharp global threshold in the original four-particle periodic chain. -/
noncomputable section
open Finset Real Filter
open scoped Topology
namespace CoulombChain.Four

private theorem cutoff_uniform (ρ : ℝ) (M : ℕ) :
    energyCutoff (uniform 4) 2 1 ρ (4*M) =
    (ρ/2)*(imageEnergy M ρ 1 1 0 0+selfImages M ρ) := by
  simpa using (cutoff_images (uniform 4) (ρ:=ρ) (d:=0) (x:=0) (y:=0)
    (by norm_num [uniform]) (by norm_num [uniform]) (by norm_num [uniform]) (by norm_num [uniform]) M)

private theorem subseq (j : ℕ) (hj : 0 < j) : Tendsto (fun m : ℕ => j*(m+1)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop b] with m hm
  have h := Nat.mul_le_mul_right (m+1) hj
  omega

private theorem limit_gap (c : Cell 4) (ρ : ℝ) :
    Tendsto (fun m : ℕ => energyCutoff c 2 1 ρ (4*(m+1))-
      energyCutoff (uniform 4) 2 1 ρ (4*(m+1))) atTop
      (𝓝 (energy c 2 1 ρ-energy (uniform 4) 2 1 ρ)) :=
  ((energyCutoff_limit c (by norm_num : (1:ℝ)<2) zero_lt_one ρ).sub
    (energyCutoff_limit (uniform 4) (by norm_num : (1:ℝ)<2) zero_lt_one ρ)).comp
     (subseq 4 (by decide))

def coeff (ρ : ℝ) : ℝ := 3*ρ*(Real.pi^4/96)-(7/8)*zetaThree

private theorem coeff_nonneg {ρ : ℝ} (h : critical ≤ ρ) : 0 ≤ coeff ρ := by
  unfold critical at h
  rw [div_le_iff₀ (pow_pos Real.pi_pos 4)] at h
  dsimp [coeff]
  linarith only [h]

private theorem coeff_neg {ρ : ℝ} (h : ρ < critical) : coeff ρ < 0 := by
  unfold critical at h
  rw [lt_div_iff₀ (pow_pos Real.pi_pos 4)] at h
  dsimp [coeff]
  linarith only [h]

theorem cell_lower (c : Cell 4) {ρ d x y : ℝ} (hρ : 1/3 ≤ ρ)
    (h0 : c.gap 0=1+d+x) (h1 : c.gap 1=1-d+y)
    (h2 : c.gap 2=1+d-x) (h3 : c.gap 3=1-d-y) :
    (ρ/2)*((x^2+y^2)/8+4*(d^2*coeff ρ+remScale d/6)) ≤
      energy c 2 1 ρ-energy (uniform 4) 2 1 ρ := by
  have hp := c.gap_pos
  have H0 : 0 < 1+d+x := h0 ▸ hp 0
  have H1 : 0 < 1-d+y := h1 ▸ hp 1
  have H2 : 0 < 1+d-x := h2 ▸ hp 2
  have H3 : 0 < 1-d-y := h3 ▸ hp 3
  have hds : 0 < (1-d)*(1+d) := mul_pos (by linarith) (by linarith)
  have hd : d^2 < 1 := by nlinarith only [hds]
  have hlim : Tendsto (fun m : ℕ => ∑ j ∈ range (2*(m+1)), baseTerm ρ d j)
      atTop (𝓝 (d^2*coeff ρ)) := (base_limit ρ d).tendsto_sum_nat.comp (subseq 2 (by decide))
  have hlow := (((hlim.add_const (remScale d/6)).const_mul 4).const_add ((x^2+y^2)/8)).const_mul (ρ/2)
  apply le_of_tendsto_of_tendsto' hlow (limit_gap c ρ)
  intro m
  rw [cutoff_images c h0 h1 h2 h3,cutoff_uniform]
  have h₁ := transverse_penalty hρ (show 1+d+(1-d)=2 by ring) ⟨H0,H1,H2,H3⟩ m
  have h₂ := dimer_lower hρ hd (2*m+1)
  rw [show 2*m+1+1=2*(m+1) by omega] at h₂
  have h₃ := image_dimer ρ d (m+1)
  have h₄ : (x^2+y^2)/8 + 4*((∑ n ∈ range (2*(m+1)), baseTerm ρ d n) + remScale d/6) ≤
        (imageEnergy (m+1) ρ (1+d) (1-d) x y+selfImages (m+1) ρ) -
        (imageEnergy (m+1) ρ 1 1 0 0+selfImages (m+1) ρ) := by linarith only [h₁,h₂,h₃]
  simpa only [mul_sub] using mul_le_mul_of_nonneg_left h₄ (show 0 ≤ ρ/2 by linarith)

theorem global_cell {ρ : ℝ} (h : critical ≤ ρ) (c : Cell 4) :
    energy (uniform 4) 2 1 ρ ≤ energy c 2 1 ρ ∧
    (energy c 2 1 ρ = energy (uniform 4) 2 1 ρ ↔ c = uniform 4) := by
  classical
  obtain ⟨d,x,y,h0,h1,h2,h3⟩ := gap_parameters c
  have hρ := critical_ge_third.trans h
  have hρp : 0 < ρ/2 := by linarith
  have hh := cell_lower c hρ h0 h1 h2 h3
  have hd1 : 0 < 1+d := by linarith [c.gap_pos 0,c.gap_pos 2]
  have hd2 : 0 < 1-d := by linarith [c.gap_pos 1,c.gap_pos 3]
  have hdz : 0 < 1-d^2 := by nlinarith only [mul_pos hd1 hd2]
  have hr : 0 ≤ remScale d := div_nonneg (by positivity) hdz.le
  have hb := mul_nonneg (sq_nonneg d) (coeff_nonneg h)
  have hpen : 0 ≤ (x^2+y^2)/8+4*(d^2*coeff ρ+remScale d/6) := by
    linarith only [sq_nonneg x,sq_nonneg y,hb,hr]
  refine ⟨sub_nonneg.mp ((mul_nonneg hρp.le hpen).trans hh),?_,fun he => by rw [he]⟩
  intro he
  rw [he,sub_self] at hh
  have hzero := nonpos_of_mul_nonpos_right hh hρp
  have hx : x=0 := by nlinarith only [hzero,hb,hr,sq_nonneg y,sq_nonneg x]
  have hy : y=0 := by nlinarith only [hzero,hb,hr,sq_nonneg x,sq_nonneg y]
  have hd : d=0 := by
    by_contra hd
    have hfour : 0 < d^4 := by
      calc 0 < (d^2)^2 := sq_pos_of_ne_zero (pow_ne_zero 2 hd)
           _ = d^4 := by ring
    have rr : 0 < remScale d := div_pos hfour hdz
    linarith only [hzero,hb,rr,sq_nonneg x,sq_nonneg y]
  by_contra hn
  obtain ⟨j,hj⟩ := gap_ne_one_of_ne_uniform hn
  have enumj : j=0 ∨ j=1 ∨ j=2 ∨ j=3 :=
    (show ∀ i : ZMod 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3 by decide) j
  rcases enumj with rfl | rfl | rfl | rfl <;> apply hj <;> linarith

/-- Above and at the exact threshold the equidistant chain is the unique minimizer.
The cutoffs use the original ordered integer-indexed positions. -/
theorem positions_global {ρ : ℝ} (hρ : 0 < ρ) (h : critical ≤ ρ) (X : Positions 4 ρ) :
    ∃ e u : ℝ, Tendsto (X.cutoff 2 1) atTop (𝓝 e) ∧
      Tendsto ((Positions.equidistant X.even_period hρ).cutoff 2 1) atTop (𝓝 u) ∧
      u ≤ e ∧ (e = u ↔ ∀ i : ℤ, X.x i = (i:ℝ)/ρ) := by
  have HH := global_cell h (X.toCell hρ)
  exact ⟨_, _, X.cutoff_limit hρ (by norm_num) zero_lt_one, by
    simpa only [Positions.equidistant_cell] using
      (Positions.equidistant X.even_period hρ).cutoff_limit hρ (by norm_num : (1:ℝ)<2) zero_lt_one,
    HH.1, HH.2.trans (X.cell_uniform_iff hρ)⟩

private theorem cell_dimer_upper (c : Cell 4) {ρ z : ℝ} (hρ : 0 < ρ) (hz : z^2 ≤ 1/2)
    (h0 : c.gap 0=1+z) (h1 : c.gap 1=1-z) (h2 : c.gap 2=1+z) (h3 : c.gap 3=1-z) :
    energy c 2 1 ρ-energy (uniform 4) 2 1 ρ ≤
      (ρ/2)*(4*(z^2*coeff ρ+30*ρ*z^4)) := by
  have hlim : Tendsto (fun m : ℕ => ∑ j ∈ range (2*(m+1)), baseTerm ρ z j)
      atTop (𝓝 (z^2*coeff ρ)) := (base_limit ρ z).tendsto_sum_nat.comp (subseq 2 (by decide))
  have hup := ((hlim.add_const (30*ρ*z^4)).const_mul 4).const_mul (ρ/2)
  apply le_of_tendsto_of_tendsto' (limit_gap c ρ) hup
  intro m
  rw [cutoff_images c (d:=z) (x:=0) (y:=0) (by simpa using h0) (by simpa using h1)
    (by simpa using h2) (by simpa using h3),cutoff_uniform]
  have h := dimer_upper hρ.le hz (2*(m+1))
  have B := image_dimer ρ z (m+1)
  have e : (imageEnergy (m+1) ρ (1+z) (1-z) 0 0+selfImages (m+1) ρ)-
      (imageEnergy (m+1) ρ 1 1 0 0+selfImages (m+1) ρ) ≤
      4*((∑ j ∈ range (2*(m+1)), baseTerm ρ z j) + 30*ρ*z^4) := by linarith only [h,B]
  simpa only [mul_sub] using mul_le_mul_of_nonneg_left e (show 0 ≤ ρ/2 by positivity)

def alternatingPositions {ρ z : ℝ} (hρ : 0 < ρ) (hz : z^2 < 1) : Positions 4 ρ where
  x i := ((i:ℝ)+(if i%2=0 then 0 else z))/ρ
  origin := by simp
  ordered := by
    intro i
    apply (div_lt_div_iff_of_pos_right hρ).mpr
    push_cast
    by_cases he : i%2=0
    · rw [if_pos he, if_neg (show (i+1)%2 ≠ 0 by omega)]
      nlinarith [sq_nonneg (z+1)]
    · rw [if_neg he, if_pos (show (i+1)%2 = 0 by omega)]
      nlinarith [sq_nonneg (z-1)]
  period := by
    intro i
    norm_num
    by_cases he : (2:ℤ) ∣ i
    · simp only [if_pos he, if_pos (show (2:ℤ) ∣ i+4 by omega)]
      ring
    · simp only [if_neg he, if_neg (show ¬ (2:ℤ) ∣ i+4 by omega)]
      ring
  even_period := by decide

theorem alternating_witness {ρ : ℝ} (hρ : 0 < ρ) (h : ρ < critical) :
    ∃ (z : ℝ) (hz : z^2<1), energy ((alternatingPositions hρ hz).toCell hρ) 2 1 ρ <
      energy (uniform 4) 2 1 ρ := by
  have ha := coeff_neg h
  let w : ℝ := min (1/4:ℝ) (-(coeff ρ)/(60*ρ))
  have hw : 0 < w := lt_min (by norm_num) (div_pos (neg_pos.mpr ha) (by positivity))
  have hw' : w ≤ 1/4 := min_le_left _ _
  have hbound : w*(60*ρ) ≤ -(coeff ρ) :=
    (le_div_iff₀ (by positivity : 0 < 60*ρ)).mp (min_le_right _ _)
  let z := Real.sqrt w
  have hz : z^2 = w := Real.sq_sqrt hw.le
  have hz' : z^2 < 1 := by linarith only [hz,hw']
  let X := alternatingPositions hρ hz'
  have gaps : (X.toCell hρ).gap 0=1+z ∧ (X.toCell hρ).gap 1=1-z ∧
      (X.toCell hρ).gap 2=1+z ∧ (X.toCell hρ).gap 3=1-z := by
    have k0 : (0:ZMod 4).val=0 := by decide
    have k1 : (1:ZMod 4).val=1 := by decide
    have k2 : (2:ZMod 4).val=2 := by decide
    have k3 : (3:ZMod 4).val=3 := by decide
    simp only [X, Positions.toCell,Positions.gap,alternatingPositions,k0,k1,k2,k3]
    norm_num
    constructor
    · field_simp
    constructor
    · field_simp
      ring
    constructor <;> field_simp <;> ring
  have e := cell_dimer_upper (X.toCell hρ) hρ (by linarith only [hz,hw'] : z^2 ≤ 1/2)
    gaps.1 gaps.2.1 gaps.2.2.1 gaps.2.2.2
  have hb : coeff ρ+30*ρ*w < 0 := by linarith only [ha,hbound]
  have hneg : z^2*coeff ρ+30*ρ*z^4 < 0 := by
    have hpow : z^4=w^2 := by rw [← hz]; ring
    rw [hz,hpow]
    nlinarith only [mul_neg_of_pos_of_neg hw hb]
  have hfinal := e.trans_lt (mul_neg_of_pos_of_neg (show 0 < ρ/2 by positivity)
    (mul_neg_of_pos_of_neg (by norm_num) hneg))
  exact ⟨z,hz', sub_neg.mp hfinal⟩

private theorem witness_energy {ρ : ℝ} (hρ : 0 < ρ) (h : ρ < critical) :
    ∃ X : Positions 4 ρ, energy (X.toCell hρ) 2 1 ρ < energy (uniform 4) 2 1 ρ := by
  obtain ⟨z,hz,hw⟩ := alternating_witness hρ h
  exact ⟨alternatingPositions hρ hz,hw⟩

/-- Low-density coordinate witness with strictly lower limiting physical energy. -/
theorem positions_below {ρ : ℝ} (hρ : 0 < ρ) (h : ρ < critical) :
    ∃ (X : Positions 4 ρ) (e u : ℝ), Tendsto (X.cutoff 2 1) atTop (𝓝 e) ∧
      Tendsto ((Positions.equidistant X.even_period hρ).cutoff 2 1) atTop (𝓝 u) ∧ e < u := by
  obtain ⟨X,hx⟩ := witness_energy hρ h
  exact ⟨X,_,_,X.cutoff_limit hρ (by norm_num) zero_lt_one, by
    simpa only [Positions.equidistant_cell] using
      (Positions.equidistant X.even_period hρ).cutoff_limit hρ (by norm_num : (1:ℝ)<2) zero_lt_one,
    hx⟩

/-- A single iff expresses the sharp global transition for all four-periodic configurations. -/
theorem exact_threshold {ρ : ℝ} (hρ : 0 < ρ) :
    (∀ X : Positions 4 ρ, energy (uniform 4) 2 1 ρ ≤ energy (X.toCell hρ) 2 1 ρ) ↔
      28*zetaThree/Real.pi^4 ≤ ρ := by
  constructor
  · intro h
    by_contra! hl
    obtain ⟨X,hx⟩ := witness_energy hρ hl
    exact (not_le_of_gt hx) (h X)
  · intro h X
    exact (global_cell h (X.toCell hρ)).1

end CoulombChain.Four
