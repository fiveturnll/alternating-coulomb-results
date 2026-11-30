import CoulombChain.CrackGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A finite-size upper bound, and a necessary condition at every real p>1. -/
noncomputable section
open Finset Real Filter Set
open scoped Topology
namespace CoulombChain.Fracture
variable {N : ℕ} [NeZero N] {ρ σ p : ℝ}

private theorem shell_mono {r : ℝ} (X : Positions N r) (hr : 0<r) (j : ℕ) (hj : 0<j) :
    avgShell X 1 (j+1)≤avgShell X 1 j := by
  unfold avgShell
  rw [Positions.shell_eq X hr _ (Nat.succ_pos _),Positions.shell_eq X hr _ hj]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left (shell_succ_le _ zero_le_one hj) (Real.rpow_pos_of_pos hr _).le

private theorem shell_non {r : ℝ} (X : Positions N r) (hr : 0<r) (j : ℕ) (hj : 0<j) :
    0≤avgShell X 1 j := by
  unfold avgShell
  rw [Positions.shell_eq X hr _ hj]
  exact div_nonneg (mul_nonneg (Real.rpow_pos_of_pos hr _).le (shell_nonneg _ _ hj)) (Nat.cast_nonneg _)

theorem ionic_cutoff_upper (he : Even N) (hr : 0<ρ) (h : ρ≤σ) (j : ℕ) :
    alt (avgShell (singleGap he hr h) 1) (N+2*j) ≤
      alt (avgShell (Positions.equidistant he (hr.trans_le h)) 1) (N+2*j)+2*σ/N := by
  let X := singleGap he hr h
  have hs := hr.trans_le h
  let U := Positions.equidistant he hs
  let d := lossShell N σ (extra N ρ σ)
  obtain ⟨m,hm⟩ := he
  have evenN : N=2*m := by omega
  have divs : N+2*j=2*(m+j) := by omega
  have hX := (alt_even_bounds (avgShell X 1) (shell_mono X hr) (shell_non X hr) m j).2
  have hU := (alt_even_bounds (avgShell U 1) (shell_mono U hs) (shell_non U hs) m j).1
  rw [←evenN,←divs] at hX hU
  have hd := (alt_even_bounds d (loss_mono σ _ hs (extra_nonneg N hr h))
      (fun k _ => loss_nonneg σ _ hs (extra_nonneg N hr h) k) 0 m).1
  simp only [mul_zero,zero_add,alt,range_zero,sum_empty] at hd
  change 0-d 1 ≤ alt d (2*m) at hd
  rw [←evenN] at hd
  have identity : alt (avgShell X 1) N=alt (avgShell U 1) N-alt d N := by
    simp only [alt,←sum_sub_distrib]
    apply sum_congr rfl
    intro k hk
    have hle := Nat.succ_le_of_lt (mem_range.mp hk)
    have H := first_shell (N:=N) X.even_period hr h (Nat.succ_pos k) hle
    change avgShell X 1 (k+1)=σ/((k+1:ℕ):ℝ)-d (k+1) at H
    rw [H,show avgShell U 1 (k+1)=σ/((k+1:ℕ):ℝ) from uniform_coulomb U.even_period hs (Nat.succ_pos k)]
    ring
  have hn : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have comp : avgShell U 1 (N+1)≤σ/(N:ℝ) := by
    rw [show avgShell U 1 (N+1)=σ/((N+1:ℕ):ℝ) from uniform_coulomb U.even_period hs (Nat.succ_pos N)]
    apply div_le_div_of_nonneg_left hs.le hn
    push_cast
    linarith
  have bd : d 1≤σ/N := loss_one σ _ hs (extra_nonneg N hr h)
  change alt (avgShell X 1) (N+2*j) ≤ alt (avgShell U 1) (N+2*j)+2*σ/N
  simp only [div_eq_mul_inv] at bd comp ⊢
  linarith only [hX,hU,hd,identity,bd,comp]

/-- Every even cell gives an upper bound within four times the bulk density
divided by the period. The energy is counted in both directions. -/
theorem single_gap_energy (he : Even N) (hr : 0<ρ) (h : ρ≤σ) (hp : 1<p) :
    energy ((singleGap he hr h).toCell hr) p 1 ρ≤2*bulk p σ+4*σ/N := by
  let X := singleGap he hr h
  let U := Positions.equidistant he (hr.trans_le h)
  have hseq : Tendsto (fun j : ℕ => N+2*j) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with j hj
    omega
  have hX := (X.cutoff_limit hr hp zero_lt_one).comp hseq
  have hU := ((U.cutoff_limit (hr.trans_le h) hp zero_lt_one).comp hseq).add_const (4*σ/(N:ℝ))
  rw [Positions.equidistant_cell,uniform_energy he (hr.trans_le h) hp] at hU
  apply le_of_tendsto_of_tendsto' hX hU
  intro j
  change X.cutoff p 1 (N+2*j) ≤ U.cutoff p 1 (N+2*j)+4*σ/N
  rw [cutoff_split,cutoff_split]
  have cores := sum_le_sum (s:=range (N+2*j)) (fun k _ =>
    core_shell_upper X.even_period hr h (show 0≤p by linarith) _ (Nat.succ_pos k))
  have ions := ionic_cutoff_upper X.even_period hr h j
  change (∑ k ∈ range (N+2*j),avgShell X p (k+1)) ≤ ∑ k ∈ range (N+2*j),avgShell U p (k+1) at cores
  change alt (avgShell X 1) (N+2*j)≤alt (avgShell U 1) (N+2*j)+2*σ/N at ions
  simp only [div_eq_mul_inv] at ions ⊢
  linarith only [cores,ions]

theorem exists_lower_bulk (hp : 1<p) (hr : 0<ρ) (h : ρ^(p-1)<Real.log 2/(p*Z p)) :
    ∃ σ : ℝ, ρ<σ ∧ bulk p σ < bulk p ρ := by
  have hz := Zpos hp
  have hp' : 0<p := by linarith
  have ineq := (lt_div_iff₀ (mul_pos hp' hz)).mp h
  have hd : HasDerivAt (bulk p) ((p*ρ^(p-1))*Z p-Real.log 2) ρ := by
    have a := (Real.hasDerivAt_rpow_const (x:=ρ) (p:=p) (Or.inl hr.ne')).mul_const (Z p)
    have b := (hasDerivAt_id ρ).mul_const (Real.log 2)
    simpa only [bulk,id_eq,one_mul] using a.sub b
  have hneg : (p*ρ^(p-1))*Z p-Real.log 2<0 := by linarith only [ineq]
  have st := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE ρ)
  have small := st.eventually (Iio_mem_nhds hneg)
  have side : ∀ᶠ x in 𝓝[>] ρ, x∈Ioi ρ := self_mem_nhdsWithin
  obtain ⟨x,hx,hw⟩ := (side.and small).exists
  change ρ<x at hx
  change slope (bulk p) ρ x<0 at hw
  rw [slope_def_field,div_lt_iff₀ (sub_pos.mpr hx),zero_mul] at hw
  exact ⟨x,hx,sub_neg.mp hw⟩

/-- Below the zero-pressure density some finite even period strictly beats
the equidistant chain, with an ordered positions witness. -/
theorem below_bulk_density (hp : 1<p) (hr : 0<ρ) (h : ρ^(p-1)<Real.log 2/(p*Z p)) :
    ∃ (n : ℕ) (_hn : NeZero n) (X : Positions n ρ),
      energy (X.toCell hr) p 1 ρ < energy (uniform n) p 1 ρ := by
  obtain ⟨s,hrs,hb⟩ := exists_lower_bulk hp hr h
  have gap : 0<bulk p ρ-bulk p s := sub_pos.mpr hb
  obtain ⟨m,hm⟩ := exists_nat_gt (2*s/(bulk p ρ-bulk p s))
  let n := 2*(m+1)
  have npos : 0<n := by dsimp [n]; omega
  letI : NeZero n := ⟨npos.ne'⟩
  have even : Even n := ⟨m+1,by dsimp [n]; omega⟩
  have large : 2*s/(bulk p ρ-bulk p s)<(n:ℝ) :=
    hm.trans (by exact_mod_cast (by dsimp [n]; omega : m<n))
  have nn : (0:ℝ)<n := by exact_mod_cast npos
  have err : 4*s/(n:ℝ)<2*bulk p ρ-2*bulk p s := by
    apply (div_lt_iff₀ nn).mpr
    linarith only [(div_lt_iff₀ gap).mp large]
  refine ⟨n,inferInstance,singleGap even hr hrs.le,?_⟩
  rw [uniform_energy even hr hp]
  exact (single_gap_energy even hr hrs.le hp).trans_lt (by linarith only [err])

end CoulombChain.Fracture
