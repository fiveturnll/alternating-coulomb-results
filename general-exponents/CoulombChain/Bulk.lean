import CoulombChain.Positions
import CoulombChain.CoulombConstant
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! Absolute core and ordered Coulomb sums of an equidistant chain. -/
noncomputable section
open Finset Real Filter
open scoped Topology
namespace CoulombChain.Fracture

def Z (p : ℝ) : ℝ := ∑' j : ℕ, invPow p (j+1:ℕ)
def bulk (p x : ℝ) : ℝ := x^p*Z p-x*Real.log 2
def alt (f : ℕ → ℝ) (m : ℕ) : ℝ := ∑ j ∈ range m, (-1:ℝ)^(j+1)*f (j+1)

theorem Zsum {p : ℝ} (hp : 1<p) : Summable (fun j : ℕ => invPow p (j+1:ℕ)) := by
  apply (summable_nat_add_iff (f:=fun n : ℕ => invPow p n) 1).mpr
  exact Real.summable_nat_rpow.mpr (by linarith)

theorem Zpos {p : ℝ} (hp : 1<p) : 0<Z p := by
  unfold Z
  exact (Zsum hp).tsum_pos (fun j => (invPow_pos _ (by positivity)).le) 0 (by simp)

theorem even_index : Tendsto (fun m : ℕ => 2*m) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop b] with m hm
  omega

theorem alt_step (f : ℕ → ℝ) (m : ℕ) :
    alt f (2*(m+1))=alt f (2*m)-f (2*m+1)+f (2*m+2) := by
  rw [show 2*(m+1)=2*m+1+1 by omega]
  simp [alt,sum_range_succ,pow_succ,pow_mul]
  ring

theorem alt_even_bounds (f : ℕ → ℝ) (h : ∀ j : ℕ,0<j → f (j+1)≤f j) (hn : ∀ j : ℕ,0<j → 0≤f j)
    (m j : ℕ) :
    alt f (2*m)-f (2*m+1) ≤ alt f (2*(m+j)) ∧ alt f (2*(m+j))≤alt f (2*m) := by
  have both (i : ℕ) : alt f (2*m)-f (2*m+1) ≤ alt f (2*(m+i))-f (2*(m+i)+1) ∧
        alt f (2*(m+i))≤alt f (2*m) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have he := h (2*(m+i)+1) (by omega)
      have ho := h (2*(m+i)+2) (by omega)
      rw [show m+(i+1)=m+i+1 by omega,alt_step,show 2*(m+i+1)+1=2*(m+i)+2+1 by omega]
      constructor <;> linarith only [ih.1,ih.2,he,ho]
  exact ⟨(both j).1.trans (sub_le_self _ (hn _ (by omega))),(both j).2⟩

theorem alternating_harmonic_even :
    Tendsto (fun m : ℕ => alt (fun k => 1/(k:ℝ)) (2*m)) atTop (𝓝 (-Real.log 2)) := by
  have inc (m : ℕ) : (harmonic (m+1):ℝ)=(harmonic m:ℝ)+1/((m:ℝ)+1) := by
    rw [harmonic_succ]
    push_cast
    ring
  have eq (m : ℕ) : alt (fun k => 1/(k:ℝ)) (2*m) = (harmonic m:ℝ)-(harmonic (2*m):ℝ) := by
    induction m with
    | zero => simp [alt]
    | succ m ih =>
      rw [alt_step,ih,show 2*(m+1)=(2*m+1)+1 by omega]
      rw [inc,inc,inc]
      push_cast
      have d : 2*(m:ℝ)+1+1=2*((m:ℝ)+1) := by ring
      have e : 2*(m:ℝ)+2=2*((m:ℝ)+1) := by ring
      rw [d,e]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
  have ht := Real.tendsto_harmonic_sub_log
  have h := (ht.sub (ht.comp even_index)).sub_const (Real.log 2)
  simp only [sub_self,zero_sub] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [eq]
  change (harmonic m:ℝ)-Real.log (m:ℝ)-((harmonic (2*m):ℝ)-Real.log (2*m:ℕ))-Real.log 2=_
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)]
  ring

variable {N : ℕ} [NeZero N]

def avgShell {ρ : ℝ} (X : Positions N ρ) (s : ℝ) (k : ℕ) : ℝ := X.shell s k/(N:ℝ)

theorem cutoff_split {ρ : ℝ} (X : Positions N ρ) (p : ℝ) (m : ℕ) :
    X.cutoff p 1 m=2*((∑ j ∈ range m, avgShell X p (j+1))+alt (avgShell X 1) m) := by
  simp only [Positions.cutoff,avgShell,alt,sum_add_distrib,div_eq_mul_inv,←mul_assoc,←sum_mul]
  ring

theorem uniform_avg (he : Even N) {σ : ℝ} (hσ : 0<σ) (p : ℝ) {k : ℕ} (hk : 0<k) :
    avgShell (Positions.equidistant he hσ) p k=σ^p*invPow p k := by
  rw [avgShell,Positions.shell_eq _ hσ _ hk,Positions.equidistant_cell,uniform_shell]
  have hn : (N:ℝ)≠0 := by exact_mod_cast NeZero.ne N
  field_simp
  ring

theorem uniform_coulomb (he : Even N) {σ : ℝ} (hσ : 0<σ) {k : ℕ} (hk : 0<k) :
    avgShell (Positions.equidistant he hσ) 1 k=σ/k := by
  rw [uniform_avg he hσ _ hk,Real.rpow_one,invPow,Real.rpow_neg_one,div_eq_mul_inv]

theorem uniform_energy (he : Even N) {σ p : ℝ} (hσ : 0<σ) (hp : 1<p) :
    energy (uniform N) p 1 σ=2*bulk p σ := by
  let U := Positions.equidistant he hσ
  have h1 := ((Zsum hp).hasSum.mul_left (σ^p)).tendsto_sum_nat.comp even_index
  have h2 := alternating_harmonic_even.const_mul σ
  have h := (h1.add h2).const_mul (2:ℝ)
  have huv := (U.cutoff_limit hσ hp zero_lt_one).comp even_index
  rw [Positions.equidistant_cell] at huv
  apply tendsto_nhds_unique huv
  have target : 2*(σ^p*Z p+σ*(-Real.log 2))=2*bulk p σ := by unfold bulk; ring
  rw [←target]
  apply h.congr'
  filter_upwards with m
  change 2*((∑ j ∈ range (2*m), σ^p*invPow p (j+1:ℕ))+σ*alt (fun k => 1/(k:ℝ)) (2*m))=U.cutoff p 1 (2*m)
  rw [cutoff_split]
  congr 1
  apply congrArg₂ (·+·)
  · apply sum_congr rfl
    intro j _
    exact (uniform_avg he hσ p (Nat.succ_pos j)).symm
  · simp only [alt,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [show avgShell U 1 (j+1)=σ/((j+1:ℕ):ℝ) from uniform_coulomb he hσ (Nat.succ_pos j)]
    ring

end CoulombChain.Fracture
