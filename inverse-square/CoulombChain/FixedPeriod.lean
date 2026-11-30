import CoulombChain.ExactGlobal

/-! Transfer the same strict two-gap competitor to each specified even period. -/
noncomputable section
open Finset Real Filter
open scoped Topology
namespace CoulombChain.GlobalPairs
variable {N M : ℕ} [NeZero N] [NeZero M] {ρ : ℝ}

private theorem two_site_sum {n : ℕ} (he : Even n) (f : ℕ → ℝ) (hp : ∀ j,f (j+2)=f j) :
    ∑ j ∈ range n,f j = (n:ℝ)/2*(f 0+f 1) := by
  have h0 (m : ℕ) : f (2*m)=f 0 ∧ f (2*m+1)=f 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2*(m+1)=2*m+2 by omega,show 2*m+2+1=(2*m+1)+2 by omega,hp,hp]
      exact ih
  have h (m : ℕ) : ∑ j ∈ range (2*m),f j=(m:ℝ)*(f 0+f 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2*(m+1)=2*m+1+1 by omega,sum_range_succ,sum_range_succ,ih,(h0 m).1,(h0 m).2]
      push_cast
      ring
  obtain ⟨m,hm⟩ := he
  rw [show n=2*m by omega,h,Nat.cast_mul,Nat.cast_ofNat]
  ring

private theorem same_cutoff (X : Positions N ρ) (Y : Positions M ρ) (hx : X.x=Y.x)
    (period2 : ∀ i : ℤ, X.x (i+2)=X.x i+2/ρ) :
    X.cutoff 2 1=Y.cutoff 2 1 := by
  have hn : (N:ℝ)≠0 := by exact_mod_cast NeZero.ne N
  have hm : (M:ℝ)≠0 := by exact_mod_cast NeZero.ne M
  have shellEq (s : ℝ) (k : ℕ) : (2/(N:ℝ))*X.shell s k=(2/(M:ℝ))*Y.shell s k := by
    let f := fun n : ℕ => invPow s (X.x ((n:ℤ)+(k:ℤ))-X.x n)
    have hp (j : ℕ) : f (j+2)=f j := by
      dsimp only [f]
      push_cast
      rw [show (j:ℤ)+2+k=(j:ℤ)+k+2 by ring,period2,period2]
      congr 1
      ring
    have a : X.shell s k=(N:ℝ)/2*(f 0+f 1) :=
      (Positions.sum_over_val (N:=N) f).trans (two_site_sum X.even_period f hp)
    have b : Y.shell s k=(M:ℝ)/2*(f 0+f 1) := by
      unfold Positions.shell
      rw [←hx]
      exact (Positions.sum_over_val (N:=M) f).trans (two_site_sum Y.even_period f hp)
    rw [a,b]
    field_simp
    ring
  funext n
  simp only [Positions.cutoff,mul_sum]
  apply sum_congr rfl
  intro j _
  have h₁ := shellEq 2 (j+1)
  have h₂ := congrArg (fun t : ℝ => (-1:ℝ)^(j+1)*t) (shellEq 1 (j+1))
  linarith only [h₁,h₂]

private theorem same_energy (hρ : 0<ρ) (X : Positions N ρ) (Y : Positions M ρ)
    (hx : X.x=Y.x) (period2 : ∀ i : ℤ, X.x (i+2)=X.x i+2/ρ) :
    energy (X.toCell hρ) 2 1 ρ=energy (Y.toCell hρ) 2 1 ρ := by
  have h := X.cutoff_limit hρ (by norm_num : (1:ℝ)<2) zero_lt_one
  rw [same_cutoff X Y hx period2] at h
  exact tendsto_nhds_unique h (Y.cutoff_limit hρ (by norm_num) zero_lt_one)

omit [NeZero N] in
private def repeatAlternating (he : Even N) (hρ : 0<ρ) {z : ℝ} (hz : z^2<1) : Positions N ρ where
  x := (Four.alternatingPositions hρ hz).x
  origin := (Four.alternatingPositions hρ hz).origin
  ordered := (Four.alternatingPositions hρ hz).ordered
  period i := by
    obtain ⟨m,hm⟩ := he
    have en : (N:ℤ)=2*(m:ℤ) := by exact_mod_cast (by omega : N=2*m)
    have hx : (i+(N:ℤ))%2=i%2 := by omega
    change ((↑(i+(N:ℤ)):ℝ)+(if (i+(N:ℤ))%2=0 then 0 else z))/ρ=
      ((i:ℝ)+(if i%2=0 then 0 else z))/ρ+(N:ℝ)/ρ
    rw [hx]
    push_cast
    ring
  even_period := he

/-- At every prescribed positive even period, a repeating pair of gaps strictly
lowers the energy below the critical density. -/
theorem positions_below (he : Even N) (hρ : 0<ρ) (h : ρ<28*zetaThree/Real.pi^4) :
    ∃ (X : Positions N ρ) (e u : ℝ), Tendsto (X.cutoff 2 1) atTop (𝓝 e) ∧
      Tendsto ((Positions.equidistant he hρ).cutoff 2 1) atTop (𝓝 u) ∧ e<u := by
  obtain ⟨z,hz,hw⟩ := Four.alternating_witness hρ h
  let X := repeatAlternating he hρ hz
  let Y := Four.alternatingPositions hρ hz
  have hxy : X.x=Y.x := rfl
  have h2 (i : ℤ) : X.x (i+2)=X.x i+2/ρ := by
    change ((↑(i+2):ℝ)+(if (i+2)%2=0 then 0 else z))/ρ=
      ((i:ℝ)+(if i%2=0 then 0 else z))/ρ+2/ρ
    rw [show (i+2)%2=i%2 by omega]
    push_cast
    ring
  have eh := same_energy hρ X Y hxy h2
  have eq := same_energy hρ (Positions.equidistant he hρ)
    (Positions.equidistant (N:=4) (by decide) hρ) rfl (fun i => by
      change (↑(i+2):ℝ)/ρ=(i:ℝ)/ρ+2/ρ
      push_cast
      ring)
  rw [Positions.equidistant_cell,Positions.equidistant_cell] at eq
  exact ⟨X,_,_,X.cutoff_limit hρ (by norm_num) zero_lt_one,by
    simpa only [Positions.equidistant_cell] using
      (Positions.equidistant he hρ).cutoff_limit hρ (by norm_num : (1:ℝ)<2) zero_lt_one,
    by rw [eh,eq]; exact hw⟩

/-- Each fixed even period separately has the same sharp threshold. -/
theorem fixed_period_exact_threshold (he : Even N) (hρ : 0<ρ) :
    (∀ X : Positions N ρ, energy (uniform N) 2 1 ρ≤energy (X.toCell hρ) 2 1 ρ) ↔
    28*zetaThree/Real.pi^4≤ρ := by
  constructor
  · intro h
    by_contra! hd
    obtain ⟨X,e,u,hX,hU,hlt⟩ := positions_below he hρ hd
    have heq := tendsto_nhds_unique hX (X.cutoff_limit hρ (by norm_num) zero_lt_one)
    have huq := tendsto_nhds_unique hU ((Positions.equidistant he hρ).cutoff_limit hρ (by norm_num) zero_lt_one)
    rw [Positions.equidistant_cell] at huq
    rw [heq,huq] at hlt
    exact (not_le_of_gt hlt) (h X)
  · intro h X
    exact (unique_cell (X.toCell hρ) hρ h).1

end CoulombChain.GlobalPairs
