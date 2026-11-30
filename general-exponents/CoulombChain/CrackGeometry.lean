import CoulombChain.Bulk

/-! A periodic cell with all of the excess length assigned to a single gap. -/
noncomputable section
open Finset Real Filter
open scoped Topology
namespace CoulombChain.Fracture
variable {N : ℕ} [NeZero N] {ρ σ : ℝ}

def extra (N : ℕ) (ρ σ : ℝ) : ℝ := (N:ℝ)/ρ-(N:ℝ)/σ

theorem extra_nonneg (N : ℕ) (hr : 0<ρ) (h : ρ≤σ) : 0≤extra N ρ σ :=
  sub_nonneg.mpr (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hr h)

def singleGap (he : Even N) (hr : 0<ρ) (h : ρ≤σ) : Positions N ρ where
  x i := (i:ℝ)/σ+((i/(N:ℤ):ℤ):ℝ)*extra N ρ σ
  origin := by simp
  ordered i := by
    have npos : (0:ℤ)<N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have divs := Int.ediv_le_ediv npos (show (i : ℤ) ≤ i + 1 by omega)
    have hc : ((i/(N:ℤ):ℤ):ℝ) ≤ (((i+1)/(N:ℤ):ℤ):ℝ) := by exact_mod_cast divs
    have t := mul_le_mul_of_nonneg_right hc (extra_nonneg N hr h)
    have u := div_lt_div_of_pos_right (show (i:ℝ) < (i:ℝ) + 1 by linarith) (hr.trans_le h)
    push_cast
    linarith only [t,u]
  period i := by
    have hn : (N:ℤ)≠0 := by exact_mod_cast NeZero.ne N
    have step : (i+(N:ℤ))/(N:ℤ)=i/(N:ℤ)+1 := by
      simpa only [one_mul] using Int.add_mul_ediv_right i 1 hn
    rw [step]
    push_cast
    unfold extra
    ring
  even_period := he

theorem distance (he : Even N) (hr : 0<ρ) (h : ρ≤σ) (j k : ℕ) (hj : j<N) :
    (singleGap he hr h).x ((j:ℤ)+(k:ℤ))-(singleGap he hr h).x j =
      (k:ℝ)/σ+(((j+k)/N:ℕ):ℝ)*extra N ρ σ := by
  have e1 : ((j:ℤ)+(k:ℤ))/(N:ℤ)=(((j+k)/N:ℕ):ℤ) := by rw [←Nat.cast_add,Int.natCast_ediv]
  have e0 : (j:ℤ)/(N:ℤ)=0 := by rw [←Int.natCast_ediv,Nat.div_eq_of_lt hj]; rfl
  simp only [singleGap,e1,e0,Int.cast_add,Int.cast_natCast,Int.cast_zero,zero_mul,add_zero]
  ring

theorem core_shell_upper (he : Even N) (hr : 0<ρ) (h : ρ≤σ) {p : ℝ} (hp : 0≤p)
    (k : ℕ) (hk : 0<k) :
    avgShell (singleGap he hr h) p k ≤ avgShell (Positions.equidistant he (hr.trans_le h)) p k := by
  unfold avgShell Positions.shell
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro i _
  rw [distance he hr h _ _ (ZMod.val_lt i)]
  have eu : (Positions.equidistant he (hr.trans_le h)).x ((i.val:ℤ)+(k:ℤ))-
      (Positions.equidistant he (hr.trans_le h)).x i.val = (k:ℝ)/σ := by
    simp only [Positions.equidistant,Int.cast_add,Int.cast_natCast]
    ring
  rw [eu]
  apply invPow_antitone hp (div_pos (by exact_mod_cast hk) (hr.trans_le h))
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (extra_nonneg N hr h))

def lossShell (N : ℕ) (σ H : ℝ) (k : ℕ) : ℝ := (σ/N)*(σ*H)/((k:ℝ)+σ*H)

omit [NeZero N] in
theorem loss_nonneg (σ H : ℝ) (hs : 0<σ) (hh : 0≤H) (j : ℕ) : 0≤lossShell N σ H j := by
  unfold lossShell
  positivity

omit [NeZero N] in
theorem loss_mono (σ H : ℝ) (hs : 0<σ) (hh : 0≤H) (j : ℕ) (hj : 0<j) :
    lossShell N σ H (j+1)≤lossShell N σ H j := by
  unfold lossShell
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  push_cast
  linarith

omit [NeZero N] in
theorem loss_one (σ H : ℝ) (hs : 0<σ) (hh : 0≤H) : lossShell N σ H 1 ≤ σ/N := by
  unfold lossShell
  rw [Nat.cast_one,div_le_iff₀ (by positivity)]
  have n : 0≤σ/(N:ℝ) := by positivity
  linarith only [n]

theorem first_shell (he : Even N) (hr : 0<ρ) (h : ρ≤σ) {k : ℕ} (hk : 0<k) (hlt : k≤N) :
    avgShell (singleGap he hr h) 1 k=σ/(k:ℝ)-lossShell N σ (extra N ρ σ) k := by
  let X := singleGap he hr h
  let H := extra N ρ σ
  let f := fun j : ℕ => invPow 1 (X.x ((j:ℤ)+(k:ℤ))-X.x j)
  have hs := hr.trans_le h
  have hH := extra_nonneg N hr h
  have hn : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hkr : 0<(k:ℝ) := by exact_mod_cast hk
  have f1 (j : ℕ) (hj : j<N-k) : f j=σ/(k:ℝ) := by
    have hu : (j+k)/N=0 := Nat.div_eq_of_lt (by omega)
    dsimp only [f,X]
    rw [distance he hr h _ _ (by omega),hu]
    simp [invPow,Real.rpow_neg_one,div_eq_mul_inv]
  have f2 (j : ℕ) (hj : j<k) : f (N-k+j)=1/((k:ℝ)/σ+H) := by
    have hu : (N-k+j+k)/N=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    dsimp only [f,X]
    rw [distance he hr h _ _ (by omega),hu]
    simp [H,invPow,Real.rpow_neg_one]
  have sumEq : (∑ j ∈ range N,f j)=(N-k:ℕ)*(σ/(k:ℝ))+(k:ℝ)*(1/((k:ℝ)/σ+H)) := by
    calc
      _ = (∑ j ∈ range (N-k),f j)+∑ j ∈ range k,f (N-k+j) := by
        simpa only [Nat.sub_add_cancel hlt] using sum_range_add f (N-k) k
      _ = _ := by
        rw [sum_congr rfl (fun j hj => f1 j (mem_range.mp hj)),
          sum_congr rfl (fun j hj => f2 j (mem_range.mp hj))]
        simp
  change (∑ i : ZMod N,f i.val)/(N:ℝ)=_
  rw [Positions.sum_over_val f,sumEq,Nat.cast_sub hlt]
  have hpos : 0<(k:ℝ)/σ+H := by dsimp only [H]; positivity
  have hpos' : 0<(k:ℝ)+σ*H := by dsimp only [H]; positivity
  change _=σ/(k:ℝ)-lossShell N σ H k
  unfold lossShell
  field_simp
  ring

end CoulombChain.Fracture
