import CoulombChain.FourImages

/-! Exact correspondence between four-shell image sums and the original
integer-neighbour cutoff; self-image terms are retained here. -/
noncomputable section
open Finset Real Filter
open scoped Topology
namespace CoulombChain.Four

private theorem enum (f : ZMod 4 → ℝ) : ∑ i, f i = f 0+f 1+f 2+f 3 :=
  Fin.sum_univ_four f

private theorem cycle (c : Cell 4) (i : ZMod 4) :
    c.gap i+c.gap (i+1)+c.gap (i+2)+c.gap (i+3)=4 := by
  have h := (Equiv.sum_comp (Equiv.addLeft i) c.gap).trans c.sum_gap
  rw [enum] at h
  simpa using h

private theorem span_add4 (c : Cell 4) (i : ZMod 4) (k : ℕ) :
    span c i (k+4) = span c i k+4 := by
  change span c i (k+1+1+1+1) = _
  simp only [span_succ,Nat.cast_add,Nat.cast_one]
  have h := cycle c (i+(k:ZMod 4))
  convert congrArg (fun t => span c i k+t) h using 1
  push_cast
  abel_nf

private theorem span_block (c : Cell 4) (i : ZMod 4) (m j : ℕ) :
    span c i (4*m+j) = 4*m+span c i j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 4*(m+1)+j=(4*m+j)+4 by omega,span_add4,ih]
    push_cast
    ring

def atom (c : Cell 4) (ρ : ℝ) (k : ℕ) : ℝ :=
  ∑ i, v ρ ((-1:ℝ)^k) (span c i k)

private theorem atom_shell (c : Cell 4) (ρ : ℝ) (k : ℕ) (hk : 0 < k) :
    ρ*atom c ρ k = ρ^2*shell c 2 k + ρ*((-1:ℝ)^k*shell c 1 k) := by
  simp only [atom,shell,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hp := span_pos c i hk
  simp only [v,invPow,Real.rpow_neg hp.le,Real.rpow_two,Real.rpow_one,div_eq_mul_inv]
  ring

private theorem cutoff_atoms (c : Cell 4) (ρ : ℝ) (n : ℕ) :
    energyCutoff c 2 1 ρ n = (ρ/2)*∑ j ∈ range n, atom c ρ (j+1) := by
  unfold energyCutoff
  simp only [Real.rpow_two,Real.rpow_one]
  simp_rw [← atom_shell c ρ _ (Nat.succ_pos _)]
  rw [← mul_sum]
  norm_num
  ring

def selfImages (M : ℕ) (ρ : ℝ) : ℝ := ∑ m ∈ range M, 4*v ρ 1 (4*m+4)

private theorem block (c : Cell 4) {ρ d x y : ℝ}
    (h0 : c.gap 0=1+d+x) (h1 : c.gap 1=1-d+y)
    (h2 : c.gap 2=1+d-x) (h3 : c.gap 3=1-d-y) (m : ℕ) :
    atom c ρ (4*m+1)+atom c ρ (4*m+2)+atom c ρ (4*m+3)+atom c ρ (4*m+4) =
       (imageEnergy (m+1) ρ (1+d) (1-d) x y+selfImages (m+1) ρ) -
       (imageEnergy m ρ (1+d) (1-d) x y+selfImages m ρ) := by
  have sgn (j : ℕ) : (-1:ℝ)^(4*m+j)=(-1:ℝ)^j := by rw [pow_add,pow_mul]; norm_num
  have s4 (i : ZMod 4) : span c i 4 = 4 := by
    have h := span_add4 c i 0
    simpa [span] using h
  simp only [atom,enum,span_block,sgn,s4]
  simp only [show (2:ℕ)=1+1 from rfl, show (3:ℕ)=1+1+1 from rfl,span_succ,
    span_one,Nat.cast_one,Nat.cast_add] -- expand the three short spans
  simp only [imageEnergy,images,selfImages,sum_range_succ]
  norm_num only [Nat.reduceAdd,even_two,Even.neg_pow,one_pow,pow_one]
  simp only [show (0:ZMod 4)+1=1 by decide,show (1:ZMod 4)+1=2 by decide,
    show (2:ZMod 4)+1=3 by decide,show (3:ZMod 4)+1=0 by decide,
    show (0:ZMod 4)+(1+1)=2 by decide,show (1:ZMod 4)+(1+1)=3 by decide,
    show (2:ZMod 4)+(1+1)=0 by decide,show (3:ZMod 4)+(1+1)=1 by decide,
    h0,h1,h2,h3]
  have hsp (i : ZMod 4) : span c i 0=0 := by simp [span]
  simp only [hsp]
  ring_nf
  simp only [show (4:ZMod 4)=0 by decide,show (5:ZMod 4)=1 by decide,h0,h1]
  ring_nf

theorem cutoff_images (c : Cell 4) {ρ d x y : ℝ}
    (h0 : c.gap 0=1+d+x) (h1 : c.gap 1=1-d+y)
    (h2 : c.gap 2=1+d-x) (h3 : c.gap 3=1-d-y) (M : ℕ) :
    energyCutoff c 2 1 ρ (4*M) =
      (ρ/2)*(imageEnergy M ρ (1+d) (1-d) x y+selfImages M ρ) := by
  rw [cutoff_atoms]
  congr 1
  induction M with
  | zero => simp [imageEnergy,images,selfImages]
  | succ m ih =>
    rw [show 4*(m+1)=4*m+1+1+1+1 by omega]
    simp only [sum_range_succ]
    rw [ih]
    have h := block c (ρ:=ρ) h0 h1 h2 h3 m
    change _ + atom c ρ (4*m+1) + atom c ρ (4*m+2) + atom c ρ (4*m+3) + atom c ρ (4*m+4) = _
    linarith only [h]

theorem gap_parameters (c : Cell 4) : ∃ d x y : ℝ, c.gap 0=1+d+x ∧ c.gap 1=1-d+y ∧
    c.gap 2=1+d-x ∧ c.gap 3=1-d-y := by
  have h := c.sum_gap
  rw [enum] at h
  norm_num at h
  refine ⟨(c.gap 0+c.gap 2)/2-1,(c.gap 0-c.gap 2)/2,(c.gap 1-c.gap 3)/2,?_,?_,?_,?_⟩ <;> linarith

end CoulombChain.Four
