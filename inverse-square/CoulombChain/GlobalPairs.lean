import CoulombChain.FourThreshold

/-! Global coercivity for all periods using an exact identity for two adjacent
intervals of the same number of gaps. -/
noncomputable section
open Finset Real Filter
open scoped Topology
namespace CoulombChain.GlobalPairs
variable {N : ℕ} [NeZero N]

theorem ip_one (x : ℝ) : invPow 1 x = 1/x := by simp [invPow,Real.rpow_neg_one]
theorem ip_two {x : ℝ} (hx : 0 < x) : invPow 2 x = 1/x^2 := by
  simp [invPow,Real.rpow_neg hx.le]

/-- The residual vanishes precisely at equal unit intervals. -/
def pairSquare (a b : ℝ) : ℝ :=
  ((1/a+1/b)/2-1)^2 + ((1/a+1/b)/2-1/(a+b)-1/2)^2

theorem pair_identity {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (1/a^2+1/b^2)/2 + 1/(a+b)^2 + 1/(a+b) -
       3*((1/a+1/b)/2)+5/4 = pairSquare a b := by
  unfold pairSquare
  field_simp [ha.ne',hb.ne',(add_pos ha hb).ne']
  ring

private theorem pair_zero {a b : ℝ} (ha : 0<a) (hb : 0<b) (h : pairSquare a b=0) :
    a=1 ∧ b=1 := by
  unfold pairSquare at h
  have p : (1/a+1/b)/2-1=0 := by
    nlinarith only [h,sq_nonneg ((1/a+1/b)/2-1/(a+b)-1/2)]
  have q : (1/a+1/b)/2-1/(a+b)-1/2=0 := by
    nlinarith only [h,sq_nonneg ((1/a+1/b)/2-1)]
  have invsum : 1/(a+b)=1/2 := by linarith only [p,q]
  have both : a+b=2 := by
    have e := (div_eq_div_iff (add_pos ha hb).ne' (by norm_num : (2:ℝ) ≠ 0)).mp invsum
    linarith only [e]
  have ab : a*b=1 := by
    have pr : 1/a+1/b=2 := by linarith only [p]
    field_simp [ha.ne',hb.ne'] at pr
    linarith only [pr,both]
  have eq : a=b := by nlinarith only [ab,congrArg (fun t : ℝ => t^2) both,sq_nonneg (a-b)]
  constructor <;> linarith only [eq,both]

private theorem span_twice (c : Cell N) (i : ZMod N) (k : ℕ) :
    span c i (2*k) = span c i k + span c (i+(k:ZMod N)) k := by
  rw [two_mul]
  unfold span
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro j _
  push_cast
  rw [add_assoc]

def P (c : Cell N) (k : ℕ) : ℝ := deficit c 2 k
def D (c : Cell N) (k : ℕ) : ℝ := deficit c 1 k
def B (c : Cell N) (k : ℕ) : ℝ := 1/(k:ℝ)*D c k
def H (c : Cell N) (k : ℕ) : ℝ := 1/(k:ℝ)*D c (2*k)

theorem shell_identity (c : Cell N) (k : ℕ) (hk : 0<k) :
    P c k+P c (2*k)+H c k-3*B c k =
       (1/(k:ℝ)^2)*∑ i, pairSquare (span c i k/k) (span c (i+(k:ZMod N)) k/k) := by
  have kr : 0 < (k:ℝ) := by exact_mod_cast hk
  have hr : 0 < ((2*k:ℕ):ℝ) := by positivity
  let f := fun i : ZMod N => 1/(span c i k)^2
  let g := fun i : ZMod N => 1/(span c i k)
  let ff := fun i : ZMod N => 1/(span c i (2*k))^2
  let gg := fun i : ZMod N => 1/(span c i (2*k))
  have point (i : ZMod N) :
      (f i+ f (i+(k:ZMod N)))/2 + ff i + gg i/k -
        3*((g i+g (i+(k:ZMod N)))/2)/k+5/(4*(k:ℝ)^2) =
         (1/(k:ℝ)^2)*pairSquare (span c i k/k) (span c (i+(k:ZMod N)) k/k) := by
    have ha := span_pos c i hk
    have hb := span_pos c (i+(k:ZMod N)) hk
    rw [← pair_identity (div_pos ha kr) (div_pos hb kr)]
    simp only [f,g,ff,gg,span_twice]
    rw [← add_div]
    field_simp [ha.ne',hb.ne',(add_pos ha hb).ne',kr.ne']
    ring
  have hs := sum_congr (show (univ : Finset (ZMod N)) = univ from rfl) (fun i _ => point i)
  simp only [div_eq_mul_inv,sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum,
    sum_shift f k,sum_shift g k,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at hs
  simp only [P,D,H,B,deficit,shell,ip_one,ip_two kr,ip_two hr,
    Nat.cast_mul,Nat.cast_ofNat,ip_two (span_pos c _ hk),ip_two (span_pos c _ (show 0<2*k by omega))]
  rw [ip_two (show 0 < 2*(k:ℝ) by positivity)]
  dsimp only [f,g,ff,gg] at hs
  simp only [div_eq_mul_inv,mul_pow,mul_inv_rev] at hs ⊢
  simp only [← inv_pow] at hs ⊢
  linarith only [hs]

private theorem shell_le (c : Cell N) (k : ℕ) (hk : 0<k) :
    3*B c k-H c k ≤ P c k+P c (2*k) := by
  have h := shell_identity c k hk
  have hp (a b : ℝ) : 0≤pairSquare a b := by unfold pairSquare; positivity
  have hz := mul_nonneg (by positivity : 0 ≤ 1/(k:ℝ)^2)
    (sum_nonneg (s := (univ : Finset (ZMod N))) (fun i _ => hp (span c i k/k) (span c (i+(k:ZMod N)) k/k)))
  linarith only [h,hz]

private theorem shell_one_lt (c : Cell N) (hc : c ≠ uniform N) :
    3*B c 1-H c 1 < P c 1+P c (2*1) := by
  obtain ⟨i,hi⟩ := gap_ne_one_of_ne_uniform hc
  have hp (a b : ℝ) : 0≤pairSquare a b := by unfold pairSquare; positivity
  have hs := shell_identity c 1 (by decide)
  simp only [Nat.cast_one,one_pow,div_one,one_mul,span_one] at hs
  have hpos : 0<pairSquare (c.gap i) (c.gap (i+1)) := by
    apply lt_of_le_of_ne (hp _ _)
    intro he
    exact hi (pair_zero (c.gap_pos _) (c.gap_pos _) he.symm).1
  have ht := single_le_sum (s := (univ : Finset (ZMod N)))
    (f := fun j => pairSquare (c.gap j) (c.gap (j+1))) (fun j _ => hp _ _) (mem_univ i)
  linarith only [hs,ht,hpos]

def odd (m : ℕ) := 2*m+1
def tail (m : ℕ) := 2*m+3
def evenBefore (m : ℕ) := 2*m+2
theorem odd_pos (m : ℕ) : 0 < odd m := by unfold odd; omega
theorem tail_pos (m : ℕ) : 0 < tail m := by unfold tail; omega
theorem even_pos (m : ℕ) : 0 < evenBefore m := by unfold evenBefore; omega

theorem Pnon (c : Cell N) {k : ℕ} (hk : 0<k) : 0≤P c k := deficit_nonneg c (by norm_num) hk
theorem Dnon (c : Cell N) {k : ℕ} (hk : 0<k) : 0≤D c k := deficit_nonneg c (by norm_num) hk
theorem Psum (c : Cell N) : HasSum (fun n : ℕ => P c (n+1)) (core c 2-core (uniform N) 2) := by
  simpa only [P,deficit,uniform_shell,core] using
    (core_summable c (by norm_num : (1:ℝ)<2)).hasSum.sub
      (core_summable (uniform N) (by norm_num : (1:ℝ)<2)).hasSum

theorem Bsum (c : Cell N) : Summable (B c) := by
  apply (summable_nat_add_iff (f:=B c) 1).mp
  have upper (n : ℕ) : B c (n+1) ≤ weight 1 (n+1)*D c 1 := by
    have h := scaledDeficit_le_first c (s:=1) (by norm_num) n
    have h' := mul_le_mul_of_nonneg_left h
      (show 0 ≤ invPow 1 ((n+1:ℕ):ℝ)/((n+1:ℕ):ℝ) by exact div_nonneg (invPow_pos _ (by positivity)).le (by positivity))
    rw [B,D,deficit_eq_scaled c 1 (Nat.succ_pos n)]
    simp only [weight,D,div_eq_mul_inv] at h' ⊢
    linarith only [h']
  have hsq := (summable_nat_add_iff (f:= fun n : ℕ => (1:ℝ)/(n:ℝ)^2) 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))
  have hw : Summable (fun n : ℕ => weight 1 (n+1)) := by
    apply hsq.congr
    intro n
    simp [weight,ip_one,pow_two,div_eq_mul_inv,mul_inv_rev]
  exact Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (Dnon c (Nat.succ_pos n)))
    upper (hw.mul_right _)

theorem Os_inj : Function.Injective odd := by intro n m h; unfold odd at h; omega
theorem tw_inj : Function.Injective (fun n : ℕ => 2*n) := by intro n m h; change 2*n=2*m at h; omega
theorem tail_inj : Function.Injective tail := by intro n m h; unfold tail at h; omega

theorem hsubsum (c : Cell N) : Summable (fun m : ℕ => H c (odd m)) := by
  have h := ((Bsum c).comp_injective (tw_inj.comp Os_inj)).mul_left (2:ℝ)
  apply h.congr
  intro m
  have hp : (0:ℝ)<odd m := by exact_mod_cast odd_pos m
  change 2*B c (2*odd m) = H c (odd m)
  simp only [B,H,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

private theorem core_budget (c : Cell N) (hc : c≠uniform N) :
    3*(∑' m, B c (odd m))-(∑' m, H c (odd m)) < core c 2-core (uniform N) 2 := by
  let g := fun n : ℕ => P c (n+1)
  have hg := (Psum c).summable
  have hn (n : ℕ) : 0 ≤ g n := Pnon c (Nat.succ_pos n)
  have ho : Summable (fun m : ℕ => g (2*m)) := hg.comp_injective tw_inj
  have he : Summable (fun m : ℕ => g (2*m+1)) := hg.comp_injective Os_inj
  have hsub : (∑' m : ℕ, g (2*(2*m)+1)) ≤ ∑' m : ℕ, g (2*m+1) :=
    Summable.tsum_le_tsum_of_inj (fun m : ℕ => 2*m) tw_inj (fun i _ => hn _)
      (fun m => le_rfl) (he.comp_injective tw_inj) he
  have htot := (HasSum.even_add_odd ho.hasSum he.hasSum).unique (Psum c)
  have h1 : Summable (fun m => P c (odd m)) := ho
  have heq (m : ℕ) : g (2*(2*m)+1)=P c (2*odd m) := by
    dsimp only [g,odd]
    congr 1
  have h2 : Summable (fun m => P c (2*odd m)) := (he.comp_injective tw_inj).congr heq
  have hbu : Summable (fun m => B c (odd m)) := (Bsum c).comp_injective Os_inj
  have hhu := hsubsum c
  let X := fun m => 3*B c (odd m)-H c (odd m)
  let Y := fun m => P c (odd m)+P c (2*odd m)
  have hx : Summable X := (hbu.mul_left (3:ℝ)).sub hhu
  have hy : Summable Y := h1.add h2
  have ht : ∑' m, X m < ∑' m,Y m :=
    Summable.tsum_lt_tsum (i:=0) (fun m => shell_le c (odd m) (odd_pos m)) (shell_one_lt c hc) hx hy
  dsimp only [X,Y] at ht
  rw [(hbu.mul_left (3:ℝ)).tsum_sub hhu,hbu.tsum_mul_left,h1.tsum_add h2] at ht
  simp only [heq] at hsub
  change (∑' m, P c (odd m))+(∑' m, g (2*m+1))=core c 2-core (uniform N) 2 at htot
  linarith only [ht,hsub,htot]

def localSquares (c : Cell N) : ℝ := ∑ i, pairSquare (c.gap i) (c.gap (i+1))

theorem core_with_residual (c : Cell N) :
    3*(∑' m, B c (odd m))-(∑' m, H c (odd m))+localSquares c ≤ core c 2-core (uniform N) 2 := by
  let g := fun n : ℕ => P c (n+1)
  have hg := (Psum c).summable
  have hn (n : ℕ) : 0 ≤ g n := Pnon c (Nat.succ_pos n)
  have ho : Summable (fun m : ℕ => g (2*m)) := hg.comp_injective tw_inj
  have he : Summable (fun m : ℕ => g (2*m+1)) := hg.comp_injective Os_inj
  have hsub : (∑' m : ℕ, g (2*(2*m)+1)) ≤ ∑' m : ℕ, g (2*m+1) :=
    Summable.tsum_le_tsum_of_inj (fun m : ℕ => 2*m) tw_inj (fun i _ => hn _)
      (fun m => le_rfl) (he.comp_injective tw_inj) he
  have htot := (HasSum.even_add_odd ho.hasSum he.hasSum).unique (Psum c)
  have h1 : Summable (fun m => P c (odd m)) := ho
  have heq (m : ℕ) : g (2*(2*m)+1)=P c (2*odd m) := by
    dsimp only [g,odd]
    congr 1
  have h2 : Summable (fun m => P c (2*odd m)) := (he.comp_injective tw_inj).congr heq
  have hbu : Summable (fun m => B c (odd m)) := (Bsum c).comp_injective Os_inj
  have hhu := hsubsum c
  let X := fun m => 3*B c (odd m)-H c (odd m)
  let Y := fun m => P c (odd m)+P c (2*odd m)
  have hx : Summable X := (hbu.mul_left (3:ℝ)).sub hhu
  have hy : Summable Y := h1.add h2
  have hstep (m : ℕ) : X (m+1)≤Y (m+1) := shell_le c _ (odd_pos _)
  have ht1 := ((summable_nat_add_iff 1).mpr hx).tsum_le_tsum hstep ((summable_nat_add_iff 1).mpr hy)
  have hxsplit := hx.sum_add_tsum_nat_add 1
  have hysplit := hy.sum_add_tsum_nat_add 1
  simp only [sum_range_one] at hxsplit hysplit
  have h0 : Y 0-X 0=localSquares c := by
    have ht := shell_identity c 1 (by decide)
    simp only [Nat.cast_one,one_pow,div_one,one_mul,span_one] at ht
    change P c 1+P c (2*1)-(3*B c 1-H c 1)=_
    unfold localSquares
    linarith only [ht]
  have ht : (∑' m,X m)+localSquares c≤∑' m,Y m := by linarith only [hxsplit,hysplit,h0,ht1]
  dsimp only [X,Y] at ht
  rw [(hbu.mul_left (3:ℝ)).tsum_sub hhu,hbu.tsum_mul_left,h1.tsum_add h2] at ht
  simp only [heq] at hsub
  change (∑' m, P c (odd m))+(∑' m, g (2*m+1))=core c 2-core (uniform N) 2 at htot
  linarith only [ht,hsub,htot]

private def deposit (c : Cell N) (m : ℕ) : ℝ := (3/(tail m:ℝ))*D c (evenBefore m)

private theorem deposit_sum (c : Cell N) : Summable (deposit c) := by
  have hinj : Function.Injective evenBefore := by intro n m h; unfold evenBefore at h; omega
  have hb := ((Bsum c).comp_injective hinj).mul_left (3:ℝ)
  have hn (m : ℕ) : 0 ≤ deposit c m := mul_nonneg
    (div_nonneg (by norm_num) (by exact_mod_cast (tail_pos m).le)) (Dnon c (even_pos m))
  apply Summable.of_nonneg_of_le hn _ hb
  intro m
  have hr : (0:ℝ)<evenBefore m := by exact_mod_cast even_pos m
  have he : (evenBefore m:ℝ) ≤ tail m := by exact_mod_cast (by unfold evenBefore tail; omega : evenBefore m ≤ tail m)
  have hp := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hr he) (Dnon c (even_pos m))
  change (3/(tail m:ℝ))*D c (evenBefore m) ≤ 3*B c (evenBefore m)
  simp only [B,div_eq_mul_inv] at hp ⊢
  linarith only [hp]

private theorem deposit_covers (c : Cell N) :
    (∑' m, H c (odd m)) ≤ ∑' m, deposit c m := by
  apply Summable.tsum_le_tsum_of_inj (fun m : ℕ => 2*m) tw_inj _
    _ (hsubsum c) (deposit_sum c)
  · intro i _
    exact mul_nonneg (div_nonneg (by norm_num) (by exact_mod_cast (tail_pos i).le)) (Dnon c (even_pos i))
  · intro m
    have ho : (0:ℝ)<odd m := by exact_mod_cast odd_pos m
    have ht : (0:ℝ)<tail (2*m) := by exact_mod_cast tail_pos _
    have h : (1:ℝ)/(odd m:ℝ) ≤ 3/(tail (2*m):ℝ) := by
      apply (div_le_div_iff₀ ho ht).mpr
      simp only [odd,tail,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
      linarith only [Nat.cast_nonneg (α:=ℝ) m]
    have he : evenBefore (2*m)=2*odd m := by unfold evenBefore odd; omega
    simpa only [H,deposit,he] using mul_le_mul_of_nonneg_right h (Dnon c (Nat.mul_pos (by decide : 0<2) (odd_pos m)))

private theorem htail (s : ℝ) (hs : 0<s) : Summable (fun m => weight s (tail m)) := by
  have he (m : ℕ) : 2*(m+1)+1=tail m := by unfold tail; omega
  simpa only [he] using
    (summable_nat_add_iff (f := fun m : ℕ => weight s (2*m+1)) 1).mpr (odd_weight_summable hs)

private theorem charge_bound (c : Cell N) {u : ℝ} (hu : 0<u) (hu1 : u≤1) :
    (3*u*oddConstant 2-oddConstant 1)*D c 1 ≤
      ionic c 1-ionic (uniform N) 1 + u*(3*(∑' m,B c (odd m))-(∑' m,H c (odd m))) := by
  let Q := fun m => pairShell c 1 m-pairShell (uniform N) 1 m
  let T := fun m => weight 1 (tail m)-3*u*weight 2 (tail m)
  have hb : Summable (fun m => B c (tail m)) := (Bsum c).comp_injective tail_inj
  have hp := pair_summable c (by norm_num : (0:ℝ)≤1)
  have hpU := pair_summable (uniform N) (by norm_num : (0:ℝ)≤1)
  have hq : Summable Q := hp.sub hpU
  have hw := htail 1 (by norm_num)
  have hw' := htail 2 (by norm_num)
  have ht : Summable T := hw.sub (hw'.mul_left (3*u))
  have hpair (m : ℕ) : u*deposit c m-T m*D c 1 ≤ Q m+3*u*B c (tail m) := by
    have he : tail m=evenBefore m+1 := by unfold tail evenBefore; omega
    have ha := adjacent_shell_bound c (s:=1) (by norm_num) (even_pos m)
    rw [←he] at ha
    change D c (tail m) ≤ D c (evenBefore m)+weight 1 (tail m)*D c 1 at ha
    have den : (0:ℝ)<tail m := by exact_mod_cast tail_pos m
    have h3 : (3:ℝ)≤tail m := by exact_mod_cast (by unfold tail; omega : 3≤tail m)
    have hβ : 0≤1-3*u/(tail m:ℝ) := sub_nonneg.mpr ((div_le_one den).mpr (by linarith))
    have hh := mul_le_mul_of_nonneg_left ha hβ
    have HQ : Q m=D c (evenBefore m)-D c (tail m) := by
      simp only [Q,pairShell,uniform_shell,D,deficit,tail,evenBefore]
      ring
    have W : (1/(tail m:ℝ))*weight 1 (tail m)=weight 2 (tail m) := by
      simp only [weight,ip_one,ip_two den,div_eq_mul_inv,←inv_pow]; ring
    have hW := congrArg (fun v : ℝ => 3*u*v*D c 1) W
    rw [HQ]
    simp only [T,B,deposit,div_eq_mul_inv] at hh hW ⊢
    linarith only [hh,hW]
  have hsum := ((deposit_sum c).mul_left u |>.sub (ht.mul_right (D c 1))).tsum_le_tsum hpair
    (hq.add (hb.mul_left (3*u)))
  rw [((deposit_sum c).mul_left u).tsum_sub (ht.mul_right (D c 1)),(deposit_sum c).tsum_mul_left,
    ht.tsum_mul_right,hq.tsum_add (hb.mul_left (3*u)),hb.tsum_mul_left] at hsum
  have hT : (∑' m,T m)=(oddConstant 1-1)-3*u*(oddConstant 2-1) := by
    dsimp only [T]
    rw [hw.tsum_sub (hw'.mul_left (3*u)),hw'.tsum_mul_left]
    have w1 := oddConstant_split (q:=1) (by norm_num)
    have w2 := oddConstant_split (q:=2) (by norm_num)
    change 1+(∑' m,weight 1 (tail m))=oddConstant 1 at w1
    change 1+(∑' m,weight 2 (tail m))=oddConstant 2 at w2
    rw [←w1,←w2]
    ring
  have hbO : Summable (fun m => B c (odd m)) := (Bsum c).comp_injective Os_inj
  have ho : D c 1+(∑' m,B c (tail m))=∑' m,B c (odd m) := by
    have he (m : ℕ) : odd (m+1)=tail m := by unfold odd tail; omega
    simpa only [sum_range_one,he,show odd 0=1 by rfl,B,Nat.cast_one,div_one,one_mul] using hbO.sum_add_tsum_nat_add 1
  have hQi : ionic c 1-ionic (uniform N) 1= -D c 1+∑' m,Q m := by
    dsimp only [Q]
    rw [hp.tsum_sub hpU]
    simp only [ionic,D,deficit,uniform_shell,Nat.cast_one,invPow_one,mul_one]
    ring
  have hc := mul_le_mul_of_nonneg_left (deposit_covers c) hu.le
  rw [hT] at hsum
  rw [hQi,←ho]
  linarith only [hsum,hc]

def preliminary : ℝ := oddConstant 1/(3*oddConstant 2)

private theorem prelim_props : 0 < preliminary ∧ preliminary ≤ 1 := by
  have h := oddConstant_pos (q:=2) (by norm_num)
  have h1 : 1≤oddConstant 2 := by
    rw [←oddConstant_split (q:=2) (by norm_num)]
    exact le_add_of_nonneg_right (tsum_nonneg (fun m => div_nonneg (invPow_pos _ (by positivity)).le (by positivity)))
  have h2 : oddConstant 1≤2 := by
    rw [oddConstant_one]
    nlinarith only [mul_nonneg (sub_nonneg.mpr Real.pi_le_four) (show 0≤4+Real.pi by positivity)]
  exact ⟨div_pos (oddConstant_pos zero_lt_one) (by positivity), (div_le_one (by positivity)).mpr (by linarith)⟩

theorem final_energy (c : Cell N) {u ρ : ℝ} (hρ : 0<ρ) (hle : u≤ρ)
    (hq : 0 < ionic c 1-ionic (uniform N) 1+u*(core c 2-core (uniform N) 2)) :
    energy (uniform N) 2 1 ρ < energy c 2 1 ρ := by
  have hp := (Psum c).nonneg (fun n => Pnon c (Nat.succ_pos n))
  have hb := mul_le_mul_of_nonneg_right hle hp
  have h := mul_pos hρ (hq.trans_le (add_le_add_left hb _))
  have hN : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  unfold energy
  apply mul_lt_mul_of_pos_left _ (div_pos (by norm_num) hN)
  simp only [Real.rpow_two,Real.rpow_one]
  linarith only [h]

theorem prelim_cell (c : Cell N) {ρ : ℝ} (hρ : 0<ρ) (hle : preliminary≤ρ)
    (hc : c≠uniform N) : energy (uniform N) 2 1 ρ < energy c 2 1 ρ := by
  have hu := prelim_props
  have hb := charge_bound c hu.1 hu.2
  have hp := mul_lt_mul_of_pos_left (core_budget c hc) hu.1
  have hval : 3*preliminary*oddConstant 2=oddConstant 1 := by
    unfold preliminary
    field_simp [(oddConstant_pos (q:=2) (by norm_num)).ne']
    ring
  rw [hval,sub_self,zero_mul] at hb
  exact final_energy c hρ hle (hb.trans_lt (add_lt_add_left hp _))

theorem prelim_positions {ρ : ℝ} (X : Positions N ρ) (hρ : 0<ρ)
    (h : Real.pi^2/(21*zetaThree) ≤ ρ) :
    ∃ e u : ℝ, Tendsto (X.cutoff 2 1) atTop (𝓝 e) ∧
      Tendsto ((Positions.equidistant X.even_period hρ).cutoff 2 1) atTop (𝓝 u) ∧
      u≤e ∧ (e=u ↔ ∀ i : ℤ, X.x i=(i:ℝ)/ρ) := by
  have hle : preliminary≤ρ := by
    rw [preliminary,oddConstant_one,oddConstant_two]
    convert h using 1
    ring
  have hh (c : Cell N) : energy (uniform N) 2 1 ρ ≤ energy c 2 1 ρ ∧
      (energy c 2 1 ρ=energy (uniform N) 2 1 ρ ↔ c=uniform N) := by
    by_cases hc : c=uniform N
    · simp [hc]
    · have hlt := prelim_cell c hρ hle hc
      exact ⟨hlt.le,⟨fun e => (hlt.ne' e).elim,fun e => (hc e).elim⟩⟩
  exact ⟨_,_,X.cutoff_limit hρ (by norm_num) zero_lt_one,by
    simpa only [Positions.equidistant_cell] using
      (Positions.equidistant X.even_period hρ).cutoff_limit hρ (by norm_num : (1:ℝ)<2) zero_lt_one,
    (hh _).1,(hh _).2.trans (X.cell_uniform_iff hρ)⟩

end CoulombChain.GlobalPairs
