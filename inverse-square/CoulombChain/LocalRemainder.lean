import CoulombChain.GlobalPairs

/-! Local inequalities for sharp global crystallization. All polynomial
identities are checked in the kernel. The four charts cover all positive
pairs up to reflection. -/
noncomputable section
namespace CoulombChain.GlobalPairs

def phi (a : ℝ) : ℝ := (a-1)^4/(a*(1+a)^2)
def meanPhi (a b : ℝ) : ℝ := (phi a+phi b)/2
def contrastCost (a b : ℝ) : ℝ := ((1/a+1/b)/2)*((a-b)/(a+b))^4
def evenCost (a b : ℝ) : ℝ := (a+b-2)^2/(4*(a+b))

private theorem positiveCharts {P : ℝ → ℝ → Prop} (symm : ∀ a b, P a b → P b a)
    (big : ∀ u v : ℝ, 0≤u → 0≤v → P (1+u) (1+u+v))
    (small : ∀ u v : ℝ, 0≤u → 0≤v → P (1/(1+u+v)) (1/(1+u)))
    (crossA : ∀ u v : ℝ, 0≤u → 0≤v → P (1/(1+u)) (1+u+v))
    (crossB : ∀ u v : ℝ, 0≤u → 0≤v → P (1/(1+u+v)) (1+u))
    {a b : ℝ} (ha : 0<a) (hb : 0<b) : P a b := by
  have ordered (a b : ℝ) (ha : 0<a) (hb : 0<b) (hab : a≤b) : P a b := by
    by_cases above : 1≤a
    · have h := big (a-1) (b-a) (by linarith) (by linarith)
      convert h using 1 <;> ring
    by_cases below : b≤1
    · have hu : 0≤1/b-1 := sub_nonneg.mpr ((one_le_div hb).mpr below)
      have hv : 0≤1/a-1/b := sub_nonneg.mpr (one_div_le_one_div_of_le ha hab)
      have h := small _ _ hu hv
      rw [show 1+(1/b-1)+(1/a-1/b)=1/a by ring,show 1+(1/b-1)=1/b by ring] at h
      simpa using h
    have hu : 0≤1/a-1 := sub_nonneg.mpr ((one_le_div ha).mpr (by linarith))
    have hv : 0≤b-1 := by linarith
    by_cases h : 1/a-1≤b-1
    · have g := crossA _ _ hu (sub_nonneg.mpr h)
      rw [show 1+(1/a-1)+(b-1-(1/a-1))=b by ring,show 1+(1/a-1)=1/a by ring] at g
      simpa using g
    · have g := crossB _ _ hv (sub_nonneg.mpr (le_of_not_ge h))
      rw [show 1+(b-1)+(1/a-1-(b-1))=1/a by ring,show 1+(b-1)=b by ring] at g
      simpa using g
  rcases le_total a b with hab|hba
  · exact ordered a b ha hb hab
  · exact symm _ _ (ordered b a hb ha hba)

set_option maxHeartbeats 5000000

private def contrastP (a c b d : ℝ) : ℝ :=
  4 * a^7 * b^3 * d^4
  + 8 * a^7 * b^2 * d^5
  + 4 * a^7 * b * d^6
  + 16 * a^6 * c * b^4 * d^3
  - 8 * a^6 * c * b^3 * d^4
  + 3 * a^6 * c * b^2 * d^5
  - 34 * a^6 * c * b * d^6
  + 3 * a^6 * c * d^7
  + 24 * a^5 * c^2 * b^5 * d^2
  - 64 * a^5 * c^2 * b^4 * d^3
  - 16 * a^5 * c^2 * b^3 * d^4
  + 6 * a^5 * c^2 * b^2 * d^5
  + 4 * a^5 * c^2 * b * d^6
  + 6 * a^5 * c^2 * d^7
  + 16 * a^4 * c^3 * b^6 * d
  - 64 * a^4 * c^3 * b^5 * d^2
  - 46 * a^4 * c^3 * b^4 * d^3
  + 156 * a^4 * c^3 * b^3 * d^4
  - 11 * a^4 * c^3 * b^2 * d^5
  - 2 * a^4 * c^3 * b * d^6
  + 3 * a^4 * c^3 * d^7
  + 4 * a^3 * c^4 * b^7
  - 8 * a^3 * c^4 * b^6 * d
  - 16 * a^3 * c^4 * b^5 * d^2
  + 156 * a^3 * c^4 * b^4 * d^3
  - 56 * a^3 * c^4 * b^3 * d^4
  - 68 * a^3 * c^4 * b^2 * d^5
  + 20 * a^3 * c^4 * b * d^6
  + 8 * a^2 * c^5 * b^7
  + 3 * a^2 * c^5 * b^6 * d
  + 6 * a^2 * c^5 * b^5 * d^2
  - 11 * a^2 * c^5 * b^4 * d^3
  - 68 * a^2 * c^5 * b^3 * d^4
  + 18 * a^2 * c^5 * b^2 * d^5
  + 4 * a * c^6 * b^7
  - 34 * a * c^6 * b^6 * d
  + 4 * a * c^6 * b^5 * d^2
  - 2 * a * c^6 * b^4 * d^3
  + 20 * a * c^6 * b^3 * d^4
  + 3 * c^7 * b^6 * d
  + 6 * c^7 * b^5 * d^2
  + 3 * c^7 * b^4 * d^3

private theorem contrastTransfer {a b c d : ℝ} (hc : 0<c) (hd : 0<d)
    (h : 0≤contrastP a c b d) : 0≤contrastP (a/c) 1 (b/d) 1 := by
  have eq : c^7*d^7*contrastP (a/c) 1 (b/d) 1=contrastP a c b d := by
    unfold contrastP
    field_simp [hc.ne',hd.ne']
    ring
  rw [←eq] at h
  exact nonneg_of_mul_nonneg_right h (by positivity)

private theorem contrast_big (u v : ℝ) (hu : 0≤u) (hv : 0≤v) :
    0≤contrastP (1+u) 1 (1+u+v) 1 := by
  have eq : contrastP (1+u) 1 (1+u+v) 1 =
    0 + (u*(u*(u*(u*(u*(u*(u*(u*(u*(64*u + 320*v + 512) + v*(672*v + 2304) + 1664) + v*(v*(768*v + 4384) + 6656) + 2816) + v*(v*(v*(516*v + 4592) + 11520) + 9856) + 2624) + v*(v*(v*(v*(204*v + 2872) + 11264) + 15648) + 7872) + 1280) + v*(v*(v*(v*(v*(44*v + 1076) + 6679) + 14480) + 11680) + 3200) + 256) + v*(v*(v*(v*(v*(v*(4*v + 224) + 2350) + 7992) + 10240) + 4608) + 512)) + v^2*(v*(v*(v*(v*(20*v + 439) + 2436) + 4936) + 3712) + 768)) + v^3*(v*(v*(v*(32*v + 348) + 1128) + 1376) + 512)) + v^4*(v*(v*(16*v + 92) + 176) + 112)) := by unfold contrastP; ring
  rw [eq]
  positivity

private theorem contrast_small (u v : ℝ) (hu : 0≤u) (hv : 0≤v) :
    0≤contrastP 1 (1+u+v) 1 (1+u) := by
  have eq : contrastP 1 (1+u+v) 1 (1+u) =
    0 + (u*(u*(u*(u*(u*(u*(u*(u*(u*(64*u + 320*v + 512) + v*(672*v + 2304) + 1664) + v*(v*(768*v + 4384) + 6656) + 2816) + v*(v*(v*(515*v + 4592) + 11520) + 9856) + 2624) + v*(v*(v*(v*(201*v + 2862) + 11264) + 15648) + 7872) + 1280) + v*(v*(v*(v*(v*(41*v + 1051) + 6639) + 14480) + 11680) + 3200) + 256) + v*(v*(v*(v*(v*(v*(3*v + 204) + 2270) + 7912) + 10240) + 4608) + 512)) + v^2*(v*(v*(v*(v*(15*v + 391) + 2316) + 4856) + 3712) + 768)) + v^3*(v*(v*(v*(24*v + 300) + 1048) + 1344) + 512)) + v^4*(v*(v*(12*v + 76) + 160) + 112)) := by unfold contrastP; ring
  rw [eq]
  positivity

private theorem contrast_crossA (u v : ℝ) (hu : 0≤u) (hv : 0≤v) :
    0≤contrastP 1 (1+u) (1+u+v) 1 := by
  have eq : contrastP 1 (1+u) (1+u+v) 1 =
    0 + (u*(u*(u*(u*(u*(u*(u*(u*(u*(u*(u*(u*(7*u + 46*v + 71) + v*(129*v + 434) + 320) + v*(v*(200*v + 1137) + 1816) + 832) + v*(v*(v*(185*v + 1660) + 4462) + 4384) + 1344) + v*(v*(v*(v*(102*v + 1465) + 6192) + 10206) + 6608) + 1344) + v*(v*(v*(v*(v*(31*v + 786) + 5268) + 13668) + 14960) + 6272) + 768) + v*(v*(v*(v*(v*(v*(4*v + 239) + 2752) + 11304) + 19876) + 14680) + 3584) + 192) + v*(v*(v*(v*(v*(v*(32*v + 814) + 5676) + 16075) + 20136) + 9984) + 1088)) + v*(v*(v*(v*(v*(v*(104*v + 1562) + 7550) + 15791) + 14640) + 4928) + 128)) + v^2*(v*(v*(v*(v*(176*v + 1819) + 6618) + 10688) + 7552) + 1792)) + v^2*(v*(v*(v*(v*(164*v + 1291) + 3708) + 4712) + 2496) + 384)) + v^3*(v*(v*(v*(80*v + 520) + 1208) + 1168) + 384)) + v^4*(v*(v*(16*v + 92) + 176) + 112)) := by unfold contrastP; ring
  rw [eq]
  positivity

private theorem contrast_crossB (u v : ℝ) (hu : 0≤u) (hv : 0≤v) :
    0≤contrastP 1 (1+u+v) (1+u) 1 := by
  have eq : contrastP 1 (1+u+v) (1+u) 1 =
    64*u^2*(u^2 - v)^2 + (u*(u*(u*(u*(u*(u*(u*(u*(u*(u*(u*(u*(7*u + 45*v + 71) + v*(123*v + 418) + 320) + v*(v*(185*v + 1049) + 1704) + 832) + v*(v*(v*(165*v + 1460) + 3902) + 3936) + 1344) + v*(v*(v*(v*(87*v + 1225) + 5046) + 8190) + 5488) + 1344) + v*(v*(v*(v*(v*(25*v + 626) + 4044) + 9996) + 10480) + 4480) + 768) + v*(v*(v*(v*(v*(v*(3*v + 183) + 2036) + 7860) + 12716) + 8408) + 1792) + 128) + v*(v*(v*(v*(v*(v*(24*v + 598) + 3936) + 10275) + 11496) + 4608) + 64)) + v^2*(v*(v*(v*(v*(78*v + 1118) + 5069) + 9871) + 8400) + 2368)) + v^2*(v*(v*(v*(v*(132*v + 1297) + 4530) + 7168) + 5120) + 1280)) + v^2*(v*(v*(v*(v*(123*v + 943) + 2724) + 3624) + 2112) + 320)) + v^3*(v*(v*(v*(60*v + 400) + 984) + 1040) + 384)) + v^4*(v*(v*(12*v + 76) + 160) + 112)) := by unfold contrastP; ring
  rw [eq]
  positivity

private theorem contrastNonneg {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    0≤contrastP a 1 b 1 := by
  apply positiveCharts (P:=fun r s => 0≤contrastP r 1 s 1) _ _ _ _ _ ha hb
  · intro r s h
    have e : contrastP r 1 s 1=contrastP s 1 r 1 := by unfold contrastP; ring
    rwa [←e]
  · exact contrast_big
  · intro u v hu hv
    exact contrastTransfer (by positivity) (by positivity) (contrast_small u v hu hv)
  · intro u v hu hv
    simpa using contrastTransfer (by positivity) (by norm_num) (contrast_crossA u v hu hv)
  · intro u v hu hv
    simpa using contrastTransfer (by positivity) (by norm_num) (contrast_crossB u v hu hv)

theorem contrast_bound {a b : ℝ} (ha : 0<a) (hb : 0<b) : contrastCost a b ≤ 4*meanPhi a b := by
  have hab : 0<a+b := by positivity
  have h1 : 0<1+a := by positivity
  have h2 : 0<1+b := by positivity
  have hc := contrastNonneg ha hb
  have eq : (2*a*b*(a + 1)^2*(a + b)^3*(b + 1)^2)*(4*meanPhi a b-contrastCost a b)=contrastP a 1 b 1 := by
    unfold contrastP meanPhi phi contrastCost
    field_simp [ha.ne',hb.ne',hab.ne',h1.ne',h2.ne']
    ring
  rw [←eq] at hc
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hc (by positivity))

private def marginP (a c b d : ℝ) : ℝ :=
  3 * a^7 * b^4 * d^3
  + 6 * a^7 * b^3 * d^4
  + 3 * a^7 * b^2 * d^5
  + 9 * a^6 * c * b^5 * d^2
  + 572 * a^6 * c * b^4 * d^3
  + 112 * a^6 * c * b^3 * d^4
  + 64 * a^6 * c * b^2 * d^5
  - 125 * a^6 * c * b * d^6
  + 80 * a^6 * c * d^7
  + 9 * a^5 * c^2 * b^6 * d
  + 1132 * a^5 * c^2 * b^5 * d^2
  + 673 * a^5 * c^2 * b^4 * d^3
  - 984 * a^5 * c^2 * b^3 * d^4
  - 784 * a^5 * c^2 * b^2 * d^5
  - 90 * a^5 * c^2 * b * d^6
  + 160 * a^5 * c^2 * d^7
  + 3 * a^4 * c^3 * b^7
  + 572 * a^4 * c^3 * b^6 * d
  + 673 * a^4 * c^3 * b^5 * d^2
  - 1936 * a^4 * c^3 * b^4 * d^3
  - 703 * a^4 * c^3 * b^3 * d^4
  + 12 * a^4 * c^3 * b^2 * d^5
  + 195 * a^4 * c^3 * b * d^6
  + 80 * a^4 * c^3 * d^7
  + 6 * a^3 * c^4 * b^7
  + 112 * a^3 * c^4 * b^6 * d
  - 984 * a^3 * c^4 * b^5 * d^2
  - 703 * a^3 * c^4 * b^4 * d^3
  + 684 * a^3 * c^4 * b^3 * d^4
  + 457 * a^3 * c^4 * b^2 * d^5
  + 160 * a^3 * c^4 * b * d^6
  + 3 * a^2 * c^5 * b^7
  + 64 * a^2 * c^5 * b^6 * d
  - 784 * a^2 * c^5 * b^5 * d^2
  + 12 * a^2 * c^5 * b^4 * d^3
  + 457 * a^2 * c^5 * b^3 * d^4
  + 320 * a^2 * c^5 * b^2 * d^5
  - 125 * a * c^6 * b^6 * d
  - 90 * a * c^6 * b^5 * d^2
  + 195 * a * c^6 * b^4 * d^3
  + 160 * a * c^6 * b^3 * d^4
  + 80 * c^7 * b^6 * d
  + 160 * c^7 * b^5 * d^2
  + 80 * c^7 * b^4 * d^3

private theorem marginTransfer {a b c d : ℝ} (hc : 0<c) (hd : 0<d)
    (h : 0≤marginP a c b d) : 0≤marginP (a/c) 1 (b/d) 1 := by
  have eq : c^7*d^7*marginP (a/c) 1 (b/d) 1=marginP a c b d := by
    unfold marginP
    field_simp [hc.ne',hd.ne']
    ring
  rw [←eq] at h
  exact nonneg_of_mul_nonneg_right h (by positivity)

private theorem margin_big (u v : ℝ) (hu : 0≤u) (hv : 0≤v) :
    0≤marginP (1+u) 1 (1+u+v) 1 := by
  have eq : marginP (1+u) 1 (1+u+v) 1 =
    0 + (u*(u*(u*(u*(u*(u*(u*(u*(u*(u*(24*u + 132*v + 2552) + v*(306*v + 12760) + 25776) + v*(v*(387*v + 26230) + 115992) + 117328) + v*(v*(v*(288*v + 28360) + 211674) + 469312) + 305784) + v*(v*(v*(v*(126*v + 17038) + 199563) + 749598) + 1070244) + 496344) + v*(v*(v*(v*(v*(30*v + 5446) + 102003) + 606202) + 1465932) + 1489032) + 512832) + v*(v*(v*(v*(v*(v*(3*v + 764) + 26748) + 258629) + 989220) + 1699172) + 1282080) + 329056) + v*(v*(v*(v*(v*(v*(18*v + 2889) + 54452) + 338668) + 916624) + 1168512) + 658112) + 119808) + v*(v*(v*(v*(v*(v*(39*v + 4447) + 53904) + 235500) + 470688) + 448864) + 179712) + 18944) + v*(v*(v*(v*(v*(v*(36*v + 3008) + 25360) + 80704) + 119808) + 82176) + 18944)) + v^2*(v*(v*(v*(v*(12*v + 796) + 4640) + 10576) + 11136) + 4736)) := by unfold marginP; ring
  rw [eq]
  positivity

private theorem margin_small (u v : ℝ) (hu : 0≤u) (hv : 0≤v) :
    0≤marginP 1 (1+u+v) 1 (1+u) := by
  have eq : marginP 1 (1+u+v) 1 (1+u) =
    0 + (u*(u*(u*(u*(u*(u*(u*(u*(u*(800*u + 4000*v + 9624) + v*(8480*v + 43308) + 51304) + v*(v*(9920*v + 82182) + 205216) + 156744) + v*(v*(v*(6960*v + 85533) + 342334) + 548604) + 297336) + v*(v*(v*(v*(2960*v + 53027) + 308746) + 786236) + 892008) + 355968) + v*(v*(v*(v*(v*(720*v + 19787) + 162929) + 594080) + 1066884) + 889920) + 261472) + v*(v*(v*(v*(v*(v*(80*v + 4195) + 50700) + 254148) + 647088) + 853760) + 522944) + 107520) + v*(v*(v*(v*(v*(v*(400*v + 8735) + 61444) + 210076) + 390720) + 378592) + 161280) + 18944) + v*(v*(v*(v*(v*(v*(640*v + 7640) + 35200) + 86176) + 117120) + 78848) + 18944)) + v^2*(v*(v*(v*(v*(320*v + 2380) + 7632) + 13392) + 12544) + 4736)) := by unfold marginP; ring
  rw [eq]
  positivity

private theorem margin_crossA (u v : ℝ) (hu : 0≤u) (hv : 0≤v) :
    0≤marginP 1 (1+u) (1+u+v) 1 := by
  have eq : marginP 1 (1+u) (1+u+v) 1 =
    (6304*u + 2944)*(u^2 - v)^2 + (u*(u*(u*(u*(u*(u*(u*(u*(u*(u*(u*(u*(80*u + 480*v + 1078) + v*(1200*v + 5831) + 6756) + v*(v*(1600*v + 12988) + 32757) + 25574) + v*(v*(v*(1200*v + 15205) + 64546) + 110018) + 63880) + v*(v*(v*(v*(480*v + 9830) + 65755) + 189527) + 239652) + 108616) + v*(v*(v*(v*(v*(80*v + 3313) + 36240) + 165945) + 354412) + 345316) + 125344) + v*(v*(v*(v*(v*(456*v + 10171) + 77300) + 263503) + 426930) + 320508) + 94456) + v*(v*(v*(v*(v*(v*(3*v + 1162) + 18284) + 105712) + 270378) + 320296) + 172200) + 35776) + v*(v*(v*(v*(v*(v*(21*v + 1903) + 23658) + 103357) + 188660) + 138852) + 33248) + 5472) + v^2*(v*(v*(v*(v*(57*v + 2884) + 26864) + 87312) + 111984) + 39328)) + v^2*(v*(v*(v*(v*(75*v + 3703) + 26184) + 69132) + 75616) + 24544)) + v^2*(v*(v*(v*(v*(48*v + 2732) + 16672) + 39728) + 42752) + 11488)) + v^2*(v*(v*(v*(v*(12*v + 796) + 4640) + 10576) + 11136) + 1792)) := by unfold marginP; ring
  rw [eq]
  positivity

private theorem margin_crossB (u v : ℝ) (hu : 0≤u) (hv : 0≤v) :
    0≤marginP 1 (1+u+v) (1+u) 1 := by
  have eq : marginP 1 (1+u+v) (1+u) 1 =
    0 + (u*(u*(u*(u*(u*(u*(u*(u*(u*(u*(u*(u*(80*u + 560*v + 1078) + v*(1680*v + 7105) + 6756) + v*(v*(2800*v + 19995) + 41559) + 25574) + v*(v*(v*(2800*v + 31130) + 108556) + 145722) + 63880) + v*(v*(v*(v*(1680*v + 28940) + 155834) + 350195) + 335268) + 108616) + v*(v*(v*(v*(v*(560*v + 16053) + 132496) + 458503) + 736876) + 523612) + 125344) + v*(v*(v*(v*(v*(v*(80*v + 4915) + 66535) + 351469) + 873045) + 1050966) + 556900) + 94456) + v*(v*(v*(v*(v*(v*(640*v + 18200) + 156563) + 595714) + 1122062) + 1029472) + 394536) + 42080) + v*(v*(v*(v*(v*(v*(2080*v + 37070) + 230017) + 672477) + 992240) + 694692) + 177152) + 8416) + v*(v*(v*(v*(v*(v*(3520*v + 45140) + 217820) + 512512) + 610544) + 327136) + 46272)) + v*(v*(v*(v*(v*(v*(3280*v + 33035) + 131356) + 261132) + 263680) + 112864) + 5888)) + v^2*(v*(v*(v*(v*(1600*v + 13500) + 46784) + 83888) + 77824) + 29568)) + v^2*(v*(v*(v*(v*(320*v + 2380) + 7632) + 13392) + 12544) + 4736)) := by unfold marginP; ring
  rw [eq]
  positivity

private theorem marginNonneg {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    0≤marginP a 1 b 1 := by
  apply positiveCharts (P:=fun r s => 0≤marginP r 1 s 1) _ _ _ _ _ ha hb
  · intro r s h
    have e : marginP r 1 s 1=marginP s 1 r 1 := by unfold marginP; ring
    rwa [←e]
  · exact margin_big
  · intro u v hu hv
    exact marginTransfer (by positivity) (by positivity) (margin_small u v hu hv)
  · intro u v hu hv
    simpa using marginTransfer (by positivity) (by norm_num) (margin_crossA u v hu hv)
  · intro u v hu hv
    simpa using marginTransfer (by positivity) (by norm_num) (margin_crossB u v hu hv)

theorem margin_bound {a b : ℝ} (ha : 0<a) (hb : 0<b) : (3/16:ℝ)*meanPhi a b ≤ pairSquare a b/3+(2/5)*evenCost a b := by
  have hab : 0<a+b := by positivity
  have h1 : 0<1+a := by positivity
  have h2 : 0<1+b := by positivity
  have hc := marginNonneg ha hb
  have eq : (480*a^2*b^2*(a + 1)^2*(a + b)^2*(b + 1)^2)*(pairSquare a b/3+(2/5)*evenCost a b-(3/16)*meanPhi a b)=marginP a 1 b 1 := by
    unfold marginP meanPhi phi pairSquare evenCost
    field_simp [ha.ne',hb.ne',hab.ne',h1.ne',h2.ne']
    ring
  rw [←eq] at hc
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hc (by positivity))

end CoulombChain.GlobalPairs
