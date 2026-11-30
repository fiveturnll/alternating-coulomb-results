import CoulombChain.Bulk

/-! Algebraic ordering of the two geometric-series kernels that enter
the positive-integral proof for the linearized energy. -/
namespace CoulombChain.Fracture

theorem mode_kernel_bounds {r c : ℝ} (hr : 0 < r) (hs : r < 1)
    (hl : -1 ≤ c) (hu : c ≤ 1) :
    r / (1-r^2) ≤ r*(1+r) / ((1-r)*(1-2*r*c+r^2)) ∧
    r*(1-r) / ((1+r)*(1+2*r*c+r^2)) ≤ r / (1-r^2) := by
  have hmr : 0 < 1-r := sub_pos.mpr hs
  have hpr : 0 < 1+r := by linarith
  have h1 : 0 < 1-r^2 := by nlinarith only [mul_pos hmr hpr]
  have h2 : 0 < 1-2*r*c+r^2 := by
    nlinarith only [sq_pos_of_pos hmr, mul_nonneg hr.le (sub_nonneg.mpr hu)]
  have h3 : 0 < 1+2*r*c+r^2 := by
    nlinarith only [sq_pos_of_pos hmr, mul_nonneg hr.le (show 0 ≤ 1+c by linarith)]
  have c1 : 0 ≤ 1+c := by linarith
  have a : 0 ≤ 2*r^2*(1-r)*(1+c) := by positivity
  have b : 0 ≤ 2*r^2*(1+r)*(1+c) := by positivity
  constructor
  · apply (div_le_div_iff₀ h1 (mul_pos hmr h2)).mpr
    linarith only [a]
  · apply (div_le_div_iff₀ (mul_pos hpr h3) h1).mpr
    linarith only [b]

end CoulombChain.Fracture
