import CoulombChain.Positions
import CoulombChain.CoulombConstant
import CoulombChain.SharperBound
import CoulombChain.FixedPeriod
import CoulombChain.Stability

noncomputable section
namespace CoulombChain

/-- Coulomb tail at fixed density, including equality in the sufficient density condition.
For an alternating chain the physical periods N are even. The shell estimate allows any
positive gap period, so no parity assumption is needed in the gap-space statement. -/
theorem coulomb_crystallization {N : ℕ} [NeZero N] (c : Cell N) {p ρ : ℝ}
    (hp : 1 < p) (hρ : 0 < ρ) (hcrit : Real.pi^2/(8*p) ≤ ρ^(p-1)) :
    energy (uniform N) p 1 ρ ≤ energy c p 1 ρ ∧
    (energy c p 1 ρ = energy (uniform N) p 1 ρ ↔ c = uniform N) := by
  apply energy_min_eq_iff c hp zero_lt_one hp hρ
  rw [oddConstant_one]
  convert hcrit using 1
  ring

open Filter
open scoped Topology

/-- Fixed-density global optimality for the actual coordinate cutoffs. The real numbers
e and u are the limits for the given positions and the equidistant chain, respectively. -/
theorem positions_crystallization {N : ℕ} [NeZero N] {p q ρ : ℝ}
    (X : Positions N ρ) (hp : 1 < p) (hq : 0 < q) (hpq : q < p) (hρ : 0 < ρ)
    (hcrit : (q/p)*oddConstant q ≤ ρ^(p-q)) :
    ∃ e u : ℝ, Tendsto (X.cutoff p q) atTop (𝓝 e) ∧
      Tendsto ((Positions.equidistant X.even_period hρ).cutoff p q) atTop (𝓝 u) ∧
      u ≤ e ∧ (e = u ↔ ∀ i : ℤ, X.x i = (i:ℝ)/ρ) := by
  have h := energy_min_eq_iff (X.toCell hρ) hp hq hpq hρ hcrit
  exact ⟨_, _, X.cutoff_limit hρ hp hq, by
    simpa only [Positions.equidistant_cell] using
      (Positions.equidistant X.even_period hρ).cutoff_limit hρ hp hq,
    h.1, h.2.trans (X.cell_uniform_iff hρ)⟩

theorem positions_coulomb {N : ℕ} [NeZero N] {p ρ : ℝ}
    (X : Positions N ρ) (hp : 1 < p) (hρ : 0 < ρ)
    (hcrit : Real.pi^2/(8*p) ≤ ρ^(p-1)) :
    ∃ e u : ℝ, Tendsto (X.cutoff p 1) atTop (𝓝 e) ∧
      Tendsto ((Positions.equidistant X.even_period hρ).cutoff p 1) atTop (𝓝 u) ∧
      u ≤ e ∧ (e = u ↔ ∀ i : ℤ, X.x i = (i:ℝ)/ρ) := by
  apply positions_crystallization X hp zero_lt_one hp hρ
  rw [oddConstant_one]
  convert hcrit using 1
  ring

end CoulombChain
