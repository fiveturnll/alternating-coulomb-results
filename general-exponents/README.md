# Fixed-density alternating Coulomb chains with a real exponent p > 1

[中文推导](notes.zh.md)

The potential for a pair at distance r is r⁻ᵖ + r⁻¹ for like charges and r⁻ᵖ − r⁻¹ for opposite charges. The origin is fixed. All configurations have strictly ordered particles, positive prescribed number density and a positive even number of particles per periodic cell. Energy is per particle and counts both directions. The Coulomb sum uses the neighbor ordering.

## Reproduce

Install the Lean version in `lean-toolchain` (4.19.0). The mathlib revision and its dependencies are pinned in `lake-manifest.json`. In this directory, run the following commands.

```sh
lake exe cache get
lake --wfail build
lake env lean Audit.lean
```

The optional independent numerical check requires Python, NumPy and SciPy.

```sh
python check_example.py
```

## Theorems

All result names below lie in `CoulombChain.Fracture`.

| Theorem | Conclusion |
| --- | --- |
| `uniform_energy` | The two-sided energy of the equal-spacing chain at density s equals twice ζ(p)sᵖ − 2s log 2. |
| `single_gap_energy` | For an even N and a bulk density σ ≥ ρ, the explicit single-gap competitor has energy at most twice the one-sided bulk energy at σ plus 4σ/N. |
| `below_bulk_density` | If ρ^(p−1) < log 2/[p ζ(p)], some finite even period has energy strictly below equal spacing at the same density, for every real p > 1. |
| `bulk_necessary`, `high_density` | Translate the lower bound and the sufficient high-density result into the original position model. |
| `two_site_uniqueness` | Gives a sufficient condition for strict nonlinear two-site optimality at every real p ≥ 3. |
| `period_separation_band`, `band_long_period` | For all p ≥ 3 and 66/125 ≤ pρ^(p−1) ≤ 57/100, equal spacing is uniquely optimal in period two, and some even N ≥ 4 has a strict competitor. |
| `explicit_cubic` | At p = 3, ρ = 21/50, the two-site property holds while the explicit N = 2048 construction beats equal spacing by more than 1/10000. |
| `mode_kernel_bounds` | The two pointwise geometric-kernel inequalities used in the analytic argument for linear stability. |

The accompanying Chinese research note gives analytic proofs for the full linear stability boundary, the exact unrestricted-amplitude two-site threshold and the comparison of these thresholds with the bulk necessary bound. The Lean modules above establish the indicated nonlinear separation and the pointwise kernel inequalities. The general sharp all-period global threshold remains open within this work.

The `checks` directory records a clean build, the kernel axiom lists, and numerical checks. The formal proof has no dependence on Python or floating-point values.
