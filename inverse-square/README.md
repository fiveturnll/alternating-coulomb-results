# Sharp crystallization density for the alternating Coulomb chain

For every even particle period at fixed density and unit interaction strengths, the equidistant chain is the unique energy minimizer precisely at and above 28 ζ(3)/π⁴. The coordinate model fixes the origin and orders particles along the line. Below the sharp density an alternating pair of gaps lowers the physical energy for each prescribed even period.

## Replay

Lean 4.19.0 and mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b` are pinned by the files in this directory. With the Lean toolchain manager and Git installed, run the following in the extracted project directory.

```bash
lake exe cache get
lake --wfail build
lake env lean Audit.lean
```

The first command obtains cached mathlib dependencies. The second checks all project modules and treats warnings as build failures. The third prints the statements of the main theorems and their axiom dependencies. The replay recorded in `AUDIT.txt` used a fresh project build directory with pinned dependencies already available.

## Theorems

All names below belong to `CoulombChain.GlobalPairs`.

| Lean declaration | Mathematical statement |
| --- | --- |
| `positions_global` | The ordered physical cutoff has a limit. At and above the explicit density its energy is at least the uniform-chain energy, with equality exactly at the uniform coordinates. |
| `positions_below` | A strict lower-energy coordinate witness for each prescribed even period and each positive density below the threshold. |
| `fixed_period_exact_threshold` | Sharp iff for each individual positive even period. |
| `all_periods_exact_threshold` | Sharp iff over the union of all physical periodic configurations. |
| `coercivity` | At the transition the normalized energy gap dominates a positive constant times the sum of the local one-gap penalties. |
| `quantitative_energy` | A physical energy gap in the fourth power of the mean absolute normalized gap deviation, uniform in the period. |

For the analytic derivation see the TeX source in `paper`. The Chinese proof guide is also in that directory. The core new modules are `GlobalPairs.lean`, `LocalRemainder.lean`, `OddInterpolation.lean`, `GlobalGeometry.lean`, `GlobalWeights.lean`, `ExactGlobal.lean`, `FixedPeriod.lean` and `Stability.lean`. The preceding modules give the coordinate energy, ordered limits, and two-gap witness.

## Optional independent checks

The local sign certificates are contained in the Lean source. Their optional generator requires SymPy. Its output can be compared with the checked source.

```bash
python3 scripts/generate_local.py --output LocalRemainder.generated.lean
diff CoulombChain/LocalRemainder.lean LocalRemainder.generated.lean
```

The independent numerical check uses NumPy, SciPy and mpmath. It evaluates the full periodic image sums using digamma and trigamma functions for 192 gap arrays, as well as a small two-gap deformation on either side of the critical density.

```bash
python3 scripts/check_images.py
```

The English manuscript builds with two runs of pdfLaTeX in `paper`. Its final appendix gives the local certificate construction using positive denominators, two-variable homogeneous polynomials, and eight integer expansions.
