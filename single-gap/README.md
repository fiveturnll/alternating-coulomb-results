# A single stretched bond in an alternating Coulomb chain

[中文推导](proof.zh.md)

The accompanying research note proves the sharp threshold for the entire one-long-gap family over all positive even periods and all real repulsive exponents p ≥ 3. The cubic case supplies the computational certificate, with larger exponents following from the normalized repulsive-energy inequality. The note also establishes monotonicity of the rescaled all-period threshold for every p ≥ 2, improves the sufficient bound for unrestricted chains with real repulsive exponent p ≥ 2, and compares two-gap configurations at odd and even separations.

## Reproduce the integer certificate

Python 3 with its standard library suffices for the proof calculation. In this directory run

```sh
python3 verify.py --output regenerated.csv
cmp regenerated.csv enclosures.csv
python3 make_lean.py regenerated.csv replay.lean
cmp replay.lean Certificate.lean
lean Certificate.lean
```

Use Lean 4.19.0. The checker imports only `Init.Prelude`. It verifies the two strict integer inequalities on the listed 361 contiguous parameter cells. The interval enclosures themselves come from the rational recurrence in `verify.py`, with truncation errors bounded in the accompanying research note. The analytic reduction from the physical energy to the integral comparisons and the all-shape exponent-transfer inequality are paper proofs.

`enclosures.csv` has one row per parameter interval, in order from zero to infinity. The five columns are the lower and upper values of h, the lower enclosure for δ₂/min(h,1)², and the two upper enclosures for u₂/min(h,1) and u∞/min(h,1). Each of the final three columns is an integer multiple of 2⁻⁸⁰, encoded by its integer numerator. The exact certificate proves δ₂ > (51/100)u₂² and δ₂ > (31/100)u∞².

## Independent numerical checks

The two optional scripts below use NumPy and SciPy. They compare the integral expressions with direct period-image sums. The two-gap script also enumerates the discrete tests reported in the note.

```sh
python3 physical_checks.py
python3 two_gaps.py
```

The `checks` directory contains the check outputs. The rational and Lean computations have no dependence on the floating-point checks.
