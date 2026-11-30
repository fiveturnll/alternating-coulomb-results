# Alternating Coulomb chains with up to four stretched gaps

[中文推导](proof.zh.md)

The accompanying Chinese note proves the sharp threshold for the union of all positive even periods with at most four gaps greater than the shortest, for every real repulsion exponent p ≥ 3. It also proves sufficient criteria for arbitrarily many stretched gaps and covers every shape in periods 2, 4, 6 and 8. The unrestricted endpoint at p = 3 is still open in this project.

## Short replay

From the extracted directory, using GCC or Clang with C++17 and signed 128-bit integers, Python 3 and Lean 4.19.0, run

```sh
python3 sparse.py
c++ -O3 -std=c++17 replay.cpp -o replay
./replay all > replay_verified.csv
cmp replay_verified.csv replay_expected.csv
lean -t0 Sparse.lean
lean -t0 Pairs.lean
```

The first search certified 18,469,801 leaves across 361 finite geometry classes. The second solver made three further splits and proved strict positivity on all 18,469,804 resulting leaves.

The second solver reads the dyadic subdivision bits and the marked positions. It reevaluates the energy lower bound at every leaf. It does not use the first solver's energy margins. It checks the number of leaves and consumption of the entire bit stream for each orbit. It uses 26 fractional bits for elementary enclosures, 128-bit signed accumulators, and the alternative identity `3/k²+2/(kx)+1/x² = (1/k+1/x)²+2/k²`. The odd-shell fallback uses `-22/(25 k²)`. The mathematical derivation and the tail bounds appear in the note. The seven columns of the replay result give the initial implementation label, period, marked positions, initial leaf count, final leaf count, additional subdivisions, and the least certified positive lower bound, measured in units of 2⁻⁴⁰.

## Full regeneration

```sh
bash rebuild.sh
```

The full command runs two initial proof searches. Python uses arbitrary-precision integers and rational shell formulas. The fast C++ search uses directed binary rounding. It then verifies complete dihedral orbit enumeration, checks every cut in every original tree and independently recalculates 2460 selected leaves using the arbitrary-precision implementation. The large JSON files produced while rebuilding are disposable. Their subdivision structure is supplied in compact form in `finite_trees.bin`. Each bit represents a node in preorder, low bit first within each byte. One means a leaf. Splitting axes cycle starting with the amplitude t. Each orbit starts on a fresh byte. All intervals, including endpoints and limiting boundary faces, are covered. A zero physical spacing only appears as a boundary for the interval estimates.

`finite_summary.csv` specifies orbits, leaf counts, the minimum first-pass margin, its binary-tree address, independent test counts and bit stream locations. The final column hashes the original signed decimal node stream between the two JSON list brackets. Recomputations of the fraction bounds use the masks defined by all directed windows of lengths 1, ..., N−1. The positive even periods, additional lower-arity cases, and independent enumeration by cyclic permutations and reversal are specified in `audit.py`.

`interval_base.py` and `sparse.py` regenerate the semianalytic inequalities by Taylor series, rational integral bounds and outward-rounded 80-bit interval arithmetic. The constants for y use 2560 bins on [0,20], and the independent h partition has 361 contiguous cells with a rigorous infinite last cell. The columns of `sparse.csv` are h_left, h_right, upper bound for U/min(h,1) and three lower bounds for b/min(h,1)². `cross.csv` contains the three lower bounds for cross integrals. Enclosure integers are numerators in units of 2⁻⁸⁰.

`Sparse.lean` checks all enclosure margin comparisons, the parameter partition, the three cross constants and effective thresholds. `Pairs.lean` checks positivity from the separate total positive and negative contributions and the midpoint coverage of all 488 parameter rectangles in the fourteen two-gap orbits. Both import only Init.Prelude. The compiled entries list no axioms. The infinite-chain reduction, continuous interval error analysis, and finite-case evaluations for larger numbers of marked gaps are covered by the note and integer verification.

An optional independent physics check uses Python, NumPy and SciPy. It compares direct exponential shell sums with geometric and periodic Green functions, checks the endpoint potential bounds and derivative, and compares the energy remainder with a Hurwitz zeta and digamma calculation.

```sh
python3 physics.py
```

The `checks` directory contains the recorded output. The mathematical certificate has no dependency on the optional floating-point calculations.
