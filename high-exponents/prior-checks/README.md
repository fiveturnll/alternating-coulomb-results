# Verification materials for the all-period Coulomb chain

The Chinese proof is in [基础引理](../lemmas.zh.md). The periodic configuration has distinct, ordered particles, prescribed alternating charges, a fixed mean density, and arbitrary positive gaps. The number of particles per period can be any positive even integer. Each interaction pair is counted once. The paper derives the exact all-period transition for every real exponent at least 4.2109304119865748… and gives the energy infimum also below that transition. The cubic and quartic endpoint intervals appear in Section 1.

## Lean kernel

Use Lean 4.19.0. Both inputs import only Init.Prelude. To replay with a standard installation, run the following commands from this directory.

    lean ResolventPolynomial.lean
    lean EndpointArithmetic.lean

ResolventPolynomial.lean expands the two sides of the cleared resolvent Taylor identity into lists of monomials. It sorts these lists and proves their equality by kernel reduction. Different monomials of total degree at most four have distinct base-16 exponent codes. This tests every coefficient. EndpointArithmetic.lean evaluates positive fractions by integer cross multiplication. It verifies the rational comparisons used to bracket the crossover exponent. The connections to the real logarithm and exponential via convergent series and explicit tails are in Section 7 of the proof. The logs contain the six axiom-dependency checks. The Fourier inequalities, infinite-chain limit, equality classification and final physical theorems have analytic proofs in the note. End-to-end Lean proofs of those theorems remain open.

This copy was checked with the stage-0 release compiler built from Lean source tag v4.19.0, commit 6caaee842e9495688c1567e78c0e68dbb96942aa. Its banner is recorded in compiler.txt.

## Numerical cross-checks

Python 3, NumPy, SciPy and mpmath suffice. The displayed precision of the log can depend on library versions.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 verify.py

The checks cover the resolvent remainder, physical minorants, direct Fourier inversion, the periodized fractional cosine kernel, the all-period upper bounds on finite examples, the long-void instability, the exceptional odd-integer occupancy patterns in the strict equality argument, and the approach to the low-density energy infimum. The program fixes its random seed and uses infinite-image formulas for the physical energies. numerical-check.txt records the output. Mesh checks supplement the analytic proofs.

## Archive contents

The note is editable Markdown with LaTeX mathematics. The two Lean sources, three check logs, compiler metadata and verification script accompany it. SHA256SUMS gives hashes of the files in this directory. The updated proof and PDF are linked from the project home page.
