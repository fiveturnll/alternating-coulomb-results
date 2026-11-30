# What the certificates verify

All energies and gap lengths use the units of the [model](README.md). The accepted objects in a continuous cover are **closed boxes**. A single accepted box certifies every real shape it contains. Coordinate tests in the audit programs check the implementation at specific inputs. The analytic implications are given in the [basic estimates](RESEARCH.md), [dense-piece proof](SURFACES.md) and [marked-gap proof](ISOLATED.md).

| Result | Coverage and arithmetic |
| --- | --- |
| Crossing and one equidistant sublattice | Rational zeta and power enclosures give $91709/32768<r_2<45855/16384$. The dilute tail is analytic. 776 closed intervals cover the remaining two-gap comparison after reflection, including the continuous difference quotient at the uniform shape. |
| Compact bound and pair estimate | 21 analytic regions and 960 Taylor rectangles cover the local compact comparison. The neutral-pair scalar inequality at $14/5$ uses analytic tails and 255 closed intervals. Norm monotonicity transfers the scalar bound to lower exponents in its stated range. |
| Unrestricted odd open chains | Python rational arithmetic accepts 3, 1,705 and 3,337,369 boxes for 3, 5 and 7 particles. A separate C++/GMP fixed-point program accepts 3, 1,705 and 3,337,378. Both traverse all possible shortest-bond positions up to reflection and both reach maximum depths 2, 13 and 27. |
| Dense pieces and controlled openings | The finite surface certificate covers every $3\le n\le384$. Its minimum lower bound exceeds 0.00632734 at $n=62$. A uniform tail estimate for all $n\ge385$ exceeds 0.00628124. The odd-size bound exceeds $1/125$. The controlled opening proof uses 13 force panels, 15 difference panels and an analytic tail. |
| Marked gaps | The singleton/pair calculation uses 27 finite curvature panels and an infinite-length bound. Triples and quadruples each use six panels. Runs of 5 to 8 use four panels per size up to $1.605$. Runs of 9 to 24 use four panels per size up to $1.6025$. The lower bounds for 5 and 24 marks are strictly above 0.00002732 and 0.00001083, respectively. Strict comparisons are made before display rounding. |
| Exponential kernels and obstructions | The variance and signed-residual identities are proved for all even periods. Exact rational matrix identities were checked on 820 cells of periods 2, 4, 6 and 8. The four-bond frozen-average obstruction uses 4,096 layers and analytic tails. The eight-particle opening obstruction uses outward energy enclosures at its specified coordinates. |
| Lean | Lean 4.19.0 with mathlib v4.19.0 checks 11 auxiliary statements in four files. They concern a weighted variance and its sign, summation over disjoint intervals, alternating end factors, parity and the two-opening debit. The endpoint theorems also require the analytic proofs and numerical enclosures. |

## Reproduction

Run these commands from the repository root. Python 3.12 and NumPy 2.3.5 on x86-64 were used for the checks. The basic rational certificates use the Python standard library. The marked-gap kernels use outward-rounded IEEE 754 binary64 basic operations (including square root), dyadic powers and bounded integer dynamic programs. The C++ check uses a C++17 compiler, GMP development headers and a 64-bit unsigned long. The Lean command uses the named mathlib checkout with its dependencies built, and a matching Lean toolchain on PATH.

~~~sh
bash endpoint-crossing/replay.sh quick
bash endpoint-crossing/replay.sh odd
bash endpoint-crossing/replay.sh certificates
bash endpoint-crossing/replay.sh audits
bash endpoint-crossing/replay.sh lean /path/to/mathlib4
python3 endpoint-crossing/odd_open.py 7
sha256sum -c SHA256SUMS
~~~

The quick run checks the crossing, compact and pair estimates, odd open chains of sizes 3 and 5, the sparse constants, the exponential identities and both explicit obstructions. The odd run recomputes every odd size through 7 using the [integer program](odd_integer.cpp). The certificates run adds the surface, bridge and isolated-cluster certificates through 24. The audits run exercises the independent coordinate and kernel checks. For the four- and larger-mark certificates the endpoint audit reuses the primary bound routine. Different coordinate and collar-allocation checks accompany it.

For 9 through 24 marks the allocation audit covers 2,032 edge midpoints, the direct Coulomb audit checks 128 rational-coordinate configurations, and the endpoint audit replays sizes 9, 12, 16, 20 and 24. The universal conclusion on the stated real intervals uses the analytic enclosure and curvature correction. The two- and many-gap comparisons impose the complete isolation conditions in the [theorem](ISOLATED.md).

## Integer verification of the three odd sizes

Normalize the shortest positive gap to one, set $y_i$ equal to its reciprocal-gap coordinates in $[0,1]$, and fix one $y_i=1$. Both $B$ and $P_{14/5}$ increase with each $y_i$. A zero coordinate represents a split at infinity. For $c\ge (2/n)^{16/25}$ and a box $[\ell,h]$, it suffices to prove $P_{14/5}(\ell)^{5}>(cB(h))^{14}$ when $B(h)>0$. Indeed $16/25<1-1/r_2$ and the unnormalized $\ell^p$ norm of the vector of reciprocal particle distances decreases with the exponent. A successful comparison therefore gives the desired shape inequality at $p=r_2$.

The integer program rounds each physical distance both ways in units of $2^{-30}$ before inverting. For the repulsion it tabulates $\lfloor 2^{30}(j/2^{14})^{14/5}\rfloor$ using GMP fifth roots. Between grid points the preceding secant of the convex power gives a lower affine bound, rounded down once more. The signed Coulomb sum uses upper reciprocal bounds on attractive terms and lower bounds on the subtracted terms. The last fifth- and fourteenth-power comparison uses arbitrary-precision integers. At most six gaps enter a distance. The largest distance numerator is at most $6\cdot 2^{17}2^{30}$, $2^{60}$ bounds the reciprocal numerator, and the scaled energy sums have at most 21 terms. These bounds fit the fixed-width operations. The two implementations share the analytic reduction and midpoint bisection rule. Their arithmetic implementations and power enclosures are separate.

The paper is built with two passes of pdflatex in this directory. The TeX source and compiled PDF are both included.
