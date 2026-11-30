# Opening gaps with disordered neighbors at the crystal–dimer crossing

## Statement

Use the lengths, energies and one-sided periodic counting of RESEARCH.md. Set
$p=r_2,\ c=8/5,\ e_0=-(1-1/p)/2$. Number the bonds along the infinite periodic extension of an even cell. Mark every bond longer than $c$. Bond-index distance means the absolute difference of two indices, including indices belonging to translated copies. It does not denote physical separation.

**Theorem.** If any two distinct marks of the same index parity have index distance greater than 256, the mean periodic energy is at least
$$
 e_0+\frac{\#\{\text{marks in a cell}\}}{100000\,\#\{\text{particles in that cell}\}}.
$$
Opposite-parity marks may be adjacent; their lengths can be arbitrarily large. Every unmarked bond may have any length in $(0,8/5]$. Both charge sublattices can be irregular.

The same conclusion holds with the following additional configurations. Join marks of the same parity when their distance is at most 256. Every nonsingleton component must be a pair. From either member of each such pair, every *third* mark, of either parity, must be more than 256 indices away. The two lengths in the pair satisfy the following bounds.

| Even index distance in the pair | Upper length of each member |
| --- | --- |
| 2 | $7/4$ |
| 4 through 126 | $2$ |
| 128 through 256 | Arbitrary |

One further component is allowed. Three same-parity marks may occupy the
consecutive same-parity indices $r,r+2,r+4$, provided all three lengths are
at most $163/100$. Every other mark must be more than 256 indices from each
member of the triple. Each member again contributes at least $1/100000$ to
the cell's total excess. Thus the conclusion and the displayed mean-energy
bound remain unchanged when such isolated triples are added alongside the
singletons and pairs above.

The corresponding four-mark component is also allowed at the consecutive
same-parity indices $r,r+2,r+4,r+6$, provided all four lengths are at most
$323/200$. Every other mark must again be more than 256 indices from each
member. Each of the four members retains the same $1/100000$ reserve.

Finally, a component of any size from five through eight may occupy the
consecutive same-parity indices
$r,r+2,\ldots,r+2(m-1)$. All its marked lengths may vary independently up
to $321/200$. Every other mark must be more than 256 indices from every
member of the run. Each member retains the same $1/100000$ reserve.

The construction also covers every run size from nine through twenty-four at
the consecutive same-parity indices $r,r+2,\ldots,r+2(m-1)$, when every
marked length is at most $641/400$. The same isolation from all other marks
is required. Each of the $m$ members again retains more than
$1/100000$, so the displayed mean-energy estimate is unchanged.

These constants are sufficient. For example, in a 600-bond cell one may put an arbitrary long gap immediately next to a gap of size 2.4, with all remaining bonds independently chosen in $[1,8/5]$. Alternatively two bonds at indices 0 and 2 may both have length 1.7 among the same arbitrary background. No crystalline end condition is imposed.

**Open version.** Append one new marked bond to the gap list of an open chain and repeat the resulting list, doubling the cell for odd particle count. If the preceding index conditions hold with the appended bond allowed to tend to infinity, then
$U_{\rm open}\ge ne_0+(m+1)/100000$, where $m$ is the number of original marked bonds. A sufficient special case with at least one internal mark is for the internal marks to satisfy the conditions on the line and at least 256 unmarked internal bonds to separate either free end from its nearest mark. Arbitrary open boundary data still require further work. The earlier compact open result covers short unmarked pieces directly.

## Opening cost, parity and a two-opening estimate

Raise every subunit gap to 1 first. This decreases open energy, preserves the mark pattern, and passes to periodic energy via long open sections. Clamp each marked bond to $c$ to obtain a different, compact reference configuration. Its periodic energy pays the sum of the nonnegative local terms $H(x,y)$ in SURFACES.md in addition to $ne_0$. All $H$ terms used below refer to this one clamped configuration.

For one opening from $c$ to $g$, let $V(g)=W(g)-W(c)$, holding the two exterior configurations fixed. SURFACES.md gives
$$
 V(g)=\int_0^\infty (e^{-ct}-e^{-gt})
 \left[A_LA_R-\frac{t^{p-1}}{\Gamma(p+1)}R_LR_R\right]dt.
$$
Moving another bond at odd index distance outwards increases the alternating factor on its side and decreases the unsigned one. Thus it increases $V$ regardless of all other gaps. Indeed the alternating end satisfies $A=1-e^{-xt}A_{\rm next}$, $0\le A\le1$, and each traversed bond reverses the sign of a tail variation. This holds for finite and infinite ends.

If the second opening is at even distance $k$, its effect on $V$ is bounded below by $-D_k(\delta,\eta)$, where $\delta=g-c,\ \eta=g'-c$ and
$$
 z=2c+k-1,\qquad D_k(\delta,\eta)=
 \frac1z-\frac1{z+\delta}-\frac1{z+\eta}+\frac1{z+\delta+\eta}.
$$
Indeed the repulsive mixed difference is nonnegative. For the attractive adverse contribution the two initial bond lengths give $2c$, the $k-1$ intervening bonds contribute at least $k-1$, and each outside alternating end factor is at most one. Multiplying the two positive factors $1-e^{-\delta t}$, $1-e^{-\eta t}$ and integrating yields $D_k$. The argument and this comparison hold for any finite set of openings, including an arbitrary dense cluster. Summing the pairwise bounds against the fully clamped environments charges an even-distance pair at most once; opposite-parity pairs require no debit. The finite-list statement follows by telescoping in any order. The inequality supplies a quantitative test for clusters outside the theorem, where its right side can be insufficient.

For the stated exceptional pairs, temporarily undo the partner opening when estimating the second of the two. If both lengths are at most $G$, the joint debit $D_k(\delta,\eta)$ is at most
$[D_k(\delta,G-c)+D_k(\eta,G-c)]/2$. The formula also holds at $G=\infty$ by limits. Deduct the corresponding half debit from each opening. Other opened marks at odd distance may be clamped for this comparison. After these changes the first $L=256$ bonds on either side agree with their fully clamped values. For finite sections apply the assertion only where both sides have at least $L$ bonds.

## Replacing the exteriors by capped half-lines

For the remaining open environment, clamp all other long gaps and, on a finite chain, continue past each end using any capped infinite extension. Denote these alternating factors by $A^c$. The repulsive loss in the true opening is no greater than the capped loss, since the latter has more particles or smaller distances. For charge, a shared prefix of even length $L$ has positive tail coefficient $e^{-s_Lt}\le e^{-Lt}$. An infinite capped end has
$$
 A^c\le a_*(t)=\frac{1-e^{-ct}}{1-e^{-(1+c)t}}
       \le \alpha+ct,\qquad \alpha=c/(1+c).
$$
The first inequality uses the maximal alternating sequence with odd bonds $c$, even bonds 1; the second uses $(1-e^{-x})^{-1}\le1+1/x$. The adverse deficit in each end factor is at most $e^{-Lt}a_*$. Both capped factors are at most $a_*$, so the product deficit is at most $2e^{-Lt}a_*^2$ (first decrease either true factor to the minimum of itself and its capped counterpart). With $d_s=(c+L)^{-s}-(g+L)^{-s}$, the total exterior loss for one opening is bounded by
$$
 E(g)=2(\alpha^2d_1+2\alpha c d_2+2 c^2d_3).
$$
All bounds up to this point allow arbitrary remote configurations. CollarParity.lean verifies the paired transfer difference, the sign of an odd opening, and the product-loss inequality.

## Comparing a fully capped environment with a period-two reference

On each side separately use reference bonds $a,c,a,c,\ldots$, starting at the cut. Use $a=6/5$ at certificate nodes $g\le3$ and $11/10$ at the other nodes, including infinity. Linearly interpolate every capped bond from its reference value to its true length as in SURFACES.md. Estimates for an increase of $-V(g)$ have the three weights in that note, now with all positive kernels multiplied by $1-e^{-(g-c)t}$. Namely for an odd bond $j$ of length $x$ the weight is $(a-x)\overline{(C_j+R_j)}$ for $x\le a$, and $(a-x)\underline{(C_j+R_j)}$ otherwise. For an even bond the weight is $(c-x)(\overline R_j-\underline C_j)$. Bars denote the bounds integrated along the interpolation. Two sides are varied along the same interpolation; derivative estimates apply simultaneously, without an independence assumption.

To specify the implementation, at the right end $s$ of each of 32 equal interpolation subintervals let $l(x)=(1-s)x+s$, $u(x)=(1-s)x+cs$. These enclose all earlier interpolation values in that subinterval. For bond $j$ the reference prefix length is $b_j=\lfloor j/2\rfloor(a+c)+(j\bmod2)a$. In the derivatives the reference cut coordinate plus this prefix is bounded between $c+(1-s)b_j+js$ and $c+(1-s)b_j+jcs$. The first reference bond in the suffix is $v=c$ for odd $j$, otherwise $a$. Let
$$
 K_s(d,D;u,v)=\int_0^\infty\!\frac{t^{s-1}}{\Gamma(s)}
 e^{-dt}\frac{(1-e^{-ut})(1-e^{-vt})}{(1-e^{-Dt})^2}\,dt,
 \qquad U_s(d,D)=\sum_{m\ge0}(m+1)(d+mD)^{-s}.
$$
For charge use the difference between $K_2(d,D;u,v)$ and the same kernel at $d+g-c$, with the **same extremal geometry at both lengths**. The common step is $D=l(a)+u(c)=u(a)+l(c)$. Upper widths use $u(a),u(v)$ and the smaller prefix, lower widths use $l(a),l(v)$ and the larger prefix. For repulsion use the corresponding differences of four $U_{p+1}$ terms with offsets $0,a,v,a+v$, after replacing every reference bond by its lower or upper interpolation bound for the relevant direction. For $d\ge c+1$, $d^{-s}-(d+\delta)^{-s}=\int_0^\delta s(d+u)^{-s-1}du$ decreases in $s\in[p_L+1,p_H+1]$, since $s\log d>1$. The reference energy itself uses the two-width $K_1$ and four unsigned $U_p/p$ terms. The unsigned opening difference divided by $p$ decreases in $p$ because all participating distances exceed 1.

Use $J=192$ explicit derivative weights. In a single end put $s=p_L+1$ and
$$
 T_s(x)=\frac{x^{1-s}}{s-1}+\frac{2x^{2-s}}{(s-1)(s-2)}
             +\frac{x^{3-s}}{(s-1)(s-2)(s-3)}.
$$
With $\Delta f=f(c+J)-f(g+J)$, all remaining adverse weights are at most $(a-1)\Delta(x^{-1})+(c-1)\Delta T_s$. The charge part bounds the sum over odd sites by the sum over all sites. For the repulsive part use $(1-e^{-t})^{-2}\le(1+1/t)^2$ and $\sum_{j>J}e^{-jt}\le e^{-Jt}/t$, retaining the opening factor under the integral. These summable bounds also justify the infinite-coordinate interpolation.

## Spending each local energy term at most once

Each mark may use the $H$ terms on edges between successive **bond indices** out to radius $K=48$ on either side. In the singleton and isolated-pair cases at most two marks can reach any such edge. Indeed, for a singleton mark two other marks within distance $2K$ would both have opposite index parity to it and be less than $4K\le256$ apart. The isolated-pair rule would then prohibit the original mark as a third mark. Each allowed exceptional pair already excludes a third throughout this neighborhood. The allocation for isolated clusters of three or more marks is specified below.

A mark alone on an edge uses the full cost. If two marks reach the edge and their doubled distances to its midpoint are $x,y$, the first uses the following fraction:
$$
 \frac1{32}\left\lfloor\frac{32(3+y)^2}{(3+x)^2+(3+y)^2}\right\rfloor .
$$
The two weights sum to at most one. In checking a nearby pair of index distance $d$, the fully clamped bond at position $d$ facing the partner is exactly $c$. This condition is imposed even when that bond lies beyond the 48 charged edges but within the 192 explicit derivative weights. For nonoverlapping collars it can be dropped.

For the isolated triple use the same rule with all three active collars. At an
edge with doubled midpoint distances $x_i$, mark $i$ receives
$$
 \frac1{1024}\left\lfloor
  \frac{1024(3+x_i)^{-2}}{\sum_j(3+x_j)^{-2}}
 \right\rfloor .
$$
The sum is at most one. In the one-mark dynamic program the other two marked
bonds are fixed at $c$. Each of the three same-parity pair debits is divided
equally between its endpoints. Monotonicity of the debit in the partner
opening permits replacing that opening by $163/100-c$.

The four-mark component uses the identical allocation with four active
collars, scale 1024, and six pair debits divided between their endpoints. Each
of the other three marked bonds is fixed at $c$ in the one-mark dynamic
program. Monotonicity replaces its opening by $323/200-c$.

Runs of five through eight use the same construction with every active collar
in the denominator and all pair debits split between their endpoints. The
other marked bonds in the run are fixed at $c$ in each one-mark program.
The partner opening in every debit is bounded by $321/200-c$.

Runs of nine through twenty-four use the same allocation and debit rule, with
the partner opening bounded by $641/400-c$. No step treats the other marked
lengths as equal: their only common assumption is this upper bound.

Compute an upper bound on the sum of adverse weights less the assigned $H$ costs. The dynamic program retains all 300 closed bins covering $[1,c]$ and an exact singleton $c$. In each bin take the upper value of the piecewise linear adverse weight, including the breakpoint. For an edge use a combined second-order Taylor lower bound for $H$ on both bins. If the normalized midpoints and radii are $x,y,r_x,r_y$ and $m=(x+y)/2$, the value of $hH$ at the center is $(F(x)+F(y))/2+G(m)$, with $h=2\log2$. Deduct
$$
 \frac{r_x}2|F'(x)+G'(m)|+\frac{r_y}2|F'(y)+G'(m)|
       +\frac34(r_x^2+r_y^2).
$$
This uses $F''\ge-3$ and convexity of $G$. Round costs down and adverse weights up to multiples of $10^{-12}$. Starting at the fixed central bond $c$, maximize the previous score minus the shared edge cost before adding the new weight. At the known partner position only the singleton may pass to the next site. Beyond depth 48 take each weight's independent maximum unless its bond is the known $c$. Finally deduct both side scores, the two tail allowances, the exterior loss and any shared pair debit from the reference opening energy.

On each certified interval, the endpoint bounds extend to the full interval. For fixed exteriors and assigned, fixed costs the second derivative of the opening is at most
$$
 (p_H+1)\left[g^{-s}+\frac{2g^{1-s}}{s-1}
                +\frac{g^{2-s}}{(s-1)(s-2)}\right],\quad s=p_L+2 .
$$
This follows from the positive repulsive second derivative and the nonpositive second derivative of the charge gain. For the negative half debit add at most $(g+c+1)^{-3}$ by differentiating the explicit two-opening formula. For a run with marked indices $m_i$, use the sum $\sum_{j\ne i}(g+c+|m_i-m_j|-1)^{-3}$ in place of this single curvature term, and take the maximum over $i$. Indeed, twice differentiating a negative half debit with respect to the moving gap contributes at most $(g+c+|m_i-m_j|-1)^{-3}$. On an interval of width $w$ subtract $w^2/8$ times this upper curvature at its left endpoint from the smaller endpoint lower bound. The cover is split at both changes of pair-length hypothesis. Above 1000 the undebited opening is at least its infinite-opening value minus $1/g$, and the half debit is no larger than at infinity. This argument applies to the true physical opening (after temporarily clamping any paired neighbor); no interpolation of the computed envelopes is assumed.

## Summation, audit and scope

Telescope a long finite section from the compact chain to the actual gaps. Every interior mark pays its own assigned costs and the two endpoint shares cover each same-parity pair debit once within each cluster. At the two free ends discard estimates for marks without the required 256 available bonds, and if necessary their designated partners. There are only a bounded number of such openings, independent of the number of periods. Each opening there is uniformly bounded below by minus $p_L^{-1}\sum_{k\ge0}(k+1)(c+k)^{-p_L}$. Each cluster has at most 24 members. Discarding all clusters that meet either boundary layer removes a bounded number of marks and pair debits, uniformly in the number of repeated periods. Divide by the number of periods and use the compact periodic coercivity and the open-section limit, as in SURFACES.md. This proves the asserted periodic estimate. For the open corollary send the added gap to infinity in a fixed cell. The missing charge per rightward particle sum is bounded by $1/g$ by alternating order; the repulsive tail is bounded by $\sum_{k\ge0}(g+k)^{-p_L}/p_L$.

Reproduce with Python and NumPy using `python compact_exact.py`, `python isolated_gaps.py`, and `python audit_isolated.py`. The interval code uses binary64 basic arithmetic, outward neighbors after each operation, square roots for dyadic exponents and integer dynamic-programming maxima. Kernel remainders are derived in SURFACES.md. The proof calculation on x86-64 with NumPy 2.3.5 accepted 27 real-length panels through 1000, with smallest panel lower bound greater than 0.00003490. The infinite-node lower bound across the relevant classes exceeds 0.00139122 before the remaining $1/g$ loss. The stated lower bound is $1/100000$. audit_isolated.py independently uses the older rational routines on 180 kernel enclosures, five complete integrated derivative triples, checks the joint collar allocation, verifies 270 bin-point lower bounds and 108 rational mixed differences from finite-chain coordinates, and calculates the following physical obstruction. The three auxiliary Lean results build with mathlib v4.19.0. The entire energy argument and the interval program have not been formalized in Lean.

For the triple extension run `python triple_gaps.py` and
`python audit_triple.py`. Six panels of width $1/200$ cover every real
opening length from $8/5$ through $163/100$. After the curvature loss,
the smallest assigned lower bound is greater than 0.00001978, so the common
$1/100000$ reserve is retained. The independent audit checks all 100
relevant collar midpoints, 16 rational-kernel coefficient enclosures, 280
exact finite-chain triple openings with irregular backgrounds, and an
endpoint replay using the primary bound routine. TripleDebit.lean verifies the positive rational debit
identity and its monotonicity in the partner opening.

For the four-mark extension run `python quadruple_gaps.py` and
`python audit_quadruple.py`. Six panels of width $1/400$ cover
$[8/5,323/200]$. The smallest lower bound after curvature is greater than
0.00002137. The audit checks all 102 relevant collar midpoints, 280 exact
four-opening Coulomb comparisons in irregular finite backgrounds, and an
endpoint replay using the same bound_at function as the primary certificate.

For runs of five through eight execute `python medium_runs.py` and
`python audit_medium_runs.py`. Four panels of width $1/800$ cover
$[8/5,321/200]$. The respective smallest lower bounds after curvature are
greater than 0.00002732, 0.00002131, 0.00001628 and 0.00001375. The audit
checks 428 collar midpoints, 200 exact multi-opening comparisons in irregular
finite backgrounds, and all four endpoint values using the primary bound routine.

For runs of nine through twenty-four execute `python long_finite_runs.py` and
`python audit_long_finite_runs.py`. Four panels of width $1/1600$ cover
$[8/5,641/400]$. The smallest lower bound occurs for size twenty-four and
is greater than 0.00001083. The audit checks the shares at 2,032 collar
midpoints and computes the Coulomb interaction from particle coordinates in
128 exact multi-opening comparisons. For sizes 9, 12, 16, 20 and 24 it also
replays the endpoint using the same bound_at function as the primary certificate.

**An obstruction to universal gap closing.** The eight-particle open chain has bonds $(a,c,a,g,a,c,a)$ with $a=6/5,\ c=8/5$. Raising $g$ from $c$ to $17/10$ *decreases* its total energy by more than $1/2500$, even though its final energy exceeds $8e_0+1/100$. With infinite period-two exteriors $(a,c,a,c,\ldots)$ the analogous opening lowers the localized energy difference by more than $1/4000$. Both statements use rational enclosures of the physical pair energies. The comparison with the crystal therefore needs an energy reserve or another argument, even for this modest opening with no other marked gap.

**Remaining problem.** Frequent same-parity openings can have a negative mutual contribution. The estimate for a general finite set gives a summable interaction bound at bounded opening sizes, but the compact $H$-allocation has only been certified here under the displayed geometric hypotheses. Runs of twenty-five or more same-parity broad gaps, nine- through twenty-four-mark runs beyond $641/400$, five- through eight-mark runs beyond $321/200$, four-mark runs beyond $323/200$, triples opening beyond $163/100$, and unrestricted free ends are still possible obstructions. The exact global exponent is unresolved.

The public baseline remains [4933f19](https://github.com/fiveturnll/alternating-coulomb-results/tree/4933f19aacdc29aba6852050d9e4313ec443b263). The crystal/dimer branches and crossing are credited to the earlier physical analysis. The cited crystallization theorem for repulsion plus an inverse-power attraction has $p>q>1$. The two- versus one-chain fixed-density comparisons also use a more restricted configuration family. No bibliographic priority claim for the new estimates is made. [Denisov and Denisova](https://doi.org/10.1103/PhysRevB.68.064301) · [Bétermin, Knüpfer and Nolte](https://doi.org/10.1007/s10955-020-02603-2) · [Bétermin, Šamaj and Travěnec](https://doi.org/10.1007/s13324-025-01076-4).
