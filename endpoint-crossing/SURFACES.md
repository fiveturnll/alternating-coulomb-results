# Free ends, long gaps, and dense pieces at the candidate exponent

Following the [model and compact-gap bound](RESEARCH.md), lengths are in isolated-dimer units, energies are in their reciprocal length units, $p=r_2$, $d=1-1/p$, and $e_0=-d/2$. Write $b=8/5$.

**Results.** Every open piece of $n\ge3$ particles with internal gaps at most $b$ has total energy greater than $ne_0+1/160$. For odd $n\ge3$ the excess is greater than $1/125$. These bounds allow arbitrary internal disorder, including at the ends, and have no upper limit on $n$. Consequently an arbitrary finite open or even-periodic chain whose gaps are all in $(0,b]\cup[200,\infty)$ has energy at least $e_0$ per particle. Gaps strictly between $b$ and $200$ are also allowed when the eleven gaps immediately on each side of each such gap all lie in $[13/10,3/2]$. Thus a possible counterexample must contain an intermediate gap where the eleven-neighbor condition fails (including a missing neighbor at a free end).

There is a stronger estimate $U_{\rm open}>ne_0+1/32$ for $n\ge2$ capped pieces with their first and last $\min(11,n-1)$ internal gaps in $[13/10,3/2]$. As a result such pieces may be interspersed with arbitrary sparse pieces from RESEARCH.md across gaps of length at least 64. None of these assertions gives the global exponent boundary. In particular unrestricted arrays with intermediate gaps at irregular boundaries remain to be treated.

## Interactions across an opening

For either end of a cut let $s_0=0,s_1,\ldots$ be the successive distances going away from it. Put $A(t)=\sum(-1)^i e^{-s_i t}$, $R(t)=\sum e^{-s_i t}$. An absent side gives zero. On a nonempty side, $0\le A\le1$. Its transfer relation is $A=1-e^{-x t}A_{\rm next}$. For finitely many specified adjacent gaps, the smallest possible $A$ uses the smallest allowable odd gaps and the largest allowable even gaps, counting away from the cut. The maximum interchanges the choices. Indeed the derivative in gap $j$ has sign $(-1)^{j+1}$; the remaining alternating sum is nonnegative. Alternatively, pass intervals through the transfer relation; AlternatingEnds.lean proves that finite interval enclosure. A truncation after an even number of charges bounds $A$ below. These facts pass to half-lines with positive minimum spacing.

Across a gap $g$, the total cross-energy is
$$
 W(g)=\int_0^\infty e^{-g t}
 \left[\frac{t^{p-1}}{\Gamma(p+1)}R_L(t)R_R(t)-A_L(t)A_R(t)\right]dt .
$$
The nearest charges are opposite here. The repulsive double sum is finite for half-lines when $p>2$ and gaps are at least one. The signed expression follows first for finite sides; for infinite sides dominated convergence uses $0\le A\le1$. We may first raise every gap below 1 to 1, which lowers open-chain energy, as in RESEARCH.md. The periodic case can be recovered from long open sections.

## A long gap with controlled neighboring bonds

Assume eleven gaps on each side are in $[m,M]=[13/10,3/2]$, with all others at least 1. Each $A$ is at least $(1-e^{-mt})\sum_{j=0}^{5}e^{-j(m+M)t}$. For repulsion, an $i,j$ pair is at distance at least $g+k+(m-1)\min(k,11)$, $k=i+j$, with at most $k+1$ pairs. The difference of two inverse powers at $c+x$ and $g+x$ for $g\ge c=b$ decreases in $x$. Its value divided by $p$ decreases with $p$ because it equals $\int_c^g(u+x)^{-p-1}du$ and $c>1$. We can take $p_0=179/64<r_2$ for these repulsive bounds.

With $v=m+M$, $l_j=\min(j+1,11-j)$, define
$$
 C_s(z)=\sum_{j=0}^{10}l_j[(z+jv)^{-s}-2(z+jv+m)^{-s}+(z+jv+2m)^{-s}],
 \qquad R_s(z)=\sum_{k\ge0}\frac{k+1}{[z+k+(m-1)\min(k,11)]^s}.
$$
For $c\le g\le2$, $W'(g)\ge C_2(g)-R_{p_0+1}(g)\ge1/1000$. For $g\ge2$ a lower bound for $W(g)-W(c)$ is $C_1(c)-C_1(g)-(R_{p_0}(c)-R_{p_0}(g))/p_0$. bridge.py proves that this exceeds or equals $1/1000$ on the entire ray. It uses positive integral tails for the power sum, 13 intervals for the force, 15 intervals up to 48 for the difference, and a monotone tail beyond 48. Thus closing any such $g>b$ to $b$ strictly lowers energy regardless of both remote configurations. Changes to other eligible gaps leave these eleven-bond intervals intact.

## Closing a compact open piece into a periodic array

Let its $n-1$ internal gaps be in $[1,b]$. Adjoin the gap $c=b$ and repeat; for odd $n$ the charges have period $2n$. The previously proved compact estimate gives the periodic energy of $n$ particles at least $ne_0+\sum H(x_i,x_{i+1})$, with the sum over the cycle including $c$. For $h=2\log2$,
$$
 H(x,y)=h^{-1}\left\{\tfrac12[F(x/h)+F(y/h)]+G((x+y)/(2h))\right\}\ge0.
$$
Here $F=.19854 j_{p_L}-1.04945 v$, $G=.02852 j_{p_L}+.3717v$, $v(z)=(z-1)^2/z$, $j_s(z)=z^{-s}-1+s(z-1)$, and $p_L=91709/32768$. This follows by retaining the individually nonnegative neighboring-pair terms in the compact estimate in RESEARCH.md. The factor $h^{-1}$ converts back to dimer energy units. In addition there is an unused positive reserve.

The periodic energy of one block minus the open energy is exactly the interaction across $c$ of the $n$ particles on the left with the entire right half-line. Denote this by $W_n$. One counts rightward pairs starting in the block, with the Coulomb sum in neighbor order. If $W_\infty$ includes all particles from the left, $W_n=W_\infty-W_{\rm omitted}$, where the omitted particles form a half-line a further $n$ bonds away. Its nearest cross charges have equal sign for odd $n$, so $W_{\rm omitted}\ge0$. For even $n$ we always have $W_{\rm omitted}\ge-1/(c+n)$.

For the auxiliary result with controlled ends, use closure $c=3/2$. Lower-bound the finite charge factor by its first $\min(n,192)$ charges, and the infinite factor by its first 192. In both, the minimizing odd/even gap pattern uses the known end intervals and then $[1,b]$. Upper-bound repulsion by distances $c+s_i+s_j$ with $s_i=i+(m-1)\min(i,11)$, using a finite left side if $n<192$. For short blocks all internal gaps are controlled and the closure also belongs to the controlled range, so the repeated right side has at least eleven controlled bonds. For $n\ge192$ the same 192-charge lower bound and the full two-half-line repulsive upper bound are valid. packet_surface.py proves $-W_n>1/32$ throughout, independently of $H$.

## Arbitrarily disordered ends

To exploit the energy $H$ retained inside the compact piece, compare the two ends with reference bonds alternating between $a=11/10$ (first bond from each end) and $b=8/5$. Let $S_0=-W_{\infty,\mathrm{reference}}(c)$. In each half-line interpolate its individual bonds linearly from these reference values to the actual bonds, with interpolation parameter $u\in[0,1]$. For bond $j$ counting from one end, write $D_j$ for $c$ plus its prefix distance up to that bond. The derivative of $W_\infty$ in that bond is
$$
 -R_j+(-1)^j C_j .
$$
$R_j$ is the sum of cross distances to the power $-p-1$ between the suffix starting at depth $j$ and the opposite side. $C_j$ is the integral of $t e^{-D_j t}$ times the two corresponding alternating end factors. Both are nonnegative. The pointwise derivative is bounded in magnitude by $(c+j)^{-2}+\sum_{k\ge0}(k+1)(c+j+k)^{-p-1}$, summable in $j$ for $p>2$. This justifies integrating the derivatives even when all the bonds vary at once.

At interpolation parameter $u$, a reference value $x$ is between $(1-u)x+u$ and $(1-u)x+bu$. These intervals expand as $u$ increases. We may use the right endpoints of parameter subintervals to bound all derivatives throughout them. The prefix uses the corresponding sum of componentwise bounds. Repulsion is maximized by using every minimum bond and $p_L$; its minimum uses the maxima and $p_H=45855/16384$. Charge uses the transfer extrema described above with the opposite end and the suffix treated separately. For both ends these extremal sequences have period two, with a common two-step length for each bound. On integrating these bounds in $u$, a certified upper bound for the increase of $W_\infty$ from an actual gap $x$ at depth $j$ is the following piecewise linear function (overbars and underbars denote the respective integrated derivative bounds):
$$
 w_j(x)=
 \begin{cases}
 (a-x)(\overline C_j+\overline R_j),&j\ \text{odd},\ x\le a,\\
 (a-x)(\underline C_j+\underline R_j),&j\ \text{odd},\ x>a,\\
 (b-x)(\overline R_j-\underline C_j),&j\ \text{even}.
 \end{cases}
$$

For each half-line retain its first $M_0=192$ weights. Write $x=c+M_0$, $s=p_L+1$. The sum of the remaining possible increases is at most
$$
 D_{\rm tail}=\frac{a-1}{x}+(b-1)\left[
 \frac{x^{1-s}}{s-1}+\frac{2x^{2-s}}{(s-1)(s-2)}+
 \frac{x^{3-s}}{(s-1)(s-2)(s-3)}\right].
$$
For the charge bound take $\sum_{j>M_0}(c+j)^{-2}\le1/x$. Repulsion uses $1/(1-e^{-t})\le1+1/t$ twice and the integral bound for the remaining decreasing series in $j$.

For $n\ge385$ the first 192 energy terms from either end do not overlap. Subtract their local $H$ charges from the sum of $w_j$. To maximize this difference, the exact certificate uses 120 bins covering $[1,b]$ and integer arithmetic at scale $10^{12}$. On each bin take the upper value of a piecewise linear $w_j$, including its breakpoint if it is inside. For each pair of bins take the lower value of $H$ by a Taylor enclosure with $F''\ge-3$ and convex $G$, using $H\ge0$ as well. Start by deducting $H(c,x_1)$. At each subsequent position maximize the preceding integer score less the transition cost, then add the local upper value. Thus the integer maximum bounds every continuous assignment, including at bin edges. The maximum for one end is at most $-0.00862015$ (rounded upwards), and the tail per end is less than $0.00275922$. The certified bound
$$
 S_0-2(\text{maximum}+D_{\rm tail})-\frac1{c+385}>1/160
$$
applies to all $n\ge385$. Removing the last loss for odd $n$ gives $>1/125$.

For $3\le n\le384$ combine the weights for the actual shared coordinates at depths $j\bmod n$ and $-j\bmod n$, including $c$ each time the residue vanishes. Each cyclic $H$ cost is used once. For even $n$ the omitted half-line can be bounded more precisely. Its nearest distance $z$ lies in $[c+n,c+bn]$. Two uniform sides spaced by $b$ give a repulsive lower bound. The charge upper bound comes from the maximal alternating end with gaps $(b,1,b,1,\ldots)$ on each side. finite_surface.py uses eight subintervals in $z$.

For the remaining small even sizes, short_surface.py bounds $W_n$ directly. With an infinite end of first span $v$ and a finite end of first span $u$, put $D$ for their common extremal two-step distance. The unsigned or signed finite end with $m$ particles equals its infinite-end expression times $1-e^{-\lfloor m/2\rfloor Dt}$, plus $e^{-\lfloor m/2\rfloor Dt}$ if $m$ is odd. For a right-side derivative at depth $j$, the opposite finite leg has $n$ particles. For a left-side derivative $j<n$, the finite suffix has $n-j$. Even $n$ ensures the reference half-lines agree with the repeated finite reference cell, so its exact reference surface is $S_0(c)-S_0(c+n(a+b)/2)$. The repulsive difference divided by $p$ decreases with exponent as in the single-gap estimate. There are 12 interpolation stages; the finite left has no discarded tail. Beyond depth 80 on the right one may bound each repulsive derivative by $n\sum_{k\ge0}(c+j+k)^{-s}$, then integrate the decreasing remainder in $j$. The same cyclic integer maximization gives the stated lower bound for these sizes.

## Enclosures of the derivative kernels

The certificate needs $H_e(d,D)=\sum_{k\ge0}(d+kD)^{-e}$ and $L_e(d,D)=\sum_{k\ge0}(k+1)(d+kD)^{-e}$. They are positive Laplace integrals with multipliers $1/(1-e^{-Dt})$ and its square. For $z>0$,
$$
 1/z+1/2\le (1-e^{-z})^{-1}\le 1/z+1/2+z/12.
$$
To verify this, put $y=z/2$ and expand $\sinh y$ and $\cosh y$. The lower estimate follows from $y\cosh y\ge\sinh y$, and the upper one from $y\cosh y\le(1+y^2/3)\sinh y$ coefficient by coefficient. Squaring these positive estimates bounds the second multiplier. Integrating powers of $t$ gives h_tail and l_tail in disordered_surface.py. Removing the first $K$ shells of $L_e$ leaves $K H_e(d+KD,D)+L_e(d+KD,D)$. For two charge factors of widths $u,v$, the head is a finite difference of inverse powers. In the remainder we use
$$
 ut e^{-ut/2}\le 1-e^{-ut}\le ut(1+e^{-ut})/2 ,
$$
by midpoint and trapezoid bounds for the integral of an exponential on $[0,u]$. Multiplying the two positive estimates converts the remainder at exponent $s$ into ordinary sums at $s+2$ with factor $s(s+1)uv$. One-factor finite-leg terms use the same computation at $s+1$. Outward-rounded rational arithmetic encloses each expression. No floating-point evaluations are used in the decisions.

## Combining dense pieces and vacuum gaps

First suppose all gaps are in $(0,b]\cup[G,\infty)$ with $G=200$. After bringing subunit gaps up to 1, divide the chain across the gaps at least $G$. Parts with at least three particles have the surface reserve proved above. The others are monomers and dimers.

Remove one dense part $C$ of $n\ge3$ particles at a time. When $n$ is even, its removal leaves the remaining charges in alternating order and preserves the interactions across the removed part. Its interaction with either exterior side has attractive magnitude at most $\int e^{-Gt}A_C(t)dt$, with the part viewed from that side. For even $n$, $A_C(t)$ is at most $a_\infty(t)=(1-e^{-bt})/(1-e^{-(1+b)t})$. Since $a_\infty(t)\le b/(1+b)+bt$, the total loss from both exteriors is at most $2b/[(1+b)G]+2b/G^2<1/160$.

When $n$ is odd, split the two exteriors into separate open intervals. Their nearest charges have equal sign. Let $w\le(n-1)b$ be the span of $C$, and let $A_C^L,A_C^R$ be its two charge factors. The total adverse Coulomb interaction, after including the favorable exterior-exterior interaction, has integrand
$$
 u A_C^L+v A_C^R-uv e^{-wt},\qquad 0\le u,v\le e^{-Gt}.
$$
An empty exterior contributes zero. Both end factors of an odd part are at least $e^{-wt}$ by pairing all but the last term. The integrand is therefore increasing in $u,v$; bound each by $e^{-Gt}$. With $D=1+b$ we have $A_C^{L,R}\le a_\infty+(1-a_\infty)e^{-(n-1)Dt/2}$ by the alternating extremum, and $a_\infty\ge b/D$ by concavity. Adding the integrals and subtracting the exterior credit gives a loss at most
$$
 \frac{2b}{DG}+\frac{2b}{G^2}
 +\frac{2}{D[G+(n-1)D/2]}-\frac1{2G+(n-1)b}
 \ \le\ \frac{3}{2G}+\frac{2b}{G^2}<1/125 .
$$
For the middle comparison put $z=(n-1)/G$. The difference of the $z$-dependent part from its value at zero is $z[-1/(1+Dz/2)+b/(2(2+bz))]\le0$ since $b\le3$. All discarded repulsive interactions were nonnegative. Thus every removal is covered by that part's own reserve. Upon completion the remaining chains satisfy the previous sparse estimate ($G\ge16$). A simpler independent bound is to cut twice at cost $\le2/G$ and use $G\ge320$ with the parity-independent reserve. The same two cuts prove the auxiliary gap-64 result from a reserve $>1/32$.

In a periodic array each energy bound follows by cutting arbitrarily many periods and taking the energy per particle limit. If there are intermediate gaps to close, the open section may start just after one marked gap and end just before its translated copy, so every remaining marked gap retains its required neighbors. Distinct eligible gaps do not occur in each other's eleven controlled neighbors. Close them successively before applying the two-range result. Energy comparison is on the free-energy scale at the crossing.

## Verification scope and remaining question

Run bridge.py, packet_surface.py and verify_packets.py (NumPy required only for bounded integer maxima). The last script rechecks the inherited local coercivity certificate and calls the large-size, cyclic finite-size and finite-leg certificates. For $3\le n\le384$ the smallest final lower bound exceeds 0.00632734, at $n=62$; the large-size bound exceeds 0.00628124. audit_surfaces.py independently checks 52 open energies from the original coordinates and 18 long-gap moves using outward powers. Lean 4.19.0 checks the end-transfer enclosure and the odd-piece exterior credit in AlternatingEnds.lean. The analytic surface proof as a whole is not formalized.

The constants $200$ and $8/5$ are sufficient scales. Moderately wide gaps at irregular interfaces are treated under further hypotheses in the [marked-gap comparison](ISOLATED.md). The unrestricted finite-chain inequality remains open.
