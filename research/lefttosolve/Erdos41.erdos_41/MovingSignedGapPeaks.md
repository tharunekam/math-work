# Extreme gaps in arbitrary moving rank intervals

This finite argument extends FiniteNormalizedGapGrowth.md from prefixes to moving intervals. Write $\Delta_i=f(i+1)-f(i)$ for an increasing nonnegative integer $B_3$ sequence, or a finite row available through rank $N$. Let $m\ge1$, $m2^q\le N$, and put

$$
 G=\max_{m\le i<N}\frac{\Delta_i}{(i+1)^2}.
$$

For all sufficiently large $q$, uniformly in $m$ and the row,
$G\log(2+G)\ge c q$. Under the additional condition $f(i)\le[d(i+1)]^3$, there are at least $c_d q$ distinct ranks $i$ in this moving interval with
$\Delta_i\ge c_d q(i+1)^2$. This concerns individual extreme gaps. The separate moving first-moment result controls the total mass carried collectively by large gaps.

## A common integer window after recentering

Put $a_j=f(m+j)-f(m)$ and $t=\lfloor q/24\rfloor$. Take $t\ge4$. Use $H=m^3 2^{24t}$ and the consecutive doubling ranks

$$
 r_j=16m\,2^{8t+j},\qquad 0\le j<2t .
$$

The row contains every $a_{2r_j}$. For integer $r$ in this band call it good if $a_{2r}\ge2a_r$, and set

$$
 B_r=\max_{r/2\le i<2r}\frac{a_{i+1}-a_i}{(m+i+1)^2}.
$$

At each rank $x\ge3$, the unordered triples from $a_0,\dots,a_x$ give
$\binom{x+3}{3}\le3a_x+1$, hence $a_x\ge x^3/36$. In particular $a_{r/2}>H$. The row is finite and these bounds use only entries present in the indicated interval.

Take a good $r$ and each pair $r/2\le i\le j<r$. With $s=a_i+a_j$, one has $s-H>a_j$ and $s\le a_{2r}$. Every consecutive gap contributing positive length to $(s-H,s]$ has index between $r/2$ and $2r-1$ and length at most $9B_r r^2$. If this interval contains $u$ row entries, its length is at most $(u+1)9B_r r^2$. Every such entry $a_\ell$ exceeds $a_j$. All integers $s-a_\ell$ belong to $[0,H)$. They are distinct across all triples and all chosen scales. Equality gives two equal ordinary three-sums, and the negative entry in the first triple exceeds its own two positive entries, so it equals the other negative entry. The sorted positive pairs then match. The positive index blocks for different $r$ are disjoint.

There are at least $r^2/8$ pairs, each supplying at least $\max(0,H/(9B_r r^2)-1)$ integers. Thus a good scale uses at least $H/(72B_r)-r^2/8$ integers. The geometric sum of $r_j^2$ is below $H$ for $t\ge4$. Consequently

$$
 \sum_{r\ {\rm good}}\frac{1}{B_r}\le144.
$$

## Counting good doublings

Suppose $a_x\le D x^3$ on these ranks and their doubles, with $D\ge1$. The already established lower bound gives $a_{2r}/a_r\le288D$. If $g$ of the $2t$ scales are good, multiplication over these consecutive doublings gives

$$
 \frac{8^{2t}}{36D}
 \le \frac{a_{2^{2t}r_0}}{a_{r_0}}
 \le 2^{2t}(144D)^g .
$$

For the unconditional maximum bound, every $x$ considered is at least $m$, and summing its first $x$ translated gaps gives $a_x\le xG(m+x)^2\le4Gx^3$. Take $D=\max(1,4G)$. As $B_r\le G$, the harmonic bound gives $g\le144G$. The doubling product therefore implies $q\le C(1+G)\log(2+G)$, and for sufficiently large $q$ it forces $G\ge1$.

The same moving estimate counts distinct spikes without any cubic upper bound. Fix an integer $G\\ge1$ and use $h=\\lceil\\log_2(4608G)\\rceil$ and $t=1+\\lfloor (1+162G)h/4\\rfloor$. The integer moving bound in MovingSignedPeakBound.lean forces a gap strictly above $G(i+1)^2$ in every rank window $[a,a2^{24t})$, since $h+162Gh<4t$. Tile $[m,m2^q)$ by consecutive complete windows of this length. Their half-open rank intervals are disjoint, so the number of distinct such gap indices is at least $\\lfloor q/(24t)\\rfloor$, with $24t\\le 6(1+162G)h+24$. This gives $\\gg q^{2/3}/\\log q$ distinct ranks at any fixed positive constant times the cube-root normalized threshold, without a cap or any assumption controlling the very largest gaps. MovingSignedUncappedCounts.lean gives the list of distinct witnesses and their individual subwindows. Its formal replay depends on the moving signed peak proof.

Under the cubic cap take $D=27d^3$, since $a_x\le f(m+x)\le[d(m+x+1)]^3\le (3dx)^3$ for $x\ge m$. The product bound now gives $g\ge c_d q$ for sufficiently large $q$ depending only on $d$. At least $g/2$ good scales have $B_r\ge g/288$. Pick a maximizing index at each such scale. A given index is in at most two of the half-open ranges $[r/2,2r)$, giving at least $g/4$ distinct original ranks with the asserted large gaps.

## Limit laws at the growing extreme-gap scale

For each moving window, place mass $1/q$ at $B_r/q$ for each of its good scales and let $\\nu_q$ be the resulting finite measure on $[0,\\infty]$. The positive mass of these measures under a fixed cubic cap is uniform for all sufficiently large $q$. The exact reciprocal identity is

$
 \\int z^{-1}\\,d\\nu_q(z)=\\sum_{r\\text{ good}}B_r^{-1}\\le144 .
$

Use $1/0=+\\infty$ and $1/(+\\infty)=0$. For every weak limit $\\nu$ as $q\\to\\infty$, lower semicontinuity gives $\\int z^{-1}d\\nu\\le144$ and $\\nu(\\{0\\})=0$. In particular, if $F(s)=\\nu([0,s])$, integration in the order $z$ then $s$ yields $\\int_0^1 F(s)\\,ds/s^2\\le144$, and $F(s)=o(s)$ as $s\\downarrow0$. The latter follows from $F(s)/s\\le\\int_{(0,s]}z^{-1}d\\nu(z)$ and continuity of the integral on decreasing sets. At finite width the uniform estimate is $\\nu_q([0,s])\\le144s$. No limit interchange is needed for this finite estimate. These statements concern block maxima at the growing normalization $q$ times the squared rank. Mass may remain at infinity in this compactification.

MovingSignedReciprocal.lean gives the integer reciprocal-budget formulation with an arbitrary common rounding parameter. MovingSignedDistinctPeaks.lean implements distinct representative ranks by selecting one parity of dyadic scale indices. Kernel replay for these two modules is tracked separately.

This proof is recorded in mathematical prose. The independently kernel-checked weighted sliding-window inequalities and moving first-moment results are in SlidingLocationMass.lean and UniformMovingRankTail.lean. The extreme-gap bound leaves the cubic existence question open.
