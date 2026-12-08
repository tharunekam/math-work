# Twin paths and exact occupied-label counts on the middle interval

Write $T(n)=n(n-1)/2$. For every $14\,303\le m\le64\,879$ and integer $c>m$, the constructions below give an exact $c$-edge-coloring of the countably infinite complete graph in which no infinite induced clique uses exactly $m$ colors, except for the 837 pairs in [residuals.json](residuals.json). The rows of that file are ordered pairs $(m,c)$. The [separate affine certificates](https://github.com/tharunekam/math-work/blob/36bc23d456b363a5574af6e1fbdb9d35634cf5fc/research/math-fleet/workers/w842/support/middle-affine-witnesses-20261208/README.md) verify those pairs, completing this entire interval.

The [near-ratio theorem](https://github.com/tharunekam/math-work/blob/9774c87a05b1dda36b491f89a84f861afc1aa2d3/research/math-fleet/workers/w842/paired/affine-grid/symbolic-coverage.json) applies through $R m$, with $R=40$ for $m\ge14303$ and $R=60$ for $m\ge27591$. The same credited record gives the different-residue construction. We can assume $c>Rm$ and $c\equiv m\bmod3$. The [uniform triangular intervals](https://github.com/tharunekam/math-work/blob/3f4068261bfb5e9b9abb2d51e18c69667052e52e/research/math-fleet/workers/w842/support/balanced-low-targets/TRIANGULAR-INTERVALS.md), [four further triangular offsets](https://github.com/tharunekam/math-work/blob/184bd474789f2e2324986b9ddc9447e84364d11e/research/math-fleet/workers/w842/support/balanced-low-targets/FOUR-SIX-BOUQUET.md), neighboring credited offsets, and the [96 intermediate-order bounds](https://github.com/tharunekam/math-work/blob/36bc23d456b363a5574af6e1fbdb9d35634cf5fc/research/math-fleet/workers/w842/support/middle-order-intervals-20261208/README.md) handle 48,144 targets. There are 2,433 left.

## Twin paths and the required capacity

We use the [twin-path construction](https://github.com/tharunekam/math-work/blob/e6081708b857c7691a1716b41c6561b2634935b4/research/math-fleet/workers/w842/support/twin-path-intervals-20261208/README.md) and the mixed four-/five-slot two-pair construction therein. Take $k$ with $T(k-1)\le m<T(k)$, $d=T(k)-m$ and $s=\lfloor(k-2)/(d+1)\rfloor$. Write $c-1=T(L)+p$ with $0\le p<L$. For $p\le L-\lceil L/s\rceil$, take a forest on $L$ groups of twins, with $p$ edges in paths of order at most $s$. Each represented pair of groups contributes one private color, with a possible second color on pairs of groups adjacent in the forest. In addition the tail supplies one color. A selection of $j$ groups has at least $1+T(j)$ and at most $1+T(j)+j-\lceil j/s\rceil$ colors. The lower bound exceeds $m$ at $j\ge k$, and the upper bound at $k-1$ is at most $T(k)+1-\lceil(k-1)/s\rceil<m$. The full graph uses $c$ colors.

For $p>L-\lceil L/s\rceil$, put $\delta=L-p<L/s$. Choose $h\in\{4,5\}$ with $m-h$ and $T(k)$ of opposite parity. Choose the first $n\ge L+1$ with $T(n)+h\equiv c\bmod2$. Then $n\le L+3$, and with $q=\lfloor n/4\rfloor$ the required nonnegative number of two-pair supports is $e=(T(n)+h-c)/2$. Because $c=T(L+1)+1-\delta$ and $T(n)-T(L+1)\le2n-3$,
$$
e\le n+(\delta+1)/2<4q+3+2q/s+1.
$$
Here $L\le4q+2$ and $s\ge3$. Integrality gives $e\le4q+3+\lceil2q/s\rceil$.

Set $S=k+1$ and $r=\lfloor(T(S)-(m-h)+1)/2\rfloor$. Use four roles of $q$ anchors, adding padding to order $n$. It suffices to retain $e$ supports, each with one vertex in every role, with disjoint recolored edges and with no $r$ supports contained in $S$ anchors. The two oppositely paired edge colors in each support reduce the internal palette by two exactly when all four vertices occur. With all attachment colors present, the internal target is $m-h$. At most $k-1$ anchors give fewer colors, and at $k$ anchors parity rules it out. At $S$ anchors the palette has at least $T(S)-2(r-1)>m-h$ colors, an inequality preserved on larger selections. Map the four roles onto $h-1$ fresh attachment colors. Use an assigned color on padding and another fresh color on the tail. If an attachment color is missing, no support is complete. The possible shifts $2\le i<h$ with an anchor present satisfy $T(k-1)<m-i<T(k)$. The tail alone uses one color. Thus the construction achieves the full total and avoids $m$.

## Bounding all larger orders

Let $q_0=\lfloor n_0/4\rfloor$ where $n_0$ is least with $T(n_0)\ge Rm-4$. Since $T(n)\ge c-h\ge Rm-4$, every required order has $q\ge q_0$. Each row of [plan.json](plan.json) gives $m$, a cutoff $Q\ge q_0$, a reserve $K$, and integer parameters $v,w$ specifying $x=v/20$, $Y=1/w$. Put $b=\lceil2q/s\rceil+K$, $M=4q+b$, and independently in each role permute five slots on $b$ labels and four on the other $q-b$. The verifier checks $(s-2)q_0\ge (K+1)s$, so $b\le q$ throughout.

The agreement probability for two positions in one role is $p_*=(12q+8b)/(M(M-1))$. With two pairs of opposite edges recolored the conflict probability is $(2p_*-p_*^2)^2$. Its expected count is at most
$$
2\left(\frac{12+8u}{4+u}\right)^2\frac{M_0}{M_0-1},
\qquad u=2/s+(K+1)/q_0,\quad M_0=(4+2/s)q_0+K.
$$
Indeed, $b/q\le u$, the ratio $(12+8u)/(4+u)$ increases, and $M\ge M_0$. The verifier compares this upper bound strictly with $K-3$.

For $q\ge Q$ put $y=Y Q/q$, $Z_i=1+y((1+x)^i-1)$ and $A=4+2/s$. The weighted occupancy argument in the twin-path proof bounds the expected number of dense $r$-sets by
$$
\frac{Z_4^{4(1-2/s)q}Z_5^{(8/s)q}(Z_5/Z_4)^{4(K+1)}}{x^{4r}y^S\binom{Aq+K}{r}^3}.
$$
The weighted generating polynomial counts the slots used by each label and marks that label by $y$ whenever the count is positive. Positivity bounds its degree-$r$ coefficient by evaluation at $x$ divided by $x^r$. Occupying at most $S$ labels across the four roles gives weight at least $y^S$. Summing over the possible $r$-sets of positions accounts for the third power in the denominator.

For $t\ge0$, $\log(1+t)-t/(1+t)\le t^2/(2(1+t))$ by differentiating both sides from zero. The factor $Z_5/Z_4$ decreases with $q$. Therefore the logarithmic derivative of the bound is negative if
$$
S+2Q\left[(1-2/s)\frac{z_4^2}{1+z_4}+(2/s)\frac{z_5^2}{1+z_5}\right]<\frac{3rAQ}{AQ+K},
\qquad z_i=Y((1+x)^i-1).
$$
For $q\ge Q$, multiplying the derivative by $q$ yields a left side where each relevant term has the form $q\,t_i^2/(1+t_i)$, $t_i=z_iQ/q$, which decreases. The lower bound $3rAq/(Aq+K)$ on the denominator's contribution increases. The verifier also bounds the expectation strictly below one at $Q$, rounding its positive numerator upwards to 128-bit dyadics and rounding the binomial top down to $4Q+\lfloor 2Q/s\rfloor+K$.

The expected sum of conflicts and dense tuples is less than $K-2$. There is a sample with at most $K-3$ such configurations. Delete one still-present position from each surviving bad configuration. At least $M-(K-3)\ge e$ supports remain, so every $q\ge Q$ is covered.

## Exact finite orders

For $q_0\le q<Q$, the verifier evaluates the integer number of dense sets for each degree choice it uses. If $a_j$ counts $r$-slot samples occupying exactly $j$ labels in one role and $b$ labels have five slots, then
$$
a_j=\sum_i\binom bi\binom{q-b}{j-i}\binom{4j+i}{r}
       -\sum_{t<j}a_t\binom{q-t}{j-t}.
$$
The first sum counts an enclosing $j$-set and a sample inside it. A sample occupying $t<j$ labels has exactly the indicated enclosing multiplicity. The verifier checks all $a_j\ge0$ and $\sum a_j=\binom Mr$. Convolving these counts across four roles and summing coordinates up to $S$ gives the exact dense-set numerator. Division by $\binom Mr^3$ gives its expectation. Add the exact conflict expectation $\binom M2(2p_*-p_*^2)^2$ and subtract the floor from $M$ to obtain a guaranteed capacity.

The verifier enumerates $4q_0-3\le L<4Q$ and $1\le\delta<\lceil L/s\rceil$. These contain all twin-path gaps for which the selected $q$ is below $Q$, since $L+1\le n\le L+3$. It keeps the required residue and lower ratio and computes each $n,q,e$ directly. Each recorded capacity is a sufficient bound from an actual integer calculation. Sorting the pairs above these capacities reproduces the 837 rows byte for byte after JSON parsing. There are 16 distinct targets in that list. The remaining 2,417 residual-path targets have no exceptional pair. Across 264 targets the finite-order calculation tests 6,732 role orders, 11,232 exact degree choices and 1,009,723 target–total pairs. Run `node verify.mjs` from this directory to reproduce the [receipt](replay.json). The command also checks the exact equality of the exceptional pairs and the keys of the affine witness file. Run `python3 -I ../middle-affine-witnesses-20261208/verify-affine.py` to check the 730 prime-plane, 93 random and 14 monochromatic colorings.