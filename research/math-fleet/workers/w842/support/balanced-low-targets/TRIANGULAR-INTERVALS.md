# Erickson avoidance on triangular intervals

Let $T(k)=k(k-1)/2$ and $U(k)=T(k+1)-2\lfloor3k/4\rfloor+1$. Fix an integer $k\ge74$. Each target $m$ in the ranges below admits a coloring using exactly $c$ colors and avoiding $m$ on every infinite induced clique, for every integer $c>m$.

| Order $k$ | Covered targets |
| --- | --- |
| $2\mid k$ or $3\mid k$ | $T(k-1)\le m<T(k)$ |
| Every $k$ | $T(k-1)\le m\le U(k)$ |

The [three-pair construction](THREE-PAIRS.md) handles $3\mid k$. For the other assertions we use the [balanced four-role construction](README.md) with two pairs of opposite edges in each support. The existing [near-ratio and different-residue results](https://github.com/tharunekam/math-work/blob/9774c87a05b1dda36b491f89a84f861afc1aa2d3/research/math-fleet/workers/w842/paired/large-target-sieve/affine-strip/TWENTY-FIVE.md) apply, with their original attributions. We may assume $c>25m$ and $c\equiv m\pmod3$. The two-pair argument itself only uses the first inequality. The [earlier triangular constructions](https://github.com/tharunekam/math-work/blob/9774c87a05b1dda36b491f89a84f861afc1aa2d3/research/math-fleet/workers/w842/paired/affine-grid/symbolic-coverage.json) cover the first four offsets in each interval, so take $m\ge T(k-1)+4$.

## Choosing the size and the supports

Choose $h\in\{2,3\}$ so $x=m-h$ and $T(k)$ have opposite parity. Let $n$ be the first order with $T(n)+h\ge c$ and $T(n)+h\equiv c\pmod2$. The triangular parity sequence repeats $0,0,1,1$. The preceding admissible order is at least $n-3$, and its total is at least two below $c$. Therefore
$$
0\le e=\tfrac12(T(n)+h-c)\le\lfloor(3n-8)/2\rfloor\le6q,
\qquad q=\lfloor n/4\rfloor .
$$
Since $c>25(T(k-1)+4)$ and $h\le3$, the inequality $T(4k-1)<c-h$ gives $q\ge k$.

Place $q$ anchors in each of four roles, with the other anchors as padding. Use an independent uniform permutation of seven copies of each label in each role, giving $M=7q$ four-vertex support positions. We identify colors on two pairs of opposite edges in each retained position. For instance, with role labels $A,B,C,D$, pair $AB$ with $CD$ and $AD$ with $BC$, using distinct colors. For each pair of positions, let $p=6/(M-1)$. Positions share a recolored edge exactly when they agree in at least one of $A,C$ and at least one of $B,D$. These two events are independent, giving conflict probability $(2p-p^2)^2\le4p^2$. The expected conflict count is at most $72M/(M-1)<73$.

For even $k$ use $S=k+2$ and $r=k+1$. For the bound $m\le U(k)$ use $S=k+1$ and $r=\lfloor3k/4\rfloor+1$. In each case fewer than one dense $r$-tuple is expected, as proved below. Thus some sample has at most 73 conflicts and dense tuples in total. Deleting one member of each surviving bad pair or tuple leaves at least $7q-73\ge6q$ positions. Keep any $e$ of them.

## Avoiding the forbidden palette

With private colors on all other internal edges the internal count on $j$ selected anchors is $T(j)-2b$, where $b$ is the number of complete retained supports. As in the [balanced construction](README.md), use one fresh tail color and surjectively assign $h-1$ further attachment colors to the four roles. All $n$ anchors together give $T(n)-2e+h=c$ colors.

If every attachment color occurs, the shift is $h$. At most $k-1$ anchors give fewer than $x$ internal colors. At $j=k$, parity excludes $x$. For even $k$, $T(k+1)$ has the same parity as $T(k)$, so $j=k+1$ also misses. At $j=S$, at most $r-1$ complete supports occur. In the even case $T(S)-2(r-1)=T(k)+1>x$. For $m\le U(k)$, the same lower bound is $U(k)-1>m-h$. Every larger set contains an $S$-subset and hence has more than $x$ internal colors. If an attachment color is missing, no support is complete. A nonempty choice of anchors then has rainbow internal edges, and each possible smaller shift $i$ satisfies $T(k-1)<m-i<T(k)$. The tail alone uses one color.

## Dense tuples

Put $a=\lfloor S/4\rfloor$ and $b=S\bmod4$. Counting enclosing $S$-sets of labels yields the upper bound
$$
D(q)=\binom{4q}S
\binom{7a}{r}^{4-b}\binom{7(a+1)}{r}^b
\big/\binom{7q}{r}^3.
$$
The counting and log-concavity argument is given in the [three-pair proof](THREE-PAIRS.md). The logarithmic derivative is at most $4S/(4q-S+1)-3r/q<0$ for $q\ge k$. Indeed $S\le k+2$, $r>3k/4$, and $4(k+2)k<(9k/4)(3k-1)$ for $k\ge74$; the margin increases with $q$ because $9k>4(k+2)$.

It remains to show $D(k)<1$. The [exact verifier](two-pair-bound.py) checks the first even $k$ in each residue modulo four ($74,76$), and all four initial orders ($74,75,76,77$) for the lower interval. For a step $k\mapsto k+4$ the three binomial top arguments increase by $16,7,28$ for the enclosing set, each role coefficient and the denominator, respectively. The sample increments are $4$ for the enclosing set and either $4$ or $3$ for the role and denominator coefficients. In each progression the verifier forms the exact numerator and denominator polynomials in $t=(k-k_0)/4$ for $D(k+4)/D(k)$. All 129 denominator coefficients strictly exceed the corresponding numerator coefficients, proving the inequality for every order in the progression. Run `python3 -I two-pair-bound.py` to reproduce the checks.

For orientation, the union in the table contains 406,723 of the 486,979 integers between 3,021 and 489,999. Prior results cover additional targets and overlap this family. The intervals give a lower asymptotic density of $5/6$ in target integers: four of each six orders give a full interval, and the other two give at least its first half. Each interval has length $k-1$, so the variation of lengths within a six-order group changes its covered fraction by $O(1/k)$.
