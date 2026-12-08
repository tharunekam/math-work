# Extended three-pair intervals for Erickson avoidance

Write $T(j)=j(j-1)/2$. For every $k\ge54$ divisible by three, put $L=\lfloor5k/8\rfloor$. For every integer
$$
T(k-1)+5\ \le\ m\ \le\ T(k+2)-3L+1
$$
and every integer $c>m$, there is an edge coloring of the countably infinite complete graph with exactly $c$ colors such that no infinite induced clique has exactly $m$ colors.

The [original three-pair proof](https://github.com/tharunekam/math-work/blob/d07739e1d9834108600adc95cfec7a800e766dc6/research/math-fleet/workers/w842/support/balanced-low-targets/THREE-PAIRS.md) gives the interval from $T(k-1)+6$ through $T(k)-1$ by excluding sets of $2k/3+1$ positions. We exclude sets of $L+1$ positions using the minimum order forced by $c>25m$. This gives the stated upper endpoint. In the window $3021\le m\le489999$ the extended family contains 182,628 targets, including 21,964 outside the original three-pair intervals. Other constructions may cover some of those targets.

## Reduction to balanced supports

The [ratio-25 theorem](https://github.com/tharunekam/math-work/blob/9774c87a05b1dda36b491f89a84f861afc1aa2d3/research/math-fleet/workers/w842/paired/large-target-sieve/affine-strip/TWENTY-FIVE.md) handles $c\le25m$. The [different-residue construction](https://github.com/tharunekam/math-work/blob/9774c87a05b1dda36b491f89a84f861afc1aa2d3/research/math-fleet/workers/w842/paired/modulo-three/README.md) handles $c\not\equiv m\pmod3$. For $m=T(k)+2,T(k)+3$, use the all-total triangular-offset result of @ordinarybob recorded in the [coverage ledger](https://github.com/tharunekam/math-work/blob/9774c87a05b1dda36b491f89a84f861afc1aa2d3/research/math-fleet/workers/w842/paired/affine-grid/symbolic-coverage.json).

Now $c>25m$ and $c\equiv m\pmod3$. Choose the unique $h\in\{2,3,4\}$ with $x=m-h\equiv1\pmod3$. Let $n$ be the least nonnegative order congruent to $2$ modulo three with $T(n)+h\ge c$, and put $q=\lfloor n/4\rfloor$. Then
$$
q\ge 6k/5.
$$
Indeed, if $q<6k/5$ then $n\le4q+3<24k/5+3$. Writing $u=k-54$, we have
$$
50\big[25(T(k-1)+5)-4-T(24k/5+3)\big]
=49u^2+2817u+16384>0,
$$
contradicting $T(n)+h\ge c$. In particular $n-3$ is admissible as an order in the same residue class. Minimality and congruence give $c-h\ge T(n-3)+3$. Thus the required number of supports is an integer
$$
0\le e=\frac{T(n)+h-c}{3}\le n-3\le4q.
$$

Use four roles of $q$ anchors and $n-4q$ padding anchors. We prove below that there are at least $4q$ edge-disjoint four-vertex supports, one anchor per role, such that no $S=k+2$ anchors contain $r=L+1$ complete supports. Keep any $e$ supports. Start with a private color per anchor edge. Within each retained support, give each of its three pairs of opposite edges a common color private to that pair. A subset containing $j$ anchors and $b$ complete supports uses exactly $T(j)-3b$ internal colors. Each opposite pair contributes one lost color exactly when all four endpoints occur, and edge-disjointness makes these losses additive.

Give the tail one fresh color. Assign $h-1$ other fresh attachment colors surjectively to the four roles and use the role color on edges from each anchor to the tail. Padding may use any assigned attachment color. The full coloring uses exactly $T(n)-3e+h=c$ colors. Every infinite subset contains infinitely many tail vertices.

If all attachment colors occur, the internal palette would need to equal $x$. Up to $k-1$ anchors give at most $T(k-1)<x$. For $k$ or $k+1$ anchors the internal palette is $0\pmod3$, since $k$ is a multiple of three. At $S$ anchors the internal palette is at least $T(k+2)-3L>x$, and every larger anchor set contains an $S$-subset.

If an attachment color is missing then at least one role is absent. Each retained support is incomplete, so the internal palette is triangular. For a nonempty anchor set the shift $i$ satisfies $2\le i\le h-1\le3$. When $m\le T(k)+1$, we have $T(k-1)<m-i<T(k)$. When $m\ge T(k)+4$, we have $T(k)<m-i<T(k+1)$. For the upper inequality, use $m-i\le T(k)+2k-3L<T(k)+k$, since $L>5k/8-1$ and $k\ge54$. The two intervening values of $m$ were covered above. A subset wholly in the tail uses one color. These cases exhaust the infinite subsets.

## Expected deletions

Independently in each role, uniformly permute five slots per label onto $M=5q$ positions. A pair of positions agrees in a specified role with probability $4/(M-1)$. To share an edge it must agree in a pair of roles. The expected number of conflicts is at most
$$
\binom M2\,6\left(\frac4{M-1}\right)^2=\frac{48M}{M-1}<49 .
$$

Call an $r$-set of positions dense if it occupies at most $S$ labels in all four roles. Enclose those labels within an $S$-set. For role sizes $s_1,\ldots,s_4$ the numerator of the probability bound for a fixed $r$-set of positions is $\prod_i\binom{5s_i}{r}$. Each role samples an independent uniform $r$-set of slots. The product is maximized by balanced role sizes. Indeed, on the positive range $\binom{a+1}{r}/\binom ar=(a+1)/(a+1-r)$ decreases in $a$. Applying this five times shows that transferring a label from a larger to a smaller role does not decrease the product when their sizes differ by at least two. A vanishing factor already gives the trivial lower value zero.

Write $S=4s+d$ with $0\le d<4$ and put $D=\binom{5s}{r}^{4-d}\binom{5(s+1)}{r}^{d}$. Summing over the enclosing sets and the sets of positions bounds the expected number of dense sets by
$$
B(q)=\frac{\binom{4q}{S}D}{\binom{5q}{r}^{3}}.
$$
The next section gives $B(q)<1$. Some sample therefore has at most 49 conflicts and dense sets combined. Delete one still-present position from each surviving bad pair or set. Deleting positions creates no new bad pair or set, leaving at least $5q-49\ge4q$ positions. Padding anchors do not belong to any support, so the dense-set exclusion also applies to $S$-sets with padding.

## Exact bound on the dense sets

Use the falling products to extend the two binomial factors in $q$ to positive real values on $q\ge6k/5$. The logarithmic derivative of $B$ is at most
$$
\frac{4S}{4q-S+1}-\frac{3r}{q}<0 .
$$
Indeed, $3r(4q-S+1)-4Sq$ increases in $q$ since $r>5k/8$ and $S=k+2$. At $q=6k/5$, substituting $5k/8$ for $r$ gives the positive lower bound $3k(31k-153)/40$. Thus it suffices to prove
$$
E_k=\binom{\lceil24k/5\rceil}{S}D\big/\binom{6k}{r}^3<1 .
$$

For the 142 multiples of three from 54 to 477, direct comparisons of integers give $E_k<271/1000$, with maximum at $k=54$.

For $k\ge480$, the positive-coefficient estimate $\binom ab\le (1+z)^a/z^b$ at $z=5/19$ gives
$$
\binom{\lceil24k/5\rceil}{S}
\le(24/19)^{24k/5+1}(19/5)^{k+2}.
$$
Also $D\le2^{5S}$. For a binomial random variable with $6k$ trials and success probability $5/48$, $L$ is a mode because $\lfloor(6k+1)5/48\rfloor=\lfloor5k/8\rfloor$, as the fractional part of $5k/8$ is at most $7/8$. Its mode has probability at least $1/(6k+1)$. Since $r=L+1\le3k$, we obtain
$$
\binom{6k}{r}\ge\binom{6k}{L}
\ge (48/43)^{6k}(43/5)^{5k/8-1}/(6k+1).
$$
Together these inequalities give $E_k\le C(6k+1)^3 A^k$ with
$$
C=(24/19)(19/5)^2\,2^{10}(43/5)^3<12000000,
\qquad
A^{40}=(24/19)^{192}(19/5)^{40}\,2^{200}(43/48)^{720}(5/43)^{75}<(11/12)^{40}.
$$
At $k=480$, $12000000(6k+1)^3(11/12)^k<1/4$. This envelope decreases thereafter because its consecutive ratio is at most $(11/12)(2887/2881)^3<1$. Hence $E_k<1$ for every required order.

Run `python3 -I three-pair-upper-bound.py` from this directory to reproduce the finite comparisons, rational constants and interval counts. [Integer verifier](three-pair-upper-bound.py)
