# An all-total family between triangular numbers

Write $T(j)=j(j-1)/2$. For every multiple $k$ of three with $k\ge54$, every integer
$$
T(k-1)+4\le m<T(k)
$$
admits an avoiding coloring for every total $c>m$. In other words, there is an edge coloring of the countably infinite complete graph using exactly $c$ colors in which no infinite induced clique uses exactly $m$ colors.

The [ratio-25 theorem](https://github.com/tharunekam/math-work/blob/9774c87a05b1dda36b491f89a84f861afc1aa2d3/research/math-fleet/workers/w842/paired/large-target-sieve/affine-strip/TWENTY-FIVE.md) covers $c\le25m$. For $c\not\equiv m\pmod3$, use the [different-residue theorem](https://github.com/tharunekam/math-work/blob/9774c87a05b1dda36b491f89a84f861afc1aa2d3/research/math-fleet/workers/w842/paired/modulo-three/README.md). These sources credit Stacey and Weidl, Ranđelović, @ordinarybob and the W842 contributors. The following argument handles every $c>25m$ in the remaining residue class. The [W842 four-/six-vertex proof](https://github.com/tharunekam/math-work/blob/d6607bb0cc9cd60388bc0123cb2599cff384e92d/research/math-fleet/workers/w842/delivery/proofs/opg-exact-colorings-of-graphs.R2.H2.R1.H2.lean) already uses the isolated four-vertex palette with a loss of three. Here vertex-sharing, edge-disjoint supports give a uniform bound on the number of these losses in any selected anchor set. The argument extends the [four-role balanced construction](README.md) by identifying all three pairs of opposite edges of each retained four-vertex support.

## Coloring and avoiding the target

Choose the unique $h\in\{1,2,3\}$ with $x=m-h\equiv1\pmod3$. Take the least nonnegative $n\equiv2\pmod3$ with $T(n)+h\ge c$, put $q=\lfloor n/4\rfloor$, and let $e=(T(n)+h-c)/3$. Triangular numbers at orders $2\pmod3$ are $1\pmod3$, so $e$ is an integer. The least-order choice gives $c-h\ge T(n-3)+3$, hence $0\le e\le n-3\le4q$. Also $q\ge k$. Indeed,
$$
25(T(k-1)+4)-3-T(4k-1)=(9k^2-63k+242)/2>0.
$$

Place $q$ vertices in each of four roles among the $n$ finite anchors. Any other anchors serve as padding. The next section gives at least $4q$ four-vertex supports with one vertex in each role. No two share an edge, and no $S=k+2$ anchors contain $r=2k/3+1$ of them. Keep any $e$ of those supports. Start with a private color for each internal edge. In each retained support identify the colors on each of the three pairs of opposite edges, using a distinct color for each pair. Because the supports are edge-disjoint, a subset of $j$ anchors containing $b$ complete supports has $T(j)-3b$ internal colors. A partial support contains at most one edge from each opposite pair.

Give the infinite tail one new color. For $h=1$ use that same color on every attachment, giving a constant shift of one. For $h>1$ choose $h-1$ other fresh colors, assign them surjectively to the four roles, and use the assigned color from each anchor to the tail. Padding anchors may use any assigned color. The full palette has $T(n)-3e+h=c$ colors.

For an infinite subset with all attachment colors present, the shift is $h$. When $j\le k-1$ the internal count is at most $T(k-1)<x$. When $j=k$ or $j=k+1$ the internal count is $0\pmod3$, whereas $x\equiv1\pmod3$. At $j=S$, the internal count is at least $T(k+2)-3(r-1)=T(k)+1>x$. Every larger set contains an $S$-subset, so its internal palette contains more than $x$ colors as well. For $h>1$, if an attachment color is missing, every support is missing a vertex. The internal palette is rainbow. For every possible shift $i\in\{2,\ldots,h-1\}$, $T(k-1)<m-i<T(k)$, so this palette cannot reach $m$. A subset entirely in the tail uses one color.

## Enough edge-disjoint supports

In each role independently permute five copies of each of the $q$ labels across $M=5q$ positions. Two positions agree in a given role with probability $p=4/(M-1)$. They share an edge precisely when at least two role labels agree. By a union bound over the six pairs of roles, their conflict probability is at most $6p^2$. The expected number of conflicting position pairs is at most $48M/(M-1)<49$.

For a fixed set of $r$ positions, the sampled slots in each role form a uniform $r$-subset. Call a position set dense if its four sets of occupied labels have total size at most $S$. Choose an $S$-element set of labels containing the union. If it has role sizes $s_i$, the number of slot choices it permits is $\prod_i\binom{5s_i}{r}$. This product is maximized when the four $s_i$ differ by at most one, by log-concavity in the top argument. If a role cannot supply $r$ slots its term is zero. Summing over enclosing sets and over the $r$ positions bounds the expected number of dense sets by
$$
B(q)=\binom{4q}{S}
  \binom{5\lceil S/4\rceil}{r}^{4}
  \big/\binom{5q}{r}^{3}.
$$
The bound below proves $B(q)<1$. The expected sum of conflicts and dense sets is therefore less than 50. Some sample has at most 49 in total. Delete one position from each bad set or pair that remains. Deletion creates no new bad set. At least $5q-49\ge4q$ positions survive.

## Uniform binomial bound

Extend the binomial factors in $q$ by their falling products. Their logarithmic derivative satisfies
$$
(\log B)'(q)\le \frac{4S}{4q-S+1}-\frac{3r}{q}<0\quad(q\ge k),
$$
since $3r(4q-S+1)-4Sq=(k+1)(4q-2k-3)>0$. It suffices to bound $B(k)$.

For each $k_0\in\{54,57,60,63\}$, direct integer comparison gives $B(k_0)<1$. Put $k=k_0+12t$. The ratio $B(k+12)/B(k)$ is a quotient of two positive polynomials in $t$. An increment $(N,R)\mapsto(N+a,R+b)$ in a binomial coefficient contributes the ratio
$$
\frac{\prod_{i=1}^a(N+i)}
{\prod_{i=1}^b(R+i)\prod_{i=1}^{a-b}(N-R+i)}.
$$
Here the three increments are $(48,12)$, $(15,8)$ and $(60,8)$ with exponents $1,4,-3$, respectively. The [integer verifier](three-pair-bound.py) expands the products. In each residue class, every one of the denominator's 289 coefficients strictly exceeds the corresponding numerator coefficient. This proves $B(k+12)<B(k)$ for all nonnegative $t$, completing the induction.

Run `python3 -I three-pair-bound.py` from this directory to reproduce all four base comparisons and polynomial comparisons. The four initial offsets $T(k-1),\ldots,T(k-1)+3$ are covered by the [credited triangular families](https://github.com/tharunekam/math-work/blob/9774c87a05b1dda36b491f89a84f861afc1aa2d3/research/math-fleet/workers/w842/paired/affine-grid/symbolic-coverage.json). The full interval $[T(k-1),T(k))$ is therefore covered. The [two-pair theorem](TRIANGULAR-INTERVALS.md) gives complementary intervals.
