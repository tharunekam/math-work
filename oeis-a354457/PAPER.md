# Equal products in two disjoint sets of factors

For $n\geq 2$, let $a(n)$ be the least common product of two disjoint sets of $n$ positive integers. Let $b(n)$ be the least $M$ such that $M^2$ is a product of $2n$ distinct positive integers. Jon E. Schoenfield conjectured on May 12, 2024, that $a(n)=b(n)$ for every $n\geq2$. The following theorem establishes equality for the entire sets of admissible products. [OEIS A354457](https://oeis.org/A354457)

The forum contributor **mathe** also suggested this comparison on May 12, 2024, and subsequently reported finite computations through $n=34$. The available timestamps do not establish priority within that day. [Conjectural observation](https://bbs.emath.ac.cn/forum.php?mod=viewthread&tid=19390&page=3#pid100335) · [Finite computation](https://bbs.emath.ac.cn/forum.php?mod=viewthread&tid=19390&page=5#pid100367)

**Theorem.** Suppose $n\geq2$ and $2n$ distinct positive integers have product $M^2$. Then there exist two disjoint sets of $n$ positive integers, each with product $M$.

The conclusion allows a change of factors. For example, $1,2,8,9$ have product $12^2$, yet no two of them have product 12. This freedom will let us lower some prime exponents to obtain two disjoint sets, then raise exponents until both products equal $M$. The restriction on $n$ is necessary. For $n=1$, the distinct integers 1 and 4 have product $2^2$, while the only singleton with product 2 is $\{2\}$.

## Exponent vectors and compression

List the distinct prime divisors of $M$ as $p_1,\ldots,p_d$, and put $v_i=v_{p_i}(M)$. Every input factor divides $M^2$, so it is determined by its vector of exponents at these primes. The input becomes a set $U\subseteq\mathbb N^d$ of size $2n$. For a finite set $S$ of such vectors, write $m_i(S)=\sum_{x\in S}x_i$ for its total in coordinate $i$. Additivity of prime exponents gives $m_i(U)=2v_i$ for each $i$. The vector of zeros represents the allowed factor 1.

For any row of vectors, its coordinate totals are the exponents in the product of that row. Thus a row product divides $M$ precisely when all of its totals are at most the corresponding coordinates of $v$. It suffices to work in this one finite-dimensional lattice throughout the proof. Every vector constructed there decodes to a positive integer using the original primes, even if its particular combination of exponents was absent from the input.

Consider all finite sets $D$ with $|D|=|U|$ and $m_i(D)\leq m_i(U)$ for every $i$. The set $U$ itself is admissible. Choose one minimizing the nonnegative integer $\sum_i m_i(D)$. This $D$ is a *downset*, meaning that $x\in D$ and $0\leq y\leq x$ coordinatewise imply $y\in D$. Indeed, if such a $y$ were absent, replacing $x$ by $y$ would preserve the number of distinct vectors. Every coordinate total would weakly decrease and at least one would strictly decrease, contradicting minimality. The coordinate totals of $D$ can be odd even though those of $U$ were even.

## Rounding a downset into two equal rows

We will split any downset $D$ of size $2n$ into rows $A,B$ of size $n$ for which $|m_i(A)-m_i(B)|\leq1$ at every coordinate. Start by pairing all the points so that the difference within every pair has the form $e_i$ or $e_i-e_j$, up to sign. Here $e_i$ is a coordinate unit vector.

The empty set needs no pairs. In a nonempty even-sized downset choose a point $x$ of maximum height $H=\sum_i x_i$. At least two points are present, so $H>0$. Choose a positive coordinate of $x$ and put $y=x-e_i$. The downset contains $y$. Any point of $D$ strictly above $y$ has height at least $H$ and at most $H$. It must therefore be an immediate successor $y+e_j$ and must be maximal in $D$.

If $y$ has a second successor $z=y+e_j$, pair $x$ with $z$. Both are maximal, so deleting them leaves a downset. If $x$ is the only successor, pair $x$ with $y$. Deleting both again leaves a downset, as every point lying strictly above $y$ was deleted. The first pair has difference $e_i-e_j$ and the second has difference $e_i$. Induction on the even cardinality pairs all of $D$.

Introduce a dummy label $*$ and set $e_*=0$. Now every pair can be ordered to have difference $e_i-e_j$, allowing $j=*$. Make a multigraph on the labels with one edge $ij$ per pair. Assigning one point of each pair to each row guarantees the cardinalities. The two possible assignments contribute opposite differences to the row totals. Orienting the corresponding edge chooses which difference to use. Explicitly, if a pair is ordered as $(x,y)$ with $x-y=e_i-e_j$, the orientation from $i$ to $j$ puts $x$ in the first row. It adds one at the tail and subtracts one at the head when computing the first row's totals minus the second row's totals. Reversing the orientation interchanges the two points. A contribution at the dummy label has zero effect on the exponent vector.

Every finite multigraph admits an orientation whose outgoing and incoming degrees differ by at most one at every vertex. To see this, induct on the number of edges. If two edges share an endpoint, write them as $su$ and $ut$ and replace them by one edge $st$. Orient the smaller multigraph inductively, then expand the new edge to a directed path through $u$ in its chosen direction. The two contributions at $u$ cancel, and the net contributions at the endpoints agree with those of the replacement edge. This calculation also covers coincident endpoints and loops. If no two edges share an endpoint, any orientation works, since an isolated loop contributes zero and every other vertex meets at most one edge.

Use this orientation to assign the points of every pair to the rows. The difference $m_i(A)-m_i(B)$ is the signed degree at label $i$, so its absolute value is at most one. Since the two totals sum to $m_i(D)$, each is at most $\lceil m_i(D)/2\rceil$. Compression gave $m_i(D)\leq 2v_i$. Consequently the rows are disjoint, each has size $n$, and each has coordinate totals bounded by $v$.

## Raising the row products to the target

It remains to reach the bounds exactly. For rows whose totals are at most $v$, define the **deficit** to be $\sum_i (v_i-m_i(A)+v_i-m_i(B))$. If it is positive, choose a deficient coordinate $i$ and call a deficient row $A$, interchanging the labels if necessary. Put $g(x)=x+e_i$. Call $t$ a terminal point of a finite set $S$ if $t\in S$ and $g(t)\notin S$. Every nonempty finite set has a terminal point, since any point maximizing its $i$-coordinate is terminal.

If a point of $A$ is terminal in $A\cup B$, move it one step forward. This increases $m_i(A)$ by one, leaves all other totals unchanged, and preserves cardinality and disjointness. Otherwise every terminal point of the union belongs to $B$. If $B$ is deficient as well, move one of its terminal points. We may therefore assume that $m_i(B)=v_i$ and every point of $A$ has its successor in the union.

Choose $x\in A$ whose successor lies in $B$. Such a point exists by taking a terminal point of $A$ itself. Exchange $x$ and $g(x)$ between the rows. This gives $A$ one unit and takes one unit from $B$ in coordinate $i$. If $B$ has a terminal point $t\ne g(x)$ of the original union, it remains in $B$ after the exchange. Move $t$ to $g(t)$ to restore the lost unit. The exchange preserved the union, so this last move enters an unoccupied position. The total deficit has decreased by one.

We show that one can always choose the exchange and a distinct terminal point in this last case. Suppose every choice is obstructed. Then every successor in $B$ of a point of $A$ must coincide with every terminal point of the union. There is at least one of each, so they all coincide at a single point $t\in B$. Consequently both $S=A\cup B$ and $T=A\cup\{t\}$ are closed under $g$ except at $t$. For $T$, this follows because a successor of an $A$-point belongs either to $A$ or to the sole possible exit $t$.

Here is the counting identity that rules out this obstruction. Let $E$ be a finite set of size $k$ containing $t$, suppose $g$ is injective, and assume $g(E\setminus\{t\})\subseteq E$. Write $f(x)=x_i$ and $h=f(t)$, so $f(g(x))=f(x)+1$. The image has size $k-1$ and omits exactly one point $b$ of $E$. Summing $f$ over the image in these two ways gives $f(b)=h-k+1$. Doing the same for $f^2$ gives
$$
\sum_{x\in E} f(x)^2-f(b)^2
 = \sum_{x\in E} f(x)^2-h^2
   +2\left(\sum_{x\in E}f(x)-h\right)+(k-1).
$$
After cancellation and substitution for $f(b)$, this becomes
$$
2\sum_{x\in E} f(x)=k(2h+1-k).
$$

Apply the identity to $S$, of size $2n$, and $T$, of size $n+1$. With $u=m_i(A)$ and $w=m_i(B)$, the two equalities read
$$
2(u+w)=2n(2h+1-2n),\qquad
2(u+h)=(n+1)(2h-n).
$$
Eliminating $h$ gives $u-w=n(n-2)\geq0$. This contradicts $u<v_i=w$. Hence a permitted move exists whenever the deficit is positive. Induction on the deficit produces two disjoint rows of size $n$ with every coordinate total equal to $v_i$.

## Example and equality of the minima

Return to $M=12$ and use coordinates for 2 and 3. The vectors of $\{1,2,8,9\}$ have totals $(4,2)$. One minimum-potential compressed set is $\{1,2,3,4\}$, with totals $(3,1)$. Its total height is four, the smallest possible for four distinct points of $\mathbb N^2$, since only three points have height at most one. Pair 4 with 2 and 3 with 1. Choose the rows $\{1,4\}$ and $\{2,3\}$. Their exponent totals are $(2,0)$ and $(1,1)$, respectively, each bounded by $(2,1)$. Multiplying 4 by 3 and 3 by 2 gives the disjoint rows $\{1,12\}$ and $\{2,6\}$, both with product 12.

In general, decode an exponent vector $x$ as $\prod_i p_i^{x_i}$. Unique prime factorization makes this map injective. The final rows therefore give distinct positive factors, remain disjoint, and have product $\prod_i p_i^{v_i}=M$ in each row. Conversely, taking the union of any two disjoint $n$-element sets with common product $M$ gives $2n$ distinct positive integers with product $M^2$. The two defining sets of admissible $M$ are equal for every $n\geq2$. Taking their infima in the natural numbers gives $a(n)=b(n)$.

Both feasible sets are nonempty: the $2n$ distinct squares $1^2,\ldots,(2n)^2$ have product $((2n)!)^2$, and the theorem gives two disjoint $n$-element sets with common product $(2n)!$. Thus their natural-number infima are actual least admissible products.
