# Why a square product gives two disjoint equal products

Let $n\ge2$. Suppose a set $U$ of $2n$ distinct positive integers has product $m^2$, with $m$ a natural number. The theorem `A354457.square_balancing` constructs disjoint sets $S,T$ of $n$ positive integers each such that both products are $m$. The sets $S$ and $T$ may contain integers outside $U$. This freedom matters even for $n=2$. The set $\{1,2,3,24\}$ has product $12^2$ and contains no pair with product 12. The new rows $\{1,12\}$ and $\{2,6\}$ both have that product.

This is the fixed-product form of the equality of minima conjectured by Jon E. Schoenfield in the OEIS entry for A354457. The lemma names below refer to the archived Lean proof. [OEIS A354457](https://oeis.org/A354457) · [Immutable proof checkpoint](https://github.com/tharunekam/math-work/blob/029c92c59bce1693125e2ac10ec09b12878b7671/oeis-a354457/proofs/oeis-a354457.lean)

## Exponent vectors and the coordinate budgets

Write a positive integer as a vector of prime exponents. Take the finite list of primes dividing any member of $U$ or $m$, without repetition, and denote its length by $d$. The positivity of the input product implies $m>0$. For an input integer $u$, let $x(u)\in\mathbb N^d$ record its exponent at each listed prime. Unique factorization makes $x$ injective on $U$, including when $1\in U$, whose vector is zero. Write $v=x(m)$.

For a finite set $E\subset\mathbb N^d$, put $M_i(E)=\sum_{x\in E}x_i$. The input vectors form a set of size $2n$ with $M_i=2v_i$ in every coordinate. It suffices to construct disjoint sets $A,B\subset\mathbb N^d$ of size $n$ with $M_i(A)=M_i(B)=v_i$ for all $i$. The proof of `vector_balancing` first obtains rows that respect the upper bounds $v_i$, then raises their totals to equality.

## Compression to a downset

Call a finite set of vectors feasible if it has the input set's cardinality and each of its coordinate totals is at most the corresponding input total. The input itself is feasible. Among feasible sets choose $D$ minimizing the sum of the heights of its vectors, where the height of $x$ is $h(x)=\sum_i x_i$. The minimum exists because the sums are natural numbers. This is the choice made in `downCompression`.

Suppose $x\in D$ and $y\le x$ coordinatewise, with $y\notin D$. Replacing $x$ by $y$ preserves cardinality, since $y$ is new, and cannot increase any coordinate total. Some coordinate strictly decreases, so $h(y)<h(x)$, contradicting the minimal choice. Thus $D$ contains every vector below each of its members. This downward closure supplies the neighbors needed for the next construction. The totals of $D$ may be odd, so the splitting step must allow rounding.

## Pairing the downset and orienting the pairs

For any downset $D$ with at least two elements, choose a vector $x$ of maximum height. Its height is positive because zero is the only vector of height zero. For some coordinate $i$ with $x_i>0$, its parent $y=x-e_i$ lies in $D$. If some $z\in D$ lies strictly above $y$ and differs from $x$, then $z=y+e_j$ for some $j\ne i$. Indeed, any strict increase costs at least one unit of height, and the maximum possible height is $h(x)=h(y)+1$. Both $x$ and $z$ are maximal in the coordinatewise order. Remove them as a pair. Their difference is $e_i-e_j$.

Otherwise, the only element of $D$ strictly above $y$ is $x$. Remove $x$ and $y$ as a pair, whose difference is $e_i$. In either case the remaining set is downward closed. If one of the two removed elements were below a remaining element, maximality in the first case, or the characterization of the upper elements of $y$ in the second, would give a contradiction. The lemmas `peel` and `makeDecomp` repeat this argument until an even-sized downset has been exhausted in pairs.

Introduce a dummy index $*$ and put $e_*=0$. Each pair now has an ordering $(x,y)$ with difference $x-y=e_i-e_j$, where $j$ may be $*$. Make one edge between $i$ and $j$ for each pair, retaining multiple edges when different pairs have the same endpoints. Choosing an orientation amounts to choosing which point goes in row $A$ and which in row $B$. With the edge directed from $i$ to $j$, take $x$ in $A$ and $y$ in $B$. Then $M_k(A)-M_k(B)$ is the outgoing degree minus the incoming degree at coordinate $k$.

Such a finite multigraph admits an orientation with absolute degree imbalance at most one at every vertex. In `balancedOrientation`, two edges meeting at $u$ can be smoothed into one edge joining their other endpoints $s,t$. Orient the shorter edge list by induction, and expand the smoothed edge as a directed path through $u$ in the same direction. The two contributions at $u$ cancel, and the endpoint contributions agree with those of the smoothed edge, including when $s=t$. If the first edge shares neither endpoint with any other edge, orient the remainder by induction and add the first edge in either direction. Its endpoints previously had zero imbalance. This proves the claim by induction on the edge count.

One point from each of $n$ pairs goes to each row, and all $2n$ points remain distinct. Since the two totals at coordinate $i$ sum to $M_i(D)$ and differ by at most one, each is at most $\lceil M_i(D)/2\rceil$. By compression $M_i(D)\le2v_i$, so both are at most $v_i$. This is `downset_rounding` followed by the bound in `vector_balancing`.

## Increasing one total while preserving distinctness

Consider disjoint rows $A,B$ of size $n$, both within budget in every coordinate. Fix $i$ for which $M_i(A)<v_i$, exchanging the names of the rows if necessary. Write $g(x)=x+e_i$ and $Q=A\cup B$. An element is terminal in a finite set if its successor under $g$ lies outside that set. Every nonempty finite set has a terminal element, since an element with maximum $i$-coordinate is terminal.

If $x\in A$ is terminal in $Q$, replace it by $g(x)$. This preserves distinctness and adds one to $M_i(A)$, with all other totals fixed. The lemma `gain_sink` gives this move. Now assume every successor from $A$ lies in $Q$. Every terminal element of $Q$ then belongs to $B$. If $M_i(B)<v_i$, advance such an element of $B$ instead. The remaining case is $M_i(A)<v_i=M_i(B)$.

Choose $x\in A$ with $g(x)\in B$. Such an $x$ exists because a terminal element of $A$ has its successor outside $A$ but inside $Q$. If there is a terminal $t\in B$ of $Q$ with $t\ne g(x)$, first exchange $x$ and $g(x)$ between the rows. The union is still $Q$, and both cardinalities are preserved. Row $A$ has gained one unit at $i$ and row $B$ has lost one. The distinct terminal $t$ is still in $B$, so replacing it by $g(t)\notin Q$ restores that unit to $B$. Both operations leave every other coordinate total fixed. This is `gain_switch`.

Suppose every such switch is blocked. For each crossing $x\in A$ with $g(x)\in B$ and each terminal $t$ of $Q$, this says $t=g(x)$. At least one crossing and at least one terminal exist. Fixing a crossing shows that $Q$ has a unique terminal $t$. Fixing this terminal then shows that every crossing from $A$ ends at $t$. Consequently every element other than $t$ in each of the sets
$$
Q=A\cup B,\qquad R=A\cup\{t\}
$$
has its successor in that same set. Also $g(t)\notin Q$, hence $g(t)\notin R$.

The map $g$ is injective and increases the $i$-coordinate by one. Its directed graph restricted to either finite set consists of increasing chains, since no point has two predecessors and there are no cycles. Every chain ends at a terminal, so the unique terminal forces a single chain. If such a chain has $k$ points and terminal height $H=t_i$, its heights are $H-k+1,\ldots,H$, with sum $k(2H+1-k)/2$. The Lean lemma `unique_sink_sum` obtains this same formula by comparing first and second moments before and after applying $g$ to all points except $t$. To see that calculation, write $E$ for the set, $V=E$ with $t$ removed, and $W=g(V)$. Both $V$ and $W$ have $k-1$ elements in $E$. If $b$ is the unique point of $E$ outside $W$, shifting every height in $V$ up by one increases its sum by $k-1$. Removing $t$ from $E$ gives $V$, and removing $b$ gives $W$, so $H-b_i=k-1$. The difference between the sums of squared heights on $W$ and $V$ is $H^2-b_i^2$. Computing that change by shifting each point of $V$ instead gives $2\sum_{x\in V}x_i+k-1$. Equating these expressions and restoring $t$ gives $2M_i(E)=k(2H+1-k)$.

The chain $Q$ has $2n$ points. The chain $R$ has $n+1$ points, and removing its last point $t$ leaves $A$. Therefore
$$
M_i(Q)=2nH-n(2n-1),\qquad M_i(A)=nH-\frac{n(n+1)}2.
$$
Using disjointness to write $M_i(B)=M_i(Q)-M_i(A)$ gives
$$
M_i(A)-M_i(B)=2M_i(A)-M_i(Q)
=n(2n-1)-n(n+1)=n(n-2).
$$
This is nonnegative for $n\ge2$, whereas $M_i(A)<v_i=M_i(B)$. The blocked configuration is impossible in the only case where both a direct gain and a gain in the other row were unavailable. This completes `choose_gain`.

## Termination, decoding, and the minima

The remaining deficit is the natural number
$$
\sum_i\bigl((v_i-M_i(A))+(v_i-M_i(B))\bigr).
$$
Whenever a row is deficient in any coordinate, `choose_gain` gives a move in a deficient row. The move increases exactly one of these bounded totals by one and leaves the others fixed. All bounds persist, and the deficit falls by one. The lemmas `gain_budget` and `inflate_vectors` use strong induction on this deficit. At zero, every coordinate total of each row is exactly $v_i$.

Decode any vector $z$ as $\prod_i p_i^{z_i}$ for the chosen list of distinct primes. This gives a positive integer. Recovering exponents at those primes recovers $z$, so decoding is injective on all the output vectors. It preserves the two row sizes and their disjointness. The product of decoded elements in a row is the decoding of its coordinate sum, namely $\prod_i p_i^{v_i}=m$. These identities are `encode_decode`, `decode_sum`, and `decode_encode_of_support`, used in `balanced_products_of_vector_balancing` to obtain `square_balancing`.

Conversely, the union of any two disjoint $n$-element sets with common product $m$ has $2n$ distinct positive elements and product $m^2$. Thus `admissible_products_equal` identifies the candidate sets point by point in $m$. The positive squares $1^2,2^2,\ldots,(2n)^2$ give a witness with $m=(2n)!$. Since squaring is strictly increasing on the natural numbers, the least admissible $m$ is exactly the square root of the least admissible square. Taking the infimum on both sides yields `full_minima_equality`, which is the canonical statement `OMA.S_oeis_a354457.main`.
