# Nine prime divisors and unrestricted higher powers

Suppose a finite family of distinct odd moduli greater than one has least common multiple with at most nine distinct prime divisors. If the smallest prime occurs to exponent one in this least common multiple, the family cannot cover all integers. The other eight exponents have no upper bound. The following calculation also gives a finite certificate for each period formed from the first nine odd primes by squaring one of them.

## Digit box and prime ranks

Write the primes of the actual least common multiple as $q_1<\cdots<q_k$, and let $p_i$ be the $i$-th odd prime. By the Chinese remainder theorem an integer modulo the common period is a choice of $q_i$-ary digits in each prime-power coordinate. A modulus fixes a prefix of the digits in each coordinate, of length its exponent at that prime. Restrict each $q_i$-digit to an arbitrary injected copy of a $p_i$-element alphabet. A cylinder is then empty or fixes exactly the same digit slots. Distinct moduli have distinct exponent vectors. A covering of the larger space would cover this restricted product. When $k<9$, append unused coordinates through the ninth odd prime. The surviving cylinders ignore them. It suffices to treat $p_i=3,5,7,11,13,17,19,23,29$.

At prime $p_i$, erase a digit at each occupied level $e$ so that the class with modulus $p_i^e$, if present, loses its prescribed level-$e$ digit. Distinctness allows at most one such class. Choose an arbitrary erased digit at an unoccupied level. This leaves a nonempty product box with $d_i=p_i-1$ choices per slot. A surviving mixed class with exponent vector $e$ occupies the fraction $w(e)=\prod_i d_i^{-e_i}$. Every pure prime-power class misses the whole box. For an upper estimate, fill any missing or empty mixed cylinder by one arbitrary cylinder with the same slot pattern. The resulting union contains the actual one.

## Charging squarefree semiprimes

Use all 36 pairs of prime unit digits as initial cylinders. For the eight pairs involving 3, split their leaves according to which of the two surviving ternary digits they require. On either ternary digit, the leaf conditions involve independent coordinates. Testing the $2^8$ splits gives an upper bound $35659/101376$ on the union of these eight cylinders.

Process the other pairs in increasing $d_i d_j$, breaking ties by increasing $p_i p_j$. For a new cylinder with prime support $S$, retain the earlier pair constraints disjoint from $S$. Its contribution above the existing union is at most its own mass times the probability of missing those disjoint pairs. In bounding that probability, align all specified values at each coordinate. With all other digits fixed, alignment can only decrease the number of covered values in that coordinate. Repeating this compression minimizes the pair-union estimate and maximizes the available miss probability. Independence from the new cylinder follows from disjoint prime supports.

If the graph $G$ has the disjoint pairs as edges, its aligned miss count is the number of digit assignments for which the vertices equal to their distinguished digits form an independent set. The integer checker conditions on one vertex $v$. Its non-distinguished choices contribute $(d_v-1)Z(G-v)$. Its distinguished choice contributes $Z(G-N[v])\prod_{u\in N(v)}(d_u-1)$. Isolated vertices have $d_v$ choices. This calculation gives the cumulative upper bound $A=5211419/9461760$ for the 36 pairs.

## Summing every exponent

Let $M(S)$ be the aligned miss probability for the full pair graph on the prime coordinates outside $S$. For all further cylinders with support $S$, the same factor $M(S)$ bounds the contribution in addition to the pairs. The denominator varies with the exponent vector. For finite or unbounded exponent caps $h_i$, write

$$
g_i(h_i)=\sum_{r=1}^{h_i}d_i^{-r}
=\frac{1-d_i^{-h_i}}{d_i-1},\qquad
g_i(\infty)=\frac1{d_i-1}.
$$

For a given nonempty support, multiplying these finite or infinite geometric sums enumerates each allowable exponent vector exactly once. For a support of size two, remove its unit-exponent term because its squarefree pair was charged above. Thus the covered fraction is at most

$$
A+\sum_{|S|\ge 2} M(S)
\left(\prod_{i\in S}g_i(h_i)
-\mathbf{1}_{|S|=2}\prod_{i\in S} d_i^{-1}\right).
$$

With $h_1=1$ and $h_2=\cdots=h_9=\infty$, exact rational arithmetic gives $497015743244033/522391480934400<1$. Replacing finite exponents by these larger sums bounds every finite least common multiple in the stated family. For $h_1=2$ and the other caps equal to one, the corresponding fraction is $222440089/227082240$, leaving at least 41,779,359 of 2,043,740,160 surviving digit tuples uncovered.

Run `python3 period_crosscheck.py` for the nine finite integer-cell computations and `python3 period_geometric_tail.py` for the geometric calculation and its comparison with all nine finite results. These are exact Python computations and a counting argument. The unrestricted odd covering problem includes arbitrary prime ranks and higher powers of the smallest prime.

## Joint count for two stars

A second estimate counts together the pair $3\cdot5$ and the fourteen other pairs incident with 3 or 5. Rename their two distinguished digits for the pair $3\cdot5$ to $(0,0)$. Each of the seven remaining hub states $(a,b)$ specifies one surviving ternary digit and one surviving quinary digit. For a leaf $j$ with $d_j$ available digits, write $u_j,v_j$ for the respective hub colors on its two incident pairs. In state $(a,b)$, at least

$$
d_j-\mathbf1_{a=u_j}-\mathbf1_{b=v_j}
$$

leaf values miss both incident pairs. The seven leaf choices are independent in a fixed hub state. Multiply the seven factors, then sum over the seven hub states. Minimizing this integer over the colors $(u_j,v_j)$ gives a lower bound for the missed cells of the two stars. The three nonzero quinary colors may be renamed in order of first appearance. Processing all twenty-one remaining pairs in the previous order gives the improved pair-union bound $37067813/68124672$.

The geometric tail is unchanged by this regrouping of the first thirty-six cylinders. For the exponent caps $(2,1,1,1,1,\infty,\infty,\infty,\infty)$, the resulting upper bound is $32677796241439/32832685670400<1$. Thus the smallest prime may occur twice, the next four primes may occur once, and the four largest primes may occur to arbitrarily high powers. Prime ranks transfer as above.

Reordering the pairs alone cannot handle nine unrestricted exponents with this tail estimate. Even if their initial union cost were zero, the tail charge would still be $248191801422071/244871006688000>1$. Run `python3 period_two_stars.py` to reproduce the joint count, the new exponent case, and this limit of the estimate.
