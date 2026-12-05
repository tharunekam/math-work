# Rectangle covers at a digit cut of a Sidon set

Let $P,Q\ge1$ be integers. For a Sidon set $A\subseteq\mathbb N$, put a one at $(u,v)$ precisely when $uQ+v\in A$, for $0\le u<P$ and $0\le v<Q$. Write $M=|A\cap[0,PQ)|$ and let $k$ be the minimum number of all-one combinatorial rectangles covering these $M$ entries. Then
$$
M^2\le k\bigl(M+2(P+Q-2)\bigr).
$$

Indeed, an all-one rectangle with two different rows and two different columns would give four different marks whose diagonal pair sums agree. Every nonempty rectangle is therefore contained in a single row or a single column. Assign each mark to one of its covering rectangles and let $m_i$ be the resulting group sizes. Every pair within a row group has a positive difference in $\{1,\ldots,Q-1\}$. Every pair within a column group has one in $\{Q,2Q,\ldots,(P-1)Q\}$. These sets are disjoint, and a Sidon set has at most one ordered pair realizing any given positive difference. Thus $\sum_i\binom{m_i}{2}\le P+Q-2$. Applying Cauchy–Schwarz to $M=\sum_i m_i$ proves the inequality, including the empty case. The minimum cover can equivalently use complete row or column stars, since enlarging to all occupied entries of that row or column preserves validity.

## Consequence for the critical lower limit

Fix a positional base $b\ge2$. Split $2s$ padded digits in half by taking $P=Q=b^s$ and write $k_s$ for the minimum cover size. Regardless of the cut, $\binom M2\le Q^2-1$ by distinctness of all positive differences of marks in $[0,Q^2)$. In particular $M\le 2Q$, and the rectangle inequality gives $M^2\le6Qk_s$. If $k_s=o(b^s/s)$ along an unbounded subsequence, then $M=o(b^s/\sqrt s)$ on that subsequence. At $x=b^{2s}-1$ this yields the exact critical conclusion
$$
\liminf_{x\to\infty}
  \frac{|A\cap[1,x]|\sqrt{\log x}}{\sqrt{x}}=0,
$$
where $x$ may run over the natural numbers. All normalized values are nonnegative, and including zero in $M$ changes the positive count by at most one.

Conversely, a positive critical lower limit forces $k_s\ge c_{A,b} b^s/s$ at every sufficiently large $s$. Indeed the cutoff count then satisfies $M\ge c'_{A,b}b^s/\sqrt s$, and the inequality above applies. In the two-party membership problem with $u$ and $v$ held separately, a cover of size $k_s$ gives a one-certificate by specifying the rectangle and having each party check its own coordinate. Each accepting transcript of a communication protocol gives an all-one rectangle. Consequently the one-sided nondeterministic communication complexity of membership is at least $s\log_2 b-\log_2s-O_{A,b}(1)$ bits under the usual transcript-count convention. The same lower bound applies to deterministic protocols.

## Sharpness at one cut

For a square $Q\times Q$ and any $1\le r\le Q$, there exists a finite Sidon set in its first $r$ rows with $M=\Theta(\sqrt{rQ})$ and $k=\Theta(r)$, with absolute constants. When $rQ\ge32$, let $m=\lfloor\sqrt{rQ/8}\rfloor\ge2$. Bertrand's postulate gives an odd prime $m<p<2m$, hence $p\asymp\sqrt{rQ}$ and $2p^2\le rQ$. Take
$$
a_i=2pi+(i^2\bmod p),\qquad 0\le i<p.
$$
The $p$ marks are distinct and lie in $[0,2p^2)\subseteq[0,rQ)$. Equality of two pair sums forces equality of the integer index sums because the remainder sums range from $0$ to $2p-2$. It also forces equality of the sums of squares modulo $p$. As $p$ is odd, the equal sums and sums of squares determine equal products in $\mathbb F_p$. The two pairs are roots of the same monic quadratic with multiplicity, and the indices are their canonical representatives. This is the classical finite construction of Erdős and Turán. [Erdős and Turán, 1941](https://www.renyi.hu/~p_erdos/1941-01.pdf)

The first $r$ rows cover the marks, while $p\le Q$ and the rectangle inequality give $k\ge p^2/(5Q)\gg r$. For the finitely many $rQ<32$, the singleton $\{0\}$ gives the same absolute-order assertions after adjusting constants. With $Q=b^s$ and $r=\lfloor Q/s\rfloor$, this realizes both $M\asymp Q/\sqrt s$ and $k\asymp Q/s$ at one cutoff. The finite sets depend on the cutoff, and the construction supplies no compatibility among them as $s$ grows.

## Covers by Cartesian products of digit blocks

Split a fixed-length numeral into $d$ disjoint consecutive blocks in the number-in-hand model, with one block held by each party. Let $B_i$ be the number of possible strings in block $i$, and let $w_i=\prod_{j>i}B_j$ be its positional weight, with blocks numbered from the left. The represented integer is $\sum_i w_i x_i$, where $0\le x_i<B_i$. Suppose the $M$ accepted integers form a Sidon set and their accepted tuples are exactly the union of $k$ Cartesian products of sets of blocks. Then
$$
 k\ge M-\sum_{i=1}^d(B_i-1).
$$

Take two distinct tuples in one product. If they differ in two or more coordinates, exchange their entries in just one differing coordinate. Both new tuples still belong to that product, their sum as represented integers is unchanged, and neither new tuple equals either original tuple. Uniqueness of the positional representation gives a nontrivial collision of pair sums. Thus two distinct marks in a product differ in exactly one coordinate, and their positive difference belongs to
$$
 D=\bigcup_{i=1}^d\{w_i,2w_i,\ldots,(B_i-1)w_i\}.
$$
Assign each mark to one covering product. In each nonempty assigned group, pair every mark other than the minimum with that minimum. Positive differences of distinct ordered pairs in a Sidon set are distinct, so these at least $M-k$ pairs use at most $|D|\le\sum_i(B_i-1)$ differences.

For $d\ge3$ fixed and $d$ equal blocks of $s$ base-$b$ digits, a positive critical liminf gives $M\gg b^{ds/2}/\sqrt{s}$ on the full zero-padded slice. The deficit of the minimum cover size below $M$ is at most $d(b^s-1)=o(M)$. For binary strings of length $n$, a satisfiable term in a disjunctive normal form is a Cartesian product of permitted values of the individual bits. Taking every $B_i=2$ gives at least $M-n$ terms in any exact disjunctive normal form recognizing $M$ Sidon marks.
