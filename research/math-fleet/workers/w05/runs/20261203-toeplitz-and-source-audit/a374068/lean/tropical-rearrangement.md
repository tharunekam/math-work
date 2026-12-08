# The largest term of a zero-diagonal Toeplitz permanent

Let $N\ge2$. Assign the real numbers $w_1,\ldots,w_{N-1}$ to the positive distances in an interval of $N$ lattice sites. For the set $D_N$ of derangements of those sites, put
$$
 H(w)=\max_{\pi\in D_N}\sum_i w_{|i-\pi(i)|}.
$$
Write $w^\uparrow$ for the same multiset in increasing order. Then
$$
                         H(w^\uparrow)\le H(w).
$$
Ties and negative weights are allowed. Taking logarithms gives the corresponding comparison of the largest products for positive real matrix entries.

## Proof

The maximum-weight bipartite assignment problem has one edge from row $i$ to column $j$ for every $i\ne j$. It admits a perfect matching since $N\ge2$. Assignment duality expresses $H(w)$ as the minimum of $\sum_i a_i+\sum_i c_i$ over potentials satisfying $a_i+c_j\ge w_{|i-j|}$ on these edges. The two oriented edges for every distinct pair have the same weight. Adding their inequalities shows that $u_i=(a_i+c_i)/2$ satisfies
$$
                       u_i+u_j\ge w_{|i-j|}\quad(i\ne j).
$$
Its cost $2\sum_i u_i$ equals that of the original potentials.

Choose a nondecreasing order $b_1\le\cdots\le b_N$ for these potentials, breaking ties arbitrarily. Let $X_j$ be the original sites of the first $j$ potentials. The sets are nested. For $1\le j,k\le N$, define
$$
                     L(j,k)=\left\lfloor\frac{j+k-1}{2}\right\rfloor.
$$
The integer difference set $X_j-X_k$ contains at least $j+k-1$ integers. Indeed, if $x_1<\cdots<x_j$ and $y_1<\cdots<y_k$ list the two sets, then
$$
 x_1-y_k < \cdots < x_1-y_1 < x_2-y_1 < \cdots < x_j-y_1.
$$
Zero belongs to the difference set by nesting, and at most two signed differences have any given positive absolute value. Consequently at least $L(j,k)$ distinct positive distances occur between the two sets. Each carries a weight at most $b_j+b_k$, by dual feasibility. Thus $w^\uparrow_{L(j,k)}\le b_j+b_k$ whenever $L(j,k)\ge1$.

Place $b_1,b_2,\ldots,b_N$ successively at the sites $0,1,-1,2,-2,\ldots$, and translate this consecutive interval onto the original board. Its first $j$ locations are
$$
 [-\lfloor(j-1)/2\rfloor,\ \lfloor j/2\rfloor]\cap\mathbb Z.
$$
The maximum distance between the first $j$ and first $k$ locations is $L(j,k)$, as follows by subtracting opposite endpoints. In particular the new sites holding $b_j,b_k$, if distinct, have distance $1\le d\le L(j,k)$. Hence $w^\uparrow_d\le b_j+b_k$. The new potentials therefore form a feasible dual solution for the increasing arrangement with the original cost. Taking an optimal dual for the original arrangement proves the claim.

## Sharp threshold case

Give $r$ distances weight $1$ and the rest weight $0$. Then $H$ is the largest number of chosen-distance edges used by one derangement. The minimum over placements equals $N$ if $2r\ge N$, equals $2r$ if $2r\le N-2$, and equals $N-2$ if $2r=N-1$.

For a direct lower bound let $T$ be the chosen distances. A vertex cover of size $m<\min(2r,N)$ in the bipartite graph of chosen edges would leave nonempty row and column sets $X,Y$ with $\lvert X\rvert+\lvert Y\rvert=2N-m$. Their differences would avoid all $2r$ signed distances in $T\cup(-T)$, yet have at least $2N-m-1>2N-1-2r$ values among the $2N-1$ possible integers. König's theorem gives a matching of size at least $\min(2r,N)$. Leaving at least two rows and columns unassigned always permits completion to a derangement: each remaining row forbids at most its own column, and two distinct rows cannot forbid the same column. In the odd exceptional case retain $N-2$ edges before completion.

To see sharpness, the largest $r$ distances touch only the outer $2r$ vertices when $2r<N$. If just one central vertex remains, both its outgoing and its incoming edge have unchosen distances, and these are distinct because fixed points are excluded. The bounds above therefore coincide.

## What the theorem certifies for A374068

For log-prime weights it compares the maximum product in the two permutation sums. For weights of the form $t^{w_d}$, it compares the largest exponent as $t\to\infty$. Orders and multiplicities of smaller terms, as well as multiplicities of maximizers, can affect the permanent. Even the two ordered lists $(5,1)$ and $(4,3)$ have their maxima and sums ordered in opposite directions. A proof of A374068 requires control of the sums. Assignment duality supplies no such control.

More precisely, the variational formula for the logarithm of the permanent takes a supremum over distributions on all derangements and adds the Shannon entropy of the entire distribution to its expected assignment weight. Two distributions on permutations can have the same edge marginals and different entropy. For example, on four sites the uniform distribution on the three double transpositions and the uniform distribution on all nine derangements share the same off-diagonal marginals, but their entropies are $\log 3$ and $\log 9$. Accordingly a rearrangement of assignment-dual potentials or a Sinkhorn scaling estimate alone leaves a genuine gap.

## Source comparison

The OEIS entry attributes the prime-weight minimum conjecture to Stefano Spezia in July 2024. The same author proposed the consecutive-integer version separately. A third entry permits the zero to move off the main diagonal and explicitly gives a different order-four minimizer under that convention. [A374068](https://oeis.org/A374068/internal), [A085807](https://oeis.org/A085807/internal), [A358326](https://oeis.org/A358326)

Laurent and Seminaroti study a quadratic assignment **sum** with a Robinson similarity matrix and a Robinson dissimilarity matrix, one of them Toeplitz. Their permutation acts on vertices. Here a permutation acts on positive distance labels and usually changes the total multiplicities of matrix entries. Brascamp, Lieb and Luttinger study integrals of products under symmetric decreasing rearrangement. Applying that result directly would require a treatment of the distinct-column condition defining a permutation. Neither source yields the permanent comparison above at finite weights. [Laurent and Seminaroti](https://arxiv.org/abs/1407.2801), [Brascamp, Lieb and Luttinger](https://doi.org/10.1016/0022-1236(74)90013-5)

The argument here is a written partial result. Its priority in the assignment literature has not been established, and it has not been submitted or verified in Lean.
