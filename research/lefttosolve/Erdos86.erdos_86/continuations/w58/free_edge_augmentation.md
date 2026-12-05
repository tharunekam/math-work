# Sharp simultaneous free-edge augmentation and a restriction bound

Call a missing edge of a square-free cube graph $H$ *free* if adding it alone preserves square-freeness. Let $U$ be the free edges. In every dimension $n\ge1$, one can retain $H$ and add at least $\lceil |U|/n\rceil$ edges from $U$. The fraction $1/n$ is optimal in each dimension. The same fraction of any nonnegative weight on $U$ is attainable.

## An $n$-color partition

Consider every square whose missing sides are all in $U$. It has at least two missing sides. Choose any two, and join them in an auxiliary graph with vertex set $U$. Each free edge belongs to at most $n-1$ squares, so the auxiliary graph has maximum degree at most $n-1$ and admits a greedy proper $n$-coloring. All free edges in any one color class can be added together. A square that could become full has a chosen pair in different classes. The heaviest class proves the weighted bound.

The coloring may depend on $H$. The classical stronger host coloring with all squares rainbow exists in dimension four and all dimensions above five. Faudree, Gyárfás, Lesniak and Schelp ruled out a rainbow five-coloring of the five-cube. The auxiliary graph only imposes the pairs needed for the given $H$. [Balogh, Delcourt, Lidický and Palmer, introduction and §3](https://kam.mff.cuni.cz/~bernard/pub/rainbowC4.pdf)

For sharpness fix a vertex $x$. Keep every edge from distance one to distance two from $x$. No square is present, since a square spans two consecutive interfaces between distance levels. Greedily add permissible edges outside the star of $x$ until none remain. All $n$ star edges stay free, since a square containing one would also need another at $x$. Every other missing edge is blocked. Adding any two star edges completes their square with the two initial edges. Thus $|U|=n$ and the largest augmentation has size one, including dimension one with an initially empty interface.

## Restricting the complete detour spectrum

Write $P_n$ for the maximum square-free edge density, $p(H)$ for the density of $H$, and $t_s(H)$ for the fraction of all cube edges missing with exactly $s$ three-edge detours. Then, for $1\le m\le n$,
$$
 P_m-p(H)\ \ge\ \frac1m\sum_{s=0}^{n-1}t_s(H)
 \frac{\binom{n-1-s}{m-1}}{\binom{n-1}{m-1}} .
$$
An out-of-range binomial coefficient is zero. The expected retained density on a uniform coordinate $m$-face is $p(H)$. Conditional on containing a given missing edge, the other $m-1$ free axes form a uniform subset of the other $n-1$ axes. The edge becomes free precisely when this subset avoids all its detour axes. Apply the color-partition bound on each face and average.

## Adjacent pairs among missing edges with few detours

Fix any set $T$ of missing edges. For $n\ge2$, let $a(T)$ be the fraction of all two-faces having exactly two absent sides, adjacent to one another and both in $T$. Put $\theta_m(T)$ equal to the expected fraction of all edges of a random $m$-face that belong to $T$ and are free there. It is given by the same binomial transform, with $t_s$ restricted to $T$. Then for $2\le m\le n$,
$$
 P_m-p(H)\ \ge\ \frac12\theta_m(T)-\frac{m-1}{16}a(T).
$$

To prove this, work on the randomly chosen face, identified with a cube on $m$ coordinates. In direction $i$, take as candidates the free members of $T$ selected by one parity class of the other $m-1$ bits, with the phase chosen uniformly and independently for each direction. Each candidate is selected with probability $1/2$. On every square the selectors pick exactly one edge from each parallel pair. Thus any new full square has exactly two previously missing sides, adjacent and both selected. On such a square selection of the two missing sides has probability $1/4$ by phase independence. Remove one selected edge per full square. Counting all potential defects and using the ratio $(m-1)/4$ of squares to edges gives the bound. If $a(T)=0$ the correction is zero.

Here is a cofinal consequence for every sequence of square-free $H_n$ with $p(H_n)\to P_*=\lim_nP_n$. Suppose all $e\in T_n$ have at most $\eta_n n$ detours with $\eta_n\to0$ and $|T_n|/(n2^{n-1})\ge c>0$. Then $\liminf_n a(T_n)>0$. Indeed, if $a(T_n)\to0$ along a subsequence, choose $m_n\to\infty$ so slowly that $m_n\eta_n\to0$ and $m_n a(T_n)\to0$. Conditional on a selected marked edge, the probability of keeping one of its witness axes is at most $(m_n-1)\eta_n n/(n-1)$. The right-hand side tends to at least $c/2$ whereas the left-hand side tends to zero.

In particular, in the graph joining two low-detour vacancies whenever they are the adjacent missing sides of a two-edge square, every independent subset has $o(n2^{n-1})$ members. If the low-detour set has positive edge density, its chromatic number diverges. The positive lower bound for $a(T_n)$ also holds for every positive-density subset of that set. This applies to the low-detour alternative in *saturated_signed_squares.md*. It leaves open whether global extremizers above the half threshold can realize these many adjacent conflicts.

## A dense obstruction and exact rank-layer extension

Keep all edges whose lower endpoint has even Hamming weight. For $n\ge2$ there are $n2^{n-2}$ retained edges, by the binomial theorem on the other $n-1$ bits. Each square has exactly two retained sides, meeting at its lowest or highest corner. All missing edges are free. On every odd interface of consecutive levels $k,k+1$, the added edges must form a matching, and these conditions suffice. Two added edges at a common endpoint close their square with the two other sides already retained. Conversely every potential square has precisely such a pair at one interface.

The inclusion graph of consecutive levels is biregular. Counting edges from any subset of its smaller level gives Hall's condition for a matching saturating that level. The odd interfaces are disjoint, so the exact number of edges one can add is
$$
 A_n=\sum_{\substack{k<n\\ k\ {\rm odd}}}\min\left\{\binom nk,\binom n{k+1}\right\}.
$$
Thus $A_n\le2^{n-1}=2|U|/n$, and $A_n=(1-O(n^{-1/2}))2^{n-1}$. The paired levels account for all but at most two vertices, and the sum of the absolute jumps in the sequence of binomial coefficients is at most twice its maximum. In a maximizing extension every remaining missing edge has one or two detours. Each comes from a matching edge at one endpoint, and the smaller level is saturated. This produces saturated graphs of density $1/2+(1-O(n^{-1/2}))/n$ in which every vacancy has bounded detour multiplicity.

## Verification

Run `node free_edge_augmentation.js` and compare stdout with `free_edge_augmentation.json`. The checker constructs the color partition, tests the star example and rank-layer matchings, counts every remaining vacancy's detours, and enumerates coordinate faces to check their free-edge counts. A separate exact test of the parity-selector repair inequality uses every square-free graph and every missing-edge marking through the three-cube. Earlier revisions include the alternative explicit perfect-matching proof in dimensions at least four. The unrestricted root remains open.
