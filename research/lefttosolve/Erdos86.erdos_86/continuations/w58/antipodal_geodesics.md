# Antipodal geodesics and square-free cube graphs

For a square-free subgraph of the k-cube, fix antipodes and let a be the number of retained shortest paths between them, out of k! possible orders. Write A_k for the largest such count and b_k=A_k/k!. The maximum permits a different graph in each dimension.

## An unrestricted finite path criterion

Let p be the edge density of a graph on the n-cube and let u=(n)_k/n^k, 1≤k≤n. The average retained fraction of antipodal geodesics on a uniformly sampled k-face and ordered antipodal pair is at least (p^k−1+u)/u. In particular, the limiting unrestricted square-free density p_* is at most inf_k b_k^(1/k).

In fact any graph on N vertices of positive average degree d has at least Nd^k oriented walks of length k. Start simple random walk at the degree-proportional stationary law. Its path entropy is log(Nd)+(k−1) E_stationary log degree. Convexity of z log z gives E_stationary log degree≥log d. The number of supported walks is at least the exponential of their entropy. On the cube at most 2^n[n^k−(n)_k] direction words with specified starting point repeat a direction. Removing them gives the claimed inequality, including the trivial empty-graph case. Uniform sampling of a starting point and distinct ordered directions induces exactly the stated uniform rooted face distribution. Leader and Long proved the existence of long geodesics from average degree. The calculation here concerns the fraction retained when the dimension of the sampled face is prescribed. [Leader and Long](https://arxiv.org/abs/1301.2195)

Splitting a permutation after k coordinates, conditional on their unordered set, makes its two orders independent in two specified interval faces. The first part has success probability at most b_k and the second at most b_l. Thus b_(k+l)≤b_k b_l and the exponential rate is the infimum above. For even k=2r take two equal classes of coordinates and allow upwards moves in the first class from even levels and in the second class from odd levels. Each adjacent pair of allowed levels uses disjoint classes, so every square has a missing edge. A geodesic survives precisely when its classes alternate in the prescribed order. This gives b_(2r)≥1/binom(2r,r), establishing an exponential rate of at least 1/2. An upper rate of 1/2 would suffice for Erdős 86. A converse to this path criterion remains open here.

## A bound using the middle squares of an eight-cube

For every k, grouping consecutive steps into unordered pairs gives at most one legal internal order per pair. For k=8 this first gives 8!/16 possible geodesics. The middle squares improve the upper bound to **2,380**.

Choose an ordered partition of the eight directions into four unordered pairs uniformly, with S the four-element set after two pairs. At S let x be the number of missing downward edges, y the number of missing upward edges. The odd-bottom squares crossing S as one of their two middle vertices have 16 possible choices at S, and exactly g=4x+4y−xy of those choices use a missing edge incident to S. Each such square must have a missing edge at one of its two middle vertices, so the uniform middle-set average satisfies E g≥8.

Given S, the pair arriving at S and the pair leaving it are independent uniform two-subsets of its lower and upper directions respectively. Put c(z)=binom(z,2). If both lower edges of the arriving pair are absent or both upper edges of the leaving pair are absent, no compatible full geodesic survives. The conditional probability of this obstruction is [6c(x)+6c(y)−c(x)c(y)]/36. For all 25 integer choices 0≤x,y≤4 its numerator is at least 2(g−7), as the accompanying replay checks exactly. The unconditional probability is therefore at least 1/18. The surviving fraction of ordered pair partitions is at most 17/18. Each permits at most one path, giving (8!/16)(17/18)=2,380. Consequently the unrestricted path rate is at most (2380/40320)^(1/8), below 1/√2. The resulting density bound is weaker than known direct density bounds.

## A sharp exponential bound when coordinates have few types

Partition the k directions of a prescribed antipodal interval into s nonempty classes of sizes m_1,…,m_s. Translate the first endpoint to the origin. A vertex now has a type-count vector z in the box ∏[0,m_i]. Join z to z+e_i in the box shadow whenever some retained edge of the original graph projects to that pair. Give this undirected edge weight m_i. Write D for the largest weighted vertex degree in the shadow. For every graph and partition,
\[
 2^{k-1}a\prod_i m_i^{m_i}\ \le\ D^k\prod_i m_i! .
\]

Indeed, each allowed class word has at most ∏m_i! labelled lifts. Every length-k walk in the shadow from 0 to m is increasing, with weight ∏m_i^{m_i}. The shadow adjacency B is real symmetric with operator norm at most D. If D>0, its normalized operator B/D has spectrum in [−1,1]. All powers below k have zero (0,m) entry by distance. The leading coefficient 2^{k−1} of the Chebyshev polynomial T_k therefore gives 2^{k−1}(B/D)^k_(0,m)=(T_k(B/D))_(0,m)≤1. The D=0 case is immediate.

If the original square-free graph is invariant under all permutations within each class, no shadow vertex has both incident edges in the same coordinate of the box. Otherwise, with 0<z_i<m_i, choose two distinct i-class directions at a bottom vertex having counts z−e_i. Transitivity on edges with prescribed endpoint counts and type fills all four edges of their square. Hence D≤k. More generally the same D≤k conclusion holds whenever the one-dimensional edges in each type form a matching on every parallel line of the shadow.

For iid class labels of probabilities m_i/k the probability π of exactly the prescribed counts is (k!/∏m_i!)∏(m_i/k)^{m_i}. The integer mean is a mode: comparing factorials shows that the probability ratio for any other composition of k is at most one. There are binom(k+s−1,s−1) compositions. The bound becomes
\[
 a/k!\ \le\ 2\,(D/(2k))^k/\pi
       \ \le\ 2\binom{k+s-1}{s-1}(D/(2k))^k .
\]
Thus for s=o(k) and D≤(1+o(1))k the path survival rate is at most 1/2. The alternating two-class example attains this rate. Conversely, a sequence of intervals with retained fraction ≥(1/2+ε)^k must have D/k≥1+2ε−o(1) for **every** choice of s=o(k) classes. The conclusion concerns the actual projected edge sets. It remains possible for a general square-free graph to have many such overlaps.
