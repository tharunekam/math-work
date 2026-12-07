# The exact minimum interval for a balanced signed-gap palette

Let T={a₁<⋯<a_N} be N≥2 sites of an infinite ordinary B₃ set A. A label t>0 hits a when t+a is a positive difference of A. Define the balanced score of a finite probability law on labels to be the minimum hit probability over T. The global optimum is 2/N because each label hits at most two vertices. Here a width is the integer diameter of the interval supporting the law.

Build the following finite list of sums from T.

* For N=2k, take the k sums a_i+a_(N+1−i) for i=1,…,k.
* For N=2k+1, take the k−1 outer sums with i=1,…,k−1, then all three pair sums on the central triple a_k,a_(k+1),a_(k+2).

Write [L_*,U_*] for the range of this list, and W_*(T)=U_*−L_*. Then W_* is the exact smallest width at which the score 2/N is attained on arbitrarily distant intervals. On every sufficiently distant interval of strictly smaller width the score is at most 2/(N+1), even with arbitrary weights and singleton-hit columns. For N=2, W_*=0.

## The interval graph calculation

Draw an edge i j, i≠j, when l≤a_i+a_j≤u. A probability law on edges with each vertex occupied with probability 2/N exists exactly when [l,u] contains [L_*,U_*]. Sufficiency follows from the displayed components. Give each isolated edge probability 2/N and each triangle edge probability 1/N. The degree probabilities are all 2/N, with total edge mass one.

For necessity, if l>a_i+a_(N+1−i) for an outer pair with i≤N/2, every neighbor of the lowest i vertices is among the highest i−1. Those two vertex sets are disjoint. Likewise if u<a_i+a_(N+1−i), every neighbor of the highest i vertices is among the lowest i−1. In the odd case the central outer sum a_k+a_(k+2) is covered by the same argument with i=k. If l>a_k+a_(k+1), the lowest k+1 vertices form an independent set, so they have at most k neighbors. If u<a_(k+1)+a_(k+2), the highest k+1 give the reversed obstruction. To exclude equality when an interval misses the remaining central-endpoint values, it suffices to apply these tests at the actual minimum or maximum: the lower central requirement is a_k+a_(k+1), and the upper one is a_(k+1)+a_(k+2).

In every failing case there is an independent group I of i sites whose neighbors are contained in a disjoint group J of i−1 sites. Give weight 1 to each site in I, zero to J, and 1/2 to all others. Any edge or singleton has total weight at most one, while the sum of all site weights is (N+1)/2. Hence no probability law on available edges and singletons can give every vertex probability greater than 2/(N+1).

## Transfer to the full native difference set

To attain the preferred width, choose one h∈A above all pair sums by an arbitrarily large amount, and use labels t=h−a_i−a_j on the canonical edges. B₃ cancellation forces each such label to hit exactly its two designated anchors. The labels lie in the interval [h−U_*,h−L_*].

For the converse consider an interval q+[0,W] with W<W_*. On sufficiently distant such intervals, if any column has a double hit, all doubles come from a common high site h. This follows either from RemoteGapWindowTemplates.md or directly: for the finite set S=[0,W]+{a_i+a_j:i<j}, two different highs in q+S could occur at only finitely many q, because their nonzero directed difference determines both endpoints in A. Therefore every double mask in the interval is an edge of the sum graph [h−q−W,h−q]. Its width cannot cover [L_*,U_*]. The independent-set certificate proves the asserted upper bound even in the presence of any once-hit labels. If all columns have at most one hit, the score is at most 1/N. The conclusion may be made simultaneous over every W<W_* since only finitely many widths are involved.

## An unconditional width obstruction and an original zero-liminf criterion

In both parities choose k=floor(N/2) disjoint edges from the displayed canonical graph, taking one edge of the middle triangle when necessary. Let C be their pair sums. They are all different and occupy an interval of diameter W_*. For any two such sums c≠c′, the translates c+A and c′+A are disjoint. Indeed an equality c+x=c′+y would equate two 3-multisets. Since the underlying pairs have disjoint endpoints and each pair has two distinct sites, the right-hand triple cannot contain both endpoints of the left pair. Thus for the original m(X)=|A∩[1,X]| one has, for every integer X≥1,

    k m(X) ≤ W_*(T)+X.

First hold X fixed and take k→∞. Infinitude of A, then X→∞, proves W_*(T)/N→∞ uniformly over all N-site selections from a fixed infinite A. If the original counting liminf is positive, m(X)≥cX^(1/3) eventually. Choosing X of order (ck/3)^(3/2) gives W_*(T) ≫_A N^(3/2). Conversely if W_*(T_j)=o(N_j^(3/2)) along N_j→∞ then the original zero conclusion follows directly. The widths go to infinity, and using X=W_* gives m(X)^3/X≤8W_*²/k³→0. Unlike an unmarked pair-sum count, the optimal width here has the explicit opposite-pair/central-triangle formula and gives a condition entirely on selected actual site coordinates.

The companion checkers/verify_balanced_palette_width.mjs tests every interval with pair-sum endpoints in 48 finite configurations, including 40 genuine B₃ selections. At each of 17,555 windows it runs an independently implemented bipartite augmenting-path matching test on two copies of the anchors, with self-pairing forbidden. A perfect bipartite matching gives equal marginals by symmetrizing; conversely equal marginals imply the bipartite Hall inequalities. The checker also finds an explicit weight-1/0/half obstruction at every failing window. The original zero theorem still requires ruling out all unconstrained B₃ rows with the superlinear widths above.
