# All permutations of the upper half of the bands

Let D have entries |i-j| on 0,...,n-1, and put h=ceil((n-1)/2). Every permutation f of the positive bands that fixes 1,...,h-1 satisfies per(f(D)) >= per(D). The proof uses the exact distribution of distance counts in a permutation drawn with probability proportional to its natural distance product. No large-dimension approximation enters.

## Reflecting one unmatched point

Take equally many row and column points on a line, with kernel |x-y|, and fix a reflecting plane halfway between two consecutive integers. Pair symmetric points separately among the rows and among the columns. Assume that all singleton points except a distinguished one lie in one open half-line. Keeping its radius and all the other points fixed, putting the distinguished singleton in the opposite half-line gives a permanent at least as large.

To see this, regard a perfect matching as a labelled matching of row slots to column slots. At every pair of slots of the same radius, independently and uniformly swap the signs attached to those slots. This averaging leaves the sum over all matching bijections unchanged. Fix one slot matching and collapse each pair of slots to a vertex. The resulting bipartite multigraph consists of paths between singleton endpoints and cycles; double edges count as two-edge cycles. The swaps at different vertices are independent and equally likely. For every edge the kernel is U-st V, where U=max(a,b), V=min(a,b), a,b are its endpoint radii and s,t their signs. In the expansion, a choice of V edges survives averaging only when the number chosen at every paired vertex is even. Each component therefore contributes either its empty or its full choice. On a cycle of e edges there are e paired vertices, each contributing the product -1 of its two slot signs, so its factor is prod U + prod V. On a path of e edges there are e-1 paired vertices, so its factor is prod U - s_first*s_last prod V. Every factor is nonnegative. The distinguished endpoint belongs to a path, whose other endpoint has the common singleton sign, and moving it to the opposite half-line weakly increases just that factor. Labelled matching indices and multiplicities agree between the two sums.

## Cofactors beyond the midpoint

Write C_ij for the permanent with row i and column j deleted. Set F_d=sum_{i=0}^{n-d-1} C_{i,i+d} and m=n-d. Fix h<=d<=n-2 and 0<=i<=m-2. Put j=i+d. Reflect about j+1/2 to compare the cofactors with row i omitted and either column j or j+1 omitted. Here j is at or to the right of the midpoint of the interval, and i<2j+2-n. The row i is in the left overhang, outside the interval whose points have reflected partners. Hence all other singletons after deletion are on the left. Deleting j leaves the distinguished singleton j+1 on the right. The reflection result gives C_{i,j} >= C_{i,j+1}.

Next reflect about i+1/2 to compare the cofactors with column j+1 omitted and either row i or row i+1 omitted. The plane is at or to the left of the midpoint, and the omitted column j+1 lies in the right overhang since i<=n-d-2<=d-1. All other singletons are on the right. Deleting row i+1 leaves i on the left, showing C_{i+1,j+1} >= C_{i,j+1}.

Consequently each summand on band d+1 is bounded by both adjacent summands on band d. Writing c_i=C_{i,i+d} gives
    F_(d+1) <= sum_(i=0)^(m-2) min(c_i,c_(i+1)) <= (m-1) F_d / m.
For the last step, bound each minimum by the weighted average with weight (m-1-i)/m on c_i. Every c_i acquires the same total weight. Since m<=d+1, this proves (d+1)F_(d+1)<=d F_d.

## Returning to the full permanent

Under the natural law on derangements sigma proportional to prod_i D_{i,sigma(i)}, the expected number of edges of distance d is 2d F_d/per(D), by the cofactor formula and symmetry. These expectations decrease on h,...,n-1. On this set every permutation of the increasing list log h,...,log(n-1) has scalar product with the expectations at least that of the increasing list itself. Thus the mean of sum_i log(f(|i-sigma(i)|)/|i-sigma(i)|) is nonnegative. The exponential moment of this quantity is exactly per(f(D))/per(D); Jensen proves the claim. The case n=1 is immediate and dimensions with fewer than two upper bands are vacuous.

The registered minimum also permits permutations moving the smaller bands. This argument alone does not settle that part.
