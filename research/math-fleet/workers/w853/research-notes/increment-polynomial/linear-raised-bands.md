# A linearly growing number of arbitrarily raised distance bands

Let \(n\ge2\), \(K\ge1\) and \(n\ge10K\). Give every off-diagonal position of an \(n\)-vertex path a common nonnegative baseline. Give K distinct distance bands arbitrary nested raises: the highest actual band receives \(y_1+\cdots+y_K\), the second receives \(y_2+\cdots+y_K\), and tier \(t\) receives \(y_t+\cdots+y_K\). The diagonal stays zero. For every placement and order of the K actual bands, the entire permanent polynomial in the baseline and raises is coefficientwise at least its value for the natural assignment, with tier \(t\) at distance \(n-t\). In particular all nonnegative values of the raises are allowed. The original integer-valued conjecture of Stefano Spezia, OEIS A085807, uses all the nonzero distance levels. The result here concerns up to one tenth of them.

A second unlimited-degree conclusion holds already for every \(K\le n/2\) when all raised distances are at least K. It also holds under the more general cut criterion below. The proof works with directed partial matchings and counts so that artificial intermediate vertices introduce no change in the size of the final path.

## Which profiles imply the claimed permanent inequality

Distinguish a marked arrow when a raise is used, leaving the ordinary baseline unmarked. For each monomial of degree \(m\) in the raises, count its marked directed matchings having at least \(j\) participating vertices, for every threshold \(j\). Origins must be distinct and destinations must be distinct. A marked tuple with \(v\) participating vertices has exactly \(c(v)\) completions, the number of permutations of \(n-m\) positions avoiding \(n-v\) designated diagonal positions. This number is nondecreasing in \(v\). Thus upper-tail domination suffices by summation by parts. In the natural marked graph only the first K and last K vertices can participate, so it suffices to compare \(m\le2K\). All polynomial weights in the argument have nonnegative integer coefficients. Extra isolated vertices have no effect on these marked profiles.

## Simultaneous sorting in one part of a bipartite graph

Let \(u,v\) belong to the same part of a bipartite marked graph. Each edge weight is zero or a tail sum of the \(y_t\). At each outside vertex \(w\), put the larger of the two edge weights \(uw,vw\) at \(u\) and the smaller at \(v\), symmetrically for the reverse arrows. The two polynomials are comparable coefficientwise. This operation can only decrease every upper-tail profile.

To verify the assertion, fix all arrows that do not touch \(u,v\), together with the other endpoints of the arrows which do touch them. Let \(p\) of \(u,v\) be used as origins and \(q\) as destinations. The outside participating set is fixed. When \(p=0\) the source-side factor is 1; when \(p=1\) the unconstrained sum is \(a_i+b_i\), unchanged by sorting. When \(p=2\) the factor is \(a_i b_j+b_i a_j\), where \((a_\ell,b_\ell)\) are the edge weights at \(u,v\). Sorting both pairs in the same direction decreases this opposite-product sum coefficientwise: if their previous orderings disagree, the decrease is the product of the two nonnegative weight differences. Identical statements hold on the destination side. Source/destination assignments are independent since the marked graph contains no edge \(uv\).

Except when \(p=q=1\), the number of participating vertices among \(u,v\) is fixed. The fixed upper tail is either zero or the product of the two nonnegative factors just analyzed. When \(p=q=1\), all four choices have invariant total, whereas the two choices using both vertices have exactly the opposite-product sum, decreased by sorting. These are all possible nontrivial upper tails. This proves the assertion even when the same outside vertex is used as both an origin and a destination.

Repeat comparators in an elementary sorting network on the right part. The result sorts all left rows simultaneously, with larger edge weights first in a common ordering of the right vertices. Thus any bipartite marked graph whose left-row counts at each tier threshold dominate those of a common sorted target dominates the target in every marked upper tail whenever the target's rows are already sorted in that right ordering. After sorting the actual graph, monotonicity is entrywise.

## The natural staircase and the outer-distance case

Take \(X=\{0,\ldots,K-1\}\) and let \(Y\) contain all other path vertices. Order its last K vertices from the rightmost endpoint inward. The natural upper K graph joins \(i\in X\) to the right vertex at boundary depth \(j\) with tier \(i+j+1\), whenever \(i+j<K\). Its row at \(i\) therefore has exactly \((s-i)_+\) edges of tier at most \(s\), for \(1\le s\le K\).

For any list of \(a\) distinct positive actual distances, the degree at vertex \(i\in X\) is at least \((a-i)_+\): the choices \(i+d<n\) miss at most the \(i\) very largest distances. If all raised distances are at least K, none is internal to X. Retain only the actual marked edges crossing \(X,Y\), discarding any other marked contributions. For each threshold \(s\), every left-row count is then at least the natural count. Sorting in Y proves the asserted polynomial inequality. More generally any cut with K ordered left vertices and at least these same cross-degree counts works.

## Restoring arbitrary inner bands by private edges

Call an actual tier inner if its distance \(d<K\); other tiers are outer. Keep the actual outer marked edges crossing the cut. For each inner tier \(t\) and each left vertex, add one edge of tier \(t\) to its own fresh right-hand vertex. If \(h_s\) of the first \(s\) tiers are inner, the left-row cross count at threshold \(s\) is at least
\[
  (s-h_s-i)_++h_s\ \ge\ (s-i)_+.
\]
Sorting the right part, including the added vertices, proves that this synthetic graph dominates the natural graph in all marked upper tails. Now move the left endpoint of each added edge to its own fresh vertex. This operation splits shared vertices: the obvious injection preserves every directed marked matching and can only increase its number of participating vertices. Thus a graph consisting of the actual retained outer core and K fully private independent edges for each inner tier still dominates the natural marked profiles.

It remains to realize this latter graph inside the original actual graph in the sense of upper-tail counts, with at most \(2K\) marks. Fix the chosen outer-core tuple. Process the inner tiers in increasing tier order. Suppose the current tier uses \(h\ge1\) distinct private *undirected* edges, each carrying one or both marked directions. At most \(2K-h\) marked arrows have already been fixed, so there are at most \(4K-2h\) forbidden vertices. A single actual distance band is a disjoint union of paths and has degree at most two. After deleting these vertices its band contains at least
\[
 (n-d)-2(4K-2h)\ \ge\ n-9K+1+4h
\]
edges. Deleting vertices preserves its path-forest structure.

If a path forest has \(e\) edges, it has at least \(\binom{e-h+1}{h}\) matchings of size \(h\). List the edges in their path orders and concatenate the lists. Any \(h\) nonconsecutive indices in this list form a matching; the formula is the elementary count of those index sets. Here \(e-h+1\ge n-9K+2+3h\ge K\), so there are at least \(\binom Kh\) possible actual matchings. Select a fixed injection from the \(h\)-subsets of the K private edges into actual \(h\)-edge matchings avoiding all previously used vertices. Order the two selected edge sets, transfer the directed arrows and their individual colors in that order, and then continue to the next tier. Unused private edges need no representatives.

The final receiver recovers the outer core by its actual distance labels. At each inner tier it then knows the earlier tuple, the actual undirected matching and its size \(h\), hence the private subset and its ordered arrows and colors. This proves injectivity. The choices are all disjoint from earlier vertices, so the private model's participating-vertex count is preserved. The original graph can only have further marked configurations. Applying the completion argument proves the theorem.

The local sorting argument is consistent with the graph-compression literature on ordinary bipartite matching counts (L. Keough and A. J. Radcliffe, *Graphs with the fewest matchings*, Combinatorica 36 (2016), 703–723, doi:10.1007/s00493-014-3188-y). The proof here includes the directed participating-vertex upper tails and simultaneous tier colors needed for derangement completion. No priority claim is made.
