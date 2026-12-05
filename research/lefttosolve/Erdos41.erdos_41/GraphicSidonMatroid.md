# Graphic form of the order-two Sidon matroid in an integer B₃⁺ set

Dias da Silva and Nathanson proved that the $B_h$ subsets of a finite $B_{(2h-1,h-1)}$ set form the independent sets of a matroid. For $h=2$ their hypothesis is precisely $B_3^+$. For integer sets, [BalancedIntersectingTriplePartition.md](BalancedIntersectingTriplePartition.md) identifies the graph representing this matroid and yields an exact online rank formula for all prefixes. Here ordinary $B_2$ and ordinary $B_3$ have the same subsets inside the given $B_3^+$ set, by canceling one common value from an equal triple sum. See [Dias da Silva and Nathanson, *Maximal Sidon sets and matroids*, Discrete Math. 309 (2009), Theorem 4](https://arxiv.org/abs/math/0504226).

Use the full component classification proved in the linked note. Each antipodal sum component has $m$ ordinary pairs, called its arms, and optionally one central singleton for a diagonal representation. Each parallel equal-gap component has $m$ two-element arms and no center. Regard an isolated rectangle as two arms by choosing the two sides of its additive identity. A vertex in no relation is free. In each nontrivial component the supports of all pair relations are *exactly* the unions of two complete arms, counting the center, when present, as a one-element arm. This follows in an antipodal component from the definition of a representation of its sum. In a parallel component two whole arms form a rectangle, and the isolation proof shows every other relation must be such a rectangle.

Construct a graph separately for each component using two terminal vertices and $m$ paths of length two between them, the internal vertices of the paths distinct. Label the two edges of each path by the two elements in its arm. A central singleton labels one additional direct edge between the terminals. Represent every free element by a bridge. The cycles in this graph use exactly two complete paths between the terminals. Hence the graphic matroid has exactly the ordinary $B_2$ (equivalently $B_3$) subsets of the original set as independent subsets. In particular these integer Sidon matroids are graphic even when the symmetric and parallel components are intermixed. The finite construction and the independent-set characterization apply componentwise to countably infinite integer sets as well.

For a finite portion $P$ of the vertices, write $k_C(P)$ for the number of full arms of component $C$ contained in $P$, counting an included center as one full arm. The maximum size of a genuine $B_3$ subset of $P$ is
\[
                        r(P)=|P|-\sum_C \max(0,k_C(P)-1).
\]
Every component allows at most one complete arm, and deleting a single element from each excess complete arm is sufficient. In particular the increasing greedy rule “include the next vertex whenever it keeps ordinary pair sums unique” computes one genuine $B_3$ subset $B$ that satisfies $|B\cap P_n|=r(P_n)$ for *every* prefix $P_n$, without knowing future vertices. Indeed its output restricted to any prefix is maximal there. A maximal feasible selection includes all available elements of every originally incomplete arm and, if any full arm is available, completes exactly one, keeping all but one element of every other full arm. This proves maximality implies the rank formula directly.

The count of all genuine $B_3$ subsets by size also factors. A component with $m$ double arms and $\delta\in\{0,1\}$ central singletons contributes the polynomial
\[
                 (1+t)^\delta(1+2t)^m
                      +m\,t^2(1+2t)^{m-1}.
\]
The first term chooses at most one from each double arm; the second completes exactly one and omits the center. Free vertices contribute $1+t$. Consequently the number of maximum bases of an ordinary component is $m2^{m-1}$ without a center and $(m+2)2^{m-1}$ with it. For a finite $A$ multiply these factors and include all free vertices. These formulas count subsets retaining their actual integer values.

The balanced two-sided partition and its sharp factor one half are established in the companion proof. The present formula gives the exact larger share available to one increasing greedy class, including the gain when many distinct components or incomplete arms persist. The unrestricted Erdős 41 growth question remains open.
