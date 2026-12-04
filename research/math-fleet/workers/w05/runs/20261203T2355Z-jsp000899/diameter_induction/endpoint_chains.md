# Monotone distance chains on all diameter endpoints

Let $Q=(q_0,\ldots,q_{m-1})$ be the nonisolated diameter vertices of a finite planar point set, ordered on its convex hull, with at least three such vertices. Every diameter endpoint is exposed in the corresponding diameter direction. Thus the points of $Q$ form a strictly convex polygon. Two diameter edges without common endpoints cross: otherwise their endpoints in convex order would have diagonals whose total length exceeds that of the two diameter edges.

For any $x\in Q$, its diameter neighbors form a contiguous block in the cyclic list cut open at $x$. Indeed if $u,z,v$ occur successively in that order in the arc between two such neighbors $u,v$ away from $x$, a diameter edge from $z$ must intersect both $xu$ and $xv$. In the convex polygon no chord from $z$ can do this except $zx$, including the cases of a shared endpoint $u$ or $v$. As $z$ has a diameter neighbor, it also belongs to the block.

The distances from $x$ are strictly increasing in either cyclic direction up to the first neighbor in that block. To see this, number from $x=q_0$ and let $q_W$ be its first forward diameter neighbor. For $1\le j<W-1$ take any diameter neighbor $c$ of $q_{j+1}$. It cannot be $x$, and if it is not $q_W$ the edge $cq_{j+1}$ must cross $xq_W$. Thus $c$ is on the closed arc from $q_W$ towards $x$, excluding $x$. The perpendicular bisector of the side $q_jq_{j+1}$ cuts the convex polygon at that side's midpoint and once on the complementary boundary arc. The affine functional $|z-q_j|^2-|z-q_{j+1}|^2$ is negative at $q_j$, positive at $q_{j+1}$ and nonpositive at $c$. On the arc from $c$ via $x$ towards $q_j$, strictly after $c$, it is negative. This proves $|x-q_j|<|x-q_{j+1}|$. The very first step is positive and the final step reaches the diameter for the first time. Reversing the cyclic ordering gives the other direction. The proof includes bipartite diameter graphs and arbitrary numbers of degree-one vertices.

Write $a_x,b_x$ for the numbers of boundary steps from $x$ in the two directions to its first diameter neighbor, and $d_x$ for its diameter degree. Then
\[
 a_x+b_x+d_x-1=m,\qquad \max(a_x,b_x)\le s
\]
whenever the whole set has at most $s$ distinct distances. The two numbers count strictly increasing lists of positive lengths, each capped by the global palette. For a leaf $a_x+b_x=m$. Relative to its unique neighbor its position on the boundary must then be an integral step between $m-s$ and $s$. Consequently a given vertex has at most $2s-m+1$ leaves whenever there is at least one leaf. At the extremal value $m=2s-1$ there are just two possible leaf positions. Each leaf sees the *entire* global palette in strict order along its longer chain, which has $s$ steps.

## The cover formula and attachment arcs

Suppose the diameter graph contains an odd cycle of length $r=2k+1$. Its remaining nonisolated edges are leaves. This follows since every additional edge must touch this cycle (an edge disjoint from it would separate the ends of every edge of an odd cycle), and a chord or an outside site with two cycle neighbors would create an even cycle. The usual crossing proof of oddness is given in the [diameter reduction](../diameter_ten_core/reduction.md).

For clarity, order the cycle vertices on their hull as $p_0,\ldots,p_{r-1}$. Their cycle edges are the step-$k$ chords. All leaves at $p_{j+k+1}$ lie between $p_j,p_{j+1}$ in the full order on $Q$. After cyclic reindexing let the parent be $p_0$. Its internal cycle partners are $p_k,p_{k+1}$. The leaf edge must cross both $p_1p_{k+1}$ and $p_kp_{2k}$, which are cycle edges disjoint from the parent. The boundary endpoint of the leaf edge is therefore in both open arcs $(p_1,p_{k+1})$ and $(p_k,p_{2k})$ away from $p_0$, whose common part is the gap $(p_k,p_{k+1})$. For $k=1$ those two edges are the same, and the same conclusion holds. The leaf points in this gap lie on the common radius-diameter minor arc centered at $p_{j+k+1}$.

If $\ell_j$ is the number of leaves in this gap, for each $i$ the two increasing chains from $p_i$ give, in particular,
\[
 k+\sum_{j=i}^{i+k-1}\ell_j\le s.
\]
In this sum the chain includes all inserted leaves in the indicated arcs and ends at its first cycle diameter neighbor. Its last vertex is the first neighbor of the diameter block because the leaves of $p_i$ occupy the *following* gap.

If at least one leaf occurs, let $p$ be the number of cycle vertices bearing leaves, $\ell=\sum_j\ell_j$, and $o$ the number of odd-order path components left in the cycle after deleting its $p$ leaf-bearing vertices (zero-length gaps contribute zero). Then the minimum diameter-cover number is
\[
 c=p+(r-p-o)/2=(r+p-o)/2.
\]
A minimum cover can choose all $p$ leaf-bearing vertices instead of their incident leaves. A maximum matching pairs each of those $p$ vertices with a separate leaf, then takes a maximum matching in each remaining path, attaining the same number. For the whole set of $n$ sites this reads $n-2c=(n-r-\ell)+(\ell-p)+o$. Thus when $n=2s+2$, $m=r+\ell\le2s-1$ and $c=s-1$, there are only two possibilities. If $m=2s-2$, every parent has just one leaf and all the gaps have even length. If $m=2s-1$, then $(\ell-p)+o=1$, so either exactly one doubled leaf parent and no odd gap, or no doubled parent and exactly one odd gap. The remaining case with no leaves is the bare cycle, already subject to [odd-cycle rigidity](../odd_diameter_rigidity/from_thirteen.md).

These conditions rule out many attachment patterns. They do not force a large cycle: an ordinary even regular polygon has a diameter perfect matching and no cycle at all, and arbitrary additional sites sufficiently near the center preserve this graph. Four such sites can be chosen away from the finite forbidden lines for no three collinear. This example illustrates the geometric and cover-count obstruction and does not attain the putative counterexample distance bound. The present arguments do not show that every hypothetical counterexample has a two-vertex diameter cover or a long bare odd cycle.
