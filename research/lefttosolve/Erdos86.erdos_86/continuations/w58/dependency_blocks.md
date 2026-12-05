# Direction dependencies restrict the edge density of a square-free cube graph

Let $G\subseteq Q_n$ have no four-edge square, with $n\ge1$. Write $p_i$ for the proportion of edges retained along direction $i$, $p=n^{-1}\sum_i p_i$, and $D(G)=n(p-1/2)$. Its direction dependency digraph has an arc $j\to i$, for $j\ne i$, if toggling bit $j$ changes the indicator of a direction-$i$ edge somewhere. Both the size and the cycle rank of the direction dependencies constrain density. The largest strongly connected component size $K$ satisfies
$$
     p\le \tfrac12+\frac{K}{2n}.
$$
If the dependency digraph has directed cycle rank $r$ and a maximum matching covers a proportion $w$ of all vertices, the stronger rank estimate is $n(p-1/2)\le(r+1)w/2$. When $K\ge2$, the numerator $K/2$ can be reduced to $3K/8$. The constant $1/2$ for $K=1$ is attained in every positive dimension.

## One block and a matching

Suppose the $m$ old directions of a square-free graph $P\subseteq Q_{m+k}$ form the same graph $H\subseteq Q_m$ at every choice of the new bits. At each old vertex $x$, let $A_x\subseteq Q_k$ be its graph in the new directions. For $k\ge1$ let $p_x=|E(A_x)|/(k2^{k-1})$ and $p'=2^{-m}\sum_xp_x$. For any graph $F$ on all vertices of a cube, let $u(F)$ be the proportion of vertices missed by a maximum matching.

Take a maximum matching $M$ of $H$ and write $W$ for its unmatched vertices, $u=u(H)$. For every $xy\in M$, the two fiber graphs $A_x,A_y$ share no edge: that edge together with the two retained old edges would form a full square. Thus $p_x+p_y\le1$. Put $t=2^{-m}\sum_{x\in W}p_x$. Summing over the matched and unmatched vertices gives $p'\le(1-u)/2+t$.

Copy $M$ into all $2^k$ old-coordinate layers. For each $x\in W$, choose the direction of $A_x$ containing the most edges and add all its edges to the matching. It contributes at least $2^{k-1}p_x$ edges, and the additions at different old vertices have disjoint endpoints. Hence $u(P)\le u-t$. In particular $u(P)\le u(H)$ and
$$
 p'-\tfrac12\le u(H)/2-u(P)\le \tfrac12\bigl(u(H)-u(P)\bigr).
$$
Nonnegativity of the last term permits taking the positive part on the left.

If the steps of a tower append blocks of size at most $K$, each step adds $k(p'-1/2)$ to $D$. The sum of the positive *densities* $ (p'-1/2)_+$ is bounded by half the initial unmatched fraction. Therefore the gain in $D$ over the seed is at most $K u(\text{seed})/2$.

## Application to unrestricted dependency digraphs

Topologically order the strongly connected components, orienting arcs from an input direction to the row depending on it. An earlier row is insensitive to every later coordinate. Fix all later coordinates at zero and add components in this order, starting at the one vertex of $Q_0$. At each step the earlier rows are identical on the newly added layers, and the entire partial graph is a face restriction of $G$. The one-block bound therefore applies with initial unmatched fraction one. No symmetry of the new fibers is required.

For the refinement when $K\ge2$, take the first block with positive density increment $d=p'-1/2$; blocks with nonpositive increments can only lower the total. If its size is $k$, the subsequent gain in $D$ is at most $K u(P)/2$ and $u(P)\le1/2-d$. Thus total gain is at most $K/4+(k-K/2)d$. For $k\le K/2$ this is at most $K/4$. Otherwise $k\ge2$, and averaging the three-edge cap over the squares in each fiber gives $d\le1/4$. This proves $D(G)\le3K/8$. For $K=1$, retain the first row fully and retain a direction-$i$ edge, for $i>1$, exactly when the parity of the preceding bits is even. A face using $j<i$ has only one retained $i$-edge, and the resulting mean degree is $1+(n-1)/2$.

For any set of directions $U$, remove directions of density at most half from $U$, fix the bits outside the remaining set $U_+$, and apply the density bound on every such face. Restrictions can remove dependencies and cannot introduce arcs. Averaging gives
$$
  \sum_{i\in U}(2p_i-1)_+\le K(\Gamma[U_+])\le K(\Gamma[U]),
$$
where $K(\varnothing)=0$. In particular, removing $h$ directions loses at most $h$ from the positive-part sum. If $p\ge1/2+\varepsilon$, a component of size at least $2\varepsilon n-h$ still exists after removing them whenever this quantity is positive.

## Directed cycle rank

Use cycle rank zero for an acyclic digraph. For a cyclic strongly connected digraph use one plus the minimum cycle rank after deleting a vertex. For a graph with more than one strongly connected component use the maximum of their ranks. Rank is monotone under deleting arcs or vertices: induct on the larger graph; if it is strongly connected, delete a rank-minimizing vertex, whose removal also reduces each component of the smaller graph containing it to a subgraph of the reduced larger graph. Components avoiding the vertex are already subgraphs of that reduced graph. If the larger graph is not strongly connected, every smaller component lies inside one larger component.

For a general fiber bound $D(A_x)\le a$, $a\ge0$, one already has $D(A_x)\le 2a p_x$. The left side is nonpositive when $p_x\le1/2$, and otherwise $a\le2a p_x$. Summing over the unmatched vertices alone therefore gives $k(p'-1/2)\le2a(u(H)-u(P))$.

A sharper induction tracks the *matched* fraction $w(F)=1-u(F)$. At every unmatched old vertex use a maximum matching of its entire new fiber. This proves
$$
  2^{-m}\sum_{x\in W} w(A_x)\le u(H)-u(P)=w(P)-w(H).
$$
If every fiber satisfies $D(A_x)\le c\,w(A_x)$ for a common $c\ge0$, the matched old pairs contribute nonpositively because $D(A_x)+D(A_y)=k(p_x+p_y-1)\le0$. Consequently
$$
          D(P)-D(H)\le c\bigl(w(P)-w(H)\bigr).
$$
This propagates the same coefficient $c$ across any number of SCC blocks.

We claim that every square-free cube graph with dependency cycle rank at most $r$ satisfies
$$
                     D(G)\le \frac{r+1}{2}\,w(G).
$$
The singleton $Q_0$ has $D=w=0$. For rank zero, all blocks are single directions. An empty one-direction fiber has $D=-1/2$, $w=0$, and a full one has $D=1/2$, $w=1$. Telescoping proves the claim with coefficient $1/2$.

For the induction step, put $c=r/2$ and order the SCCs. Consider a cyclic SCC and choose a rank-reducing direction $i$. For each fixed old vertex, split its fiber $A$ on bit $i$ into facets $T_0,T_1$. In each facet every dependency belongs to the original SCC minus $i$, so its rank is at most $r-1$. Write $q$ for the retained fraction of the $i$-edges. Combining maximum matchings in the two disjoint facets gives $(w(T_0)+w(T_1))/2\le w(A)$. Independently, the retained $i$-edges form a matching, so $q\le w(A)$. Thus
$$
 D(A)=\tfrac12(D(T_0)+D(T_1))+q-\tfrac12
     \le c\,w(A)+\tfrac12q
     \le (c+\tfrac12)w(A),
$$
where $q-1/2\le q/2$ uses $q\le1$. A singleton SCC satisfies this bound by the rank-zero calculation. Telescoping the block inequality with this common coefficient proves the induction step.

In particular $p\ge1/2+\varepsilon$ requires $r\ge2\varepsilon n-1$. If up to $h$ directions are removed, then restricting and averaging over the remaining positive-density directions as above yields rank at least $2\varepsilon n-h-1$ whenever this is positive. More precisely, for nonempty $U_+$ the sum $\sum_{i\in U}(2p_i-1)_+$ is at most $1+\operatorname{rank}(\Gamma[U_+])$. The estimate gives a structural condition on a counterexample; it does not establish a rank bound on all maximizers.

`dependency_blocks.py` checks the one-block inequalities, SCC bounds, rank bound and induced-subset bound on small cubes by constructing actual matchings and dependency graphs. The finite scope and counts are recorded in `dependency_blocks.json`.
