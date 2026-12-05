# Pentagon-opposite depth, uniform constants, and exact-rank examples

This is an independent hand proof for finite simple graphs of girth at least five. The order estimate is conditional on the depth of the graph.

For an edge $e=uv$, let $O_G(e)$ consist of the vertices opposite $e$ in a pentagon containing $e$. In the order $u,v,r,x,\ell,u$, the opposite is $x$. A given $x$ has at most one neighbor in $N(u)\setminus\{v\}$, since two such neighbors give a four-cycle through $x,u$. The same holds on the $v$ side. Thus each opposite represents exactly one pentagon through $e$. Opposites avoid both endpoints and their neighbors.

Let $P_0$ consist of the pentagon-free graphs in this universe. Declare $G\in P_{k+1}$ precisely when $G[O_G(e)]\in P_k$ for every edge $e$. Each class is hereditary. Indeed for induced $H\subseteq G$ and $e\in E(H)$, every pentagon in $H$ is a pentagon in $G$, so $O_H(e)\subseteq O_G(e)$ and $H[O_H(e)]$ is induced in $G[O_G(e)]$. Induction starts with the hereditary pentagon-free class. The classes are nested since a pentagon-free graph has only empty opposite sets and nesting passes to all children. Each $P_k$ is closed under disjoint unions since a pentagon belonging to an edge stays within that edge's component.

## The degree and order estimates

Let $H$ be a nonempty induced subgraph of $G\in P_{k+1}$, put $a=\alpha(G)$, and suppose $d=\delta(H)\ge2$. Take a vertex $v$ of degree exactly $d$. Its second sphere has $m=\sum_{w\in N_H(v)}(d_H(w)-1)\ge d(d-1)$ vertices. Triangle and four-cycle exclusion make the branches independent and disjoint. Their union avoids $N_H[v]$, so its independence number is at most $a-1$. Every edge in this union gives a pentagon through $v$, and every pentagon through $v$ gives one such edge. Summing the sizes of the opposite sets along the $d$ edges incident to $v$ counts every such pentagon twice. For $L=\max_{e\in E(H)}|O_H(e)|$, the induced sphere has at most $dL/2$ edges.

For any graph on $m$ vertices with $E$ edges, random-permutation local minima and Cauchy–Schwarz give $\alpha\ge\sum_x1/(d(x)+1)\ge m^2/(m+2E)$. Consequently

$$
\frac{m^2}{m+dL}\le a-1.
$$

For $c\ge0$, $x^2/(x+c)$ is increasing for $x>0$. Cross multiplication leaves $(x-y)(xy+c(x+y))\ge0$ when $x\ge y>0$. Substitute the lower bound $m\ge d(d-1)$ to obtain

$$
d(d-1)^2\le(a-1)(L+d-1).
$$

Suppose $|V(K)|\le4\alpha(K)^p$ on $P_k$, where $p\ge1$. All opposite children of $H$ lie in $P_k$. Their independence numbers are at most $a-1$ since one endpoint of $e$ can join any independent set of its opposites. Hence $L\le4a^p$. The neighbors of $v$ are independent, giving $d\le a$. Together these inequalities give

$$
(d-1)^3\le d(d-1)^2\le5a^{p+1}.
$$

The same upper bound $d\le1+5^{1/3}a^{(p+1)/3}$ holds for the small degrees $0,1$. It therefore bounds the minimum degree in every nonempty induced subgraph. Greedily choose a minimum-degree vertex and remove its closed neighborhood. The chosen vertices are independent, so at most $a$ choices remove all vertices. For $a\ge1$ and $q=(p+1)/3$ this gives

$$
|V(G)|\le a(2+5^{1/3}a^q)\le4a^{(p+4)/3}.
$$

The last step uses $a^q\ge1$ and $5^{1/3}\le2$. The empty graph satisfies the result separately. The girth-six bound gives the base $|V|\le3a^{3/2}$. Starting at $p_0=3/2$ and updating $p_{k+1}=(p_k+4)/3$ yields $p_k=2-1/(2\cdot3^k)$, with the same order constant $4$ at all depths.

## Every level is strict

Given a nonempty graph $B$ in the girth-five universe with vertex set $X$, form $E(B)$ by adding centers $u,v$ and distinct vertices $\ell_x,r_x$ for each $x\in X$. Retain all old edges and add exactly $uv$, $u\ell_x$, $\ell_x x$, $x r_x$, and $r_xv$.

A cycle avoiding the centers lies entirely in $B$, since all attachment vertices become leaves when the centers are removed. A cycle visiting exactly one center goes from that center to two distinct original vertices and back, using four attachment edges and at least one more edge. A cycle using $uv$ has a remaining path of length at least four. A cycle using both centers and avoiding $uv$ has two internally disjoint paths of length at least four. Thus $E(B)$ preserves triangle and four-cycle exclusion.

All opposite sets can be read off from length-four alternate paths.

| Edge | Opposite vertices |
| --- | --- |
| $uv$ | $X$ |
| Old edge $xy$ | $O_B(xy)\cup\{u,v\}$ |
| $u\ell_x$ | $N_B(x)\cup\{r_x\}$ |
| $\ell_x x$ | $\{\ell_y:y\in N_B(x)\}\cup\{v\}$ |

The other two spoke types follow by exchanging left with right and $u$ with $v$. For an old edge, any new length-four alternate path must use two attachment edges out of either old endpoint and return via the same center. This gives exactly the old opposites plus the two centers. For either spoke type at $x$, a pentagon is either the central pentagon through $x$, or uses one old neighbor $y$ and the same-side attachments at $x,y$. In the old-edge row the induced child is $B[O_B(xy)]\sqcup K_2$. Both spoke-row children are edgeless, using the independence of $N_B(x)$.

Write $r(B)$ for the least $k$ such that $B\in P_k$. If $r(B)=r$, the central child is $B$, the old-edge children are in $P_r$ by disjoint-union closure, and the spoke children are in $P_0$. Thus $E(B)\in P_{r+1}$. For $r\ge1$ the central child excludes $E(B)\in P_r$. For $r=0$ any $x\in X$ gives a central pentagon, excluding $E(B)\in P_0$. Therefore $r(E(B))=r+1$. Starting from a singleton yields every exact rank $k$ on $2\cdot3^k-1$ vertices.

If $|X|=n\ge1$, then $\alpha(E(B))=2n$. An independent set using neither center takes at most two vertices from each triple $\{\ell_x,x,r_x\}$, attained by all attachments. When a center is used, at most one from each triple is possible, and $n+1\le2n$. These exact-rank examples have independence proportional to their order.

## General rank restrictions

Every nonempty opposite child loses at least one unit of independence, so every nonempty finite graph in this universe has rank at most $\alpha(G)-1$. There is also an order restriction. For a nonempty opposite set of size $m$, write $s,t$ for the numbers of nonendpoint neighbors of the two endpoints. Each opposite determines one of the $st$ ordered pairs of first neighbors, and two different opposites cannot determine the same pair by four-cycle exclusion. These neighbor sets, the two endpoints and the opposites are disjoint. Thus

$$
|V(G)|\ge m+s+t+2\ge m+2\sqrt m+2.
$$

A chain witnessing rank $k\ge1$ has $k$ successive nonempty opposite children, so iteration gives $|V(G)|>(k+1)^2$. Neither bound makes rank uniformly bounded. For variable rank $k$ the visible gain over $4a^2$ is $\exp(-\log(a)/(2\cdot3^k))$. A fixed power saving follows when the depth is uniformly bounded on the family being considered.

## Exact finite replay

Run `python pentagon_depth_check.py` to reproduce `pentagon_depth_results.json`. The script enumerates all 3,776 labeled girth-at-least-five graphs of orders zero through six, then adds the Petersen and dodecahedral graphs. It compares the formula for 16,339 edge-opposite sets against direct enumeration of five-vertex cycles, tests all 22,267 single-vertex deletions, and checks the degree inequality on 74 graphs of minimum degree at least two. It checks each edge type and the exact rank increase on all 351 nonempty base graphs of orders at most five in the exhaustive sample. The explicit tower's rank is recomputed through rank six on 1,457 vertices. Independence is computed by exact subset recursion through rank three and by the proved expansion formula at larger ranks. Every order inequality uses the exact integer power comparison after clearing the exponent denominator.
