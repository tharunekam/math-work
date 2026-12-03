# Two restricted replacement results for square-free cube subgraphs

Let $g(d)$ be the maximum number of retained edges in a signing of $Q_d$ in which each square has sign product $-1$. An edge is retained exactly when it has sign $+1$. Thus every such retained graph is square-free. The unrestricted replacement question asks whether every square-free subgraph can be replaced, with no loss of edges, by a signing of this kind. The results below concern two classes of replacements. Neither establishes the unrestricted assertion.

For a fully frustrated signing let $A$ denote its symmetric signed adjacency matrix (zero on nonedges). Then $A^2=dI$. The diagonal counts the $d$ incident edges; at distance two the two products from the two paths cancel because their square is negative. All other off-diagonal entries vanish. In bipartite form write $B$ for the even-to-odd block. Its rows and columns are indexed by $N=2^{d-1}$ vertices in each part, and $\|B\|=\sqrt d$. If the edge number reaches $(d+\sqrt d)2^{d-2}$ then every vertex has signed degree $+\sqrt d$. Indeed the norm bound for $\mathbf1^TA\mathbf1$ is attained and $A\mathbf1=\sqrt d\,\mathbf1$. Power-of-four dimensions admit such signings. Wang proves that in dimension $r^2+1$ every frustration minimizer has signed degrees $r-1$ or $r+1$ in both parity classes. [Huang, signed adjacency identity](https://annals.math.princeton.edu/2019/190-3/p06) · [Brass, Harborth and Nienborg](https://doi.org/10.1002/jgt.3190190104) · [Wang, spectral equality and local fields](https://arxiv.org/html/2611.14906v1)

## 1. Gluing two spectrally extremal facets

**Theorem.** Let $d=4^t$ with $t\ge0$. In the two $Q_d$ facets of $Q_{d+1}$ choose any two fully frustrated signings $H_0,H_1$ attaining the spectral edge bound. Suppose $G$ is square-free and each horizontal facet of $G$ is a subgraph of the corresponding positive-edge graph. Arbitrary horizontal deletions and arbitrary vertical edges are allowed. Then
$$
 |E(G)|\le2g(d)+2^{d-1}.
$$
An explicit odd-square signing in $Q_{d+1}$ attains the right side. In particular every such $G$ has an odd-square replacement with at least as many edges. This right side is also $g(d+1)$ by the following field bound.

**Common perfect matching.** Identify the two base cubes by the vertical edges, so their matrix indices agree. Write $C=(B_0+B_1)/2$. Its entries are $-1,0,1$. Its positive support is *exactly* the common positive-edge graph, since the signs must both be $+1$. Its norm is at most $\sqrt d$, and its row sums are all $\sqrt d$ by spectral equality for both signings. Given any set $S$ in the even part, let $T$ be its positive-support neighbor set. Entries from $S$ to the complement of $T$ are nonpositive. Hence
$$
 \sqrt d\,|S|\le\mathbf1_S^T C\mathbf1_T\le\sqrt d\sqrt{|S||T|}.
$$
Hall’s theorem gives a matching of all $N$ even vertices to the $N$ odd vertices in the intersection. The matching can depend on the chosen signings.

**Edge charge.** The matching partitions the $2N$ vertical columns into $N$ pairs. If $V$ vertical edges are selected, the number of pairs with both selected is at least $V-N$. Each such pair forms a square with two originally positive horizontal edges, one in each facet. At least one must be deleted in $G$, and the pairs require distinct deletions. Thus $V-N$ is at most the total number of horizontal deletions, proving the edge bound even when $V<N$. For attainment, use the same extremal signing in both facets and retain precisely the vertical edges above even base vertices. Each mixed square has one vertical plus either zero or two horizontal edges. Each horizontal square has odd size by construction, and the graph has exactly $2g(d)+N$ retained edges.

**Optimality among odd-square signings.** For $d=1$ the resulting square has three retained edges, the odd-square maximum. More generally write $r=\sqrt d$. In dimension $n=r^2+1$ the signed degree $a(v)$ is an integer of parity $n$, opposite to that of $r$, for every positive integer $r$ (odd or even). Thus $(a-r)^2\ge1$. The identity $A^2=nI$ gives $\mathbb E[a^2]=n$, so $1\le n-2r\mathbb E[a]+r^2$ yields $\mathbb E[a]\le r$. Hence $g(d+1)\le(d+1+r)2^{d-1}=2g(d)+2^{d-1}$. Our construction attains this value. Equality in the mean bound requires $a(v)\in\{r-1,r+1\}$ everywhere. For the application below when $r$ is arbitrary, attainment for every positive integer $r$ is precisely Wang’s Theorem 1.1, first formula. Its separate six-dimension extension has the additional hypothesis $4\mid r$. [Wang, Theorem 1.1](https://arxiv.org/html/2611.14906v1#S1)

## 2. Arbitrary deletions and additions in one parallel class

**Theorem.** Let $H$ be any fully frustrated signing of $Q_n$, $n\ge2$. Fix an axis and write $\nu(x)$ for the sign of the corresponding edge over $x\in Q_{n-1}$. For each missing axis edge ($\nu(x)=-1$), assume the average of the signed degrees of its two endpoints in the full cube is at least $\sqrt{n-1}-1$. There exist vertex-disjoint coordinate squares, one for every missing axis edge, such that the other three edges of its square are all retained. Consequently a square-free replacement which introduces edges only from this axis cannot improve on the edge count of $H$, even if arbitrary edges elsewhere can be removed.

**Exact row sums.** Split along the axis, keep the common base coordinates in their natural order, and let $A_0,A_1$ be the symmetric signed adjacency matrices of the two horizontal facets. Put $C=(A_0+A_1)/2$, on all $2^{n-1}$ base vertices. Each horizontal facet is fully frustrated, so $\|C\|\le\sqrt{n-1}$. If $D_0(x),D_1(x)$ are the *full* signed degrees of the two endpoints, then
$$
(C\mathbf1)(x)=\tfrac12(D_0(x)+D_1(x))-\nu(x).
$$
The positive support of $C$ consists exactly of base edges positive in both layers. At such an edge $xy$ the square-product condition gives $\nu(x)\nu(y)=-1$. Thus the positive-support graph is bipartite also with respect to the two vertical statuses.

Take any set $S$ of missing columns and let $T$ be its positive-support neighbors, all retained columns. The row-sum hypothesis and the norm comparison give the same inequality as above with $d=n-1$. Hall therefore matches each missing column to a distinct retained column along a common positive edge. The square on these two columns has precisely the asserted three retained edges. Distinct pairs use disjoint columns and hence disjoint square vertices. Each proposed new axis edge requires an old edge removed from its own square, giving the cardinality conclusion.

This applies to every axis of every spectrally attaining signing in power-of-four dimension $n\ge4$, because its signed degrees equal $\sqrt n$. It also applies to every axis of every optimal fully frustrated signing in dimension $n=r^2+1$, by Wang’s local-field characterization. These are restrictions on simultaneous changes anywhere in a parallel class, independent of any single-star argument.

## Scope

The first theorem requires actual facet containment in positive graphs of regular odd-square signings. An arbitrary square-free facet can contain a negative six-cycle and so need not be contained in any fully frustrated positive graph. The second theorem allows arbitrary deletions but confines all added edges to one direction in one reference signing. The matchings for distinct directions need not use disjoint retained edges. Neither theorem proves that every near-extremal square-free graph has the required structure. The original asymptotic density question remains open.
