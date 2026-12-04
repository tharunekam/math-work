# Local rational formulas after erasing arbitrary distance colors

Let $S$ be a finite set of $n$ distinct real planar points with no three collinear and let $\Delta$ denote its set of positive squared distances. Choose any $J\subseteq\Delta$ with $q=|J|\le (n-1)/100$. For each $z\in J$ there is a set $U_z\subseteq\Delta\setminus J$ of at most 27 labels such that

\[
 z\in\mathbb Q(U_z).
\]

Only additions, subtractions, multiplications and divisions by nonzero rational expressions in the selected squared lengths are needed. The selection of anchors may use which edges have the same length. The assertion concerns the value on a fixed distance pattern. The retained unlabeled list alone need not identify the erased pairs.

## A triangle with many entirely retained extensions

Suppose $q\ge1$, hence $n\ge101$. Write $G$ for the union of edges with squared lengths in $J$, and $h$ for its mean degree. For a pin $p$ and $c\in J$, let $t_{pc}$ count sites at squared distance $c$ from $p$. Then $\sum_{p,c}t_{pc}=nh$. Counting a pin and an unordered pair equidistant from it gives

\[
 \sum_{p,c}\binom{t_{pc}}2\le 2\binom n2.
\]

Indeed every pair's perpendicular bisector contains at most two sites. Cauchy--Schwarz therefore gives $(nh)^2\le nq(2n(n-1)+nh)$, hence

\[
 h\le \frac{q+\sqrt{q^2+8q(n-1)}}2
 \le (n-1)\frac{1+\sqrt{801}}{200}<\frac{3(n-1)}{20}.
\]

Each edge in a uniformly random ordered four-tuple of distinct sites belongs to $G$ with probability $h/(n-1)$. A union bound shows that all six squared distances are retained with probability larger than $1/10$. Average over the first three ordered pins. There is a triple whose three lengths are retained and with more than $(n-3)/10$ choices of fourth site giving all six retained distances. Let $B$ be the set of these fourth sites. For $n\ge101$,

\[
 (n-3)/10\ge 2(n-1)/100+3\ge2q+3.
\]

## Recovering an arbitrary squared length

In the affine frame of the three pins their Gram matrix has entries over the field of their three retained squared distances and is invertible. If the distances from a target to three known noncollinear sites are retained, subtracting the three squared-distance equations pairwise gives two independent linear equations for its affine coordinates. If those three distances are equal, their differences are known to be zero and the same linear equations require no numerical spoke label. Their coefficient matrix is invertible since the three sites are noncollinear and the Gram form is nonsingular.

Every member of $B$ is recovered from the frame and its three retained spoke labels. To recover an endpoint $x$ outside the frame and $B$, use three retained distances from $x$ to distinct members of $B$ if available. Otherwise at least $|B|-2>2q$ spokes into $B$ have their squared length in $J$. Three then have one and the same squared length, and $x$ is the circumcenter of their three endpoints in $B$. A member of the frame already has known coordinates. A member of $B$ needs just its three retained spokes to the frame.

To compute a squared distance $|x-y|^2$, the two endpoint calculations together require at most six sites of $B$, each with at most three spoke labels to the frame. Each endpoint can use at most three additional retained spoke labels, and the Gram matrix uses at most three. Thus at most $6\cdot3+2\cdot3+3=27$ retained squared values suffice. The final squared distance is the Gram quadratic form applied to the coordinate difference.

## Disjoint supports and linear dependence count

Put $k=\lfloor(n-1)/100\rfloor$. The total number $d$ of lengths exceeds $k$ when $k\ge1$: otherwise erasing all positive labels contradicts the positive density of entirely retained four-tuples above. For $k\ge1$ each $z\in\Delta$ has at least $\lceil k/27\rceil$ pairwise disjoint sets of other labels $U_i$, each of size at most 27 and each satisfying $z\in\mathbb Q(U_i)$. At each step erase $z$ and all previous supports. Before iteration $t+1$ at most $1+27t$ colors need be erased, which is at most $k$ for $0\le t<\lceil k/27\rceil$. The constructed supports can be taken nonempty, since they include the frame lengths.

In every cardinality the squared-distance field thus obeys

\[
  d-\operatorname{trdeg}_{\mathbb Q}\mathbb Q(\Delta)\ \ge\ \left\lfloor\frac{n-1}{100}\right\rfloor.
\]

For $k\ge1$, simply erase any $k$ of the $d$ labels. The complement of size $d-k$ generates the full field by the proved recovery result. For $k=0$ the inequality is immediate.

## A single erased value from seventeen sites

For $n\ge17$ every individual squared length $c$ belongs to the field of at most nine other squared lengths. This short argument covers the smaller orders where the preceding fractional bound is vacuous. Suppose some point has at least five neighbors at squared distance $c$. On its radius-$\sqrt c$ circle edges of that length join angular sites separated by exactly $\pi/3$ in either direction. They lie in disjoint orbits of six rotations, each inducing a subgraph of a $6$-cycle, hence are bipartite. Among the five neighbors there are three with no intervening edge of squared length $c$. The squared circumradius $c$ is determined rationally by the three squared side lengths $u,v,w$ of this noncollinear triangle, explicitly $uvw/(2uv+2vw+2wu-u^2-v^2-w^2)$ by Heron's formula.

Otherwise each site has at most four $c$-neighbors. Choose any $c$-edge $xy$. Apart from $x,y$, at most six sites are joined to $x$ or $y$ by a $c$-edge; this leaves at least nine sites. Their $c$-edge graph contains no $K_4$, since a planar equilateral triple has no fourth site at the same distance from all of it. On nine vertices, a $K_4$-free graph has an independent triple: otherwise every vertex has at most three nonneighbors, which must form a clique, and at most five neighbors, since their induced graph has neither a triangle nor an independent triple ($R(3,3)=6$). Every vertex would then have degree five, contrary to parity. The elementary $R(3,3)$ bound follows by taking the three neighbors or three nonneighbors of one vertex in a graph on six vertices. Using those three independent sites as frame, all three frame lengths and the six distances to $x,y$ avoid $c$. Trilateration thus computes $c$ rationally from at most nine retained lengths.

These rational constraints hold even for entirely algebraic configurations, with explicit local supports. They do not bound the cardinality of a palette that already has the indicated redundancies. The unrestricted half-distance question remains open.
